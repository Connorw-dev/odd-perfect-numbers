#!/usr/bin/env python3
"""lab.py - bookkeeping for a hard-problem campaign.

The project's state lives in <project>/lab/ledger.jsonl, an append-only list of
events. Everything else (routes, claims, the fact graph, statuses) is derived by
replaying that file, so history is never lost and nothing is edited silently.
Standard library only; Python 3.8+.

Typical use (run from the project folder, or pass --dir):
  lab.py init "Title" --kind proof --target "Exact statement ..."
  lab.py route add --title "Direct attack via X" --idea "..." --kill "stop if ..."
  lab.py claim add --route R1 --statement "Lemma ..." --deps C3,C4 --evidence notes/lemma5.md
  lab.py verdict C5 --accept --method review --by referee-a
  lab.py deadend --route R1 --what "Tried Y" --why "Fails because Z"
  lab.py deadends [--route R1]   (lists dead ends with ids D1, D2, ...)
  lab.py reopen D7 --reason "The threshold it relied on was wrong (C24 rev 2)"
  lab.py status | brief --route R1 | closure C9 | check | export --out report.md

Claim statuses (derived):
  pending      no accepting verdict on the current revision yet
  rejected     the latest verdict on the current revision is a reject
  verified     accepted on its own AND every dependency is verified
  conditional  accepted on its own, but some dependency is not yet verified
  orphaned     accepted on its own, but a dependency is rejected, revoked or missing
  revoked      withdrawn after acceptance (dependents become orphaned)
A claim is "accepted on its own" after one accept by a strong method
(formal, computation, literature, human) or after `review_quorum` accepts by
distinct reviewers using method "review" (default quorum 2).
"""

import argparse
import datetime as _dt
import hashlib
import json
import os
import sys
import textwrap

LEDGER_DIR = "lab"
LEDGER = "ledger.jsonl"
STRONG_METHODS = {"formal", "computation", "literature", "human"}
METHODS = STRONG_METHODS | {"review"}
ROUTE_STATUSES = ["open", "active", "blocked", "parked", "dead", "won"]
CLAIM_KINDS = ["lemma", "theorem", "counterexample", "construction", "bound",
               "measurement", "estimate", "literature", "definition", "other"]


# --------------------------------------------------------------------------- io

def now():
    return _dt.datetime.now().astimezone().isoformat(timespec="seconds")


def sha(text):
    return hashlib.sha256(text.strip().encode("utf-8")).hexdigest()[:16]


def ledger_path(root):
    return os.path.join(root, LEDGER_DIR, LEDGER)


def read_events(root):
    path = ledger_path(root)
    if not os.path.exists(path):
        sys.exit(f"No ledger at {path}. Run `lab.py init` first (or pass --dir).")
    events = []
    with open(path, encoding="utf-8") as fh:
        for n, line in enumerate(fh, 1):
            line = line.strip()
            if not line:
                continue
            try:
                events.append(json.loads(line))
            except json.JSONDecodeError as exc:
                sys.exit(f"Ledger line {n} is not valid JSON ({exc}). Fix or remove that line.")
    return events


def append_event(root, event):
    event = dict(event)
    event.setdefault("ts", now())
    with open(ledger_path(root), "a", encoding="utf-8") as fh:
        fh.write(json.dumps(event, ensure_ascii=False) + "\n")
    return event


def append_log_md(root, text):
    path = os.path.join(root, "LOG.md")
    stamp = _dt.datetime.now().strftime("%Y-%m-%d %H:%M")
    with open(path, "a", encoding="utf-8") as fh:
        fh.write(f"- {stamp} {text}\n")


# ------------------------------------------------------------------------ state

class State:
    def __init__(self, events):
        self.meta = {}
        self.targets = []          # list of dicts {id, text, hash, reason, ts}
        self.routes = {}           # id -> dict
        self.claims = {}           # id -> dict
        self.deadends = []         # list of dicts
        self.notes = []            # list of dicts
        self.bad_refs = []         # problems found while replaying
        self._status_cache = {}
        for ev in events:
            self.apply(ev)

    # replay ---------------------------------------------------------------
    def apply(self, ev):
        op = ev.get("op")
        if op == "init":
            self.meta = {k: ev.get(k) for k in ("title", "kind", "review_quorum", "ts")}
        elif op == "target":
            self.targets.append({"id": ev["id"], "text": ev["text"], "hash": ev["hash"],
                                 "reason": ev.get("reason", ""), "ts": ev["ts"]})
        elif op == "route_add":
            self.routes[ev["id"]] = {"id": ev["id"], "title": ev["title"], "idea": ev.get("idea", ""),
                                     "parent": ev.get("parent"), "kill": ev.get("kill", ""),
                                     "status": "open", "history": [], "ts": ev["ts"]}
        elif op == "route_set":
            r = self.routes.get(ev["id"])
            if r is not None:
                if ev.get("status"):
                    r["status"] = ev["status"]
                r["history"].append({"ts": ev["ts"], "status": ev.get("status"), "note": ev.get("note", "")})
        elif op == "claim_add":
            self.claims[ev["id"]] = {"id": ev["id"], "route": ev.get("route"), "kind": ev.get("kind", "lemma"),
                                     "rev": 1, "statement": ev["statement"], "deps": ev.get("deps", []),
                                     "evidence": ev.get("evidence", ""), "source": ev.get("source", ""),
                                     "verdicts": [], "revoked": None, "history": [], "ts": ev["ts"]}
        elif op == "claim_revise":
            c = self.claims.get(ev["id"])
            if c is not None:
                c["history"].append({"rev": c["rev"], "statement": c["statement"], "deps": c["deps"],
                                     "evidence": c["evidence"], "ts": ev["ts"], "note": ev.get("note", "")})
                c["rev"] += 1
                for key in ("statement", "deps", "evidence"):
                    if ev.get(key) is not None:
                        c[key] = ev[key]
        elif op == "verdict":
            c = self.claims.get(ev["id"])
            if c is not None:
                c["verdicts"].append({"rev": c["rev"], "accept": ev["accept"], "method": ev["method"],
                                      "by": ev.get("by", ""), "severity": ev.get("severity", ""),
                                      "notes": ev.get("notes", ""), "ts": ev["ts"]})
        elif op == "revoke":
            c = self.claims.get(ev["id"])
            if c is not None:
                c["revoked"] = {"reason": ev.get("reason", ""), "ts": ev["ts"]}
        elif op == "deadend":
            self.deadends.append({"id": f"D{len(self.deadends) + 1}", "route": ev.get("route"),
                                  "what": ev["what"], "why": ev["why"], "ts": ev["ts"],
                                  "reopened": None})
        elif op == "deadend_reopen":
            d = next((d for d in self.deadends if d["id"] == ev.get("id")), None)
            if d is None:
                self.bad_refs.append(f"reopen refers to unknown dead end {ev.get('id')}")
            else:
                d["reopened"] = {"reason": ev.get("reason", ""), "ts": ev["ts"]}
        elif op == "note":
            self.notes.append({"text": ev["text"], "ts": ev["ts"]})

    # derived --------------------------------------------------------------
    @property
    def live_deadends(self):
        """Dead ends still standing (not reopened)."""
        return [d for d in self.deadends if not d.get("reopened")]

    @property
    def quorum(self):
        return int(self.meta.get("review_quorum") or 2)

    def own_status(self, c):
        """Status from the claim's own verdicts, ignoring dependencies."""
        if c["revoked"]:
            return "revoked"
        current = [v for v in c["verdicts"] if v["rev"] == c["rev"]]
        if not current:
            return "pending"
        if not current[-1]["accept"]:
            return "rejected"
        # only accepts after the last reject count
        last_reject = max((i for i, v in enumerate(current) if not v["accept"]), default=-1)
        accepts = current[last_reject + 1:]
        if any(v["method"] in STRONG_METHODS for v in accepts):
            return "accepted"
        reviewers = {v["by"] or f"anon-{i}" for i, v in enumerate(accepts) if v["method"] == "review"}
        return "accepted" if len(reviewers) >= self.quorum else "pending"

    def status(self, cid, _stack=None):
        if cid in self._status_cache:
            return self._status_cache[cid]
        c = self.claims.get(cid)
        if c is None:
            return "missing"
        stack = _stack or set()
        if cid in stack:
            return "cycle"
        own = self.own_status(c)
        if own != "accepted":
            result = own
        else:
            dep_states = [self.status(d, stack | {cid}) for d in c["deps"]]
            if any(s in ("rejected", "revoked", "orphaned", "missing", "cycle") for s in dep_states):
                result = "orphaned"
            elif all(s == "verified" for s in dep_states):
                result = "verified"
            else:
                result = "conditional"
        self._status_cache[cid] = result
        return result

    def closure(self, cid):
        """All claims cid depends on, transitively (excluding cid)."""
        seen, order = set(), []

        def walk(x):
            c = self.claims.get(x)
            if c is None:
                return
            for d in c["deps"]:
                if d not in seen:
                    seen.add(d)
                    walk(d)
                    order.append(d)
        walk(cid)
        return order

    def dependents(self, cid):
        out = []
        for other in self.claims.values():
            if cid in other["deps"]:
                out.append(other["id"])
        return out

    def next_id(self, prefix, pool):
        n = 1
        while f"{prefix}{n}" in pool:
            n += 1
        return f"{prefix}{n}"


# ---------------------------------------------------------------------- helpers

def short(text, width=90):
    text = " ".join(str(text).split())
    return text if len(text) <= width else text[: width - 1] + "…"


def parse_deps(raw):
    if not raw:
        return []
    return [d.strip() for d in raw.replace(";", ",").split(",") if d.strip()]


def target_block(text):
    return f"```target\n{text.strip()}\n```"


def charter_template(title, kind, target):
    template = textwrap.dedent("""\
    # @@TITLE@@

    Kind: @@KIND@@

    ## Target (frozen)
    Change the target only with `lab.py target amend`; `lab.py check` compares this
    block with the ledger. Improvements arrive as new targets beside the old one.

    @@TARGET@@

    ## Source and exact wording
    Where the problem comes from, the original wording, and every definition it uses.

    ## Ambiguities and the reading we chose
    -

    ## What counts as success
    - Full result:
    - Partial results worth having (special cases, better bounds, side results):
    - Things that would NOT count (weaker variants of the famous version, misreadings):

    ## Known status (fill after recon)
    Already solved? Best known results, barriers, failed approaches, key papers.

    ## Budget and check-ins
    Time / token budget, how often to report to the user, what needs their decision.

    ## Hints and intuitions from the user
    -
    """)
    return (template.replace("@@TITLE@@", title).replace("@@KIND@@", kind)
            .replace("@@TARGET@@", target_block(target)))


# --------------------------------------------------------------------- commands

def cmd_init(args):
    root = os.path.abspath(args.dir)
    lab = os.path.join(root, LEDGER_DIR)
    if os.path.exists(os.path.join(lab, LEDGER)) and not args.force:
        sys.exit(f"A ledger already exists in {lab}. Use --force to add a second init (not recommended).")
    os.makedirs(lab, exist_ok=True)
    for sub in ("literature", "experiments", "formal", "notes"):
        os.makedirs(os.path.join(root, sub), exist_ok=True)
    target = args.target or "TODO: exact statement of the target"
    append_event(root, {"op": "init", "title": args.title, "kind": args.kind,
                        "review_quorum": args.review_quorum})
    append_event(root, {"op": "target", "id": "T1", "text": target, "hash": sha(target),
                        "reason": "initial"})
    charter = os.path.join(root, "CHARTER.md")
    if not os.path.exists(charter):
        with open(charter, "w", encoding="utf-8") as fh:
            fh.write(charter_template(args.title, args.kind, target))
    log = os.path.join(root, "LOG.md")
    if not os.path.exists(log):
        with open(log, "w", encoding="utf-8") as fh:
            fh.write(f"# Log: {args.title}\n\nOne line per run or exploration, written right after it.\n\n")
    append_log_md(root, "Project initialised.")
    # keep a copy of this script with the project, so any later session or agent can run it
    try:
        import shutil
        own = os.path.abspath(__file__)
        dest = os.path.join(lab, "lab.py")
        if own != os.path.abspath(dest):
            shutil.copyfile(own, dest)
    except OSError:
        pass
    print(f"Initialised lab in {root}")
    print(f"A copy of this script is at {os.path.join(lab, 'lab.py')}; "
          f"run it from {root} or pass --dir {root}.")
    print("Next: fill CHARTER.md, then `lab.py target amend` if the target text changes, then recon.")


def cmd_target(args):
    root = args.dir
    st = State(read_events(root))
    if args.action == "show":
        for t in st.targets:
            print(f"{t['id']} ({t['ts']}, {t['reason']}):\n{t['text']}\n")
        return
    if not args.text or not args.reason:
        sys.exit("target amend needs --text and --reason")
    tid = st.next_id("T", {t["id"] for t in st.targets})
    append_event(root, {"op": "target", "id": tid, "text": args.text, "hash": sha(args.text),
                        "reason": args.reason})
    append_log_md(root, f"Target amended to {tid}: {short(args.reason, 120)}")
    print(f"Added target {tid}. Update the ```target block in CHARTER.md to match.")


def cmd_route(args):
    root = args.dir
    st = State(read_events(root))
    if args.action == "add":
        rid = args.id or st.next_id("R", st.routes)
        if rid in st.routes:
            sys.exit(f"Route {rid} exists.")
        if not args.title:
            sys.exit("route add needs --title")
        append_event(root, {"op": "route_add", "id": rid, "title": args.title, "idea": args.idea or "",
                            "parent": args.parent, "kill": args.kill or ""})
        print(rid)
    elif args.action == "set":
        if not args.id or args.id not in st.routes:
            sys.exit("route set needs an existing --id")
        if args.status and args.status not in ROUTE_STATUSES:
            sys.exit(f"status must be one of {ROUTE_STATUSES}")
        append_event(root, {"op": "route_set", "id": args.id, "status": args.status, "note": args.note or ""})
        if args.status:
            append_log_md(root, f"Route {args.id} -> {args.status}. {short(args.note or '', 140)}")
        print(f"{args.id} updated")


def cmd_claim(args):
    root = args.dir
    st = State(read_events(root))
    if args.action == "add":
        cid = args.id or st.next_id("C", st.claims)
        if cid in st.claims:
            sys.exit(f"Claim {cid} exists.")
        if not args.statement:
            sys.exit("claim add needs --statement")
        deps = parse_deps(args.deps)
        unknown = [d for d in deps if d not in st.claims]
        if unknown:
            print(f"warning: unknown dependencies {unknown} (status will read 'orphaned' until they exist)",
                  file=sys.stderr)
        if args.route and args.route not in st.routes:
            print(f"warning: unknown route {args.route}", file=sys.stderr)
        append_event(root, {"op": "claim_add", "id": cid, "route": args.route, "kind": args.kind,
                            "statement": args.statement, "deps": deps, "evidence": args.evidence or "",
                            "source": args.source or ""})
        print(cid)
    elif args.action == "revise":
        if not args.id or args.id not in st.claims:
            sys.exit("claim revise needs an existing --id")
        ev = {"op": "claim_revise", "id": args.id, "note": args.note or ""}
        if args.statement:
            ev["statement"] = args.statement
        if args.deps is not None:
            ev["deps"] = parse_deps(args.deps)
        if args.evidence:
            ev["evidence"] = args.evidence
        append_event(root, ev)
        print(f"{args.id} revised; earlier verdicts no longer count.")


def cmd_verdict(args):
    root = args.dir
    st = State(read_events(root))
    if args.id not in st.claims:
        sys.exit(f"Unknown claim {args.id}")
    if args.accept == args.reject:
        sys.exit("Give exactly one of --accept / --reject")
    if args.method not in METHODS:
        sys.exit(f"method must be one of {sorted(METHODS)}")
    append_event(root, {"op": "verdict", "id": args.id, "accept": bool(args.accept), "method": args.method,
                        "by": args.by or "", "severity": args.severity or "", "notes": args.notes or ""})
    st = State(read_events(root))
    print(f"{args.id}: {st.status(args.id)}")


def cmd_revoke(args):
    root = args.dir
    st = State(read_events(root))
    if args.id not in st.claims:
        sys.exit(f"Unknown claim {args.id}")
    append_event(root, {"op": "revoke", "id": args.id, "reason": args.reason})
    st = State(read_events(root))
    affected = [c for c in st.claims if args.id in st.closure(c)]
    append_log_md(root, f"Revoked {args.id}: {short(args.reason, 140)}. Affected: {', '.join(affected) or 'none'}")
    print(f"Revoked {args.id}.")
    if affected:
        print("Claims that depend on it (now orphaned if they were accepted):")
        for c in affected:
            print(f"  {c} [{st.status(c)}] {short(st.claims[c]['statement'], 70)}")


def cmd_deadend(args):
    n = len(State(read_events(args.dir)).deadends) + 1
    append_event(args.dir, {"op": "deadend", "route": args.route, "what": args.what, "why": args.why})
    append_log_md(args.dir, f"Dead end D{n} on {args.route or 'general'}: {short(args.what, 80)} -- {short(args.why, 100)}")
    print(f"Dead end D{n} recorded.")


def cmd_deadends(args):
    st = State(read_events(args.dir))
    shown = 0
    for d in st.deadends:
        if args.route and d["route"] != args.route:
            continue
        if d.get("reopened") and not args.all:
            continue
        tag = f"  [REOPENED: {short(d['reopened']['reason'], 80)}]" if d.get("reopened") else ""
        print(f"{d['id']:<4} [{d['route'] or 'general'}] {short(d['what'], 70)} :: {short(d['why'], 90)}{tag}")
        shown += 1
    if not shown:
        print("(none)")


def cmd_reopen(args):
    st = State(read_events(args.dir))
    d = next((d for d in st.deadends if d["id"] == args.id), None)
    if d is None:
        sys.exit(f"No dead end {args.id}; `lab.py deadends --all` lists them")
    if d.get("reopened"):
        sys.exit(f"{args.id} is already reopened")
    append_event(args.dir, {"op": "deadend_reopen", "id": args.id, "reason": args.reason})
    append_log_md(args.dir, f"Reopened dead end {args.id} ({short(d['what'], 60)}): {short(args.reason, 120)}")
    print(f"{args.id} reopened.")


def cmd_note(args):
    append_event(args.dir, {"op": "note", "text": args.text})
    append_log_md(args.dir, args.text)
    print("Noted.")


def counts_by_status(st):
    counts = {}
    for cid in st.claims:
        s = st.status(cid)
        counts[s] = counts.get(s, 0) + 1
    return counts


def cmd_status(args):
    st = State(read_events(args.dir))
    print(f"# {st.meta.get('title')}  (kind: {st.meta.get('kind')}, review quorum: {st.quorum})")
    if st.targets:
        t = st.targets[-1]
        print(f"Target {t['id']}: {short(t['text'], 300)}")
    print()
    order = {s: i for i, s in enumerate(["active", "open", "blocked", "parked", "won", "dead"])}
    routes = sorted(st.routes.values(), key=lambda r: (order.get(r["status"], 9), r["id"]))
    print(f"Routes ({len(routes)}):")
    for r in routes:
        if r["status"] == "dead" and not args.all:
            continue
        rc = [c for c in st.claims.values() if c["route"] == r["id"]]
        ver = sum(1 for c in rc if st.status(c["id"]) == "verified")
        pend = sum(1 for c in rc if st.status(c["id"]) in ("pending", "rejected", "conditional"))
        dead = sum(1 for d in st.live_deadends if d["route"] == r["id"])
        parent = f" <- {r['parent']}" if r.get("parent") else ""
        print(f"  {r['id']:<5} [{r['status']}] {short(r['title'], 60)}{parent}  "
              f"(verified {ver}, open {pend}, dead ends {dead})")
    hidden = sum(1 for r in routes if r["status"] == "dead")
    if hidden and not args.all:
        print(f"  ({hidden} dead routes hidden; --all to show)")
    print()
    counts = counts_by_status(st)
    print("Claims: " + (", ".join(f"{k} {v}" for k, v in sorted(counts.items())) or "none"))
    need = [c for c in st.claims.values() if st.status(c["id"]) in ("pending", "rejected", "orphaned")]
    if need:
        print("Need action:")
        for c in need[: 15 if not args.all else None]:
            s = st.status(c["id"])
            last = [v for v in c["verdicts"] if v["rev"] == c["rev"]]
            why = f" -- {short(last[-1]['notes'], 60)}" if last and not last[-1]["accept"] else ""
            print(f"  {c['id']:<5} [{s}] {short(c['statement'], 70)}{why}")
    reopened = len(st.deadends) - len(st.live_deadends)
    print(f"\nDead ends standing: {len(st.live_deadends)}"
          + (f" ({reopened} reopened)" if reopened else ""))
    if st.notes:
        print("Recent notes:")
        for n in st.notes[-5:]:
            print(f"  {n['ts'][:16]} {short(n['text'], 100)}")


def cmd_show(args):
    st = State(read_events(args.dir))
    x = args.id
    if x in st.routes:
        r = st.routes[x]
        print(json.dumps(r, indent=2, ensure_ascii=False))
        print("Claims on this route:")
        for c in st.claims.values():
            if c["route"] == x:
                print(f"  {c['id']} [{st.status(c['id'])}] {short(c['statement'], 80)}")
        print("Dead ends on this route:")
        for d in st.deadends:
            if d["route"] == x:
                tag = f" [REOPENED: {d['reopened']['reason']}]" if d.get("reopened") else ""
                print(f"  {d['id']}: {d['what']} :: {d['why']}{tag}")
    elif x in st.claims:
        c = dict(st.claims[x])
        c["status"] = st.status(x)
        c["dependents"] = st.dependents(x)
        print(json.dumps(c, indent=2, ensure_ascii=False))
    else:
        sys.exit(f"No route or claim {x}")


def cmd_closure(args):
    st = State(read_events(args.dir))
    if args.id not in st.claims:
        sys.exit(f"Unknown claim {args.id}")
    deps = st.closure(args.id)
    print(f"{args.id} [{st.status(args.id)}] depends on {len(deps)} claims:")
    for d in deps:
        c = st.claims.get(d)
        if c is None:
            print(f"  {d} [missing]")
            continue
        methods = sorted({v['method'] for v in c['verdicts'] if v['rev'] == c['rev'] and v['accept']})
        print(f"  {d} [{st.status(d)}] ({', '.join(methods) or 'no accepts'}) {short(c['statement'], 70)}")


def cmd_brief(args):
    """Context block for a worker subagent: target, route, usable facts, dead ends."""
    st = State(read_events(args.dir))
    out = []
    if st.targets:
        out.append(f"TARGET ({st.targets[-1]['id']}):\n{st.targets[-1]['text']}\n")
    if args.route:
        r = st.routes.get(args.route)
        if r is None:
            sys.exit(f"Unknown route {args.route}")
        out.append(f"YOUR ROUTE {r['id']}: {r['title']}\nIdea: {r['idea']}\nKill criterion: {r['kill'] or 'none set'}\n")
    facts = [c for c in st.claims.values() if st.status(c["id"]) == "verified"]
    if args.route and not args.all_facts:
        facts = [c for c in facts if c["route"] in (args.route, None, "") or c["kind"] in ("literature", "definition")]
    out.append("VERIFIED FACTS YOU MAY CITE BY ID:")
    out += [f"  {c['id']} ({c['kind']}): {c['statement']}" for c in facts] or ["  (none yet)"]
    cond = [c for c in st.claims.values() if st.status(c["id"]) == "conditional"]
    if cond:
        out.append("\nCONDITIONAL (accepted, but resting on unverified claims; cite with care):")
        out += [f"  {c['id']}: {c['statement']}" for c in cond]
    mine = [d for d in st.deadends if not args.route or d["route"] in (args.route, None, "")]
    dead = [d for d in mine if not d.get("reopened")]
    out.append("\nDEAD ENDS ALREADY TRIED (do not repeat without a new reason):")
    out += [f"  - {d['id']} [{d['route'] or 'general'}] {d['what']} :: {d['why']}" for d in dead] or ["  (none)"]
    again = [d for d in mine if d.get("reopened")]
    if again:
        out.append("\nREOPENED (once ruled out, open again; read why before working on them):")
        out += [f"  - {d['id']} [{d['route'] or 'general'}] {d['what']} :: reopened because "
                f"{d['reopened']['reason']}" for d in again]
    print("\n".join(out))


def cmd_check(args):
    st = State(read_events(args.dir))
    problems = []
    problems += st.bad_refs
    for cid, c in st.claims.items():
        for d in c["deps"]:
            if d not in st.claims:
                problems.append(f"{cid} depends on missing claim {d}")
        if st.status(cid) == "cycle" or cid in st.closure(cid):
            problems.append(f"{cid} is part of a dependency cycle")
        if c["route"] and c["route"] not in st.routes:
            problems.append(f"{cid} refers to unknown route {c['route']}")
    charter = os.path.join(args.dir, "CHARTER.md")
    if st.targets and os.path.exists(charter):
        text = open(charter, encoding="utf-8").read()
        start = text.find("```target")
        if start < 0:
            problems.append("CHARTER.md has no ```target block")
        else:
            end = text.find("```", start + 9)
            block = text[start + 9:end]
            if sha(block) != st.targets[-1]["hash"]:
                problems.append("CHARTER.md target block differs from the ledger's latest target "
                                "(edit back, or record the change with `lab.py target amend`)")
    for r in st.routes.values():
        if r["status"] == "won":
            won_claims = [c for c in st.claims.values() if c["route"] == r["id"]
                          and st.status(c["id"]) == "verified"]
            if not won_claims:
                problems.append(f"route {r['id']} is marked won but has no verified claim")
    if problems:
        print("Problems:")
        for p in problems:
            print("  - " + p)
        sys.exit(1)
    print("Ledger consistent.")


def cmd_export(args):
    st = State(read_events(args.dir))
    lines = [f"# {st.meta.get('title')}: state of the project", ""]
    if st.targets:
        t = st.targets[-1]
        lines += [f"**Target {t['id']}**", "", t["text"], ""]
    counts = counts_by_status(st)
    lines += ["## Summary", "", ", ".join(f"{k}: {v}" for k, v in sorted(counts.items())) or "No claims yet.", ""]
    lines += ["## Routes", ""]
    for r in st.routes.values():
        lines.append(f"- **{r['id']} [{r['status']}]** {r['title']}. {r['idea']}")
    lines += ["", "## Verified results", ""]
    for c in st.claims.values():
        if st.status(c["id"]) == "verified":
            methods = sorted({v['method'] for v in c['verdicts'] if v['rev'] == c['rev'] and v['accept']})
            deps = f" Depends on {', '.join(c['deps'])}." if c["deps"] else ""
            lines.append(f"- **{c['id']}** ({c['kind']}; checked by {', '.join(methods)}): {c['statement']}{deps}"
                         + (f" Evidence: {c['evidence']}" if c["evidence"] else ""))
    lines += ["", "## Open, conditional or rejected", ""]
    for c in st.claims.values():
        s = st.status(c["id"])
        if s != "verified":
            lines.append(f"- {c['id']} [{s}]: {c['statement']}")
    lines += ["", "## Dead ends", ""]
    for d in st.live_deadends:
        lines.append(f"- {d['id']} [{d['route'] or 'general'}] {d['what']}: {d['why']}")
    again = [d for d in st.deadends if d.get("reopened")]
    if again:
        lines += ["", "## Reopened dead ends", ""]
        for d in again:
            lines.append(f"- {d['id']} [{d['route'] or 'general'}] {d['what']}. Ruled out: "
                         f"{d['why'].rstrip('.')}. Reopened: {d['reopened']['reason']}")
    text = "\n".join(lines) + "\n"
    if args.out:
        with open(args.out, "w", encoding="utf-8") as fh:
            fh.write(text)
        print(f"Wrote {args.out}")
    else:
        print(text)


# ------------------------------------------------------------------------- main

def main(argv=None):
    p = argparse.ArgumentParser(description="Bookkeeping for a hard-problem campaign (see module docstring).")
    p.add_argument("--dir", default=".", help="project folder (default: current folder)")
    # --dir is also accepted after the subcommand
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("--dir", default=argparse.SUPPRESS, help="project folder")
    sub = p.add_subparsers(dest="cmd", required=True)
    _add = sub.add_parser

    def add_parser(name, **kw):
        return _add(name, parents=[common], **kw)
    sub.add_parser = add_parser

    s = sub.add_parser("init", help="start a project")
    s.add_argument("title")
    s.add_argument("--kind", default="mixed", choices=["proof", "search", "moonshot", "mixed"])
    s.add_argument("--target", help="exact target statement (frozen)")
    s.add_argument("--review-quorum", type=int, default=2,
                   help="distinct 'review' accepts needed when no formal/computational check exists")
    s.add_argument("--force", action="store_true")
    s.set_defaults(fn=cmd_init)

    s = sub.add_parser("target", help="show or amend the frozen target")
    s.add_argument("action", choices=["show", "amend"])
    s.add_argument("--text")
    s.add_argument("--reason")
    s.set_defaults(fn=cmd_target)

    s = sub.add_parser("route", help="add or update a route on the board")
    s.add_argument("action", choices=["add", "set"])
    s.add_argument("--id")
    s.add_argument("--title")
    s.add_argument("--idea")
    s.add_argument("--parent")
    s.add_argument("--kill", help="what result would kill this route")
    s.add_argument("--status", choices=ROUTE_STATUSES)
    s.add_argument("--note")
    s.set_defaults(fn=cmd_route)

    s = sub.add_parser("claim", help="add or revise a claim")
    s.add_argument("action", choices=["add", "revise"])
    s.add_argument("--id")
    s.add_argument("--route")
    s.add_argument("--kind", default="lemma", choices=CLAIM_KINDS)
    s.add_argument("--statement")
    s.add_argument("--deps", help="comma-separated claim ids this one relies on")
    s.add_argument("--evidence", help="path to proof/script/output, or a short description")
    s.add_argument("--source", help="who produced it (worker name, model)")
    s.add_argument("--note")
    s.set_defaults(fn=cmd_claim)

    s = sub.add_parser("verdict", help="record a verifier's verdict on a claim")
    s.add_argument("id")
    s.add_argument("--accept", action="store_true")
    s.add_argument("--reject", action="store_true")
    s.add_argument("--method", required=True, choices=sorted(METHODS))
    s.add_argument("--by", help="verifier name; distinct names count toward the review quorum")
    s.add_argument("--severity", choices=["critical", "gap", "minor"])
    s.add_argument("--notes")
    s.set_defaults(fn=cmd_verdict)

    s = sub.add_parser("revoke", help="withdraw an accepted claim; dependents become orphaned")
    s.add_argument("id")
    s.add_argument("--reason", required=True)
    s.set_defaults(fn=cmd_revoke)

    s = sub.add_parser("deadend", help="record a failed path and why it failed")
    s.add_argument("--route")
    s.add_argument("--what", required=True)
    s.add_argument("--why", required=True)
    s.set_defaults(fn=cmd_deadend)

    s = sub.add_parser("deadends", help="list dead ends with their ids")
    s.add_argument("--route")
    s.add_argument("--all", action="store_true", help="include reopened ones")
    s.set_defaults(fn=cmd_deadends)

    s = sub.add_parser("reopen", help="reopen a dead end whose reason turned out wrong")
    s.add_argument("id", help="dead-end id, e.g. D7")
    s.add_argument("--reason", required=True)
    s.set_defaults(fn=cmd_reopen)

    s = sub.add_parser("note", help="add a line to the ledger and LOG.md")
    s.add_argument("text")
    s.set_defaults(fn=cmd_note)

    s = sub.add_parser("status", help="board, claim counts and what needs action")
    s.add_argument("--all", action="store_true")
    s.set_defaults(fn=cmd_status)

    s = sub.add_parser("show", help="details of a route or claim")
    s.add_argument("id")
    s.set_defaults(fn=cmd_show)

    s = sub.add_parser("closure", help="everything a claim rests on")
    s.add_argument("id")
    s.set_defaults(fn=cmd_closure)

    s = sub.add_parser("brief", help="context block to paste into a worker's brief")
    s.add_argument("--route")
    s.add_argument("--all-facts", action="store_true")
    s.set_defaults(fn=cmd_brief)

    s = sub.add_parser("check", help="integrity checks (missing deps, cycles, edited target)")
    s.set_defaults(fn=cmd_check)

    s = sub.add_parser("export", help="markdown summary of the project state")
    s.add_argument("--out")
    s.set_defaults(fn=cmd_export)

    args = p.parse_args(argv)
    args.dir = os.path.abspath(args.dir)
    args.fn(args)


if __name__ == "__main__":
    try:
        main()
    except BrokenPipeError:  # output piped into head etc.
        sys.stderr.close()
