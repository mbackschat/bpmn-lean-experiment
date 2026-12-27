"""No full build and no full test suite on the owner's computer (owner, 2026-12-26); GitHub CI runs them.

`hook` (PreToolUse) refuses a command that starts one before it runs, and starts the watchdog if none is alive.
`environment` (SessionStart) loads `no-full-tests.cts` into every Node process of the session, which refuses a test suite that a
script hides, and gives every process a budget of processor time, since no name tells a batch of a script's own (2026-12-27: a
search over thousands of seeds); the wrappers `lake.sh` and `pnpm.sh` refuse theirs themselves.
`watch` is only the last safety net: every two seconds it looks at the session's processes, scripts and detached ones included, and
stops a full Lean build or work above the CPU limit.
`check` answers a JSON list of commands with the refusals, for the test.
"""
import json, os, re, shlex, signal, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
STATE = f"/tmp/bpmn-lean-experiment-{os.getuid()}.run-guard"
LOG = STATE + ".log"
FILES, CPU, STEP, BUDGET = 5, 200.0, 2.0, 300
OWN = re.compile(r"run_guard|ccstatusline|watch_inbox|session-memwatch|mailbox\.py")
SUITES = re.compile(r"(^|/)(verify|with-postgresql-18|test-cibseven-oracle)\.sh$|^(mvn|docker|temporal|playwright)$")
PNPM_FULL = re.compile(r"^(test(:.*)?|verify.*|build|build:(verification-typescript|release.*|showcase.*|platform-(checkpoint|foundation|postgresql))|replace:.*|walkthrough:.*)$")

def node_suite(words):
    """Why a `node … --test` command line is a whole suite, or None."""
    if not any(w == "--test" for w in words): return None
    files, skip = [], False
    for w in words[1:]:
        if skip: skip = False; continue
        if w in ("--import", "--require", "-r", "--loader"): skip = True; continue
        if not w.startswith("-"): files.append(w)
    if not files: return "a test run that names no file runs every test it finds"
    if any(c in w for w in files for c in "*?$`"): return "test files must be named literally, without patterns or variables"
    if any(not re.search(r"\.[cm]?[jt]s$", w) for w in files): return "a test run must name files, not folders"
    if len(files) > FILES: return f"{len(files)} test files at once, more than {FILES}"
    return None

def lean_full(words):
    """Why a `lake`/`lake.sh` command line is a full Lean build, or None."""
    rest = words[1:]
    if rest[:1] == ["test"]: return "the full Lean tests"
    if rest[:1] != ["build"]: return None
    targets = [w for w in rest[1:] if not w.startswith("-")]
    if not targets: return "a Lean build without a named module"
    if any(not re.fullmatch(r"\+?Kernel\.[\w.]+(:\w+)?", w) for w in targets): return "a full Lean build (only single Kernel.* modules may be built here)"
    return f"{len(targets)} Lean modules at once" if len(targets) > 3 else None

def refusal(command):
    body = re.sub(r"<<-?\s*(['\"]?)(\w+)\1([^\n]*)\n.*?\n\s*\2(?=\n|$)", r"\3", command, flags=re.S)
    if re.search(r"\b(unset\s+NODE_OPTIONS|NODE_OPTIONS=|BPMN_ALLOWED_TEST_RUN=)", body): return "NODE_OPTIONS carries the block on test suites"
    if re.search(r"\bulimit\b[^;&|\n]*-\w*t|\bulimit\b[^;&|\n]*unlimited", body): return "the budget of processor time stands"
    lexer = shlex.shlex(body, posix=True, punctuation_chars=";&|()\n")
    lexer.whitespace, lexer.commenters = " \t\r", ""
    lexer.whitespace_split = True
    try: tokens = list(lexer)
    except ValueError: return None
    parts, now, target = [], [], False
    for t in tokens:
        if t and all(c in ";&|()\n" for c in t): parts.append(now); now = []
        elif target: target = False
        elif re.match(r"^\d*(>>?|<)$", t): target = True
        elif not re.match(r"^\d*(>>?|<)", t): now.append(t)
    for words in parts + [now]:
        if "--full-build" in words and os.path.basename(words[0]) not in ("grep", "rg", "git", "echo"): return "only the owner may use --full-build, in a terminal of their own"
        while words:
            w = words[0]
            if os.path.basename(w) in ("zsh", "bash", "sh") and words[1:2] == ["-n"]: words = []; break
            if re.match(r"^\w+=", w) or w in ("env", "exec", "time", "command", "nohup", "do", "then", "else", "if", "while", "!", "{", "zsh", "bash", "sh", "/bin/zsh", "/bin/sh", "/bin/bash"): words = words[1:]
            elif w == "nice": words = words[3:] if words[1:2] == ["-n"] else words[1:]
            elif w in ("timeout", "caffeinate"): words = words[2:] if w == "timeout" else words[1:]
            elif re.match(r"^-\w+$", w): words = words[1:]
            else: break
        if not words: continue
        name = os.path.basename(words[0])
        why = None
        if name == "node":
            why = node_suite(words)
            if why is None and "--test" in words and not re.search(r"--test-concurrency[= ][12]( |$)", " ".join(words)): why = "a test run needs --test-concurrency=1 or 2"
        elif name in ("lake", "lake.sh"): why = lean_full(words)
        elif name in ("pnpm", "pnpm.sh"):
            scripts = [w for w in words[1:] if not w.startswith("-") and w not in ("run", "exec")]
            if any(w in ("-r", "--recursive") for w in words): why = "a run over all packages"
            elif any(PNPM_FULL.match(w) for w in scripts): why = "a whole suite or build"
        elif SUITES.search(words[0]): why = "a whole suite"
        if why: return why
    return None

def seconds(text):
    days, _, clock = text.rpartition("-")
    total = 0.0
    for part in clock.replace(",", ".").split(":"): total = total * 60 + float(part)
    return total + (int(days) * 86400 if days else 0)

def processes():
    rows = {}
    for line in subprocess.run(["ps", "-Awwo", "pid=,ppid=,time=,command="], capture_output=True, text=True).stdout.splitlines():
        try: pid, ppid, used, command = line.split(None, 3); rows[int(pid)] = (int(ppid), seconds(used), command)
        except ValueError: continue
    return rows

def pidfile(sid): return f"{STATE}.{sid[:8]}.pid"

def marked(pid, sid):
    """Whether `pid` was started by this session: its environment carries the session's ID, detached or not."""
    return f"CLAUDE_CODE_SESSION_ID={sid}" in subprocess.run(["ps", "-Eww", "-o", "command=", "-p", str(pid)], capture_output=True, text=True).stdout

def watch(root, sid):
    if alive(sid): return
    open(pidfile(sid), "w").write(str(os.getpid()))
    def log(text): open(LOG, "a").write(time.strftime("%F %T ") + text + "\n")
    log(f"watching session {root}")
    known, before, over, at, orphans = set(), {}, 0, time.time(), {}
    while True:
        time.sleep(STEP)
        rows = processes()
        if root not in rows: break
        kids = {}
        for pid, (ppid, _, _) in rows.items(): kids.setdefault(ppid, []).append(pid)
        def tree(pid): return [pid] + [q for k in kids.get(pid, []) for q in tree(k)]
        orphans = {p: orphans[p] if p in orphans else marked(p, sid) for p, r in rows.items() if r[0] == 1}
        known = {p for p in known if p in rows} | set(tree(root)[1:]) | {p for p, mine in orphans.items() if mine}
        work = {p for p in known if not OWN.search(rows[p][2])}
        now = time.time(); used = {p: (rows[p][1] - before[p]) / (now - at) * 100 for p in work if p in before}
        before, at = {p: rows[p][1] for p in known}, now
        def stop(pid, why):
            log(f"stopped {pid}: {why}: {rows[pid][2][:200]}")
            doomed = tree(pid)
            for sig in (signal.SIGTERM, signal.SIGKILL):
                for p in doomed:
                    try: os.kill(p, sig)
                    except OSError: pass
                time.sleep(0.5)
        hit = False
        for p in sorted(work):
            words = rows[p][2].split()
            name = os.path.basename(words[0]) if words else ""
            why = lean_full(words) if name == "lake" else None  # no-full-tests.cts checks test runs, from exact arguments
            if why: stop(p, why); hit = True
        if hit: continue
        total = sum(used.values()); over = over + 1 if total > CPU else 0
        if over >= 2: busiest = max(used, key=used.get); stop(busiest, f"{total:.0f}% CPU in all, over {CPU:.0f}%"); over = 0
    log("session ended")

def alive(sid):
    try:
        pid = int(open(pidfile(sid)).read())
        return pid != os.getpid() and "run_guard.py watch" in subprocess.run(["ps", "-o", "command=", "-p", str(pid)], capture_output=True, text=True).stdout
    except (OSError, ValueError): return False

def session():
    pid = os.getppid()
    while pid > 1:
        ppid, command = subprocess.run(["ps", "-o", "ppid=,command=", "-p", str(pid)], capture_output=True, text=True).stdout.strip().split(None, 1)
        if os.path.basename(command.split()[0]) == "claude": return pid
        pid = int(ppid)
    return None

if __name__ == "__main__":
    if sys.argv[1] == "watch": watch(int(sys.argv[2]), sys.argv[3])
    elif sys.argv[1] == "check": print(json.dumps([refusal(command) for command in json.load(sys.stdin)]))
    elif sys.argv[1] == "environment":
        preload = shlex.quote("--require=" + os.path.join(HERE, "no-full-tests.cts"))
        with open(os.environ["CLAUDE_ENV_FILE"], "a") as file: file.write(f'case "${{NODE_OPTIONS:-}}" in *no-full-tests.cts*) ;; *) export NODE_OPTIONS="${{NODE_OPTIONS:-}} "{preload} ;; esac\nulimit -t {BUDGET}\n')
    else:
        data = json.load(sys.stdin); given = data.get("tool_input") or {}
        command = given.get("command") if data.get("tool_name") in ("Bash", "Monitor") else None
        why = refusal(command) if command else None
        sid = data.get("session_id") or os.environ.get("CLAUDE_CODE_SESSION_ID", "none")
        if not alive(sid):
            root = session()
            if root: subprocess.Popen([sys.executable, "-I", os.path.abspath(__file__), "watch", str(root), sid], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True); time.sleep(0.4)
            if command and not alive(sid): why = why or "the watchdog that protects this computer is not running"
        if why: print(json.dumps({"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny", "permissionDecisionReason": f"BLOCKED on the owner's computer: {why}. Full builds and suites run only in GitHub CI; run at most {FILES} named test files or single Lean modules."}}))
