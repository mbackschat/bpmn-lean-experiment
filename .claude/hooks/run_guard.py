"""No full build and no full test suite on the owner's computer (owner, 2026-12-26); GitHub CI runs them.

`hook` (PreToolUse) refuses a command that starts one before it runs, and starts the watchdog if none is alive.
`environment` (SessionStart) loads `no-full-tests.cts` into every Node process of the session, which refuses a test suite that a
script hides, and gives every process a budget of processor time, since no name tells a batch of a script's own (2026-12-27: a
search over thousands of seeds); the wrappers `lake.sh` and `pnpm.sh` refuse theirs themselves.
`watch` is only the last safety net: every two seconds it looks at the session's processes, scripts and detached ones included, and
stops a full Lean build or work above the CPU limit. Every two minutes it also measures the session's scratchpad, and above the
limit `hook` lets only clean-up commands start (owner, 2026-12-27: "make sure it never grows uncontrolled", at 27 GB).
`check` answers a JSON list of commands with the refusals, for the test.
"""
import json, mmap, os, re, shlex, signal, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
STATE = f"/tmp/bpmn-lean-experiment-{os.getuid()}.run-guard"
LOG = STATE + ".log"
FILES, CPU, STEP, BUDGET = 5, 200.0, 2.0, 300
ROOM, MEASURE = int(os.environ.get("SCRATCHPAD_LIMIT_MB", "4768")), 120.0
CLEAN = {"rm", "rmdir", "du", "df", "ls", "find", "stat", "cat", "head", "tail", "sort", "wc", "grep", "echo", "cd", "true", "git"}
CLEAN_GIT = {"status", "log", "diff", "push", "add", "commit", "branch", "for-each-ref", "rev-parse"}
OWN = re.compile(r"run_guard|ccstatusline|watch_inbox|session-memwatch|mailbox\.py")
SUITES = re.compile(r"(^|/)(verify|with-postgresql-18|test-cibseven-oracle)\.sh$|^(mvn|docker|temporal|playwright)$")
PNPM_FULL = re.compile(r"^(test(:.*)?|verify.*|check:all-types|build|build:(verification-typescript|release.*|showcase.*|platform-(checkpoint|foundation|postgresql))|replace:.*|walkthrough:.*)$")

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

def dispatch(words):
    """Why a `gh` command line starts a GitHub run past the check before it, or None."""
    args, value = [], False
    for w in words[1:]:
        if value: value = False; continue
        if w in ("-R", "--repo", "--hostname"): value = True; continue
        if not w.startswith("-"): args.append(w)
    started = args[:2] == ["workflow", "run"] or (args[:1] == ["api"] and any(re.search(r"(^|/)dispatches(\?|$)", w) for w in args[1:]))
    return "a GitHub run is started only by `node scripts/hosted-start.ts`, which checks the commit first (`check`, then `start <lanes>`)" if started else None

def lean_full(words):
    """Why a `lake`/`lake.sh` command line is a full Lean build, or None."""
    rest = words[1:]
    if rest[:1] == ["test"]: return "the full Lean tests"
    if rest[:1] != ["build"] or "--no-build" in rest: return None  # `--no-build` only answers whether a build is due
    targets = [w for w in rest[1:] if not w.startswith("-")]
    if not targets: return "a Lean build without a named module"
    if any(not re.fullmatch(r"\+?Kernel\.[\w.]+(:\w+)?", w) for w in targets): return "a full Lean build (only single Kernel.* modules may be built here)"
    return f"{len(targets)} Lean modules at once" if len(targets) > 3 else None

def commands(body):
    """The simple commands of a shell text, each without its wrappers and redirections, or None if it cannot be read."""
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
    return parts + [now]

def overfull(command, megabytes):
    """Why a session whose scratchpad holds `megabytes` may not start `command`, or None: over the limit it may only clean up."""
    if megabytes <= ROOM: return None
    why = f"the scratchpad holds {megabytes} MB, over its limit of {ROOM} MB; delete what is no longer needed first (rm, du, ls, find and git to save work still run)"
    parts = commands(command)
    if parts is None or "`" in command or "<(" in command: return why
    for words in filter(None, parts):
        name = os.path.basename(words[0])
        if name not in CLEAN: return why
        if name == "find" and any(w in ("-exec", "-execdir", "-ok", "-okdir") for w in words): return why
        if name == "git":
            rest = words[1:]
            while rest[:1] == ["-C"]: rest = rest[2:]
            if not rest or rest[0] not in CLEAN_GIT: return why
    return None

def scratchpad(transcript):
    """The folder the harness told this session to use, last word first: its name does not contain the session's ID. Only the
    harness's whole line counts, because a transcript also holds output that quotes another session's folder."""
    mark = f" - Scratchpad directory: /private/tmp/claude-{os.getuid()}/".encode()
    whole = re.compile(re.escape(mark) + rb"(s/[0-9]+|[^/ ]+/[0-9a-f-]{36})/scratchpad(?= (?:\xe2\x80\x94|\\\\u2014) always use it for temporary files)")
    try:
        # Backwards, because a transcript reaches gigabytes: a forward `grep` took over 15 seconds (2026-12-27).
        with open(transcript, "rb") as file, mmap.mmap(file.fileno(), 0, access=mmap.ACCESS_READ) as text:
            at = text.rfind(mark)
            while at >= 0:
                found = whole.match(text, at)
                if found: return found.group().split(b": ", 1)[1].decode()
                at = text.rfind(mark, 0, at)
    except (OSError, ValueError): pass
    return None

def sizefile(sid): return f"{STATE}.{sid[:8]}.size"

def stored(sid):
    try: return json.load(open(sizefile(sid)))
    except (OSError, ValueError): return {"path": None, "mb": 0}

def store(sid, path, du):
    try: json.dump({"path": path, "mb": int(du.split()[0]) // 1024}, open(sizefile(sid), "w"))
    except (IndexError, ValueError): pass

def refusal(command):
    body = re.sub(r"<<-?\s*(['\"]?)(\w+)\1([^\n]*)\n.*?\n\s*\2(?=\n|$)", r"\3", command, flags=re.S)
    if re.search(r"\b(unset\s+NODE_OPTIONS|NODE_OPTIONS=|BPMN_ALLOWED_TEST_RUN=)", body): return "NODE_OPTIONS carries the block on test suites"
    if re.search(r"\bulimit\b[^;&|\n]*-\w*t|\bulimit\b[^;&|\n]*unlimited", body): return "the budget of processor time stands"
    for words in commands(body) or []:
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
        elif name == "gh": why = dispatch(words)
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

def watch(root, sid, transcript):
    if alive(sid): return
    open(pidfile(sid), "w").write(str(os.getpid()))
    def log(text): open(LOG, "a").write(time.strftime("%F %T ") + text + "\n")
    log(f"watching session {root}")
    known, before, over, at, orphans = set(), {}, 0, time.time(), {}
    pad, du, due = None, None, 0.0
    while True:
        time.sleep(STEP)
        rows = processes()
        if root not in rows: break
        if du is None and time.time() >= due:
            pad = scratchpad(transcript)
            if pad: du = subprocess.Popen(["nice", "-n", "19", "du", "-sk", pad], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
            else: due = time.time() + MEASURE
        elif du is not None and du.poll() is not None:
            store(sid, pad, du.stdout.read()); du, due = None, time.time() + MEASURE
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
    if sys.argv[1] == "watch": watch(int(sys.argv[2]), sys.argv[3], sys.argv[4])
    elif sys.argv[1] == "check": print(json.dumps([refusal(command) for command in json.load(sys.stdin)]))
    elif sys.argv[1] == "room": print(json.dumps([overfull(command, int(sys.argv[2])) for command in json.load(sys.stdin)]))
    elif sys.argv[1] == "scratchpad": print(scratchpad(sys.argv[2]) or "")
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
            if root: subprocess.Popen([sys.executable, "-I", os.path.abspath(__file__), "watch", str(root), sid, data.get("transcript_path") or ""], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True); time.sleep(0.4)
            if command and not alive(sid): why = why or "the watchdog that protects this computer is not running"
        size = stored(sid)
        if command and not why and overfull(command, size["mb"]):
            # The stored size may predate a clean-up, so a refusal rests on a fresh one where that is quick.
            try: store(sid, size["path"], subprocess.run(["du", "-sk", size["path"]], capture_output=True, text=True, timeout=12).stdout)
            except (OSError, subprocess.TimeoutExpired): pass
            why = overfull(command, stored(sid)["mb"])
        if why: print(json.dumps({"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny", "permissionDecisionReason": f"BLOCKED on the owner's computer: {why}. Full builds and suites run only in GitHub CI; run at most {FILES} named test files or single Lean modules."}}))
