"""Trial only, never merged. `codec-trial.py cost <before> <now>` times the codec's C alone and says where its compiler spends the time;
`builds <reference CPU> <log>...` compares clean builds; `decode <before> <now>` compares what both kernels refuse, and how fast."""
import collections, glob, json, os, random, re, shlex, statistics, subprocess, sys

TEMP = os.environ.get("RUNNER_TEMP", "/tmp")
mode = sys.argv[1]
median = statistics.median


def functions(path):
    lines = open(path).read().split("\n")
    head = re.compile(r"^(?:LEAN_EXPORT |static )?[\w\* ]+?\b(\w+)\s*\([^;]*\)\s*\{$")
    heads = [i for i, l in enumerate(lines) if l.endswith("{") and not re.match(r"^(if|else|switch|\}|v_|case|\{)", l) and head.match(l)]
    return len("\n".join(lines)), sorted(((sum(len(x) + 1 for x in lines[i:j]), j - i, head.match(lines[i])[1]) for i, j in zip(heads, heads[1:] + [len(lines)])), reverse=True)


def command(tree, module):
    """The C compiler's command for a module, as Lake printed it in the tree's verbose build log."""
    source = module.replace(".", "/") + ".c"
    found = [l.split(".> ", 1)[-1] for l in open(tree + ".log") if " -c -o " in l and f"/{source} " in l]
    if not found: sys.exit(f"no compiler command for {module} in {tree}.log")
    return [word for word in shlex.split(found[0]) if not re.match(r"^\w+=", word)]


def elsewhere(words, name):
    words = list(words); words[words.index("-o") + 1] = f"{TEMP}/{name}.o"
    return words


def cost(before, now):
    trees = {"before": before, "now": now}
    for module in ("Kernel.IL.Codec", "Kernel.IL.Codec.Stimulus", "Kernel.IL.Codec.Decision", "Kernel.IL.Codec.Value"):
        commands = {side: elsewhere(command(tree, module), side + "-alone") for side, tree in trees.items()}
        if module == "Kernel.IL.Codec": print("COMMAND", shlex.join(commands["before"])[:600])
        for side, tree in trees.items():
            size, found = functions(f"{tree}/.lake/build/ir/{module.replace('.', '/')}.c")
            print(f"C {module} {side}: {size} bytes, {len(found)} functions; largest " + "; ".join(f"{n.split('Codec_')[-1]} {l} lines" for _, l, n in found[:5]))
        cpu = {"before": [], "now": []}
        for index in range(6 if module == "Kernel.IL.Codec" else 3):
            for side in (("before", "now") if index % 2 == 0 else ("now", "before")):
                child = subprocess.Popen(commands[side], cwd=trees[side])
                _, status, usage = os.wait4(child.pid, 0)
                child.returncode = 0
                if status: sys.exit(f"{module} {side}: the compiler failed")
                cpu[side].append(usage.ru_utime + usage.ru_stime)
        a, b = median(cpu["before"]), median(cpu["now"])
        print(f"ALONE {module}: before {a:.2f} s, now {b:.2f} s, {100 * (b - a) / a:+.1f}%; before {[round(x, 1) for x in cpu['before']]} now {[round(x, 1) for x in cpu['now']]}", flush=True)
        if module != "Kernel.IL.Codec": continue
        for side, tree in trees.items():
            words = elsewhere(commands[side], side + "-traced")
            done = subprocess.run([*words, "-ftime-trace", "-ftime-report"], cwd=tree, stderr=open(f"{TEMP}/{side}-report.txt", "w"))
            traces = glob.glob(f"{TEMP}/{side}-traced.json")
            print(f"TRACED {side}: exit {done.returncode}, {len(traces)} trace")
            if not traces: continue
            events = [e for e in json.load(open(traces[0]))["traceEvents"] if e.get("ph") == "X"]
            print(f"PHASES {side}: " + "; ".join(f"{e['name'][6:]} {e['dur'] / 1e6:.2f} s" for e in sorted(events, key=lambda e: -e["dur"]) if e["name"].startswith("Total "))[:1500])
            each = collections.defaultdict(collections.Counter)
            for e in events:
                detail = (e.get("args") or {}).get("detail", "")
                if isinstance(detail, str) and "Codec" in detail: each[e["name"]][detail] += e["dur"] / 1e6
            for name, counts in sorted(each.items(), key=lambda x: -sum(x[1].values()))[:4]:
                print(f"  {side} {name}: {sum(counts.values()):.2f} s over {len(counts)}: " + "; ".join(f"{n.split('Codec_')[-1][:60]} {s:.2f}" for n, s in counts.most_common(8)))
        for side in trees:
            print(f"REPORT {side}"); print("\n".join(open(f"{TEMP}/{side}-report.txt").read().split("\n")[:60]))


def builds(reference, logs):
    built = re.compile(r"Built (Kernel[\w.]*(?::[\w.]+)?|kernelRun\S*) \((\d+(?:\.\d+)?)(ms|s)\)")
    sides = {"before": [], "now": []}
    for log in logs:
        text = open(log).read(); side = "now" if "now" in os.path.basename(log) else "before"
        times = {m[1]: float(m[2]) / (1000 if m[3] == "ms" else 1) for m in built.finditer(text)}
        wall, user, system = map(float, re.search(r"wall ([\d.]+) s user ([\d.]+) s system ([\d.]+) s", text).groups())
        sides[side].append(times)
        print(f"READING {side}: {wall * 55.2 / reference:.1f} s calibrated, {wall:.1f} s here, CPU {user + system:.1f} s, module sum {sum(times.values()):.1f} s, object code {sum(v for k, v in times.items() if ':' in k):.1f} s, codec C {times.get('Kernel.IL.Codec:c.o', 0):.1f} s, codec Lean {times.get('Kernel.IL.Codec', 0):.1f} s")
    mean = lambda side, key: sum(t.get(key, 0) for t in sides[side]) / len(sides[side])
    keys = {k for rounds in sides.values() for t in rounds for k in t}
    for key in sorted(keys, key=lambda k: -abs(mean("now", k) - mean("before", k)))[:14]:
        print(f"  {mean('now', key) - mean('before', key):+6.2f} {mean('before', key):6.2f} -> {mean('now', key):6.2f} {key}")


def decode(before, now):
    random.seed(7)
    folder = f"{TEMP}/programs"; os.makedirs(folder, exist_ok=True)
    files = []
    def write(name, value):
        path = f"{folder}/{name}.json"; open(path, "w").write(json.dumps(value)); files.append(path)
    def places(value, path=()):
        yield path
        for key, inner in (value.items() if isinstance(value, dict) else enumerate(value) if isinstance(value, list) else ()):
            yield from places(inner, (*path, key))
    def changed(value, path, new):
        copy = json.loads(json.dumps(value)); at = copy
        for key in path[:-1]: at = at[key]
        if new is None: del at[path[-1]]
        else: at[path[-1]] = new
        return copy
    for index, row in enumerate(sorted(glob.glob("packages/kernel/test/fixtures/rows/*.json"))):
        program = json.load(open(row)); write(f"{index}-plain", program)
        spots = [p for p in places(program) if p]
        for number, path in enumerate(random.sample(spots, min(25, len(spots)))):
            write(f"{index}-wrong-{number}", changed(program, path, random.choice([17, "wrong", [], {"wrong": 1}, True])))
            write(f"{index}-gone-{number}", changed(program, path, None))
        if index == 0:
            options = [p for p in spots if len(p) >= 2 and p[-2] == "options"]
            print(f"DECODE {len(options)} options broken one at a time")
            for number, path in enumerate(options):
                write(f"option-{number}-wrong", changed(program, path, {"wrong": [1]})); write(f"option-{number}-gone", changed(program, path, None))
    def answers(tree, chosen):
        out, cpu = [], 0.0
        for start in range(0, len(chosen), 400):
            child = subprocess.Popen([f"{tree}/.lake/build/bin/kernelRun", "--decode", *chosen[start:start + 400]], stdout=subprocess.PIPE)
            text = child.stdout.read(); _, status, usage = os.wait4(child.pid, 0); child.returncode = 0
            if status: sys.exit(f"--decode ended with {status}")
            out.append(text); cpu += usage.ru_utime + usage.ru_stime
        return out, cpu
    left, right = answers(before, files)[0], answers(now, files)[0]
    read = [entry for part in left for entry in json.loads(part)]
    refusals = {entry["refusal"] for entry in read}
    print(f"DECODE {len(read)} programs, {sum(e['refusal'] is not None for e in read)} refused in {len(refusals - {None})} different texts, answers {'equal' if left == right else 'DIFFERENT'} byte by byte")
    good = [f for f in files if f.endswith("-plain.json")] * 4
    cpu = {"before": [], "now": []}
    for index in range(10):
        for side in (("before", "now") if index % 2 == 0 else ("now", "before")): cpu[side].append(answers(before if side == "before" else now, good)[1])
    a, b = median(cpu["before"]), median(cpu["now"])
    print(f"DECODE speed over {len(good)} programs: before {a:.3f} s, now {b:.3f} s, {100 * (b - a) / a:+.1f}%")
    if left != right: sys.exit(1)


if mode == "cost": cost(*sys.argv[2:4])
elif mode == "builds": builds(float(sys.argv[2]), sys.argv[3:])
else: decode(*sys.argv[2:4])
