"""Trial only, never merged. `shared-map-trial.py <cases.json> <before kernelRun> <now kernelRun> <rounds> <large rounds>`:
runs every case on both builds, compares the answers byte by byte, and times alternating repetitions."""
import json, os, statistics, subprocess, sys, time

cases_path, before, now, rounds, large_rounds = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
cases = json.load(open(cases_path))
binaries = {"before": before, "now": now}
OUT = os.path.join(os.environ["RUNNER_TEMP"], "answer")


def run(side, args):
    """The answer (exit code, standard output, standard error) and the processor and wall seconds of one run."""
    with open(OUT, "wb") as out, open(OUT + ".err", "wb") as err:
        started = time.perf_counter()
        child = subprocess.Popen([binaries[side], *args], stdout=out, stderr=err)
        _, status, usage = os.wait4(child.pid, 0)
        wall = time.perf_counter() - started
        child.returncode = os.waitstatus_to_exitcode(status)
    answer = (child.returncode, open(OUT, "rb").read(), open(OUT + ".err", "rb").read())
    return answer, usage.ru_utime + usage.ru_stime, wall, usage.ru_maxrss


def pairs(count):
    """`count` rounds of both sides, each round in the other order."""
    return [side for index in range(count) for side in (("before", "now") if index % 2 == 0 else ("now", "before"))]


different, failed, compared, size = [], [], 0, 0
for case in cases:
    for args in case["runs"]:
        left, right = run("before", args)[0], run("now", args)[0]
        compared += 1
        size += len(left[1])
        if left != right:
            different.append(f"{case['name']} {args[0]}")
        if left[0] != 0 or not left[1]:
            failed.append(f"{case['name']} {args[0]} exit {left[0]}: {left[2][:200]!r}")
print(f"ANSWERS {compared} runs of {len(cases)} cases, {size} bytes, {len(different)} different, {len(failed)} without an answer")
for line in different[:40]: print("DIFFERENT", line)
for line in failed[:40]: print("NO ANSWER", line)

idle = {side: statistics.median(run(side, ["--key-order"])[1] for _ in range(50)) for side in binaries}
print(f"START-UP one process: before {idle['before'] * 1000:.2f} ms, now {idle['now'] * 1000:.2f} ms")

for group in ("scenario", "population", "fixture"):
    chosen = [case for case in cases if case["group"] == group]
    totals, each = {"before": [], "now": []}, {}
    for side in pairs(rounds):
        total = 0.0
        for case in chosen:
            cpu = run(side, case["runs"][0])[1]
            total += cpu
            each.setdefault(case["name"], {"before": [], "now": []})[side].append(cpu)
        totals[side].append(total)
    for side in ("before", "now"):
        print(f"SPEED {group} {side}: {len(chosen)} cases, processor seconds per round " + " ".join(f"{t:.2f}" for t in totals[side]))
    print(f"SPEED {group} now / before: {statistics.median(totals['now']) / statistics.median(totals['before']):.4f}")
    slow = sorted(each.items(), key=lambda item: -statistics.median(item[1]["before"]))[:8]
    for name, sides in slow:
        a, b = (statistics.median(sides[side]) * 1000 for side in ("before", "now"))
        print(f"  slowest {a:9.1f} ms -> {b:9.1f} ms  {name}")

for case in (case for case in cases if case["group"] == "large"):
    cpu, memory = {"before": [], "now": []}, {"before": 0, "now": 0}
    for side in pairs(large_rounds):
        _, seconds, _, peak = run(side, case["runs"][0])
        cpu[side].append(seconds)
        memory[side] = max(memory[side], peak)
    a, b = statistics.median(cpu["before"]), statistics.median(cpu["now"])
    print(f"SPEED {case['name']}: before {a:.3f} s, now {b:.3f} s, now / before {b / a:.4f}, peak {memory['before']} and {memory['now']} KiB; "
          f"all before {[round(x, 3) for x in cpu['before']]} now {[round(x, 3) for x in cpu['now']]}")
    typescript = os.path.join(os.path.dirname(cases_path), f"{case['name']}-typescript.json")
    if os.path.exists(typescript):
        same = json.loads(run("now", case["runs"][0])[0][1] or b"null") == json.load(open(typescript))
        print(f"  the TypeScript kernel answers {'the same' if same else 'DIFFERENTLY'}")
sys.exit(1 if different or failed else 0)
