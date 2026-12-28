"""Trial only, never merged, in a throwaway clone. `heartbeat-trial.py <theorem> <file>`: the smallest heartbeat limit, in
thousands, under which the theorem elaborates, first as the build runs it and then with the profiler's trace on."""
import os, re, subprocess, sys

theorem, file = sys.argv[1:3]
text = open(file).read()
lines = text.split("\n")
at = next(i for i, line in enumerate(lines) if line.startswith(f"theorem {theorem} "))
first = at
while not lines[first - 1].strip() == "": first -= 1
last = next(i for i in range(at, len(lines)) if lines[i].strip() == "")


def elaborates(limit, traced):
    open(file, "w").write("\n".join(lines[:first] + [f"set_option maxHeartbeats {limit} in"] + lines[first:]))
    extra = ["--", "-Dtrace.profiler=true", "-Dtrace.profiler.threshold=150"] if traced else []
    done = subprocess.run(["./scripts/lake.sh", "lean", file, *extra], capture_output=True, text=True)
    errors = [(int(m[1]), m[2]) for m in re.finditer(re.escape(file) + r":(\d+):\d+: error: (.*)", done.stdout + done.stderr)]
    inside = [message for line, message in errors if first < line <= last + 1]
    other = [error for error in errors if not first < error[0] <= last + 1]
    if done.returncode != 0 and not errors:
        sys.exit(f"the wrapper failed: {(done.stdout + done.stderr)[-1500:]}")
    if any("heartbeats" not in message for message in inside) and limit >= 50000:
        sys.exit(f"another error in the theorem: {inside}")
    print(f"  limit {limit} {'traced' if traced else 'as built'}: {'passes' if not inside else 'fails'}"
          + (f"; errors elsewhere: {other[:3]}" if other else ""), flush=True)
    return not inside


try:
    for traced in (False, True):
        low, high = 0, 400000
        if not elaborates(high, traced): sys.exit("it does not elaborate at 400000")
        while high - low > 500:
            middle = (low + high) // 2
            if elaborates(middle, traced): high = middle
            else: low = middle
        print(f"HEARTBEATS {theorem} {'with the trace' if traced else 'as built'}: passes at {high}, fails at {low}; the build's limit is 50000")
finally:
    open(file, "w").write(text)
