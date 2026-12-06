"""Run the finite checks in isolated processes and measure each child's peak RSS."""

from pathlib import Path
import os
import sys
import time

CHECKS = (
    "marking",
    "hosts",
    "residual",
    "maximal_classes",
    "class_two",
    "interfaces",
    "dependencies",
    "finite_examples",
)


def main():
    if sys.flags.optimize or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Assertions must be enabled.")
    os.chdir(Path(__file__).resolve().parent / "verification")
    for name in CHECKS:
        start = time.perf_counter_ns()
        args = [sys.executable, "-E", "-s", "-B", name + ".py"]
        pid = os.posix_spawn(sys.executable, args, os.environ)
        _, status, usage = os.wait4(pid, 0)
        if os.waitstatus_to_exitcode(status):
            raise SystemExit(name + " failed")
        elapsed = time.perf_counter_ns() - start
        rss = usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)
        print(f"MEASURE {name} {elapsed} ns {rss} bytes", flush=True)


if __name__ == "__main__":
    main()
