"""Run, check and fix Tengwar programs from Python.

>>> import tengwar
>>> tengwar.run("print(2 ** 10)")["stdout"]
'1024\\n'

Programs run in a process of their own, without access to files, environment
variables or the network.
"""
import json
import os
import shutil
import subprocess
import sys
import sysconfig

__version__ = "1.0.0"
__all__ = ["run", "check", "fix", "learn", "binary"]


def binary():
    """Path of the `tengwar` program that came with this package."""
    name = "tengwar.exe" if os.name == "nt" else "tengwar"
    places = [sysconfig.get_path("scripts")]
    try:
        places.append(sysconfig.get_path("scripts", sysconfig.get_preferred_scheme("user")))
    except (AttributeError, KeyError):
        pass
    places.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), "bin"))
    for p in places:
        f = os.path.join(p, name)
        if os.path.isfile(f):
            return f
    f = os.environ.get("TENGWAR") or shutil.which("tengwar")
    if f:
        return f
    raise FileNotFoundError("the tengwar program was not found; try `pip install --force-reinstall tengwar`")


def _ask(request, limit=None):
    p = subprocess.run([binary(), "worker"], input=json.dumps(request).encode(), stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=limit)
    try:
        return json.loads(p.stdout)
    except ValueError:
        text = p.stderr.decode(errors="replace").strip()[-500:]
        return {"ok": False, "exit_code": p.returncode, "stdout": "", "error": {"type": "InternalError", "message": text or "the program crashed"}}


def run(code, stdin="", timeout=10, memory_mb=1024, args=()):
    """Run a program. The result has `ok`, `stdout`, and `error` or `diagnostics` when it failed."""
    q = {"op": "run", "code": code, "stdin": stdin, "timeout": timeout, "memory_mb": memory_mb, "args": list(args)}
    return _ask(q, timeout + 10)


def check(code, tests=True, timeout=10):
    """Find type errors, run examples and tests, and try functions on random inputs."""
    return _ask({"op": "check", "code": code, "tests": tests, "timeout": timeout}, timeout + 10)


def fix(code):
    """Repair mistakes that have one obvious repair. The result has `code`, `changes` and what is left in `diagnostics`."""
    return _ask({"op": "fix", "code": code}, 30)


def learn():
    """The language on one page, for a model's prompt."""
    return _ask({"op": "learn"}, 10)["text"]


def main():
    sys.exit(subprocess.call([binary()] + sys.argv[1:]))
