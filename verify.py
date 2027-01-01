"""Rebuild and rerun the finite checks in all four projects."""
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent / "problems"

def run(*cmd):
    return subprocess.run(cmd, check=True, cwd=ROOT, stdout=subprocess.PIPE,
                          encoding="utf-8").stdout

def compare(output, path):
    if output != (ROOT/path).read_text(encoding="utf-8"):
        raise RuntimeError("Recorded output differs: "+path)
    print("Reproduced",path,flush=True)

def python(script):
    return run(sys.executable, "-B", str(script))

def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        for name in ("classify","small"):
            program = work/name
            run("c++","-O2","-std=c++17", "a402716/"+name+".cpp", "-o",str(program))
            log=run(str(program))
            compare(log,"a402716/"+name+".txt")
            (work/(name+".txt")).write_text(log,encoding="utf-8")
        shutil.copyfile(ROOT/"a402716/exceptions.py",work/"exceptions.py")
        print(python(work/"exceptions.py"),end="")
    compare(python("a402716/arithmetic.py"),"a402716/arithmetic.txt")
    compare(python("ramsey-k2/check.py"),"ramsey-k2/verification.txt")
    compare(python("ramsey-k2/row12.py"),"ramsey-k2/row12.txt")
    compare(python("ramsey-k2/defect.py"),"ramsey-k2/defect.txt")
    cyclic = runpy.run_path(str(ROOT/"ramsey-k2/cyclic.py"))["cyclic"]
    blue = min(b for a,b,_ in cyclic(29) if a<=5)
    if blue!=12:
        raise ValueError(blue)
    print("Minimum maximum blue codegree at red cap 5 on cyclic difference graphs of order 29:",blue)
    print(python("green-24/check.py"),end="")
    print(python("topp-44/verify.py"),end="")
    print("The four finite check suites passed. General proofs still require review.")

if __name__=="__main__":
    main()
