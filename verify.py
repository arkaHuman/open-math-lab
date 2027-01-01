"""Rebuild and rerun the finite checks in the computational projects."""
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
        order27 = work/"order27"
        run("c++", "-O3", "-std=c++17", "ramsey-k2/order27.cpp", "-o", str(order27))
        representatives=run(str(order27), "--audit")
        audited=subprocess.run([sys.executable,"-B","ramsey-k2/audit27.py"],
                               cwd=ROOT, input=representatives, stdout=subprocess.PIPE,
                               check=True, encoding="utf-8")
        compare(audited.stdout, "ramsey-k2/audit27.txt")
        compare(run(str(order27)), "ramsey-k2/order27.txt")
        review27 = work/"review27"
        run("c++", "-O3", "-std=c++17", "ramsey-k2/review27.cpp", "-o", str(review27))
        compare(run(str(review27)), "ramsey-k2/review27.txt")
        sums = work/"sums"
        run("c++", "-O2", "-std=c++17", "ramsey-k2/sums.cpp", "-o", str(sums))
        for n,k,a in (("29","11","4"), ("31","10","3")):
            result = run(str(sums), n, k, a)
            if result != f"n={n} k={k} a={a} none\n":
                raise ValueError(result)
            print("No cyclic subset within the cap:", n, k, a)
        shutil.copyfile(ROOT/"a402716/exceptions.py",work/"exceptions.py")
        print(python(work/"exceptions.py"),end="")
    compare(python("a402716/arithmetic.py"),"a402716/arithmetic.txt")
    compare(python("ramsey-k2/check.py"),"ramsey-k2/verification.txt")
    compare(python("ramsey-k2/four14.py"),"ramsey-k2/four14.txt")
    compare(python("ramsey-k2/six15.py"),"ramsey-k2/six15.txt")
    compare(python("ramsey-k2/export_g6.py"),"ramsey-k2/nine.g6")
    for program in ("check_g6", "reviewfive", "review29", "extend", "degrees"):
        compare(python(f"ramsey-k2/{program}.py"),f"ramsey-k2/{program}.txt")
    compare(python("ramsey-k2/order29.py"),"ramsey-k2/order29.txt")
    compare(python("ramsey-k2/partitions29.py"),"ramsey-k2/partitions29.txt")
    compare(python("ramsey-k2/row12.py"),"ramsey-k2/row12.txt")
    compare(python("ramsey-k2/defect.py"),"ramsey-k2/defect.txt")
    cyclic = runpy.run_path(str(ROOT/"ramsey-k2/cyclic.py"))["cyclic"]
    blue = min(b for a,b,_ in cyclic(29) if a<=5)
    if blue!=12:
        raise ValueError(blue)
    print("Minimum maximum blue codegree at red cap 5 on cyclic difference graphs of order 29:",blue)
    compare(python("a371823/check-adjacencies.py"),"a371823/adjacencies.txt")
    compare(python("a371823/deficit.py"),"a371823/deficit.txt")
    compare(python("a371823/maxima.py"),"a371823/maxima.txt")
    compare(python("random-patterns/profile_checks.py"),"random-patterns/profile_checks.txt")
    compare(python("random-patterns/check.py"),"random-patterns/check.txt")
    compare(python("a371823/check.py"),"a371823/check.txt")
    compare(python("erdos-769/check_nine.py"),"erdos-769/nine.txt")
    compare(python("erdos-769/check_residues.py"),"erdos-769/residues.txt")
    compare(python("erdos-769/verify.py"),"erdos-769/check.txt")
    print(python("green-24/check.py"),end="")
    print(python("topp-44/verify.py"),end="")
    print("The seven finite check suites passed. General proofs still require review.")

if __name__=="__main__":
    main()
