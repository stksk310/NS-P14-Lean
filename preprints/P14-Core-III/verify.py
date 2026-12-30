"""Rebuild the three drafts in a temporary directory and repeat the finite checks."""
from pathlib import Path
import argparse
import os
import subprocess
import sys
import tempfile
import hashlib

root = Path(__file__).resolve().parent
env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')


def papers(strict):
    with tempfile.TemporaryDirectory() as d:
        folder = Path(d)
        for name in ('NS-P14-Core','NS-P14-Endpoints','NS-P14-Reduction'):
            src = name+'.tex'
            (folder/src).write_bytes((root/src).read_bytes())
            for _ in range(3):
                run = subprocess.run(['pdflatex','-interaction=nonstopmode','-halt-on-error',src],
                                     cwd=d, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                if run.returncode:
                    raise RuntimeError(run.stdout.decode(errors='replace')[-1500:])
            log = (folder/(name+'.log')).read_text(errors='replace')
            problems = [s for s in log.splitlines() if any(t in s for t in
                        ('Warning:', 'Overfull ', 'Underfull ', 'undefined references'))]
            if problems:
                raise RuntimeError(problems)
            pdf = name+'.pdf'
            same = (folder/pdf).read_bytes()==(root/pdf).read_bytes()
            print(pdf,'clean build. Byte-identical:',same,flush=True)
            if strict and not same:
                raise RuntimeError('Different PDF. Check TeX versions and fonts.')


def checks():
    for test in ('estimates','reduction','residues','endpoints','koszul','examples'):
        run = subprocess.run([sys.executable,'-B','-m','checks.'+test],cwd=root,
                             env=env,stdout=subprocess.PIPE,check=True)
        if run.stdout.splitlines() != (root/'checks'/(test+'.txt')).read_bytes().splitlines():
            raise RuntimeError('Output differs for '+test+': '+run.stdout.decode())
        print(test+': output matches',flush=True)


if __name__ == '__main__':
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise RuntimeError("Run with assertions enabled")
    for record in (root/'SHA256SUMS').read_text().splitlines():
        digest,name = record.split('  ',1)
        if hashlib.sha256((root/name).read_bytes()).hexdigest()!=digest:
            raise RuntimeError("Digest mismatch for "+name)
    print('SHA-256 manifest matches',flush=True)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--strict',action='store_true',help='require byte-identical PDFs')
    parser.add_argument('--checks-only',action='store_true',help='skip pdfLaTeX')
    args = parser.parse_args()
    if not args.checks_only:
        papers(args.strict)
    checks()
