"""Diagnostics on the actual Loss.md sources, separate from the integer proof.

    python3 probe.py  # single-threaded, writes only to numericAudit/work

This script compiles and runs code from the parent Loss.md, recheck.py. Inspect
these first. The additional assertions are diagnostics, not interval arithmetic.
"""
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent))
from recheck import majorant


def instrument(text, name, edits):
    code = text.split('### File: ' + name + '.cpp\n', 1)[1].split('```cpp\n', 1)[1].split('```', 1)[0]
    for src, replacement in edits:
        if code.count(src) != 1:
            raise ValueError(f'Expected unique anchor: {src}')
        code = code.replace(src, replacement)
    return code


cert = [
    ('struct Params {', '''int maxm=0;
long long cases=0, negative=0, near=0, boxes=0;
double lowD=10, highE=0, highD=0, highRatio=0, highU=0, highB=0;
struct Params {'''),
    ('double A = P;', '''++cases;
    double A = P;'''),
    ('return c < .02 ? 270000 : -1000000;', 'return ++near, c < .02 ? 270000 : -1000000;'),
    ('if (er > .3) {', '''lowD=min(lowD,d); highD=max(highD,d); highRatio=max(highRatio,delta/d);
          if (er > .3) {
            ++boxes;'''),
    ('double sc = (1 + er', '''assert(d>.021);
            double sc = (1 + er'''),
    ('double w = max(0., at', '''assert(0<u && u<1 && 0<s && s<.2);
            double w = max(0., at'''),
    ('sort(p, p + n,', '''assert(n<=42);
    for(int i=0;i<n;i++) assert(abs(p[i].x)<2000000000000000LL && abs(p[i].y)<2000000000000000LL);
    sort(p, p + n,'''),
    ('double E = 0, L = 0;', '''assert(m>=3 && m<=n);
    maxm=max(maxm,m);
    double E = 0, L = 0;'''),
    ('assert(cross(q, v));', '''assert(cross(q,v));
        assert((cross(q,v)>0)==(a.x==hull[(i+1)%m].x && a.y==hull[(i+1)%m].y));'''),
    ('assert(abs(tanU) < 2000);', '''negative+=tanU<0;
        highU=max(highU,abs(tanU));
        assert(abs(tanU)<1999 && abs(tanU)/r2<1.999);'''),
    ('if (abs(tanU) <= b)', '''highB=max(highB,b);
          assert(b<1999);
          if (abs(tanU) <= b)'''),
    ('double q = A - L + E;', '''assert(A>=-1e-8 && A<.12);
    highE=max(highE,max(E,L));
    double q = A - L + E;'''),
    ('Z mean = 0;', '''Z mean = 0;
  constexpr int mask=FE_INVALID|FE_OVERFLOW|FE_UNDERFLOW|FE_DIVBYZERO;
  fprintf(stderr,"FP flags before kernel: %x (invalid=%x, overflow=%x, underflow=%x, divbyzero=%x)\\n",
          fetestexcept(mask),FE_INVALID,FE_OVERFLOW,FE_UNDERFLOW,FE_DIVBYZERO);
  feclearexcept(FE_ALL_EXCEPT);'''),
    ('hi = max(hi, f);', '''if (int flags=fetestexcept(mask)) {
        fprintf(stderr,"FP flags at i=%d j=%d: %x\\n",i,j,flags);
        abort();
      }
      hi = max(hi, f);'''),
    ('if (argc > 4) {', '''
  fprintf(stderr,"cases=%lld neg=%lld near=%lld boxes=%lld maxm=%d d=[%.15g,%.15g] ratio<=%.15g U<=%.15g b<=%.15g LE<=%.15g\\n",
      cases,negative,near,boxes,maxm,lowD,highD,highRatio,highU,highB,highE);
  if (argc > 4) {'''),
]

rad = [
    ('#include <algorithm>', '#include <algorithm>\n#include <cfenv>'),
    ('assert(argc >= 7);', 'assert(argc >= 7 && fegetround()==FE_TONEAREST);'),
    ('for (int i = 0; i < b; i++) {\n    double t', '''feclearexcept(FE_ALL_EXCEPT);
  for (int i = 0; i < b; i++) {
    double t'''),
    ('vector<double> X(b), Y(b);', '''assert(1000LL*b>=524LL*u*D && 1000LL*(b-1)<524LL*u*D);
  double largest=0;
  vector<double> X(b), Y(b);'''),
    ('int a = int(x + .5), d = int(y + .5);', '''const double saveX=x,saveY=y;
      int a = int(x + .5), d = int(y + .5);'''),
    ('sum += g[', '''assert(a>=0 && d>=0);
      double rx=saveX-a, ry=saveY-d;
      largest=max(largest,4*(rx*rx+rx*ry+ry*ry));
      sum += g['''),
    ('assert(best < 304000LL * b);', '''assert(best < 304000LL * b);
  assert(!fetestexcept(FE_INVALID|FE_OVERFLOW|FE_UNDERFLOW|FE_DIVBYZERO));
  assert(largest<1.155*1.155);
  fprintf(stderr,"max midpoint residual %.15g\\n",sqrt(largest));'''),
]


def main():
    for name in ['Loss.md','recheck.py']:
        print(name, hashlib.sha256((HERE.parent/name).read_bytes()).hexdigest(), flush=True)
    text = (HERE.parent/'Loss.md').read_text()
    (HERE/'work').mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=HERE/'work') as temp:
        root = Path(temp)
        for name, edits in [('cert',cert), ('rad',rad)]:
            code = instrument(text, name, edits)
            # Default clang may speculate 1 / abs(0) on the dead path in at().
            flags = ['-O3', '-std=c++17', '-ffp-model=strict', '-ffp-contract=off',
                     '-fsanitize=undefined,implicit-integer-truncation', '-fno-sanitize-recover=all']
            subprocess.run([os.environ.get('CXX','clang++'), *flags, '-x', 'c++', '-', '-o', name],
                           input=code, cwd=root, text=True, check=True)
        def run(cmd):
            print(cmd, flush=True)
            subprocess.run(cmd.split(), cwd=root, check=True)
        run('./cert .012 16384 1.156')
        run('./cert .0255 16384 1.59 fine.dat')
        for i in range(3):
            run(f'./rad 16384 1.59 38000 {i} {i+1} fine.dat')
        run('./cert .0255 4096 1.65 medium.dat')
        for n in [1024,512]:
            majorant(root,n)
        run('./rad 1024 1.73 1800 3 8 coarse1024.dat')
        run('./rad 512 1.73 900 8 24 coarse512.dat')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('assertions required')
    main()
