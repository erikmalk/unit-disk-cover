"""Rebuild the numerical pair bounds from Loss.md for diameters at most 24.

This is a replay of the numerical portion, not a Lean proof. The diameter
reduction concerns free packings only; it does not prove a global lattice
statement. Keep the text and the extracted code in sync by construction.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import tempfile
from array import array

HERE=Path(__file__).resolve().parent


def majorant(work,n):
    # Independent coarse table: sliding maximum of all medium-grid samples
    # at offsets at most one coarse step along each coordinate, wrapping.
    g=array('i');N=4096
    assert g.itemsize==4 and N%n==0
    with (work/'medium.dat').open('rb') as f:g.fromfile(f,N*N)
    width=N//n
    with (work/f'coarse{n}.dat').open('xb') as f:
        for j in range(0,N,width):
            rows=[]
            for b in range(j-width,j+width+1):
                i=(b%N)*N
                row=g[i:i+N]
                rows.append(row[-width:]+row+row[:width])
            cols=list(map(max,zip(*rows)))
            array('i',(max(cols[i:i+2*width+1]) for i in range(0,N,width))).tofile(f)


def run(folder,workers):
    text=(HERE/'Loss.md').read_text()
    for name in ('cert','rad'):
        code=text.split('### File: '+name+'.cpp\n',1)[1].split('```cpp\n',1)[1].split('```',1)[0]
        subprocess.run(['c++','-O3','-std=c++17','-ffp-contract=off','-fno-fast-math','-x','c++','-','-o',name],cwd=folder,input=code,text=True,check=True)
    def execute(args):
        r=subprocess.run(args.split(),cwd=folder,check=True,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(args, r.stdout,sep='\n',flush=True)
    with ThreadPoolExecutor(workers) as pool:
        list(pool.map(execute,['./cert .012 16384 1.156','./cert .0255 16384 1.59 fine.dat',
                               './cert .0255 4096 1.65 medium.dat']))
        for n in [1024,512]:majorant(folder,n)
        jobs=[f'./rad 16384 1.59 38000 {i} {i+1} fine.dat' for i in range(3)]
        jobs+=['./rad 1024 1.73 1800 3 8 coarse1024.dat','./rad 512 1.73 900 8 24 coarse512.dat']
        list(pool.map(execute,jobs))


if __name__=='__main__':
    if not __debug__:raise SystemExit('run without -O')
    ap=argparse.ArgumentParser();ap.add_argument('--workers',type=int,default=3);a=ap.parse_args()
    (HERE/'work').mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=HERE/'work') as d:run(Path(d),a.workers)
