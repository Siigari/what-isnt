"""Builds and runs the C++ programs of the second Claude (this file is by Lucy).   python cpp.py large 1 all 0.002  |  python cpp.py single 41 700  |  python cpp.py false
Needs a C++17 compiler: the variable CXX, or g++ or clang++ in the path (CXX="python -m ziglang c++" works, too, after  pip install ziglang)."""
import sys, os, shlex, shutil, subprocess, time
H = os.path.dirname(os.path.abspath(__file__)); os.chdir(H)
def compiler(): c = os.environ.get('CXX'); return (shlex.split(c, posix=os.name != 'nt') if c else None) or next(([shutil.which(x)] for x in ('g++', 'clang++') if shutil.which(x)), None)
def build(name):
    exe = os.path.join(H, name + ('.exe' if os.name == 'nt' else '.bin'))
    if os.path.exists(exe) and os.path.getmtime(exe) > max(os.path.getmtime(f) for f in ('iv.h', 'large.h', name + '.cpp')): return exe
    lock = name + '.lock'
    try: os.close(os.open(lock, os.O_CREAT | os.O_EXCL))
    except FileExistsError:
        while os.path.exists(lock): time.sleep(.5)
        return build(name)
    try: tmp = '%s-%d.exe' % (name, os.getpid()); subprocess.run(compiler() + '-O3 -std=c++17 -frounding-math -fopenmp-simd -march=native -D_USE_MATH_DEFINES -o'.split() + [tmp, name + '.cpp'], check=True, capture_output=True); os.replace(tmp, exe)
    finally: os.remove(lock)
    return exe
if __name__ == '__main__':
    if not compiler(): sys.exit('no C++ compiler found')
    a = sys.argv[1:]
    if a[0] == 'large': sys.exit(subprocess.run([build('large')] + a[1:]).returncode)
    if a[0] == 'single':
        import numpy as np; d = np.load('../../last-row/numbers.npz'); b = 'numbers-%d.bin' % os.getpid(); np.column_stack([d['m'].astype(float), d['z']]).astype('<f8').tofile(b); r = subprocess.run([build('single'), b, a[1], a[2], 'out-%d.csv' % os.getpid()]).returncode; os.remove(b); os.remove('out-%d.csv' % os.getpid()); sys.exit(r)
    if a[0] == 'false':          # two wrong families: the program has to say no
        out = [subprocess.run([build('large'), p, 'faces', '0.0', r, i, x], capture_output=True, text=True).stdout for p, r, i, x in (('1', '0', '0', '400'), ('0', '1', '0', '-300'))]; print('a wrong table is refused:', all('NOT PROVEN' in o for o in out).__str__().replace('True', 'yes').replace('False', 'NO, BAD'))
