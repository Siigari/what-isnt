import subprocess, sys, os; from concurrent.futures import ThreadPoolExecutor
L = '4,5,8 4,5,9 4,6,9 4,7,8 4,7,9 5,6,9 4,7,10 5,7,8 4,8,9 5,7,9 5,6,11 5,7,10 4,9,10 5,8,9 6,7,9 5,7,11 5,7,12 6,7,10 5,8,11 5,9,10 6,7,11 5,9,11 6,7,13 5,10,11 5,11,12 6,9,13 7,8,13 6,9,14 7,9,13 7,8,15 6,11,13 7,9,14 6,11,14 7,9,15 7,9,16 7,11,15 8,9,17 7,11,16'.split() if len(sys.argv) < 2 else sys.argv[1:]
def go(t):
    with open('seeds/log-%s.txt' % t.replace(',', '-'), 'w') as f: subprocess.run([sys.executable, 'seedrun.py', t], stdout=f, stderr=subprocess.STDOUT, env={**os.environ, 'OPENBLAS_NUM_THREADS': '2'})
with ThreadPoolExecutor(8) as P: list(P.map(go, L))
print('all done')
