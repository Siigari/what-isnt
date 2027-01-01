"""Reads the paper's LaTeX file and tests what is printed there, so that no typo survives: explicit states, both figures, the 4 x 3 array of the walk, the lists of small proofs, the counts, the two fractions."""
import re, sys, os, glob, subprocess, numpy as np; from fractions import Fraction as F; from math import sqrt
K = '../knots'; sys.path.insert(0, K); os.chdir(os.path.dirname(os.path.abspath(__file__))); f = sys.argv[1] if len(sys.argv) > 1 else '../what-isnt.tex'; s = open(f, encoding='utf8').read(); bad = 0
def ok(n, c, x=''):
    global bad; bad += not c; print('ok ' if c else 'BAD', n, x)
app = s[s.index('\\appendix'):]; open('app.tex', 'w', encoding='utf8').write(app)
o = subprocess.run([sys.executable, K + '/readback.py', os.path.abspath('app.tex')], capture_output=True, text=True, cwd=K); lines = [l for l in o.stdout.splitlines() if 'off by' in l]; ok('explicit states as printed', len(lines) >= 4 and all(float(re.search(r'off by (\S+?),?( |$)', l).group(1).rstrip(',')) < 1e-14 for l in lines), ' | '.join(l.split(':')[0].replace(' as printed', '') for l in lines) or o.stderr[-300:])
from domino import dominoes, walk
rows = re.findall(r'foreach \\r/\\row in \{(.*?)\}\}', s); arr = [np.array([[int(v) for v in r.split(',')] for r in re.findall(r'\d/\{([^}]*)\}?', t + '}')]) for t in rows]
g = np.zeros((4, 5), int)
for i, d in enumerate(dominoes(4, 5), 1):
    for r, c in d: g[r, c] = i
ok('figure: dominoes', (arr[0] == g).all()); n = 5; h = 3; v = np.array([[n * ((r + c) * h % n) + (c - r) % n - 12 for c in range(n)] for r in range(n)]); ok('figure: magic square = formula', (arr[1] == v).all(), 'sums %s %s' % (set(v.sum(0)), set(v.sum(1))))
m = re.search(r'The diagonal of \$J_3\$ is then\s*\\\[\\begin\{pmatrix\}(.*?)\\end', s, re.S).group(1); a = np.array([[eval(x.replace('\\frac12', '.5')) for x in r.split('&')] for r in m.split('\\\\')]); ok('array of the walk', not a.sum(0).any() and not a.sum(1).any() and a[0, 0] == .5 and a[1, 1] == -.5, a.tolist())
P = {tuple(map(int, q.groups())) for p in glob.glob('seeds/log-*.txt') for q in re.finditer(r'^2 (\d+) (\d+) (\d+) PROVEN', open(p).read(), re.M)} | {(4, 5, 9), (3, 7, 9), (4, 6, 11)}
L = [tuple(map(int, t.split('-'))) for t in re.findall(r'\b(\d+-\d+-\d+)\b', app)]; old = {(3, 4, 5), (3, 4, 6), (3, 5, 5), (3, 5, 6), (3, 6, 7), (4, 5, 6), (4, 5, 7), (4, 6, 7), (5, 6, 7), (3, 6, 9)}; ok('list of codes', set(L) == P | old and len(L) == len(set(L)), '%d codes' % len(L) + str((set(L) ^ (P | old)) or ''))
q = [F(int(a), int(b)) for a, b in re.findall(r'\\tfrac\{(\d{9,})\}\{(\d{9,})\}', s)]
if len(q) == 2: ok('2235: lower bound above upper bound', q[0] > q[1], '%.6f > %.6f' % (q[0], q[1]))
h = s[s.index('\\emph{The corner.}'):s.index('In words, (i) says')]; ok('numbers of the proof by hand', F(5, 8) * F(3, 8) == F(15, 64) and F(5, 4) - 2 * F(3, 8) == F(1, 2) and (F(3, 4) - F(1, 4) - F(9, 32)) / 2 == F(7, 64) and 2 * F(7, 64) < F(15, 64) and 3 * F(1, 2) == F(3, 2) and all(x in h for x in ('tfrac{15}{64}', 'frac7{64}', 'tfrac9{32}', 'frac53', 'frac32')))
b12 = [l.split('  ')[1] for l in open('box12.txt').read().splitlines()]; C = {k: b12.count(k) for k in set(b12)}; q = s[s.index('There are $286$ systems'):][:900]; need = [len(b12), C['not allowed'], C['trivial'], C['d = bc'], C['2d = bc'], C['formula (two equal sizes)'] + C['explicit state'], C['two qubits'], C['glued'], C['whole numbers'] + C['spin, whole numbers']]; ok('counts of the 286 systems', all('$%d$' % x in q for x in need) and len(b12) - C['not allowed'] - C['hole'] == 239, need)
def table(txt, spins, free, last, X):                                      # reads a printed block: every weight +-(j + x) of every spin, x = 1 ... X, and checks what the text says one can check from the page
    at, box, v = {}, {}, {}; rows = [r.split('&')[1:] for r in txt.replace('\\overline', '\\bar').split('\\\\') if 'row' in r]; good = len(rows) == 3 and len({len(r) for r in rows}) == 1
    for r, line in enumerate(rows):
        for c, x in enumerate(line):
            x = x.strip(); y = re.match(r'\\bx\{(-?\d+)\}\{(\d+)([abc]?)\}$', x); z = re.match(r'(\\bar\{)?(\d+)\}?_?([abc]?)$', x); v[r, c] = [0, 0]       # [multiple of j, number]
            if y: box.setdefault((int(y.group(2)), y.group(3)), []).append(((r, c), int(y.group(1)))); v[r, c] = [0, int(y.group(1))]
            elif z: s = -1 if z.group(1) else 1; k = (s * int(z.group(2)), z.group(3)); good &= k not in at; at[k] = [(r, c)]; v[r, c] = [s, s * int(z.group(2))]
            else: return False
    n = len(rows[0]); good &= all(sum(v[r, c][i] for c in range(n)) == 0 for r in range(3) for i in (0, 1)) and all(sum(v[r, c][i] for r in range(3)) == 0 for c in range(n) for i in (0, 1)); far = lambda p, q: p[0] != q[0] and p[1] != q[1]
    for (x, s), b in box.items(): good &= len(b) == 2 and b[0][1] == -b[1][1] and far(b[0][0], b[1][0]) and abs(b[0][1]) <= x + (2 if spins == [''] else 1) and (x, s) not in at and (-x, s) not in at; at[x, s] = at[-x, s] = [p for p, _ in b]      # |e| <= j + x for the smallest j
    good &= sorted(at) == sorted((g * x, s) for g in (1, -1) for x in range(1, X + 1) for s in spins); left = []
    if not good: return False
    for s, f0 in zip(spins, free):
        for g in (1, -1): good &= all(far(p, q) for x in range(1, X) for p in at[g * x, s] for q in at[g * (x + 1), s]) and all(p[0] == f0 for p in at[g, s])
        left.append({0, 1, 2} - {p[0] for g in (1, -1) for p in at[g * X, s]})
    return good and [next(iter(a)) if len(a) == 1 else sorted(a) for a in left]
arr = re.findall(r'\\begin\{array\}\{r\|c+\}(.*?)\\end\{array\}', s, re.S); a, b = table(arr[0], ['a', 'b', 'c'], [0, 1, 2], None, 6), table(arr[1], [''], [0], None, 27)
m = re.search(r'Here is one for a single spin on \$3\\times9\$, so \$N=27\$(.*?)\\begin\{array\}\{c{9}\}(.*?)\\end\{array\}', s, re.S); T = [[re.match(r'(?:\\bx\{(-?\d+)\}\{(\d+)\}|(-?\d+))$', x.strip()).groups() for x in r.split('&')] for r in m.group(2).split('\\\\')]; at = {}          # the tidy splitting of 3 x 9, read from the page
for r in range(3):
    for c in range(9):
        e, w, x = T[r][c]
        for k in ([int(x)] if x else [int(w), -int(w)]): at.setdefault(k, []).append((r, c, int(x or e)))
V = [[int(x or e) for e, w, x in r] for r in T]; far = lambda p, q: p[0] != q[0] and p[1] != q[1]; ok('the 3 x 9 table, checked from the page', len(T) == 3 and all(len(r) == 9 and sum(r) == 0 for r in V) and not any(map(sum, zip(*V))) and sorted(at) == list(range(-13, 14)) and all(far(p, q) for k in range(-13, 13) for p in at[k] for q in at[k + 1]) and all(len(v) == 1 or (len(v) == 2 and far(*v) and v[0][2] == -v[1][2] and abs(v[0][2]) <= abs(k)) for k, v in at.items()) and '2\\times3\\times9\\times26$ and $2\\times3\\times9\\times28$' in m.group(1), '%d weights, mixed: %s' % (len(at), [k for k, v in at.items() if k > 0 and len(v) == 2]))
import itertools; ok('growing block for three spins, checked from the page', bool(a) and any(all(q in x for q, x in zip(p, a)) for p in itertools.permutations(range(3))), 'rows left free: %s' % a); ok('growing block for one spin, checked from the page', bool(b) and 0 in b[0], 'rows left free: %s' % b)
from diagonals import weights, check, state, miss
z = lambda n: int(re.sub(r'[^0-9]', '', n)); q = re.search(r'for example on \$2\\times(\d+)\\times(\d+)\\times(\d+)\$, and checks the numbers \$\\omega\$ in fractions for all sizes with \$b\\le(\d+)\$ and \$c\\le(\d+)\$', s); b, c, d = map(int, q.groups()[:3]); w = weights(b, c, d); ok('diagonals: the example', check(b, c, d, w)[0] and miss(state(b, c, d, w)) < 1e-14); ra = open('../run_all.py').read() if os.path.exists('../run_all.py') else open('run_all.py').read()
runs = [tuple(map(int, x)) for x in re.findall(r'diagonals.py weights (\d+) (\d+)(?: (\d+))?', re.sub(r'(weights \d+ \d+)(\')', r'\1 8\2', ra))]; B, C = int(q.group(4)), int(q.group(5)); ok('diagonals: sizes claimed = sizes checked', all(any(lo <= b <= hi and C <= cc for hi, cc, lo in runs) for b in range(8, B + 1)), str(runs)); q = re.search(r'\$(17\\,635)\$ sizes', s); ok('diagonals: number of sizes', bool(q) and z(q.group(1)) == sum(map(int, re.findall(r'diagonals.py weights [\d ]+\', r\'(\d+) sizes', ra))))
from sliding import TABLE, build
m = re.search(r'This table proves(.*?)\\end\{array\}', s, re.S).group(1); g = [[re.sub(r'\\underline\{?(\d)\}?', r"\1'", re.sub(r'\\mathbf\{?(\d)\}?', r'\1', x)).strip() for x in r.split('&')] for r in re.findall(r'^(?:\\\[.*?\\hline)?\s*([^\n]*&[^\n]*?)\\\\\\hline', m, re.M)]; sets = {}      # the 5 x 6 table, read from the page
for r in range(len(g)):
    for c in range(len(g[r])): x = g[r][c]; sets.setdefault(x if x.isalpha() else x[1:], []).append(((r, c), F(0) if x.isalpha() else F(int(x[0]), 15)))
e = {x: v for w in sets.values() for x, v in w}; ok('the 5 x 6 table, checked from the page', len(g) == 5 and all(len(r) == 6 for r in g) and len(sets) == 7 and all(sum(e[r, c] for c in range(6)) == F(2, 5) for r in range(5)) and all(sum(e[r, c] for r in range(5)) == F(2, 6) for c in range(6)) and all(len({x[0] for x, _ in w}) == len({x[1] for x, _ in w}) == len(w) and sum(1 - v for _, v in w) == 4 for w in sets.values()) and miss(build(5, 6, 14, [([x for x, _ in w], [1 - v for _, v in w]) for w in sets.values()])) < 1e-15, '%d rook sets' % len(sets))
def step3(top=300):                                                        # the inequalities of step 3, with the smallest c that is possible for given N and b (then A is largest)
    up = lambda x: -(-x.numerator // x.denominator); n = 0
    for b in range(12, top):
        for N in range(1, top):
            c = max(b, N + b - 1); k = 2 if b % 2 == N % 2 == 0 else 3
            if N * b < k * c: continue
            A = F(N * b, 2 * c); mu, nu = sorted((N, b)); P = mu // 2; n += 1
            if not (mu >= 4 and up(A) + 2 <= nu // 2 and A < F(mu, 2) and nu < c and up(A) + 1 <= P + 2 <= 2 * P and up(A - F(1, 2)) + 1 <= P + 1 and up(A - F(1, 2)) <= P and up(A / 2) <= up(F(mu, 4)) <= P): return 0
    return n
n3 = step3(); ok('near the edge: the inequalities of step 3', n3 > 0, '%d pairs N, b' % n3)
q = re.search(r'there are \$([\d\\,]+)\$ allowed sizes with \$c\\le d\$ and \$2d<bc\$\. This proof, together with \(b\) and \(f\), decides all but \$(\d+)\$', s); ok('near the edge: the count', bool(q) and "'allowed': %d, .*'open now': %d" % (z(q.group(1)), z(q.group(2))) in ra)
q = re.search(r'written from the text: \$([\d\\,]+)\$ sizes and \$(\d+)\$ large ones in fractions, \$(\d+)\$ states', s); nn = [int(x) for x in re.findall(r"\('\d+ \d+ \d+', (\d+)\)", ra)]; ok('near the edge: number of sizes and states', bool(q) and z(q.group(1)) == sum(nn) and z(q.group(2)) == 400 * len(re.search(r'for i in \(([\d, ]+)\)\]', ra).group(1).split(',')) and z(q.group(3)) == sum(int(x) for x in re.findall(r'\((\d+), \d\)', re.search(r'for n, i in \((.*?)\)\]', ra).group(1) + ')')), str(nn))
from gap import F as gapF, bound
e1 = re.search(r'\\\[\\frac1\{\(2n-1\)\\sqrt\{n\(n\+1\)\}\+\(2n\+1\)\\sqrt\{n\(n-1\)\}\}', s); ok('Theorem 5: formula as printed, and the same as (i)', bool(e1) and all(abs(gapF(n) - 1 / ((2 * n - 1) * sqrt(n * (n + 1)) + (2 * n + 1) * sqrt(n * (n - 1)))) < 1e-15 and abs(gapF(n) - bound(8 * n + 4, 8 * n - 4)) < 1e-12 for n in range(2, 60)))
lab = set(re.findall(r'\\label\{([^}]+)\}', s)); fam = [p for p in ('../door5/family.py', '../last-row/family.py') if os.path.exists(p)][0]; ns = {}; exec(open(fam, encoding='utf8').read(), ns); t = s[s.index('\\label{p:one}'):]; t = t[t.index('$v_0$ &'):]; rows = [[int(x) for x in re.findall(r'\$(-?\d+)\$', l)] for l in t.split('\\\\')[:3]]; ok('Proposition 22: the table is the one in the program', [r[:6] for r in rows] == [list(v) for v in ns['FAMILY'][1]] and [r[6:] for r in rows] == [list(v) for v in ns['FAMILY'][0]], rows[0])
t = s[s.index('\\label{p:one}'):]; Z = np.load(os.path.join(os.path.dirname(fam), 'numbers.npz')); ok('Proposition 22: 4961 sizes, corrections up to 17 only for odd m <= 57', '$4961$ sizes' in t and len(Z['m']) == 4961 and sorted(Z['m']) == list(range(41, 5002)) and [int(m) for m, z in zip(Z['m'], Z['z']) if z[11:].any()] == list(range(41, 58, 2)))
ok('references', not set(re.findall(r'\\(?:eq)?ref\{([^}]+)\}', s)) - lab)
print('all ok' if not bad else '%d BAD' % bad); sys.exit(bad)
