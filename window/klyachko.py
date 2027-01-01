"""The theorem of the first note, tested against lists that were printed in 2004.     python klyachko.py 0409113.pdf

A. Klyachko, "Quantum marginal problem and representations of the symmetric group", arXiv:quant-ph/0409113, prints all linear
inequalities for the eigenvalues of a qubit A, a system B with R levels and the two together, for R = 3 (Section A.3.1, 41 lines) and
R = 4 (Section A.3.2, 234 lines). A pure state on 2 x R x S is the case in which AB has at most S eigenvalues that are not 0, and these
are the eigenvalues of C. So his lists say how small the product of the two ratios (largest eigenvalue / smallest eigenvalue) of B and of
C can be. This program reads the lists from the PDF, computes that number and compares it with the theorem. It does the same for the
formula with the purities, variant (b) in Section 3 of the note, which Lean has not checked.

Get the PDF from https://arxiv.org/pdf/quant-ph/0409113 first. Needs numpy, scipy and pypdf, takes a few seconds.
"""
import re
import sys
import numpy as np
from pypdf import PdfReader
from scipy.optimize import linprog, minimize

def printed_lists(path):
    text = "\n".join(page.extract_text() for page in PdfReader(path).pages[32:])
    a, b, c = text.index("A.3.1."), text.index("A.3.2."), text.index("A.4. System")
    return text[a:b], text[b:c]

def read(text, R):
    """every line as a vector v with v . (eigenvalues of A, of B, of AB) <= 0"""
    column, found = {"µ": 0, "μ": 0, "λ": 2, "ν": 2 + R}, []
    for line in text.split("\n"):
        if "≤" not in line:
            continue
        left, right = line.rstrip("., ").split("≤")
        v = np.zeros(2 + 3 * R)
        for part, factor in ((left, 1), (right, -1)):
            part = part.replace(" ", "").replace("−", "-")
            terms = re.findall(r"([+-]?)(\d*)([µμλν])(\d)", part)
            assert "".join(map("".join, terms)) == part, line
            for sign, number, letter, index in terms:
                v[column[letter] + int(index) - 1] += factor * (-1 if sign == "-" else 1) * int(number or 1)
        assert v[:2].sum() == v[2:2 + R].sum() == v[2 + R:].sum() == 0, line
        found.append(v)
    return found

def eigenvalues(rho):
    return np.linalg.eigvalsh(rho)[::-1]

def excess(lines, R, tries=1500):
    """random pure states have to obey every line; returns the largest value of the left side minus the right side"""
    rng, worst = np.random.default_rng(5), -np.inf
    for S in range(R, 2 * R + 1):
        for _ in range(tries):
            psi = rng.normal(size=(2, R, S)) + 1j * rng.normal(size=(2, R, S))
            psi *= np.exp(2 * rng.random() * rng.normal(size=(2, R, S)) + 2 * rng.random() * rng.normal(size=(1, R, 1)))
            psi /= np.linalg.norm(psi)
            x = np.concatenate([eigenvalues(np.einsum("abc,xbc->ax", psi, psi.conj())),
                                eigenvalues(np.einsum("abc,axc->bx", psi, psi.conj())),
                                eigenvalues(np.einsum("abc,abx->cx", psi, psi.conj())), np.zeros(2 * R - S)])
            worst = max(worst, max(v @ x for v in lines))
    return worst

def smallest_product(lines, R, S, ratio_b):
    """ratio_b is allowed for B. How small can the ratio of C be? For a fixed number t this is a linear program, so t can be bisected."""
    N, B, C = 2 + 3 * R, 2, 2 + R
    def at_least(i, j):
        v = np.zeros(N); v[i], v[j] = -1, 1
        return v
    order = [at_least(i, i + 1) for i in range(N - 1) if i not in (1, 1 + R)]
    ones = [np.concatenate([np.full(2, a), np.full(R, b), np.full(2 * R, c)]) for a, b, c in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    zero = [np.eye(N)[C + k] for k in range(S, 2 * R)]
    def possible(t):
        b, c = np.zeros(N), np.zeros(N)
        b[B], b[B + R - 1], c[C], c[C + S - 1] = 1, -ratio_b, 1, -t
        A = np.array(lines + order + [b, c])
        return linprog(np.zeros(N), A_ub=A, b_ub=np.zeros(len(A)), A_eq=np.array(ones + zero), b_eq=[1] * 3 + [0] * len(zero),
                       bounds=[(0, 1)] * N, method="highs").status == 0
    low, high = 1.0, 100.0
    if possible(1 + 1e-9):
        return ratio_b
    while high / low > 1 + 1e-8:
        middle = (low * high) ** 0.5
        low, high = (low, middle) if possible(middle) else (middle, high)
    return ratio_b * high

def smallest_purity(lines, R, S):
    """the smallest value of max(R Tr rho_B^2, S Tr rho_C^2) that the list allows; a convex problem"""
    m = 2 + R + S                                                                     # the eigenvalues of A, B, C; the last unknown is t
    L = np.array(lines)[:, :m]
    order = np.array([np.eye(m)[i] - np.eye(m)[i + 1] for i in range(m - 1) if i not in (1, 1 + R)] + [np.eye(m)[m - 1]])
    split = lambda x: (x[:2], x[2:2 + R], x[2 + R:m])
    rules = [{"type": "ineq", "fun": lambda x: np.concatenate([-L @ x[:m], order @ x[:m]])},
             {"type": "eq", "fun": lambda x: np.array([part.sum() - 1 for part in split(x)])},
             {"type": "ineq", "fun": lambda x: np.array([x[m] - R * (split(x)[1] ** 2).sum(), x[m] - S * (split(x)[2] ** 2).sum()])}]
    rng, best = np.random.default_rng(1), np.inf
    for _ in range(4):
        start = np.concatenate([np.sort(rng.dirichlet(np.full(k, 4.0)))[::-1] for k in (2, R, S)] + [[2.0]])
        found = minimize(lambda x: x[m], start, jac=lambda x: np.eye(m + 1)[m], constraints=rules, method="SLSQP", options={"maxiter": 600, "ftol": 1e-14})
        if found.success:
            best = min(best, found.fun)
    return best

if __name__ == "__main__":
    for R, text in zip((3, 4), printed_lists(sys.argv[1])):
        lines = read(text, R)
        print(f"R = {R}: {len(lines)} inequalities read. {(R + 1) * 1500} random states obey all of them (largest excess {excess(lines, R):.0e}).")
        for S in range(R, 2 * R + 1):
            n = 0 if S == R else R // (S - R)
            on_a_rung = S == R or R % (S - R) == 0
            theorem = 1.0 if on_a_rung else (n + 1) ** 2 / (n * (n + 2))
            ways = [1.0] if on_a_rung else np.linspace(1, theorem, 7)
            found = [smallest_product(lines, R, S, s) for s in ways]
            r, a, b = R / S, n / (n + 1), (n + 1) / (n + 2)
            formula = 1.0 if on_a_rung else 1 + (r - a) * (b - r) / (r + (a * b) ** 0.5) ** 2
            print(f"   2 x {R} x {S}   his list: {min(found):.6f} to {max(found):.6f}   the theorem: {theorem:.6f}"
                  f"      purities, his list: {smallest_purity(lines, R, S):.8f}   formula (b): {formula:.8f}")
