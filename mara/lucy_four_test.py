# Independent test of "When four is forced": perfect states found from random starts (not built from Mara's formula), then only quantities that no local turn can change.
import numpy as np, itertools, sys
from scipy.optimize import minimize
rng=np.random.default_rng(20261230)
def cuts(d):
    N=int(np.prod(d)); out=[]
    for k in (1,2):
        for S in itertools.combinations(range(4),k):
            if int(np.prod([d[i] for i in S]))**2<=N: out.append(S)
    return out
def fg(v,d,C):
    n=len(v)//2; x=(v[:n]+1j*v[n:]).reshape(d); f=0; g=np.zeros(d,complex)
    for S in C:
        R=[i for i in range(4) if i not in S]; p=list(S)+R; A=x.transpose(p); s=A.shape; k=int(np.prod(s[:len(S)])); M=A.reshape(k,-1); D=M@M.conj().T-np.eye(k)/k; f+=np.vdot(D,D).real; g+=(4*D@M).reshape(s).transpose(np.argsort(p))
    return f,np.concatenate([g.real.ravel(),g.imag.ravel()])
def find(d):
    C=cuts(d); n=int(np.prod(d))
    while True:
        r=minimize(fg,rng.normal(size=2*n)/n**.5,(d,C),jac=True,method='L-BFGS-B',options=dict(maxiter=4000,ftol=1e-30,gtol=1e-14))
        if r.fun<1e-20: return (r.x[:n]+1j*r.x[n:]).reshape(d)
        fails[d]=fails.get(d,0)+1
def spectrum(x):   # K = sum_i |v_i v_i><v_i v_i| on C x C, from P alone: trace of (P x P) with AB and A'B' swapped
    a,b,c,e=x.shape; P=4*np.einsum('abcd,efgd->abcefg',x,x.conj()).reshape(4*c,4*c).reshape(4,c,4,c); K=np.einsum('icjd,jeif->cedf',P,P).reshape(c*c,c*c); return np.sort(np.linalg.eigvalsh(K))[::-1]
fails={}
for c,want in ((3,[4/3,8/9,8/9,8/9]),(4,[1,1,1,1])):
    w=0
    for _ in range(60): s=spectrum(find((2,2,c,4))); w=max(w,abs(s[:4]-want).max(),abs(s[4:]).max())
    print('2x2x%dx4: 60 states from random starts, same shape every time, off by at most %.0e'%(c,w))
S=[spectrum(find((2,2,2,4)))[:3] for _ in range(20)]; print('2x2x2x4: first number between %.3f and %.3f, so many different ones'%(min(s[0] for s in S),max(s[0] for s in S)))
# mirror systems
for c,n in ((3,8),(4,12)):
    w=0
    for _ in range(12):
        x=find((2,2,c,n)); P=np.eye(4*c)-n*np.einsum('abcd,efgd->abcefg',x,x.conj()).reshape(4*c,4*c); l,U=np.linalg.eigh(P); y=(U[:,l>.5]).reshape(2,2,c,4)/2; s=spectrum(y); w=max(w,abs(s[:4]-([4/3,8/9,8/9,8/9] if c==3 else [1]*4)).max())
    print('2x2x%dx%d: 12 states, the same shape behind them, off by at most %.0e'%(c,n,w))
# rotations: one of them carries the share p, the others are free
def rot(q): w,x,y,z=q; return np.array([[1-2*(y*y+z*z),2*(x*y-z*w),2*(x*z+y*w)],[2*(x*y+z*w),1-2*(x*x+z*z),2*(y*z-x*w)],[2*(x*z-y*w),2*(y*z+x*w),1-2*(x*x+y*y)]])
def rest(v,p,k):
    q=v[:4*k].reshape(k,4); q=q/np.linalg.norm(q,axis=1)[:,None]; w=v[4*k:]**2; w=(1-p)*w/w.sum(); return np.linalg.norm(p*np.eye(3)+sum(a*rot(b) for a,b in zip(w,q)))
for p in (.25,.3,.4,.6,.8):
    best=min(minimize(rest,rng.normal(size=5*k),(p,k),method='BFGS').fun for k in (3,4,5) for _ in range(3)); print('one rotation carries %.2f: smallest remainder found %.5f, Mara says %.5f'%(p,best,max(0,(4*p-1)/3**.5)))
print('failed starts',fails)
