"""scanreal.py E|J z RM : sup over r in [56,RM] (step .01, refined .001 at the best places) of S'(r) + pair(r,phi) (E: all phi) or S'(r)+S'(r')+pairs (J: r' = opp r z phi >= r)
with the series of parts B and C (data/one-series.txt, data/pair-<K>-<z>.txt), floating point, sampled"""
import sys,os,time
os.environ.setdefault('OPENBLAS_NUM_THREADS','2')
import numpy as np; from scipy.special import jv
sys.path.insert(0,'rotlat')
K=sys.argv[1]; z=float(sys.argv[2]); RM=float(sys.argv[3]); t0=time.time()
L=open('rotlat/data/one-series.txt').read().split('\n'); h=L[0].split(); n=int(h[2]); A=np.array([list(map(int,l.split())) for l in L[1:n+1]]); s0=int(h[1])/2**32; ks=2*np.pi*np.sqrt(A[:,0]/12); cs=A[:,1]/2**32
def J0(x): return np.sqrt(2/np.pi/x)*(np.cos(x-np.pi/4)*(1-9/128/x**2)+np.sin(x-np.pi/4)/8/x)
rf=np.arange(55.7,RM+4.1,.002); Sf=s0+np.concatenate([J0(np.outer(b,ks)).dot(cs) for b in np.array_split(rf,max(1,len(rf)//2000))])
S=lambda r: np.interp(r,rf,Sf)
D=np.array([list(map(int,l.split())) for l in open('rotlat/data/pair-%s-%.4f.txt'%(K,z)) if l.strip()]); c0=D[0,2]/2**24; D=D[1:]; assert (D[:,0]>0).all()
sh=np.unique(D[:,0]); M=D[:,1].max(); C=np.zeros((M+1,len(sh))); np.add.at(C,(D[:,1],np.searchsorted(sh,D[:,0])),D[:,2]/2**24); k=2*np.pi*np.sqrt(sh/12)
def pairs(r,ph):
    X=np.outer(r,k); a=J0(X); b=jv(1,X); G=np.zeros((len(r),M+1))
    for m in range(M+1): G[:,m]=a@C[m]; a,b=b,2*(m+1)/X*b-a
    return c0+G@np.cos(np.outer(np.arange(M+1),ph))
def tot(r,ph):
    P=pairs(r,ph); T=P+S(r)[:,None]
    if K=='J': T=T+S(np.sqrt(np.maximum(r[:,None]**2+z*z-2*r[:,None]*z*np.cos(ph)[None],0)))
    return T,P
ph=np.linspace(0 if K=='E' else np.pi*248/512,np.pi,721 if K=='E' else 501)
best=[]
for r in np.array_split(np.arange(56,RM,.01),int((RM-56)/2)):
    T,P=tot(r,ph)
    if K=='J': ok=np.sqrt(r[:,None]**2+z*z-2*r[:,None]*z*np.cos(ph)[None])>=r[:,None]-1e-9; T=np.where(ok,T,-99)
    i=np.unravel_index(T.argmax(),T.shape); best.append((T[i],r[i[0]],ph[i[1]],P.max()))
b=np.array(best); o=b[(-b[:,0]).argsort()[:4]]; fine=[]
for v,r,p,_ in o:
    rr=r+np.arange(-.012,.0121,.0005); pp=np.clip(p+np.arange(-.01,.0101,.0005),ph[0],np.pi); T,_=tot(np.maximum(rr,56),pp); i=np.unravel_index(T.argmax(),T.shape); fine.append((T[i],rr[i[0]],pp[i[1]]))
import json
al=json.load(open('rotlat/data/allow.json')); c=[x[2] for x in al[K] if x[0]-1e-9<=z<=x[1]+1e-9]; f=max(fine)
if not c: print(K,z,'no longer a cell; sup %.3f'%f[0]); sys.exit()
T=min(c); print('%s z %.4f: sup %.3f at r %.3f phi %.4f, allowed %.4f, margin %.3f'%(K,z,f[0],f[1],f[2],T,T-f[0]))
# separate maxima: S(r)+pair (joint) + sup of S beyond r, from the radius Rs on; tail (sum of the amplitudes) from R1 on
if K=='J':
    m=np.array([[r[0],(lambda t:(t[1]+S(r)[:,None]).max())(tot(r,ph))] for r in np.array_split(np.arange(56,RM,.02),int(RM-56))]); up=np.maximum.accumulate(m[::-1,1])[::-1]; sb=np.maximum.accumulate(Sf[::-1])[::-1]; q=up+np.interp(m[:,0],rf,sb)
    for d in (.03,.1): w=np.where(q<=T-d)[0]; print('   separate maxima with %.2f to spare from r = %s'%(d,'%.0f'%m[w[0],0] if len(w) else '> %g'%RM))
e1=(np.abs(cs)*np.sqrt(2/np.pi/ks)).sum(); e2=(np.abs(C)*np.sqrt(2/np.pi/k)).sum(); a=1 if K=='E' else 2; lim=a*s0+c0; print('   limit of the series %.3f, amplitudes S %.2f pair %.2f: tail from R1 = %.0f   (%.0fs)'%(lim,e1,e2,((a*e1+e2)/(T-lim))**2,time.time()-t0),flush=True)
