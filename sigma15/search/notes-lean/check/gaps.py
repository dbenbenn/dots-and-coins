"""gaps.py: sizes of the gaps found on paper in exact/pair.py and exact/ends.cpp (see ../RESUME.md). Run from fifteen/: ./py lean/check/gaps.py
Old bound against repaired one, per pair of distance cells, 8-bit strings; units of pair.py (1e-4)."""
import sys,os,subprocess,ctypes,re; sys.path[:0]=['exact','box','.']; os.makedirs('/tmp/gaps15',exist_ok=True)
src=open('exact/ends.cpp').read(); a="D v=w*(S-m)*(S-m)/(4*S);"; assert a in src
fix=src.replace("auto kink=[&](D*d,D*g_,D wg,D z,D s,D w){","auto kink=[&](D*d,D*g_,D wg,D z,D s,D w){w/=2;").replace(a,"D v=w*(S-m)*(S+m)/(2*S)*2/2*2;"); open('/tmp/gaps15/e.cpp','w').write(fix.replace("D v=w*(S-m)*(S+m)/(2*S)*2/2*2;","D v=w*(S-m)*(S+m)/(2*S);"))
subprocess.check_call('g++ -O3 -march=native -shared -fPIC /tmp/gaps15/e.cpp -o /tmp/gaps15/e.so',shell=True)
import pair as P; from pair import *; NEW=ctypes.CDLL('/tmp/gaps15/e.so'); OLD=P.LIB
for L_ in (NEW,OLD): L_.settol(d(1e-3))
def cwf(lo,up): return P.cw(lo,up)
def s2fix(c,u0,u1,na,**kw):   # quarter tiles with the provable chord error (e(1-e)+l(1-l))/4
    X,wt=P.strings(c,u0,u1,na,**kw); Z,_=P.strings(c,u0,u1,4*na,**kw); lo,up,va=Z['lo'],Z['up'],Z['va']; w=X['w']*0; w3=w.clone(); sl=lambda v,j:sum(v.roll(-j-t,2) for t in range(4))/4
    for j in range(4):
        e_=(va.roll(-j,2)+va.roll(-j-4,2))/4; l=(torch.minimum(sl(lo,j),sl(lo,j+1))-e_).clamp(min=0); h=(torch.maximum(sl(up,j),sl(up,j+1))+e_).clamp(max=1); x,y=cw(l[...,::4],h[...,::4]); w=torch.maximum(w,x); w3=torch.maximum(w3,y)
    X['w'],X['w3']=w,w3; return X,wt
CS=[((2.004,2.004),1,512,16),((2.004,3.4681),1,512,16),((5.2955,3.4681),1,512,16),((1.2,.7),1,512,16),((3.1,2.6),1,512,16),((6.3,4.4),2,512,8),((.2,1.1),1,512,16),((14.01,2.3),4,512,4)]
print('pair | old total loss (max, median over angles) | covariance per cell of angles | quarter tiles | kink | all three: added loss, max and median')
for (r,s),f,na,nu in CS:
    cr,cs=cell(r,f*h0(r)),cell(s,f*h0(s)); kw=dict(far=max(r,s)>4,K=(2,1))
    def run(lib,s2): P.LIB=lib; globals_=P.bound.__globals__; sv=globals_['strings2']; globals_['strings2']=s2; M,L=P.bound(cr,cs,nu,na,8,**kw); globals_['strings2']=sv; return L
    o=run(OLD,P.strings2); q=run(OLD,s2fix); k=run(NEW,P.strings2); a=run(NEW,s2fix); T=lambda L:sum(L.values()).numpy(); cellcov=lambda L:(np.maximum(L['cov'].numpy(),np.roll(L['cov'].numpy(),-1))-np.minimum(L['cov'].numpy(),np.roll(L['cov'].numpy(),-1)))
    ex=T(a)-T(o)+cellcov(a); g=lambda v:'%.3f %.3f'%(v.max(),np.median(v)); print((r,s),'|',g(T(o)),'|',g(cellcov(o)),'|',g(T(q)-T(o)),'|',g(T(k)-T(o)),'|',g(ex),flush=True)
