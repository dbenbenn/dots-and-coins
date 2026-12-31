"""tstr4.py N "na,nu,ns" F [DM P] : the four single claims found false by sigma15-native (28 December), on random cells; each one in the old and the repaired form: largest excess over the claim (<= 0: holds).
1+2: size of the second side's digits, shifted by any delta, that the released errors rs multiply; 3: step of these digits; 4: standard deviation of E = D + t N, on the tile (w) and on the tile shifted by any delta (wy), against thin cells (radius r) with 16 times as many tiles.
OLD=1: strings of the old strs2.cpp (/tmp/strs2.old.so) for claim 4."""
import sys,os; sys.path[:0]=['box/tab']; import numpy as np; import gram2; from gram2 import *
A=sys.argv; na,nu,ns=eval(A[2]); F0=float(A[3]); DM,PN=(int(A[4]),int(A[5])) if len(A)>4 else (5,8); NEW=HERE+'/strs2'; OB='/tmp/strs2.old' if 'OLD' in os.environ else NEW; rng=np.random.default_rng(int(os.environ.get('SEED','0'))); Q=2.**11; res={}
def st(prog,cells,n,P,D_):          # strings of all bins at some cells: [cells, strings, fields, n]
    import tempfile,subprocess
    with tempfile.TemporaryDirectory() as t: np.savetxt(t+'/c',cells,fmt='%.17g'); subprocess.run([prog,t+'/c',t+'/o',*map(str,(n,nu,ns,0,TH,P,D_,11))],check=True,capture_output=True); return np.fromfile(t+'/o',np.int16).reshape(len(cells),-1,NF,n).astype(np.float64)/Q
SL=[slist(b,nu,ns,0) for b in range(nu)]; of=np.r_[0,np.cumsum([len(x) for x in SL])]
def rec(k,ex,*w):
    if k not in res or ex>res[k][0]: res[k]=(round(float(ex),5),)+w
XS=[2.0,3.4641,1.7,4.1,.6,5.2,2.9,.15,7.1,1.05,.02,9.0]; XS=(XS+[float(np.exp(x)) for x in rng.uniform(np.log(.02),np.log(12),max(0,int(A[1])-12))])[:int(A[1])]; r1=lambda x,k:np.roll(x,-k,-1)
for x in XS:
    a,b=cell(x,F0*h0(x)); q=int(rng.integers(nu)); sl=SL[q]; o=st(OB,[(a,b)],na,PN,DM)[0][of[q]:of[q+1]]; ok=np.ones(len(sl),bool)
    m0,m1,ec=o[:,0],o[:,1],o[:,12]; e1=r1(ec,1)-ec; new3=np.maximum(abs(r1(m0,1)-m0),abs(r1(m1,1)-m1))+np.maximum(abs(r1(e1,1)-e1),abs(e1-r1(e1,-1))); new6=np.maximum(abs(m0),abs(m1))+np.maximum(abs(e1),abs(r1(e1,-1)))
    for dl in np.linspace(0,1,9):          # the bound is linear between the angles k and k + 1, so claims at tile j are (1 - dl) c_j + dl c_{j+1}
        for t in (0,.3,1):
            m=(1-t)*m0+t*m1; h=(1-dl)*m+dl*r1(m,1)+e1; li=lambda c:(1-dl)*c+dl*r1(c,1)
            for n,c in (('1+2 old',o[:,6]),('1+2 new',new6)): rec(n,(abs(h)-li(c))[ok].max(),round(x,3))
            for n,c in (('3 old',o[:,3]),('3 new',new3)): rec(n,(abs(r1(h,1)-h)-li(c))[ok].max(),round(x,3))
    for u in np.r_[rng.uniform(0,1,3),.5]:          # thin cell: true digits of 1/16 tiles; N and D are 0 or 1 and never both 1, E^2 = D + t^2 N
        r=a+u*(b-a); K=int(os.environ.get("K","16")); p=st(NEW,[(r,r+1e-9)],na*K,1,DM+1)[0][of[q]:of[q+1]]
        for i,(ty,l) in enumerate(sl):
            if ty or not ok[i]: continue
            j=int(np.where((sl[:,0]==1)&(sl[:,1]==l))[0][0]); tv=TV[l//ns]; D_,N_=[np.cumsum(np.r_[0,np.tile(p[k,0],2)]) for k in (i,j)]; s=np.arange(na)*K
            for g in range(0,K+1): X,Y=[(c[s+g+K]-c[s+g])/K for c in (D_,N_)]; X,Y=X.clip(0,1),Y.clip(0,1); sd=np.sqrt(np.maximum(0,X+tv*tv*Y-(X+tv*Y)**2)); g==0 and rec('4 w',(sd-o[i,8]).max(),round(x,3)); rec('4 wy',(sd-o[i,11]).max(),round(x,3))
print((na,nu,ns,F0),{k:res[k] for k in sorted(res)},flush=True)
