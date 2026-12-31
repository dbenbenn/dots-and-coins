"""shape.py T.pt OUT.pt : T plus the picture of Lean's losses measured on 29 December (lean/native/store/cols): BASE per class, TAN more if a cell touches a tangency, and a peak at small angles (steps 0-7, 8-31, 32-127) where the two distances nearly agree (full at gap 0, none from gap .025 on)"""
import sys,os,shutil; a=sys.argv; import numpy as np,torch; exec([l for l in open('box/tab/grid.py') if l.startswith('def cls')][0])
BASE=eval(os.environ.get('BASEX','{}')); TAN=dict(**{"CB":.5,"CC":.05,**eval(os.environ.get("TANX","{}"))}); PEAK=dict(BA=(.5,.5,.1),AA=(.3,.3,.05),CB=(.5,.5,.05),CC=(.7,.6,.05)); NEAR={}          # columns of 01:42: after graded cells everywhere but CB with s at 2 and 2 sqrt 3
tang=np.array([2,3.4641,4,5.2915,6.9282,7.2111,8.7178,2.2325])
d=torch.load(a[1],weights_only=False); NS=np.asarray(d['NS'],float); K=len(NS)-1; Z=d['Z']=d['Z'].float(); SZ=d['SZ']=d['SZ'].float(); SX,SM=d['SX'].numpy(),d['SM'].numpy(); tc=np.array([((tang>=NS[k]-1e-3)&(tang<=NS[k+1]+1e-3)).any() for k in range(K)])
if os.environ.get('CC')=='new': PEAK['CC']=(.2,2.2,.2,.05)          # sample1 (29 December): the peak of CC sits at steps 2-7
P={c:torch.tensor(np.r_[np.full(8,p[0]),np.full(24,p[1]),np.full(96,p[2]),np.zeros(896)] if len(p)==3 else np.r_[np.full(2,p[0]),np.full(6,p[1]),np.full(24,p[2]),np.full(96,p[3]),np.zeros(896)]).float() for c,p in PEAK.items()}; WG=lambda c:.06 if len(PEAK[c])==4 else .025; near=torch.zeros(1024); near[:128]=1; n=0
GR=lambda r:float(np.clip(np.log(r/.02)/np.log(5),0,1))          # below .02 T itself already has what Lean needs, from .1 on the full peak is missing
def add(c,t,gap,r): return None if c=='A0' else (BASE.get(c,0)+(TAN.get(c,0) if t else 0),min(1,2*max(0,1-gap/WG(c)))*GR(r) if len(PEAK.get(c,()))==4 else max(0,1-gap/.025)*GR(r) if c in PEAK else 0,NEAR.get(c,0) if gap<.1 else 0)
LV=np.load('box/tab/g3/lev.npy')
def rule2(c,l,s):
    if l>=3 and c in('CB','CC','CA','DC'): return dict(CB=-.25,CC=-.1,CA=-.1,DC=-.12)[c]          # the finer levels lie lower (sample 2, complete)
    if c=='BB' and l==2: return .02
    return rule2a(c,l,s)
def rule2a(c,l,s):          # RULE=2: samples 1 and 2 (29 December) minus g7, instead of BASE: by class, level and the smaller distance s
    if c=='DE': return .16 if l<=2 else -.05
    if c=='DD': return .14 if l<=2 else -.11
    if c=='DC': return .4 if 2.12<=s<2.45 else .18 if 2.45<=s<3.4 else .04 if s<5 else -.03
    if c=='CC': return .13
    if c=='BB': return -.07 if l<=1 else 0
    if c=='BA': return .03
    if c=='CA': return .4 if s>=.0019 else -.1
    if c=='AA': return .12
    return 0
HOTR=((1.985,2.006,2.85,1.14),(3.444,3.4841,1.94,.8),(3.994,4.006,.7,.4))          # HOTS=1: r next to a touching distance and s < .002 / < .03: the outliers of sample 2 as a pattern
if os.environ.get('RULE')=='2': _add=add; add=lambda c,t,gap,r,l=0,s=9: None if c=='A0' else (lambda e:(rule2(c,l,s)+(TAN.get(c,0) if t else 0),*e[1:]))(_add(c,t,gap,r))
else: _add2=add; add=lambda c,t,gap,r,l=0,s=9: _add2(c,t,gap,r)
def hot(r,s):
    if 'HOTS' not in os.environ: return 0
    for a,b,x,y in HOTR:
        if a<=r<b and s<.03: return x if s<.0019 else y
    return 0
def row(c,e): x=torch.full((1024,),float(e[0])); return x+(P[c]*e[1] if e[1] else 0)+near*e[2]
for i in range(K):
    for j in range(i+1):
        c=cls(NS[i],NS[j]); t=tc[i] or tc[j]; g=max(0,NS[i]-NS[j+1]); L=(int(LV[i,j]),NS[j]); e=add(c,t,g,NS[i+1],*L)
        if e is not None: e=(e[0]+hot(NS[i],NS[j]),*e[1:])
        if e is None or not any(e): continue
        x=row(c,e); Z[i,j]+=x
        if i!=j: Z[j,i]+=x
        m=int(SM[i,j]); s=int(SX[i,j])
        if s>=0 and m>1:
            hr,hs=(NS[i+1]-NS[i])/m,(NS[j+1]-NS[j])/m
            for p in range(m):
                for q in range(m): r,u=NS[i]+p*hr,NS[j]+q*hs; SZ[s+p*m+q]+=hot(NS[i],NS[j])+row(c,add(c,t,max(0,r-u-hs,u-r-hr),max(r+hr,u+hs),*L)); n+=1
torch.save(d,a[2]); z=a[1]+'.side.npz'; shutil.copy(z,a[2]+'.side.npz'); print('parts',n)
