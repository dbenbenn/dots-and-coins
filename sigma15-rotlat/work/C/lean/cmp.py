"""cmp.py n z h single tol: Lean program PrK (native) against cell8.h"""
import sys,subprocess,time; sys.path.insert(0,'/home/claude/claude/disk42-search/fifteen/rotlat/C')
from loss8 import *
n=int(sys.argv[1]); z=float(sys.argv[2]); h=float(sys.argv[3]); sg=int(sys.argv[4]); tol=float(sys.argv[5])
L8.setO(d(tol),d(1e-3),d(.125),d(1.3))
p=pts(n,z); p[:,3]=z
t=time.time(); o=h8(p,h,sg); t8=time.time()-t
inp=''.join('%d %d %d %d %d %d %d\n'%(*[round(v*1e15) for v in (q[0],q[1],q[2],q[3],h)],sg*10**15,round(tol*1e15)) for q in p)
t=time.time(); r=subprocess.run(['/tmp/prc/prkt'],input=inp,capture_output=True,text=True); tl=time.time()-t
KU=1e4*3**.5/6; out=[]
for l in r.stdout.split('\n')[:n]:
    w=l.split(); out.append([float(x) for x in w[:6]] if len(w)>=6 else [np.nan]*6)
out=np.array(out)*KU/2**8
a=o[:,0]+o[:,5]; b=out[:,0]+out[:,5]
print('z %.3f h %g single %d: cell8 mean %.4f  lean mean %.4f  diff mean %.4f max %.4f min %.4f  none %d | us/cell cell8 %.0f lean %.0f'%(z,h,sg,np.nanmean(a),np.nanmean(b),np.nanmean(b-a),np.nanmax(b-a),np.nanmin(b-a),np.isnan(b).sum(),t8*1e6/n,tl*1e6/n))
if len(sys.argv)>6: 
    for i in range(min(n,10)): print(p[i].round(5), a[i].round(4), b[i].round(4))
dd=b-a; idx=np.argsort(-np.abs(np.nan_to_num(dd,nan=99)))[:8]
for i in idx: print(i, repr(p[i].tolist()), a[i].round(4), b[i].round(4))
r_=np.random.default_rng(5); u=r_.random((n,4))*2-1; u[::2]=np.sign(u[::2]); q=p+u*np.array([h,h,h/z,h]); q[:,3]=np.maximum(q[:,3],z-h)
if z>=2 and z-h<2: pass
rq=ref(q); ok=~np.isnan(out[:,0]); bl=out[:,0]+out[:,5]+(out[:,1:5]*u).sum(1); b8=o[:,0]+o[:,5]+(o[:,1:5]*u).sum(1)
print('soundness: min(lean bound - H) %.4f   min(cell8 bound - H) %.4f'%(np.nanmin(bl-rq),np.min(b8-rq)))
j=np.nanargmin(bl-rq); print(j, repr(p[j].tolist()), bl[j]-rq[j])
m=np.abs(rq)>1e-9; e=bl-rq
print('nonzero H: %d, min(lean-H) %.4f, negatives %d'%(m.sum(), np.nanmin(np.where(m,e,np.inf)), np.sum(e<-1e-4)))
k=np.argsort(np.nan_to_num(b-a))[:5]
for i in k:
    uu=r_.random((60,4))*2-1; uu[::2]=np.sign(uu[::2]); qq=p[i]+uu*np.array([h,h,h/z,h]); rr=ref(qq); bb=out[i,0]+out[i,5]+(out[i,1:5]*uu).sum(1)
    print('cell %d lean-cell8 %.3f: min over 60 points of (lean - H) %.4f, H in [%.2f, %.2f]'%(i,b[i]-a[i],(bb-rr).min(),rr.min(),rr.max()))
