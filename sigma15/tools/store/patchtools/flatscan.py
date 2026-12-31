"""flatscan.py T.pt CERT OUT.hard.npz [LEVEL -.1] [STEP .015] : grid over flat triangles (a = b + c - d, small d) and over those with a side at the contact distance 2; those above LEVEL -> OUT (key C)"""
import sys,os,numpy as np,torch; A=sys.argv; torch.set_num_threads(int(os.environ.get('TH','8'))); os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5'); os.environ['FARX']='0'
lv=float(A[4]) if len(A)>4 else -.1; h=float(A[5]) if len(A)>5 else .015; sys.argv=['x',A[1],A[2],'0','x']; q={}; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); hi=float(q['NS'][-1])-1e-6; O=[]; n=0
def go(R,tag):
    global n
    R=R[(R.max(1)[0]<hi)&(R.min(1)[0]>.0005)]; n+=len(R); m=-9.
    for k in range(0,len(R),200000):
        with torch.no_grad(): r=R[k:k+200000]; v=(q['ker'](r)+q['lin'](r))
        m=max(m,float(v.max())); w=v>lv; O.append(torch.cat([r[w],v[w][:,None].to(r.dtype)],1))
    return m
g=torch.arange(.3,hi,h,dtype=torch.float64); top={}
for d in (1e-5,3e-4,.002,.006,.015,.04,.1,.25):
    m=-9.
    for b in g.split(200): B,C=torch.meshgrid(b,g,indexing='ij'); w=C<=B; B,C=B[w],C[w]; m=max(m,go(torch.stack([B+C-d*torch.minimum(torch.ones_like(C),C),B,C],1),d))
    top[d]=round(m,3)
gb=torch.arange(2.,hi,.0078,dtype=torch.float64); e=torch.arange(0.,2.,.0078,dtype=torch.float64)
for c in (2.,2.0003,2.001,2.003,2.008,2.015):
    B,E=torch.meshgrid(gb,e,indexing='ij'); top['c%g'%c]=round(go(torch.stack([(B+E).ravel(),B.ravel(),torch.full((B.numel(),),c,dtype=torch.float64)],1),c),3)
O=torch.cat(O).numpy(); O=O[np.argsort(-O[:,3])]; print(n,'triangles; largest by d',top,'; above',lv,':',len(O))
if len(O)>150000: O=O[np.r_[0:75000,np.random.default_rng(0).choice(np.arange(75000,len(O)),75000,False)]]
np.savez(A[3],C=O[:,:3])
