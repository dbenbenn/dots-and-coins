"""gap.py STATE.pt DIR NAME.. : raises that Lean needs (DIR/need/NAME.i32, .json) against those of a state: Lean minus table, unit of T, over the angle"""
import sys,json,numpy as np,torch
st,D=sys.argv[1:3]; d=torch.load(st,weights_only=False,mmap=True); NS=d['NS']; SM,SX=d['SM'].numpy(),d['SX'].numpy()
for n in sys.argv[3:]:
    K=json.load(open(D+'/need/%s.json'%n)); v=np.fromfile(D+'/need/%s.i32'%n,np.int32).reshape(-1,1024)/65536-4; R={}          # -4: rz = 0 in the store means T = TT - 4 (mkstore.py)
    for (c,e,a,b),x in zip(K,v):
        s=max(1,int(SM[c,e])); z=(d['Z'][c,e] if s==1 else d['SZ'][int(SX[c,e])+a*s+b]).numpy(); R.setdefault((c,e),[]).append((x-z,x,z,x.max()>9000))
    for (c,e),l in R.items():
        g=np.array([q[0] for q in l if not q[3]]); print(n,(c,e),'r %.4g..%.4g s %.4g..%.4g'%(NS[c],NS[c+1],NS[e],NS[e+1]),'parts',len(l),'refused',sum(q[3] for q in l),'raise Lean %.2f table %.2f'%(np.mean([q[1].mean() for q in l if not q[3]]),np.mean([q[2].mean() for q in l if not q[3]])),'| Lean minus table: mean %.2f, 90 %% %.2f, max %.2f, min %.2f'%(g.mean(),np.quantile(g,.9),g.max(),g.min()) if len(g) else '')
