"""tiny.py T.pt CERT OUT.hard.npz [LEVEL -.22] [N 200000] : shapes of triangles with largest side about .001, those above LEVEL -> OUT (weight for the thin piece (1, 0, 0) of Lean's check)"""
import sys,os,numpy as np,torch; A=sys.argv; torch.set_num_threads(8); os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5'); os.environ['FARX']='0'; lv=float(A[4]) if len(A)>4 else -.22; N=int(A[5]) if len(A)>5 else 200000
sys.argv=['x',A[1],A[2],'0','x']; q={}; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); g=torch.Generator().manual_seed(5); O=[];V=[]
for k in range(20):
    a=1e-3*(.99999+.004*torch.rand(200000,generator=g,dtype=torch.float64)*(torch.rand(200000,generator=g)<.7)); b=a*(.5+.5*torch.rand(200000,generator=g,dtype=torch.float64)); e=torch.rand(200000,generator=g,dtype=torch.float64); c=(a-b)+(2*b-a).clamp(min=0)*torch.where(torch.rand(200000,generator=g)<.5,e**4,e); c=torch.minimum(c,b).clamp(min=1e-6); R=torch.stack([a,b,torch.maximum(c,a-b+1e-10)],1)
    with torch.no_grad(): v=q['ker'](R)+q['lin'](R)
    O.append(R);V.append(v)
R=torch.cat(O).numpy(); v=torch.cat(V).numpy(); print('largest %.3f'%v.max(),'above -.13 -.15 -.2:',[(v>t).sum() for t in (-.13,-.15,-.2)],'of',len(v)); k=np.argsort(-v)[:5]; print((R[k]*1e3).round(4).tolist()); w=np.nonzero(v>lv)[0]; w=np.random.default_rng(0).permutation(w)[:N]; np.savez(A[3],C=R[w]); print(len(w))
