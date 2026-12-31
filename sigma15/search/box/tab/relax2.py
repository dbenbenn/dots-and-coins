"""relax2.py DIR CERT GOAL "3 2 1.5" [SAMPLES] : lowers the levels of all pairs of T cells where the certificate CERT has room, with the raises at cheaper levels of alts.py (DIR/alt_CLASS_l.pt).
In each pass (divisor q) a pair takes the lowest level whose raise minus the present one is, at every angle step, at most (GOAL - Phi)/q for the least room over SAMPLES (4) random triangles of that pair and angle step; Phi is recomputed after each pass (q: the corners of a triangle share its room).
Writes the state (lev, sp, Z, sub, T). Only sampling: training, adapt2.py and the branch and bound come after it."""
import sys,os,glob,collections; ar=sys.argv[:]; import numpy as np,torch; sys.path[:0]=['box/tab']; from state import *; from kcost import cost; D,tag,GOAL=ar[1],ar[2],float(ar[3]); PASS=[float(x) for x in ar[4].split()]; NSM=int(ar[5]) if len(ar)>5 else 4; os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5'); torch.manual_seed(0); s=State(D); K=s.K; NS=torch.tensor(s.NS); AL=collections.defaultdict(dict)
for f in glob.glob(D+'/alt_*_*.pt'):
    l=int(f.split('_')[-1][:-3])
    for i,j,v in torch.load(f): AL[i,j][l]=v
print(len(AL),'pairs with cheaper levels'); cost(s.NS,s.lev,False)
for no,dv in enumerate(PASS):
    q={}; sys.argv=['x',D+'/T.pt',tag+'.pt','0','x']; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); torch.set_num_threads(int(os.environ.get('TH','8')))
    with torch.no_grad(): Q=q['L']*q['mask'][:,:,None]; M=Q@Q.transpose(1,2)
    P=torch.tensor([p for p in AL if s.lev[p]>min(AL[p])]); ch=collections.Counter(); neg=0
    with torch.no_grad():
        for a in range(0,len(P),32):
            p=P[a:a+32]; n=len(p); i,j=p[:,0],p[:,1]; g=lambda t:NS[t][:,None,None]+(NS[t+1]-NS[t])[:,None,None]*torch.rand(n,1024,NSM).double().mul(1.2).sub(.1).clamp(0,.999999); x,y=g(i),g(j); th=(torch.arange(1024)[None,:,None]+torch.rand(n,1024,NSM).double().mul(1.2).sub(.1).clamp(.001,.999))*np.pi/1024; z=torch.sqrt((x*x+y*y-2*x*y*torch.cos(th)).clamp(min=0)); R=torch.stack([x,y,z],-1).view(-1,3); m=((R[:,2]>=1e-3)&(R[:,2]<=56)).nonzero()[:,0]; Y=R[m]; e=q['ker'](Y,M)+q['lin'](Y); fx,fy=[((v_-NS[t][:,None,None])/(NS[t+1]-NS[t])[:,None,None]).expand(n,1024,NSM).reshape(-1) for v_,t in ((x,i),(y,j))]; I=i[:,None,None].expand(n,1024,NSM).reshape(-1); J=j[:,None,None].expand(n,1024,NSM).reshape(-1); k_=torch.arange(1024)[None,:,None].expand(n,1024,NSM).reshape(-1); r0=q['rz'](I[m],J[m],fx[m].float(),fy[m].float(),k_[m]); u=torch.full((len(R),),1e3); u[m]=((GOAL-e)/dv).float().clamp(min=0)+r0; u=u.view(n,1024,NSM); fx=fx.view(n,1024,NSM); fy=fy.view(n,1024,NSM)          # u: the largest raise allowed at each sample
            for b,(c,d_) in enumerate(p.tolist()):
                for l in sorted(AL[c,d_]):
                    if l>=s.lev[c,d_]: break
                    w=AL[c,d_][l].float(); m_=len(w); z_=w.amax((0,1)) if m_>1 else w[0,0]; at=z_[:,None] if m_==1 else w[(fx[b]*m_).long(),(fy[b]*m_).long(),torch.arange(1024)[:,None]]
                    if (at<=u[b]).all():
                        s.lev[c,d_]=s.lev[d_,c]=l; s.sp[c,d_]=s.sp[d_,c]=m_; s.Z[c,d_]=s.Z[d_,c]=z_; s.sub.pop((c,d_),0)
                        if m_>1: s.sub[c,d_]=w
                        ch[s.cl[c,d_]+str(l)]+=1; break
    del q; print('pass',dv,': %d of %d pairs lowered'%(sum(ch.values()),len(P)),dict(ch)); s.save(); s.table(); cost(s.NS,s.lev,no==len(PASS)-1)
