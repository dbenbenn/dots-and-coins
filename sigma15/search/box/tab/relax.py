"""relax.py DIR CERT GOAL CLASS [SAMPLES] : lowers the level of pairs of T cells of CLASS where the certificate CERT has room: a cheaper level (DIR/alt_CLASS_l.pt, alts.py) is taken if at every angle step its raise minus the present one is at most the room GOAL - Phi (least over SAMPLES (4) random triangles of that pair and angle step), divided by the number of corners of the triangle in the class.
Writes DIR/lev.npy, Z.pt, sub.pt (state.py) and T.pt; prints the hours of products before and after. Sampling only: the final check is the branch and bound."""
import sys,os,glob; ar=sys.argv[:]; import numpy as np,torch; sys.path[:0]=['box/tab']; from state import *; from kcost import nst; D,tag,GOAL,c=ar[1],ar[2],float(ar[3]),ar[4]; NSM=int(ar[5]) if len(ar)>5 else 4; q={}; sys.argv=['x',D+'/T.pt',tag+'.pt','0','x']; os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5'); exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); torch.set_num_threads(int(os.environ.get('TH','8'))); s=State(D); NS=torch.tensor(s.NS); K=s.K; CL=torch.tensor(s.cl==c); torch.manual_seed(0)
with torch.no_grad(): Q=q['L']*q['mask'][:,:,None]; M=Q@Q.transpose(1,2)
def room(P):          # least room at the pairs P [n, 2], per angle step
    o=torch.full((len(P),1024),1e3)
    with torch.no_grad():
        for a in range(0,len(P),32):
            p=P[a:a+32]; n=len(p); i,j=p[:,0],p[:,1]; f=lambda t:(NS[t][:,None,None]+(NS[t+1]-NS[t])[:,None,None]*torch.rand(n,1024,NSM).double().mul(1.2).sub(.1).clamp(0,.999999)); x,y=f(i),f(j); th=(torch.arange(1024)[None,:,None]+torch.rand(n,1024,NSM).double().clamp(.001,.999))*np.pi/1024; z=torch.sqrt((x*x+y*y-2*x*y*torch.cos(th)).clamp(min=0)); R=torch.stack([x,y,z],-1).view(-1,3); g=(R[:,2]>=1e-3)&(R[:,2]<=56); v=torch.full((len(R),),-1e3); w=g.nonzero()[:,0]; Y=R[w]; e=q['ker'](Y,M)+q['lin'](Y); t=(torch.searchsorted(NS,Y.contiguous(),right=True)-1).clamp(0,K-1); nc=(CL[t[:,0],t[:,1]].int()+CL[t[:,1],t[:,2]].int()+CL[t[:,0],t[:,2]].int()).clamp(min=1); r=(GOAL-e)/nc; u=torch.full((len(R),),1e3); u[w]=r.float(); o[a:a+32]=u.view(n,1024,NSM).amin(-1)
    return o
def hours(L): 
    t=0
    for l in range(len(LAD[c])):
        m=np.tril((s.cl==c)&(L==l)); st=LAD[c][l]; n,k=s.g.count(st[0]),s.g.count(st[9] if len(st)>9 else st[0]); i,j=np.where(m); t+=(n[i]*k[j]).sum()*nst(st[2],st[3],st[6])*12e-4*(st[1]/512)**1.15/3600
    return t
L=s.lev.copy(); AL={int(f.split('_')[-1][:-3]):torch.load(f) for f in glob.glob(D+'/alt_%s_*.pt'%c)}; done=set(); R=None; ch={}; allp=sorted({(int(i),int(j)) for a in AL.values() for i,j in a[0]}); P=torch.tensor(allp); R=room(P); at={p:n for n,p in enumerate(allp)}; print(c,len(allp),'pairs; room: median over the pairs of the least over the angle %.2f'%R.amin(1).median(),flush=True)
for l in sorted(AL):
    p,v=AL[l]
    for n,(i,j) in enumerate(p.tolist()):
        if (i,j) in ch or s.lev[i,j]<=l: continue
        w=v[n].float()
        if ((w-s.Z[i,j]).clamp(min=0)<=R[at[i,j]]).all(): ch[i,j]=(l,w)
h0_=hours(L)
for (i,j),(l,w) in ch.items(): L[i,j]=L[j,i]=l; s.lev[i,j]=s.lev[j,i]=l; s.sp[i,j]=s.sp[j,i]=1; s.Z[i,j]=s.Z[j,i]=w; s.sub.pop((i,j),0)
import collections; print('%d pairs lowered:'%len(ch),dict(collections.Counter(l for l,_ in ch.values())),'products %.1f h -> %.1f h'%(h0_,hours(L)),flush=True)
if 'DRY' not in os.environ: s.save(); s.table()
