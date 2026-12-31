"""nodes.py LEVEL [lists] : the repaired bound at all pairs of T nodes and midpoints between them -> box/tab/U_LEVEL.pt (float32 [n, n, 1025], angles pi k / 1024, symmetric).
With 'lists' only the lists of cells for ./strs are written (to compute the strings elsewhere); names as in gram.py. Classes: A < .3 <= B <= 4 < C; the settings (f per class, na, nu, ns) per pair of classes are in LV."""
import sys,time; sys.path[:0]=['box/tab']; import numpy as np,torch,gram; from gram import *
LV={'a':dict(CC=((2,2),1024,8,1),CB=((2,1),1024,8,1),CA=((2,1),512,16,1),BB=((1,1),1024,16,1),BA=((1,1),512,32,1),AA=((1,1),256,64,12)),
    'f':dict(CC=((1,1),2048,8,1),CB=((1,.5),2048,16,1),CA=((1,.5),1024,32,1),BB=((.5,.5),2048,16,1),BA=((.5,.5),1024,32,2),AA=((.5,.5),512,64,12))}
NS=torch.load('T71.pt',weights_only=False,mmap=True)['NS']; PT=np.sort(np.r_[NS,(NS[1:]+NS[:-1])/2]); n=len(PT)          # even = node, odd = midpoint
cls=np.where(PT<.3,0,np.where(PT<=4,1,2)); G='ABC'; t0=time.time(); log=lambda *a:print('%5.0fs'%(time.time()-t0),*a,flush=True)
def plan(lv):          # (na,nu,ns,far) -> cells needed
    o={}
    for k,(f,na,nu,ns) in LV[lv].items():
        far='C' in k; 
        for c,ff in zip(k,f): o.setdefault((na,nu,ns,int(far)),set()).add((c,ff))
    return o
def cells_of(s): return [(c,f,int(i)) for c,f in sorted(s) for i in np.where(cls==G.index(c))[0]]
def mk(sh,s,run=True): L=cells_of(s); Z=Strings([cell(PT[i],f*h0(PT[i])) for c,f,i in L],*sh,run=run) if run else None; return L,Z
def up(v):          # values at 2 pi k / na -> 1025 angles; linear between nodes, maximum over neighbors if finer
    m=v.shape[-1]-1
    if m==1024: return v
    if m<1024: r=1024//m; w=torch.arange(1024)%r/r; i=torch.arange(1024)//r; o=v[...,i]*(1-w)+v[...,i+1]*w; return torch.cat([o,v[...,-1:]],-1)
    r=m//1024; p=torch.nn.functional.pad(v.reshape(-1,1,m+1),(r-1,r-1),value=-1e9); return torch.nn.functional.max_pool1d(p,2*r-1,r).reshape(*v.shape[:-1],1025)
if __name__=='__main__':
    lv=sys.argv[1]; pl=plan(lv)
    if len(sys.argv)>2:
        for sh,s in pl.items():
            c=np.array([cell(PT[i],f*h0(PT[i])) for _,f,i in cells_of(s)]); f=names(c,*sh,8,4,8); np.savetxt(f+'.txt',c,fmt='%.17g'); print(os.path.basename(f),*sh,len(c))
        sys.exit()
    U=torch.zeros(n,n,1025); S={}
    for sh,s in pl.items(): S[sh]=mk(sh,s); log('strings',sh,len(S[sh][0]),S[sh][1].log.strip().split('\n')[-1])
    BL=48
    for k,(f,na,nu,ns) in LV[lv].items():
        L,Z=S[na,nu,ns,int('C' in k)]; I=[j for j,(c,ff,_) in enumerate(L) if (c,ff)==(k[0],f[0])]; J=[j for j,(c,ff,_) in enumerate(L) if (c,ff)==(k[1],f[1])]; same=k[0]==k[1] and f[0]==f[1]
        pos=lambda j:(PT[L[j][2]]-Z.c[j,0])/(Z.c[j,1]-Z.c[j,0])
        for a in range(0,len(I),BL):
            for b in range(0,len(J),BL):
                if same and b>a: continue
                x,y=I[a:a+BL],J[b:b+BL]; M,l=Z.bound(x,Z,y); p=torch.tensor([pos(j) for j in x]).float(); q=torch.tensor([pos(j) for j in y]).float(); wt=torch.einsum('pi,qj->ijpq',torch.stack([1-p,p]),torch.stack([1-q,q])); v=up(torch.einsum('ijpqt,ijpq->ijt',M,wt)+l)
                gi,gj=[L[j][2] for j in x],[L[j][2] for j in y]; U[np.ix_(gi,gj)]=v; U[np.ix_(gj,gi)]=v.transpose(0,1)
        log('products',k,len(I),len(J))
    torch.save({'U':U,'PT':PT,'NS':NS},'box/tab/U_%s.pt'%lv); log('saved')
