"""small.py T.pt START.pt SECONDS TAG : train3.py for the small distances only (sigma15-native, 30 December): only the rows of L of nodes <= FREE (.03) move, only triangles with a side below FREE count, so large steps (LR) do no harm elsewhere. An Adam step moves every number by at most LR: with the small steps of the last rounds the few numbers next to 0 never get where they must be."""
import os,re; s=open('box/tab/train3.py').read(); a,b=s.split("if __name__=='__main__':",1)
FR=float(os.environ.get('FREE','.03')); exec(a); _ok=ok; UP=float(nodes[nodes>FR][0])          # the free rows act up to the next node
def ok(C): return _ok(C)&(C.min(1).values<=UP)
mask0=mask.clone(); fm=torch.zeros(B+1); fm[1:B+1]=(nodes<=FR).float(); print('free nodes',nodes[nodes<=FR].tolist())
b=b.replace("L.grad=grad(p,w,Q)*mask[:,:,None]","L.grad=grad(p,w,Q)*mask[:,:,None]*fm[None,:,None]"); assert 'fm[None' in b
_smp=sample
def sample(N):          # half of them with a side drawn small
    C=_smp(N); k=len(C)//2; D=C[:k].clone(); D[:,0]=torch.where(rd(k)<.6,10**(-5+3.5*rd(k).double()),torch.where(rd(k)<.5,nodes[(rd(k)*(int((nodes<=FR).sum())+1)).long()].clamp(min=1e-5),UP*rd(k).double().clamp(min=1e-3))); D[:,2]=third(D[:,0],D[:,1]); E=10**(-4.5+3*rd(3*k,3).double()); E[:,2]=third(E[:,0],E[:,1]); F=.0011*rd(k,3).double(); F[:,2]=third(F[:,0],F[:,1]); f=rd(k)<.3; F[f,2]=F[f,0]+F[f,1]; X=torch.cat([C,D,E,F]); return X[ok(X)]
exec("if __name__=='__main__':"+b)
