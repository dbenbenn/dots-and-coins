"""wts.py DIR CERT [TEMP] : which raises hold up the largest Phi: softmax weights (TEMP, default .05) of the hard set; per class and level of the corners: weight, weighted raise (= how much the largest Phi falls if these raises vanish, to first order), number of pairs of T cells and hours of products of that level now and one level up; and the heaviest families of triangles"""
import sys,os,collections; import numpy as np,torch; A_=sys.argv[:]; sys.path[:0]=['box/tab']; from grid import *; from kcost import nst; D,tag=A_[1:3]; TE=float(A_[3]) if len(A_)>3 else .05; q={}; sys.argv=['x',D+'/T.pt',tag+'.pt','0','x']; os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5'); exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); torch.set_num_threads(int(os.environ.get('TH','4')));
R=torch.tensor(np.load(tag+'.hard.npz')['C']); NS=q['NS']; K=len(NS)-1; L=np.load(D+'/lev.npy')
with torch.no_grad(): v=torch.cat([q['ker'](x)+q['lin'](x) for x in R.split(4000)]).numpy()
C=R.numpy(); w=np.exp((v-v.max())/TE); w/=w.sum(); f=lambda x:np.clip(np.searchsorted(NS,x,'right')-1,0,K-1); print('largest %.3f; softmax value %.3f; effective number of triangles %.0f'%(v.max(),(w*v).sum(),1/(w*w).sum()))
W=collections.defaultdict(float); Z=collections.defaultdict(float); PR=collections.defaultdict(set); tot=np.zeros(len(v))
for a in range(3):
    x,y,z=C[:,(a+1)%3],C[:,(a+2)%3],C[:,a]; t=np.arccos(np.clip((x*x+y*y-z*z)/(2*x*y),-1,1)); k=np.minimum((t/np.pi*1024).astype(int),1023); i,j=f(x),f(y); p=lambda u,c:torch.tensor(((u-NS[c])/(NS[c+1]-NS[c])).clip(0,1)).float(); T=torch.tensor; r=q['rz'](T(i),T(j),p(x,i),p(y,j),T(k)).numpy(); tot+=r
    for n in np.where(w>1e-7)[0]: c=(cls(NS[max(i[n],j[n])],NS[min(i[n],j[n])]),int(L[i[n],j[n]])); W[c]+=w[n]; Z[c]+=w[n]*r[n]; PR[c].add((max(i[n],j[n]),min(i[n],j[n])))
print('weighted sum of raises %.2f'%(w*tot).sum()); g=Grid(NS)
def h(c,l,pr):
    st=LAD[c][min(l,len(LAD[c])-1)]; f_,na,nu,ns=st[:4]; hh=st[9] if len(st)>9 else f_; n,k=g.count(f_),g.count(hh); return sum(n[a]*k[b] for a,b in pr)*nst(nu,ns,st[6])*12e-4*(na/512)**1.15/3600
for c in sorted(W,key=lambda c:-Z[c]): print('%s level %d: weight %.3f, weighted raise %.3f (mean %.2f), %d pairs, products %.1f h -> %.1f h'%(*c,W[c],Z[c],Z[c]/max(W[c],1e-9),len(PR[c]),h(*c,PR[c]),h(c[0],c[1]+1,PR[c])))
F=collections.defaultdict(float); M={}
for n in np.where(w>1e-7)[0]: s=np.sort(C[n]); b=tuple(np.round(s,1) if s[2]<9.5 else [round(s[0],1),*np.round(s[1:]/4)*4]); F[b]+=w[n]; M[b]=n if b not in M or v[n]>v[M[b]] else M[b]
for b in sorted(F,key=lambda b:-F[b])[:25]: print('%.3f  %s  Phi %.2f raises %.2f'%(F[b],np.sort(C[M[b]]).round(3),v[M[b]],tot[M[b]]))
