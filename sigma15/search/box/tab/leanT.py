"""leanT.py BASE.pt OUT.pt FILE.npz ... : T with the raises written out by Lean (ij with i >= j, m, part = a m + b with a the part of the larger distance, z (n,1024); T = TT + z). Pairs that no file has keep the raise of BASE. In diagonal cells only a >= b is written; (b,a) gets the same row. Stops if anything does not fit the frozen structure."""
import sys,shutil,os; import numpy as np,torch
def apply(T,files,later=False):          # later: rows of a later file replace those of an earlier one (samples with different settings); within one file twice is always an error
    Z=T['Z']=T['Z'].float().clone(); SZ=T['SZ']=T['SZ'].float().clone(); SX,SM=T['SX'].numpy(),T['SM'].numpy(); K=len(T['NS'])-1; seen=np.zeros(len(SZ),np.int8); un=np.zeros((K+1,K+1),np.int8); d=[]
    for f in files:
        if later: seen[:]=0; un[:]=0
        x=np.load(f); ij,m,part,z=x['ij'],x['m'],x['part'],x['z']; assert z.shape==(len(ij),1024) and np.isfinite(z).all() and (np.abs(z)<200).all(),f
        for (i,j),mm,p,r in zip(ij.tolist(),m.tolist(),part.tolist(),z):
            assert K>i>=j>=0 and mm==max(int(SM[i,j]),1) and 0<=p<mm*mm,(f,i,j,mm,p); r=torch.tensor(r).float(); r=torch.nextafter(r,torch.tensor(float('inf')))
            if mm==1:
                if un[i,j]: assert j==0 and un[i,j]==1,(f,i,j,'twice'); r=torch.maximum(r,Z[i,j])
                un[i,j]+=1; d.append(float((r-Z[i,j]).mean())); Z[i,j]=r; Z[j,i]=r
            else:
                a,b=divmod(p,mm); s=int(SX[i,j]); assert s>=0 and not (i==j and a<b),(f,i,j,p)
                if seen[s+p]: assert j==0 and b==0 and seen[s+p]<=(2 if i==p==0 else 1),(f,i,j,p,'twice'); r=torch.maximum(r,SZ[s+p])          # the strip s <= .001 has its own row, stored with part b = 0 of the cell (c,0): the larger of both; at (0,0) part 0 also the corner of both strips
                d.append(float((r-SZ[s+p]).mean())); SZ[s+p]=r; seen[s+p]+=1
                if i==j and a!=b: SZ[s+b*mm+a]=r; seen[s+b*mm+a]=1
    full=0
    for i in range(K):
        for j in range(i+1):
            s,mm=int(SX[i,j]),int(SM[i,j])
            if mm>1 and seen[s:s+mm*mm].all(): Z[i,j]=Z[j,i]=SZ[s:s+mm*mm].amax(0); full+=1
    low=np.tril_indices(K); one=SM[:K,:K][low]<=1; print('rows',len(d),'| cells without parts',int((un>0).sum()),'of',int(one.sum()),'| cells with all parts',full,'of',int((~one).sum()),'| new minus old raise: mean %.3f, 10%% %.3f, 90%% %.3f, max %.3f'%(np.mean(d),*np.percentile(d,[10,90]),max(d))); return T
if __name__=='__main__':
    T=torch.load(sys.argv[1],weights_only=False); T=apply(T,sys.argv[3:],'LATER' in os.environ); torch.save(T,sys.argv[2]); z=sys.argv[1]+'.side.npz'; shutil.copy(z,sys.argv[2]+'.side.npz')
