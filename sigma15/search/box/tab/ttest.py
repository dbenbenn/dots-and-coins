"""ttest.py DIR CERT N [SEED] : the table DIR/T.pt itself against the pair term: at the corners of N hard triangles of CERT and at N random corners (distances .02 to 56): T by the formula of train2.lin and the main part of gram.py on cells of width 1e-7 (all products, 4096 tiles beyond 9.5, else 2048) with its own losses as error bar.
Prints the least T - value, and least T - (value - error); violations are listed. The thin value has no upper error bar of its own: a violation smaller than the bar is not a proof of one."""
import sys,os; ar=sys.argv[:]; import numpy as np,torch; sys.path[:0]=['box/tab']; os.environ.setdefault('CACHE','/tmp/ttest_cache'); import gram; from gram2 import cell; D,tag,N=ar[1],ar[2],int(ar[3]); rng=np.random.default_rng(int(ar[4]) if len(ar)>4 else 0); q={}; sys.argv=['x',D+'/T.pt',tag+'.pt','0','x']; os.environ['NODES']='old'; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); torch.set_num_threads(int(os.environ.get('TH','4'))); NS=q['NS']; K=len(NS)-1; TT=q['TT']
def T(x,y,th):
    f=lambda u:np.clip(np.searchsorted(NS,u,'right')-1,0,K-1); i,j=f(x),f(y); p=lambda u,c:torch.tensor(((u-NS[c])/(NS[c+1]-NS[c])).clip(0,1)).float(); a,b=p(x,i),p(y,j); h=th/np.pi*1024; k=np.minimum(h.astype(int),1023); g=torch.tensor(h-k).float(); I,J,k=map(torch.tensor,(i,j,k)); v=lambda s,t:(1-g)*TT[s,t,k]+g*TT[s,t,k+1]
    return ((1-a)*(1-b)*v(I,J)+a*(1-b)*v(I+1,J)+(1-a)*b*v(I,J+1)+a*b*v(I+1,J+1)+q['rz'](I,J,a,b,k)).numpy()
C=np.load(tag+'.hard.npz')['C']; C=C[rng.permutation(len(C))[:N]]; g=rng.integers(0,3,N); r=np.arange(N); x,y,z=C[r,(g+1)%3],C[r,(g+2)%3],C[r,g]; th=np.arccos(np.clip((x*x+y*y-z*z)/(2*x*y),-1,1)); u=lambda:np.where(rng.random(N)<.5,np.exp(rng.uniform(np.log(.02),np.log(56),N)),rng.uniform(1,6,N)); X,Y,H=np.r_[x,u()],np.r_[y,u()],np.r_[th,rng.uniform(0,np.pi,N)]; t=T(X,Y,H); bad=0; o=[]
for far in (0,1):
    m=np.where((np.maximum(X,Y)>9.5)==far)[0]
    if not len(m): continue
    na=4096 if far else 2048; Z=gram.Strings([(v,v+1e-7) for v in np.r_[X[m],Y[m]]],na,*((16,2) if far else (32,2)),0,P=1,DM=6); n=len(m)
    for c,e in enumerate(m):
        M,L=Z.bound([c],Z,[n+c]); h=H[e]/2/np.pi*na; k=min(int(h),na//2-1); w=h-k; a,l=[(1-w)*float(v[k])+w*float(v[k+1]) for v in (M[0,0,0,0],L[0,0])]; o.append((e<N,t[e]-a,t[e]-a+l,l))
        if t[e]<a: print('below: (%.5f, %.5f) angle step %.2f: T %.3f, value %.3f, error bar %.3f'%(X[e],Y[e],H[e]/np.pi*1024,t[e],a,l),flush=True)
o=np.array(o)
for s,b in (('hard corners',1),('random corners',0)): v=o[o[:,0]==b]; print('%s: %d, least T - value %.3f, median %.2f; least with the error bar %.3f (median bar %.2f); below %d'%(s,len(v),v[:,1].min(),np.median(v[:,1]),v[:,2].min(),np.median(v[:,3]),(v[:,1]<0).sum()))
