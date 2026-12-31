"""tcap.py N SEED [SCALE] : the bound without products (gram2.cap) of cells of width f h0 against the pair term of thin strings (mode F: products with K > 0 dropped, 4096 angles) at two distances inside them, half of the pairs coincident or nearly so.
The cap must be above the main part at every angle; at coincident distances and angle 0 it should be nearly equal (then the test has teeth; SCALE .97 must fail)."""
import sys; sys.path[:0]=['box/tab']; from gram2 import *; torch.set_num_threads(4); N=int(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2])); sc=float(sys.argv[3]) if len(sys.argv)>3 else 1.; P=[]; X=[]
for i in range(N):
    r=float(np.exp(rng.uniform(np.log(.3),np.log(40)))); s=r*(1+rng.choice([0,0,.001])*rng.normal()) if rng.random()<.6 else float(np.exp(rng.uniform(np.log(.3),np.log(40)))); f=rng.choice([.25,1,2]); a,b=cell(r,f*h0(r)),cell(s,f*h0(s)); P+=[a,b]; x=a[0]+rng.random()*(a[1]-a[0]); y=x if s==r else b[0]+rng.random()*(b[1]-b[0]); X+=[x,y]
Z=Strings(P,512,16,1,0,P=8,DM=5); Y=Strings([(x,x+1e-7) for x in X],2048,16,2,0,P=1,DM=6); c=cap(Z,range(2*N))*sc; o=[]
for i in range(N): t=Y.bound([2*i],Y,[2*i+1],mode='F')[0][0,0,0,0]; o.append((min(c[2*i],c[2*i+1])-float(t.max()),X[2*i]==X[2*i+1]))
o=np.array(o); q=o[:,1]==1; print('pairs %d (coincident %d): least cap - value %.4f; coincident: median %.3f; others: median %.3f; violations %d'%(N,q.sum(),o[:,0].min(),np.median(o[q,0]),np.median(o[~q,0]),(o[:,0]<0).sum()))
