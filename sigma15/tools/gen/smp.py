"""smp.py NAME 'x0 x1 y0 y1' ... : sample of given pairs of C cells (setting from ST=, python tuple), tables' bound only (tb, R = 0)"""
from cmpb import *
name=sys.argv[1]; st=eval(os.environ.get('ST',"(.25,256,64,12,8,8,'A')")); S=[]
for q in sys.argv[2:]:
    x0,x1,y0,y1=map(float,q.split()); X,Y=(x0,x1),(y0,y1); f,na,nu,ns,DM,PN,mo=st[:7]
    sx=Strings([X],na,nu,ns,0,P=PN,DM=DM); sy=Strings([Y],na,nu,ns,0,P=PN,DM=DM); U,V=prod(sx,spec(sx,[0],0,mo),1,spec(sy,[0],1,mo),1); U,V=U[0,0].numpy(),V[0,0].numpy(); cp=(float(cap(sx,[0])[0]),float(cap(sy,[0])[0]))
    lin=lambda v:(v[...,1:]+v[...,:-1])/2; EE=np.minimum(lin(U)+V[:,None,:],min(cp)); print(q,U.shape,'table %.2f max %.2f cap'%(EE.mean(),EE.max()),cp,flush=True)
    S.append(dict(c='A0',i=0,j=0,l=2,st=st,X=X,Y=Y,U=U,V=V,cap=cp,tb=np.zeros((2,2,1025)),R=np.zeros(1024)))
pickle.dump(S,open(G_+name+'.pkl','wb'))
