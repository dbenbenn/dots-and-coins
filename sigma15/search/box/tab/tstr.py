"""tstr.py r f na nu ns far bin : integer strings of strs.so against pair.strings / strings2 (LIBR=units) after the rounding of pair.bound"""
import os,sys,time; sys.path[:0]=['exact','box','.']; os.environ['LIBR']='units'; os.environ['TH']='1'
import pair; from pair import *; LIB.settol(d(1e-3)); LIB.setmask(31); FL=ctypes.CDLL('./box/tab/strs.so'); a=sys.argv[1:]; r,f=map(float,a[:2]); na,nu,ns,far,b=map(int,a[2:7]); c=cell(r,f*h0(r)); S=256.
sl=np.zeros((400,2),np.int32); k=FL.nslist(b,nu,ns,far,P_(sl)); sl=sl[:k]; out=np.zeros((k,12,na),np.int16); wt=np.zeros(k); t=time.time(); cnt=FL.cellstr(d(c[0]),d(c[1]),b,nu,na,ns,far,4,6,8,P_(out),P_(wt)); t1=time.time()-t
t=time.time(); u=(np.pi/6*b/nu,np.pi/6*(b+1)/nu); X,w=strings(c,*u,na,ns=ns,K=(1,1),P=4,DM=6); Y,_=strings2(c,*u,na,ns=ns,K=(1,1),P=4,DM=6); t2=time.time()-t
for n_ in ('m0','m1'): X[n_]=(torch.round(torch.cumsum(X[n_].double(),2)*S)).diff(dim=2,prepend=torch.zeros(2,12*ns,1).double())/S
X['dl']=X['dl']+.5/S; X['gr0']=torch.maximum(*[torch.maximum((X[m].roll(-1,2)-X[m]).abs(),(X[m].roll(1,2)-X[m]).abs()) for m in ('m0','m1')]); up=lambda z:torch.where(z>1e-7,(z*S-1e-4).ceil(),z*0)
R=[X['m0']*S,X['m1']*S,up(X['dl']),X['gr0']*S]+[up(X[m]) for m in ('gr','rs','up','w','w3','va')]+[up(Y['w']),up(Y['w3'])]; R=torch.stack(R,2).numpy()[sl[:,0],sl[:,1]]; e=abs(R-out); print(a,'fast %.3fs old %.2fs (x%.0f), units %d;'%(t1,t2,t2/t1,cnt),'weights off %.1e; digits off: number %d of %d, largest %g; per field %s'%(abs(wt-w[sl[:,1]]).max(),(e>0).sum(),(R!=0).sum(),e.max(),(e>0).sum((0,2)).tolist()),flush=True)
