"""chk_strs.py CASE... : are the error fields of box/tab/strs2.cpp true? Partial sums of the digits at 9 distances inside a cell (own thin cells, depth 11, tolerance 1e-7) against the linear interpolation of the cell's digits +- dl, plus the sum of rs between the two tiles. CASE = a:b:na:nu:ns:far:DM"""
import ctypes,sys,numpy as np; L=ctypes.CDLL('box/tab/strs2.so'); d=ctypes.c_double; P=lambda a:a.ctypes.data_as(ctypes.c_void_p); NF=13
L.cellstr.restype=ctypes.c_long
def S(a,b,bn,nu,na,ns,far,PN,DM,tol,Q=11):
    L.settol(d(tol)); o=np.zeros((2000,2),np.int32); k=L.nslist(bn,nu,ns,far,P(o)); z=np.zeros((k,NF,na),np.int16); w=np.zeros(k); L.cellstr(d(a),d(b),bn,nu,na,ns,far,PN,DM,Q,P(z),P(w)); return z/2.**Q,o[:k],w
for c in sys.argv[1:]:
    a,b,na,nu,ns,far,DM=c.split(':'); a,b=float(a),float(b); na,nu,ns,far,DM=map(int,(na,nu,ns,far,DM)); W=[]
    for bn in sorted({0,nu//2,nu-1}):
        z,sl,w=S(a,b,bn,nu,na,ns,far,8,DM,1e-3); ex=0; tot=np.zeros(4)
        for t in np.linspace(.03,.97,7):
            r=a+(b-a)*t; y,_,_=S(r,r+1e-9,bn,nu,na,ns,far,1,min(DM+int(__import__('os').environ.get('X','4')),14),1e-6)
            df=np.cumsum(y[:,0]-(1-t)*z[:,0]-t*z[:,1],-1); dl=z[:,2]+3/2**11; rs=z[:,5].sum(-1); R=np.cumsum(z[:,5]+1/2**11*(z[:,5]>0),-1); hi=np.maximum.accumulate(-df-dl+R,-1); lo=np.maximum.accumulate(df-dl+R,-1); e=np.maximum((df-dl-R+hi).max(-1),(-df-dl-R+lo).max(-1))/2; tr=(df.max(-1)-df.min(-1))/2; i=e.argmax()
            if e[i]>ex or t<.05: ex=max(ex,e[i]); W.append((e[i],bn,tuple(sl[i]),round(t,2),dl[i].max(),rs[i],tr[i],(e>0).mean()))
        tot=(z[:,2].max(-1).mean(),z[:,2].mean(),z[:,5].max(-1).mean())
        print(c,'bin',bn,'worst excess %.4f'%ex,'mean max dl %.3f, mean dl %.4f, rs %.4f'%tot,flush=True)
    m=max(W); print(c,'WORST',m,flush=True)
