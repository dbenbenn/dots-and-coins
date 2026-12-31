import sys; sys.path.insert(0,'box'); import numpy as np,ctypes; from fastv import D_,P,q12; C=ctypes.CDLL('./box/reset.so')
r,h,na,K,nu=.01,.008,1024,6,16; cD=q12[:,3]; cDN=2*q12[:,3]+q12[:,4]; cN=-(q12[:,3]+q12[:,4]+q12[:,5]); R=np.array([r,r+h/2,r+h]); buf=np.zeros((3,13,na),np.float32); T=np.zeros((nu,12,3,3))
for b in range(nu):
    u0,u1=[np.pi/6*(b+e)/nu for e in (0,1)]; hx=1/np.cos((u0+u1)/2)**2; D_.digits(3,P(R),ctypes.c_double(u0),ctypes.c_double(u1),na,12,ctypes.c_double(1/36),K,P(buf)); N=buf[:,1:]; D=np.maximum(buf[:,:1]-N,0); S={}
    for nm,A in (('D',D),('N',N)):
        a,m,c=A; e=np.ascontiguousarray(m-(a+c)/2,np.float32); dl=np.zeros(12); rs=np.zeros(12); C.reset(12,na,P(e),P(dl),P(rs)); S[nm]=(np.sqrt(np.maximum(a*(1-a),0)).mean(1),np.abs(np.roll(a,-1,1)-a).mean(1),dl,rs,a.mean(1))
        if b==5: print(nm,'level 0: means',a[0].mean(),m[0].mean(),c[0].mean(),'nonzero cells of the error',[(int(i),round(float(e[0,i]),3)) for i in np.nonzero(abs(e[0])>1e-6)[0]][:14],'dl %.5f rs %.5f'%(dl[0],rs[0]))
    for l in range(12):
        W=np.pi*np.clip((hx-1-l/36)*36,0,1)/36*1e4/nu
        for k,(x,y) in enumerate(((0,0),(2,1),(3,4))):
            for t,(p,q,cc) in enumerate((('D','D',2*cD[l]),('D','N',2*cDN[l]),('N','N',2*cN[l]))): T[b,l,k,t]=W*cc*(S[p][x][l]*S[q][y][l] if k==0 else S[p][x][l]*S[q][y][l]+S[p][y][l]*S[q][x][l])
print('total',T.sum()); print('by bin',T.sum((1,2,3)).round(3)); print('by level',T.sum((0,2,3)).round(3)); print('tile/dist/left x DD/DN/NN\n',T.sum((0,1)).round(3))
