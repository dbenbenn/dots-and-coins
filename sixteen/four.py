"""four.py: idea 4. Pair means by Fourier modes of the rotation. For a fixed direction u and level s every partner is a set of arcs in alpha.
T(r,s,theta) = sum_m a_m(r) conj(a_m(s)) e^{im theta}. Rigorous tail: |T - T_K| <= sqrt(tail(r) tail(s)), tail(r) = mean(A^2) - sum_{|m|<=K} |a_m|^2 (one-distance numbers).
Pair term of the 15-point inequality: v = sum over rings w (2 q3 CC' + q4 (CA'+AC') + 2 q5 AA'). Prints true error (max over angles) and the rigorous tail, units 1e-4, and the time per pair."""
import numpy as np, time
S3=3**.5; NA=1<<14; NU=24; q=np.load('../fifteen/q15.npz')['q'].reshape(-1,6)[-12:]
al=2*np.pi*(np.arange(NA)+.5)/NA; U=(np.arange(NU)+.5)/NU*np.pi/6; LAT=np.array([(2*a+b,S3*b) for a in range(-2,3) for b in range(-2,3)]); s=1+(np.arange(12)+.5)/36
def arcs(r):
    X0,Y0=r*np.cos(al),r*np.sin(al); b=np.rint(Y0/S3); Y0=Y0-b*S3; X0=X0-b; X0=X0-2*np.rint(X0/2); o=np.zeros((NU,13,NA),np.float32)
    for i,u in enumerate(U):
        m=np.zeros(NA)
        for p,c in LAT: x,y=X0+p,Y0+c; m=np.maximum(m,2*(np.cos(u)*x+np.sin(u)*y)/(x*x+y*y+1e-12))
        o[i,0]=m<=1
        for l in range(12): o[i,l+1]=m<=s[l]**-.5
    return o
W=np.array([np.pi*np.clip((1/np.cos(U)**2-(t-1/72))*36,0,1)/36 for t in s]).T*1e4/NU       # (NU,12)
def parts(o):      # eigen-split of each ring's 2x2 form -> signed list of functions
    F=[];sg=[]
    for i in range(NU):
        for l in range(12):
            if W[i,l]<=0: continue
            w,V=np.linalg.eigh(np.array([[2*q[l,3],q[l,4]],[q[l,4],2*q[l,5]]]))
            for e in (0,1):
                if abs(w[e])>1e-7: F.append((W[i,l]*abs(w[e]))**.5*(V[0,e]*o[i,0]+V[1,e]*o[i,l+1])); sg.append(np.sign(w[e]))
    return np.array(F,np.float32),np.array(sg)
R=[.3,.8,1.7,2.3,3.9,6.2,11.,24.,50.]; D={}
for r in R: F,sg=parts(arcs(r)); f=np.fft.rfft(F,axis=1)/NA; D[r]=(f,(F**2).mean(1).sum())
print('functions per distance',len(sg)); KS=(64,256,1024,4096)
print('tail(r):',{r:[round(float(D[r][1]-(abs(D[r][0][:,:1])**2).sum()-2*(abs(D[r][0][:,1:K+1])**2).sum()),2) for K in KS] for r in R})
print('  r     s   | true error at K =',KS,'| rigorous tail bound')
for a in range(0,9,1):
    for b in {a,(a+3)%9}:
        r,t=R[a],R[b]; c=np.einsum('i,im,im->m',sg,D[r][0],D[t][0].conj()); c[1:]*=1; full=np.fft.irfft(c*NA,NA); e=[];g=[]
        for K in KS:
            d=c.copy(); d[K+1:]=0; e.append(abs(np.fft.irfft(d*NA,NA)-full).max()); tl=lambda x:max(0,D[x][1]-(abs(D[x][0][:,:1])**2).sum()-2*(abs(D[x][0][:,1:K+1])**2).sum()); g.append((tl(r)*tl(t))**.5)
        print('%5.1f %5.1f |'%(r,t),' '.join('%7.3f'%x for x in e),'|',' '.join('%7.3f'%x for x in g),'| rms of T over angle %.1f'%full.std())
A=(D[2.3][0][:,:1025]*sg[:,None]).astype(np.complex64); B=D[3.9][0][:,:1025].astype(np.complex64); t0=time.time()
for _ in range(20): (A*B.conj()).sum(0)
print('K=1024: %.2f ms per pair of distances (numpy, one thread), then one FFT for all angles'%((time.time()-t0)*50))
