import lp; from lp import *
rng=np.random.default_rng(3); setup(65536)
q=np.load('run_t15.npz')['q']; n=15
for s in (1e-3,1e-2,.03,.1,.2,.3,.5,.8):
    X=[]; 
    X.append(rng.uniform(-1,1,(n,2))*s); a=np.arange(n)*2*np.pi/n; X.append(np.c_[np.cos(a),np.sin(a)]*s); X.append(np.c_[np.linspace(-1,1,n),0*a]*s)
    Y=rng.normal(0,.03,(n,2))*s; Y+=np.array([(np.cos(t),np.sin(t)) for t in 2*np.pi*(np.arange(n)%3)/3])*s; X.append(Y); Y=rng.normal(0,.03,(n,2))*s; Y+=np.array([[-s,0],[s,0]])[np.arange(n)%2]; X.append(Y)
    print(s,'random, circle, line, 3 clumps, 2 clumps: G =',(const(n)+feat(np.array(X))@q).round(0))
F=feat(rng.uniform(-1,1,(1,n,2))*1e-3).reshape(-1,6); W=F[1:, 0]; print('M, N means, MM', F[6]/F[6,0], F[12]/F[12,0])
