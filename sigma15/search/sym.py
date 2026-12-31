exec(open('rough.py').read().split("rng=np.random")[0])
import math
R=np.array([[.0063,.14,1.0401],[.0191,.18,1.5177],[.03,.162,1.2624],[.3,.7,1.],[1.2,2.3,.8],[2.001,2.001,1.05],[3.1,4.2,.6]]); sw=R[:,[1,0,2]]; mi=R*[1,1,-1]
for S_ in (16384,65536):
    S=S_; setup(S)
    print(S_,'v(r,s,t)',pv(R).round(2),'\n   v(s,r,t)',pv(sw).round(2),'\n   v(r,s,-t)',pv(mi).round(2))
# same with directions u in [-30,30] degrees: must be symmetric
a,u=samples(S); hx=0
