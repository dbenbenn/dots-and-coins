"""rule.py: checks RULE.md points 2, 3, 5 on boxes, against direct averages (midpoints). Run from fifteen/: ./py lean/check/rule.py"""
import numpy as np
rng=np.random.default_rng(1); N=400; g=(np.arange(N)+.5)/N*2-1; X,Y=np.meshgrid(g,g,indexing='ij')
H=lambda v:np.maximum(v,0)
def gap_rule(T0,T1,F0,F1,V):          # units.cpp with cross terms present
    d=abs(F1-F0)
    if d<=1e-12: return 0.
    q=min(1,max(0,(abs(T1-T0)/(2*V)-min(F0,F1))/d)); return 2*V*d*max(q*(1-q),min(.25,q*(1-q)+.02))
def gap_fix(T0,T1,F0,F1,v,c):          # c = |xz| + |yz|, v = |v|, P = 1: true end slopes lie in [2(v-c)F, 2(v+c)F] and, from the other side, in 2v - [..](1-F)
    V=v+c
    if v<=c: return V/2
    a,b=min(F0,F1),max(F0,F1); s=abs(T1-T0)
    s0=max(2*(v-c)*a,2*v-2*(v+c)*(1-a)); s1=min(2*(v+c)*b,2*v-2*(v-c)*(1-b)); x,y=max(0,s-s0),max(0,s1-s); return min(V/2,x*y/(x+y) if x+y>0 else 0)
w={'rule':(0,),'fix':(0,),'const':(0,)}; n=0; bad=badc=0
for t in range(4000):
    p,q=rng.uniform(-1,1,2)*10**rng.uniform(-2,0); v=10**rng.uniform(-2,0); xz,yz=rng.uniform(-1,1,2)*v*10**rng.uniform(-1.5,.5); m=rng.uniform(-1,1)*(abs(p)+abs(q)+v)
    e=lambda z:m+p*X+q*Y+(v+xz*X+yz*Y)*z
    T0,T1=H(e(-1)).mean(),H(e(1)).mean(); F0,F1=(e(-1)>0).mean(),(e(1)>0).mean(); c=abs(xz)+abs(yz); V=v+c; tr=max((1-z)/2*T0+(1+z)/2*T1-H(e(z)).mean() for z in (-.5,0,.5))
    r,f=gap_rule(T0,T1,F0,F1,V),gap_fix(T0,T1,F0,F1,v,c); n+=1; tol=.01*V
    if tr>r+tol:
        bad+=1; badc+=v>c
        if tr/V-r/V>w['rule'][0]: w['rule']=((tr-r)/V,tr/V,r/V,c/v)
    if tr>f+tol: w['fix']=max(w['fix'],((tr-f)/V,tr/V,f/V,c/v))
print('point 2: %d boxes, rule violated in %d (of these %d with |v| > |xz|+|yz|); worst (excess, true gap, rule, (|xz|+|yz|)/|v|), units V: %s; repaired form: %s'%(n,bad,badc,np.round(w['rule'],3),w['fix']))
# point 5: digit between node values?
m,xz=0.,.4; dg=lambda z:np.clip(m+xz*X*z,0,1).mean(); print('point 5: end = xz x z: digit at z = -1, 0, 1:',[round(dg(z),4) for z in (-1,0,1)])
# point 3: mean of the end with density 1 + k x
k,xz=.8,.4; print('point 3: mean of (1 + k x) xz x z at z = 1: %.4f = k xz / 3 = %.4f, not in m(z)'%(((1+k*X)*xz*X).mean(),k*xz/3))
