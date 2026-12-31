"""corner.py SAMPLE:TAG ... : corner.npz : Lean's bound by angle (1024 steps of pi/1024, T value, same convention as T: mean of the two ends of a step, largest corner of the cell) near the corner, without the payment of the strips.
both_S (r = s = s1), mixed_S (one distance at s1, the other above, largest of the cells measured), inner_S (both above s1, largest of the cells measured), cells_S ; need = max(both + 2 L s1, mixed + L s1, inner)"""
import sys; sys.path[:0]=['/tmp/sigma15-native/gen']; from cmpb import *
lin=lambda v:(v[...,1:]+v[...,:-1])/2; C=[]
for a in sys.argv[1:]:
    n_,t_=a.split(':'); S=pickle.load(open(G_+n_+'.pkl','rb'))
    for z,h,t in read(t_):
        if t is None: print('refused',z); continue
        s=S[int(z[0])]; n=2**int(z[4]); u=60000.*int(z[7])/2**60/(n*int(z[6])**2); t=t.reshape(2,2,n)*u; c=np.array([float(h[8])*u,float(h[9])*u]); C.append((min(s['X'][0],s['Y'][0]),max(s['X'][0],s['Y'][0]),max(s['X'][1]-s['X'][0],s['Y'][1]-s['Y'][0]),np.minimum(lin(up2(t,n)),c[:,None,None]).max((0,1)),h[2],[int(x)/1e6 for x in h[3:6]]))
o={}; C.sort(key=lambda x:x[:2])
for x in C: print('%.3g %.3g width %.2g mean %.2f max %.2f range %s s %s'%(*x[:3],x[3].mean(),x[3].max(),x[4],x[5]))
for s1,k in ((1e-4,'1e-4'),(1.5e-4,'1.5e-4')):
    at=lambda v:abs(v-s1)<2e-6; b=[x for x in C if at(x[0]) and at(x[1])]; m=[x for x in C if at(x[0]) and x[1]>s1+3e-6]; i=[x for x in C if x[0]>s1+3e-6]
    for n_,l in (('both',b),('mixed',m),('inner',i)):
        if l: o[n_+'_'+k]=np.max([x[3] for x in l],0); o['cells_'+n_+'_'+k]=np.array([x[:3] for x in l])
    print(k,{n_:len(l) for n_,l in (('both',b),('mixed',m),('inner',i))})
np.savez(G_+'corner.tmp.npz',**o); os.replace(G_+'corner.tmp.npz',G_+'corner.npz')
