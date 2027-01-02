"""allow.py : allowances J(z), E(z) (train units, absolute, constant on cells) from the slack of the certificates (/tmp/rl15/slack.npz of slack.py) -> rotlat/data/allow.json, format of farcheck.py/mkfar.py (CONSTS.json).
J = largest of limit + JF (default 3.15) and slack - .15, no cell where 2 t3 + B or 2 t2 + 2 B is enough; E = limit + EF (default .85) on (1.9995, 2.012) only."""
import json,os,numpy as np
JF,EF=float(os.environ.get('JF','3.15')),float(os.environ.get('EF','.85')); t1,t2,t3,B=6.91,7.22,7.53,.77; triv=min(2*t3+B,2*t2+2*B)
t=np.load('rotlat/data/t02.npz'); z,o=t['z'],t['o']; e=o[:,0]+o[:,1]; j=2*e+o[:,2]+o[:,3]; top=lambda f,a,b:max([np.interp(a,z,f),np.interp(b,z,f)]+list(f[(z>a)&(z<b)]))
s=np.load('/tmp/rl15/slack.npz'); a=lambda p,q,w:np.arange(round((q-p)/w)+1)*w+p
edge=[1.9995,1.9998,1.9999,1.99995,1.99998,2.]; near=list(a(2.0005,2.005,.0005))
G=[a(.265,.545,.005),a(1.435,1.54,.0025),np.r_[a(1.992,1.999,.001),edge,near,a(2.006,2.027,.001)]]; J=[]
for g in G:
    for p,q in zip(g,g[1:]):
        m=(s['z0']<q-1e-9)&(s['z1']>p+1e-9); v=max(11.06+top(j,p,q)+JF,s['J'][m].min()-.15)
        if v<triv: J.append([round(float(p),6),round(float(q),6),float(v)])
E=[[round(float(p),6),round(float(q),6),float(6.91+top(e,p,q)+EF)] for g in [np.r_[edge,near,a(2.006,2.012,.001)]] for p,q in zip(g,g[1:])]
json.dump(dict(t1=t1,t2=t2,t3=t3,B=B,E=E,J=J),open('rotlat/data/allow.json','w'))
print(len(J),'cells of J,',len(E),'of E'); [print('%.5f %.5f J %.2f = limit + %.2f'%(p,q,v,v-11.06-top(j,p,q))) for p,q,v in J[::4]]; [print('%.5f %.5f E %.2f'%(p,q,v)) for p,q,v in E[::4]]
