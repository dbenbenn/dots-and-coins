"""allow2.py : final allowances for one certificate, from slack.py and slacke.py run on it: J = slack + UP, E = slack + UP (default .05; both checks then end near -.05); where (J - B)/2 is at least EX (default .85) above the limit of E, E takes the place of J (two far sides <= 2 E + B).
The regions of J and E meet on points of the checker (merged nodes /tmp/rl15/merged.npy, cells halved up to 3 times), otherwise a cell of the checker is covered by neither list.
-> rotlat/data/allow.json (allow-train.json: the values used in training). Check with farcheck.py CERT rotlat/data/allow.json"""
import json,os,numpy as np
c=json.load(open('rotlat/data/allow-train.json')); t1,t2,t3,B=[c[k] for k in ('t1','t2','t3','B')]; triv=min(2*t3+B,2*t2+2*B); EX,UP=float(os.environ.get('EX','.85')),float(os.environ.get('UP','.05'))
t=np.load('rotlat/data/t02.npz'); z,o=t['z'],t['o']; e=6.91+o[:,0]+o[:,1]; j=11.06+2*(o[:,0]+o[:,1])+o[:,2]+o[:,3]; top=lambda f,a,b:max([np.interp(a,z,f),np.interp(b,z,f)]+list(f[(z>a)&(z<b)]))
s=np.load('/tmp/rl15/slack.npz'); se=np.load('/tmp/rl15/slacke.npz'); X=np.load('/tmp/rl15/merged.npy'); D=np.unique(np.concatenate([X[:-1]+(X[1:]-X[:-1])*k/8 for k in range(8)]))
def val(p,q):          # largest J, E for the cell; 99: not needed
    v=s['J'][(s['z0']<q-1e-9)&(s['z1']>p+1e-9)].min()+UP; m=(se['z0']<q-1e-9)&(se['z1']>p+1e-9); w=float(se['E'][m].min())+UP if m.any() else 99
    return (99 if v>=triv else float(v)),(99 if w>=t3 else w)
cells=[(p,q) for p,q in sorted({(p,q) for p,q,_ in c['J']}|{(p,q) for p,q,_ in c['E']})]; needJ=lambda p,q:(lambda v:v<99 and (v-B)/2-top(e,p,q)<EX)(val(p,q)[0]); JJ=[(p,q) for p,q in cells if needJ(p,q)]; reg=[]
for p,q in JJ:
    if reg and abs(reg[-1][1]-p)<1e-9: reg[-1][1]=q
    else: reg.append([p,q])
reg=[(float(D[D<=p+1e-9].max()),float(D[D>=q-1e-9].min())) for p,q in reg]          # J keeps the doubtful piece
g=[]          # cells cut at the ends of the regions
for p,q in cells:
    x=[p]+sorted(y for r in reg for y in r if p+1e-9<y<q-1e-9)+[q]; g+=list(zip(x,x[1:]))
g=[(p,q) for p,q in g if q-p>1e-8]; J,E=[],[]
for p,q in g:
    v,w=val(p,q); inJ=any(a-1e-9<=p and q<=b+1e-9 for a,b in reg)
    if inJ:
        J.append([p,q,min(v,triv)])
        if w<99: E.append([p,q,w])
    elif v<99 or w<99: E.append([p,q,min(w,(v-B)/2)])
for l in (J,E):          # every stretch goes 2^-22 beyond its ends, so rounded ends of the checker's cells are covered
    l.sort(); P=[c_[0] for c_ in l]; Q=[c_[1] for c_ in l]
    for k in range(len(l)):
        if k==0 or abs(Q[k-1]-P[k])>1e-9: l[k][0]-=2**-22
        if k==len(l)-1 or abs(P[k+1]-Q[k])>1e-9: l[k][1]+=2**-22
json.dump(dict(t1=t1,t2=t2,t3=t3,B=B,E=E,J=J),open('rotlat/data/allow.json','w'))
def rng(l):
    r=[]
    for p,q,_ in l:
        if r and abs(r[-1][1]-p)<1e-9: r[-1][1]=q
        else: r.append([p,q])
    return r
print(len(J),'J on',rng(J)); print(len(E),'E on',rng(E)); [print('J %.5f %.5f %.2f = limit + %.2f'%(p,q,v,v-top(j,p,q))) for p,q,v in J]; [print('E %.5f %.5f %.2f = limit + %.2f'%(p,q,v,v-top(e,p,q))) for p,q,v in E]
