exec(open('rough.py').read().split("rng=np.random")[0])
def d(r,s,t): return (r*r+s*s-2*r*s*np.cos(t))**.5
for r,s,t in ((5.304,5.981,.336),(3.8,5.1,.35),(.159,6.001,0.),(.009,.157,1.742),(2.12,4.415,.218)):
    print((r,s,t),'distance of the partners %.4f'%d(r,s,t)); x=np.array([-.3,-.1,-.03,-.01,-.003,0,.003,.01,.03,.1,.3])
    for nm,D in (('r',(1,0,0)),('s',(0,1,0)),('th',(0,0,1))): R=np.array([r,s,t])+x[:,None]*np.array(D); R[:,:2]=abs(R[:,:2])+1e-4; print('  along',nm,pv(R).round(2).tolist())
