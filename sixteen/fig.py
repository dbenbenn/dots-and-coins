"""fig.py: worst sets found, all panels at the same scale; pairs at distance 2 +- .02 joined. Also writes worst/*.txt"""
import numpy as np, os, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
os.makedirs('worst',exist_ok=True); P=[]
def pick(f,lo,key='G',tag=None,name='',hi=99):
    d=np.load('out/%s.npz'%f); X=d['X']; v=d[key]; D=np.linalg.norm(X[:,:,None]-X[:,None],axis=-1).max((1,2)); o=[i for i in np.argsort(v) if lo<D[i]<hi][0]; P.append((name,X[o]-X[o].mean(0),v[o])); np.savetxt('worst/%s.txt'%tag,X[o],fmt='%.9f',header='%s: value %.0f'%(name,v[o]))
pick('s.1',1.5,tag='quadratic',name='Quadratic, 24 rings (no pair < 0.1)'); pick('G16',1.5,tag='cubic16',name='Cubic, spread-out'); pick('G16',.08,tag='cubic16_blob',name='Cubic, tight blob',hi=.3); pick('ex16b',0,tag='exact16',name='Exact covering measure'); pick('W16d',0,tag='window16',name='Best 5° window (no pair < 0.1)'); pick('G17',1.5,tag='cubic17',name='Cubic, 17 points')
fig,ax=plt.subplots(2,3,figsize=(11,7.6),facecolor='#fcfcfb')
for a,(t,X,v) in zip(ax.flat,P):
    a.set_facecolor('#fcfcfb')
    for i in range(len(X)):
        for j in range(i):
            if abs(np.hypot(*(X[i]-X[j]))-2)<.02: a.plot(*zip(X[i],X[j]),color='#c3c2b7',lw=1,zorder=1)
    a.scatter(X[:,0],X[:,1],s=52,color='#2a78d6',edgecolor='#fcfcfb',linewidth=1.5,zorder=2); a.set_xlim(-5.2,5.2); a.set_ylim(-5.2,5.2); a.set_aspect('equal'); a.axis('off')
    a.add_patch(plt.Circle((-4.1,-4.1),1,fill=False,color='#898781',lw=1)); a.set_title('%s\n%+.0f'%(t,v),fontsize=10.5,color='#0b0b0b')
fig.text(.5,.02,'Circle: one unit disk, the same scale in every panel. Gray lines: distance 2 (within 0.02). Values in 1e-4 of area.',ha='center',fontsize=9,color='#52514e'); fig.tight_layout(rect=(0,.04,1,1)); fig.savefig('worst.png',dpi=110)
for t,X,v in P: print(t,round(float(v)),'diam %.2f'%np.linalg.norm(X[:,None]-X,axis=-1).max())
