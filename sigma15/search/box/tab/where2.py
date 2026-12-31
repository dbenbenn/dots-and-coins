"""where2.py T CERT HARD.npz [ABOVE] : in which T cells do the spots of mine.py lie? Counts pairs of sides by T cell"""
import numpy as np,torch,collections,os,sys
Tf,c,h=sys.argv[1:4]; AB=float(sys.argv[4]) if len(sys.argv)>4 else -.35; C=np.load(h)['C']; q={}; sys.argv=['x',Tf,c,'0','x']; os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5'); exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q)
with torch.no_grad(): v=(q['ker'](torch.tensor(C))+q['lin'](torch.tensor(C))).numpy()
C=np.sort(C,1)[:,::-1]; m=v>AB; C=C[m]; v=v[m]; NS=np.asarray(q['NS']); g=collections.Counter(); print(len(C),'triangles above',AB)
for t in C:
    c=[int(np.searchsorted(NS,x,'right')-1) for x in t]
    for a,b in ((0,1),(0,2),(1,2)): g[c[a],c[b]]+=1
for (a,b),n in g.most_common(24): print(n,'cell (%d,%d) r %.4f-%.4f s %.4f-%.4f'%(a,b,NS[a],NS[a+1],NS[b],NS[b+1]))
