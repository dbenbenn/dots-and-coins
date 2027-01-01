"""fourck.py: the modes of four.py against the existing table ../fifteen/T40.pt (pair term of the 15 proof at its nodes, 128 cosine modes)"""
import re,numpy as np,torch
src=open('four.py').read().split("R=[.3,")[0].replace('NU=24','NU=96'); exec(src)
d=torch.load('../fifteen/T40.pt',weights_only=False,mmap=True); q=d['q'][-12:].numpy() if hasattr(d['q'],'numpy') else np.asarray(d['q'])[-12:]; NS=np.asarray(d['NS']); idx=[int(abs(NS-r).argmin()) for r in (.3,1.2,2.3,3.9,6.2,11.,24.)]; F={}
for i in idx: f,sg=parts(arcs(NS[i])); F[i]=np.fft.rfft(f,axis=1)[:,:128]/NA
th=np.linspace(0,np.pi,2001); cs=np.cos(th[:,None]*np.arange(128)); E=[]
for a in range(7):
    for b in range(a,7):
        i,j=idx[a],idx[b]; c=-(sg[:,None]*F[i]*F[j].conj()).sum(0).real; c[1:]*=2; e=cs@(c-d['Q'][i,j].numpy()); E.append((abs(e).max(),abs(e).mean(),NS[i],NS[j]))
E.sort(reverse=True); print('28 pairs of nodes, 128 modes: median of max error %.3f, worst'%np.median([e[0] for e in E]),[tuple(np.round(e,3)) for e in E[:4]])
