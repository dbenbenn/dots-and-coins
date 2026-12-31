"""samp.py T.pt FILES : Lean's own raises (files of onepass.py export) minus those of T, by class: mean over the angle per row, largest angle, worst rows"""
import sys,collections; import numpy as np,torch; fs=sys.argv[2:]; T=torch.load(sys.argv[1],weights_only=False,mmap=True); NS=np.asarray(T['NS'],float); SX,SM=T['SX'].numpy(),T['SM'].numpy(); exec([l for l in open('box/tab/grid.py') if l.startswith('def cls')][0]); G=collections.defaultdict(list)
for f in fs:
    d=np.load(f); print(f.split('/')[-1],{k:(d[k].shape,str(d[k].dtype)) for k in d.files})
    for (i,j),m,p,z in zip(d['ij'].tolist(),d['m'].tolist(),d['part'].tolist(),d['z']):
        assert m==max(int(SM[i,j]),1),(i,j,m,SM[i,j]); t=(T['SZ'][int(SX[i,j])+p] if m>1 else T['Z'][i,j]).float().numpy(); G[cls(NS[i],NS[j])].append((i,j,m,p,z-t))
for c,L in sorted(G.items()):
    e=np.array([x[4] for x in L]); a=e.mean(1); print('%-3s %6d rows, %5d T cells: row mean avg %.3f 10%% %.3f 90%% %.3f max %.3f | rows with mean > 0: %d | angles above 0: %.2f %%, largest %.2f'%(c,len(L),len({x[:2] for x in L}),a.mean(),*np.percentile(a,[10,90]),a.max(),(a>0).sum(),100*(e>0).mean(),e.max()))
    for k in np.argsort(-a)[:4]: i,j,m,p,_=L[k]; print('      r [%.4f,%.4f] s [%.4f,%.4f] m %d part %d: mean %.2f, largest %.2f at step %d'%(NS[i],NS[i+1],NS[j],NS[j+1],m,p,a[k],e[k].max(),e[k].argmax()))
