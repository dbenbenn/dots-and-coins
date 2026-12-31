# cover.py PLANDIR : every part of every pair of T cells, every strip and the corner in exactly one file; cells listed in several files only with parts; longest files
import sys,json,collections,numpy as np
D=sys.argv[1]; p=json.load(open(D+'/plan.json')); m=json.load(open(D+'/meta.json')); N=len(m['Y'])-1; ix=np.fromfile(D+'/ix.bin',np.uint32); C=collections.Counter(); W=collections.Counter()
for f in p['files']:
    T={}; [T.setdefault((x[0],x[1]),[]).append(x[2:]) for x in f['parts']]; L=[tuple(c) for c in f['cells']]; assert len(set(L))==len(L),f['name']; assert set(T)<=set(L)
    for c,e in L:
        W[c,e]+=1; s=int(ix[max(c,0)*(max(c,0)+1)//2+max(e,0)]&255); u=s if c>=0 else 1; v=s if e>=0 else 1
        for a0,a1,b0,b1 in T.get((c,e),[[0,u,0,v]]):
            assert 0<=a0<a1<=u and 0<=b0<b1<=v
            for a in range(a0,a1):
                for b in range(b0,b1):
                    if not(c==e>=0 and b>a): C[c,e,a,b]+=1
need=0
for c in range(-1,N):
    for e in range(-1,c+1):
        if c<0 and e<0: k=[(0,0)]
        else:
            s=int(ix[c*(c+1)//2+max(e,0)]&255); v=s if e>=0 else 1; k=[(a,b) for a in range(s) for b in range(a+1 if c==e else v)]
        need+=len(k); bad=[x for x in k if C[(c,e)+x]!=1]; assert not bad,(c,e,bad[:3],[C[(c,e)+x] for x in bad[:3]])
assert need==len(C); h=sorted((f['hours'] for f in p['files']),reverse=True); print('every part in exactly one file:',need,'parts,',len(W),'pairs/strips,',sum(v>1 for v in W.values()),'of them cut over files;',len(h),'files, %.1f h, longest %.1f %.1f %.1f'%(sum(h),*h[:3]))
