"""sides.py TAG : strings only (Ev3.t) of the first and last production cell of every side that the plan uses (T cell, parts s of the side, width h, grid, parts k), distances .3 to 9.5; TAG.json = the list"""
import sys,json; sys.path[:0]=['/tmp/sigma15-native/gen','lean/native/store']; from cmpb import *; import rule
NS=np.load('box/tab/g3/NS.npy'); lev=np.load('box/tab/g3/lev.npy'); IX=np.fromfile(G_+'plan/ix.bin',np.uint32); D={}
for c in range(548):
    for e in range(c+1):
        nm,hx,hy=rule.choose(NS[c],NS[e],int(lev[c,e]),c,e); s=int(IX[c*(c+1)//2+e]&255); S=rule.SETS[nm]
        for i,h,o in ((c,hx,S['oX']),(e,hy,S['oY'])):
            if .3<NS[i]<9.5: w=(NS[i+1]-NS[i])/s; n=max(1,int(np.ceil(w/h-1e-6))); k,dm,tol=[int(x) for x in o[1:-1].split(', ')]; D.setdefault((S['grid'],i,round(w/n,9),k,dm,tol),set()).add((nm,s,n))
J=[];M=[]
if 'ALL' not in os.environ:          # only the widest part of every T cell and grid
    B={}
    for q in D:
        if q[0] in('F32_2','F32_4') and (q[:2] not in B or q[2]/q[3]>B[q[:2]][2]/B[q[:2]][3]): B[q[:2]]=q
    D={q:D[q] for q in B.values()}
for (g,i,w,k,dm,tol),v in sorted(D.items()):
    q=rule.GRIDS['G'+g[1:]]; b=G_+'B%d_%d_%d_%df64n.txt'%q[:4]; A=int(g!='F16_1'); 
    for a in {float(NS[i]),float(NS[i+1]-w)}: x=(a,a+w); J.append(' '.join(map(str,[len(M),b,b,A,10,4,2048,1474405423 if A else 356137868,*rc(x),*rc(x),0,k,dm,tol,k]))); M.append((g,i,w,k,dm,tol,a,sorted(v)))
print(len(D),len(J)); json.dump(M,open(G_+sys.argv[1]+'.json','w')); NP=int(os.environ.get('NP','2'))
for p in range(4): open(G_+f'{sys.argv[1]}.{p}','w').write('\n'.join(J[p::NP]) if p<NP else '')
