# libs.py : table program number, SHA-256 of its library, parts and cells proved with it (from the sources of the parts; single rows are named by slice and row)
import sys,json,os,hashlib; sys.dont_write_bytecode=True; sys.path.insert(0,'pairs'); import pbulk as p
R=os.path.abspath('pairs'); T={}; miss=0
for c in json.load(open(R+'/cfg.json'))['cells']:
    K=p.cuts(c,22); by={}
    for k in K:
        if p.proved(R,c,k): by.setdefault(p.prog(p.pc(c,k)),[]).append(k)
        else: miss+=1
    for q,l in by.items(): T.setdefault(q,[]).append((c['name'],l,len(l)==len(K)))
print('|program|module|SHA-256 of the library|parts|cells (first slices, where only some parts of the cell use it)|\n|--|--|--|--|--|')
for q in sorted(T):
    m='BesQ' if q=='1' else p.PROGS[q]['mod'] if isinstance(p.PROGS[q],dict) else p.PROGS[q][0]; f=R+'/libpair%s.so'%('' if q=='1' else q)
    nm=lambda k:str(k) if k<44 else 'row %d.%d'%(k//1000-1,k%1000)
    o=[]; run=[]
    for n,l,full in T[q]: o.append(n if full else '%s (%s)'%(n,', '.join(map(nm,l))))
    print('|%s|%s|`%s`|%d|%s|'%(q,m,hashlib.sha256(open(f,'rb').read()).hexdigest(),sum(len(l) for _,l,_ in T[q]),', '.join(o)))
print('|scans|BesC, BesW|`%s`||all|'%hashlib.sha256(open('scans/libbes.so','rb').read()).hexdigest()); print('\nparts not proved yet:',miss)
