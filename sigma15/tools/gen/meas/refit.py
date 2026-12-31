# refit.py : measured seconds (bn_*.json of zv: settings now, zw: settings of the ladder) by grid, mode, n, K: per part at the distances, coarse, transforms per lane, product
import json,glob,os,runpy,numpy as np
G='/tmp/sigma15-native/gen/'; RB=runpy.run_path('/home/claude/claude/disk42-search/fifteen/lean/native/store/rule.py'); RA=runpy.run_path(G+'rule_a.py'); O={}
for d,R in (('zv',RB),('zw',RA)):
    for f in sorted(glob.glob(G+d+'/bn_*.json')):
        s=os.path.basename(f)[3:-5]; p=R['par'](*R['INFO'][s]); w=R['width_'](s); j=R['jobs'](p['nu'],p['ns'],p['mo']); k=O.setdefault((p['mo'],p['nu'],p['ns'],p['n'],p['K']),dict(f=[],c=[],tx=[],ty=[],p=[]))
        for x in json.load(open(f)):
            if x[0]=='P': k['p'].append((s,round(x[2]*1e3,1),round(x[3]*1e3,1),j)); continue
            i=x[0]=='X'; t=s[-1] in ('x','z') and i or s[-1] in ('y','z') and not i; K=RB['hotk'](p['kx' if i else 'ky'],p['f' if i else 'h']) if t else p['kx' if i else 'ky']
            k['f'].append((x[1],x[2]/K,x[5]/(p['kx' if i else 'ky']),s,'hot' if t else '',K,p['tol'])); k['c'].append(x[3]); k['tx' if i else 'ty'].append(x[4]/w*1e6)
for a,k in sorted(O.items()):
    print(a,'coarse %.2f (%.2f-%.2f)'%(np.median(k['c']),min(k['c']),max(k['c'])),'transforms us/lane x %.2f y %.2f'%tuple(np.median(k[z]) if k[z] else 0 for z in('tx','ty')),'products',k['p'])
    for x in sorted(k['f']): print('    r %-9.4g %.3f per part, plan %.3f, ratio %.2f %s %s k%d tol%d'%(x[0],x[1],x[2],x[1]/x[2],*x[3:]))
