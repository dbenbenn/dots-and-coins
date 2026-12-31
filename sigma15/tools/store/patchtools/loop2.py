"""loop2.py DIR N CERT1 CERT2 PLAN.json.. : scan, mask the cells found, scan again .. -> DIR/list.json (cells beyond those of the plans)"""
import sys,os,json,subprocess,collections
T='/tmp/sigma15-native/'; D,N,c1,c2,*P=sys.argv[1:]; os.makedirs(D,exist_ok=True); L=json.load(open(D+'/list.json')) if os.path.exists(D+'/list.json') else []
known={tuple(c) for p in P for f in json.load(open(p))['files'] for c in f['cells']}
def sh(c,**e): r=subprocess.run(c,shell=True,capture_output=True,text=True,env=dict(os.environ,**e)); assert r.returncode==0,(c,r.stdout[-500:],r.stderr[-1500:]); return r.stdout
for k in range(int(N)):
    json.dump(dict(files=[dict(cells=[[x[0],x[1]] for x in L])]),open(D+'/mask.json','w'))
    sh(f'.pyenv/bin/python3 {T}mask.py {T}all.npz {D}/m.npz {" ".join(P)} {D}/mask.json'); sh(f'./py box/tab/rows.py box/tab/g16/KEEP-T.pt {D} {D}/m.npz'); sh(f'./py box/tab/sidelean.py box/tab/g12/T.pt.side.npz {D}/T.pt.side.npz'); sh(f'cp {T}pool1.hard.npz {D}/pool.hard.npz')
    for i,c in enumerate((c1,c2)): sh(f'./py box/tab/mine.py {D}/T.pt {c} {D}/m{i}.hard.npz 12000000 {k}{i}',SLOSS='.5'); sh(f'./py {T}flatscan.py {D}/T.pt {c} {D}/f{i}{k}.hard.npz -.15 .01')
    e=sh(f'./py box/tab/ev.py {D}/T.pt {c1} {c2} "{D}/*.hard.npz"'); sh(f'./py {T}cellsneed.py {c1} {D}/T.pt box/tab/g16/KEEP-T.pt {D}/m.npz -.05 {D}/need.json',LA='.1')
    have={(x[0],x[1]) for x in L}|known; n=[x for x in json.load(open(D+'/need.json')) if (x[0],x[1]) not in have and x[3]>(.15 if x[5][0] in 'DC' and x[5][1]=='C' else .25)]; L+=n; json.dump(L,open(D+'/list.json','w'))
    print('round',k,'new',len(n),dict(collections.Counter(x[5] for x in n)),'total',len(L)); print('\n'.join(e.split('\n')[1:9]),flush=True)
    if len(n)<5: break
print('LOOPEND')
