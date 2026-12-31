"""split.py FIN OUTDIR NAME R S SET H HY : replaces the finished file NAME of the plan FIN by two: its cells with r > R and s > S in the finer set SET (steps H, HY), and the others as before. OUTDIR gets a plan with the two files (everything else are links to FIN); merge.py puts them into the plan when both are proved"""
import sys,os,json; H_=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H_,H_+'/../../../box/tab']; import numpy as np, rule as R
F,D,N,r,s,st,h,hy=sys.argv[1:]; r,s=float(r),float(s); p=json.load(open(F+'/plan.json')); m=json.load(open(F+'/meta.json')); Y=np.array(m['Y'])/2**28; f=[x for x in p['files'] if x['name']==N][0]; assert not f.get('parts')
a=[c for c in f['cells'] if c[1]>=0 and Y[c[0]]>r and Y[c[1]]>s]; b=[c for c in f['cells'] if c not in a]; k=f['set']
A=dict(f,name=N+'f',set=st,cells=a,h=h,hy=hy,keep='x',ch=R.chunk(st,'y'),hours=float(sys.stdin.readline())); B=dict(f,name=N+'g',cells=b,hours=float(sys.stdin.readline()))
os.makedirs(D+'/log',exist_ok=True); [os.symlink(os.path.realpath(F+'/'+x),D+'/'+x) for x in ('c','ix.bin','lib','libsto.so','meta.json','row','rz.bin','so','src','tv.bin') if not os.path.exists(D+'/'+x)]
json.dump({**p,'files':[A,B]},open(D+'/plan.json','w')); json.dump(dict(old=N),open(D+'/replaces.json','w')); print([(x['name'],x['set'],len(x['cells']),x['h'],x['hy'],x['keep'],x['ch'],x['hours']) for x in (A,B)])
