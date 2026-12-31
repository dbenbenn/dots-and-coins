"""merge.py FIN DIR : the two files made by split.py replace the old one in FIN/plan.json (both must be proved; the old plan is kept as plan-N.json)"""
import sys,os,json,glob; F,D=sys.argv[1:]; p=json.load(open(F+'/plan.json')); q=json.load(open(D+'/plan.json')); o=json.load(open(D+'/replaces.json'))['old']; f=[x for x in p['files'] if x['name']==o][0]
for x in q['files']: assert os.path.exists(F+'/lib/One%s.olean'%x['name']) and os.path.exists(F+'/row/%s.row'%x['name']),x['name']
c=sorted(map(tuple,f['cells'])); assert c==sorted(tuple(y) for x in q['files'] for y in x['cells'])
os.link(F+'/plan.json',F+'/plan-%d.json'%(1+len(glob.glob(F+'/plan-*.json')))); p['files']=[x for x in p['files'] if x['name']!=o]+q['files']; json.dump(p,open(F+'/plan.new','w')); os.replace(F+'/plan.new',F+'/plan.json'); print(len(p['files']),'files;',o,'replaced')
