import json,os,glob
T='/tmp/sigma15-native/'; F=[f for d in sorted(glob.glob(T+'finP*[0-9]')) if os.path.exists(d+'/plan.json') for f in json.load(open(d+'/plan.json'))['files'] if f.get('patch') and not os.path.exists(T+'fin/lib/One%s.olean'%f['name'])]
json.dump(dict(files=F),open(T+'maskplan.json','w')); print('to come',[f['name'] for f in F])
