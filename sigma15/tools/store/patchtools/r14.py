exec(open('/tmp/sigma15-native/mk11.py').read())
F=mk('R14DC','DC3','0.125','0.03125',[(355,72),(484,71)])+mk('R14CB','CB4','0.125','0.0625',[(180,116)])
import os; D='/tmp/sigma15-native/finP14'; os.makedirs(D+'/log',exist_ok=True); os.makedirs('/tmp/sigma15-native/finP13',exist_ok=True)
for x in ('c','ix.bin','lib','libsto.so','meta.json','row','rz.bin','so','src','tv.bin'):
    if not os.path.exists(D+'/'+x): os.symlink('/tmp/sigma15-native/fin/'+x,D+'/'+x)
save(F,D+'/plan.json')
import shutil; shutil.copy('/tmp/sigma15-native/b7plan.json','/tmp/sigma15-native/finP13/plan.json')
q=json.load(open('/tmp/sigma15-native/finP9/plan.json')); q['files']=[f for f in q['files'] if f['name'] not in('P9_4','P9_6','P9_8')]; json.dump(q,open('/tmp/sigma15-native/finP9/plan.json','w'))
for f in p['files']:
    if [180,116] in f['cells']: print(f['name'],f['set'],f['h'],f['hy'],f.get('patch'))
