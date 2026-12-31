exec(open('/tmp/sigma15-native/mk11.py').read())
d=sorted(of('DC2','DC3','DC4','DC5')); F=mk('R12DCa','DC3','0.125','0.03125',[c for c in d if c[0]<430])+mk('R12DCb','DC3','0.125','0.03125',[c for c in d if c[0]>=430])+mk('R12CA','CA4','0.25','0.125',of('CA2'))
import os; D='/tmp/sigma15-native/finP12'; os.makedirs(D+'/log',exist_ok=True)
for x in ('c','ix.bin','lib','libsto.so','meta.json','row','rz.bin','so','src','tv.bin'):
    if not os.path.exists(D+'/'+x): os.symlink('/tmp/sigma15-native/fin/'+x,D+'/'+x)
save(F,D+'/plan.json')
