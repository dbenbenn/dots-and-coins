exec(open('/tmp/sigma15-native/mk11.py').read())
a=of('DE2'); a.sort(); F=[]
for i in range(3): F+=mk('R11DE2%s'%'abc'[i],'DE2','0.25','0.25',a[i*24:i*24+24])
F+=mk('R11DE3','DE3','0.25','0.25',[(533,533),(407,407)])
F+=mk('R11DD','DD4','0.25','0.25',of('DD2','DD3','DD4'))
save(F,'/tmp/sigma15-native/b7plan.json')
