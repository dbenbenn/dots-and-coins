import os; os.environ['LIST']='box/tab/g35/list.json'
exec(open('/tmp/sigma15-native/mk11.py').read())
F=mk('R19DD','DD3','0.25','0.25',of('DD2'))+mk('R19DE','DE2','0.25','0.25',of('DE2'))+mk('R19DC','DC3','0.125','0.03125',[(413,71),(497,71)])
save(F,mkdir('finP19'))
