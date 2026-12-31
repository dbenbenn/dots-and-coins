exec(open('/tmp/sigma15-native/mk11.py').read())
done={tuple(c) for f in json.load(open('/tmp/sigma15-native/finP12/plan.json'))['files'] for c in f['cells']}; skip={(69,69),(71,69),(74,69),(69,17),(69,18),(407,407),(490,490)}
def o2(*s): return [c for c in of(*s) if c not in skip]
dc=o2('DC2','DC3','DC4','DC5'); D1=[c for c in dc if c not in done]; D2=[c for c in dc if c in done]
F=mk('R17DC','DC3','0.125','0.03125',D1)+mk('R17DCx','DC4','0.0625','0.03125',D2)
F+=mk('R17DD','DD3','0.25','0.25',o2('DD2','DD3','DD4','DD5'))+mk('R17CB','CB2','0.25','0.125',[(143,80)])+mk('R17BB','BB2','0.125','0.125',[(80,80)])
save(F,mkdir('finP17'))
G=[]; a=sorted(o2('DE2')); n=(len(a)+1)//2
for i in range(2): G+=mk('R17DE2'+'ab'[i],'DE2','0.25','0.25',a[i*n:i*n+n])
G+=mk('R17DE3','DE3','0.25','0.25',o2('DE3'))+mk('R17DE3x','DE3','0.125','0.125',[(407,407)]); save(G,mkdir('finP18'))
