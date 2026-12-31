import sys; sys.path.insert(0,'/home/claude/claude/disk42-search/fifteen/lean/native/store'); import onepass as O
S=sys.argv[2].split(','); q=O.plan; O.plan=lambda D:(lambda p:dict(p,sets={k:v for k,v in p['sets'].items() if k in S}))(q(D)); O.sets(sys.argv[1])
