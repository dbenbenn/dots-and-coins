#!/usr/bin/env bash
# last.sh NAME FINP: the finished corner file NAME (plan in FINP) -> plan, new final directory, pairs, triangles, 15 <= sigma
set -e; cd ~/claude/disk42-search/fifteen; T=/tmp/sigma15-native; R=~/claude/disk42-search/fifteen-run; H=lean/native/store
[ -f $T/fin/lib/One$1.olean ]
.pyenv/bin/python3 - $1 $2 <<'P'
import json,sys
F='/tmp/sigma15-native/fin/plan.json'; p=json.load(open(F)); n=json.load(open('/tmp/sigma15-native/%s/plan.json'%sys.argv[2]))['files'][0]; assert n['name']==sys.argv[1]
if not any(f['name']==n['name'] for f in p['files']): json.dump(p,open(F.replace('plan','plan-before-'+n['name']),'w')); p['files']=[n if f['name'].startswith('corner') else f for f in p['files']]; json.dump(p,open(F,'w'))
print(len(p['files']),[f['name'] for f in p['files'] if 'corner' in f['name']])
P
if [ -d $R/final-c3 ]; then rm -rf $R/final; else mv $R/final $R/final-c3; fi          # a new directory: rows, store and pairs depend on the corner
bash $H/pairs1.sh $R/final 8
bash $H/final.sh box/tab/cert-o31.pt box/tab/g41/T.pt.side.npz $R/final 8
