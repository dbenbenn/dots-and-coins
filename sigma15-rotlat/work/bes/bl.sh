#!/usr/bin/env bash
# bl.sh push | pull | status : the pair run on beelink (directory jobs/rotlat-pairs/pairs, queue file jobs/rotlat-pairs/queue.txt there).
#   push: program, sources, nodes (compiled here first: pbulk.py nodes) and checks.  pull: only the parts PkB_*, their logs, checks and failures; then the status table.
set -e; H=$(dirname $(dirname $(realpath $0))); D=jobs/rotlat-pairs; P=$H/pairs
merge(){ rsync -a beelink:$D/pairs/checks.json $P/checks-beelink.json 2>/dev/null && python3 - $P <<'P'
import json,sys,os; R=sys.argv[1]; f=R+'/checks.json'; a=json.load(open(f)); b=json.load(open(R+'/checks-beelink.json')); N=json.load(open(R+'/cfg.json')); sh={c['name']:[N['nodes'][c[k]]['sha'] for k in ('n0','n1')]+([] if c.get('prog','1')=='1' else ['program '+c['prog']]) for c in N['cells']}
for k,v in b.items():
    if v['sha']==sh.get(k): a[k]=dict(a[k],**v) if a.get(k,{}).get('sha')==v['sha'] else v
open(f+'.new','w').write(json.dumps(a)); os.replace(f+'.new',f)
P
true; }
case $1 in
push) ssh beelink "mkdir -p $D/pairs/lib $D/pairs/log $D/pairs/src"; merge; rsync -a --exclude 'PkB_*' --exclude 'Pk[PQR]_*' $P/lib $P/log beelink:$D/pairs/; rsync -a --exclude 'Pk[PQR]_*' $P/src beelink:$D/pairs/
  rsync -a $P/{cfg.json,depth.json,rows.json,progs.json,caps,hold,checks.json,lib*.id,lib*.list,libpair*.so,lean-toolchain,pbulk.py,bulk.py,hardroots.py} beelink:$D/pairs/; rsync -a $H/bes/queue.sh beelink:$D/;;
pull) merge; for d in log lib; do rsync -au --include 'PkB_*.olean' --include 'PkB_*.id' --include 'PkB_*.log' --exclude '*' beelink:$D/pairs/$d/ $P/$d/; done
  for f in failed probe hard; do rsync -a beelink:$D/pairs/$f.txt $P/$f-beelink.txt 2>/dev/null || true; done; python3 $H/bes/table.py;;
status) ssh beelink "tail -4 $D/queue.log; cat $D/queue.txt $D/queue.txt.done; free -g | sed -n 2p; uptime";;
esac
