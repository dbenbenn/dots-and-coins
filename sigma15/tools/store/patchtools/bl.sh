# bl.sh TAG PLAN : run a plan on beelink as job sigma15-pairs-TAG (one file at a time, 16 threads)
set -e; J=sigma15-pairs-$1
ssh beelink "cd ~/jobs; mkdir -p $J/log; cd $J; for x in c ix.bin lib libsto.so meta.json olean row so src tools tv.bin; do ln -sfn ../sigma15-pairs-b/\$x \$x; done; printf '%s\n' '#!/usr/bin/env bash' 'cd ~/jobs/$J' '${WAIT:+until grep -q ^END ../sigma15-pairs-$WAIT/run.log; do sleep 10; done}' 'exec /nix/store/803lkig41ns388h87mwxlf81kla0rmi8-python3-3.13.18-env/bin/python3 tools/onepass.py run . 1 16' > go.sh"
scp -q "$2" beelink:jobs/$J/plan.json
ssh beelink "cd ~/jobs/$J; cat go.sh; python3 ~/.claude/skills/monitor/section.py run $J --title 'σ ≥ 15: pair patches ($1)' --log ~/jobs/$J/run.log -- bash go.sh"
