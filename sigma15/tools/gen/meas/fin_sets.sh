F=/tmp/sigma15-native/fin; Y=~/claude/disk42-search/fifteen/.pyenv/bin/python3; cd ~/claude/disk42-search/fifteen
for s in AA3 BA3 BA3x BB3 BB3x BB3y BB3z BB4 BB4x BB4y BB4z BB1 BB1x BB1y BB1z CB2 CB2y CA2 $($Y -c "
import json;print(*json.load(open('$F/plan.json'))['sets'])"); do [ -e $F/lib/Set$s.olean ] && continue; $Y /tmp/sigma15-native/gen/sets.py $F $s 2>&1 | rg -i "error|missing"; echo $s; done; echo END
