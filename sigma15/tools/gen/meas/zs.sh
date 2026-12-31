G=/tmp/sigma15-native/gen; F=/tmp/sigma15-native/fin; Y=~/claude/disk42-search/fifteen/.pyenv/bin/python3; cd ~/claude/disk42-search/fifteen
until grep -q mDE2 $G/mid.log; do sleep 3; done; systemctl --user stop job-sigma15-mid.service
while systemctl --user is-active -q job-sigma15-finsets; do sleep 5; done
S=$($Y -c "import json;print(*json.load(open('$G/zs/plan.json'))['sets'])"); cp -lf $F/lib/{Store*,Grid*}.olean $G/zs/lib/; cp -lf $F/src/{Store*,Grid*}.lean $G/zs/src/
for s in $S; do cp -lf $F/lib/Set$s.olean $G/zs/lib/; cp -lf $F/so/$s.so $G/zs/so/; cp -lf $F/src/Set$s.lean $G/zs/src/; done
$Y -u $G/few.py $G/zs $(echo $S|tr ' ' ,) 8; echo END
