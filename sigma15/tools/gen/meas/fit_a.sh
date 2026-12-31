G=/tmp/sigma15-native/gen; Y=~/claude/disk42-search/fifteen/.pyenv/bin/python3; cd ~/claude/disk42-search/fifteen
while systemctl --user is-active -q job-sigma15-fit; do sleep 3; done
for s in BB4 BA3 BB3; do $Y $G/sets.py $G/zw $s 2>&1 | rg -i "error|missing"; done
for s in BB4 BA3 BB3; do echo $s; done | xargs -P 3 -I{} bash -c 'BNP='$G'/plana BNR='$G'/rule_a.py '$Y' '$G'/bf.py '$G'/zw {} 8 2>&1 | sed "s/^/zw /"'; echo END
