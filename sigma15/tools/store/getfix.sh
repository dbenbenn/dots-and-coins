# all FAIL lines of beelink -> one/fix.txt (with run 18, 51 found by hand)
F=~/claude/disk42-search/fifteen/lean/native/one/fix.txt
{ cat $F; ssh beelink 'grep -h FAIL ~/jobs/sigma15-srun/rf/*.txt' | awk '{for(i=1;i<=NF;i++){if($i=="rc")r=$(i+1);if($i=="a")a=$(i+1);if($i=="need"){l=$(i+1);h=$(i+2)}} print a,r,l,h}'; echo 4096 585039872 41438 41449; echo 4096 585048064 41387 41306; } | sort -u -k2n -k1n > /tmp/sigma15-native/fix.new
cp /tmp/sigma15-native/fix.new $F; wc -l $F; awk '{print $2}' $F | uniq -d
