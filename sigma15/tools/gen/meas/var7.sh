cd ~/claude/disk42-search/fifteen; G=/tmp/sigma15-native/gen; export NP=2 TO=2400
v(){ t=$1; .pyenv/bin/python3 $G/go6.py "$@"; bash $G/run2.sh Si1 $t; V=1 .pyenv/bin/python3 $G/ev6.py $t 2>&1 | rg -v "missing" | cut -c1-170; }
SR=2.2:2.4 RR=13:23 v s1 DC2 8 b "h25=-:.25" "y4=-:-:-:4" "x4=-:-:4" "old=-:.25:4:2"
SR=0:2.2 v s2 DC2 10 b "y4=-:-:-:4" "h25=-:.25"
SR=2.4:4.1 v s3 DC2 10 b "y4=-:-:-:4" "h25=-:.25"
echo END
