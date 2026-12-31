#!/usr/bin/env bash
cd ~/claude/disk42-search/fifteen; G=/tmp/sigma15-native/gen; export NP=4 TO=2400; until rg -q "^A03 t400" $G/var_all.log || ! systemctl --user is-active -q job-sigma15-var; do sleep 5; done
v(){ t=$1; .pyenv/bin/python3 $G/go6.py "$@"; bash $G/run2.sh Si1 $t; .pyenv/bin/python3 $G/ev6.py $t 2>&1 | rg -v "missing|^set" | cut -c1-170; }
D=-:-:-:-
v h1 DC2 8 "p2y1=-:-:2:1" "p2y1K2=-:-:2:1:-:2" "y5p2=-:.5:2:2" "y5p2K2=-:.5:2:2:-:2"
v h2 CB2 8 "g32_1p2=-:-:2:2:-:-:32_1_1_2" "g32_1K2=$D:-:2:32_1_1_2" "g32_1p2K2=-:-:2:2:-:2:32_1_1_2" "g16_2p2=-:-:2:2:-:-:16_2_2_2" "p2K2=-:-:2:2:-:2"
v h3 BB4 6 "g32_2K2=$D:-:2:32_2_1_2" "g32_1=$D:-:-:32_1_1_2" "g32_2p1=-:-:1:1:-:-:32_2_1_2" "g32_2w2p4=.25:.25:4:4:-:-:32_2_1_2" "g32_1K2=$D:-:2:32_1_1_2"
v h4 DE2 8 "n11K2p2=-:-:2:2:11:2"
