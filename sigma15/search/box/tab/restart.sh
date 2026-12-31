#!/usr/bin/env bash
# restart.sh START K : restarts the rounds on box/tab/g3 after a stop (reboot): levels raised to the floor (floor.py), table, then loop5.sh from the certificate START, next certificate uK. A round cut off in the middle: START = the certificate it was refining for, same K.
cd ~/claude/disk42-search/fifteen; rm -f box/tab/cache/*.l.bin box/tab/cache/*.r.bin
python3 ~/.claude/skills/monitor/section.py run sigma15-g3 --title "σ ≥ 15: refine where it matters, train" --log box/tab/g3y.log -- bash -c "export TH=8; ./py box/tab/floor.py box/tab/g3 'DD 2, DC 2, CC 2, CB 2, CA 2, BB 1, BA 1, DE 2' && BT=.7 TSOFT=.3 REMOTE=14 bash box/tab/loop5.sh box/tab/g3 $1 $2 360 '.0007 .0007 .0007 .0007 .0007'"
