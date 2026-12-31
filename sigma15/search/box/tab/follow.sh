#!/usr/bin/env bash
# follow.sh TAG DEST : follows the training sigma15-TAG on beelink (btrain.sh) until it ends, then copies its certificate and hard set to DEST.pt, DEST.hard.npz. A lost connection is not the end: it waits until beelink says "inactive"
cd ~/claude/disk42-search/fifteen; R=jobs/sigma15-train/box/tab
while s=$(ssh -o ConnectTimeout=20 beelink "systemctl --user is-active sigma15-$1; true"); [ "$s" != inactive ] && [ "$s" != failed ]; do ssh -o ConnectTimeout=20 beelink "grep max $R/$1.log | tail -1" | cut -c1-160; sleep 60; done
for k in 1 2 3 4 5; do rsync -a beelink:$R/$1.pt $2.pt && rsync -a beelink:$R/$1.hard.npz $2.hard.npz && break; sleep 30; done; ssh beelink "tail -2 $R/$1.log"
