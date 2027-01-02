#!/usr/bin/env bash
# queue.sh DIR FILE THREADS : works off FILE line by line (lines may be appended while it runs), one thing at a time, in the directories DIR/pairs and DIR/scans.
#   pair K:lo:hi    proves the z cells of a stretch      check K:lo:hi   probe and hard roots      hard K:lo:hi      release K:lo:hi CELL CELL      scan   all groups in scans       END   stops
# A failure does not stop the queue; it is in the log and in pairs/failed.txt. Done lines are counted in FILE.done: a restart goes on with the line that was interrupted.
# Before each line it waits until GB (default 20) of memory are available and memory stalls (full, 60 s) are below PSI % (default 15).
D=$(realpath $1); F=$2; J=$3; export LEAN_PRIORITY=8; touch $F; [ -f $F.done ] || echo 0 > $F.done
while :; do
  n=$(cat $F.done); l=$(sed -n "$((n+1))p" $F); [ -z "$l" ] && { sleep 20; continue; }
  w=; while [ $(free -g | awk 'NR==2{print $7}') -lt ${GB:-20} ] || [ $(awk '/full/{split($3,a,"="); print int(a[2])}' /proc/pressure/memory) -ge ${PSI:-15} ]; do [ -z "$w" ] && echo "$(date +%H:%M) waits for memory"; w=1; sleep 60; done
  python3 $D/pairs/pbulk.py status $D/pairs > /dev/null || { echo "the program check failed: queue stopped"; exit 1; }
  echo "=== $l  $(date '+%d. %H:%M')"; set -- $l
  case $1 in END) exit 0;; pair) python3 $D/pairs/pbulk.py run $D/pairs -j $J --only $2;; check) for c in probe hard; do python3 $D/pairs/pbulk.py $c $D/pairs -j $J --only $2; done;; hard) python3 $D/pairs/pbulk.py hard $D/pairs -j $J --only $2;; release) python3 $D/pairs/pbulk.py release $D/pairs --only $2 --by $3 --by $4;; scan) python3 $D/scans/bulk.py run $D/scans -j $J;; *) echo "unknown line";; esac
  echo "=== exit $? : $l  $(date '+%d. %H:%M')"; echo $((n+1)) > $F.done
done
