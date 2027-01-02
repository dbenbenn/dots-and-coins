#!/usr/bin/env bash
# third.sh DIR FILE THREADS : queue.sh as a guest. While the 5-minute load is above 32 or less than 20 GB are available, the Lean process of this queue is paused (SIGSTOP; only descendants of this script); it goes on when the load is below 26 and 22 GB are available.
bash $(dirname $(realpath $0))/queue.sh "$@" & Q=$!; s=
kids(){ local c; for c in $(ps -o pid= --ppid $1); do echo $c; kids $c; done; }
lean(){ for p in $(kids $Q); do [ "$(ps -o comm= -p $p)" = lean ] && echo $p; done; }
trap 'for p in $(lean); do kill -CONT $p; done; exit' TERM INT
while kill -0 $Q 2>/dev/null; do
  L=$(awk '{print int($2+.5)}' /proc/loadavg); G=$(free -g | awk 'NR==2{print $7}')
  if [ -z "$s" ]; then { [ $L -gt 32 ] || [ $G -lt 20 ]; } && { s=1; echo "$(date +%H:%M) paused: load $L, $G GB available"; }
  elif [ $L -lt 26 ] && [ $G -ge 22 ]; then s=; for p in $(lean); do kill -CONT $p; done; echo "$(date +%H:%M) goes on: load $L, $G GB available"; fi
  [ -n "$s" ] && for p in $(lean); do kill -STOP $p; done
  sleep 30
done
