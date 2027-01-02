# returns on a new failure in any of the four queues, when one is empty, or after N half minutes
cd ~/claude/disk42-search/fifteen/rotlat/pairs; P="INCOMPLETE|Pk.*FAILED|FAILED:|stopped by an error|_J[0-9]+ block.*smallest step$|blocks says|TIME LIMIT|left out|queue stopped|unknown line|hard roots.*, [1-9][0-9]* fail"
L(){ cat queue-bosgame.log queue-bosgame2.log queue-bosgame3.log; ssh beelink "cat jobs/rotlat-pairs/queue.log jobs/rotlat-pairs/queue2.log"; }; a=$(L | rg -c "$P")
for i in $(seq ${N:-100}); do sleep 30; b=$(L | rg -c "$P"); [ "$b" -gt "$a" ] 2>/dev/null && { echo failure; break; }
 for q in queue-bosgame queue-bosgame2 queue-bosgame3; do [ $(grep -c . $q.txt) -le $(cat $q.txt.done) ] && { echo "$q empty"; break 2; }; done
 e=$(ssh beelink 'cd jobs/rotlat-pairs; for q in queue queue2; do [ $(grep -c . $q.txt) -le $(cat $q.txt.done) ] && echo $q; done'); [ -n "$e" ] && { echo "beelink $e empty"; break; }
 [ $((i % 10)) = 0 ] && { o=$(python3 ../bes/over.py); [ -n "$o" ] && { echo "$o"; break; }; }
 [ -n "$W" ] && rg -q "$W" queue-bosgame.log && { echo "seen $W"; break; }; done
L | rg "$P" | sort | tail -3; for q in queue-bosgame queue-bosgame2 queue-bosgame3; do echo "- $q"; tail -4 $q.log; done; for q in queue queue2; do echo "- beelink $q"; ssh beelink tail -3 jobs/rotlat-pairs/$q.log; done; date
