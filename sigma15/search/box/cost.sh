#!/usr/bin/env bash
# cost.sh SECS [TAG] (env SLACK: factor on the distance errors) : samples for the cost of part C with suprema over the cells and the cheapest parameters; box/${T}_*.txt
T=${2:-ac}; rm -f box/${T}_*.txt; export SUP=1 COMBO=1 TH=2 SECS=$1
for k in 1 2 3 4 5 6; do ./py box/adapt.py cert/wB2.pt 7$k 99 > box/${T}_$k.txt 2>box/${T}_$k.err & done; SMALL=1 ./py box/adapt.py cert/wB2.pt 77 99 > box/${T}_s.txt 2>box/${T}_s.err & wait; echo "samples $(cat box/${T}_*.txt | wc -l)"
