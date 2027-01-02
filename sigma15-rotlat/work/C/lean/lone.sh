#!/bin/sh
# lone.sh x y a z h : per chart values of the Lean program
python3 -c "
import sys; v=[float(x) for x in sys.argv[1:6]]; print(' '.join(str(round(x*1e15)) for x in v), 2*10**15, round(.01*1e15))" $@ | /tmp/prc/prkt
