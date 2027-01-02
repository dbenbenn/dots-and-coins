#!/bin/sh
# symck.sh FILE...: C/symwd.py on the wave lines (without the P0 line) must change nothing
TD=$(mktemp -d); for f in "$@"; do tail -n +2 $f > $TD/in; ./pw ../C/symwd.py $TD/in $TD/out >/dev/null && cmp -s $TD/in $TD/out && echo "symOK $(basename $f)" || echo "SYM CHANGED $f"; done; rm -r $TD
