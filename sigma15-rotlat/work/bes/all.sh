bash /tmp/besc.sh; for x in "$@"; do echo "== $x"; bash /tmp/lc.sh $x 2>&1 | rg -v "linter|^$|Hint|warning|^user|^sys"; done
