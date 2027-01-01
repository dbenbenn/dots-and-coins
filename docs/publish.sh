#!/usr/bin/env bash
# publish.sh "commit message": test the pages, and only if every check passes commit, push and wait until they are live
cd "$(dirname "$0")/.."; set -euo pipefail
python3 docs/test.py
python3 docs/test2.py
python3 docs/test3.py disjoint
python3 docs/test3.py forty
python3 docs/test4.py
python3 docs/test5.py
python3 docs/test6.py
python3 docs/test7.py
python3 docs/test8.py
python3 docs/test9.py
git add docs; git diff --cached --quiet || git commit -qm "$1"
git push -q
for f in index shifts shortfall triangles fifteen sixteen disjoint forty exact turned; do until curl -s https://dbenbenn.github.io/dots-and-coins/$f.html | cmp -s - docs/$f.html; do sleep 8; done; done; echo live
