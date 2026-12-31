#!/usr/bin/env bash
# go3.sh TAG STATE item... : jobs (go3.py), run, compare with the tables of STATE (pt.py)
cd ~/claude/disk42-search/fifteen; T=$1; D=$2; G=/tmp/sigma15-native/gen; .pyenv/bin/python3 $G/go3.py "$@" && $G/run2.sh Si1 $T 2>&1 | grep -v lean-cap; .pyenv/bin/python3 $G/pt.py $T $T ${D##*/} | tee $G/$T.txt
