#!/usr/bin/env bash
# go.sh LIB TAG IDX CONF... : jobs, run, table
cd ~/claude/disk42-search/fifteen; L=$1; T=$2; I=$3; shift 3; .pyenv/bin/python3 /tmp/sigma15-native/gen/k1.py $T $I "$@"; /tmp/sigma15-native/gen/run2.sh $L $T; .pyenv/bin/python3 /tmp/sigma15-native/gen/ev.py $T | tee /tmp/sigma15-native/gen/$T.txt
