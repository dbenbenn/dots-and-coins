#!/usr/bin/env bash
# btrain.sh TAG "ENV" T.pt START.pt SECS : a training run of box/train2.py on beelink (~/jobs/sigma15-train), as a systemd unit there; result box/tab/TAG.pt, .hard.npz, .log over there
rsync -a --exclude __pycache__ box/train2.py beelink:jobs/sigma15-train/box/; ssh beelink "cd ~/jobs/sigma15-train; systemd-run --user --collect --unit=sigma15-$1 --working-directory=\$PWD -p Nice=10 bash -c 'env $2 OMP_NUM_THREADS=11 .pyenv/bin/python3 -u box/train2.py $3 $4 $5 box/tab/$1 > box/tab/$1.log 2>&1'"
