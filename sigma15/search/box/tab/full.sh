#!/usr/bin/env bash
# full.sh DIR CERT TARGET : the complete check: thin triangles, then all others (leaf cap 40 million), then every capped subtree by itself with all 8 threads. Last line COMPLETE or NOT CLOSED
cd ~/claude/disk42-search/fifteen; B=$1/full_$(basename $2).bin; SLOSS=.5 ./py box/tab/export3.py $1/T.pt $2 $B | tail -1 | cut -c1-90; export CT=.03 RT=1 FCAP=1000; ok=1
o=$(CAP=1000000000 nice -n 10 box/tab/thint $B $3 300 8 | cut -c1-150); rg "^thin|unresolved:" <<<"$o"; rg -q '100.0%.* unresolved 0,' <<<"$o" || ok=0
o=$(CAP=40000000 nice -n 10 box/tab/bbt $B $3 1500 8 | cut -c1-150); rg "^target|\] bound" <<<"$o"; rg -q 'done .*100.00%.* unresolved 0,' <<<"$o" || ok=0; [ $(rg -c "capped" <<<"$o") -ge 8 ] 2>/dev/null && { echo "8 or more capped: list incomplete"; ok=0; }
for b in $(rg capped <<<"$o" | rg -o "\[[^b]*\]" | tr -d '[ ' | tr ']' ',' | sed 's/,$//'); do echo "box $b"; p=$(BOX=$b CAP=3000000000 nice -n 10 box/tab/bbt $B $3 1500 8 | cut -c1-150); rg "^target|\] bound" <<<"$p"; { rg -q '100.00%.* unresolved 0,' <<<"$p" && ! rg -q capped <<<"$p"; } || ok=0; done
rm $B; [ $ok = 1 ] && echo "=== COMPLETE $2 at $3 $(date +%H:%M)" || echo "=== NOT CLOSED $2 at $3 $(date +%H:%M)"
