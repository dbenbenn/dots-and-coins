#!/usr/bin/env bash
# tobee.sh DIR NAME : the store directory DIR (src, lib, libsto.so, raw data) to beelink:jobs/NAME, with the compiled modules outside Mathlib that StoK and StoF import (jobs/NAME/olean); then `run.sh jobs/NAME MODULE` works there
D=$1; N=$2; H=$(cd "$(dirname "$0")"; pwd); cd ~/claude/prove2me_workspace
L=$(python3 - <<'P'
import re
seen=[]; st=['Solutions.Sigma15.StoK','Solutions.Sigma15.StoF','Solutions.Sigma15.StoJ','Solutions.Sigma15.StoS','Solutions.Sigma15.StoO','Solutions.Sigma15.StoX']
while st:
    m=st.pop()
    if m in seen: continue
    seen.append(m); st+=re.findall(r'^import ((?:Solutions|Definitions)\.[\w.]+)',open(m.replace('.','/')+'.lean').read(),re.M)
print('\n'.join(m.replace('.','/')+'.olean' for m in seen))
P
)
ssh beelink "mkdir -p jobs/$N/olean jobs/$N/tools jobs/$N/c"
echo "$L" | rsync -a --files-from=- .lake/build/lib/lean/ beelink:jobs/$N/olean/
rsync -a $H/{run.sh,mkpair.py,patch.py,drive.py,batch.py,onepass.py,one.sh,mkso.sh} beelink:jobs/$N/tools/ 2>/dev/null
rsync -a --exclude=/c --exclude=/rz.bin --exclude='/lib/Tri*.olean' --exclude='/lib/StoreRz*.olean' --exclude='/lib/One*.olean' --exclude=/row --exclude=/log $D/ beelink:jobs/$N/          # the raw bytes and the raises stay here: onepass.py run does not need them
