"""chain3.py SRC DST: program 3 = the chain of part C with ONE change in PrK.mkPar (the half angle of the cut, a hint, from the LOWER end
of N instead of its center), made by script so that it can be diffed.

For each module M of the chain (PrK, PrNs, PrQp, PrQ, PrOp, PrO, PrVp, PrVa, PrVb, PrV) it writes M3.lean that
- imports M itself (and the 3-copies of the chain modules M imports),
- contains only the declarations of M that mention (transitively, by name) mkPar or dscOf, in the namespace
  SigmaFifteen.FarR.Pair.P3 (the innermost namespace wins, so inside the copies the new mkPar/par/cellQ/... are used, everything
  else -- TM, Bv, InBv, PSpec, Gs, rules, ... -- is the old one, literally the same constants),
- with the one changed line in mkPar.
The structural lines (namespace, section, variable, open, set_option, end) are kept."""
import re, sys, os

SRC, DST = sys.argv[1], sys.argv[2]
CHAIN = ['PrK', 'PrNs', 'PrQp', 'PrQ', 'PrOp', 'PrO', 'PrVp', 'PrVa', 'PrVb', 'PrV']
NS = 'SigmaFifteen.FarR.Pair'
OLD_TH = "if r < 2 then Float.acos (r / 2) * 6 / pi' else 0,"
NEW_TH = "if rl < 2 then Float.acos (rl / 2) * 6 / pi' else 0,"
OLD_R = "    let r := Float.sqrt (toF N.c)\n"
NEW_R = "    let r := Float.sqrt (toF N.c)\n    let rl := Float.sqrt (if toF N.lo > 0 then toF N.lo else 0)\n"

DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*'
                  r'(def|theorem|lemma|structure|inductive|abbrev|instance|opaque|class)\s+([^\s:({\[]+)?')
STRUCT = re.compile(r'^(namespace|end|section|open|variable|set_option|universe|noncomputable section|attribute)\b')


def split(text):
    """chunks: ('struct', lines) or ('decl', name, lines) or ('other', lines); doc comments go with the next decl"""
    lines = text.split('\n')
    out, cur, pend = [], None, []
    i = 0
    while i < len(lines):
        ln = lines[i]
        if ln.startswith('/-') :
            # a comment block at column 0: collect until '-/'
            blk = [ln]
            while '-/' not in blk[-1] or (len(blk) == 1 and ln.count('-/') == 0):
                i += 1; blk.append(lines[i])
                if '-/' in lines[i]: break
            if ln.startswith('/--'):
                if cur: out.append(cur); cur = None
                pend = blk
            else:
                if cur: out.append(cur); cur = None
                out.append(('other', blk))
            i += 1; continue
        m = DECL.match(ln)
        if m:
            if cur: out.append(cur)
            name = m.group(2) or ('_anon%d' % i)
            cur = ('decl', name, pend + [ln]); pend = []
        elif ln and not ln[0].isspace() and (STRUCT.match(ln) or ln.startswith('#') or ln.startswith('import')):
            if cur: out.append(cur); cur = None
            out.append(('struct', pend + [ln])); pend = []
        else:
            if cur: cur[2].append(ln)
            else: out.append(('other', [ln]))
        i += 1
    if cur: out.append(cur)
    return out


def tokens(s):
    return set(re.findall(r"[A-Za-z_][A-Za-z_0-9'.]*", s))


def mentions(text, names):
    t = tokens(text)
    for x in t:
        for part in [x] + x.split('.'):
            if part in names: return True
    return False


def closure(M, seen=None):
    """the modules of Solutions.Sigma15R that M imports, transitively (original files)"""
    if seen is None: seen = set()
    for i in re.findall(r'^import Solutions\.Sigma15R\.(\w+)', open(os.path.join(SRC, M + '.lean')).read(), re.M):
        if i not in seen: seen.add(i); closure(i, seen)
    return seen


def main():
    os.makedirs(DST, exist_ok=True)
    kept = {'mkPar', 'dscOf'}
    chunks = {}
    for M in CHAIN:
        chunks[M] = split(open(os.path.join(SRC, M + '.lean')).read())
    # fixpoint over all modules: a decl is kept if its text mentions a kept name (its own name excluded)
    changed = True
    while changed:
        changed = False
        for M in CHAIN:
            for c in chunks[M]:
                if c[0] == 'decl' and c[1] not in kept:
                    body = '\n'.join(c[2])
                    if mentions(body, kept - {c[1]}):
                        kept.add(c[1]); changed = True
    report = []
    for M in CHAIN:
        src = open(os.path.join(SRC, M + '.lean')).read()
        imps = re.findall(r'^import Solutions\.Sigma15R\.(\w+)', src, re.M)
        head = ['import Solutions.Sigma15R.' + M] + ['import Solutions.Sigma15R.%s3' % i for i in CHAIN if i in closure(M) and i != M]
        body = []
        for c in chunks[M]:
            if c[0] == 'struct':
                ln = c[1][-1]
                if ln.startswith('import'): continue
                if ln.startswith('#'):
                    if mentions(ln, kept): body += c[1]
                    continue
                body += [l.replace('namespace ' + NS, 'namespace ' + NS + '.P3').replace('end ' + NS, 'end ' + NS + '.P3')
                         if (l.strip() == 'namespace ' + NS or l.strip() == 'end ' + NS) else l for l in c[1]]
            elif c[0] == 'decl':
                if c[1] in kept:
                    body += c[2]; report.append('%s.%s' % (M, c[1]))
            else:
                if M == CHAIN[0] or any(l.startswith('/-!') for l in c[1]): pass
        text = '\n'.join(head + ['/-! Program 3 (generated by rotlat/C/chain3.py from %s.lean; do not edit): the declarations of %s that depend on `mkPar`, in `%s.P3`. -/' % (M, M, NS)] + body) + '\n'
        if M in ('PrK', 'PrNs'):   # mkPar and its mirror dscOf (the proofs identify the two)
            r_old, r_new = (OLD_R, NEW_R) if M == 'PrK' else (OLD_R[2:], NEW_R[2:].replace('\n    let', '\n  let'))
            assert r_old in text and OLD_TH in text
            text = text.replace(r_old, r_new).replace(OLD_TH, NEW_TH)
        open(os.path.join(DST, M + '3.lean'), 'w').write(text)
    print('\n'.join(report))


main()
