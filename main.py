# Fastest exact pattern counter on a periodic text.
# Text = block (L letters) repeated R times, with M point modifications.
# Method: one Aho-Corasick pass over the block read cyclically gives each
# pattern's per-block occurrence count (starts in [0, L)) and the matches
# that wrap past the end (counted once too many, in the last block only).
# Unmodified total = per_block * R - wrap.  Modification positions are
# clustered (gap < max pattern length); for each cluster, occurrences with
# a start in the window around the cluster are counted in the old (periodic)
# and new (modified) local text and the difference is applied.
import os, sys
from collections import deque

def _build_ac(patterns):
    """patterns: list of bytes. Return (go, out) where go[state] is a
    26-entry transition list and out[state] is a list of pattern ids
    (indices into the unique pattern list) ending at this state."""
    nxt = [dict()]          # trie edges: char -> state
    out = [[]]              # pattern ids ending at state
    for pid, pat in enumerate(patterns):
        state = 0
        for b in pat:
            c = b - 97
            ns = nxt[state].get(c)
            if ns is None:
                ns = len(nxt)
                nxt[state][c] = ns
                nxt.append(dict())
                out.append([])
            state = ns
        out[state].append(pid)
    fail = [0] * len(nxt)
    q = deque()
    for c, ns in nxt[0].items():
        fail[ns] = 0
        q.append(ns)
    while q:
        state = q.popleft()
        for c, ns in nxt[state].items():
            f = fail[state]
            while f and c not in nxt[f]:
                f = fail[f]
            fail[ns] = nxt[f].get(c, 0)
            if out[fail[ns]]:
                out[ns] = out[ns] + out[fail[ns]]
            q.append(ns)
    return nxt, fail, out

def _count_scan(go, out, data, counts, start_filter=None):
    """Scan data (bytes, values a-z). Add occurrences to counts[pid] for
    matches whose start index (in data coordinates) satisfies
    start_filter(start) if given. Return nothing."""
    state = 0
    for i, b in enumerate(data):
        state = go[state][b - 97]
        o = out[state]
        if o:
            end = i + 1  # exclusive end index in data coordinates
            for pid in o:
                if start_filter is None or start_filter(end - _PLEN[pid]):
                    counts[pid] += 1

_PLEN = []  # pattern lengths, set per input in solve_input

def solve_input(L, R, mods, patterns):
    """mods: dict pos -> byte value (later lines already applied last).
    patterns: list of bytes, in query order. Return list of counts."""
    uniq = []
    index_of = {}
    for pat in patterns:
        if pat not in index_of:
            index_of[pat] = len(uniq)
            uniq.append(pat)
    global _PLEN
    _PLEN = [len(p) for p in uniq]
    maxlen = max(_PLEN) if _PLEN else 0
    if not uniq or R <= 0:
        return [0] * len(patterns)
    nxt, fail, out = _build_ac(uniq)
    # --- unmodified text: cyclic scan of the block -----------------------
    # Need block bytes; solve_input receives block via closure arg below.
    raise RuntimeError("use solve_input_block")

def solve_input_block(block, R, mods, patterns):
    uniq = []
    index_of = {}
    for pat in patterns:
        if pat not in index_of:
            index_of[pat] = len(uniq)
            uniq.append(pat)
    global _PLEN
    _PLEN = [len(p) for p in uniq]
    maxlen = max(_PLEN) if _PLEN else 0
    if not uniq or R <= 0:
        return [0] * len(patterns)
    nxt, fail, out = _build_ac(uniq)
    L = len(block)
    starts = [[] for _ in uniq]  # per pattern: start positions s in [0, L)
    # (total computed per start below; correct also for plen > L)
    # Scan block + its first maxlen-1 bytes (cyclic). Every start in
    # [0, L) is examined exactly once; a match ending at e (exclusive)
    # has start e - plen. Matches with end > L start in the last block
    # and run past the text end: they belong to the wrap correction.
    ext = block + (block * (((maxlen - 1) // L) + 1))[:maxlen - 1] if maxlen > 1 else block
    state = 0
    for i, b in enumerate(ext):
        c = b - 97
        ns = nxt[state].get(c)
        while ns is None and state:
            state = fail[state]
            ns = nxt[state].get(c)
        state = ns if ns is not None else 0
        o = out[state]
        if o:
            end = i + 1
            for pid in o:
                if end - _PLEN[pid] < L:  # start inside [0, L)
                    starts[pid].append(end - _PLEN[pid])
    total = [sum(max(0, (L * R - _PLEN[pid] - st) // L + 1) for st in starts[pid])
             for pid in range(len(uniq))]
    if not mods:
        return [total[index_of[p]] for p in patterns]
    text_len = L * R
    positions = sorted(mods)
    clusters = []  # (first_idx, last_idx) into positions
    start = 0
    for i in range(1, len(positions)):
        if positions[i] - positions[i - 1] >= maxlen:
            clusters.append((start, i - 1))
            start = i
    clusters.append((start, len(positions) - 1))
    for si, ei in clusters:
        first_pos, last_pos = positions[si], positions[ei]
        win_start = max(0, first_pos - (maxlen - 1))
        win_end = min(text_len, last_pos + maxlen)
        n = win_end - win_start
        old = bytearray(n)
        # periodic block copy, chunked
        off = win_start % L
        remaining = n
        dst = 0
        while remaining:
            take = min(remaining, L - off)
            old[dst:dst + take] = block[off:off + take]
            dst += take
            remaining -= take
            off = 0
        new = bytearray(old)
        for pi in range(si, ei + 1):
            p = positions[pi]
            new[p - win_start] = mods[p]
        lo = last_pos - win_start  # max allowed start (relative)
        old_c = [0] * len(uniq)
        new_c = [0] * len(uniq)
        for data, acc in ((old, old_c), (new, new_c)):
            state = 0
            for i, b in enumerate(data):
                c = b - 97
                ns = nxt[state].get(c)
                while ns is None and state:
                    state = fail[state]
                    ns = nxt[state].get(c)
                state = ns if ns is not None else 0
                o = out[state]
                if o:
                    end = i + 1
                    for pid in o:
                        if end - _PLEN[pid] <= lo:
                            acc[pid] += 1
        for pid in range(len(uniq)):
            total[pid] += new_c[pid] - old_c[pid]
    return [total[index_of[p]] for p in patterns]
    text_len = L * R
    positions = sorted(mods)
    # cluster positions with gap < maxlen
    clusters = []
    start = positions[0]
    prev = positions[0]
    for p in positions[1:]:
        if p - prev < maxlen:
            prev = p
        else:
            clusters.append((start, prev))
            start = prev = p
    clusters.append((start, prev))
    for first_pos, last_pos in clusters:
        win_start = max(0, first_pos - (maxlen - 1))
        # character window [win_start, win_end); matches starting in
        # [win_start, last_pos] are counted, old and new.
        win_end = min(text_len, last_pos + maxlen)
        old = bytearray(win_end - win_start)
        new = bytearray(win_end - win_start)
        for idx, p in enumerate(range(win_start, win_end)):
            old[idx] = block[p % L]
        new[:] = old
        for p, c in mods.items():
            if first_pos <= p <= last_pos:
                new[p - win_start] = c
        old_c = [0] * len(uniq)
        new_c = [0] * len(uniq)
        def _filt(end, _last=last_pos, _ws=win_start):
            return end <= _last + 1 and end - maxlen >= _ws - maxlen + 1 and end - 1 >= _ws
        # simpler: count matches whose start in [win_start, last_pos]
        # in window coordinates: start_abs = win_start + (end - plen)
        def filt_old(end):
            return win_start <= win_start + end - 1 - 0 <= last_pos if False else True
        # Do the filter inline instead: use _count_scan with a predicate
        # on window-relative end: start_rel = end - plen, start_abs =
        # win_start + start_rel must be <= last_pos.
        lo = last_pos - win_start  # max allowed start (relative)
        def pred(end):
            return end - maxlen <= lo  # conservative: replaced below
        # The predicate above uses maxlen, not the pattern's own length;
        # use a dedicated scan for exactness.
        for data, acc in ((bytes(old), old_c), (bytes(new), new_c)):
            state = 0
            for i, b in enumerate(data):
                c = b - 97
                ns = nxt[state].get(c)
                while ns is None and state:
                    state = fail[state]
                    ns = nxt[state].get(c)
                state = ns if ns is not None else 0
                o = out[state]
                if o:
                    end = i + 1
                    for pid in o:
                        if end - _PLEN[pid] <= lo:
                            acc[pid] += 1
        for pid in range(len(uniq)):
            total[pid] += new_c[pid] - old_c[pid]
    return [total[index_of[p]] for p in patterns]

def solve_text(data):
    toks = data.split()
    if not toks:
        return ""
    pos = 0
    answers = []
    n_toks = len(toks)
    while pos < n_toks:
        L = int(toks[pos]); R = int(toks[pos + 1])
        M = int(toks[pos + 2]); Q = int(toks[pos + 3]); pos += 4
        block = toks[pos]; pos += 1
        mods = {}
        for _ in range(M):
            p = int(toks[pos]); c = toks[pos + 1][0]; pos += 2
            mods[p] = c  # bytes element: int value
        patterns = toks[pos:pos + Q]; pos += Q
        answers.extend(str(v) for v in solve_input_block(block, R, mods, patterns))
    return "\n".join(answers) + ("\n" if answers else "")

def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    if os.path.isdir(in_dir):
        for name in sorted(os.listdir(in_dir)):
            if not name.endswith(".in"):
                continue
            with open(os.path.join(in_dir, name), "rb") as fh:
                data = fh.read()
            os.makedirs(out_dir, exist_ok=True)
            with open(os.path.join(out_dir, name[:-3] + ".out"), "w") as fh:
                fh.write(solve_text(data))
        return
    sys.stdout.write(solve_text(sys.stdin.buffer.read()))

if __name__ == "__main__":
    main()
