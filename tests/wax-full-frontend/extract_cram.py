import os, re, sys
root, out = sys.argv[1], sys.argv[2]
os.makedirs(out, exist_ok=True)
n = 0
for dp, _, fs in os.walk(root):
    for f in fs:
        if f != 'run.t':
            continue
        lines = open(os.path.join(dp, f), encoding='utf-8', errors='surrogateescape').read().split('\n')
        i = 0
        while i < len(lines):
            m = re.match(r"  \$ cat > (\S+\.wax) <<'?(\w+)'?", lines[i])
            if m:
                term = m.group(2)
                body = []
                i += 1
                while i < len(lines) and lines[i].startswith('  >'):
                    l = lines[i][4:] if lines[i].startswith('  > ') else lines[i][3:]
                    if l == term:
                        break
                    body.append(l)
                    i += 1
                n += 1
                name = os.path.basename(dp).replace('.t', '') + '__' + m.group(1)
                with open(os.path.join(out, f'{n:04d}_{name}'), 'w', encoding='utf-8', errors='surrogateescape') as fh:
                    fh.write('\n'.join(body) + '\n')
            i += 1
print(n)
