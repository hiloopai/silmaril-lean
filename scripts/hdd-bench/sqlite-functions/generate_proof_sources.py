#!/usr/bin/env python3
"""Emit the bounded C7 4 KiB proof sources from the public range manifest.

The generated files contain no byte stores. They import the generated fixture
modules supplied by the detached fixture checkout.
"""
import argparse, json, tomllib
from pathlib import Path

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--ranges',type=Path,default=Path('scripts/hdd-bench/sqlite-functions/eligible-ranges.json')); ap.add_argument('--fixture',type=Path,required=True); ap.add_argument('--elf',type=Path,required=True); ap.add_argument('--out',type=Path,required=True); a=ap.parse_args()
    d=json.loads(a.ranges.read_text()); blob=a.elf.read_bytes(); store=a.fixture/'examples/lean-hdd-sqlite/stores/4096'; meta=tomllib.loads((store/'Store.toml').read_text()); regs=[json.loads(x) for x in (store/meta['registry_path']).read_text().splitlines()]; nodes={x['module']:x for x in regs}; root=meta['module']
    seen=set(); rows=[]
    for x in d['ranges']:
        k=(x['file_offset'],x['width'])
        if k in seen: continue
        seen.add(k); rows.append(x)
    def children(m): return [b for b in nodes[m].get('bindings',[]) if b['kind']=='child']
    def path(off,w):
        m=root; local=off; out=[]
        while nodes[m]['kind']!='leaf_blob':
            hit=None
            for b in children(m):
                c=nodes[b['target']]; st=c['start_byte']-nodes[m]['start_byte']
                if st<=local and local+w<=st+c['end_byte']-c['start_byte']: hit=(b,st); break
            if hit is None: raise ValueError((off,w,m,local))
            b,st=hit; out.append((b['theorem'],local-st)); local-=st; m=b['target']
        return out,m,local
    def val(x): return '0x'+blob[x['file_offset']:x['end_exclusive']][::-1].hex().lstrip('0') or '0'
    def head(ns): return ['module','import HddSqlite.S4096.Full',f'namespace {ns}','open Silmaril Silmaril.Machine.HDD']
    contained=head('HddFunctionRoute4096'); cross=head('HddFunctionCrossLeaf4096'); ci=xi=0
    for x in rows:
        off,w=x['file_offset'],x['width']; end=x['end_exclusive']; theorem=f'f_{ci:04d}_{off}_{w}'
        ps,leaf,local=path(off,w)
        if off//32768==(end-1)//32768:
            contained += [f'theorem {theorem} : HddSqlite.S4096.Full.read {off} {w} = some {val(x)} := by','  unfold HddSqlite.S4096.Full.read HddSqlite.slice','  rw [ite_eq_left (by decide)]','  rw [Generated.LeanHdd.SqliteS4096.readRange_inFile (by decide) (by decide)]']
            for th,lo in ps: contained.append(f'  rw [{th} {lo} {w} (by decide) (by decide)]')
            contained.append('  decide +kernel'); ci+=1
        else:
            lca,local,route=path(off,w)
            # path() stops at the first non-contained node, which is the LCA.
            # Unfolding that local tree and reducing it checks the two-leaf append.
            cross += [f'theorem {theorem} : HddSqlite.S4096.Full.read {off} {w} = some {val(x)} := by','  unfold HddSqlite.S4096.Full.read HddSqlite.slice','  rw [ite_eq_left (by decide)]','  rw [Generated.LeanHdd.SqliteS4096.readRange_inFile (by decide) (by decide)]']
            for th,lo in route: cross.append(f'  rw [{th} {lo} {w} (by decide) (by decide)]')
            cross += [f'  unfold {lca}.tree','  decide +kernel']; xi+=1
    contained.append('end HddFunctionRoute4096'); cross.append('end HddFunctionCrossLeaf4096'); a.out.mkdir(parents=True,exist_ok=True); (a.out/'RouteBatchLocal.lean').write_text('\n'.join(contained)+'\n'); (a.out/'CrossLcaBatch.lean').write_text('\n'.join(cross)+'\n'); print(json.dumps({'contained_ranges':ci,'cross_leaf_ranges':xi},sort_keys=True))
if __name__=='__main__': main()
