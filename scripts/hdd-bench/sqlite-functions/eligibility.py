#!/usr/bin/env python3
"""Audit executable STT_FUNC ranges in the pinned SQLite ELF.

The receipt is an input manifest for kernel proofs. It records every defined,
positive-size STT_FUNC symbol strictly smaller than one 4 KiB sector whose
virtual address maps identically through an executable file-backed section and
an executable PT_LOAD. GNU readelf is used only as a transcript/version input.
"""
from __future__ import annotations
import argparse, hashlib, json, struct, subprocess
from collections import Counter, defaultdict
from pathlib import Path

ELF_HDR = struct.Struct('<16sHHIQQQIHHHHHH')
PHDR = struct.Struct('<IIQQQQQQ')
SHDR = struct.Struct('<IIQQQQIIQQ')
SYM = struct.Struct('<IBBHQQ')
STT_FUNC, STT_GNU_IFUNC = 2, 10
SHT_PROGBITS, SHT_SYMTAB, SHT_DYNSYM = 1, 2, 11
SHF_EXECINSTR = 4
SHN_UNDEF = 0
SHN_XINDEX = 0xffff

def cstr(blob: bytes, off: int) -> str:
    if off >= len(blob): return ''
    end = blob.find(b'\0', off)
    return blob[off:end if end >= 0 else len(blob)].decode('utf-8', 'replace')

def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument('elf', type=Path)
    ap.add_argument('--out', type=Path, required=True)
    ap.add_argument('--readelf', type=Path, help='combined readelf transcript to record')
    args = ap.parse_args()
    blob = args.elf.read_bytes()
    if len(blob) < ELF_HDR.size: raise SystemExit('truncated ELF header')
    ident, et, em, ev, entry, phoff, shoff, flags, ehs, phes, phnum, shes, shnum, shstr = ELF_HDR.unpack_from(blob)
    if ident[:7] != b'\x7fELF\x02\x01\x01': raise SystemExit('expected ELF64 little endian')
    if (et, em, ev, ehs, phes, shes) != (3, 62, 1, 64, 56, 64): raise SystemExit('unexpected ELF header')
    ph = [PHDR.unpack_from(blob, phoff + i*phes) for i in range(phnum)]
    sh = [SHDR.unpack_from(blob, shoff + i*shes) for i in range(shnum)]
    shstrtab = blob[sh[shstr][4]:sh[shstr][4]+sh[shstr][5]]
    names = [cstr(shstrtab, row[0]) for row in sh]
    exec_sections = []
    for i, row in enumerate(sh):
        typ, addr, off, size, fl = row[1], row[3], row[4], row[5], row[2]
        if typ == SHT_PROGBITS and fl & SHF_EXECINSTR and size:
            exec_sections.append({'index': i, 'name': names[i], 'addr': addr, 'offset': off, 'size': size,
                                  'end': off+size, 'addr_end': addr+size})
    exec_loads = [{'index': i, 'offset': row[2], 'vaddr': row[3], 'filesz': row[5],
                   'end': row[2]+row[5], 'addr_end': row[3]+row[5], 'flags': row[1]}
                  for i,row in enumerate(ph) if row[0] == 1 and row[1] & 1 and row[5]]
    def section_map(value, size):
        hits = [s for s in exec_sections if s['addr'] <= value and value + size <= s['addr_end']]
        return hits[0] if len(hits) == 1 else None
    def load_map(value, size):
        hits = [s for s in exec_loads if s['vaddr'] <= value and value + size <= s['addr_end']]
        return hits[0] if len(hits) == 1 else None
    tables = []
    rows = []
    categories = Counter()
    for si, sec in enumerate(sh):
        if sec[1] not in (SHT_SYMTAB, SHT_DYNSYM): continue
        table = names[si]
        strsec = sh[sec[6]]
        strtab = blob[strsec[4]:strsec[4]+strsec[5]]
        count = sec[5] // sec[9]
        tabcats = Counter()
        for index in range(count):
            no, info, other, ndx, value, size = SYM.unpack_from(blob, sec[4] + index*sec[9])
            typ, bind = info & 0xf, info >> 4
            if typ not in (STT_FUNC, STT_GNU_IFUNC): continue
            tabcats['function_entries'] += 1; categories['function_entries'] += 1
            kind = 'defined'
            if ndx == SHN_UNDEF: kind = 'undefined'
            elif typ == STT_GNU_IFUNC: kind = 'ifunc'
            elif size == 0: kind = 'zero_size'
            elif size >= 4096: kind = 'oversize'
            else:
                ss, pp = section_map(value, size), load_map(value, size)
                if ss is None or pp is None: kind = 'nonexec_or_unbacked'
                else:
                    section_offset = ss['offset'] + value - ss['addr']
                    load_offset = pp['offset'] + value - pp['vaddr']
                    if section_offset != load_offset: kind = 'mapping_disagreement'
                    elif load_offset + size > len(blob): kind = 'file_bounds'
                    else:
                        row = {'table': table, 'index': index, 'name': cstr(strtab, no),
                               'binding': bind, 'visibility': other, 'type': typ,
                               'section_index': ndx, 'section': ss['name'],
                               'pt_load_index': pp['index'], 'value': value,
                               'file_offset': load_offset, 'width': size,
                               'end_exclusive': load_offset + size,
                               'bytes_hex': blob[load_offset:load_offset+size].hex()}
                        rows.append(row); kind = 'eligible'
            tabcats[kind] += 1; categories[kind] += 1
        tables.append({'name': table, 'section_index': si, 'entries': count, 'function_categories': dict(sorted(tabcats.items()))})
    ranges = [(r['file_offset'], r['width']) for r in rows]
    distinct = sorted(set(ranges))
    grouped = defaultdict(list)
    for r in rows: grouped[(r['file_offset'], r['width'])].append(r)
    aliases = [ {'file_offset': k[0], 'width': k[1], 'symbols': [f"{x['table']}[{x['index']}] {x['name']}" for x in v]}
                for k,v in sorted(grouped.items()) if len(v)>1 ]
    ordered = sorted((a, a+w) for a,w in distinct)
    union = []
    for a,z in ordered:
        if union and a <= union[-1][1]: union[-1] = [union[-1][0], max(union[-1][1], z)]
        else: union.append([a,z])
    overlap_pairs = []
    for i,(a,z) in enumerate(sorted((r['file_offset'],r['end_exclusive']) for r in rows)):
        for c,d in sorted((r['file_offset'],r['end_exclusive']) for r in rows)[i+1:]:
            if c >= z: break
            overlap_pairs.append([a,z,c,d])
    def crossings(width): return sum(max(0, (r['end_exclusive']-1)//width - r['file_offset']//width) for r in rows)
    readelf = None
    if args.readelf and args.readelf.exists():
        readelf = {'path': str(args.readelf), 'sha256': hashlib.sha256(args.readelf.read_bytes()).hexdigest(),
                   'bytes': args.readelf.stat().st_size}
    receipt = {'schema': 'silmaril.hdd.sqlite.function-eligibility.v1',
      'input': {'path': str(args.elf), 'bytes': len(blob), 'sha256': hashlib.sha256(blob).hexdigest()},
      'commands': {'producer': 'bash tools/hdd-sqlite/build.sh <fresh-output-dir>',
                   'readelf': 'LC_ALL=C readelf --wide --sections --program-headers --dyn-syms --syms libsqlite3.so'},
      'readelf_transcript': readelf,
      'elf_header': {'e_type': et, 'e_machine': em, 'e_version': ev, 'e_phoff': phoff, 'e_phnum': phnum,
                     'e_shoff': shoff, 'e_shnum': shnum, 'e_shstrndx': shstr},
      'mapping': {'executable_sections': exec_sections, 'executable_file_backed_pt_loads': exec_loads,
                  'agreement_required': True, 'all_eligible_agree': True},
      'symbol_tables': tables,
      'counts': {'eligible_symbols': len(rows), 'symbol_byte_sum': sum(r['width'] for r in rows),
                 'distinct_ranges': len(distinct), 'distinct_range_byte_sum': sum(w for _,w in distinct),
                 'union_intervals': len(union), 'union_byte_sum': sum(z-a for a,z in union),
                 'alias_groups': len(aliases), 'alias_extra_symbols': sum(len(x['symbols'])-1 for x in aliases),
                 'overlap_pairs': len(overlap_pairs), 'sector_crossings_4KiB': crossings(4096),
                 'leaf_crossings_32KiB': crossings(32768),
                 'union_sectors_4KiB': sum((z-1)//4096-a//4096+1 for a,z in union),
                 'union_leaves_32KiB': sum((z-1)//32768-a//32768+1 for a,z in union),
                 'full_file_bytes': len(blob)},
      'exclusion_categories': dict(sorted(categories.items())),
      'aliases': aliases, 'overlap_examples': overlap_pairs[:100],
      'ranges': sorted(rows, key=lambda r: (r['file_offset'], r['width'], r['table'], r['index']))}
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(receipt, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(receipt['counts'], sort_keys=True))

if __name__ == '__main__': main()
