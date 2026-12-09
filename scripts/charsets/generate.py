#!/usr/bin/env python3
"""Generate the mapping tables of `Silmaril.Formats.Charsets` from pinned public sources.

Every source is a fixed file: a versioned path on unicode.org, or a raw file of a
GitHub repository at a pinned commit. Each file's SHA-256 is pinned below and checked
before anything is read; a changed file is an error, not an update.

    python3 -I scripts/charsets/generate.py SOURCES_DIR --fetch   # download into an empty SOURCES_DIR
    python3 -I scripts/charsets/generate.py SOURCES_DIR           # rewrite the Lean tables
    python3 -I scripts/charsets/generate.py SOURCES_DIR --check   # fail if a table is out of date

Besides rendering, the script checks the sources against each other (see `crosscheck`):
the ISO/IEC 8859 tables map 00..9F to U+0000..U+009F, every IBM table decodes all 256 bytes,
Microsoft's CP037/CP500 agree with IBM's, Tables 2 and 3 of UTR #16 are inverse permutations
and agree with its Table 4, SHIFTJIS.TXT agrees with the Shift-JIS column of JIS0208.TXT, and
it prints the counts and digests that `Silmaril/Formats/Charsets/*/Tests.lean` asserts.
"""
import hashlib, html, pathlib, re, sys, urllib.request

ROOT = pathlib.Path(__file__).resolve().parents[2]
OUT = ROOT / "Silmaril/Formats/Charsets"

UNICODE = "https://www.unicode.org/Public/MAPPINGS"
ICU_COMMIT = "ddc6b66926bfac6036144ca9902992a0d6d50af9"  # tag release-79.1
ICU = f"https://raw.githubusercontent.com/unicode-org/icu/{ICU_COMMIT}/icu4c/source/data/mappings"
WHATWG_COMMIT = "7d2e3e08e11f57ba1b080390b490d53648c6f69c"
WHATWG = f"https://raw.githubusercontent.com/whatwg/encoding/{WHATWG_COMMIT}"

ISO_PARTS = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16]  # part 12 was never published
ISO_SHA = {
    1: "2a06a462bf74ae65a77b700f235ac05156ac20f4aaefe39f09cc20d50628bb5e",
    2: "020946e114335b17e7d29fe8a8449786cffed714cf409b11d0b3a375197188d1",
    3: "23b2d7815946cb1232c71a1543033afc396c750ffa19a3771662cf23e6194552",
    4: "e717699903bef2144234279a598ce39b44502942c9cc23a2ce2069a65f46b00d",
    5: "9a2efea39673f95c5daa277c46ad09a41e95f27c225270424a604d033db9bd8f",
    6: "7012241bd7143a3bf98861e497cd3cc092edebc3e063fc7d576420f22d22f11e",
    7: "94f4a1c89ba6b2e1c1f8b30676cb5d15f232dbac36ae4ad20018a65e0f3fb9a3",
    8: "cbe3205c5c6f92589d6a8673d56c51d89659ae290185457e6e2f81fee7a1ad2d",
    9: "4397082eb5cbbc299264b3b73405cc0946ec5c79328eb9de75f8a5da1ab8e712",
    10: "3441c37377c6721586255282ef4302c0ca61796674361959b3a2591f823a0e67",
    11: "a6c8891b5e43bbcf55ac356b0a31be8c8322a09fba183b7b7507e9252587bc13",
    13: "375cc8d45b331c29e5630bf5c821c85572ffba60487d4d279341bbd13f46750f",
    14: "5e72e1c79b2907504111c0965953261c4584cb984465cd88d616452c12fd3782",
    15: "bc72d7bd5be1d15bdad8e684f9ae9f573c361bb73812c3084ed1b7622a05e58f",
    16: "9164ce844b2bf3f56805c2e9ab8453cc53868757e7f75c4b8dcee7376894d55c",
}

# (CCSID, ICU file stem, SHA-256). The ICU `ibm-*` tables are IBM's CDRA tables converted by
# `rptp2ucm` (see each file's header).
IBM = [
    (37, "ibm-37_P100-1995", "e9ad7c15223a7155c07bd1b3a437a28792882112a0d35e6b0a7eef404322d8ba"),
    (273, "ibm-273_P100-1995", "64d89b4eabd7b77ae9bdef296998a8c7b31741e43541be0dfd6d0d72b9199a35"),
    (277, "ibm-277_P100-1995", "d3f634be4182eb2c5855f6537b55a7695ad104f6f6002276d30ed1b6f86301c3"),
    (278, "ibm-278_P100-1995", "faf829f226d7ea18120ce32ddf590bfca877aba776faf93f81444155df578b78"),
    (280, "ibm-280_P100-1995", "20418d4541363a606c1540e90a392ee30cf8ecaa54b41815c85f3954d42b59bd"),
    (284, "ibm-284_P100-1995", "3273c3a1c0df35467787153f8bec20068ccc03d2b9523fe05b8b1bd21f463174"),
    (285, "ibm-285_P100-1995", "570c03577bad601823f2de56e6e4a514b4bb9e6fc1ed1e198e3dcdb8aa369d57"),
    (297, "ibm-297_P100-1995", "3d51e5bae55e469279e67aa1e1c8ce95b2757264b1fe89b5708b062835a1bd05"),
    (500, "ibm-500_P100-1995", "a14579869168fee8e85e0e61e695d4cc61cc5713d1c17cd0ba6a9386e0e72410"),
    (871, "ibm-871_P100-1995", "b32a814947cbe28c0596281ea8fff0f0708e6e8cc28dc94476c5b898944a79c7"),
    (1047, "ibm-1047_P100-1995", "98ee26f42499be1bbfaeb6ecd69fb08ab305ea49a48b717c9804008537e8edea"),
    (1140, "ibm-1140_P100-1997", "e57fc29dd0ef28475c86e4c455b7d10ad82c5a6bd12f39b078b29a4e8289cd85"),
    (1141, "ibm-1141_P100-1997", "4a2089feda91dfe5a6ed7996d2b99d8d7595ed73635384974d0400f836af5977"),
    (1142, "ibm-1142_P100-1997", "6857e2c619f2e31867ec6d01edcd21952235fa5304a383a2512c7ba6070f43a4"),
    (1143, "ibm-1143_P100-1997", "47eb77b5d1d1dfd44ff7d64240bef77f131c11189a6175f3a3e51976e6a15539"),
    (1144, "ibm-1144_P100-1997", "b9f4e3a14ecc089bd4b5d9e7ce8dd74a893073f316e25a2908e149b2deb5e811"),
    (1145, "ibm-1145_P100-1997", "e8dfea6227b13ba129f979d59b84cd2d044f734b8f7b0a449d8a07767b3e4d9d"),
    (1146, "ibm-1146_P100-1997", "546b40fce3ba1e5c1f04e77c4d34c2fe23161c37659de795b3aa341dbe8f5406"),
    (1147, "ibm-1147_P100-1997", "2a0ae33bfed0ec7769ec40a69745860a6a5d42ac9f16c1dc99db4025cd338f2e"),
    (1148, "ibm-1148_P100-1997", "5c08f8f6d5c9b3a1822258aecc657def49fcfa12fa0f6454333dae81a32a07fb"),
    (1149, "ibm-1149_P100-1997", "aedcb85719c66f8050713e0da96a8290b45de1068bb7e44e082fcf28a1c2bb88"),
]
# The Country Extended Code Pages and their euro updates (CCSID 1140..1149).
EURO = {37: 1140, 273: 1141, 277: 1142, 278: 1143, 280: 1144, 284: 1145, 285: 1146,
        297: 1147, 500: 1148, 871: 1149}

# name -> (url, sha256)
SOURCES = {f"iso/8859-{n}.TXT": (f"{UNICODE}/ISO8859/8859-{n}.TXT", ISO_SHA[n]) for n in ISO_PARTS}
SOURCES.update({f"ucm/{stem}.ucm": (f"{ICU}/{stem}.ucm", sha) for _, stem, sha in IBM})
SOURCES.update({
    "ms/CP1252.TXT": (f"{UNICODE}/VENDORS/MICSFT/WINDOWS/CP1252.TXT",
                      "f607ae328b4dff5e9bfef725f5fff0ae23f38797f8a5b95998a0d2735c0e8fad"),
    "ms/CP932.TXT": (f"{UNICODE}/VENDORS/MICSFT/WINDOWS/CP932.TXT",
                     "c9bc0b0cd42e0fbcb82a09635bb5abed86afbdd4abc9e76fa5716638217cb59f"),
    "ms/CP037.TXT": (f"{UNICODE}/VENDORS/MICSFT/EBCDIC/CP037.TXT",
                     "794ec1593c5bc95c2df9efb388ba8943b770db163a1076002cde647a268566b1"),
    "ms/CP500.TXT": (f"{UNICODE}/VENDORS/MICSFT/EBCDIC/CP500.TXT",
                     "b7c0a76359e222e5b51045d9c591b682b8d7a23a5629d909dc663d34daf2fcf0"),
    "jis/SHIFTJIS.TXT": (f"{UNICODE}/OBSOLETE/EASTASIA/JIS/SHIFTJIS.TXT",
                         "52d6467329db0753c4a658591a3b2b2efdf9bef39ea11d6d1c0c4187917a2368"),
    "jis/JIS0208.TXT": (f"{UNICODE}/OBSOLETE/EASTASIA/JIS/JIS0208.TXT",
                        "1c571870457f19c97720631fa83ee491549a96ba1436da1296786a67d8632e87"),
    "whatwg/index-windows-1252.txt": (f"{WHATWG}/index-windows-1252.txt",
                                      "2c5fa192d566f92b8b9e6e116255b1f94016b4ece5b9dacb3b98be70b8c60795"),
    "whatwg/index-jis0208.txt": (f"{WHATWG}/index-jis0208.txt",
                                 "341dcde7e8b984e9c7bbf5ed75c8da7c6087d47083a1a2b3ed558bfd5bef9468"),
    "utr/tr16-8.html": ("https://www.unicode.org/reports/tr16/tr16-8.html",
                        "6470689b1f2d7ba372dc18c5b4c6b48d328badf66cfd07a3af9d1d4100ffac21"),
})

UNDEF = None


def fetch(src):
    for name, (url, _) in SOURCES.items():
        path = src / name
        if path.exists():
            continue
        path.parent.mkdir(parents=True, exist_ok=True)
        with urllib.request.urlopen(url, timeout=60) as r:
            path.write_bytes(r.read())


def read(src, name):
    raw = (src / name).read_bytes()
    url, sha = SOURCES[name]
    if hashlib.sha256(raw).hexdigest() != sha:
        sys.exit(f"{src / name} is not {url} (SHA-256 {sha})")
    return raw.decode("utf-8")


# ---------------------------------------------------------------- parsers

def format_a(text, width=2):
    """`0xXX<TAB>0xUUUU` lines of the unicode.org mapping files. Unmapped rows have no code point."""
    out = {}
    for line in text.splitlines():
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        cols = line.split()
        if not cols[0].startswith("0x"):  # Microsoft's EBCDIC files end with a DOS EOF byte
            continue
        b = int(cols[0], 16)
        assert b not in out, (line,)
        out[b] = int(cols[1], 16) if len(cols) > 1 else UNDEF
    return out


def ucm(text):
    """Decoding entries of an ICU `.ucm` table: round trips `|0` and decode-only `|3`."""
    out = {}
    for line in text.splitlines():
        m = re.match(r"<U([0-9A-F]{4,6})> \\x([0-9A-F]{2}) \|([0-3])$", line.strip())
        if m and m[3] in "03":
            b = int(m[2], 16)
            assert b not in out, line
            out[b] = int(m[1], 16)
    return out


def whatwg_index(text):
    out = {}
    for line in text.splitlines():
        if line.startswith("#") or not line.strip():
            continue
        p, cp = line.split("\t")[:2]
        out[int(p)] = int(cp, 16)
    return out


def utr16_table(text, caption):
    a = text.find(caption)
    assert a >= 0, caption
    rows = re.split(r"<tr[^>]*>", text[a:text.find("</table>", a)])[1:]
    out = {}
    for r in rows:
        cells = [html.unescape(re.sub(r"<[^>]+>", "", c)).strip() for c in re.split(r"<td[^>]*>", r)[1:]]
        if cells and re.fullmatch(r"[0-9A-F]-", cells[0]):
            assert len(cells) == 17, cells
            for lo, c in enumerate(cells[1:]):
                out[int(cells[0][0], 16) * 16 + lo] = c
    assert len(out) == 256, (caption, len(out))
    return out


def sjis_pointer(lead, trail):
    off = 0x81 if lead < 0xA0 else 0xC1
    toff = 0x40 if trail < 0x7F else 0x41
    return (lead - off) * 188 + trail - toff


# ---------------------------------------------------------------- Lean rendering

HEADER = "module\n\npublic import Silmaril.Formats.Charsets.Core.Defs\n"


def hexcodes(codes, indent="  "):
    rows = []
    for i in range(0, len(codes), 8):
        rows.append(indent + ", ".join("undef " if c is UNDEF else f"0x{c:04X}" for c in codes[i:i + 8]))
    return "#[\n" + ",\n".join(r.rstrip() for r in rows) + "]"


def source_term(title, url, version, name):
    return (f'{{ title := "{title}"\n    url := "{url}"\n    version := "{version}"\n'
            f'    sha256 := "{SOURCES[name][1]}" }}')


def lean_string(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def runs(table, width=40):
    """`(pointer, "chars")` runs of consecutive defined pointers, at most `width` characters each
    and never crossing a 94-cell row (one ku of JIS X 0208)."""
    out, cur = [], None
    for p in sorted(table):
        if cur and p == cur[0] + len(cur[1]) and p % 94 != 0 and len(cur[1]) < width:
            cur[1].append(chr(table[p]))
        else:
            cur = (p, [chr(table[p])])
            out.append(cur)
    return [(p, "".join(cs)) for p, cs in out]


def render_runs(rs):
    return "[\n" + ",\n".join(f"  ({p}, {lean_string(s)})" for p, s in rs) + "]"


def digest(pairs):
    """The order-sensitive digest that `Charsets.digest` computes in Lean (`Core/Defs.lean`)."""
    h = 0
    for code, cp in pairs:
        h = (h * 1000003 + code * 0x110000 + cp + 1) % ((1 << 61) - 1)
    return h


# ---------------------------------------------------------------- tables

def iso8859(src):
    parts = {}
    for n in ISO_PARTS:
        text = read(src, f"iso/8859-{n}.TXT")
        m = format_a(text)
        assert all(m.get(b) == b for b in range(0xA0)), f"8859-{n}: 00..9F are not U+0000..U+009F"
        name = re.search(r"Name:\s+(.*?) to Unicode", text)[1]
        ver = re.search(r"Table version:\s+(\S+)", text)[1]
        date = re.search(r"#\s+Date:\s+(.*)", text.split("Table format")[1])[1].strip()
        parts[n] = (name, f"table {ver}, {date}", [m.get(b, UNDEF) for b in range(0xA0, 0x100)])
    lines = [HEADER, "/-! # ISO/IEC 8859: the Unicode mapping tables, bytes A0..FF\n",
             "Generated by `scripts/charsets/generate.py` from the Unicode Consortium's",
             f"<{UNICODE}/ISO8859/> tables. Do not edit by hand. Every table maps 00..9F to",
             "U+0000..U+009F (checked by the generator), so only A0..FF is stored; `undef` marks a byte",
             "the part leaves unassigned. -/", "", "@[expose] public section", "",
             "namespace Silmaril.Formats.Charsets.Iso8859.Mapping", "",
             "open Silmaril.Formats.Charsets", ""]
    for n, (name, ver, codes) in parts.items():
        lines += [f"/-- {name}: the source table. -/",
                  f"def source{n} : Source :=",
                  "  " + source_term(f"{name} to Unicode", SOURCES[f'iso/8859-{n}.TXT'][0], ver, f"iso/8859-{n}.TXT"),
                  "",
                  f"/-- {name}, bytes A0..FF. -/",
                  f"def upper{n} : Array Nat := " + hexcodes(codes), ""]
    lines += ["end Silmaril.Formats.Charsets.Iso8859.Mapping", ""]
    write("Iso8859/Mapping/Defs.lean", "\n".join(lines))
    return {n: list(range(0xA0)) + c for n, (_, _, c) in parts.items()}


def windows1252(src):
    ms = format_a(read(src, "ms/CP1252.TXT"))
    assert len(ms) == 256
    ww = whatwg_index(read(src, "whatwg/index-windows-1252.txt"))
    assert sorted(ww) == list(range(128))
    msc = [ms[b] for b in range(256)]
    assert msc[:0x80] == list(range(0x80))
    wwc = [ww[p] for p in range(128)]
    lines = [HEADER, "/-! # windows-1252: Microsoft's table and the WHATWG index\n",
             "Generated by `scripts/charsets/generate.py`. Do not edit by hand. -/", "",
             "@[expose] public section", "", "namespace Silmaril.Formats.Charsets.Windows1252.Mapping", "",
             "open Silmaril.Formats.Charsets", "",
             "/-- Microsoft's code page 1252 table on unicode.org (bytes 00..FF). -/",
             "def microsoftSource : Source :=",
             "  " + source_term("cp1252_WinLatin1 to Unicode", SOURCES["ms/CP1252.TXT"][0],
                                "table 2.01, 1998 April 15", "ms/CP1252.TXT"), "",
             "/-- Microsoft's table, bytes 00..FF; five bytes are `#UNDEFINED`. -/",
             "def microsoft : Array Nat := " + hexcodes(msc), "",
             "/-- The WHATWG Encoding Standard's single-byte index for windows-1252. -/",
             "def whatwgSource : Source :=",
             "  " + source_term("index-windows-1252.txt (WHATWG Encoding Standard)",
                                SOURCES["whatwg/index-windows-1252.txt"][0], f"commit {WHATWG_COMMIT}",
                                "whatwg/index-windows-1252.txt"), "",
             "/-- The WHATWG index: pointer `p` is byte `0x80 + p`. Bytes 00..7F are ASCII. -/",
             "def whatwgUpper : Array Nat := " + hexcodes(wwc), "",
             "end Silmaril.Formats.Charsets.Windows1252.Mapping", ""]
    write("Windows1252/Mapping/Defs.lean", "\n".join(lines))
    return msc, list(range(0x80)) + wwc


def ebcdic(src):
    pages = {}
    for ccsid, stem, _ in IBM:
        m = ucm(read(src, f"ucm/{stem}.ucm"))
        assert sorted(m) == list(range(256)), stem
        pages[ccsid] = [m[b] for b in range(256)]
    for name, ccsid in (("ms/CP037.TXT", 37), ("ms/CP500.TXT", 500)):
        ms = format_a(read(src, name))
        assert [ms[b] for b in range(256)] == pages[ccsid], f"{name} disagrees with IBM {ccsid}"
    latin = {c for c in pages if sorted(pages[c]) == list(range(256))}
    euro_bytes = {}
    for base, eu in EURO.items():
        diff = [b for b in range(256) if pages[base][b] != pages[eu][b]]
        assert diff and len(diff) == 1 and pages[base][diff[0]] == 0xA4 and pages[eu][diff[0]] == 0x20AC, (base, diff)
        euro_bytes[base] = diff[0]
    lines = [HEADER, "/-! # IBM EBCDIC single-byte code pages\n",
             "Generated by `scripts/charsets/generate.py` from IBM's CDRA tables as distributed in ICU",
             f"(`icu4c/source/data/mappings`, commit `{ICU_COMMIT}`, tag `release-79.1`). Do not",
             "edit by hand. Each table is the decoding direction: the round-trip (`|0`) entries; none of",
             "these tables has decode-only (`|3`) entries, and every byte is mapped. -/", "",
             "@[expose] public section", "", "namespace Silmaril.Formats.Charsets.Ebcdic.Mapping", "",
             "open Silmaril.Formats.Charsets", ""]
    for ccsid, stem, _ in IBM:
        name = f"ucm/{stem}.ucm"
        lines += [f"/-- CCSID {ccsid:03d}: the source table. -/",
                  f"def source{ccsid:03d} : Source :=",
                  "  " + source_term(f"ICU {stem}.ucm (IBM CDRA)", SOURCES[name][0], f"ICU release-79.1", name), "",
                  f"/-- CCSID {ccsid:03d}, bytes 00..FF. -/",
                  f"def ibm{ccsid:03d} : Array Nat := " + hexcodes(pages[ccsid]), ""]
    lines += ["end Silmaril.Formats.Charsets.Ebcdic.Mapping", ""]
    write("Ebcdic/Mapping/Defs.lean", "\n".join(lines))
    return pages, latin, euro_bytes


def utf_ebcdic(src, pages):
    text = read(src, "utr/tr16-8.html")
    t2 = {k: int(v, 16) for k, v in utr16_table(text, "Table 2:").items()}
    t3 = {k: int(v, 16) for k, v in utr16_table(text, "Table 3:").items()}
    t4 = utr16_table(text, "Table 4:")
    assert sorted(t2.values()) == list(range(256))
    assert all(t3[t2[i]] == i for i in range(256)), "Tables 2 and 3 are not inverse"

    def flag(i8):
        if i8 < 0xA0:
            return "0" if (i8 < 0x20 or 0x7F <= i8) else "1"
        if i8 < 0xC0:
            return "9"
        for lead, n in ((0xE0, 2), (0xF0, 3), (0xF8, 4), (0xFC, 5), (0xFE, 6), (0x100, 7)):
            if i8 < lead:
                return str(n)
    assert all(t4[b] == flag(t3[b]) for b in range(256)), "Table 4 disagrees with Tables 1 and 3"
    # Single-byte UTF-EBCDIC is IBM-1047 with the LF/NL pairing swapped (UTR #16 §3.3).
    swap = {0x0A: 0x85, 0x85: 0x0A}
    assert all(pages[1047][t2[i]] == swap.get(i, i) for i in range(0xA0))
    lines = [HEADER, "/-! # UTF-EBCDIC byte maps (UTR #16, Tables 2, 3 and 4)\n",
             "Generated by `scripts/charsets/generate.py` from Unicode Technical Report #16, version 8",
             "(<https://www.unicode.org/reports/tr16/tr16-8.html>). Do not edit by hand. -/", "",
             "@[expose] public section", "", "namespace Silmaril.Formats.Charsets.UtfEbcdic.Mapping", "",
             "open Silmaril.Formats.Charsets", "",
             "/-- UTR #16 version 8, the source of the byte maps. -/",
             "def source : Source :=",
             "  " + source_term("UTR #16: UTF-EBCDIC", SOURCES["utr/tr16-8.html"][0],
                                "version 8, 2002-04-16", "utr/tr16-8.html"), "",
             "/-- Table 2: the UTF-EBCDIC byte of each I8 byte `00..FF`. -/",
             "def i8ToByte : Array Nat := " + hexcodes([t2[i] for i in range(256)]), "",
             "/-- Table 3: the I8 byte of each UTF-EBCDIC byte `00..FF`. -/",
             "def byteToI8 : Array Nat := " + hexcodes([t3[b] for b in range(256)]), "",
             "/-- Table 4: the shadow flag of each UTF-EBCDIC byte: `0` control, `1` graphic, `2..7` the",
             "length of the sequence it leads, `9` a trailing byte. -/",
             "def shadowFlags : Array Nat := #[\n" + ",\n".join(
                 "  " + ", ".join(t4[b] for b in range(r, r + 16)) for r in range(0, 256, 16)) + "]", "",
             "end Silmaril.Formats.Charsets.UtfEbcdic.Mapping", ""]
    write("UtfEbcdic/Mapping/Defs.lean", "\n".join(lines))


def shift_jis(src):
    sj = format_a(read(src, "jis/SHIFTJIS.TXT"))
    jis0208 = {}
    for line in read(src, "jis/JIS0208.TXT").splitlines():
        line = line.split("#", 1)[0].split()
        if line:
            jis0208[int(line[0], 16)] = int(line[2], 16)
    single = {b: c for b, c in sj.items() if b < 0x100}
    double = {b: c for b, c in sj.items() if b >= 0x100}
    assert double == jis0208, "SHIFTJIS.TXT and JIS0208.TXT disagree"
    jx0201 = {b: b for b in range(0x20, 0x7F)} | {0x5C: 0xA5, 0x7E: 0x203E} | \
             {b: 0xFF61 + b - 0xA1 for b in range(0xA1, 0xE0)}
    assert single == jx0201, "SHIFTJIS.TXT single bytes are not JIS X 0201"
    jis = {}
    for code, cp in double.items():
        lead, trail = code >> 8, code & 0xFF
        assert (0x81 <= lead <= 0x9F or 0xE0 <= lead <= 0xEF) and 0x40 <= trail <= 0xFC and trail != 0x7F
        jis[sj_pointer(lead, trail)] = cp

    cp932 = format_a(read(src, "ms/CP932.TXT"))
    s932 = {b: c for b, c in cp932.items() if b < 0x100}
    leads = [b for b, c in s932.items() if c is UNDEF and (0x81 <= b <= 0x9F or 0xE0 <= b <= 0xFC)]
    assert leads == list(range(0x81, 0xA0)) + list(range(0xE0, 0xFD))
    assert {b: c for b, c in s932.items() if c is not UNDEF} == \
        {b: b for b in range(0x80)} | {b: 0xFF61 + b - 0xA1 for b in range(0xA1, 0xE0)}
    assert [b for b, c in s932.items() if c is UNDEF and b not in leads] == [0x80, 0xA0, 0xFD, 0xFE, 0xFF]
    win = {}
    for code, cp in cp932.items():
        if code >= 0x100:
            lead, trail = code >> 8, code & 0xFF
            assert lead in leads and 0x40 <= trail <= 0xFC and trail != 0x7F
            win[sj_pointer(lead, trail)] = cp

    ww = whatwg_index(read(src, "whatwg/index-jis0208.txt"))
    assert not any(8836 <= p <= 10715 for p in ww)

    for name, table, path, title, url, ver, doc in (
        ("jisX0208", jis, "ShiftJis/Mapping/JisX0208/Defs.lean",
         "Shift-JIS to Unicode (SHIFTJIS.TXT)", SOURCES["jis/SHIFTJIS.TXT"][0],
         "table 2.0, 2011 October 14 (Unicode 1.1; data of 1994; OBSOLETE)",
         "The double-byte part of the Unicode Consortium's Shift-JIS table\n(the 6879 characters of JIS X 0208)"),
        ("windows31j", win, "ShiftJis/Mapping/Windows31J/Defs.lean",
         "cp932_WinJapanese to Unicode (CP932.TXT)", SOURCES["ms/CP932.TXT"][0],
         "table 2.01, 1998 April 15",
         "The double-byte part of Microsoft's code page 932 table on unicode.org"),
        ("whatwg", ww, "ShiftJis/Mapping/Whatwg/Defs.lean",
         "index-jis0208.txt (WHATWG Encoding Standard)", SOURCES["whatwg/index-jis0208.txt"][0],
         f"commit {WHATWG_COMMIT}",
         "The WHATWG Encoding Standard's index jis0208"),
    ):
        key = {"jisX0208": "jis/SHIFTJIS.TXT", "windows31j": "ms/CP932.TXT", "whatwg": "whatwg/index-jis0208.txt"}[name]
        lines = [HEADER, f"/-! # Shift_JIS double-byte table: `{name}`\n",
                 f"{doc},", "as runs `(pointer, characters)`.",
                 "Pointer `p` is JIS X 0208 row `p / 94 + 1`, cell `p % 94 + 1`; the bytes of a pointer are",
                 "computed by `Silmaril.Formats.Charsets.ShiftJis.pointer?`. Generated by",
                 "`scripts/charsets/generate.py`. Do not edit by hand. -/", "",
                 "@[expose] public section", "", "namespace Silmaril.Formats.Charsets.ShiftJis.Mapping", "",
                 "open Silmaril.Formats.Charsets", "",
                 f"/-- The source of `{name}Runs`. -/",
                 f"def {name}Source : Source :=",
                 "  " + source_term(title, url, ver, key), "",
                 f"/-- {doc}: {len(table)} pointers. -/",
                 f"def {name}Runs : List (Nat × String) := " + render_runs(runs(table)), "",
                 "end Silmaril.Formats.Charsets.ShiftJis.Mapping", ""]
        write(path, "\n".join(lines))
    return jis, win, ww


# ---------------------------------------------------------------- checks and report

def sj_pointer(lead, trail):
    return sjis_pointer(lead, trail)


def report(iso, w1252, pages, latin, euro_bytes, jis, win, ww):
    print("ISO/IEC 8859 unassigned bytes:")
    for n in ISO_PARTS:
        print(f"  8859-{n}: {[hex(b) for b in range(256) if iso[n][b] is UNDEF]}")
    ms, wh = w1252
    print("windows-1252 Microsoft unassigned:", [hex(b) for b in range(256) if ms[b] is UNDEF])
    print("windows-1252 differences:", [hex(b) for b in range(256) if ms[b] != wh[b]])
    print("EBCDIC pages with the Latin-1 repertoire:", sorted(latin))
    print("euro bytes:", {k: hex(v) for k, v in euro_bytes.items()})
    print("IBM037 vs IBM1047:", [hex(b) for b in range(256) if pages[37][b] != pages[1047][b]])
    print("IBM037 vs IBM500:", [hex(b) for b in range(256) if pages[37][b] != pages[500][b]])
    print("Shift_JIS pointers: jis", len(jis), "cp932", len(win), "whatwg", len(ww), "+ 1880 EUDC")
    print("  jis vs whatwg (pointers < 8836):",
          [(p, hex(jis[p]), hex(ww.get(p, 0))) for p in sorted(jis) if ww.get(p) != jis[p]])
    print("  cp932 vs whatwg:", [(p, hex(win.get(p, 0)), hex(ww.get(p, 0)))
                               for p in sorted(set(win) | set(ww)) if win.get(p) != ww.get(p)])

    def sjis_digest(single, table, eudc):
        pairs = [(b, c) for b, c in single.items()]
        for lead in range(256):
            for trail in range(256):
                if not ((0x81 <= lead <= 0x9F or 0xE0 <= lead <= 0xFC) and
                        (0x40 <= trail <= 0x7E or 0x80 <= trail <= 0xFC)):
                    continue
                p = sjis_pointer(lead, trail)
                cp = 0xE000 + p - 8836 if eudc and 8836 <= p <= 10715 else table.get(p)
                if cp is not None:
                    pairs.append((lead * 256 + trail, cp))
        return len(pairs), digest(sorted(pairs))
    jx = {b: b for b in range(0x80)} | {0x5C: 0xA5, 0x7E: 0x203E} | \
         {b: 0xFF61 + b - 0xA1 for b in range(0xA1, 0xE0)}
    jis_only = {p: c for p, c in jis.items()}
    print("digests (codewords, digest):")
    print("  jisX0208  ", sjis_digest(jx, jis_only, False))
    print("  windows31j", sjis_digest({b: b for b in range(0x80)} | {b: 0xFF61 + b - 0xA1 for b in range(0xA1, 0xE0)},
                                       win, False))
    print("  whatwg    ", sjis_digest({b: b for b in range(0x81)} | {b: 0xFF61 + b - 0xA1 for b in range(0xA1, 0xE0)},
                                       ww, True))


written = {}


def write(rel, text):
    written[OUT / rel] = text


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    src = pathlib.Path(sys.argv[1])
    flags = sys.argv[2:]
    if "--fetch" in flags:
        fetch(src)
    iso = iso8859(src)
    w1252 = windows1252(src)
    pages, latin, euro_bytes = ebcdic(src)
    utf_ebcdic(src, pages)
    jis, win, ww = shift_jis(src)
    report(iso, w1252, pages, latin, euro_bytes, jis, win, ww)
    stale = []
    for path, text in written.items():
        if "--check" in flags:
            if not path.exists() or path.read_text() != text:
                stale.append(str(path))
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
    if stale:
        sys.exit("out of date: " + ", ".join(stale))


main()
