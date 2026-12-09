#!/usr/bin/env python3
r"""Generate the CLDR exemplar data of the alphabet catalog.

The data is `Silmaril/Formats/Alphabets/Cldr/Data.lean`. Its source is Unicode CLDR
release 49 (tag `release-49`, commit `96e54b273d2da4ec6fbad350ba19ff23fa24a588`),
`common/main/<locale>.xml`. Each file is checked against the SHA-256 recorded below.
Only the `exemplarCharacters` elements with no type, with type `auxiliary` and with
type `index` are read.

    python3 -I scripts/alphabets/cldr.py fetch DIR         # download and verify
    python3 -I scripts/alphabets/cldr.py generate DIR      # rewrite Data.lean
    python3 -I scripts/alphabets/cldr.py check DIR         # compare with Data.lean

The UnicodeSet parser covers only the syntax these files use: single code points,
`{multi-character strings}` and `\uXXXX` escapes. Anything else, such as ranges,
properties or nested sets, is rejected rather than guessed. The item order is the order
in the file. UTS #35 gives exemplar sets set semantics, so the catalog does not treat
that order as a collation order.
"""

import hashlib
import pathlib
import re
import sys
import unicodedata
import urllib.request
import xml.etree.ElementTree as ET

COMMIT = "96e54b273d2da4ec6fbad350ba19ff23fa24a588"
BASE = f"https://raw.githubusercontent.com/unicode-org/cldr/{COMMIT}/common/main/"
OUT = pathlib.Path(__file__).resolve().parents[2] / "Silmaril/Formats/Alphabets/Cldr/Data.lean"

SHA256 = {
    "ar": "68258620324e96ce3c219598c7676db3f1e97cd45a8dbf21250c8df8822be94c",
    "bg": "5e07257ab1299b7282994c92b693e8496d4b6c11feece5386c5269b0558edc27",
    "ca": "629212aaa51e6a32872757a2266cd5a53fc4900d394b3b74d1fe389b8e62df9b",
    "cs": "8fb797e1e43178100a9cf539e68fbbe78a71e10bd64e823c70563f0e2102a727",
    "cy": "8fdce01139cae98b82ea1c713a1b341aacff77d799d276c4b821307fc1be830e",
    "da": "d7dd5ff80b2154cc93b270f5ba50dc82a4ca0f63b8225718cee78b0b891b576e",
    "de": "e5289a46e85cd2384660eeac0f1665a9aa90299f4e6c2864ec138402c0fff632",
    "el": "b9b4a664a07ca53e841973f3931c05ae2bf8f5681ce7ff9f1b5ca559c218c334",
    "en": "f8cbf26964d0e349fc96d9e5a56292edcbaab25c8e64177ca4f111773dfb79cf",
    "es": "85eb95dea0f020b13f7f615b09c86ebe568d71fd71f59c3720e23a65b9cddf50",
    "et": "5d9576325e08bdc63e18c6137366b071374abab148da5e007165097ca5ab9fab",
    "eu": "3f2fc2130296ad9f5350926e992a81e49c580173c6b5585d426608f572ce68c4",
    "fi": "315f55ee6377545d28e4be1c575b1ba05aed8b2738551400b38f17f5c9ae86f8",
    "fr": "7aa6b2f783d3223fb7e8fd1b4e0f3782d9731f2f91f829e93747e20ac7b3c268",
    "ga": "6557c704998d00ae499ea240b22a55ef79cfb852e4bba7dd047ac4a7e9444b57",
    "he": "751c06b1d548f2f12db869efb96a8c01feadf9961740f8c2e1922240ca52bfad",
    "hr": "2b3b3443ae6de9ad303148ad2ece5d99a073a4a2f1bd5fe9647e4ad4afbab413",
    "hu": "e2c07de3d94de8331d8024fd1fa06cd98eb7c5206c88ddb5f2b669e91c48349b",
    "is": "0dd15a81419674e9f384835397a742006267e958bab3dc6bdb89a0b2a41a7948",
    "it": "a9e8612bd4b80477de74bfac9ad2e86f1d73cf7d4c4bec1b365debb6469cbde8",
    "lt": "60f969179eba93afcca8ae8d35575f7f61224f7ba60f0949cf53df33e9de9443",
    "lv": "37f6e881e75f3a333c2894eccda52b24d20164f8808829c8e287ee3c67ee1793",
    "mt": "b5e60335cba73f80137d343f0fbaef7a130a758ffa2bbe35f07982db25195af6",
    "nl": "d423c9f9a880650153fc548bc8cbbc575c3478dd16b208d467ee30d0d0d52332",
    "no": "f86fb14e337eca3cc3b58c96a3681649d54481ee9d5808cbdc9256dd52569bb6",
    "pl": "544d6f4bca919d0442ec9cfb285f1bdbe45e151941d18f057088b38feaad78d1",
    "pt": "f5511280d86e4382116882525ae0c88c906dd6fe0cbc892122f768f2fafd46ec",
    "ro": "cefaee91749db3a7a9b622fbbd664f0cbcb2eaea9312592ba824b65c65784603",
    "ru": "560c49327a1ccf53fe680be779718b7a67cc304ca0044c9d8a7a571d90e05502",
    "sk": "613dbcedbe44369ba7d6d3786a00ec3bea7a0c285f92dd32a19868e6c0c775c1",
    "sl": "122456097cae51a14110c5aef51f91f4efd725849a9ddaaba6e443ff45e54174",
    "sq": "0fad011ca8516c2cb767be636e875ea6b5b4faa0c18578c52b42b248e405f05f",
    "sr": "cbc48ecf76de4c3b19f562927487e3aed5b32673fb868588f37c6cbf6bd9b532",
    "sv": "e5eff098ff812aa897b67394132ae1319b923dc3cab5bb41f2d6f44552ba35d0",
    "tr": "5193729c7cc9e12034f8ad405ca1a58f5c558f44f1e9ce8c7246b65dfda30ad4",
    "uk": "2505f6305981b3b899f5d328e083f119adeb2fa06ba62462222ee96aab81f23b",
}

# Locale, English name, script, region group. The order is the order in Data.lean.
LOCALES = [
    ("en", "English", "Latn", "west"),
    ("fr", "French", "Latn", "west"),
    ("de", "German", "Latn", "west"),
    ("nl", "Dutch", "Latn", "west"),
    ("ga", "Irish", "Latn", "west"),
    ("cy", "Welsh", "Latn", "west"),
    ("es", "Spanish", "Latn", "south"),
    ("ca", "Catalan", "Latn", "south"),
    ("eu", "Basque", "Latn", "south"),
    ("pt", "Portuguese", "Latn", "south"),
    ("it", "Italian", "Latn", "south"),
    ("mt", "Maltese", "Latn", "south"),
    ("el", "Greek", "Grek", "south"),
    ("sq", "Albanian", "Latn", "south"),
    ("da", "Danish", "Latn", "north"),
    ("no", "Norwegian", "Latn", "north"),
    ("sv", "Swedish", "Latn", "north"),
    ("is", "Icelandic", "Latn", "north"),
    ("fi", "Finnish", "Latn", "north"),
    ("et", "Estonian", "Latn", "north"),
    ("lv", "Latvian", "Latn", "north"),
    ("lt", "Lithuanian", "Latn", "north"),
    ("pl", "Polish", "Latn", "central"),
    ("cs", "Czech", "Latn", "central"),
    ("sk", "Slovak", "Latn", "central"),
    ("sl", "Slovenian", "Latn", "central"),
    ("hr", "Croatian", "Latn", "central"),
    ("hu", "Hungarian", "Latn", "central"),
    ("ro", "Romanian", "Latn", "east"),
    ("bg", "Bulgarian", "Cyrl", "east"),
    ("sr", "Serbian", "Cyrl", "east"),
    ("uk", "Ukrainian", "Cyrl", "east"),
    ("ru", "Russian", "Cyrl", "east"),
    ("tr", "Turkish", "Latn", "east"),
    ("ar", "Arabic", "Arab", "other"),
    ("he", "Hebrew", "Hebr", "other"),
]

TOKEN = re.compile(r"\\u([0-9A-Fa-f]{4})|\{([^{}]*)\}|(\s)|(.)", re.S)


def unescape(s):
    return re.sub(r"\\u([0-9A-Fa-f]{4})", lambda m: chr(int(m.group(1), 16)), s)


def parse_set(text):
    text = text.strip()
    if not (text.startswith("[") and text.endswith("]")):
        raise ValueError(f"not a bracketed set: {text!r}")
    body = text[1:-1]
    items = []
    for m in TOKEN.finditer(body):
        esc, seq, space, ch = m.groups()
        if space:
            continue
        if esc:
            items.append(chr(int(esc, 16)))
        elif seq is not None:
            if "\\" in seq.replace("\\u", ""):
                raise ValueError(f"unsupported escape in {seq!r}")
            items.append(unescape(seq))
        else:
            if ch in "[]-^$&:\\":
                raise ValueError(f"unsupported UnicodeSet syntax {ch!r} in {text!r}")
            items.append(ch)
    if len(set(items)) != len(items):
        raise ValueError(f"duplicate items in {text!r}")
    return items


def exemplars(path):
    root = ET.parse(path).getroot()
    found = {}
    for el in root.iter("exemplarCharacters"):
        kind = el.get("type", "main")
        if kind in ("main", "auxiliary", "index") and el.get("alt") is None:
            if kind in found:
                raise ValueError(f"{path}: two {kind} sets")
            found[kind] = parse_set(el.text or "[]")
    return found


def lean_str(s):
    out = []
    for c in s:
        cat = unicodedata.category(c)
        if c in '"\\' or cat in ("Mn", "Me", "Cf", "Zs", "Cc") or ord(c) > 0xFFFF:
            if ord(c) > 0xFFFF:
                raise ValueError("astral item")
            out.append("\\u%04X" % ord(c))
        else:
            out.append(c)
    return '"' + "".join(out) + '"'


def lean_list(items, indent):
    lines, line = [], indent + "["
    for i, item in enumerate(items):
        tok = lean_str(item) + ("," if i + 1 < len(items) else "]")
        if len(line) + 1 + len(tok) > 96 and line.strip() != "[":
            lines.append(line)
            line = indent + " " + tok
        else:
            line = line + ("" if line.endswith("[") else " ") + tok
    if not items:
        line = indent + "[]"
    lines.append(line)
    return "\n".join(lines)


def lean_list_raw(names, indent):
    lines, line = [], indent + "["
    for i, name in enumerate(names):
        tok = name + ("," if i + 1 < len(names) else "]")
        if len(line) + 1 + len(tok) > 96 and line.strip() != "[":
            lines.append(line)
            line = indent + " " + tok
        else:
            line = line + ("" if line.endswith("[") else " ") + tok
    lines.append(line)
    return "\n".join(lines)


def generate(src):
    src = pathlib.Path(src)
    parts = [HEADER]
    for code, name, script, group in LOCALES:
        sets = exemplars(src / f"{code}.xml")
        parts.append(f"/-- CLDR 49 exemplars for {name} (`{code}`). -/")
        parts.append(f"def {code_ident(code)} : Exemplars where")
        parts.append(f'  locale := "{code}"')
        parts.append(f'  name := "{name}"')
        parts.append(f'  script := "{script}"')
        parts.append(f"  group := .{group}")
        for kind in ("main", "auxiliary", "index"):
            items = sets.get(kind, [])
            parts.append(f"  {kind} := Graphemic.ofList")
            parts.append(lean_list(items, "    "))
        parts.append("")
    parts.append("/-- Every locale of this file, in file order. -/")
    parts.append("def all : List Exemplars :=")
    parts.append(lean_list_raw([code_ident(c) for c, *_ in LOCALES], "  "))
    parts.append("")
    parts.append("end Silmaril.Formats.Alphabets.Cldr")
    return "\n".join(parts) + "\n"


def code_ident(code):
    return {"is": "is_", "no": "no_"}.get(code, code)


HEADER = r"""module

public import Silmaril.Formats.Alphabets.Cldr.Defs

/-!
# CLDR 49 exemplar sets (generated)

Generated by `scripts/alphabets/cldr.py` from Unicode CLDR release 49, commit
`96e54b273d2da4ec6fbad350ba19ff23fa24a588`, `common/main/<locale>.xml`. Do not edit by
hand. The script records the SHA-256 of every source file. Combining marks, format
controls and spaces are written as `\uXXXX` escapes. Unicode data is used under the
Unicode License v3 (`NOTICES/unicode-cldr-49/LICENSE.md`).
-/

@[expose] public section

namespace Silmaril.Formats.Alphabets.Cldr
"""


def fetch(dest):
    dest = pathlib.Path(dest)
    dest.mkdir(parents=True, exist_ok=True)
    for code, *_ in LOCALES:
        path = dest / f"{code}.xml"
        if not path.exists():
            with urllib.request.urlopen(BASE + f"{code}.xml", timeout=60) as r:
                path.write_bytes(r.read())
    verify(dest)


def verify(src):
    for code, *_ in LOCALES:
        digest = hashlib.sha256((pathlib.Path(src) / f"{code}.xml").read_bytes()).hexdigest()
        if digest != SHA256[code]:
            raise SystemExit(f"{code}.xml: SHA-256 {digest}, expected {SHA256[code]}")


def main(argv):
    if len(argv) != 3 or argv[1] not in ("fetch", "generate", "check"):
        raise SystemExit(__doc__)
    cmd, src = argv[1], argv[2]
    if cmd == "fetch":
        fetch(src)
        return
    verify(src)
    text = generate(src)
    if cmd == "generate":
        OUT.write_text(text, encoding="utf-8")
    elif OUT.read_text(encoding="utf-8") != text:
        raise SystemExit(f"{OUT} differs from the generated data")


if __name__ == "__main__":
    main(sys.argv)
