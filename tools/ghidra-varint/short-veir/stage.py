"""Factor one proof in a disposable copy for Lean 4.35. No statement changes."""

from pathlib import Path
import sys

source = Path("Silmaril/Machine/Ghidra/Varint/CodecOracle/Image.lean")
hexfile = Path("tools/ghidra-varint/codec/codec.hex").read_bytes().decode("ascii")
if set(hexfile) - set("0123456789abcdef\n"):
    raise SystemExit("unexpected hex alphabet")
text = source.read_text()
tail = "hexBytes hexText.toList = some snapshotBytes := rfl"
if text.count(tail) != 1:
    raise SystemExit("expected the pinned parsed_fixture proof")
sys.stdout.write(text.replace(tail, tail[:-3] + f"""by
  change hexBytes (String.ofList {list(hexfile)!r}).toList = _
  rw [String.toList_ofList]
  rfl"""))
