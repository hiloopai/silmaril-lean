module

import Silmaril.Machine.HDD.Thms
import Silmaril.Formats.JsonWire.Thms

/-! # A JSON Lines manifest over a 512-byte page image

The image holds 1202 bytes of generated JSON Lines in three 512-byte sectors, with a zero
fourth page. One string token straddles the boundary at byte 512; the manifest's sidecar
records that cut. The checks:

* the image's logical bytes are exactly `source` (byte identity; the only check that fixes
  the bytes — no digest is used as evidence);
* every token and delimiter partitions the file (coverage);
* the straddling token reads the same from the image as from `source`, and as the two
  page-local reads on either side of its cut;
* every line is read from the image and parsed by the proven reader into exactly the
  manifest's rows, and the straddling token is a JSON text on its own (grammar).

The data between the markers is written by
`python3 tools/json-partition/json_partition.py lean`. See
[the project page](../../../../../docs/projects/json-partition.md). -/

namespace Silmaril.Machine.HDD.JsonManifest.Examples

open Silmaril.Formats Silmaril.Formats.JsonWire

abbrev Row := TokenKind × Nat × Nat

/-- A JSON Lines line `⟨start, contentStop, stop, rows⟩`; `[contentStop, stop)` is its
delimiter. -/
structure Line where
  start : Nat
  contentStop : Nat
  stop : Nat
  rows : List Row

/-- A sidecar cut fact: page boundary, token start, token length, cut offset in the token. -/
structure Cut where
  boundary : Nat
  start : Nat
  length : Nat
  cut : Nat

-- BEGIN GENERATED pages
/-- 1202 bytes of `sample_jsonl(7, 1200)`. -/
def source : Bytes := ⟨" {\"id\":0, \"text\":\"naïve quote\\\"d zero alpha café \\u00e9 café line\\nbreak \\ud83d\\ude00 alpha \\u00e9\", \"n\":[-560, 4.11e0], \"ok\":false}\t\r\n{\"id\":1, \"text\":\"alpha \\ud83d\\ude00 café 猫 zero zero \\ud83d\\ude00 alpha \\ud83d\\ude00 \\ud83d\\ude00 quote\\\"d alpha 猫 alpha\", \"n\":[141, 17.37e0], \"ok\":true}\n{\"id\":2, \"text\":\"zero naïve café \\ud83d\\ude00 \\ud83d\\ude00 zero 猫 line\\nbreak café \\u00e9 Ωmega café \\ud83d\\ude00 alpha \\ud83d\\ude00 猫 tab\\t zero\", \"n\":[89, 54.99e-1], \"ok\":false}\r\n{\"id\":3, \"text\":\"猫 slash\\/ naïve Ωmega slash\\/ 猫 café \\ud83d\\ude00 😀 \\u00e9\", \"n\":[14, 43.93e0], \"ok\":false}\r\n {\"id\":4, \"text\":\"quote\\\"d naïve slash\\/ line\\nbreak naïve tab\\t quote\\\"d alpha zero café slash\\/ \\u00e9 \\ud83d\\ude00 slash\\/ line\\nbreak line\\nbreak Ωmega\", \"n\":[-282, 76.63e1], \"ok\":false}\t\r\n{\"id\":5, \"text\":\"tab\\t Ωmega zero café alpha Ωmega Ωmega 😀 zero\", \"n\":[184, 87.57e-1], \"ok\":null}\n {\"id\":6, \"text\":\"tab\\t\", \"n\":[-272, 21.78e-3], \"ok\":false}\t\n{\"id\":7, \"text\":\"Ωmega 猫 quote\\\"d quote\\\"d tab\\t\", \"n\":[-834, 21.57e0], \"ok\":null}\r\n {\"id\":8, \"text\":\"\\u00e9 😀 Ωmega quote\\\"d line\\nbreak zero quote\\\"d 猫 naïve café naïve naïve 猫 zero\", \"n\":[-522, 1.62e3], \"ok\":null}\t".toUTF8⟩

def page0 : Sector 9 :=
  PackedNat.ofNatLt 0x73616c7320ab8ce7223a227478657422202c333a226469227b0a0d7d65736c61663a226b6f22202c5d312d6539392e3435202c39385b3a226e22202c226f72657a20745c62617420ab8ce72030306564755c64333864755c206168706c612030306564755c64333864755c20a9c3666163206167656da9ce2039653030755c20a9c3666163206b616572626e5c656e696c20ab8ce7206f72657a2030306564755c64333864755c2030306564755c64333864755c20a9c3666163206576afc3616e206f72657a223a227478657422202c323a226469227b0a7d657572743a226b6f22202c5d306537332e3731202c3134315b3a226e22202c226168706c6120ab8ce7206168706c612064225c65746f75712030306564755c64333864755c2030306564755c64333864755c206168706c612030306564755c64333864755c206f72657a206f72657a20ab8ce720a9c36661632030306564755c64333864755c206168706c61223a227478657422202c313a226469227b0a0d097d65736c61663a226b6f22202c5d306531312e34202c3036352d5b3a226e22202c2239653030755c206168706c612030306564755c64333864755c206b616572626e5c656e696c20a9c36661632039653030755c20a9c3666163206168706c61206f72657a2064225c65746f7571206576afc3616e223a227478657422202c303a226469227b20 (by decide +kernel)
def page1 : Sector 9 :=
  PackedNat.ofNatLt 0x202c22745c6261742064225c65746f75712064225c65746f757120ab8ce7206167656da9ce223a227478657422202c373a226469227b0a097d65736c61663a226b6f22202c5d332d6538372e3132202c3237322d5b3a226e22202c22745c626174223a227478657422202c363a226469227b200a7d6c6c756e3a226b6f22202c5d312d6537352e3738202c3438315b3a226e22202c226f72657a2080989ff0206167656da9ce206167656da9ce206168706c6120a9c3666163206f72657a206167656da9ce20745c626174223a227478657422202c353a226469227b0a0d097d65736c61663a226b6f22202c5d316533362e3637202c3238322d5b3a226e22202c226167656da9ce206b616572626e5c656e696c206b616572626e5c656e696c202f5c6873616c732030306564755c64333864755c2039653030755c202f5c6873616c7320a9c3666163206f72657a206168706c612064225c65746f757120745c626174206576afc3616e206b616572626e5c656e696c202f5c6873616c73206576afc3616e2064225c65746f7571223a227478657422202c343a226469227b200a0d7d65736c61663a226b6f22202c5d306533392e3334202c34315b3a226e22202c2239653030755c2080989ff02030306564755c64333864755c20a9c366616320ab8ce7202f5c6873616c73206167656da9ce206576afc3616e202f5c68 (by decide +kernel)
def page2 : Sector 9 :=
  PackedNat.ofNatLt 0x97d6c6c756e3a226b6f22202c5d336532362e31202c3232352d5b3a226e22202c226f72657a20ab8ce7206576afc3616e206576afc3616e20a9c3666163206576afc3616e20ab8ce72064225c65746f7571206f72657a206b616572626e5c656e696c2064225c65746f7571206167656da9ce2080989ff02039653030755c223a227478657422202c383a226469227b200a0d7d6c6c756e3a226b6f22202c5d306537352e3132202c3433382d5b3a226e22 (by decide +kernel)

def image : File 9 :=
  ⟨2, 1202, (.branch (.branch (.leaf page0) (.leaf page1)) (.branch (.leaf page2) .zero)), by decide⟩

/-- Sidecar cut facts: boundary, token start, token length, cut. -/
def cuts : List Cut := [⟨512, 503, 70, 9⟩]

def lines : List Line := [
  ⟨0, 136, 138,
    [(.whitespace, 0, 1), (.objectOpen, 1, 2), (.string, 2, 6), (.colon, 6, 7),
   (.number, 7, 8), (.comma, 8, 9), (.whitespace, 9, 10), (.string, 10, 16),
   (.colon, 16, 17), (.string, 17, 102), (.comma, 102, 103), (.whitespace, 103, 104),
   (.string, 104, 107), (.colon, 107, 108), (.arrayOpen, 108, 109), (.number, 109, 113),
   (.comma, 113, 114), (.whitespace, 114, 115), (.number, 115, 121), (.arrayClose, 121, 122),
   (.comma, 122, 123), (.whitespace, 123, 124), (.string, 124, 128), (.colon, 128, 129),
   (.literal, 129, 134), (.objectClose, 134, 135), (.whitespace, 135, 136)]⟩,
  ⟨138, 296, 297,
    [(.objectOpen, 138, 139), (.string, 139, 143), (.colon, 143, 144), (.number, 144, 145),
   (.comma, 145, 146), (.whitespace, 146, 147), (.string, 147, 153), (.colon, 153, 154),
   (.string, 154, 264), (.comma, 264, 265), (.whitespace, 265, 266), (.string, 266, 269),
   (.colon, 269, 270), (.arrayOpen, 270, 271), (.number, 271, 274), (.comma, 274, 275),
   (.whitespace, 275, 276), (.number, 276, 283), (.arrayClose, 283, 284), (.comma, 284, 285),
   (.whitespace, 285, 286), (.string, 286, 290), (.colon, 290, 291), (.literal, 291, 295),
   (.objectClose, 295, 296)]⟩,
  ⟨297, 485, 487,
    [(.objectOpen, 297, 298), (.string, 298, 302), (.colon, 302, 303), (.number, 303, 304),
   (.comma, 304, 305), (.whitespace, 305, 306), (.string, 306, 312), (.colon, 312, 313),
   (.string, 313, 452), (.comma, 452, 453), (.whitespace, 453, 454), (.string, 454, 457),
   (.colon, 457, 458), (.arrayOpen, 458, 459), (.number, 459, 461), (.comma, 461, 462),
   (.whitespace, 462, 463), (.number, 463, 471), (.arrayClose, 471, 472), (.comma, 472, 473),
   (.whitespace, 473, 474), (.string, 474, 478), (.colon, 478, 479), (.literal, 479, 484),
   (.objectClose, 484, 485)]⟩,
  ⟨487, 605, 607,
    [(.objectOpen, 487, 488), (.string, 488, 492), (.colon, 492, 493), (.number, 493, 494),
   (.comma, 494, 495), (.whitespace, 495, 496), (.string, 496, 502), (.colon, 502, 503),
   (.string, 503, 573), (.comma, 573, 574), (.whitespace, 574, 575), (.string, 575, 578),
   (.colon, 578, 579), (.arrayOpen, 579, 580), (.number, 580, 582), (.comma, 582, 583),
   (.whitespace, 583, 584), (.number, 584, 591), (.arrayClose, 591, 592), (.comma, 592, 593),
   (.whitespace, 593, 594), (.string, 594, 598), (.colon, 598, 599), (.literal, 599, 604),
   (.objectClose, 604, 605)]⟩,
  ⟨607, 802, 804,
    [(.whitespace, 607, 608), (.objectOpen, 608, 609), (.string, 609, 613), (.colon, 613, 614),
   (.number, 614, 615), (.comma, 615, 616), (.whitespace, 616, 617), (.string, 617, 623),
   (.colon, 623, 624), (.string, 624, 767), (.comma, 767, 768), (.whitespace, 768, 769),
   (.string, 769, 772), (.colon, 772, 773), (.arrayOpen, 773, 774), (.number, 774, 778),
   (.comma, 778, 779), (.whitespace, 779, 780), (.number, 780, 787), (.arrayClose, 787, 788),
   (.comma, 788, 789), (.whitespace, 789, 790), (.string, 790, 794), (.colon, 794, 795),
   (.literal, 795, 800), (.objectClose, 800, 801), (.whitespace, 801, 802)]⟩,
  ⟨804, 908, 909,
    [(.objectOpen, 804, 805), (.string, 805, 809), (.colon, 809, 810), (.number, 810, 811),
   (.comma, 811, 812), (.whitespace, 812, 813), (.string, 813, 819), (.colon, 819, 820),
   (.string, 820, 875), (.comma, 875, 876), (.whitespace, 876, 877), (.string, 877, 880),
   (.colon, 880, 881), (.arrayOpen, 881, 882), (.number, 882, 885), (.comma, 885, 886),
   (.whitespace, 886, 887), (.number, 887, 895), (.arrayClose, 895, 896), (.comma, 896, 897),
   (.whitespace, 897, 898), (.string, 898, 902), (.colon, 902, 903), (.literal, 903, 907),
   (.objectClose, 907, 908)]⟩,
  ⟨909, 969, 970,
    [(.whitespace, 909, 910), (.objectOpen, 910, 911), (.string, 911, 915), (.colon, 915, 916),
   (.number, 916, 917), (.comma, 917, 918), (.whitespace, 918, 919), (.string, 919, 925),
   (.colon, 925, 926), (.string, 926, 933), (.comma, 933, 934), (.whitespace, 934, 935),
   (.string, 935, 938), (.colon, 938, 939), (.arrayOpen, 939, 940), (.number, 940, 944),
   (.comma, 944, 945), (.whitespace, 945, 946), (.number, 946, 954), (.arrayClose, 954, 955),
   (.comma, 955, 956), (.whitespace, 956, 957), (.string, 957, 961), (.colon, 961, 962),
   (.literal, 962, 967), (.objectClose, 967, 968), (.whitespace, 968, 969)]⟩,
  ⟨970, 1055, 1057,
    [(.objectOpen, 970, 971), (.string, 971, 975), (.colon, 975, 976), (.number, 976, 977),
   (.comma, 977, 978), (.whitespace, 978, 979), (.string, 979, 985), (.colon, 985, 986),
   (.string, 986, 1022), (.comma, 1022, 1023), (.whitespace, 1023, 1024), (.string, 1024, 1027),
   (.colon, 1027, 1028), (.arrayOpen, 1028, 1029), (.number, 1029, 1033), (.comma, 1033, 1034),
   (.whitespace, 1034, 1035), (.number, 1035, 1042), (.arrayClose, 1042, 1043), (.comma, 1043, 1044),
   (.whitespace, 1044, 1045), (.string, 1045, 1049), (.colon, 1049, 1050), (.literal, 1050, 1054),
   (.objectClose, 1054, 1055)]⟩,
  ⟨1057, 1202, 1202,
    [(.whitespace, 1057, 1058), (.objectOpen, 1058, 1059), (.string, 1059, 1063), (.colon, 1063, 1064),
   (.number, 1064, 1065), (.comma, 1065, 1066), (.whitespace, 1066, 1067), (.string, 1067, 1073),
   (.colon, 1073, 1074), (.string, 1074, 1169), (.comma, 1169, 1170), (.whitespace, 1170, 1171),
   (.string, 1171, 1174), (.colon, 1174, 1175), (.arrayOpen, 1175, 1176), (.number, 1176, 1180),
   (.comma, 1180, 1181), (.whitespace, 1181, 1182), (.number, 1182, 1188), (.arrayClose, 1188, 1189),
   (.comma, 1189, 1190), (.whitespace, 1190, 1191), (.string, 1191, 1195), (.colon, 1195, 1196),
   (.literal, 1196, 1200), (.objectClose, 1200, 1201), (.whitespace, 1201, 1202)]⟩]
-- END GENERATED pages

def Line.physical (line : Line) : List (Located (Option TokenKind)) :=
  line.rows.map (fun (k, a, b) => ⟨some k, ⟨a, b⟩⟩) ++
    if line.contentStop < line.stop then [⟨none, ⟨line.contentStop, line.stop⟩⟩] else []

/-- Bytes read from the image. -/
def read (off count : Nat) : Bytes := ⟨(image.readRange off count).toByteArray⟩

theorem image_toList : image.toList = source.toList := by decide +kernel

example : partitions source (lines.flatMap Line.physical) = true := by decide +kernel

/-- Each cut lies strictly inside its token at the page boundary, and the token reads the same
from the image, from `source`, and as the two page-local reads around the cut. -/
def Cut.check (c : Cut) : Bool :=
  c.start + c.cut == c.boundary && 0 < c.cut && c.cut < c.length &&
    c.boundary % 512 == 0 &&
    (read c.start c.length).toList == ((source.toList.drop c.start).take c.length) &&
    (read c.start c.length).toList == (read c.start c.cut).toList ++
      (read c.boundary (c.length - c.cut)).toList

example : cuts.length = 1 ∧ cuts.all Cut.check = true := by decide +kernel

/-- The line's content, read from the image, parses into exactly the manifest's rows, and its
delimiter is LF, CRLF, or absent at EOF. -/
def Line.fromImage (l : Line) : Bool :=
  let delimiter := (read l.contentStop (l.stop - l.contentStop)).toList
  (delimiter == [10] || delimiter == [13, 10] || (l.stop == image.byteLength && delimiter == [])) &&
    !(read l.start (l.contentStop - l.start)).toList.contains 10 &&
    (parseCst? .rfc8259 (read l.start (l.contentStop - l.start))).map
      (fun cst => cst.events.map fun e => (e.kind, e.span.start + l.start, e.span.stop + l.start))
      == some l.rows

-- Every line, including the one holding the straddler (index 3) and the unterminated last line.
example : lines.all Line.fromImage = true := by decide +kernel
example : cuts.all (fun c => lines.any fun l => l.start ≤ c.start ∧ c.start + c.length ≤ l.contentStop) =
    true := by decide +kernel
-- Moving the cut by one byte breaks its sidecar fact.
example : (cuts.map fun c => { c with cut := c.cut + 1 }).all Cut.check = false := by decide +kernel

-- The straddling token alone is a JSON string, read across the page boundary.
example : cuts.all (fun c => (parse? (read c.start c.length)).isSome) = true := by decide +kernel

/-- Selected reads equal slices of the logical bytes, for any offsets. -/
example (off count : Nat) :
    (image.readRange off count).toList = (source.toList.drop off).take count := by
  rw [File.toList_readRange, image_toList]

/-! ### A same-width edit inside the straddling token

`edited` has page 0 of `image` with byte 510 changed from `a` to `b`. That byte lies inside the
straddling string token `[503, 573)`, before the cut at 512. Every line still parses into
the manifest's rows, so grammar and coverage accept the edited image. The exact comparisons
with `source` reject it: the whole image, and the straddling token's read. -/

def edited : File 9 :=
  ⟨2, 1202, .branch (.branch (.leaf (PackedNat.ofNatWrap (page0.val + 1 <<< (8 * 510))))
    (.leaf page1)) (.branch (.leaf page2) .zero), by decide⟩

def readEdited (off count : Nat) : Bytes := ⟨(edited.readRange off count).toByteArray⟩

example : source.toList[510]? = some 0x61 ∧ (readEdited 510 1).toList = [0x62] := by
  decide +kernel
example : lines.all (fun l =>
    (parseCst? .rfc8259 (readEdited l.start (l.contentStop - l.start))).map
      (fun cst => cst.events.map fun e => (e.kind, e.span.start + l.start, e.span.stop + l.start))
      == some l.rows) = true := by decide +kernel
example : edited.toList ≠ source.toList := by decide +kernel
example : cuts.all (fun c => (readEdited c.start c.length).toList ==
    (source.toList.drop c.start).take c.length) = false := by decide +kernel

end Silmaril.Machine.HDD.JsonManifest.Examples
