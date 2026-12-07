module

import Silmaril.Formats.Xml.Thms
meta import Silmaril.Formats.Xml.Defs

/-! Executable checks for the bounded XML 1.0 + Namespaces parser. -/

open Silmaril.Formats.Xml

private meta def b (s : String) : Bytes := s.toUTF8.toList

private meta def err (s : String) : Option ErrorKind :=
  match parseWithError (b s) with
  | .ok _ => none
  | .error e => some e.kind

private meta def ok (s : String) : Bool := (parse? (b s)).isSome

private meta def root (s : String) : Option Element := (parse? (b s)).map (·.root)

private meta def q (n : String) : QName := ⟨none, n⟩
private meta def en (n : String) : ExpandedName := ⟨none, n⟩

/-! ## Accepted documents -/

#guard root "<a/>" == some (.mk (q "a") (en "a") [] [] [])
#guard root "<a  x = \"1\"\ty='2' ></a >" ==
  some (.mk (q "a") (en "a") [] [⟨q "x", en "x", "1"⟩, ⟨q "y", en "y", "2"⟩] [])
-- Text, references, CDATA, comments and processing instructions in content.
#guard root "<a>x &lt;&gt;&amp;&apos;&quot; &#65;&#x1F600;<![CDATA[<&]]><!--c--><?p d?></a>" ==
  some (.mk (q "a") (en "a") [] [] [.text "x <>&'\" A😀", .cdata "<&", .comment "c", .pi "p" "d"])
-- Attribute values: literal whitespace becomes a space, references are kept.
#guard root "<a v='x\ty\r\nz&#10;&#9;'/>" == some (.mk (q "a") (en "a") [] [⟨q "v", en "v", "x y z\n\t"⟩] [])
-- Line ends in content are normalized.
#guard root "<a>1\r\n2\r3</a>" == some (.mk (q "a") (en "a") [] [] [.text "1\n2\n3"])
-- The prolog: declaration, comments, PIs, doctype with an external identifier.
#guard (parse? (b "<?xml version='1.0' encoding='utf-8' standalone='yes'?><!--x--><?xml-stylesheet href='s.css'?><!DOCTYPE a SYSTEM 'a.dtd'><a/><!--y-->")).map
    (fun d => (d.xmlDecl, d.doctype, d.prolog, d.epilog)) ==
  some (some ⟨"1.0", some "utf-8", some true⟩, some ⟨"a", some (.system "a.dtd")⟩,
    [.comment "x", .pi "xml-stylesheet" "href='s.css'"], [.comment "y"])
#guard ok "<!DOCTYPE svg PUBLIC \"-//W3C//DTD SVG 1.1//EN\" \"http://www.w3.org/Graphics/SVG/1.1/DTD/svg11.dtd\"><svg/>"
#guard ok "<?xml version=\"1.1\"?><a/>"
#guard ok "\n <a/>\n "
#guard ok "<é·x/>"

/-! ## Namespaces -/

#guard root "<a xmlns='urn:d' xmlns:p='urn:p' p:x='1' y='2'><p:b/><c xmlns=''/></a>" ==
  some (.mk (q "a") ⟨some "urn:d", "a"⟩ [⟨none, "urn:d"⟩, ⟨some "p", "urn:p"⟩]
    [⟨⟨some "p", "x"⟩, ⟨some "urn:p", "x"⟩, "1"⟩, ⟨q "y", en "y", "2"⟩]
    [.element (.mk ⟨some "p", "b"⟩ ⟨some "urn:p", "b"⟩ [] [] []),
     .element (.mk (q "c") (en "c") [⟨none, ""⟩] [] [])])
#guard root "<a xml:lang='en'/>" ==
  some (.mk (q "a") (en "a") [] [⟨⟨some "xml", "lang"⟩, ⟨some xmlNamespace, "lang"⟩, "en"⟩] [])
#guard ok "<a xmlns:xml='http://www.w3.org/XML/1998/namespace'/>"
#guard ok "<a xmlns:p='u' p:x='1' x='2'/>"
-- Scoping: a prefix declared on a sibling is not in scope.
#guard err "<a><b xmlns:p='u'/><p:c/></a>" == some (.undeclaredPrefix "p")
#guard err "<a p:x='1'/>" == some (.undeclaredPrefix "p")
#guard err "<a xmlns:p='u' xmlns:q='u' p:x='1' q:x='2'/>" == some (.duplicateExpandedAttribute "u" "x")
#guard err "<a xmlns:p=''/>" == some (.emptyPrefixedDeclaration "p")
#guard err "<a xmlns:xmlns='u'/>" == some (.reservedPrefix "xmlns")
#guard err "<a xmlns:xml='u'/>" == some (.reservedPrefix "xml")
#guard err "<a xmlns:p='http://www.w3.org/XML/1998/namespace'/>" == some (.reservedPrefix "p")
#guard err "<a xmlns='http://www.w3.org/2000/xmlns/'/>" == some (.reservedPrefix "")
#guard err "<a:b:c xmlns:a='u'/>" == some (.invalidQName "a:b:c")
#guard err "<:a/>" == some (.invalidQName ":a")
#guard err "<a><?p:q?></a>" == some (.invalidQName "p:q")

/-! ## Rejected documents -/

#guard err "" == some (.expected "root element")
#guard err "text" == some (.expected "root element")
#guard err "<a>" == some .unexpectedEnd
#guard err "<a></b>" == some (.mismatchedEndTag "a" "b")
#guard err "<a/><b/>" == some .trailingContent
#guard err "<a/>x" == some .trailingContent
#guard err "<a x='1' x='2'/>" == some (.duplicateAttribute "x")
#guard err "<a x='1'y='2'/>" == some (.expected "whitespace")
#guard err "<a x=1/>" == some (.expected "attribute value")
#guard err "<a x='<'/>" == some .ltInAttributeValue
#guard err "<a>]]></a>" == some .cdataEndInContent
#guard err "<a>&nbsp;</a>" == some (.undeclaredEntity "nbsp")
#guard err "<a>&#0;</a>" == some .invalidReference
#guard err "<a>&#xD800;</a>" == some .invalidReference
#guard err "<a>&#xFFFE;</a>" == some .invalidReference
#guard err "<a>&#x;</a>" == some .invalidReference
#guard err "<a>&lt</a>" == some (.expected ";")
#guard err "<a>\x01</a>" == some .invalidChar
#guard err "<a><!-- a -- b --></a>" == some .invalidComment
#guard err "<a><!-- a ---></a>" == some .invalidComment
#guard err "<a><?xml x?></a>" == some .reservedPiTarget
#guard err "<?xml version='2.0'?><a/>" == some .invalidXmlDecl
#guard err "<?xml encoding='utf-8'?><a/>" == some (.expected "version")
#guard err "<?xml version='1.0' standalone='maybe'?><a/>" == some .invalidXmlDecl
#guard err " <?xml version='1.0'?><a/>" == some .reservedPiTarget
#guard err "<!DOCTYPE a [<!ENTITY x 'y'>]><a/>" == some .unsupportedInternalSubset
#guard err "<!DOCTYPE a PUBLIC 'bad{' 'x'><a/>" == some (.expected "public identifier")
#guard err "<1a/>" == some .invalidName

/-! ## Encodings -/

#guard ok "<?xml version='1.0' encoding='ISO-8859-1'?><a/>"
#guard (parse? ((b "<?xml version='1.0' encoding='latin1'?><a>") ++ [0xE9] ++ b "</a>")).map (·.root) ==
  some (.mk (q "a") (en "a") [] [] [.text "é"])
#guard (parseWithError ((b "<?xml version='1.0' encoding='us-ascii'?><a>") ++ [0xE9] ++ b "</a>")).toOption.isNone
#guard err "<?xml version='1.0' encoding='Shift_JIS'?><a/>" == some (.unsupportedEncoding "Shift_JIS")
#guard err "<?xml version='1.0' encoding='UTF-16'?><a/>" == some (.unsupportedEncoding "UTF-16")
#guard (parseWithError ([0xFE, 0xFF] ++ b "<a/>")).toOption.isNone
#guard (parse? ([0xEF, 0xBB, 0xBF] ++ b "<a/>")).isSome
#guard (parse? ([0xEF, 0xBB, 0xBF] ++ b "<?xml version='1.0' encoding='latin1'?><a/>")).isNone
#guard (parse? (b "<a>" ++ [0xC0, 0x80] ++ b "</a>")).isNone

/-! ## Bounds -/

private meta def nested (n : Nat) : String :=
  String.join (List.replicate n "<a>") ++ String.join (List.replicate n "</a>")

#guard ok (nested 256)
#guard err (nested 257) == some .depthLimit
#guard (parseWithError (b (nested 1000)) { maxDepth := 1000 }).toOption.isSome
#guard ok ("<a>" ++ String.join (List.replicate 2000 "<b x='1'>t</b>") ++ "</a>")

/-! ## Review regressions -/

-- `[11]` SystemLiteral characters must satisfy `[2]` Char.
#guard err "<!DOCTYPE a SYSTEM \"\x01\"><a/>" == some (.expected "system literal")
#guard err "<!DOCTYPE a SYSTEM \"￾\"><a/>" == some (.expected "system literal")
#guard err "<!DOCTYPE a PUBLIC 'p' '\x01'><a/>" == some (.expected "system literal")
-- A declaration longer than 1024 bytes still selects its encoding.
private meta def longDecl : Bytes :=
  b ("<?xml version=\"1.0\"" ++ String.ofList (List.replicate 1100 ' ') ++ " encoding=\"ISO-8859-1\"?><a>") ++
    [0xC3, 0xA9] ++ b "</a>"
#guard (parse? longDecl).map (·.root) == some (.mk (q "a") (en "a") [] [] [.text "Ã©"])
#guard (parse? (b ("<?xml version=\"1.0\"" ++ String.ofList (List.replicate 1100 ' ') ++
    " encoding=\"ISO-8859-1\"?><a>") ++ [0xE9] ++ b "</a>")).isSome
-- Character references may have any number of leading zeros.
#guard root "<a>&#x0000000041;&#0000000066;</a>" == some (.mk (q "a") (en "a") [] [] [.text "AB"])
#guard err "<a>&#x110000000;</a>" == some .invalidReference
