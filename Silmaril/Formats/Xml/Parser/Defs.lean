module

public import Silmaril.Formats.Xml.Syntax.Defs

/-! # A bounded XML 1.0 parser with namespace processing

`parseChars` reads a document `[1]` from line-end-normalized code points in two
passes: `Raw` builds the element tree with names as written, checking the
well-formedness constraints of XML 1.0; `resolve` applies Namespaces in XML 1.0.

Implemented: the XML declaration, comments, processing instructions, a document
type declaration with an external identifier (recorded, never retrieved),
elements, attributes with CDATA normalization, character data, CDATA sections,
character references and the five predefined entity references.

Rejected as unsupported (`ErrorKind.unsupported…`): a document type declaration
with an internal subset. Without it no entity can be declared, so any other
entity reference is reported as `undeclaredEntity`; no entity is ever expanded
and nothing is retrieved. Element depth is bounded by `Limits.maxDepth`.

Loops are bounded by fuel derived from the input length; every iteration
consumes at least one code point.
-/

@[expose] public section

namespace Silmaril.Formats.Xml

/-! ## Character classes -/

/-- `[2]` Char. -/
def isChar (c : Char) : Bool :=
  let n := c.toNat
  n == 0x9 || n == 0xA || n == 0xD || (0x20 ≤ n && n ≤ 0xD7FF) || (0xE000 ≤ n && n ≤ 0xFFFD) ||
    (0x10000 ≤ n && n ≤ 0x10FFFF)

/-- `[3]` S. -/
def isS (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- `[4]` NameStartChar. -/
def isNameStartChar (c : Char) : Bool :=
  let n := c.toNat
  c == ':' || ('A' ≤ c && c ≤ 'Z') || c == '_' || ('a' ≤ c && c ≤ 'z') ||
    (0xC0 ≤ n && n ≤ 0xD6) || (0xD8 ≤ n && n ≤ 0xF6) || (0xF8 ≤ n && n ≤ 0x2FF) ||
    (0x370 ≤ n && n ≤ 0x37D) || (0x37F ≤ n && n ≤ 0x1FFF) || (0x200C ≤ n && n ≤ 0x200D) ||
    (0x2070 ≤ n && n ≤ 0x218F) || (0x2C00 ≤ n && n ≤ 0x2FEF) || (0x3001 ≤ n && n ≤ 0xD7FF) ||
    (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFFD) || (0x10000 ≤ n && n ≤ 0xEFFFF)

/-- `[4a]` NameChar. -/
def isNameChar (c : Char) : Bool :=
  let n := c.toNat
  isNameStartChar c || c == '-' || c == '.' || ('0' ≤ c && c ≤ '9') || n == 0xB7 ||
    (0x300 ≤ n && n ≤ 0x36F) || (0x203F ≤ n && n ≤ 0x2040)

/-- `[13]` PubidChar. -/
def isPubidChar (c : Char) : Bool :=
  c == ' ' || c == '\r' || c == '\n' || ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') ||
    ('0' ≤ c && c ≤ '9') || "-'()+,./:=?;!*#@$_%".toList.contains c

/-- `[5]` Name, as a check on a whole string. -/
def isName (s : List Char) : Bool :=
  match s with
  | c :: cs => isNameStartChar c && cs.all isNameChar
  | [] => false

/-- NS `[4]` NCName: a Name without colons. -/
def isNCName (s : List Char) : Bool := isName s && !s.contains ':'

/-- `[2.11]` End-of-line handling: CR LF and CR become LF. -/
def normalizeLineEnds : List Char → List Char
  | [] => []
  | '\r' :: '\n' :: rest => '\n' :: normalizeLineEnds rest
  | '\r' :: rest => '\n' :: normalizeLineEnds rest
  | c :: rest => c :: normalizeLineEnds rest

/-! ## The parser state -/

structure State where
  rest : List Char
  total : Nat

abbrev P := StateT State (Except Error)

def fail {α : Type} (kind : ErrorKind) : P α := do
  let s ← get
  throw ⟨kind, s.total - s.rest.length⟩

def peek : P (Option Char) := return (← get).rest.head?

def rest : P (List Char) := return (← get).rest

def drop (n : Nat) : P Unit := modify fun s => { s with rest := s.rest.drop n }

def startsWith (lit : String) : P Bool := return lit.toList.isPrefixOf (← get).rest

def expect (lit : String) : P Unit := do
  if ← startsWith lit then drop lit.length else fail (.expected lit)

/-- Skip `S*`; report whether anything was skipped. -/
def skipS : P Bool := do
  let s ← get
  let n := (s.rest.takeWhile isS).length
  drop n
  return n > 0

def requireS : P Unit := do
  if !(← skipS) then fail (.expected "whitespace")

/-- `[5]` Name. -/
def name : P String := do
  let r ← rest
  match r with
  | c :: cs =>
      if isNameStartChar c then
        let more := cs.takeWhile isNameChar
        drop (1 + more.length)
        return String.ofList (c :: more)
      else fail .invalidName
  | [] => fail .invalidName

/-- `[25]` Eq. -/
def eq : P Unit := do
  let _ ← skipS
  expect "="
  let _ ← skipS

/-- A quoted literal whose characters satisfy `ok`. -/
def quoted (ok : Char → Bool) (what : String) : P String := do
  match ← peek with
  | some q =>
      if q == '"' || q == '\'' then
        drop 1
        let r ← rest
        let body := r.takeWhile (· != q)
        if body.length == r.length then fail .unexpectedEnd
        if !body.all ok then fail (.expected what)
        drop (body.length + 1)
        return String.ofList body
      else fail (.expected what)
  | none => fail .unexpectedEnd

/-! ## References (§4.1) -/

def hexDigitValue (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- `[66]` CharRef or `[68]` EntityRef, after the `&`. Only the predefined
    entities of §4.6 are known. -/
def reference : P Char := do
  if ← startsWith "#x" then
    drop 2
    let r ← rest
    let ds := r.takeWhile fun c => (hexDigitValue c).isSome
    if ds.isEmpty || (ds.dropWhile (· == '0')).length > 8 then fail .invalidReference
    drop ds.length
    expect ";"
    let v := ds.foldl (fun acc d => acc * 16 + (hexDigitValue d).getD 0) 0
    let c := Char.ofNat v
    if v < 0x110000 && c.toNat == v && isChar c then return c else fail .invalidReference
  else if ← startsWith "#" then
    drop 1
    let r ← rest
    let ds := r.takeWhile fun c => '0' ≤ c && c ≤ '9'
    if ds.isEmpty || (ds.dropWhile (· == '0')).length > 8 then fail .invalidReference
    drop ds.length
    expect ";"
    let v := ds.foldl (fun acc d => acc * 10 + (d.toNat - '0'.toNat)) 0
    let c := Char.ofNat v
    if v < 0x110000 && c.toNat == v && isChar c then return c else fail .invalidReference
  else
    let n ← name
    expect ";"
    match n with
    | "lt" => return '<'
    | "gt" => return '>'
    | "amp" => return '&'
    | "apos" => return '\''
    | "quot" => return '"'
    | _ => fail (.undeclaredEntity n)

/-! ## Raw trees -/

/-- An element with names as written. -/
inductive RawNode where
  | element (offset : Nat) (name : String) (attributes : List (String × String)) (children : List RawNode)
  | text (value : String)
  | cdata (value : String)
  | comment (value : String)
  | pi (target data : String)
  deriving Repr, Inhabited

/-- `[10]` AttValue with §3.3.3 CDATA normalization: literal whitespace becomes
    a space; referenced characters are kept. -/
def attValueGo (q : Char) : Nat → Array Char → P String
  | 0, _ => fail .fuelExhausted
  | fuel + 1, acc => do
    match ← peek with
    | none => fail .unexpectedEnd
    | some c =>
      if c == q then do drop 1; return String.ofList acc.toList
      else if c == '<' then fail .ltInAttributeValue
      else if c == '&' then do
        drop 1
        let r ← reference
        attValueGo q fuel (acc.push r)
      else if !isChar c then fail .invalidChar
      else do
        drop 1
        attValueGo q fuel (acc.push (if isS c then ' ' else c))

def attValue : P String := do
  match ← peek with
  | some q =>
      if q == '"' || q == '\'' then do
        drop 1
        attValueGo q ((← get).total + 1) #[]
      else fail (.expected "attribute value")
  | none => fail .unexpectedEnd

/-- Characters up to a terminator, all satisfying `[2]` Char. Fails at EOF. -/
def upTo (terminator : String) : P String := do
  let r ← rest
  let t := terminator.toList
  let rec go : Nat → List Char → Option (List Char)
    | 0, _ => none
    | _ + 1, [] => none
    | fuel + 1, c :: cs => if t.isPrefixOf (c :: cs) then some [] else (go fuel cs).map (c :: ·)
  match go ((← get).total + 1) r with
  | none => fail .unexpectedEnd
  | some body =>
      if !body.all isChar then fail .invalidChar
      drop (body.length + t.length)
      return String.ofList body

/-- `[15]` Comment, after `<!--`. -/
def comment : P String := do
  let r ← rest
  let rec go : Nat → List Char → Option (List Char)
    | 0, _ => none
    | _ + 1, '-' :: '-' :: '>' :: _ => some []
    | _ + 1, '-' :: '-' :: _ => none
    | fuel + 1, c :: cs => (go fuel cs).map (c :: ·)
    | _ + 1, [] => none
  match go ((← get).total + 1) r with
  | none => fail .invalidComment
  | some body =>
      if !body.all isChar then fail .invalidChar
      drop (body.length + 3)
      return String.ofList body

/-- `[16]` PI, after `<?`. -/
def pi : P (String × String) := do
  let target ← name
  if target.toList.map Char.toLower == ['x', 'm', 'l'] then fail .reservedPiTarget
  if target.toList.contains ':' then fail (.invalidQName target)
  if ← startsWith "?>" then do drop 2; return (target, "")
  requireS
  let data ← upTo "?>"
  return (target, data)

/-- `[23]` XMLDecl, after `<?xml` and when followed by whitespace. -/
def xmlDecl : P XmlDecl := do
  requireS
  expect "version"
  eq
  let version ← quoted (fun c => ('0' ≤ c && c ≤ '9') || c == '.') "version number"
  if !(version.toList.take 2 == ['1', '.'] && version.length > 2 &&
      (version.toList.drop 2).all fun c => '0' ≤ c && c ≤ '9') then fail .invalidXmlDecl
  let hadS ← skipS
  let encoding ← if hadS && (← startsWith "encoding") then do
      drop 8
      eq
      let e ← quoted (fun c => ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') ||
        c == '.' || c == '_' || c == '-') "encoding name"
      if !(e.toList.head?.any fun c => ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')) then
        fail .invalidXmlDecl
      pure (some e)
    else pure none
  let hadS ← if encoding.isSome then skipS else pure hadS
  let standalone ← if hadS && (← startsWith "standalone") then do
      drop 10
      eq
      match ← quoted (fun _ => true) "yes or no" with
      | "yes" => pure (some true)
      | "no" => pure (some false)
      | _ => fail .invalidXmlDecl
    else pure none
  let _ ← skipS
  expect "?>"
  return ⟨version, encoding, standalone⟩

/-- `[75]` ExternalID. -/
def externalId : P ExternalId := do
  if ← startsWith "SYSTEM" then
    drop 6
    requireS
    return .system (← quoted isChar "system literal")
  else if ← startsWith "PUBLIC" then
    drop 6
    requireS
    let pub ← quoted isPubidChar "public identifier"
    requireS
    return .pub pub (← quoted isChar "system literal")
  else fail (.expected "SYSTEM or PUBLIC")

/-- `[28]` doctypedecl, after `<!DOCTYPE`. -/
def doctype : P Doctype := do
  requireS
  let n ← name
  let hadS ← skipS
  let ext ← if hadS && ((← startsWith "SYSTEM") || (← startsWith "PUBLIC")) then do
      let e ← externalId
      let _ ← skipS
      pure (some e)
    else pure none
  if ← startsWith "[" then fail .unsupportedInternalSubset
  expect ">"
  return ⟨n, ext⟩

/-- `[27]` Misc: a comment, a processing instruction, or whitespace (`none`). -/
def misc? : P (Option (Option RawNode)) := do
  if ← startsWith "<!--" then do drop 4; return some (some (.comment (← comment)))
  else if ← startsWith "<?" then do
    drop 2
    let (t, d) ← pi
    return some (some (.pi t d))
  else if ← skipS then return some none
  else return none

def miscs : Nat → Array RawNode → P (List RawNode)
  | 0, _ => fail .fuelExhausted
  | fuel + 1, acc => do
    match ← misc? with
    | some (some n) => miscs fuel (acc.push n)
    | some none => miscs fuel acc
    | none => return acc.toList

/-- `[40]`–`[41]` the attributes of a start tag, up to `>` or `/>`. Returns the
    attributes and whether the tag was empty. -/
def attributes : Nat → Array (String × String) → P (List (String × String) × Bool)
  | 0, _ => fail .fuelExhausted
  | fuel + 1, acc => do
    let hadS ← skipS
    if ← startsWith "/>" then do drop 2; return (acc.toList, true)
    else if ← startsWith ">" then do drop 1; return (acc.toList, false)
    else if !hadS then fail (.expected "whitespace")
    else do
      let n ← name
      eq
      let v ← attValue
      if acc.any (·.1 == n) then fail (.duplicateAttribute n)
      attributes fuel (acc.push (n, v))

def flushText (acc : Array RawNode) (text : Array Char) : Array RawNode :=
  if text.isEmpty then acc else acc.push (.text (String.ofList text.toList))

mutual
/-- `[39]` element, at `<`. -/
def element : Nat → Nat → Limits → P RawNode
  | 0, _, _ => fail .fuelExhausted
  | fuel + 1, depth, limits => do
    if depth ≥ limits.maxDepth then fail .depthLimit
    let st ← get
    let offset := st.total - st.rest.length
    expect "<"
    let n ← name
    let (attrs, empty) ← attributes ((← get).total + 1) #[]
    if empty then return .element offset n attrs []
    let children ← content fuel depth limits #[] #[]
    expect "</"
    let n' ← name
    if n' != n then fail (.mismatchedEndTag n n')
    let _ ← skipS
    expect ">"
    return .element offset n attrs children

/-- `[43]` content, up to `</` or the end of the input. -/
def content : Nat → Nat → Limits → Array RawNode → Array Char → P (List RawNode)
  | 0, _, _, _, _ => fail .fuelExhausted
  | fuel + 1, depth, limits, acc, text => do
    let r ← rest
    match r with
    | [] => fail .unexpectedEnd
    | '<' :: '/' :: _ => return (flushText acc text).toList
    | '<' :: '!' :: '-' :: '-' :: _ => do
        drop 4
        let c ← comment
        content fuel depth limits ((flushText acc text).push (.comment c)) #[]
    | '<' :: '!' :: '[' :: _ => do
        expect "<![CDATA["
        let c ← upTo "]]>"
        content fuel depth limits ((flushText acc text).push (.cdata c)) #[]
    | '<' :: '?' :: _ => do
        drop 2
        let (t, d) ← pi
        content fuel depth limits ((flushText acc text).push (.pi t d)) #[]
    | '<' :: _ => do
        let e ← element fuel (depth + 1) limits
        content fuel depth limits ((flushText acc text).push e) #[]
    | '&' :: _ => do
        drop 1
        let c ← reference
        content fuel depth limits acc (text.push c)
    | ']' :: ']' :: '>' :: _ => fail .cdataEndInContent
    | c :: _ =>
        if !isChar c then fail .invalidChar
        else do
          drop 1
          content fuel depth limits acc (text.push c)
end

/-- The raw parse of a document: declaration, doctype, prolog, root, epilog. -/
structure RawDocument where
  xmlDecl : Option XmlDecl
  doctype : Option Doctype
  prolog : List RawNode
  root : RawNode
  epilog : List RawNode

/-- `[1]` document. -/
def document (limits : Limits) : P RawDocument := do
  let decl ← do
    let r ← rest
    if "<?xml".toList.isPrefixOf r && (r.drop 5).head?.any isS then do
      drop 5
      pure (some (← xmlDecl))
    else pure none
  let fuel := (← rest).length + 1
  let prolog₁ ← miscs fuel #[]
  let dt ← if ← startsWith "<!DOCTYPE" then do
      drop 9
      pure (some (← doctype))
    else pure none
  let prolog₂ ← if dt.isSome then miscs fuel #[] else pure []
  if !(← startsWith "<") then fail (.expected "root element")
  let root ← element ((← rest).length + 1) 0 limits
  let epilog ← miscs fuel #[]
  if !(← rest).isEmpty then fail .trailingContent
  return ⟨decl, dt, prolog₁ ++ prolog₂, root, epilog⟩

/-! ## Namespace processing (Namespaces in XML 1.0) -/

/-- NS `[7]` QName: an NCName, or two NCNames joined by one colon. -/
def qname? (s : String) : Option QName :=
  match s.toList.span (· != ':') with
  | (l, []) => if isNCName l then some ⟨none, String.ofList l⟩ else none
  | (p, _ :: l) =>
      if isNCName p && isNCName l then some ⟨some (String.ofList p), String.ofList l⟩ else none

/-- In-scope namespace bindings, innermost first. The key `none` is the
    default namespace; a value `""` unbinds it. -/
abbrev Scope := List (Option String × String)

def initialScope : Scope := [(some "xml", xmlNamespace)]

def lookupPrefix (scope : Scope) (pfx : Option String) : Option String :=
  (scope.find? (·.1 == pfx)).map (·.2)

/-- Split the attributes of a start tag into namespace declarations and the
    rest, checking the NS §3 constraints on declarations. -/
def namespaceDecls (offset : Nat) (attrs : List (String × String)) :
    Except Error (List NamespaceDecl × List (String × String)) := do
  let mut decls : Array NamespaceDecl := #[]
  let mut others : Array (String × String) := #[]
  for (n, v) in attrs do
    if n == "xmlns" then
      if v == xmlNamespace || v == xmlnsNamespace then throw ⟨.reservedPrefix "", offset⟩
      decls := decls.push ⟨none, v⟩
    else if (n.toList.take 6) == "xmlns:".toList then
      let p := String.ofList (n.toList.drop 6)
      if !isNCName p.toList then throw ⟨.invalidQName n, offset⟩
      if p == "xmlns" then throw ⟨.reservedPrefix p, offset⟩
      if p == "xml" && v != xmlNamespace then throw ⟨.reservedPrefix p, offset⟩
      if p != "xml" && (v == xmlNamespace || v == xmlnsNamespace) then throw ⟨.reservedPrefix p, offset⟩
      if v.isEmpty then throw ⟨.emptyPrefixedDeclaration p, offset⟩
      decls := decls.push ⟨some p, v⟩
    else others := others.push (n, v)
  return (decls.toList, others.toList)

mutual
def resolveElement : Nat → Scope → RawNode → Except Error (Option Element)
  | 0, _, _ => throw ⟨.fuelExhausted, 0⟩
  | fuel + 1, scope, .element offset n attrs children => do
    let (decls, others) ← namespaceDecls offset attrs
    let scope := decls.map (fun d => (d.pfx, d.uri)) ++ scope
    let some q := qname? n | throw ⟨.invalidQName n, offset⟩
    let ns ← match q.pfx with
      | none => pure (match lookupPrefix scope none with
          | some "" | none => none
          | some u => some u)
      | some p => match lookupPrefix scope (some p) with
          | some u => pure (some u)
          | none => throw ⟨.undeclaredPrefix p, offset⟩
    let mut resolved : Array Attribute := #[]
    for (an, v) in others do
      let some aq := qname? an | throw ⟨.invalidQName an, offset⟩
      let ans ← match aq.pfx with
        | none => pure none
        | some p => match lookupPrefix scope (some p) with
            | some u => pure (some u)
            | none => throw ⟨.undeclaredPrefix p, offset⟩
      let en : ExpandedName := ⟨ans, aq.localPart⟩
      if resolved.any (·.name == en) then
        throw ⟨.duplicateExpandedAttribute (ans.getD "") aq.localPart, offset⟩
      resolved := resolved.push ⟨aq, en, v⟩
    let kids ← resolveChildren fuel scope children
    return some (.mk q ⟨ns, q.localPart⟩ decls resolved.toList kids)
  | _ + 1, _, _ => return none

def resolveChildren : Nat → Scope → List RawNode → Except Error (List Node)
  | 0, _, _ => throw ⟨.fuelExhausted, 0⟩
  | _ + 1, _, [] => return []
  | fuel + 1, scope, n :: ns => do
    let head ← match n with
      | .element .. => do
          match ← resolveElement fuel scope n with
          | some e => pure (Node.element e)
          | none => throw ⟨.fuelExhausted, 0⟩
      | .text v => pure (.text v)
      | .cdata v => pure (.cdata v)
      | .comment v => pure (.comment v)
      | .pi t d => pure (.pi t d)
    let tail ← resolveChildren fuel scope ns
    return head :: tail
end

def miscNode : RawNode → Node
  | .comment v => .comment v
  | .pi t d => .pi t d
  | .text v => .text v
  | .cdata v => .cdata v
  | .element .. => .text ""

/-- Parse line-end-normalized code points as a namespace-well-formed document.
    Namespace errors carry the offset of the element's `<`. Namespace
    processing visits each node once and every node spans at least one code
    point, so `2 * chars.length + 2` fuel suffices. -/
def parseChars (chars : List Char) (limits : Limits := {}) : Except Error Document := do
  let (raw, _) ← (document limits).run ⟨chars, chars.length⟩
  match ← resolveElement (2 * chars.length + 2) initialScope raw.root with
  | some root =>
      return ⟨raw.xmlDecl, raw.doctype, raw.prolog.map miscNode, root, raw.epilog.map miscNode⟩
  | none => throw ⟨.expected "root element", 0⟩

end Silmaril.Formats.Xml
