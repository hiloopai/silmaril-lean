module

public import Silmaril.Formats.Email.Mime.Transfer

/-! # RFC 2046 multipart body syntax

[RFC 2046](https://www.rfc-editor.org/rfc/rfc2046.txt), November 1996,
§§5.1–5.1.2. SHA-256 `7ac4096b9263e11a704f06892638258ac1ddc0394dd75ffdc171e7b5ba0123e0`.
This is the complete, closed multipart production. Receivers accept transport
padding. A sender uses empty padding. A line starting with the dash-boundary
is reserved even when its suffix is malformed. Scan the enclosing multipart
first, so an embedded parser receives only its slice. Truncation recovery
(§5.1.2) is outside this complete-derivation relation. -/

@[expose] public section

namespace Silmaril.Formats.Email.Mime.Entity

open Transfer

def validBoundary (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 70 && s.toList.getLast? != some ' ' && s.toList.all fun c =>
    c.isAlphanum && c.toNat < 128 || "'()+_,-./:=? ".toList.contains c

structure Split where
  preamble : Option Octets
  parts : List Octets
  epilogue : Option Octets
  deriving DecidableEq, Repr

inductive Marker where
  | data | openPart | close | collision
  deriving DecidableEq, Repr

def marker (dash line : Octets) : Marker := Id.run do
  if !dash.isPrefixOf line then return .data
  let tail := line.drop dash.length
  let padding := fun (xs : Octets) => xs.all fun b => b == 32 || b == 9
  if padding tail then return .openPart
  if ([45, 45] : Octets).isPrefixOf tail && padding (tail.drop 2) then return .close
  return .collision

def joinLines (lines : List Octets) : Octets := List.intercalate [13, 10] lines

/-- §5.1.1 `discard-text` uses RFC 822 §3.3 `text`. Within a physical line
this includes bare CR and LF. `Body.multipart` separately checks the transfer
domain of the entire enclosing body. -/
def discard? (lines : List Octets) : Option (Option Octets) := do
  guard (lines.all fun line => line.all (· < 128))
  return if lines.isEmpty then none else some (joinLines lines)

/-- Every line inside a part or preamble excludes the enclosing marker prefix. -/
def DataLines (dash : Octets) (lines : List Octets) : Prop :=
  ∀ line ∈ lines, marker dash line = .data

/-- RFC 2046 §5.1.1 body-part *encapsulation close-delimiter [CRLF epilogue],
on physical lines. At least one line precedes the next marker, even for a
zero-octet part. Partition witnesses make delimiter ownership explicit. -/
inductive PartSequence (dash : Octets) : List Octets → List Octets → Option Octets → Prop where
  | last {part : List Octets} {close : Octets} {rest : List Octets} {epi : Option Octets} :
      part ≠ [] → DataLines dash part → marker dash close = .close → discard? rest = some epi →
      PartSequence dash (part ++ close :: rest) [joinLines part] epi
  | more {part : List Octets} {openLine : Octets} {rest parts : List Octets} {epi : Option Octets} :
      part ≠ [] → DataLines dash part → marker dash openLine = .openPart → PartSequence dash rest parts epi →
      PartSequence dash (part ++ openLine :: rest) (joinLines part :: parts) epi

/-- Declarative spelling of one complete multipart. The opening marker, each
part, each subsequent marker, and the final epilogue partition the input. -/
def MultipartSyntax (boundary : String) (wire : Octets) (s : Split) : Prop :=
  let dash := [45, 45] ++ boundary.toUTF8.data.toList
  validBoundary boundary ∧ ∃ pre first rest, physicalLines wire = pre ++ first :: rest ∧
    DataLines dash pre ∧ discard? pre = some s.preamble ∧ marker dash first = .openPart ∧
    PartSequence dash rest s.parts s.epilogue

/-- The CRLF immediately before each subsequent delimiter is consumed by the
delimiter. One empty line witnesses an empty part; zero lines would reuse the
opening delimiter's CRLF. Preamble/epilogue distinguish absent and empty. -/
def splitMultipart? (boundary : String) (wire : Octets) : Option Split := do
  guard (validBoundary boundary)
  seek ([45, 45] ++ boundary.toUTF8.data.toList) [] (physicalLines wire)
where
  collect (dash : Octets) (pre : Option Octets) (done cur : List Octets) :
      List Octets → Option Split
    | [] => none
    | line :: rest => do
      match marker dash line with
      | .data => collect dash pre done (line :: cur) rest
      | .collision => none
      | .openPart | .close =>
        guard (!cur.isEmpty)
        let parts := joinLines cur.reverse :: done
        if marker dash line == .close then return ⟨pre, parts.reverse, ← discard? rest⟩
        collect dash pre parts [] rest
  seek (dash : Octets) (pre : List Octets) : List Octets → Option Split
    | [] => none
    | line :: rest => do
      match marker dash line with
      | .data => seek dash (line :: pre) rest
      | .openPart => collect dash (← discard? pre.reverse) [] [] rest
      | .close | .collision => none

end Silmaril.Formats.Email.Mime.Entity
