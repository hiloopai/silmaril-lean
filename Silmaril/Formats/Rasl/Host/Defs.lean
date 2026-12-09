module

public import Silmaril.Formats.Atproto.Identifier.Defs
public import Silmaril.Formats.Rasl.Url.Defs

/-!
# Valid `https` host strings, on ASCII input (bounded profile)

RASL keeps a `hint` value only if it "match[es] the syntax of a valid host for the https
scheme". The URL Standard (`whatwg-url`, §3.4 "Host writing") defines a **valid host string**.
It is a valid domain string, a valid IPv4-address string, or `[`, then a valid IPv6-address
string, then `]`. A valid domain is a string on which the domain parser succeeds with
`beStrict = true`, that is, UTS #46 ToASCII with `CheckHyphens`, `UseSTD3ASCIIRules` and
`VerifyDnsLength` set, and which does not end in a number.

`verdict` decides that definition for **ASCII strings**, with two exceptions it reports as
`unsupported`:

* a label beginning with `xn--` (any case): ToASCII decodes it with Punycode and checks the
  Unicode label, which is not modelled here;
* a trailing dot (an empty root label), on which this profile does not settle what
  `VerifyDnsLength` yields.

A definite error anywhere still gives `invalid`, because one error makes ToASCII fail. On ASCII
input the UTS #46 steps reduce to these:

* mapping lowercases `A`–`Z`;
* the STD3 rules allow only letters, digits and `-` in a label;
* `CheckHyphens` forbids a leading or trailing `-` and `-` in both the third and fourth positions;
* `VerifyDnsLength` requires labels of 1 to 63 characters and 1 to 253 in total, without the root
  label;
* `CheckBidi` and `CheckJoiners` are vacuous.

The per-label rule reuses the AT Protocol hostname label check (`Atproto.label`). Non-ASCII
strings are outside this module: the RASL layer reports them `unsupported` (IDNA).

The verdict is on the string as written. The hint kept is the string, not its lowercased
ASCII form.
-/

@[expose] public section

namespace Silmaril.Formats.Rasl.Host

open Silmaril.Formats.Atproto (isDigit isHostChar label)
open Silmaril.Formats.Rasl.Url (isAsciiHexDigit asciiLower splitAll splitLast)

/-- Why a host is left undecided. -/
inductive Unsupported where
  /-- A label beginning with `xn--`: Punycode and the Unicode label checks are not modelled. -/
  | punycodeLabel
  /-- A trailing dot (an empty root label). -/
  | trailingDot
  /-- A non-ASCII character: IDNA mapping is not modelled. -/
  | nonAscii
  deriving DecidableEq, Repr

/-- Whether a string is a valid `https` host string. -/
inductive Verdict where
  | valid
  | invalid
  | unsupported (reason : Unsupported)
  deriving DecidableEq, Repr

/-! ## IPv4 and IPv6 address strings -/

/-- The decimal value of ASCII digits. -/
def decimal (digits : List Char) : Nat := digits.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

/-- The shortest decimal string of a number from 0 to 255. -/
def ipv4Part (part : List Char) : Bool :=
  !part.isEmpty && part.all isDigit && (part == ['0'] || part.head? != some '0') &&
    decide (part.length ≤ 3) && decide (decimal part ≤ 255)

/-- A valid IPv4-address string: four `ipv4Part`s separated by `.`. -/
def validIpv4 (text : List Char) : Bool :=
  let parts := splitAll '.' text
  parts.length == 4 && parts.all ipv4Part

/-- A valid IPv6-piece string: the shortest hex string of a number from 0 to 0xFFFF. -/
def ipv6Piece (piece : List Char) : Bool :=
  !piece.isEmpty && decide (piece.length ≤ 4) && piece.all isAsciiHexDigit &&
    (piece == ['0'] || piece.head? != some '0')

/-- A valid IPv6-pieces string, with its effective piece length. -/
def ipv6Pieces (text : List Char) : Option Nat :=
  let pieces := splitAll ':' text
  if pieces.all ipv6Piece then some pieces.length else none

/-- A valid IPv6-pieces-and-IPv4 string, with its effective piece length. -/
def ipv6PiecesAndIpv4 (text : List Char) : Option Nat :=
  if validIpv4 text then some 2
  else match splitLast ':' text with
    | (some pieces, address) => if validIpv4 address then (ipv6Pieces pieces).map (· + 2) else none
    | (none, _) => none

/-- A pieces string or a pieces-and-IPv4 string, with its effective piece length. -/
def ipv6Tail (text : List Char) : Option Nat :=
  match ipv6Pieces text with
  | some n => some n
  | none => ipv6PiecesAndIpv4 text

/-- Split at the first `::`. -/
def splitDoubleColon : List Char → Option (List Char × List Char)
  | ':' :: ':' :: rest => some ([], rest)
  | c :: rest => (splitDoubleColon rest).map (fun (before, after) => (c :: before, after))
  | [] => none

/-- A valid IPv6-address string (URL Standard §3.4, after RFC 5952, without leading zeros). -/
def validIpv6 (text : List Char) : Bool :=
  match splitDoubleColon text with
  | none => ipv6Tail text == some 8
  | some (before, after) =>
    let n := if before.isEmpty then some 0 else ipv6Pieces before
    let m := if after.isEmpty then some 0 else ipv6Tail after
    match n, m with
    | some n, some m => decide (n + m ≤ 7)
    | _, _ => false

/-! ## Domains -/

/-- A label beginning with `xn--`, in any case. -/
def isPunycodeLabel (l : List Char) : Bool := (l.take 4).map asciiLower == ['x', 'n', '-', '-']

/-- `-` in both the third and fourth positions. -/
def hyphens34 (l : List Char) : Bool := (l.drop 2).take 2 == ['-', '-']

/-- A last label that makes a domain end in a number: all ASCII digits, or `0x`/`0X` followed by
hex digits (the URL Standard's "parsing last as an IPv4 number does not return failure"). -/
def isNumberLabel (last : List Char) : Bool :=
  (!last.isEmpty && last.all isDigit) ||
    match last with
    | '0' :: x :: hex => (x == 'x' || x == 'X') && hex.all isAsciiHexDigit
    | _ => false

/-- The URL Standard's ends-in-a-number checker: the last label, after dropping one empty
trailing label, is a number. -/
def endsInNumber (labels : List (List Char)) : Bool :=
  let labels := if labels.getLast? == some [] then labels.dropLast else labels
  match labels.getLast? with
  | some last => isNumberLabel last
  | none => false

/-- A label without definite errors: a Punycode label of 1 to 63 characters, or otherwise an
LDH label (`Atproto.label`) without `-` in the third and fourth positions. -/
def labelOk (l : List Char) : Bool :=
  if isPunycodeLabel l then decide (1 ≤ l.length) && decide (l.length ≤ 63)
  else label l && !hyphens34 l

/-- Whether an ASCII string is a valid domain string. -/
def domainVerdict (text : List Char) : Verdict :=
  if text.isEmpty || !text.all isHostChar then .invalid
  else
    let labels := splitAll '.' text
    let trailingDot := labels.getLast? == some []
    let inner := if trailingDot then labels.dropLast else labels
    let length := if trailingDot then text.length - 1 else text.length
    if !inner.all labelOk || decide (253 < length) || endsInNumber labels then .invalid
    else if inner.any isPunycodeLabel then .unsupported .punycodeLabel
    else if trailingDot then .unsupported .trailingDot
    else .valid

/-! ## Hosts -/

/-- The characters of a valid host string on ASCII input: letters, digits, `-`, `.`, and `[`, `]`,
`:` for IPv6. -/
def isHintChar (c : Char) : Bool := isHostChar c || c == '[' || c == ']' || c == ':'

/-- Whether an ASCII string is a valid host string. -/
def verdict (text : List Char) : Verdict :=
  if !text.all isHintChar then .invalid
  else match text with
    | '[' :: rest =>
      if rest.getLast? == some ']' && validIpv6 rest.dropLast then .valid else .invalid
    | _ => if validIpv4 text then .valid else domainVerdict text

end Silmaril.Formats.Rasl.Host
