module

/-!
# URI references for JSON Schema identifiers (RFC 3986)

JSON Schema 2020-12 resolves `$id` and `$ref` as URI references against a base URI (Core §8.2,
RFC 3986 §5). This module implements that resolution on strings:

* `Uri.parse` splits a reference into scheme, authority, path, query and fragment, following the
  regular expression of RFC 3986 Appendix B (no validation of the parts).
* `Uri.resolve` is the reference resolution algorithm of RFC 3986 §5.2.2, with `merge` (§5.2.3)
  and `removeDots` (§5.2.4), and `Uri.render` is component recomposition (§5.3).

This is RFC 3986 resolution, which JSON Schema prescribes (Core §8.2.1). It is not the WHATWG
URL Standard: `Silmaril.Formats.Rasl.Url` is a separate, bounded WHATWG front end, which
preprocesses input, special-cases schemes and lower-cases, so the two can disagree on the same
string. Do not substitute one for the other.

Not implemented: syntax-based normalisation beyond dot-segment removal (case folding of scheme and
host, percent-encoding normalisation, default ports; RFC 3986 §6.2.2), IRIs, and validation of
the URI grammar. Two references that differ only in such ways name different resources here.
All functions work on `List Char` with structural recursion, so the kernel evaluates them.
-/

@[expose] public section

namespace Silmaril.Formats.JsonSchema

structure Uri where
  scheme : Option String
  authority : Option String
  path : String
  query : Option String
  fragment : Option String
  deriving DecidableEq, Repr

namespace Uri

/-- Split at the first occurrence of `c`: the part before it, and the part after it if any. -/
def splitFirst (c : Char) : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | d :: ds =>
    if d == c then ([], some ds)
    else let (a, b) := splitFirst c ds; (d :: a, b)

/-- The scheme of RFC 3986 Appendix B: a non-empty prefix free of `:/?#` followed by `:`. -/
def scheme? : List Char → Option (List Char × List Char)
  | cs => go [] cs
where
  go (acc : List Char) : List Char → Option (List Char × List Char)
    | [] => none
    | ':' :: rest => if acc.isEmpty then none else some (acc.reverse, rest)
    | c :: rest => if c == '/' || c == '?' || c == '#' then none else go (c :: acc) rest

/-- Split `//authority rest` at the first `/` (the query and fragment are already removed). -/
def authority? : List Char → Option (List Char × List Char)
  | '/' :: '/' :: rest => some (go [] rest)
  | _ => none
where
  go (acc : List Char) : List Char → List Char × List Char
    | [] => (acc.reverse, [])
    | '/' :: rest => (acc.reverse, '/' :: rest)
    | c :: rest => go (c :: acc) rest

def parse (s : String) : Uri :=
  let (beforeFrag, frag) := splitFirst '#' s.toList
  let (beforeQuery, query) := splitFirst '?' beforeFrag
  let (scheme, afterScheme) := match scheme? beforeQuery with
    | some (sc, rest) => (some sc, rest)
    | none => (none, beforeQuery)
  let (auth, path) := match authority? afterScheme with
    | some (a, p) => (some a, p)
    | none => (none, afterScheme)
  ⟨scheme.map String.ofList, auth.map String.ofList, String.ofList path,
    query.map String.ofList, frag.map String.ofList⟩

def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | '/' :: cs => [] :: splitSlash cs
  | c :: cs => match splitSlash cs with
    | t :: ts => (c :: t) :: ts
    | [] => [[c]]

def joinSlash : List (List Char) → List Char
  | [] => []
  | [s] => s
  | s :: ss => s ++ '/' :: joinSlash ss

/-- Process segments onto a reversed output stack: `.` is dropped, `..` pops, and either one in
last position leaves a trailing empty segment. -/
def dots : List (List Char) → List (List Char) → List (List Char)
  | out, [] => out
  | out, ['.'] :: rest => dots out rest |> fun r => if rest.isEmpty then [] :: r else r
  | out, ['.', '.'] :: rest => dots out.tail rest |> fun r => if rest.isEmpty then [] :: r else r
  | out, s :: rest => dots (s :: out) rest

/-- `remove_dot_segments` (RFC 3986 §5.2.4) on segment lists. -/
def removeDots (path : String) : String :=
  match path.toList with
  | '/' :: rest => String.ofList ('/' :: joinSlash (dots [] (splitSlash rest)).reverse)
  | p => String.ofList (joinSlash (dots [] (splitSlash p)).reverse)

/-- `merge` (RFC 3986 §5.2.3). -/
def merge (base : Uri) (refPath : String) : String :=
  if base.authority.isSome && base.path.isEmpty then "/" ++ refPath
  else
    let b := base.path.toList.reverse.dropWhile (· ≠ '/') |>.reverse
    String.ofList (b ++ refPath.toList)

def isAbsolutePath (p : String) : Bool :=
  match p.toList with
  | '/' :: _ => true
  | _ => false

/-- Reference resolution (RFC 3986 §5.2.2), strict (a reference with a scheme is absolute). -/
def resolve (base ref : Uri) : Uri :=
  if ref.scheme.isSome then { ref with path := removeDots ref.path }
  else if ref.authority.isSome then { ref with scheme := base.scheme, path := removeDots ref.path }
  else if ref.path.isEmpty then
    { base with query := ref.query.orElse (fun _ => base.query), fragment := ref.fragment }
  else if isAbsolutePath ref.path then
    ⟨base.scheme, base.authority, removeDots ref.path, ref.query, ref.fragment⟩
  else
    let merged := removeDots (merge base ref.path)
    ⟨base.scheme, base.authority, merged, ref.query, ref.fragment⟩

/-- Component recomposition (RFC 3986 §5.3). -/
def render (u : Uri) : String :=
  (u.scheme.map (· ++ ":")).getD "" ++ (u.authority.map ("//" ++ ·)).getD "" ++ u.path ++
    (u.query.map ("?" ++ ·)).getD "" ++ (u.fragment.map ("#" ++ ·)).getD ""

/-- The URI without its fragment: the resource a reference names. -/
def withoutFragment (u : Uri) : Uri := { u with fragment := none }

end Uri

/-- Resolve the reference `ref` against the absolute URI `base`. -/
def resolveUri (base ref : String) : Uri := (Uri.parse base).resolve (Uri.parse ref)

end Silmaril.Formats.JsonSchema
