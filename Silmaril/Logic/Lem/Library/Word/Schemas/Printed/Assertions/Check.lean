module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions.Equality

/-! # Pairing operators and operands with a checked reduction of the named assertion -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions
open Core Elaboration CrossTarget Observations
open Standard.VerifiedTargets.Emitted (Fields bodyFields readBody)
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {a b : Ty 0} (c : Linked.Certificate d) (C : Linked.Ctors d c.shapes)
abbrev Matched (u : Closed (world d).frag a) := Result d c C u × Fields

def number? (rd : Observations.Reader d) (u : Closed (world d).frag a) (xs : Fields) :
    Option (Matched d c C u) := do
  let some k := (domain? d a).attach | none
  let (_, ys) ← readBody (numTable (t := t)) xs.length 0 xs
  let body := xs.take (xs.length - ys.length)
  let some w := (parseNumber t k.val.kind body).attach | none
  if eq : numFields (t := t) w.val = body then
    let r : Symbol d _ := .number k.val w.val k.property (by rw [eq]; exact w.property)
    let v := compute d rd u
    let i ← dec? d c.shapes a
    letI := i
    if e : cast k.val.rep.symm (Numbers.Emitted.Arithmetic.eval w.val) = v.val then
      return (⟨embed d r, .number _ _ _ _ _ (e.trans v.property)⟩, ys)
    else none
  else none

def constant? (rs : List (Σ a, Role d a)) (u : Closed (world d).frag a) (xs : Fields) :
    Option (Matched d c C u) := do
  let "const" :: thy :: label :: ys := xs | none
  let pre := shape a
  guard (ys.take pre.length == pre)
  let role := rs.findSome? fun ⟨b, r⟩ =>
    if e : b = a then
      if r.key d (isa t) == [thy, label] then some (e ▸ r) else none
    else none
  let direct := fun _ => do
    guard (thy == Printed.word (isa t))
    let x ← Schemas.lookup d ["Word", label] ⟨0, a⟩
    return Role.word label x
  let r ← role.orElse direct
  return (← takeRole d c C r u, ys.drop pre.length)

def align? (rd : Reader d) (rs : List (Σ a, Role d a)) :
    (fuel : Nat) → {a : Ty 0} → (u : Closed (world d).frag a) → Fields → Option (Matched d c C u)
  | 0, _, _, _ => none
  | fuel + 1, _, u, xs =>
    let basic : Option (Matched d c C u) := match u, xs with
      | .bool b, x :: ys => if x == (if b then "true" else "false") then some (⟨.bool b, .bool b⟩, ys) else none
      | .app f x, "app" :: ys => do
        let (p, zs) ← align? rd rs fuel f ys
        let (q, rest) ← align? rd rs fuel x zs
        return (app d c C p q, rest)
      | u, xs => constant? d c C rs u xs
    basic <|> number? d c C rd u xs

def keep (t : Surface.Target) (xs : Fields) : List Key :=
  let ws := (xs.zip (xs.drop 1)).filterMap fun (w, n) =>
    if w == Printed.word (isa t) then some ["Word", n] else none
  ws ++ bitOps.flatMap fun o => [(fixedOp true o).key, (fixedOp false o).key]

def row (k : String) (q : Closed (fragment d) .bool) :=
  [if isa t then "isabelle" else "hol", "claim", Printed.word (isa t) ++ "Auxiliary", k, "bool"] ++ fields d q.erase

structure Match (k : String) (xs : Fields) where
  source : Shallow.NamedClaim d.development ["Word", k]
  printed : Closed (fragment d) .bool
  read : row d k printed = xs
  kind : source.claim.kind = .assertion
  retained : List Key
  aligned : Aligned d c C (normalized d c retained source.claim.term).val printed

def match? (ks : List Key) (rd : Reader d) (rs : List (Σ a, Role d a)) (k : String) (xs : Fields) :
    Option (Match d c C k xs) := do
  if xs.contains "unsupported" || (t != .hol && t != .isabelle) then none else
  if h : (d.development.claim? ["Word", k]).isSome then
    let q := Shallow.namedClaim d.development ["Word", k] h
    let u := normalized d c ks q.claim.term
    let some (v, []) := align? d c C rd rs xs.length u.val (xs.drop 5) | none
    if ok : row d k v.val = xs then
      match e : q.claim.kind with
      | .assertion => return ⟨q, v.val, ok, e, ks, v.property⟩
      | _ => none
    else none
  else none

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions
