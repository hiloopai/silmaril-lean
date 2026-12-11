module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Thms
public import Mathlib.Data.List.Forall2

/-! # Compare the ordered nonword numerical claims in a linked batch

The schedule comes from the checked source assertions. A HOL4
projection claim needs a second read of the function of its free
parameters. That read is never treated as a true closed assertion.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Batch
open Elaboration (Key)
open Standard.VerifiedTargets.Emitted (Fields)

def selected : Key → Bool
  | [owner,name] => (owner == "Num" || owner == "Num_extra") &&
      !name.contains "int32" && !name.contains "int64"
  | _ => false

variable {t ss} (d : Standard.Linked t ss)

def keys : List Key := (d.development.claims.map (·.key)).filter selected

inductive Request where
  | claim (key : Key)
  | raw (projection : Claim)
  deriving DecidableEq, Repr

def projection? (k : Key) : Option {c : Claim // c.key = k} :=
  if e : Claim.negative.key = k then some ⟨.negative,e⟩
  else if e : Claim.reduced.key = k then some ⟨.reduced,e⟩
  else none

def requests (t : Surface.Target) (k : Key) : List Request :=
  .claim k :: if t == .hol then ((projection? k).map (fun p => Request.raw p.val)).toList else []

def expected : List Request := (keys d).flatMap (requests t)

inductive Kind where
  | equality | order | real | projected | raw
  deriving DecidableEq, Repr

/-- Each comparison retains the two typed readings. The truth test
uses the value of the decoded expression or its exact predicate. -/
inductive Compared : Request → Fields → Prop where
  | discrete {k xs} (o : Arithmetic.Observation d k xs) (yes : Arithmetic.eval o.term = true) :
      Compared (.claim k) xs
  | real {b k xs} (o : Reals.Observation d b k xs) (yes : o.predicate.run = true) :
      Compared (.claim k) xs
  | projection {c xs} (o : Paired d c xs) : Compared (.claim c.key) xs
  | raw {c xs} (e : Native.readOpen c xs = some (Native.raw c)) : Compared (.raw c) xs

def row? (b : Reals.Inputs d) (r : Request) (xs : Fields) : Option {_kind : Kind // Compared d r xs} :=
  match r with
  | .raw c => do
    let some h := Native.exact? (Native.raw c) (Native.readOpen c xs) | none
    return ⟨.raw, .raw h.down⟩
  | .claim k => do
    if let some p := projection? k then
      let some o := paired? d p.val xs | none
      return ⟨.projected, p.property ▸ Compared.projection o⟩
    if k == ["Num","integer_test29"] || (k[1]?.getD "").startsWith "real_test" then
      let some o := Reals.observe? d b k xs | none
      if h : o.predicate.run = true then return ⟨.real,.real o h⟩ else none
    let some o := Arithmetic.observe? d k xs | none
    let result : Bool := Arithmetic.eval o.term
    if h : result = true then
      return ⟨o.matched.elim (fun _ => .equality) (fun _ => .order), .discrete o h⟩
    else none

def compareRows (b : Reals.Inputs d) : (rs : List Request) → (xs : List Fields) →
    Except String {_kinds : List Kind // List.Forall₂ (Compared d) rs xs}
  | [], [] => .ok ⟨[], .nil⟩
  | [], _ :: _ => .error "unexpected trailing numerical kernel fields"
  | r :: _, [] => .error s!"missing {reprStr r}"
  | r :: rs, x :: xs => do
    let some h := row? d b r x | .error s!"failed paired check of {reprStr r}"
    let tail ← compareRows b rs xs
    return ⟨h.val :: tail.val, .cons h.property tail.property⟩

/-- Reject duplicate source keys and require every closed or open
read exactly where the actual claims prescribe it. -/
def check (b : Reals.Inputs d) (xs : List Fields) :
    Except String {_kinds : List Kind // (keys d).Nodup ∧ List.Forall₂ (Compared d) (expected d) xs} :=
  if h : (keys d).Nodup then
    (compareRows d b (expected d) xs).map (fun v => ⟨v.val,h,v.property⟩)
  else .error "ambiguous numerical claim"

/-- The independent native observations have three different typed
models. Reconstruction allows an arbitrary inverse at zero. -/
def NativeHolds (isa : Bool) (xs : Fields) : Prop :=
  (Arithmetic.table isa).truth? Arithmetic.model xs = some true ∨
  (Reals.table isa).truth? (Reals.model isa) xs = some true ∨
  ∀ z, (Native.table isa).truth? (Native.model isa z) xs = some true

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Batch
