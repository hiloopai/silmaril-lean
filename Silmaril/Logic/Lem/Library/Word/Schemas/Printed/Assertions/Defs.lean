module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions.Roles

/-! # Interpreting printed Word assertions with the existing numeral catalogue -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions
open Core Elaboration CrossTarget Observations
open Standard.VerifiedTargets.Emitted (Fields bodyFields readBody)
abbrev Kind := Numbers.Emitted.Arithmetic.Kind
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {a b : Ty 0} (c : Linked.Certificate d) (C : Linked.Ctors d c.shapes)

def digitNames (t : Surface.Target) :=
  if isa t then
      ["num.One", "num.Bit0", "num.Bit1", "numeral_class.numeral", "zero_class.zero",
       "one_class.one", "uminus_class.uminus", "ring_1_class.of_int"]
    else ["0", "ZERO", "BIT1", "BIT2", "NUMERAL", "int_of_num", "int_neg", "n2w", "word_2comp"]

/-- Restrict the Num replay to digit constructors, injections and negation.
A Word operation cannot be replaced by a numeric evaluation rule. -/
def numTable : Standard.VerifiedTargets.Emitted.ImportsTable Numbers.Emitted.Arithmetic.F :=
  let base := Numbers.Emitted.Arithmetic.table (isa t)
  { base with instances := base.instances.filter fun r => (digitNames t).contains ((base.name r).getLast?.getD "") }
abbrev numeric (k : Kind) := Closed Numbers.Emitted.Arithmetic.F k.ty

/-- Instantiate the numerical table only at these six Lem types. -/
structure Domain (a : Ty 0) where
  kind : Kind
  rep : val d a = kind.carrier

def domain? (a : Ty 0) : Option (Domain d a) :=
  if e : a = .nat then some ⟨.num .naturals, by cases e; rfl⟩
  else if e : a = Scalar.natural then some ⟨.num .naturals, by cases e; rfl⟩
  else if e : a = Scalar.integer then some ⟨.num .integers, by cases e; rfl⟩
  else if e : a = Scalar.int then some ⟨.num .integers, by cases e; rfl⟩
  else if e : a = Numbers.FixedTypes.int32 then some ⟨.num .int32, by cases e; rfl⟩
  else if e : a = Numbers.FixedTypes.int64 then some ⟨.num .int64, by cases e; rfl⟩
  else none

abbrev numFields {k} (u : numeric k) := bodyFields (numTable (t := t)) u.erase

def parseNumber (t : Surface.Target) (k : Kind) (xs : Fields) : Option (numeric k) := do
  let (e, []) ← readBody (numTable (t := t)) xs.length 0 xs | none
  e.check Fin.elim0 k.ty

inductive Symbol : Scheme → Type where
  | role {a : Ty 0} (r : Role d a) : Symbol ⟨0, a⟩
  | number {a : Ty 0} (k : Domain d a) (u : numeric k.kind)
    (found : domain? d a = some k)
    (ok : parseNumber t k.kind (numFields (t := t) u) = some u) : Symbol ⟨0, a⟩

abbrev fragment := Fragment.mk (Symbol d)

def model : @Model (D d) (fragment d)
  | _, .role r, δ => Numbers.atEnv (r.template d c C).closed δ
  | _, .number k u .., δ => Numbers.atEnv (cast k.rep.symm (Numbers.Emitted.Arithmetic.eval u)) δ

def fields : {m : Nat} → Core.Linked (fragment d) 0 m → Fields
  | _, .bool b => [if b then "true" else "false"]
  | _, .app f x => "app" :: fields f ++ fields x
  | _, .global r => match r.scheme, r.sym with
    | _, .role e => "const" :: e.key d (isa t) ++ shape r.type
    | _, .number _ u .. => numFields (t := t) u
  | _, _ => ["unsupported"]

abbrev readValue (p : Closed (fragment d) a) := @Term.value _ (D d) _ _ (model d c C) p Fin.elim0

def embed (p : Symbol d ⟨0, a⟩) : Closed (fragment d) a :=
  (Ref.mk (F := fragment d) ⟨0, a⟩ p Ty.param).term a.subst_id

theorem embed_eq (p : Symbol d ⟨0, a⟩) : readValue d c C (embed d p) = model d c C _ p Fin.elim0 := by
  let _ := D d
  unfold readValue embed Term.value; exact eq_of_heq (Ref.eval_term _ _ _ _ _)

/-- Applications keep the correspondence of the function and its argument.
A method must match the typed template. The numerical rule records a
re-parsed expression from the digit table and compares its actual value. -/
inductive Aligned (c : Linked.Certificate d) (C : Linked.Ctors d c.shapes) :
    {a : Ty 0} → Closed (world d).frag a → Closed (fragment d) a → Prop
  | bool (x : Bool) : Aligned c C (.bool x) (.bool x)
  | role {a : Ty 0} (r : Role d a) : Aligned c C (r.template d c C).term (embed d (.role r))
  | number {a : Ty 0} (k : Domain d a) (x : numeric k.kind) (found ok) (u : Closed (world d).frag a)
      (value : cast k.rep.symm (Numbers.Emitted.Arithmetic.eval x) = eval d u) :
      Aligned c C u (embed d (.number k x found ok))
  | app {a b : Ty 0} {f : Closed (world d).frag (a.arr b)} {x g y} :
      Aligned c C f g → Aligned c C x y → Aligned c C (f.app x) (g.app y)

abbrev Result (u : Closed (world d).frag a) :=
  {p : Closed (fragment d) a // Aligned d c C u p}

def takeRole (r : Role d a) (u : Closed (world d).frag a) : Option (Result d c C u) := do
  let v := r.template d c C
  let ⟨h⟩ ← Reduction.same u v.term
  return ⟨embed d (.role r), h.symm ▸ .role r⟩

def app {u : Closed (world d).frag (a.arr b)} {v : Closed (world d).frag a}
    (f : Result d c C u) (x : Result d c C v) : Result d c C (u.app v) :=
  ⟨f.val.app x.val, .app f.property x.property⟩

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions
