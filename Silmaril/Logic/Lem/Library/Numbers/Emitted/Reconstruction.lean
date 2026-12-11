module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Source
public import Silmaril.Logic.Lem.Library.Numbers.Agreement.Thms

/-! # The source constructor and projection expressions in a Standard link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Source

open Core Standard.VerifiedTargets
open Classes.Dictionary (pack project)
open Indreln.Binders (global)
open scoped Core

abbrev I : Ty 0 := Scalar.int

def divide (t : Surface.Target) := if t == .hol then Rational.divide Standard.holNumbers (0 : Rat)
  else Rational.divide .isabelle ()

inductive Primitive where
  | fromInt | fromInteger | num | den | div

variable {t : Surface.Target} {ss : Elaboration.Sources} (d : Standard.Linked t ss)

def primitive (t : Surface.Target) (T : TypeModel) : Primitive → Op (Rational.types T)
  | .fromInt => ⟨"Num", "rationalFromInt", I.arr Q, Rat.ofInt⟩
  | .fromInteger => ⟨"Num", "rationalFromInteger", Z.arr Q, Rat.ofInt⟩
  | .num => ⟨"Num", "rationalNumerator", proj, Rat.num⟩
  | .den => ⟨"Num", "rationalDenominator", proj, denominator⟩
  | .div => ⟨"Num", "rationalDiv", binary Q, divide t⟩

abbrev op (p : Primitive) := primitive t d.prepared.types p

structure Entry (p : Primitive) where
  sym : d.development.world.frag.Const (op d p).scheme
  lookup : d.development.world.lookup (op d p).key = some ⟨_, sym⟩
  job : Agreement.provided d (op d p).key

def entry? (p : Primitive) : Option (Entry d p) := do
  let x ← Shallow.value? d.development (op d p).key (op d p).scheme
  if h : x.key = (op d p).key ∧ Agreement.provided d (op d p).key then
    return ⟨x.symbol, (congrArg _ h.1.symm).trans x.found, h.2⟩
  else none

abbrev Entries := (p : Primitive) → Entry d p

def entries? : Option (Entries d) := do
  let i ← entry? d .fromInt
  let j ← entry? d .fromInteger
  let n ← entry? d .num
  let b ← entry? d .den
  let v ← entry? d .div
  return fun p => match p with
    | .fromInt => i | .fromInteger => j | .num => n | .den => b | .div => v

section
variable {d} (L : Entries d) {m : Nat} {Γ : Ctx 0 m}

def use (p : Primitive) : Term d.development.world.frag Γ (op d p).ty := global (L p).sym

def division : Term d.development.world.frag Γ (binary Q) :=
  let data := d.development.world.data
  project data (pack data (fun _ : Fin 1 => use L .div)) 0

def fraction : Closed d.development.world.frag (I.arr (I.arr Q)) :=
  .lam (.lam (lem_app% (division L) [.app (use L .fromInt) (.var 1), .app (use L .fromInt) (.var 0)]))

def reconstruct : Closed d.development.world.frag (Q.arr Q) :=
  .lam (lem_app% (division L) [.app (use L .fromInteger) (.app (use L .num) (.var 0)),
    .app (use L .fromInteger) (.app (use L .den) (.var 0))])

def retain (k : Elaboration.Key) : Bool :=
  [.fromInt, .fromInteger, .num, .den, .div].any (fun p => k == (primitive .hol .unit p).key)

def compare? {a : Ty 0} (u v : Closed d.development.world.frag a) :=
  Directives.Linker.compareBodiesWith (s := ⟨0,a⟩) d.development.world.symbolEq
    (unfoldTerm d.development.files.extension retain u) v

end

structure LetParts {F : Fragment} (u : Elaboration.ClosedBool F) where
  seed : Closed F Q
  body : Term F (Ctx.push Fin.elim0 Q) .bool
  form : u = .letIn seed body

def letParts? {F : Fragment} : (u : Elaboration.ClosedBool F) → Option (LetParts u)
  | .app (a := a) (.lam body) x =>
    if h : a = Q then
      some ⟨cast (congrArg (Closed F) h) x,
        cast (congrArg (fun r => Term F (Ctx.push Fin.elim0 r) .bool) h) body, by cases h; rfl⟩
    else none
  | _ => none

variable (c : Claim) (q : Shallow.NamedClaim d.development c.key)

/-- The original let and comparison are retained. Compare the two
function bodies before applying the primitive laws. Only the signed
literals and the right operand are checked by evaluating closed terms. -/
structure Shape where
  supported : t = .hol ∨ t = .isabelle
  L : Entries d
  bind : LetParts q.claim.term
  args : Operands I bind.seed
  expr : Operands Q bind.body
  equality : Structural d.development.world
  eqCheck : (matchEq? d equality Q (.letIn bind.seed expr.op)).isSome
  fracCheck : (compare? (d := d) args.op (fraction L)).isSome
  lhsCheck : (compare? (d := d) (.lam expr.lhs) (reconstruct L)).isSome

structure Reconstruction extends Shape d c q where
  numerator : eval d args.lhs = c.n
  denominator : eval d args.rhs = (4 : Int)
  rhs : eval d (.letIn bind.seed expr.rhs) = c.rhs c.input

def shape? : Option (Shape d c q) := do
  let L ← entries? d
  let e ← ToIsabelle.Basic.structural? d
  let b ← letParts? q.claim.term
  let a ← operands? I b.seed
  let x ← operands? Q b.body
  let E := (matchEq? d e Q (.letIn b.seed x.op)).isSome
  let F := (compare? (d := d) a.op (fraction L)).isSome
  let X := (compare? (d := d) (.lam x.lhs) (reconstruct L)).isSome
  if ok : Adapter.prover t ∧ E ∧ F ∧ X then
    have supported : t = .hol ∨ t = .isabelle := by
      have ht := ok.1; cases t <;> first | exact Or.inl rfl | exact Or.inr rfl | cases ht
    return ⟨supported,L,b,a,x,e,ok.2.1,ok.2.2.1,ok.2.2.2⟩
  else none

def reconstruction? : Option (Reconstruction d c q) := do
  let s ← shape? d c q
  let n : Int := eval d s.args.lhs
  let m : Int := eval d s.args.rhs
  let r : Rat := eval d (.letIn s.bind.seed s.expr.rhs)
  if vals : n = c.n ∧ m = 4 ∧ r = c.rhs c.input then
    return ⟨s,vals.1,vals.2.1,vals.2.2⟩
  else none

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Source
