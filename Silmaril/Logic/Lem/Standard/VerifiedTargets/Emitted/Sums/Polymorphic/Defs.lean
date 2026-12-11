module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Quantified.Thms
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Branches.Thms

/-! # The installed, polymorphic Either equations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Polymorphic
open Core
open scoped Core
open Comparison (comp ord)

abbrev either : Ty 2 := .named Library.Structural.Either.head Datatype.Adapter.anchor .param
abbrev product : Ty 2 := .prod (.param 0) (.param 1)

/-- Case operators occur only with ordering result. The comparator and
injections retain their entire schemes. -/
inductive Sym : Scheme → Type
  | all : Sym Quantified.every
  | eq : Sym Quantified.equal
  | cmp : Sym sig
  | left : Sym ⟨2, .arr (.param 0) either⟩
  | right : Sym ⟨2, .arr (.param 1) either⟩
  | lt : Sym ⟨0, ord⟩
  | gt : Sym ⟨0, ord⟩
  | pair : Sym ⟨2, .arr (.param 0) (.arr (.param 1) product)⟩
  | pairCase : Sym ⟨2, .arr product (.arr (comp (.param 0) (.param 1)) ord)⟩
  | sumCase : Sym ⟨2, .arr either (.arr (.arr (.param 0) ord) (.arr (.arr (.param 1) ord) ord))⟩

abbrev fragment : Fragment := ⟨Sym⟩
def operators : Quantified.Operators fragment := ⟨.all, .eq⟩

def name (isa : Bool) : {s : Scheme} → Sym s → Elaboration.Key
  | _, .all => if isa then ["HOL", "All"] else ["bool", "!"]
  | _, .eq => if isa then ["HOL", "eq"] else ["min", "="]
  | _, .cmp => [if isa then "Lem_either" else "lem_either", "either_setElemCompare"]
  | _, .left => if isa then ["Sum_Type", "Inl"] else ["sum", "INL"]
  | _, .right => if isa then ["Sum_Type", "Inr"] else ["sum", "INR"]
  | _, .lt => Order.kernelName isa (.tag .lt)
  | _, .gt => Order.kernelName isa (.tag .gt)
  | _, .pair => ["pair", ","]
  | _, .pairCase => ["pair", "pair_CASE"]
  | _, .sumCase => ["sum", "sum_CASE"]

variable {n d : Nat} {Γ : Ctx n d}
def call {s : Scheme} (x : Sym s) (σ : Fin s.arity → Ty n) : Term fragment Γ (s.body.subst σ) :=
  .global ⟨_, x, σ⟩

abbrev F : Ty 4 := comp (.param 0) (.param 1)
abbrev G : Ty 4 := comp (.param 2) (.param 3)
abbrev Law := Quantified.Closed fragment 4

def fields (isa : Bool) (p : Quantified.Closed fragment n) : Fields :=
  p.fields operators (fun r => name isa r.sym)

/-- HOL4 stores one equation for the case tree. The dictionaries are
still in scope underneath four additional abstractions on the right. -/
def definition : Law :=
  let sums := args₂ (sum 0 2) (sum 1 3)
  .all F (.all G (.all (sum 0 2) (.all (sum 1 3) (.eq
    (lem_app% (call .cmp .param) [.var 3, .var 2, .var 1, .var 0])
    (lem_app% (call .pairCase sums) [lem_app% (call .pair sums) [.var 1, .var 0],
      .lam (.lam (lem_app% (call .sumCase (args 0 2)) [.var 1,
        .lam (lem_app% (call .sumCase (args 1 3)) [.var 1,
          .lam (lem_app% (.var 7) [.var 1, .var 0]), .lam (call .lt (fun _ => .bool))]),
        .lam (lem_app% (call .sumCase (args 1 3)) [.var 1,
          .lam (call .gt (fun _ => .bool)), .lam (lem_app% (.var 6) [.var 1, .var 0])])]))])))))

inductive Row where
  | ll | rr | lr | rl
  deriving DecidableEq

/-- The two dictionaries are quantified even in rows that discard both. -/
def Row.law : Row → Law
  | .ll => .all F (.all G (.all (.param 0) (.all (.param 1) (.eq
      (lem_app% (call .cmp .param) [.var 3, .var 2, .app (call .left (args 0 2)) (.var 1),
        .app (call .left (args 1 3)) (.var 0)]) (lem_app% (.var 3) [.var 1, .var 0])))))
  | .rr => .all F (.all G (.all (.param 2) (.all (.param 3) (.eq
      (lem_app% (call .cmp .param) [.var 3, .var 2, .app (call .right (args 0 2)) (.var 1),
        .app (call .right (args 1 3)) (.var 0)]) (lem_app% (.var 2) [.var 1, .var 0])))))
  | .lr => .all F (.all G (.all (.param 0) (.all (.param 3) (.eq
      (lem_app% (call .cmp .param) [.var 3, .var 2, .app (call .left (args 0 2)) (.var 1),
        .app (call .right (args 1 3)) (.var 0)]) (call .lt (fun _ => .bool))))))
  | .rl => .all F (.all G (.all (.param 2) (.all (.param 1) (.eq
      (lem_app% (call .cmp .param) [.var 3, .var 2, .app (call .right (args 0 2)) (.var 1),
        .app (call .left (args 1 3)) (.var 0)]) (call .gt (fun _ => .bool))))))

def rows : List Law := [Row.ll.law, Row.rr.law, Row.lr.law, Row.rl.law]
def installed (isa : Bool) : List Law := if isa then rows else [definition]

variable {w : Elaboration.World} (L : Inputs w)
abbrev Principal (w : Elaboration.World) := ∀ δ : TyEnv 4, @Val _ w.types δ sig.body

def inject (δ : TyEnv 2) : (δ 0).carrier ⊕ (δ 1).carrier → @Val _ w.types δ either :=
  Sum.elim (w.runtime _ L.left.val δ) (w.runtime _ L.right.val δ)

noncomputable def unpack (δ : TyEnv 2) :=
  letI : Nonempty ((δ 0).carrier ⊕ (δ 1).carrier) := ⟨.inl (δ 0).point⟩
  Function.invFun (inject L δ)

open Classical in
noncomputable def model (op : Principal w) : @Model w.types fragment
  | _, .all, _ => fun f => decide (∀ x, f x = true)
  | _, .eq, _ => fun x y => decide (x = y)
  | _, .cmp, δ => op δ
  | _, .left, δ => w.runtime _ L.left.val δ
  | _, .right, δ => w.runtime _ L.right.val δ
  | _, .lt, _ => @Term.value _ w.types _ _ w.runtime (Order.tag L.order .lt) Fin.elim0
  | _, .gt, _ => @Term.value _ w.types _ _ w.runtime (Order.tag L.order .gt) Fin.elim0
  | _, .pair, _ => Prod.mk
  | _, .pairCase, _ => fun p f => f p.1 p.2
  | _, .sumCase, δ => fun x l r => Sum.elim l r (unpack L δ x)

noncomputable def interpretation (z : Saved L) : Interpretation fragment :=
  ⟨w.types, model L (w.runtime _ z.sym)⟩

def sentence (p : Law) := (p.term operators).close

/-- At this assignment, align just the observed non-comparator operations.
The comparator is the only symbol with four parameters. -/
def Initial (ps : List Law) (K : @Model w.types fragment) (δ : TyEnv 4) : Prop :=
  letI := w.types
  ∀ p ∈ ps, ∀ r ∈ Lem.ToHOL.refs (p.term operators), r.scheme.arity ≠ 4 →
    r.eval K δ = r.eval (model L (K _ .cmp)) δ

/-- On HOL4, the four derived equations follow the original case tree. -/
def exported (isa : Bool) := if isa then rows else definition :: rows

theorem stored (isa) : installed isa ⊆ exported isa := by cases isa <;> simp [installed, exported]

def readLaw {n} (isa : Bool) (p : Quantified.Closed fragment n) (xs : Fields) :=
  p.read? (fun r => name isa r.sym) xs operators

/-- No missing or extra law is accepted. -/
def decode (isa : Bool) : List Law → List Fields → Option (List (Quantified.Proposition fragment 4))
  | [], [] => some []
  | p :: ps, xs :: more => do
      let t ← readLaw isa p xs
      return t :: (← decode isa ps more)
  | _, _ => none

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Polymorphic
