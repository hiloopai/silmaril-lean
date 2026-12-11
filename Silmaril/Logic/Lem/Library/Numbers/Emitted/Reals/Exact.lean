module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Defs
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Reals.Bindings

/-! # Partial exact observations of mathematical real expressions

Products and arrows propagate the observations through class dictionaries
and ordinary functions. Unknowns convey no information and cannot certify
an operand. No real operation has to run in the interpreter.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
open Core

theorem Binding.eq {t ss d p} (b : @Binding t ss d p) :
    source d b.term = p.run d.prepared.types (t == .isabelle) := Proofs.binding b

inductive Exact where
  | rat (q : Rat)
  | sqrt (isa : Bool) (i : Int)
  deriving DecidableEq

noncomputable def Exact.real : Exact → ℝ
  | .rat q => q
  | .sqrt isa i => root isa i

inductive Predicate where
  | constant (v : Bool)
  | cmp (strict : Bool) (lhs rhs : Rat)
  | eqRat (lhs rhs : Rat)
  | eqInt (lhs rhs : Int)
  | not (body : Predicate)
  deriving DecidableEq, Repr

def Predicate.run : Predicate → Bool
  | .constant b => b
  | .cmp strict a b => if strict then decide (a < b) else decide (a ≤ b)
  | .eqRat a b => decide (a = b)
  | .eqInt a b => decide (a = b)
  | .not p => !p.run

def Predicate.test (c : Scalar.Comparison) (x y : Rat) : Predicate :=
  match c with
  | .lt => .cmp true x y | .le => .cmp false x y
  | .gt => .cmp true y x | .ge => .cmp false y x

def Predicate.comparison : Predicate → Bool
  | .constant _ => false
  | .not p => p.comparison
  | _ => true

structure View (A : Type) where
  data : Type
  valid : A → data → Prop
  unknown : data
  missing : ∀ a, valid a unknown

def optional {A B : Type} (ok : A → B → Prop) : View A :=
  ⟨Option B, fun a o => ∀ b, o = some b → ok a b, none, by simp⟩

def excluded (A : Type) : View A := ⟨Unit, fun _ _ => True, (), fun _ => trivial⟩

def View.arrow {A B} (a : View A) (b : View B) : View (A → B) :=
  ⟨a.data → b.data, fun f g => ∀ x y, a.valid x y → b.valid (f x) (g y),
    fun _ => b.unknown, fun _ _ _ _ => b.missing _⟩

def View.product {A B} (a : View A) (b : View B) : View (A × B) :=
  ⟨a.data × b.data, fun x y => a.valid x.1 y.1 ∧ b.valid x.2 y.2,
    (a.unknown,b.unknown), fun _ => ⟨a.missing _,b.missing _⟩⟩

def view (T : TypeModel) : (a : Ty 0) → View (V T a)
  | .bool => optional fun (b : Bool) (p : Predicate) => b = p.run
  | .nat => optional (Eq (α := Nat))
  | .arr a b => (view T a).arrow (view T b)
  | .prod a b => (view T a).product (view T b)
  | .named c _ _ =>
    if c = Fields.head then optional fun x (q : Exact) => HEq x q.real
    else if c = Scalar.head ["Num"] "integer" then optional fun x (i : Int) => HEq x i
    else if c = Scalar.head [] "numeral" then optional fun x (n : Nat) => HEq x n
    else excluded _
  | _ => excluded _

variable {F : Fragment} {T : TypeModel}
abbrev Image (T : TypeModel) (a : Ty 0) := (view T a).data
abbrev Env' (T : TypeModel) {m} (Γ : Ctx 0 m) := (i : Fin m) → Image T (Γ i)
abbrev Refs (T : TypeModel) (F : Fragment) := (r : Ref F 0) → Image T r.type

def inspectTerm (I : Refs T F) {m : Nat} {Γ : Ctx 0 m} {a : Ty 0} :
    Term F Γ a → Env' T Γ → Image T a
  | .var i, ρ => ρ i
  | .global r, _ => I r
  | .bool b, _ => some (Predicate.constant b)
  | .lam u, ρ => fun x => inspectTerm I u (Fin.cases x ρ)
  | .app f x, ρ => inspectTerm I f ρ (inspectTerm I x ρ)

abbrev Sample (T : TypeModel) (a : Ty 0) (v : V T a) :=
  {x : Image T a // (view T a).valid v x}

abbrev Supplies (M : @Model (D T) F) (I : Refs T F) : Prop :=
  ∀ r, (view T r.type).valid (@Ref.eval _ (D T) _ M Fin.elim0 r) (I r)

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
