module

public import Silmaril.Logic.Lem.Datatype.Nested.Thms
public import Silmaril.Logic.Lem.Core.Curried.Thms

/-! # A typed nominal carrier for iterated self-applications -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Nested
open Core

structure Family where
  path : List String
  name : String
  layout : Layout
  base : Fin layout.count
  ground : ∀ j, layout.depth base j = 0

namespace Family
variable (S : Family)

def head : TypeCtor := ⟨S.path, S.name, 1, 0⟩

def apply (t : Ty 1) : Ty 1 := .named S.head Fin.elim0 (fun _ => t)

/-- The empty size vector agrees with the nominal source binding
definitionally, and with the constant-zero vector extensionally. -/
theorem apply_eq (t : Ty 1) : S.apply t = .named S.head (fun _ => 0) (fun _ => t) :=
  congrArg (fun ν => Ty.named S.head ν (fun _ => t)) (funext fun i => i.elim0)

def iterate : Nat → Ty 1 → Ty 1
  | 0, t => t
  | n+1, t => iterate n (S.apply t)

theorem iterate_add (m n : Nat) (t : Ty 1) :
    S.iterate (m+n) t = S.iterate m (S.iterate n t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => exact ih (S.apply t)

def ty (n : Nat) := S.iterate n (.param 0)

def meaning : S.head.Meaning := fun _ δ =>
  let x := δ ⟨0, Nat.zero_lt_one⟩
  ⟨Layer S.layout x.carrier, .node S.base (fun j => (S.ground j).symm ▸ Tree.value x.point)⟩

abbrev Realizes (D : TypeModel) := D.interpret S.head = S.meaning

@[instance_reducible] def install (D : TypeModel) : TypeModel :=
  bindHeads D (fun _ : Fin 1 => S.head) (fun _ => S.meaning)

theorem realizes (D : TypeModel) : S.Realizes (S.install D) :=
  bindHeads_at D (fun _ : Fin 1 => S.head) (fun _ => S.meaning) (fun _ _ _ => Subsingleton.elim _ _) 0

theorem agrees (D : TypeModel) {ks : List TypeCtor} (fresh : S.head ∉ ks) :
    Agrees ks (S.install D) D :=
  fun c hc => bindHeads_other D (fun _ : Fin 1 => S.head) (fun _ => S.meaning) c (fun _ e => fresh (e ▸ hc))

variable {S} {D : TypeModel} (h : S.Realizes D) (δ : TyEnv 1)
namespace Realizes

include h in
theorem applied (t : Ty 1) : @Val 1 D δ (S.apply t) = Layer S.layout (@Val 1 D δ t) :=
  congrArg (fun v : S.head.Meaning => (v Fin.elim0 (fun _ => @Ty.denote 1 D δ t)).carrier) h

/-- Interpret each composition at its own carrier, without inverting
an equality between applications of a type operator. -/
def levels : (n : Nat) → (t : Ty 1) → @Val 1 D δ (S.iterate n t) ≃ Tree S.layout (@Val 1 D δ t) n
  | 0, _ => (zero _ _).symm
  | n+1, t =>
    ((levels n (S.apply t)).trans (Equiv.cast (congrArg (fun X => Tree S.layout X n) (h.applied δ t)))).trans
      (shift _ _ n).symm

end Realizes
end Family
end Silmaril.Logic.Lem.Datatype.Nested
