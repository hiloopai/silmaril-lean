module

public import Silmaril.Logic.Lem.TupleShape.Defs
import Silmaril.Proofs.Logic.Lem.TupleShape.Substitution
import Silmaril.Proofs.Logic.Lem.TupleShape.Tuples
import Silmaril.Proofs.Logic.Lem.TupleShape.Validity

/-! # Specializing type keys before lowering them to Core carriers -/

@[expose] public section
namespace Silmaril.Logic.Lem.TupleShape
open Core (Ty NumExpr)
variable {n m k l : Nat}

theorem lower_named {c : Core.TypeCtor} (h : c.name ≠ "#tuple")
    (ws : Fin c.numArity → Nat) (ts : Fin c.arity → Ty n) :
    lower (.named c ws ts) = .named c ws (fun i => lower (ts i)) := by
  simp [lower, rebuild, Proofs.notTagged h]

theorem valid_named {c : Core.TypeCtor} (h : c.name ≠ "#tuple")
    (ws : Fin c.numArity → Nat) (ts : Fin c.arity → Ty n) :
    Valid (.named c ws ts) ↔ ∀ i, Valid (ts i) := by
  simp [Valid, allowed, h]

theorem valid_tuple (xs : List (Ty n)) :
    Valid (tuple xs) ↔ 2 ≤ xs.length ∧ ∀ x ∈ xs, Valid x :=
  Proofs.valid_tuple xs

theorem lower_tuple (x y : Ty n) (xs : List (Ty n)) :
    lower (tuple (x :: y :: xs)) = nest Ty.prod (lower x) ((y :: xs).map lower) :=
  Proofs.lower_tuple x y xs

theorem lower_subst (a : Ty n) (σ : Fin n → Ty m) :
    lower (a.subst σ) = (lower a).subst (fun i => lower (σ i)) :=
  Proofs.lower_subst a σ

theorem valid_subst {a : Ty n} (h : Valid a) {σ : Fin n → Ty m} (hs : ∀ i, Valid (σ i)) :
    Valid (a.subst σ) :=
  (Proofs.allowed_subst true a σ hs).trans h

/-- Ordinary nominal heads and all their arguments survive unchanged. -/
theorem ordinary {a : Ty n} (h : Ordinary a) : Valid a ∧ lower a = a :=
  Proofs.ordinary a h

/-- No generated or imported carrier containing the reserved name
can be the lowering of a valid key. -/
theorem lower_ordinary {a : Ty n} (h : Valid a) : Ordinary (lower a) :=
  Proofs.lower_ordinary a h

theorem key_iff {a : Ty n} : Nonempty (Key a) ↔ Ordinary a :=
  ⟨fun ⟨k⟩ => k.2.2 ▸ lower_ordinary k.2.1, fun h => ⟨⟨a, ordinary h⟩⟩⟩

theorem clear_ordinary {a : Ty n} (h : clear a) : Ordinary a :=
  Proofs.clear_ordinary a h

/-- The carrier can stand in for a missing source key only when
its grouping is recoverable. -/
def ofClear (a : Ty n) (h : clear a) : Key a := ⟨a, ordinary (clear_ordinary h)⟩

theorem Key.eq_of_clear {a : Ty n} (x : Key a) (h : clear a) : x = ofClear a h := by
  apply Subtype.ext
  exact (Proofs.unique_clear x.val (x.2.2.symm ▸ h)).symm.trans x.2.2

def Key.subst {a : Ty n} (x : Key a) {σ : Fin n → Ty m} (ks : ∀ i, Key (σ i)) : Key (a.subst σ) :=
  ⟨x.val.subst (fun i => (ks i).val), valid_subst x.2.1 (fun i => (ks i).2.1), by
    simp only [lower_subst, x.2.2, fun i => (ks i).2.2]⟩

namespace Symbolic

theorem lower_named {c : Core.TypeCtor} (h : c.name ≠ "#tuple")
    (ws : Fin c.numArity → NumExpr k) (ts : Fin c.arity → Numeric.Ty n k) :
    lower (.named c ws ts) = .named c ws (fun i => lower (ts i)) := by
  simp [lower, rebuild, Proofs.notTagged h]

theorem valid_named {c : Core.TypeCtor} (h : c.name ≠ "#tuple")
    (ws : Fin c.numArity → NumExpr k) (ts : Fin c.arity → Numeric.Ty n k) :
    Valid (.named c ws ts) ↔ ∀ i, Valid (ts i) := by
  simp [Valid, allowed, h]

theorem valid_tuple (xs : List (Numeric.Ty n k)) :
    Valid (tuple xs) ↔ 2 ≤ xs.length ∧ ∀ x ∈ xs, Valid x :=
  Proofs.symbolic_valid_tuple xs

theorem lower_tuple (x y : Numeric.Ty n k) (xs : List (Numeric.Ty n k)) :
    lower (tuple (x :: y :: xs)) = nest Numeric.Ty.prod (lower x) ((y :: xs).map lower) :=
  Proofs.symbolic_lower_tuple x y xs

theorem lower_subst (a : Numeric.Ty n k) (τ : Fin n → Numeric.Ty m l) (σ : Fin k → NumExpr l) :
    lower (a.subst τ σ) = (lower a).subst (fun i => lower (τ i)) σ :=
  Proofs.symbolic_subst a τ σ

theorem valid_subst {a : Numeric.Ty n k} (h : Valid a) {τ : Fin n → Numeric.Ty m l}
    (ht : ∀ i, Valid (τ i)) (σ : Fin k → NumExpr l) : Valid (a.subst τ σ) :=
  (Proofs.symbolic_allowed_subst true a τ σ ht).trans h

theorem ordinary {a : Numeric.Ty n k} (h : Ordinary a) : Valid a ∧ lower a = a :=
  Proofs.symbolic_ordinary a h

theorem lower_ordinary {a : Numeric.Ty n k} (h : Valid a) : Ordinary (lower a) :=
  Proofs.symbolic_lower_ordinary a h

theorem key_iff {a : Numeric.Ty n k} : Nonempty (Key a) ↔ Ordinary a :=
  ⟨fun ⟨x⟩ => x.2.2 ▸ lower_ordinary x.2.1, fun h => ⟨⟨a, ordinary h⟩⟩⟩

/-- Numeric erasure specializes size slots and retains tuple tags. -/
theorem lower_erase (a : Numeric.Ty n k) (ν : Numeric.Assignment k) :
    TupleShape.lower (a.erase ν) = (lower a).erase ν :=
  Proofs.lower_erase a ν

theorem valid_erase (a : Numeric.Ty n k) (ν : Numeric.Assignment k) :
    TupleShape.Valid (a.erase ν) ↔ Valid a := by
  unfold TupleShape.Valid Valid; rw [Proofs.allowed_erase]

/-- Changing lengths cannot introduce or remove a tuple boundary.
In particular an anchor suffices to test for unique grouping. -/
theorem clear_erase (a : Numeric.Ty n k) (ν μ : Numeric.Assignment k) :
    TupleShape.clear (a.erase ν) = TupleShape.clear (a.erase μ) :=
  Proofs.clear_erase a ν μ

def ofClear (a : Numeric.Ty n k) {ν : Numeric.Assignment k} (h : TupleShape.clear (a.erase ν)) :
    Key a :=
  ⟨a, ordinary (by simpa [TupleShape.Ordinary, Ordinary, Proofs.allowed_erase] using clear_ordinary h)⟩

theorem lower_ofCore (a : Ty n) (τ : Fin n → Numeric.Ty m k) :
    lower (Numeric.Ty.ofCore τ a) = Numeric.Ty.ofCore (fun i => lower (τ i)) (TupleShape.lower a) :=
  Proofs.lower_ofCore a τ

theorem valid_ofCore {a : Ty n} (h : TupleShape.Valid a) {τ : Fin n → Numeric.Ty m k}
    (ht : ∀ i, Valid (τ i)) : Valid (Numeric.Ty.ofCore τ a) :=
  (Proofs.allowed_ofCore true a τ ht).trans h

def Key.subst {a : Numeric.Ty n k} (x : Key a) {τ : Fin n → Numeric.Ty m l} (ks : ∀ i, Key (τ i))
    (σ : Fin k → NumExpr l) : Key (a.subst τ σ) :=
  ⟨x.val.subst (fun i => (ks i).val) σ, valid_subst x.2.1 (fun i => (ks i).2.1) σ, by
    simp only [lower_subst, x.2.2, fun i => (ks i).2.2]⟩

def Key.erase {a : Numeric.Ty n k} (x : Key a) (ν : Numeric.Assignment k) : TupleShape.Key (a.erase ν) :=
  ⟨x.val.erase ν, (valid_erase x.val ν).mpr x.2.1, by rw [lower_erase, x.2.2]⟩

def Key.ofCore {a : Ty n} (x : TupleShape.Key a) {τ : Fin n → Numeric.Ty m k} (ks : ∀ i, Key (τ i)) :
    Key (Numeric.Ty.ofCore τ a) :=
  ⟨Numeric.Ty.ofCore (fun i => (ks i).val) x.val, valid_ofCore x.2.1 (fun i => (ks i).2.1), by
    simp only [lower_ofCore, x.2.2, fun i => (ks i).2.2]⟩

end Symbolic
end Silmaril.Logic.Lem.TupleShape
