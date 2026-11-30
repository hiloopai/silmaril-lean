module

public import Silmaril.Logic.AnalyticalHierarchy.Defs
import Silmaril.Proofs.Logic.AnalyticalHierarchy.Basic
import Silmaril.Proofs.Logic.AnalyticalHierarchy.Graph
import Silmaril.Logic.Arithmetic.Hierarchy.Thms

@[expose] public section

namespace Silmaril.Logic.AnalyticalHierarchy

open Arithmetic (Assignment Formula Term)
open Arithmetic.Hierarchy (BoundedFormula Quantifier)

variable {n m s t u level higher : ℕ} {q r : Quantifier}
variable {P Q : Assignment n → SetAssignment s → Prop}

/-- A block can be split into successive blocks of the same quantifier. -/
theorem SetBlock.holds_append {k l : ℕ} (q : Quantifier) (P : SetAssignment (k + l) → Prop) :
    SetBlock.holds q P ↔
    SetBlock.holds q (fun a : SetAssignment k =>
      SetBlock.holds q (fun b : SetAssignment l => P (a.append b))) :=
  Proofs.Logic.AnalyticalHierarchy.holds_append q P

theorem Matrix.realize_rename (p : Matrix n s) (ρ : Fin n → Fin m) (σ : Fin s → Fin t)
    (e : Assignment m) (a : SetAssignment t) :
    (p.rename ρ σ).Realize e a ↔ p.Realize (e ∘ ρ) (a ∘ σ) :=
  Proofs.Logic.AnalyticalHierarchy.matrix_realize_rename p ρ σ e a

theorem Matrix.realize_ofArithmetic (p : Formula n) (e : Assignment n) (a : SetAssignment s) :
    (Matrix.ofArithmetic p).Realize e a ↔ p.eval e :=
  Proofs.Logic.AnalyticalHierarchy.matrix_realize_ofArithmetic p e a

theorem Matrix.realize_ofBounded (p : BoundedFormula n) (e : Assignment n) (a : SetAssignment s) :
    (Matrix.ofBounded p).Realize e a ↔ p.Realize e :=
  (Matrix.realize_ofArithmetic p.toFormula e a).trans (p.eval_toFormula e)

theorem Prenex.realize_ofArithmetic (p : Formula n) (e : Assignment n) (a : SetAssignment s) :
    (Prenex.ofArithmetic (q := q) p).Realize e a ↔ p.eval e :=
  Matrix.realize_ofArithmetic p e a

theorem Prenex.realize_ofArithmeticPrenex (p : Arithmetic.Hierarchy.Prenex r level n)
    (e : Assignment n) (a : SetAssignment s) :
    (Prenex.ofArithmeticPrenex (q := q) p).Realize e a ↔ p.Realize e :=
  (Prenex.realize_ofArithmetic (q := q) p.toFormula e a).trans (p.eval_toFormula e)

theorem Prenex.realize_toMatrix (p : Prenex q 0 n s) (e : Assignment n) (a : SetAssignment s) :
    p.toMatrix.Realize e a ↔ p.Realize e a := by
  cases p
  rfl

theorem Prenex.realize_rename (p : Prenex q level n s) (ρ : Fin n → Fin m) (σ : Fin s → Fin t)
    (e : Assignment m) (a : SetAssignment t) :
    (p.rename ρ σ).Realize e a ↔ p.Realize (e ∘ ρ) (a ∘ σ) :=
  Proofs.Logic.AnalyticalHierarchy.prenex_realize_rename p ρ σ e a

theorem Prenex.realize_dual (p : Prenex q level n s) (e : Assignment n) (a : SetAssignment s) :
    p.dual.Realize e a ↔ ¬ p.Realize e a :=
  Proofs.Logic.AnalyticalHierarchy.prenex_realize_dual p e a

theorem Prenex.realize_pad (p : Prenex q level n s) (e : Assignment n) (a : SetAssignment s) :
    p.pad.Realize e a ↔ p.Realize e a :=
  Proofs.Logic.AnalyticalHierarchy.prenex_realize_pad p e a

theorem Prenex.realize_padDual (p : Prenex q level n s) (e : Assignment n) (a : SetAssignment s) :
    p.padDual.Realize e a ↔ p.Realize e a :=
  Proofs.Logic.AnalyticalHierarchy.prenex_realize_padDual p e a

theorem Prenex.realize_combineAlong (c : Connective) (l : Fin s → Fin u) (r : Fin t → Fin u)
    (p : Prenex q level n s) (v : Prenex q level n t) (e : Assignment n) (a : SetAssignment u) :
    (Prenex.combineAlong c l r p v).Realize e a ↔ c.Holds (p.Realize e (a ∘ l))
      (v.Realize e (a ∘ r)) :=
  Proofs.Logic.AnalyticalHierarchy.prenex_realize_combineAlong c l r p v e a

theorem Prenex.realize_combine (c : Connective) (p v : Prenex q level n s)
    (e : Assignment n) (a : SetAssignment s) :
    (p.combine c v).Realize e a ↔ c.Holds (p.Realize e a) (v.Realize e a) := by
  simpa only [combine, Function.comp_id] using Prenex.realize_combineAlong c id id p v e a

theorem Prenex.saturated (p : Prenex q level n s) : IsSemanticallyPrenex q level p.Realize :=
  ⟨p, fun _ _ => Iff.rfl⟩

theorem isSemanticallyPrenex_zero_iff :
    IsSemanticallyPrenex q 0 P ↔ ∃ p : Matrix n s, ∀ e a, P e a ↔ p.Realize e a :=
  ⟨fun ⟨p, hp⟩ => ⟨p.toMatrix, fun e a => (hp e a).trans (p.realize_toMatrix e a).symm⟩,
    fun ⟨p, hp⟩ => ⟨.matrix p, hp⟩⟩

theorem IsSemanticallyPrenex.congr (h : IsSemanticallyPrenex q level P)
    (hPQ : ∀ e a, P e a ↔ Q e a) : IsSemanticallyPrenex q level Q :=
  let ⟨p, hp⟩ := h
  ⟨p, fun e a => (hPQ e a).symm.trans (hp e a)⟩

theorem IsSemanticallyPrenex.rename (h : IsSemanticallyPrenex q level P)
    (ρ : Fin n → Fin m) (σ : Fin s → Fin t) :
    IsSemanticallyPrenex q level (fun e a => P (e ∘ ρ) (a ∘ σ)) :=
  let ⟨p, hp⟩ := h
  ⟨p.rename ρ σ, fun e a => (hp _ _).trans (p.realize_rename ρ σ e a).symm⟩

theorem IsSemanticallyPrenex.pad (h : IsSemanticallyPrenex q level P) :
    IsSemanticallyPrenex q (level + 1) P :=
  let ⟨p, hp⟩ := h
  ⟨p.pad, fun e a => (hp e a).trans (p.realize_pad e a).symm⟩

theorem IsSemanticallyPrenex.mono (h : IsSemanticallyPrenex q level P) (hle : level ≤ higher) :
    IsSemanticallyPrenex q higher P := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.pad

theorem IsSemanticallyPrenex.padDual (h : IsSemanticallyPrenex q level P) :
    IsSemanticallyPrenex q.dual (level + 1) P :=
  let ⟨p, hp⟩ := h
  ⟨p.padDual, fun e a => (hp e a).trans (p.realize_padDual e a).symm⟩

theorem IsSemanticallyPrenex.neg (h : IsSemanticallyPrenex q level P) :
    IsSemanticallyPrenex q.dual level (fun e a => ¬ P e a) :=
  let ⟨p, hp⟩ := h
  ⟨p.dual, fun e a => (not_congr (hp e a)).trans (p.realize_dual e a).symm⟩

theorem IsSemanticallyPrenex.conj (hP : IsSemanticallyPrenex q level P)
    (hQ : IsSemanticallyPrenex q level Q) :
    IsSemanticallyPrenex q level (fun e a => P e a ∧ Q e a) :=
  let ⟨p, hp⟩ := hP
  let ⟨v, hv⟩ := hQ
  ⟨p.combine .conj v, fun e a => (and_congr (hp e a) (hv e a)).trans
    (p.realize_combine .conj v e a).symm⟩

theorem IsSemanticallyPrenex.disj (hP : IsSemanticallyPrenex q level P)
    (hQ : IsSemanticallyPrenex q level Q) :
    IsSemanticallyPrenex q level (fun e a => P e a ∨ Q e a) :=
  let ⟨p, hp⟩ := hP
  let ⟨v, hv⟩ := hQ
  ⟨p.combine .disj v, fun e a => (or_congr (hp e a) (hv e a)).trans
    (p.realize_combine .disj v e a).symm⟩

theorem arithmetic_isLightface (p : Formula n) : IsLightface q 0 p.eval :=
  ⟨Prenex.ofArithmetic p, fun e a => (Prenex.realize_ofArithmetic (q := q) p e a).symm⟩

theorem arithmeticPrenex_isLightface (p : Arithmetic.Hierarchy.Prenex r level n) :
    IsLightface q 0 p.Realize :=
  ⟨Prenex.ofArithmeticPrenex p, fun e a => (Prenex.realize_ofArithmeticPrenex (q := q) p e a).symm⟩

namespace Graph

theorem pair_eq_iff {x y u v : ℕ} : pair x y = pair u v ↔ x = u ∧ y = v :=
  ⟨Proofs.Logic.AnalyticalHierarchy.Graph.pair_eq, fun ⟨rfl, rfl⟩ => rfl⟩

theorem realize_atom (i : Fin s) (x y : Term n) (e : Assignment n) (a : SetAssignment s) :
    (atom i x y).Realize e a ↔ pair (x.eval e) (y.eval e) ∈ a i :=
  Iff.rfl

theorem mem_encode (f : ℕ → ℕ) (x y : ℕ) : pair x y ∈ encode f ↔ f x = y :=
  Proofs.Logic.AnalyticalHierarchy.Graph.mem_encode f x y

theorem encode_injective : Function.Injective encode := by
  intro f g h
  funext x
  exact (mem_encode f x (g x)).mp (h.symm ▸ (mem_encode g x (g x)).mpr rfl)

theorem isGraph_encode (f : ℕ → ℕ) : IsGraph (encode f) :=
  Proofs.Logic.AnalyticalHierarchy.Graph.isGraph_encode f

theorem isGraph_iff (G : Set ℕ) : IsGraph G ↔ ∃ f, encode f = G :=
  Proofs.Logic.AnalyticalHierarchy.Graph.isGraph_iff G

theorem realize_guard (i : Fin s) (e : Assignment n) (a : SetAssignment s) :
    (guard i).Realize e a ↔ IsGraph (a i) :=
  Iff.rfl

/-- Existential quantification over total functions is existential set quantification
guarded by `IsGraph`, with the predicate applied to the encoded graph. -/
theorem exists_encode (P : Set ℕ → Prop) :
    (∃ f, P (encode f)) ↔ ∃ G, IsGraph G ∧ P G :=
  ⟨fun ⟨f, hf⟩ => ⟨encode f, isGraph_encode f, hf⟩, fun ⟨G, hg, hp⟩ =>
    let ⟨f, h⟩ := (isGraph_iff G).mp hg
    ⟨f, h.symm ▸ hp⟩⟩

/-- Universal quantification over total functions is universal set quantification
restricted to sets satisfying `IsGraph`. -/
theorem forall_encode (P : Set ℕ → Prop) :
    (∀ f, P (encode f)) ↔ ∀ G, IsGraph G → P G :=
  ⟨fun h G hg =>
    let ⟨f, hf⟩ := (isGraph_iff G).mp hg
    hf ▸ h f, fun h f => h _ (isGraph_encode f)⟩

end Graph

end Silmaril.Logic.AnalyticalHierarchy
