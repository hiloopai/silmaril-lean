module

public import Silmaril.Logic.AnalyticalHierarchy.Defs

public section

namespace Silmaril.Proofs.Logic.AnalyticalHierarchy

open Silmaril.Logic.AnalyticalHierarchy
open Silmaril.Logic.Arithmetic (Assignment Formula extend)
open Silmaril.Logic.Arithmetic.Hierarchy (Quantifier)

variable {n m s t : ℕ} {q : Quantifier} {level : ℕ}

private theorem extend_rename (e : Assignment m) (ρ : Fin n → Fin m) (x : ℕ) :
    extend e x ∘ Formula.liftRename ρ = extend (e ∘ ρ) x := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem matrix_realize_rename (p : Matrix n s) (ρ : Fin n → Fin m) (σ : Fin s → Fin t)
    (e : Assignment m) (a : SetAssignment t) :
    (p.rename ρ σ).Realize e a ↔ p.Realize (e ∘ ρ) (a ∘ σ) := by
  induction p generalizing m with
  | bot => rfl
  | equal u v => simp [Matrix.rename, Matrix.Realize]
  | member u i => simp [Matrix.rename, Matrix.Realize]
  | imp p r ihp ihr => simp [Matrix.rename, Matrix.Realize, ihp, ihr]
  | conj p r ihp ihr => simp [Matrix.rename, Matrix.Realize, ihp, ihr]
  | disj p r ihp ihr => simp [Matrix.rename, Matrix.Realize, ihp, ihr]
  | all p ih => simp [Matrix.rename, Matrix.Realize, ih, extend_rename]
  | ex p ih => simp [Matrix.rename, Matrix.Realize, ih, extend_rename]

theorem matrix_realize_ofArithmetic (p : Formula n) (e : Assignment n) (a : SetAssignment s) :
    (Matrix.ofArithmetic p).Realize e a ↔ p.eval e := by
  induction p with
  | bot | equal => rfl
  | imp p r ihp ihr | conj p r ihp ihr | disj p r ihp ihr =>
    simp [Matrix.ofArithmetic, Matrix.Realize, Formula.eval, ihp, ihr]
  | all p ih | ex p ih => simp [Matrix.ofArithmetic, Matrix.Realize, Formula.eval, ih]

private theorem append_renameSlots {k l : ℕ} (a : SetAssignment t) (b : SetAssignment l)
    (σ : Fin s → Fin t) (τ : Fin k → Fin l) :
    a.append b ∘ SetBlock.renameSlots σ τ = SetAssignment.append (a ∘ σ) (b ∘ τ) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [Function.comp_def, SetAssignment.append, SetBlock.renameSlots]

private theorem append_castAdd {k : ℕ} (a : SetAssignment s) (b : SetAssignment k) :
    a.append b ∘ Fin.castAdd k = a := by
  funext i
  simp [SetAssignment.append]

private theorem append_natAdd {k : ℕ} (a : SetAssignment s) (b : SetAssignment k) :
    a.append b ∘ Fin.natAdd s = b := by
  funext i
  simp [SetAssignment.append]

private theorem append_restrict {k l : ℕ} (b : SetAssignment (k + l)) :
    SetAssignment.append (b ∘ Fin.castAdd l) (b ∘ Fin.natAdd k) = b := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [SetAssignment.append]

theorem holds_append {k l : ℕ} (q : Quantifier) (P : SetAssignment (k + l) → Prop) :
    SetBlock.holds q P ↔
    SetBlock.holds q (fun a : SetAssignment k =>
      SetBlock.holds q (fun b : SetAssignment l => P (a.append b))) := by
  cases q with
  | ex =>
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨b ∘ Fin.castAdd l, b ∘ Fin.natAdd k, by simpa only [append_restrict] using hb⟩
    · rintro ⟨a, b, h⟩
      exact ⟨a.append b, h⟩
  | all =>
    refine ⟨fun h a b => h (a.append b), fun h b => ?_⟩
    simpa only [append_restrict] using h (b ∘ Fin.castAdd l) (b ∘ Fin.natAdd k)

private theorem holds_congr {k : ℕ} (q : Quantifier) {P Q : SetAssignment k → Prop}
    (h : ∀ b, P b ↔ Q b) : SetBlock.holds q P ↔ SetBlock.holds q Q := by
  cases q with
  | ex => exact exists_congr h
  | all => exact forall_congr' h

private theorem holds_const (q : Quantifier) (k : ℕ) (P : Prop) :
    SetBlock.holds q (fun _ : SetAssignment k => P) ↔ P := by
  let empty : SetAssignment k := fun _ => ∅
  cases q with
  | ex => exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨empty, h⟩⟩
  | all => exact ⟨fun h => h empty, fun h _ => h⟩

private theorem holds_dual {k : ℕ} (q : Quantifier) (P : SetAssignment k → Prop) :
    SetBlock.holds q.dual (fun b => ¬ P b) ↔ ¬ SetBlock.holds q P := by
  cases q with
  | ex => exact not_exists.symm
  | all => exact Classical.not_forall.symm

theorem prenex_realize_rename (p : Prenex q level n s) (ρ : Fin n → Fin m) (σ : Fin s → Fin t)
    (e : Assignment m) (a : SetAssignment t) :
    (p.rename ρ σ).Realize e a ↔ p.Realize (e ∘ ρ) (a ∘ σ) := by
  induction p generalizing t with
  | matrix p => exact matrix_realize_rename p ρ σ e a
  | block k p ih =>
    apply holds_congr
    intro b
    simp only [ih, append_renameSlots, Function.comp_id]

theorem prenex_realize_dual (p : Prenex q level n s) (e : Assignment n) (a : SetAssignment s) :
    p.dual.Realize e a ↔ ¬ p.Realize e a := by
  induction p with
  | matrix p => rfl
  | block k p ih =>
    exact (holds_congr _ (fun b => ih e (a.append b))).trans (holds_dual _ _)

theorem prenex_realize_pad (p : Prenex q level n s) (e : Assignment n) (a : SetAssignment s) :
    p.pad.Realize e a ↔ p.Realize e a := by
  induction p with
  | matrix p =>
    refine (holds_congr _ (fun b => ?_)).trans (holds_const _ 1 _)
    simpa only [Prenex.Realize, Function.comp_id, append_castAdd] using
      matrix_realize_rename p id (Fin.castAdd 1) e (a.append b)
  | block k p ih => exact holds_congr _ (fun b => ih e (a.append b))

theorem prenex_realize_padDual (p : Prenex q level n s) (e : Assignment n) (a : SetAssignment s) :
    p.padDual.Realize e a ↔ p.Realize e a := by
  have h (b : SetAssignment 1) :
      (p.rename id (Fin.castAdd 1)).Realize e (a.append b) ↔ p.Realize e a := by
    simpa only [Function.comp_id, append_castAdd] using
      prenex_realize_rename p id (Fin.castAdd 1) e (a.append b)
  cases q <;> exact (holds_congr _ h).trans (holds_const _ 1 _)

private theorem holds_combine {k l : ℕ} (q : Quantifier) (c : Connective)
    (P : SetAssignment k → Prop) (Q : SetAssignment l → Prop) :
    SetBlock.holds q (fun b : SetAssignment (k + l) =>
      c.Holds (P (b ∘ Fin.castAdd l)) (Q (b ∘ Fin.natAdd k))) ↔
      c.Holds (SetBlock.holds q P) (SetBlock.holds q Q) := by
  let emptyLeft : SetAssignment k := fun _ => ∅
  let emptyRight : SetAssignment l := fun _ => ∅
  cases q <;> cases c <;> simp only [SetBlock.holds, Connective.Holds]
  · constructor
    · rintro ⟨b, hp, hq⟩
      exact ⟨⟨_, hp⟩, ⟨_, hq⟩⟩
    · rintro ⟨⟨x, hp⟩, ⟨y, hq⟩⟩
      exact ⟨x.append y, by simpa only [append_castAdd, append_natAdd] using And.intro hp hq⟩
  · constructor
    · rintro ⟨b, hp | hq⟩
      · exact Or.inl ⟨_, hp⟩
      · exact Or.inr ⟨_, hq⟩
    · rintro (⟨x, hp⟩ | ⟨y, hq⟩)
      · exact ⟨x.append emptyRight, Or.inl (by simpa only [append_castAdd] using hp)⟩
      · exact ⟨emptyLeft.append y, Or.inr (by simpa only [append_natAdd] using hq)⟩
  · constructor
    · intro h
      exact ⟨fun x => by simpa only [append_castAdd] using (h (x.append emptyRight)).1,
        fun y => by simpa only [append_natAdd] using (h (emptyLeft.append y)).2⟩
    · exact fun ⟨hp, hq⟩ b => ⟨hp _, hq _⟩
  · classical
    constructor
    · intro h
      by_cases hp : ∀ x, P x
      · exact Or.inl hp
      · obtain ⟨x, hx⟩ := Classical.not_forall.mp hp
        exact Or.inr (fun y => (by simpa only [append_castAdd, append_natAdd] using h (x.append y) :
          P x ∨ Q y).resolve_left hx)
    · exact fun h _ => h.imp (fun hp => hp _) (fun hq => hq _)

theorem prenex_realize_combineAlong {u : ℕ} (c : Connective) (l : Fin s → Fin u)
    (r : Fin t → Fin u) (p : Prenex q level n s) (v : Prenex q level n t)
    (e : Assignment n) (a : SetAssignment u) :
    (Prenex.combineAlong c l r p v).Realize e a ↔ c.Holds (p.Realize e (a ∘ l))
      (v.Realize e (a ∘ r)) := by
  induction p generalizing t u with
  | matrix p =>
    cases v with
    | matrix v =>
      cases c <;> simp [Prenex.combineAlong, Prenex.Realize, Connective.onMatrix,
        Connective.Holds, Matrix.Realize, matrix_realize_rename]
  | block k p ih =>
    cases v with
    | block j v =>
      simp only [Prenex.combineAlong, Prenex.Realize]
      refine (holds_congr _ (fun b => ?_)).trans (holds_combine (k := k + 1) (l := j + 1) _ c _ _)
      rw [ih, append_renameSlots, append_renameSlots]

end Silmaril.Proofs.Logic.AnalyticalHierarchy
