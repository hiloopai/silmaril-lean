module

public import Silmaril.SSA.RestrictiveExits.Total.Defs
public import Silmaril.Proofs.SSA.RestrictiveExits.Total.Exceptions

/-! Any determinate ghost family names at most one resource for each
environment. The value contexts are all countable. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Total.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open _root_.SSA.TotalTest
open _root_.SSA.RestrictiveTest (Peak Oracle NoFormula)
open scoped ProdAlg Witness _root_.SSA.Conservativity.Uniformity
open Witness (sig Action)

instance : Peak ℕ State where
  full := .peak
  covers
    | .empty => ⟨.peak, .inr (.inl ⟨rfl, rfl⟩)⟩
    | .atom i => ⟨.atom i, .inr (.inr ⟨i, rfl, rfl, rfl⟩)⟩
    | .peak => ⟨.empty, .inl ⟨rfl, rfl⟩⟩
  maximal h := by
    rcases h with ⟨h, _⟩|⟨h, _⟩|⟨_, _, h, _⟩
    · exact h
    · cases h
    · cases h

def zone (i : Set ℕ) : Zone ℕ State where
  ok u := u = .empty ∨ u = .atom i
  down := by
    rintro _ _ _ (⟨rfl, _⟩|⟨_, rfl⟩|⟨_, _, _, rfl⟩) h
    · exact .inl rfl
    · exact h
    · rcases h with h|h <;> cases h

theorem no_formula : NoFormula outer := by
  intro Γ P γ
  let q : FmlIn Witness.outer Γ := ⟨P.at, P.at_smul, P.lv, P.lvl_at⟩
  exact (Witness.no_family γ).false q

def o : Oracle model := ⟨fun _ => .inr (), fun _ => .inl (), fun f => decide (f = .read)⟩

theorem ok : Admissible o specs := by
  constructor
  · intro f a g q b h; cases f <;> trivial
  · intro f a g q b h hf
    cases f with
    | schedule => cases hf
    | read =>
      obtain ⟨i, rfl⟩ := h
      exact ⟨(fun e => by cases e), trivial⟩

private theorem count_ty (A : sig.Ty) : Countable (model.ty A) := by
  induction A with
  | base b => cases b <;> infer_instance
  | unit | zero => infer_instance
  | prod _ _ _ _ | sum _ _ _ _ => infer_instance

private theorem count_env (Γ : Ctx sig) : Countable (model.env Γ) := by
  induction Γ with
  | nil => infer_instance
  | cons A Γ ih =>
    have := count_ty A
    infer_instance

private theorem avoid {Γ : Ctx sig} {A : sig.Ty} (P : Assn model (A :: Γ)) :
    Many (fun i => (∀ γ, (P.fam γ).Determinate) →
      ∀ γ a u, u ∈ P.sat (γ,a) → (zone i).ok u → u = emp) := by
  classical
  let key (γ : model.env Γ) : Set ℕ :=
    if h : ∃ i a, State.atom i ∈ P.sat (γ,a) then h.choose else ∅
  have := count_env Γ
  refine .intro (Set.range key) (Set.countable_range key) ?_
  rintro i hi det γ a u hu (e|rfl)
  · exact e
  have h : ∃ j b, State.atom j ∈ P.sat (γ,b) := ⟨i, a, hu⟩
  obtain ⟨b, hb⟩ := h.choose_spec
  have self (x : Set ℕ) : Join (.atom x) (.atom x) State.peak := .inr (.inr ⟨x, rfl, rfl, rfl⟩)
  have eq := State.atom.inj (det γ (self _) (self _) hb hu).2
  exact (hi ⟨γ, (dite_eq_left h).trans eq⟩).elim

theorem guards {T : ThrModel model} {E : CEffAlg T} (j : CJudg T E) :
    Many (fun i => Guard (zone i) j) := by
  cases j with
  | reg _ _ r _ _ => cases r <;> first | exact .all (fun _ => trivial) | exact avoid _
  | _ => exact .all (fun _ => trivial)

end Silmaril.SSA.RestrictiveExits.Total.Proofs
