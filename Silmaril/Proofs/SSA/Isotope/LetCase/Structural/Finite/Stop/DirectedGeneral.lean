module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.DirectedConservative
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Exchange

/-! # Proofs: directed readback at every bound context

#6781's reduction to atomic contexts, for refinement over `lo ⊑ hi`:
- a non-atom slot is exchanged to the newest position. This is a typed bound
  renaming. It is stable for the directed theory, and directed runs read the
  environment back along it, so operands and replies keep their exact labels;
- the slot is then split by its outer shapes, with refinement shape
  extensionality. Each shape's opening runs the body at the shape's value
  (`drun_open_pull`), which covers empty, unit, sum and product slots;
- the count of non-atom slots decreases, until the atomic readback applies.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open LocallyNameless (AbortEquiv Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Ordered.Directed (DirSig dirModel dirTheory)
open CategoryTheory
open LetIter.Semantics.Categorical
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open LetIter.Semantics.Categorical.Ordered.TraceModel
open scoped LetSeq.StraightLine.Structural

set_option backward.isDefEq.respectTransparency false

variable {α Ψ : Type} [HasTy Ψ (Ty α)] {S T : Ty α}

local notation "Σ'" => DirSig Ψ S T
local notation "Q" => Ordered.caseTheory (dirTheory (Ψ := Ψ) (S := S) (T := T))

theorem drun_rename_pull {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    {t : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ β t A)
    (ren : BoundCtx.Renaming β δ) (tgt : BoundEnv (Val α) δ) :
    drun (d.rename ren) tgt = drun d (pullEnv ren tgt) :=
  drun_rename d ren _ tgt (fun _ => (cast_heq _ _).symm)

/-- Running a shape's opening at any environment runs the body at the
environment read back through the shape, extended by the shape's value. -/
theorem drun_open_pull {n : Nat} {Δ : BoundCtx (Ty α) n} {R D : Ty α} (s : Shape R)
    {body : Tm Empty Σ' (n + 1)} (dk : Derivation Σ' Γ₀ (Δ.snoc R) body D)
    (dopen : Derivation Σ' Γ₀ (s.extend Δ).2 (s.open Δ body) D)
    (ρ : BoundEnv (Val α) (s.extend Δ).2) :
    drun dopen ρ = drun dk (pullEnv ((s.weaken Δ).up R) (ρ.snoc ((s.symbol Δ).eval ρ))) := by
  have inst : Tm.instantiate (body.rename ((s.weaken Δ).up R).toFun) (s.symbol Δ).term =
      s.open Δ body := by
    rw [Tm.instantiate, Tm.bsubst_rename]
    exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) body
  have beta := Equiv.letBeta (pureEff := false) (s.symbol Δ).pure (symbol_typed (s.symbol Δ))
    (dk.toHasType.rename ((s.weaken Δ).up R))
  rw [inst] at beta
  rw [drun_of_abortEquiv dopen (.let₁ (s.symbol Δ).derivation (dk.rename ((s.weaken Δ).up R)))
    (Refinement.equiv beta.symm)]
  change (drun (s.symbol Δ).derivation ρ >>= fun y =>
    drun (dk.rename ((s.weaken Δ).up R)) (ρ.snoc y)) = _
  rw [symbol_drun, pure_bind]
  exact drun_rename_pull dk _ _

/-- Refinement is reflected along the exchange of a slot to the newest position. -/
private theorem unexchange_le {n : Nat} {Γ : BoundCtx (Ty α) (n + 1)} (k : Fin (n + 1))
    {t u : Tm Empty Σ' (n + 1)} {A : Ty α}
    (h : Refinement false Γ₀ Q ((removeSlot Γ k).snoc (Γ.get k))
      (t.rename (exchange Γ k).toFun) (u.rename (exchange Γ k).toFun) A) :
    Refinement false Γ₀ Q Γ t u A := by
  have back := refine_rename dir_renameStable h (exchangeInv Γ k)
  have id_t : (t.rename (exchange Γ k).toFun).rename (exchangeInv Γ k).toFun = t := by
    rw [Tm.rename_comp]
    exact (Tm.rename_congr (fun i => exchange_back_to Γ k i) t).trans (Tm.rename_id t)
  have id_u : (u.rename (exchange Γ k).toFun).rename (exchangeInv Γ k).toFun = u := by
    rw [Tm.rename_comp]
    exact (Tm.rename_congr (fun i => exchange_back_to Γ k i) u).trans (Tm.rename_id u)
  rwa [id_t, id_u] at back

private theorem reflect_le_count : ∀ (c : Nat) {n : Nat} {Γ : BoundCtx (Ty α) n}, nonAtoms Γ = c →
    ∀ {t u : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A),
      (∀ ρ : BoundEnv (Val α) Γ, Tagged.outcomes (drun d ρ) ⊆ Tagged.outcomes (drun e ρ)) →
        Refinement false Γ₀ Q Γ t u A := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro n Γ hc t u A d e le
    by_cases zero : c = 0
    · exact refine_atomic (atomic_of_nonAtoms (hc.trans zero)) d e (le _)
    · cases Γ with
      | nil => simp [nonAtoms] at hc; omega
      | @snoc m β B =>
        obtain ⟨k, hk⟩ := exists_nonAtom (β.snoc B) (by omega)
        have fewer := nonAtoms_removeSlot (β.snoc B) k hk
        apply unexchange_le k
        apply refine_shape_ext dir_renameStable _ (d.rename (exchange _ k)).toHasType
          (e.rename (exchange _ k)).toHasType
        intro s
        obtain ⟨dopen⟩ := Derivation.ofHasType (s.open_typed (d.rename (exchange _ k)).toHasType)
        obtain ⟨eopen⟩ := Derivation.ofHasType (s.open_typed (e.rename (exchange _ k)).toHasType)
        refine ih (nonAtoms (s.extend (removeSlot (β.snoc B) k)).2) ?_ rfl dopen eopen ?_
        · rw [nonAtoms_extend]
          omega
        · intro ρ
          rw [drun_open_pull s _ dopen, drun_open_pull s _ eopen, drun_rename_pull,
            drun_rename_pull]
          exact le _

/-- **Directed readback at every bound context**: inclusion of directed runs at
every environment reflects into refinement over `lo ⊑ hi`. -/
theorem refine_general {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A)
    (le : ∀ ρ : BoundEnv (Val α) Γ, Tagged.outcomes (drun d ρ) ⊆ Tagged.outcomes (drun e ρ)) :
    Refinement false Γ₀ Q Γ t u A :=
  reflect_le_count _ rfl d e le

local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (Obs α (DirSig Ψ S T)))
local notation "MT" => ofTypeModel (Val α)

/-- Ordered strong Elgot validity includes directed runs at every environment. -/
theorem drun_le_of_valid {n : Nat} {β : BoundCtx (Ty α) n}
    {t u : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ β t A) (e : Derivation Σ' Γ₀ β u A)
    (hv : OrderedLocallySmallValidity false (Ordered.embedTheory (dirTheory (Ψ := Ψ) (S := S) (T := T)))
      (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e))
    (ρ : BoundEnv (Val α) β) : Tagged.outcomes (drun d ρ) ⊆ Tagged.outcomes (drun e ρ) := by
  classical
  let _ := ofInstructionModel (Val α) (dirModel (Ψ := Ψ) (S := S) (T := T))
  have hle := hv JT MT (fun X Y => traceHomPreorder X Y) traceLaws
    (typingCoherent_ofType (ν := Empty) (fun _ : α => Nat) dirModel) (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ hf => absurd (show (true : Bool) = false from hf) (by decide)) Ordered.Directed.dir_sound
  obtain ⟨packed, hpacked⟩ := boundEnv_surjective' β ρ
  have hin := hle (PUnit.unit, packed)
  rw [arrow_apply d packed, arrow_apply e packed, hpacked] at hin
  exact hin

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
