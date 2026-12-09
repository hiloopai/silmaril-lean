module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Prune.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Prune.Pipeline.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Delete.Example.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Spin.Example.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Spin.Example

/-! # Proofs: state expansion, classification, pruning and the converse -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.PruneExample

open ForwardExample (QOp exitD)
open ExpandExample (escG escR escW escNorm expR normW normSilent norm_fwd' norm_order')

theorem prune_erase_congr {n exits : Nat} {G₁ G₂ : FiniteCFG QOp n exits 0} (e : G₁ = G₂) (keep : Fin n → Bool)
    (h₁ : ∀ t ∈ targets G₁.entry, keep t = true)
    (h₂ : ∀ k, ∀ t ∈ targets (G₁.block (keptEmb keep k)), keep t = true) :
    (G₁.prune keep h₁ h₂).erase = (G₂.prune keep (e ▸ h₁) (e ▸ h₂)).erase := by
  subst e
  rfl

theorem norm_spin : ∀ c, diverges escNorm normSilent c = true → diverges escNorm normSilent 2 = true :=
  fun _ _ => rfl

theorem norm_pruned_erase :
    (escNorm.pruned normSilent 2 norm_fwd' norm_spin).erase = escP.erase := by
  unfold FiniteCFG.pruned
  rw [prune_erase_congr (G₂ := (escNorm.inlineRowsAll [1]).collapseSelf (diverges escNorm normSilent) 2)
    (by rw [FiniteCFG.classified, FiniteCFG.deleted, norm_order'])]
  generalize_proofs h₁ h₂
  show Region.cfg _ 2 _ = Region.cfg _ 2 _
  congr 1
  funext k
  fin_cases k <;> rfl

theorem normX_fwd : SilentFwd escNormX expR normSilent where
  unit _ _ := rfl
  fwd s hs := by
    fin_cases s
    · cases hs
    · exact ⟨4, .unit, rfl, rfl⟩
    · exact ⟨3, .unit, rfl, rfl⟩

theorem normX_no_div (c : Fin 3) : diverges escNormX normSilent c = false := by
  fin_cases c <;> rfl

theorem normX_spin : ∀ c, diverges escNormX normSilent c = true → diverges escNormX normSilent 1 = true :=
  fun c h => by rw [normX_no_div c] at h; cases h

theorem normX_order : deletionOrder escNormX normSilent = [1, 2] := by
  have h : (List.finRange 3).filter (terminates escNormX normSilent) = [1, 2] := by decide
  rw [deletionOrder, h]
  exact List.mergeSort_of_pairwise (by decide)

theorem normX_pruned_erase :
    (escNormX.pruned normSilent 1 normX_fwd normX_spin).erase = escPX.erase := by
  unfold FiniteCFG.pruned
  rw [prune_erase_congr (G₂ := (escNormX.inlineRowsAll [1, 2]).collapseSelf (diverges escNormX normSilent) 1)
    (by rw [FiniteCFG.classified, FiniteCFG.deleted, normX_order])]
  generalize_proofs h₁ h₂
  show Region.cfg _ 1 _ = Region.cfg _ 1 _
  congr 1
  funext k
  fin_cases k
  rfl

theorem norm_rows : ∀ j, normSilent j = false → oneRequestBlock (escNorm.block j) = true := by
  intro j hj
  fin_cases j
  · rfl
  · cases hj
  · cases hj

theorem normX_rows : ∀ j, normSilent j = false → oneRequestBlock (escNormX.block j) = true := by
  intro j hj
  fin_cases j
  · rfl
  · cases hj
  · cases hj

open SpinExample (q_visible q_total argL)
open SSA.FiniteSum (append)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs CCall CEvent Choice ChoiceTotal choiceModel mrun pending)
open LambdaSSA.Region (packedExitType)

theorem mrun_castLTm' (M : Isotope.Semantics.InstructionModel (CVal Unit QOp) QOp (CObs Unit QOp)) {m : Nat}
    {β : BoundCtx (Ty Unit) m} {t t' : LetCase.LocallyNameless.Tm Empty QOp m} {A : Ty Unit} (e : t = t')
    (d : LetCase.LocallyNameless.Derivation QOp (Ctx.nil : Ctx Empty (Ty Unit)) β t A) (ρ) :
    mrun M (castLTm e d) ρ = mrun M d ρ := by
  subst e
  rfl

/-- A unit jump to a row runs purely to a next state. -/
theorem mrun_unitJump_local {n m : Nat} {γ : BoundCtx (Ty Unit) m} (R : Fin n → Ty Unit) (t : Fin (n + 2))
    (h : append R exitD t = (.unit : Ty Unit)) (ht : t.val < n)
    (M : Isotope.Semantics.InstructionModel (CVal Unit QOp) QOp (CObs Unit QOp))
    (ρ : Isotope.Semantics.BoundEnv (CVal Unit QOp) γ) :
    ∃ s, mrun M (ClassifyExample.unitJump (γ := γ) R t h).letD ρ = pure (Sum.inr s) := by
  simp only [ClassifyExample.unitJump, Body.letD, ht, ↓reduceDIte, mrun_castLTm']
  obtain ⟨A, hA, v, hv⟩ := mrun_injL_opFree (a := .unit) rfl ρ (List.ofFn R) t.val
    (injLD t.val (append_local t ht) (castLD h.symm .unit))
  refine ⟨packV t.val hA v, ?_⟩
  have e := hv M
  simp only [mrun] at e ⊢
  simp only [LetCase.LocallyNameless.Derivation.denote]
  rw [e, pure_bind]
  rfl

/-- A unit jump to an ordered exit runs purely to an exit value. -/
theorem mrun_unitJump_exit {n m : Nat} {γ : BoundCtx (Ty Unit) m} (R : Fin n → Ty Unit) (t : Fin (n + 2))
    (h : append R exitD t = (.unit : Ty Unit)) (ht : ¬ t.val < n)
    (M : Isotope.Semantics.InstructionModel (CVal Unit QOp) QOp (CObs Unit QOp))
    (ρ : Isotope.Semantics.BoundEnv (CVal Unit QOp) γ) :
    ∃ (A : Ty Unit) (hA : At (List.ofFn exitD) (t.val - n) A) (v : CVal Unit QOp A),
      mrun M (ClassifyExample.unitJump (γ := γ) R t h).letD ρ = pure (Sum.inl (packV (t.val - n) hA v)) := by
  simp only [ClassifyExample.unitJump, Body.letD, ht, ↓reduceDIte, mrun_castLTm']
  obtain ⟨A, hA, v, hv⟩ := mrun_injL_opFree (a := .unit) rfl ρ (List.ofFn exitD) (t.val - n)
    (injLD (t.val - n) (append_exit t ht) (castLD h.symm .unit))
  refine ⟨A, hA, v, ?_⟩
  have e := hv M
  simp only [mrun] at e ⊢
  simp only [LetCase.LocallyNameless.Derivation.denote]
  rw [e, pure_bind]
  rfl

theorem p0_no_exit (ch : Choice Unit QOp) (b : CVal Unit QOp (packedExitType (List.ofFn exitD))) :
    ((Except.ok (Sum.inl b : CVal Unit QOp (flatTy pR exitD)), FreeMonoid.of eR) :
        Except (CCall Unit QOp) (CVal Unit QOp (flatTy pR exitD)) × FreeMonoid (CEvent Unit QOp)) ∉
      (mrun (choiceModel false ch) p0W.letD (env₀.snoc PUnit.unit)).outcomes := by
  simp only [mrun, p0W, Body.letD, LetCase.LocallyNameless.Derivation.denote, pure_bind]
  rw [eval_visible q_visible]
  intro hm
  have hm' := (mem_pending_bind (c := (⟨QOp.query, argL⟩ : CCall Unit QOp)) _ _ _).mp hm
  rcases hm' with ⟨he, -⟩ | ⟨y, v, hv, hw⟩
  · cases he
  · obtain ⟨he, rfl⟩ := (of_eq_of_mul_iff _ _ _).mp hw
    cases he
    clear hm hw
    split at hv
    · rename_i x hx
      cases hx
    · obtain ⟨s', hs'⟩ := mrun_unitJump_local (n := 2) pR 1 rfl (by decide) (choiceModel false ch) _
      simp only [mrun] at hs'
      rw [hs', mem_pure_iff] at hv
      simp at hv

theorem p0X_exit (ch : Choice Unit QOp) :
    ((Except.ok (Sum.inl exit0 : CVal Unit QOp (flatTy pXR exitD)), FreeMonoid.of eR) :
        Except (CCall Unit QOp) (CVal Unit QOp (flatTy pXR exitD)) × FreeMonoid (CEvent Unit QOp)) ∈
      (mrun (choiceModel false ch) p0XW.letD (env₀.snoc PUnit.unit)).outcomes := by
  simp only [mrun, p0XW, Body.letD, LetCase.LocallyNameless.Derivation.denote, pure_bind]
  rw [eval_visible q_visible]
  refine (mem_pending_bind (c := (⟨QOp.query, argL⟩ : CCall Unit QOp)) _ _ _).mpr
    (Or.inr ⟨Sum.inr PUnit.unit, 1, ?_, (mul_one _).symm⟩)
  split
  · rename_i x hx
    cases hx
  · obtain ⟨A, hA, v, hs'⟩ := mrun_unitJump_exit (n := 1) pXR 1 rfl (by decide) (choiceModel false ch) _
    simp only [mrun] at hs'
    rw [hs', mem_pure_iff]
    cases hA
    rfl

open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)
open ExpandExample (esc_expand' esc_norm')

local notation "PE" => packedExitType (List.ofFn exitD)
local notation "RT" => Tree (Event QOp (RAtom Unit QOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit QOp))

theorem escP_rows : SpinRowsSyn escP ![false, true] := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · fin_cases j
    · rfl
    · cases hj
  · fin_cases j
    · cases hj
    · exact ⟨1, .unit, rfl, rfl, rfl⟩

theorem escPX_rows : SpinRowsSyn escPX ![false] := by
  refine ⟨fun j _ => ?_, fun j hj => ?_⟩
  · fin_cases j
    rfl
  · fin_cases j
    cases hj

/-- Classification and pruning keep the observations of `escNorm`. -/
theorem norm_obs_P (ch : Choice Unit QOp) :
    obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        escNorm.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        escP.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := by
  rw [← norm_pruned_erase]
  exact normW.region_obs_eq_of_abortEquiv (q_total ch) (normW.pruned norm_fwd' 2 norm_spin)
    (.equiv (pruned_equiv' normW norm_fwd' norm_spin)) env₀

theorem normX_obs_PX (ch : Choice Unit QOp) :
    obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        escNormX.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        escPX.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := by
  rw [← normX_pruned_erase]
  exact normXW.region_obs_eq_of_abortEquiv (q_total ch) (normXW.pruned normX_fwd 1 normX_spin)
    (.equiv (pruned_equiv' normXW normX_fwd normX_spin)) env₀

/-- **After the `inr` reply, `escNorm` spins**: one exchange then an exit is
never observed. -/
theorem norm_no_exit (ch : Choice Unit QOp) (b : CVal Unit QOp PE) :
    ((Except.ok b, FreeMonoid.of eR) : Except (CCall Unit QOp) (CVal Unit QOp PE) × FreeMonoid (CEvent Unit QOp)) ∉
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        escNorm.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := by
  rw [norm_obs_P, Witness.region_exit_one_iff (q_total ch) escPW (escP_rows.spinRows q_visible escPW)
    (i := 0) (a := .unit) rfl (by decide) .unit (v := ()) (fun _ => rfl)]
  exact p0_no_exit ch b

/-- **After the `inr` reply, `escNormX` exits** through exit `0`. -/
theorem normX_exit (ch : Choice Unit QOp) :
    ((Except.ok exit0, FreeMonoid.of eR) : Except (CCall Unit QOp) (CVal Unit QOp PE) × FreeMonoid (CEvent Unit QOp)) ∈
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        escNormX.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := by
  rw [normX_obs_PX, Witness.region_exit_one_iff (q_total ch) escPXW (escPX_rows.spinRows q_visible escPXW)
    (i := 0) (a := .unit) rfl (by decide) .unit (v := ()) (fun _ => rfl)]
  exact p0X_exit ch

/-- **The end-to-end converse on the normalized pair.** -/
theorem norm_x_iff :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase normW.typed)
        (FiniteCFG.HasType.erase normXW.typed) ↔ ∀ ch, ChoiceTotal false ch →
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
          escNorm.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
        obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
          escNormX.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  Witness.regionValidity_iff_obs_classified q_visible normW normXW _ _ (fun _ => .unit) (fun _ => .unit)
    norm_fwd' normX_fwd norm_spin normX_spin norm_rows normX_rows (i := 0) (a := .unit) rfl (by decide) rfl .unit
    (v := ()) (fun _ => rfl) (i' := 0) (a' := .unit) rfl (by decide) rfl .unit (v' := ()) (fun _ => rfl)

/-- **From the state-dependent original**: state expansion and normalization
(#8152), then classification, pruning and the converse. -/
theorem esc_x_iff :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase escW.typed)
        (FiniteCFG.HasType.erase normXW.typed) ↔ ∀ ch, ChoiceTotal false ch →
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
          escG.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
        obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
          escNormX.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := by
  have EE := esc_expand'.trans esc_norm'
  have AE : LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (graphTm escG escR) (graphTm escNorm expR) PE := .equiv EE
  rw [escW.regionValidity_iff_iterAbortEquiv false normXW _ _]
  constructor
  · intro h ch htot
    exact escW.region_obs_eq_of_abortEquiv htot normXW h env₀
  · intro h
    exact AE.trans ((normW.regionValidity_iff_iterAbortEquiv false normXW _ _).mp (norm_x_iff.mpr fun ch htot =>
      (escW.region_obs_eq_of_abortEquiv htot normW AE env₀).symm.trans (h ch htot)))

/-- **A branch to the spin is distinguished from an exit**: `escG`, whose
`inr` state spins, is not valid against `escNormX`, which exits there. -/
theorem esc_x_invalid :
    ¬ RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase escW.typed)
      (FiniteCFG.HasType.erase normXW.typed) := by
  intro hv
  let ch₀ : Choice Unit QOp := fun _ _ => none
  have h := esc_x_iff.mp hv ch₀ (q_total ch₀)
  have AE : LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (graphTm escG escR) (graphTm escNorm expR) PE := .equiv (esc_expand'.trans esc_norm')
  have hm := normX_exit ch₀
  rw [← h, escW.region_obs_eq_of_abortEquiv (q_total ch₀) normW AE env₀] at hm
  exact norm_no_exit ch₀ exit0 hm

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.PruneExample
