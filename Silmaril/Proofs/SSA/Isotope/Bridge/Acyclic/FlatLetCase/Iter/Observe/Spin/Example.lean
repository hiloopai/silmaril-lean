module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Spin.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Spin.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Spin.Graph

/-! # Proofs: branch-to-spin regressions -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SpinExample

open ForwardExample (QOp exitD)
open ClassifyExample (cycFinal finW finR)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs CCall CEvent Choice ChoiceTotal choiceModel mrun pending)

theorem q_visible : ∀ f : QOp, ¬ IsPure false f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

theorem pending_bind_error_iff {X : Type} (c₀ : CCall Unit QOp)
    (k : CVal Unit QOp (instrTrg (τ := Ty Unit) c₀.generator) → CObs Unit QOp X) (c : CCall Unit QOp) :
    ((Except.error c, 1) : Except (CCall Unit QOp) X × FreeMonoid (CEvent Unit QOp)) ∈
      (pending c₀.generator c₀.argument >>= k).outcomes ↔ c = c₀ := by
  rw [mem_pending_bind]
  constructor
  · rintro (⟨he, -⟩ | ⟨y, v, -, hw⟩)
    · exact Except.error.inj he
    · exact absurd hw.symm (of_mul_ne_one _ _)
  · rintro rfl
    exact Or.inl ⟨rfl, rfl⟩

theorem row0_pending (x : LetCase.LocallyNameless.Tm Empty QOp 1)
    (dx : LetCase.LocallyNameless.Derivation QOp (Ctx.nil : Ctx Empty (Ty Unit))
      ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc (.unit : Ty Unit)) x (.coprod .unit .unit))
    (u : CVal Unit QOp (instrSrc (τ := Ty Unit) QOp.query))
    (hx : ∀ ch, mrun (choiceModel false ch) dx (env₀.snoc PUnit.unit) = pure u)
    (ch : Choice Unit QOp) (c : CCall Unit QOp) :
    ((Except.error c, 1) : Except (CCall Unit QOp) (CVal Unit QOp (flatTy finR exitD)) × FreeMonoid (CEvent Unit QOp)) ∈
      (mrun (choiceModel false ch) (row0W x dx).letD (env₀.snoc PUnit.unit)).outcomes ↔ c = ⟨QOp.query, u⟩ := by
  have h := hx ch
  simp only [mrun] at h
  simp only [mrun, row0W, Body.letD, LetCase.LocallyNameless.Derivation.denote]
  rw [h, pure_bind, eval_visible q_visible]
  exact pending_bind_error_iff ⟨QOp.query, u⟩ _ c

open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)
local notation "RT" => Tree (Event QOp (RAtom Unit QOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit QOp))

theorem cyc_rows : SpinRowsSyn cycFinal rowSilent := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · fin_cases j
    · rfl
    · cases hj
  · fin_cases j
    · cases hj
    · exact ⟨1, .unit, rfl, rfl, rfl⟩

theorem opL_rows : SpinRowsSyn opL rowSilent := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · fin_cases j
    · rfl
    · cases hj
  · fin_cases j
    · cases hj
    · exact ⟨1, .unit, rfl, rfl, rfl⟩

theorem spin_rows : SpinRowsSyn spinNow ![true] := by
  refine ⟨fun j hj => ?_, fun j _ => ?_⟩
  · fin_cases j
    cases hj
  · fin_cases j
    exact ⟨0, .unit, rfl, rfl, rfl⟩

/-- Every choice is total: the signature is fully visible. -/
theorem q_total (ch : Choice Unit QOp) : ChoiceTotal false ch := fun f hf => (q_visible f hf).elim

theorem mrun_inr_unit (ch : Choice Unit QOp) :
    mrun (choiceModel false ch) (LetCase.LocallyNameless.Derivation.inr (A := (.unit : Ty Unit)) .unit :
      LetCase.LocallyNameless.Derivation QOp (Ctx.nil : Ctx Empty (Ty Unit))
        ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc .unit) (.inr .unit) (.coprod .unit .unit))
      (env₀.snoc PUnit.unit) = pure argR := by
  simp only [mrun, LetCase.LocallyNameless.Derivation.denote, pure_bind]
  rfl

theorem mrun_inl_unit (ch : Choice Unit QOp) :
    mrun (choiceModel false ch) (LetCase.LocallyNameless.Derivation.inl (B := (.unit : Ty Unit)) .unit :
      LetCase.LocallyNameless.Derivation QOp (Ctx.nil : Ctx Empty (Ty Unit))
        ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc .unit) (.inl .unit) (.coprod .unit .unit))
      (env₀.snoc PUnit.unit) = pure argL := by
  simp only [mrun, LetCase.LocallyNameless.Derivation.denote, pure_bind]
  rfl

theorem cyc_block_pending (ch : Choice Unit QOp) (c : CCall Unit QOp) :
    ((Except.error c, 1) : Except (CCall Unit QOp) (CVal Unit QOp (flatTy finR exitD)) × FreeMonoid (CEvent Unit QOp)) ∈
      (mrun (choiceModel false ch) (cycW'.block ⟨0, by decide⟩).letD (env₀.snoc PUnit.unit)).outcomes ↔
      c = ⟨QOp.query, argR⟩ :=
  row0_pending (.inr .unit) (.inr .unit) argR mrun_inr_unit ch c

theorem opL_block_pending (ch : Choice Unit QOp) (c : CCall Unit QOp) :
    ((Except.error c, 1) : Except (CCall Unit QOp) (CVal Unit QOp (flatTy finR exitD)) × FreeMonoid (CEvent Unit QOp)) ∈
      (mrun (choiceModel false ch) (opLW.block ⟨0, by decide⟩).letD (env₀.snoc PUnit.unit)).outcomes ↔
      c = ⟨QOp.query, argL⟩ :=
  row0_pending (.inl .unit) (.inl .unit) argL mrun_inl_unit ch c

theorem argR_ne : (⟨QOp.query, argR⟩ : CCall Unit QOp) ≠ ⟨QOp.query, argL⟩ := by
  intro h
  cases h

/-- **The converse, instantiated** on the branch-to-spin program and its
different-operand variant. -/
theorem cyc_opL_iff :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase cycW'.typed) (FiniteCFG.HasType.erase opLW.typed) ↔
      ∀ ch, ChoiceTotal false ch →
        obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
            cycFinal.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
          obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
            opL.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  Witness.regionValidity_iff_obs_spin_syntactic q_visible cycW' opLW _ _ (fun _ => .unit) (fun _ => .unit)
    cyc_rows opL_rows (i := 0) (a := .unit) rfl (by decide) .unit (v := ()) (fun _ => rfl)
    (i' := 0) (a' := .unit) rfl (by decide) .unit (v' := ()) (fun _ => rfl)

/-- **A different operand before the branch to the spin is rejected.** -/
theorem cyc_opL_invalid :
    ¬ RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase cycW'.typed)
      (FiniteCFG.HasType.erase opLW.typed) :=
  Witness.not_regionValidity_of_pending cycW' opLW _ _ (cyc_rows.spinRows q_visible cycW')
    (opL_rows.spinRows q_visible opLW) (i := 0) (a := .unit) rfl (by decide) .unit (v := ()) (fun _ => rfl)
    (i' := 0) (a' := .unit) rfl (by decide) .unit (v' := ()) (fun _ => rfl) (q_total fun _ _ => none)
    ⟨QOp.query, argR⟩ ((cyc_block_pending _ _).mpr rfl) (fun hm => argR_ne ((opL_block_pending _ _).mp hm))

/-- The pending request, with its operand `inr ()`, is observed. -/
theorem cyc_obs_pending (ch : Choice Unit QOp) :
    ((Except.error ⟨QOp.query, argR⟩, 1) : Except (CCall Unit QOp) (CVal Unit QOp PE) × FreeMonoid (CEvent Unit QOp)) ∈
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        cycFinal.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  (Witness.region_pending_iff (q_total ch) cycW' (cyc_rows.spinRows q_visible cycW') (i := 0) (a := .unit) rfl
    (by decide) .unit (v := ()) (fun _ => rfl) _).mpr ((cyc_block_pending _ _).mpr rfl)

/-- **Immediate silent divergence observes nothing.** -/
theorem spin_obs (ch : Choice Unit QOp) :
    obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
      spinNow.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) = ∅ :=
  Witness.region_obs_silent (q_total ch) spinW (spin_rows.spinRows q_visible spinW) (i := 0) (a := .unit) rfl
    (by decide) .unit (v := ()) (fun _ => rfl) rfl

/-- **A pending request followed by divergence is not silent divergence.** -/
theorem cyc_spin_invalid :
    ¬ RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase cycW'.typed)
      (FiniteCFG.HasType.erase spinW.typed) := by
  intro hv
  have he := (Witness.regionValidity_iff_obs_spin_syntactic q_visible cycW' spinW _ _ (fun _ => .unit)
    (fun _ => .unit) cyc_rows spin_rows (i := 0) (a := .unit) rfl (by decide) .unit (v := ()) (fun _ => rfl)
    (i' := 0) (a' := .unit) rfl (by decide) .unit (v' := ()) (fun _ => rfl)).mp hv (fun _ _ => none)
    (q_total _)
  have hm := cyc_obs_pending (fun _ _ => none)
  rw [he, spin_obs] at hm
  exact hm

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SpinExample
