module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LoopTrace.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LoopTraceExample.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LoopExample.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Dispatcher.Singleton.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.FreeCodes.Thms
import Silmaril.Raw.SSA.Isotope.LetIter.ProofRelevant.Semantics.Agreement.Iteration
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LoopTrace
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Reflect
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Model

/-! # Proofs: a whole-loop counterexample in the trace model -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.LoopExample

open CategoryTheory CategoryTheory.Limits
open Silmaril.Semantics.NondeterministicTrace
open LambdaSSA.Semantics.Categorical
open LambdaSSA.Semantics.Categorical.SingletonDispatcher (labelAppendSplit_zero labelAppendSplit_succ)
open LetIter.Semantics.Categorical (TypeModel InstructionModel ofTypeModel ofInstructionModel)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs)
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (Sig)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig testModel testModel_test)
open LetIter.ProofRelevant.Semantics.Categorical (caseWithContext_of)

set_option backward.isDefEq.respectTransparency false

local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs Unit Sig))
local notation "MT" => ofTypeModel (CVal Unit Sig)

theorem split_succ_apply {L : LCtx (Ty Unit)} {i : Nat} {D : Ty Unit} (hi : At L i D) (x : CVal Unit Sig D) :
    (Types.binaryCoproductIso _ _).hom (labelAppendSplit MT [N] L (labelInject MT (i + 1) (L := N :: L) hi x)) =
      Sum.inl (labelInject MT i hi x) := by
  have h := congrArg (fun f => f x) (labelAppendSplit_succ MT N hi)
  simp only [types_comp_apply] at h
  erw [h, Types.binaryCoproductIso_inl_comp_hom_apply]

theorem split_zero_apply {L : LCtx (Ty Unit)} (x : CVal Unit Sig N) :
    (Types.binaryCoproductIso _ _).hom (labelAppendSplit MT [N] L (labelInject MT 0 (L := N :: L) rfl x)) =
      Sum.inr (labelInject MT 0 (L := [N]) rfl x) := by
  have h := congrArg (fun f => f x) (labelAppendSplit_zero MT N L)
  simp only [types_comp_apply] at h
  erw [h, Types.binaryCoproductIso_inr_comp_hom_apply]



open LetIter.Semantics.Categorical.Ordered.TraceModel (traceHomPreorder traceLaws)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TEff tTheory testModel_coherent testModel_pure testModel_sound)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (rtrg)

local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := Unit)
  (gsrc := fun _ => N) (gtrg := fun _ => LetCase.Structural.Finite.Stop.PureAtom.PreProd.PTy.atom ())
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ()))


section Constant

attribute [local instance] fModel

theorem entry_of (ρ : ctxObj MT Δa.toList) :
    kof (denote JT MT entry_hasType) ρ = pure (lookup MT 0 (Γ := Δa.toList) rfl ρ) := by
  have := TypingCoherent.freeCodes (Φ := Sig) JT MT
  rw [TypingCoherent.denotes_eq (denote_spec JT MT entry_hasType) (Denotes.var (J := JT) (M := MT) (Φ := Sig) rfl)]
  rfl

theorem body_step (l : Lv) (sw : Bool) (ρ : ctxObj MT Δa.toList) (v : CVal Unit Sig N) :
    kof (denoteRegion JT MT (written l sw).toSSA_hasType) (ρ, v) =
      pure (if sw then labelInject MT 0 (L := N :: outs) rfl v else labelInject MT 1 (L := N :: outs) rfl v) := by
  have := RegionTypingCoherent.freeCodes (Φ := Sig) JT MT
  have hm : ∀ {X Y : Type} (f : X ⟶ Y) (x : X),
      ((JT).map f).of x = (pure (f x) : CObs Unit Sig Y) := fun _ _ => rfl
  have ht : ∀ x, (InstructionModel.denote (J := JT) (M := MT) (TSig.test : Sig)).of x =
      (pure (Sum.inr PUnit.unit : CVal Unit Sig (.coprod .unit .unit)) : CObs Unit Sig _) := fun x =>
    testModel_test δf x
  have hc : ∀ x : CVal Unit Sig Ty.unit ⊕ CVal Unit Sig Ty.unit,
      (Types.binaryCoproductIso _ _).hom (((MT).coprodIso Ty.unit Ty.unit).hom x) = x := fun x => by
    change (Types.binaryCoproductIso _ _).hom ((Types.binaryCoproductIso _ _).inv _) = x
    rw [Iso.inv_hom_id_apply]
  cases sw
  · have d : RegionDenotes JT MT (written l false).toSSA_hasType _ :=
      .case (.op (.var rfl)) (.br (h := (rfl : At (N :: outs) 0 N)) (.op (.var rfl)))
        (.br (h := (rfl : At (N :: outs) 1 N)) (.var rfl))
    rw [← d.eq_denote]
    refine (caseWithContext_of (m := CObs Unit Sig) _ _ _ (ρ, v)).trans ?_
    simp only [Bind.kleisliRight, Kleisli.Type.comp_of_eq_kleisliRight, LawfulMonad.bind_assoc]
    erw [hm, LawfulMonad.pure_bind, ht, LawfulMonad.pure_bind, hm, LawfulMonad.pure_bind, hc]
    dsimp only
    erw [hm, LawfulMonad.pure_bind, hm]
    rfl
  · have d : RegionDenotes JT MT (written l true).toSSA_hasType _ :=
      .case (.op (.var rfl)) (.br (h := (rfl : At (N :: outs) 1 N)) (.op (.var rfl)))
        (.br (h := (rfl : At (N :: outs) 0 N)) (.var rfl))
    rw [← d.eq_denote]
    refine (caseWithContext_of (m := CObs Unit Sig) _ _ _ (ρ, v)).trans ?_
    simp only [Bind.kleisliRight, Kleisli.Type.comp_of_eq_kleisliRight, LawfulMonad.bind_assoc]
    erw [hm, LawfulMonad.pure_bind, ht, LawfulMonad.pure_bind, hm, LawfulMonad.pure_bind, hc]
    dsimp only
    erw [hm, LawfulMonad.pure_bind, hm]
    rfl

theorem step_exit (l : Lv) (ρ : ctxObj MT Δa.toList) (v : CVal Unit Sig N) :
    packetStep (written l false).toSSA_hasType ρ v = pure (Sum.inl (labelInject MT 0 (L := outs) rfl v)) := by
  unfold packetStep
  rw [body_step, LawfulMonad.pure_bind]
  simp only [Bool.false_eq_true, ite_false, loopClassify]
  rw [split_succ_apply]

theorem step_back (l : Lv) (ρ : ctxObj MT Δa.toList) (v : CVal Unit Sig N) :
    packetStep (written l true).toSSA_hasType ρ v = pure (Sum.inr v) := by
  unfold packetStep
  rw [body_step, LawfulMonad.pure_bind]
  simp only [ite_true, loopClassify]
  rw [split_zero_apply]
  dsimp only
  rw [inject_payload_apply]

/-- The original loop at the constantly-`false` test exits at once with the
entry packet, with the empty log. -/
theorem loop_exit_mem (l : Lv) (ρ : ctxObj MT Δa.toList) :
    (.ok (labelInject MT 0 (L := outs) rfl (lookup MT 0 (Γ := Δa.toList) rfl ρ)), 1) ∈ Tagged.outcomes
      (kof (denoteRegion JT MT (.cfg (fun _ : Fin 1 => N) (.br (ℓ := 0) rfl entry_hasType)
        (fun _ => (written l false).toSSA_hasType))) ρ) := by
  rw [loopRegion_mem_iff entry_hasType (written l false).toSSA_hasType]
  refine .inr ⟨lookup MT 0 (Γ := Δa.toList) rfl ρ, 1, 1, ?_, .exit ?_, mul_one 1⟩
  · rw [entry_of]; exact (mem_pure_iff _ _ _).mpr ⟨rfl, rfl⟩
  · rw [step_exit]; exact (mem_pure_iff _ _ _).mpr ⟨rfl, rfl⟩

/-- **The swapped loop has no outcome** at the constantly-`false` test: every
step takes the back edge with the same packet, so there is no finite run. -/
theorem loop_swap_empty (l : Lv) (ρ : ctxObj MT Δa.toList) (e) (w) :
    (e, w) ∉ Tagged.outcomes
      (kof (denoteRegion JT MT (.cfg (fun _ : Fin 1 => N) (.br (ℓ := 0) rfl entry_hasType)
        (fun _ => (written l true).toSSA_hasType))) ρ) := by
  rw [loopRegion_mem_iff entry_hasType (written l true).toSSA_hasType]
  rintro (⟨t, rfl, h⟩ | ⟨v, u, w', -, hr, -⟩)
  · rw [entry_of, mem_pure_iff] at h
    exact nomatch h.1
  · induction hr with
    | exit hx => rw [step_back, mem_pure_iff] at hx; exact nomatch hx.1
    | pend hx => rw [step_back, mem_pure_iff] at hx; exact nomatch hx.1
    | back _ _ ih => exact ih

/-- **The whole-loop swap is rejected by the trace model.** -/
theorem loop_swap_not_proof (l l' : Lv) :
    ¬ Morphism.SSAIter.OrderedRegionValidity TEff.pure R (loopRegion_hasType' entry (body l).toSSA_hasType)
      (loopRegion_hasType' entry (swapBody l').toSSA_hasType) := by
  intro h
  have hle := h JT MT (fun X Y => traceHomPreorder X Y) traceLaws (testModel_coherent δf)
    (fun _ _ => ⟨rfl, rfl⟩) (testModel_pure δf) (testModel_sound δf)
  exact loop_swap_empty l' ρ₀ _ _ (hle ρ₀ (loop_exit_mem l ρ₀))

end Constant

section Changing

open LetCase.Structural.Finite.Stop.PureAtom.PreProdProofs (mem_oeval)
open LetCase.Structural.Finite.Stop.PureAtom.MixedProofs (mem_pending)

attribute [local instance] cModel

theorem entry_of_c (ρ : ctxObj MT Δa.toList) :
    kof (denote JT MT entry_hasType) ρ = pure (lookup MT 0 (Γ := Δa.toList) rfl ρ) := by
  have := TypingCoherent.freeCodes (Φ := Sig) JT MT
  rw [TypingCoherent.denotes_eq (denote_spec JT MT entry_hasType) (Denotes.var (J := JT) (M := MT) (Φ := Sig) rfl)]
  rfl


theorem body_step_c (l : Lv) (ρ : ctxObj MT Δa.toList) (v : CVal Unit Sig N) :
    kof (denoteRegion JT MT (written l false).toSSA_hasType) (ρ, v) =
      if δc v then req l v >>= fun y => pure (labelInject MT 0 (L := N :: outs) rfl y)
      else pure (labelInject MT 1 (L := N :: outs) rfl v) := by
  have := RegionTypingCoherent.freeCodes (Φ := Sig) JT MT
  have hm : ∀ {X Y : Type} (f : X ⟶ Y) (x : X),
      ((JT).map f).of x = (pure (f x) : CObs Unit Sig Y) := fun _ _ => rfl
  have ht : ∀ x, (InstructionModel.denote (J := JT) (M := MT) (TSig.test : Sig)).of x =
      (pure (if δc x then (Sum.inl PUnit.unit : CVal Unit Sig (.coprod .unit .unit)) else Sum.inr PUnit.unit) :
        CObs Unit Sig _) := fun x =>
    testModel_test δc x
  have hc : ∀ x : CVal Unit Sig Ty.unit ⊕ CVal Unit Sig Ty.unit,
      (Types.binaryCoproductIso _ _).hom (((MT).coprodIso Ty.unit Ty.unit).hom x) = x := fun x => by
    change (Types.binaryCoproductIso _ _).hom ((Types.binaryCoproductIso _ _).inv _) = x
    rw [Iso.inv_hom_id_apply]
  have d : RegionDenotes JT MT (written l false).toSSA_hasType _ :=
    .case (.op (.var rfl)) (.br (h := (rfl : At (N :: outs) 0 N)) (.op (.var rfl)))
      (.br (h := (rfl : At (N :: outs) 1 N)) (.var rfl))
  rw [← d.eq_denote]
  refine (caseWithContext_of (m := CObs Unit Sig) _ _ _ (ρ, v)).trans ?_
  simp only [Bind.kleisliRight, Kleisli.Type.comp_of_eq_kleisliRight, LawfulMonad.bind_assoc]
  erw [hm, LawfulMonad.pure_bind, ht, LawfulMonad.pure_bind, hm, LawfulMonad.pure_bind]
  cases hv : δc v
  · erw [hc, ite_eq_right_of_eq_false _ _ (eq_false (by simp [hv]) : (δc v = true) = False)]
    simp only [Bool.false_eq_true, ite_false]
    erw [hm, LawfulMonad.pure_bind, hm]
    rfl
  · erw [hc, ite_eq_left (c := δc v = true) hv]
    simp only [ite_true]
    erw [hm, LawfulMonad.pure_bind]
    rfl


theorem step_req (l : Lv) (ρ : ctxObj MT Δa.toList) (v : CVal Unit Sig N) (hv : δc v = true) :
    packetStep (written l false).toSSA_hasType ρ v = req l v >>= fun y => pure (Sum.inr y) := by
  unfold packetStep
  rw [body_step_c, ite_eq_left (c := δc v = true) hv, LawfulMonad.bind_assoc]
  congr 1
  funext y
  rw [LawfulMonad.pure_bind]
  simp only [loopClassify]
  rw [split_zero_apply]
  dsimp only
  rw [inject_payload_apply]

theorem step_exit_c (l : Lv) (ρ : ctxObj MT Δa.toList) (v : CVal Unit Sig N) (hv : δc v = false) :
    packetStep (written l false).toSSA_hasType ρ v = pure (Sum.inl (labelInject MT 0 (L := outs) rfl v)) := by
  unfold packetStep
  rw [body_step_c, hv]
  simp only [Bool.false_eq_true, ite_false, LawfulMonad.pure_bind, loopClassify]
  rw [split_succ_apply]

theorem mem_req (l : Lv) (v y : CVal Unit Sig N) :
    (Except.ok y, FreeMonoid.of (⟨(TSig.eprim false l : Sig), v, y⟩ :
      LetCase.Structural.Finite.Stop.PureAtom.CEvent Unit Sig)) ∈ Tagged.outcomes (req l v) :=
  mem_oeval.mpr ⟨l, le_refl l, mem_pending.mpr (.inr ⟨y, rfl, rfl⟩)⟩

theorem req_ok {l : Lv} {v y : CVal Unit Sig N} {w : FreeMonoid (LetCase.Structural.Finite.Stop.PureAtom.CEvent Unit Sig)}
    (h : (Except.ok y, w) ∈ Tagged.outcomes (req l v)) :
    ∃ p, p ≤ l ∧ w = FreeMonoid.of (⟨(TSig.eprim false p : Sig), v, y⟩ :
      LetCase.Structural.Finite.Stop.PureAtom.CEvent Unit Sig) := by
  obtain ⟨p, hp, h⟩ := mem_oeval.mp h
  rcases mem_pending.mp h with ⟨hc, _⟩ | ⟨y', hy, hw⟩
  · cases hc
  · cases hy
    exact ⟨p, hp, hw⟩

/-- At `δc`, the loop `loop hi` answers one request `s_hi(input 0)` with
`unit`, takes the back edge with the packet `unit`, and then exits with it. -/
theorem loopc_exit_mem :
    (.ok (labelInject MT 0 (L := outs) rfl (LetCase.Structural.Finite.Stop.PureAtom.Code.unit : CVal Unit Sig N)),
      FreeMonoid.of (ev .hi)) ∈ Tagged.outcomes
      (kof (denoteRegion JT MT (.cfg (fun _ : Fin 1 => N) (.br (ℓ := 0) rfl entry_hasType)
        (fun _ => (written .hi false).toSSA_hasType))) ρ₀) := by
  rw [loopRegion_mem_iff entry_hasType (written .hi false).toSSA_hasType]
  refine .inr ⟨LetCase.Structural.Finite.Stop.PureAtom.Code.input 0, 1, FreeMonoid.of (ev .hi) * 1, ?_,
    .back (a' := LetCase.Structural.Finite.Stop.PureAtom.Code.unit) ?_ (.exit ?_), by rw [one_mul, mul_one]⟩
  · rw [entry_of_c]; exact (mem_pure_iff _ _ _).mpr ⟨rfl, rfl⟩
  · rw [step_req _ _ _ rfl, mem_bind_pure_iff]; exact .inr ⟨_, rfl, mem_req _ _ _⟩
  · rw [step_exit_c _ _ _ rfl]; exact (mem_pure_iff _ _ _).mpr ⟨rfl, rfl⟩

/-- At `δc`, `loop lo` has no such outcome: its only exchange at the first
packet carries a label below `lo`. -/
theorem loopc_lo_not :
    (.ok (labelInject MT 0 (L := outs) rfl (LetCase.Structural.Finite.Stop.PureAtom.Code.unit : CVal Unit Sig N)),
      FreeMonoid.of (ev .hi)) ∉ Tagged.outcomes
      (kof (denoteRegion JT MT (.cfg (fun _ : Fin 1 => N) (.br (ℓ := 0) rfl entry_hasType)
        (fun _ => (written .lo false).toSSA_hasType))) ρ₀) := by
  rw [loopRegion_mem_iff entry_hasType (written .lo false).toSSA_hasType]
  rintro (⟨t, ht, -⟩ | ⟨v, u, w', hv, hr, hw⟩)
  · exact nomatch ht
  · rw [entry_of_c, mem_pure_iff] at hv
    obtain ⟨hv, rfl⟩ := hv
    cases Except.ok.inj hv
    rw [one_mul] at hw
    cases hr with
    | exit hx =>
      rw [step_req _ _ _ rfl, mem_bind_pure_iff] at hx
      rcases hx with ⟨t, h, -⟩ | ⟨a, h, -⟩ <;> exact nomatch h
    | back hx _ =>
      rw [step_req _ _ _ rfl, mem_bind_pure_iff] at hx
      rcases hx with ⟨t, h, -⟩ | ⟨a, h, hx⟩
      · exact nomatch h
      · obtain ⟨p, hp, rfl⟩ := req_ok hx
        have h2 := congrArg FreeMonoid.toList hw
        simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, List.cons.injEq] at h2
        have h3 := congrArg LetCase.Structural.Finite.Stop.PureAtom.CEvent.generator h2.1
        cases h3
        exact Bool.false_ne_true hp

/-- **The whole-loop label step is strict in the trace model.** -/
theorem loop_strict_not_proof :
    ¬ Morphism.SSAIter.OrderedRegionValidity TEff.pure R (loopRegion_hasType' entry (body .hi).toSSA_hasType)
      (loopRegion_hasType' entry (body .lo).toSSA_hasType) := by
  intro h
  have hle := h JT MT (fun X Y => traceHomPreorder X Y) traceLaws (testModel_coherent δc)
    (fun _ _ => ⟨rfl, rfl⟩) (testModel_pure δc) (testModel_sound δc)
  exact loopc_lo_not (hle ρ₀ loopc_exit_mem)

end Changing

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.LoopExample
