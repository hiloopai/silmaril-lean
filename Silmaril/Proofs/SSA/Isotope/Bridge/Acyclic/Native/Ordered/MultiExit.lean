module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExit.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Replay.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FiniteExit.Categorical.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Native.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Roundtrip.CfgEta.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Syntactic.Join.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Syntactic.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.BranchNormalization.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.FreeCodes.Thms

/-! # Proofs: native ordered replay at finite outward multi-exit interfaces -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open Region (packedExitType unpackExits)
open LambdaSSA.Semantics.Categorical (denoteRegion RegionTypingCoherent packLabelExit unpackLabelExit
  denoteRegion_linkUnpackExits packLabelExit_unpackLabelExit unpackLabelExit_packLabelExit)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

omit [∀ k, Preorder (P k)] in
/-- **The native pack/unpack round trip** of written finite-exit code: its
actual region at the original exit list, and its packed single-exit encoding
linked to the native decoder. The steps are branch binding, the native
pack/unpack identity, the replay of the packed region to the reified encoding
(`toLetCase_reify`), the written-code round trip of the encoding
(`Code.roundTrip_in`), and the linked join law. -/
theorem unpack_roundTrip_proof {n : Nat} {β : BoundCtx (Ty α) n} {L : LCtx (Ty α)}
    (p : FiniteExit Σ' L β) :
    PureReplayEqv TEff.pure β.toList p.toSSA (unpackLink L (p.encode.guardedSSA 0)) L := by
  have hp := p.toSSA_hasType
  have e1 : PureReplayEqv TEff.pure β.toList p.toSSA p.toSSA.bindBranchArguments L :=
    (Positional.Capture.bindBranchArguments_replay hp).mapSeed (fun h => Or.inl (Or.inl h))
  have e2 : PureReplayEqv TEff.pure β.toList p.toSSA.bindBranchArguments
      (p.toSSA.bindBranchArguments.packExits.lsubst (fun _ => unpackExits L)) L :=
    Region.Paper.Extension.Eqv.paper (.cfgEta (.native hp.unpack_packExits_afterBinding.symm))
  have r1 : PureReplayEqv TEff.pure β.toList p.toSSA.bindBranchArguments.packExits
      ((Code.ofLetCase p.encode.toLetCase.2).guardedSSA 0) [packedExitType L] :=
    PureReplayEqv.of_replay p.toLetCase_reify
  have r2 := Positional.Capture.Code.roundTrip_in (RS := PureReplaySeed (α := α) (Φ := Σ') TEff.pure)
    (pe := TEff.pure) p.encode (rfl : At [packedExitType L] 0 _)
  have hg := p.encode.guardedSSA_valueBranches (rfl : At [packedExitType L] 0 _)
  have hσ : Region.LSubst.HasType β.toList [packedExitType L] L (fun _ => (unpackExits L : Region Σ')) :=
    fun _ _ hi => (Region.unpackExits_valueFamily (Φ := Σ') β.toList L hi).hasType
  have e3 := (r1.trans r2.symm).lsubstPost hp.bindBranchArguments.packExits hg hσ
  have hu : Region.ValueBranches (packedExitType L :: β.toList) (unpackExits L : Region Σ') L :=
    Region.unpackExits_valueFamily (Φ := Σ') β.toList L (rfl : At [packedExitType L] 0 _)
  have shift : (fun j => [packedExitType L].length + j) = Nat.succ := by
    funext j; simp only [List.length_singleton]; omega
  have e4 : PureReplayEqv TEff.pure β.toList (unpackLink L (p.encode.guardedSSA 0))
      ((p.encode.guardedSSA 0).lsubst (fun _ => unpackExits L)) L := by
    have := Region.Paper.Extension.Eqv.paper (Seed := PureReplaySeed (α := α) (Φ := Σ') TEff.pure)
      (Region.Paper.linkedJoin hg hu)
    unfold unpackLink Region.linkExits
    rw [shift]
    exact this
  exact e1.trans (e2.trans (e3.trans e4.symm))

omit [∀ k, Preorder (P k)] in
/-- The guarded single-exit typing of packed code. -/
theorem guarded_typed {n : Nat} {β : BoundCtx (Ty α) n} {L : LCtx (Ty α)}
    (c : Code Σ' β (packedExitType L)) :
    Region.HasType β.toList (c.guardedSSA 0) [packedExitType L] :=
  (c.toSSA_hasType (L := [packedExitType L]) (exit := 0) rfl).bindBranchArguments.hasType

omit [∀ k, Preorder (P k)] in
theorem unpackLink_typed {n : Nat} {β : BoundCtx (Ty α) n} {L : LCtx (Ty α)}
    (c : Code Σ' β (packedExitType L)) :
    Region.HasType β.toList (unpackLink L (c.guardedSSA 0)) L :=
  (guarded_typed c).linkExits
    (fun _ _ hi => (Region.unpackExits_valueFamily (Φ := Σ') β.toList L hi).hasType)

/-- Native ordered replay keeps both exact typings. -/
theorem exitLe_typed {n : Nat} {β : BoundCtx (Ty α) n} {L : LCtx (Ty α)} {r s : Region Σ'}
    (h : ExitLe β L r s) : Region.HasType β.toList r L ∧ Region.HasType β.toList s L := by
  induction h with
  | eqv h => exact h.typed
  | unpack _ => exact ⟨unpackLink_typed _, unpackLink_typed _⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩

/-- **Native ordered replay at a finite exit list is sound** for native
ordered validity: equational steps preserve the denotation, and an ordered
single-exit step under the decoder is postcomposed with the decoding map. -/
theorem exitLe_sound {n : Nat} {β : BoundCtx (Ty α) n} {k : Nat} {E : Fin k → Ty α}
    {r s : Region Σ'} (h : ExitLe β (List.ofFn E) r s)
    (hr : Region.HasType β.toList r (List.ofFn E)) (hs : Region.HasType β.toList s (List.ofFn E)) :
    Morphism.SSAIter.OrderedRegionValidity TEff.pure R hr hs := by
  induction h with
  | eqv h =>
    intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord laws coh shared pure sound
    let _ := ord
    have := RegionTypingCoherent.freeCodes (Φ := Σ') J M
    exact le_of_eq (PureReplayEqv.sound J M shared pure h hr hs)
  | @unpack c d hcd =>
    intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord laws coh shared pure sound
    let _ := ord
    have := RegionTypingCoherent.freeCodes (Φ := Σ') J M
    have hu := (inferInstance : FreydCategory.CentralUnit J).unit_central
    have hv := CodeLe.sound hcd J M ord laws coh shared pure sound
    have ec := Region.denoteRegion_bindBranchArguments J M hu
      (c.toSSA_hasType (L := [packedExitType (List.ofFn E)]) (exit := 0) rfl)
    have ed := Region.denoteRegion_bindBranchArguments J M hu
      (d.toSSA_hasType (L := [packedExitType (List.ofFn E)]) (exit := 0) rfl)
    rw [denoteRegion_linkUnpackExits J M (guarded_typed c) hr,
      denoteRegion_linkUnpackExits J M (guarded_typed d) hs,
      show denoteRegion J M (guarded_typed c) = _ from ec.symm,
      show denoteRegion J M (guarded_typed d) = _ from ed.symm]
    exact laws.comp_mono hv le_rfl
  | trans h₁ h₂ ih₁ ih₂ =>
    have hm := (exitLe_typed h₁).2
    intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord laws coh shared pure sound
    let _ := ord
    exact le_trans (ih₁ hr hm J M ord laws coh shared pure sound)
      (ih₂ hm hs J M ord laws coh shared pure sound)

/-- **Model-wise order reflection through packing**: native ordered validity at
the original exit list is exactly native ordered validity of the packed
single-exit encodings (the label packing isomorphism, postcomposed in each
model). -/
theorem valid_iff_encode {n : Nat} {β : BoundCtx (Ty α) n} {k : Nat} {E : Fin k → Ty α}
    (p q : FiniteExit Σ' (List.ofFn E) β) :
    Morphism.SSAIter.OrderedRegionValidity TEff.pure R p.toSSA_hasType q.toSSA_hasType ↔
      Morphism.SSAIter.OrderedRegionValidity TEff.pure R
        (L := fun _ : Fin 1 => packedExitType (List.ofFn E)) p.encode.endpoint.typed
        q.encode.endpoint.typed := by
  constructor
  · intro hv V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord laws coh shared pure sound
    let _ := ord
    have := RegionTypingCoherent.freeCodes (Φ := Σ') J M
    have h := hv J M ord laws coh shared pure sound
    change denoteRegion J M (p.encode.toSSA_hasType (L := [packedExitType (List.ofFn E)]) (exit := 0) rfl) ≤
      denoteRegion J M (q.encode.toSSA_hasType (L := [packedExitType (List.ofFn E)]) (exit := 0) rfl)
    rw [FiniteExit.denote_encode J M p, FiniteExit.denote_encode J M q]
    exact laws.comp_mono h le_rfl
  · intro hv V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord laws coh shared pure sound
    let _ := ord
    have := RegionTypingCoherent.freeCodes (Φ := Σ') J M
    have h := hv J M ord laws coh shared pure sound
    change denoteRegion J M (p.encode.toSSA_hasType (L := [packedExitType (List.ofFn E)]) (exit := 0) rfl) ≤
      denoteRegion J M (q.encode.toSSA_hasType (L := [packedExitType (List.ofFn E)]) (exit := 0) rfl) at h
    rw [FiniteExit.denote_encode J M p, FiniteExit.denote_encode J M q] at h
    have h' := laws.comp_mono h (le_refl (J.map (unpackLabelExit M (List.ofFn E))))
    simpa only [Category.assoc, ← J.map_comp, packLabelExit_unpackLabelExit, J.map_id,
      Category.comp_id] using h'

/-- **Completeness at the original exit list**: native ordered validity of the
written multi-exit endpoints gives native ordered replay between the actual
regions: the order reflects to the packed encodings, `CodeLe.iff_valid` gives
native ordered replay there, and the native pack/unpack round trip returns to
the original regions. -/
theorem exitLe_of_valid {n : Nat} {β : BoundCtx (Ty α) n} {k : Nat} {E : Fin k → Ty α}
    (p q : FiniteExit Σ' (List.ofFn E) β)
    (hv : Morphism.SSAIter.OrderedRegionValidity TEff.pure R p.toSSA_hasType q.toSSA_hasType) :
    ExitLe β (List.ofFn E) p.toSSA q.toSSA :=
  (ExitLe.eqv (unpack_roundTrip_proof p)).trans
    ((ExitLe.unpack ((CodeLe.iff_valid _ _).mpr ((valid_iff_encode p q).mp hv))).trans
      (ExitLe.eqv (unpack_roundTrip_proof q).symm))

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
