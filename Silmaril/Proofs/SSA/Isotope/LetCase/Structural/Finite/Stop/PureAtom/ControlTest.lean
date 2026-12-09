module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTest.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree

/-! # Different test trees below a shared control tree

At a leaf, the two programs' test trees are replayed natively into one
common basis, the union of their keys (`basis_keys`). The basis lives at
the leaf's own entry context, so the replay is segment-local. Prefix
requests stay in place: none is moved, pinned or replayed.

The control-tree induction carries its path-compatible premise to the leaf
(`leaf_reflect`).
- The premise moves to the replayed programs, since the replay is native.
- For each admissible model at a separated environment, the path pins are
  folded into a compatible model (`build`), where the premise holds.
- The basis keys avoid the weakened path keys. The hoisted bodies are
  product-calling, and their effects do not consult the choice. So leaf
  agreement away from the pins (`leaf_agree`) transfers the runs back to
  the original model.
- `lists_reflect_runs` then reflects the two replayed programs.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTestProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumTreeProofs (tail compat Distinct build leaf_agree separated_tail)
open TestTreeProofs (hoist hoist_typed hoist_equiv termB_prodCalls keys_spec slotOf slotOf_spec
  slotOf_some)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem env_snoc_eta {n : Nat} {Γ : BoundCtx (Ty α) n} {X : Ty α}
    (ρ : BoundEnv (CVal α Φ) (Γ.snoc X)) : ρ = BoundEnv.snoc (tail ρ) (ρ 0) :=
  funext (Fin.cases rfl (fun _ => rfl))

/-- **Shared basis with its keys.** As `TestTree.shared_basis`, and every
basis query is a key of one of the two trees. -/
theorem basis_keys {d : Nat} {Δ : BoundCtx (Ty α) d} (T T' : TestTree Φ Δ Δ) {C : Ty α}
    (F : T.Fill C) (F' : T'.Fill C) (hP : T.TestsPure pe) (hP' : T'.TestsPure pe)
    (hF : T.BodiesOK pe F) (hF' : T'.BodiesOK pe F') :
    ∃ (m : Nat) (q : Fin m → Query Φ Δ) (b b' : Tm Empty Φ (d + m)),
      (∀ i, q i ∈ T.keys ∨ q i ∈ T'.keys) ∧
      (∀ i, IsPure pe (q i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (q i).op)) ∧
      HasType Φ Γ₀ (answerCtx Δ q) b C ∧ HasType Φ Γ₀ (answerCtx Δ q) b' C ∧
      ProdCalls (α := α) pe b ∧ ProdCalls (α := α) pe b' ∧
      Equiv pe Γ₀ Δ (T.term (BoundCtx.Renaming.id Δ) F) (bindQueries q b) C ∧
      Equiv pe Γ₀ Δ (T'.term (BoundCtx.Renaming.id Δ) F') (bindQueries q b') C := by
  let L := T.keys ++ T'.keys
  let q : Fin L.length → Query Φ Δ := fun i => L.get i
  have cover : ∀ k ∈ L, slotOf q k ≠ none := fun k hk =>
    slotOf_some q (List.mem_iff_get.mp hk)
  have hmem : ∀ i, q i ∈ T.keys ∨ q i ∈ T'.keys := fun i => List.mem_append.mp (List.get_mem L i)
  have hq : ∀ i, IsPure pe (q i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (q i).op) := fun i => by
    rcases hmem i with h | h
    · exact keys_spec T hP _ h
    · exact keys_spec T' hP' _ h
  exact ⟨L.length, q, hoist q (slotOf q) T F, hoist q (slotOf q) T' F', hmem, hq,
    hoist_typed q _ (slotOf_spec q) T F, hoist_typed q _ (slotOf_spec q) T' F',
    termB_prodCalls (slotOf q) T _ _ _ F hF (fun k h => cover k (List.mem_append_left _ h)),
    termB_prodCalls (slotOf q) T' _ _ _ F' hF' (fun k h => cover k (List.mem_append_right _ h)),
    hoist_equiv q _ (slotOf_spec q) (fun i => (hq i).1) T F,
    hoist_equiv q _ (slotOf_spec q) (fun i => (hq i).1) T' F'⟩

/-- **Leaf reflection for different test trees.** -/
theorem leaf_reflect (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (P : TreePath Φ Γ) (hd : Distinct P) {C : Ty α} (L L' : TestLeaf Φ Γ C) (hL : L.OK pe P)
    (hL' : L'.OK pe P)
    (h : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe P ch ρ →
        mrun (choiceModel pe ch) L.derivation ρ = mrun (choiceModel pe ch) L'.derivation ρ) :
    AbortEquiv pe Γ₀ Γ L.term L'.term C := by
  obtain ⟨m, q, b, b', hmem, hq, tb, tb', hb, hb', E, E'⟩ :=
    basis_keys L.tests L'.tests L.fill L'.fill hL.1 hL'.1 hL.2.1 hL'.2.1
  obtain ⟨db⟩ := Derivation.ofHasType tb
  obtain ⟨db'⟩ := Derivation.ofHasType tb'
  have R := ReplyQueryProofs.choiceRuns_of_abortEquiv L.derivation (bindDerivation q db) (.equiv E)
  have R' := ReplyQueryProofs.choiceRuns_of_abortEquiv L'.derivation (bindDerivation q db')
    (.equiv E')
  have avoid : ∀ i, q i ∉ P.keys ∧ IsPure pe (q i).op := fun i => by
    refine ⟨?_, (hq i).1⟩
    rcases hmem i with h | h
    · exact hL.2.2 _ h
    · exact hL'.2.2 _ h
  have runs : ChoiceRuns pe (bindDerivation q db) (bindDerivation q db') := fun ch htot ρ sep => by
    obtain ⟨ch', htot', hc, hag⟩ := build P hd ch htot ρ sep
    have run := (R ch' htot' ρ sep).symm.trans ((h ch' htot' ρ sep hc).trans (R' ch' htot' ρ sep))
    exact (leaf_agree P htot ρ sep hag q avoid db hb).symm.trans
      (run.trans (leaf_agree P htot ρ sep hag q avoid db' hb'))
  have core := ReplyQueryProofs.lists_reflect_runs hps q q (fun i => (hq i).1) (fun i => (hq i).2)
    (fun i => (hq i).1) (fun i => (hq i).2) db db' hb hb' runs
  have N : AbortEquiv pe Γ₀ Γ _ _ C := .equiv E
  have N' : AbortEquiv pe Γ₀ Γ _ _ C := .equiv E'.symm
  exact N.trans (core.trans N')

/-- **Control-tree reflection with different test trees at the leaves.** -/
theorem test_reflect (hps : PureSum (α := α) (Φ := Φ) pe) : {n : Nat} →
    {Γ : BoundCtx (Ty α) n} → (P : TreePath Φ Γ) → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F F' : T.TestFill C) → Distinct P → T.KeysOK pe P → T.TestOK pe P F → T.TestOK pe P F' →
    (∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe P ch ρ →
        mrun (choiceModel pe ch) (T.testDerivation F) ρ =
          mrun (choiceModel pe ch) (T.testDerivation F') ρ) →
    AbortEquiv pe Γ₀ Γ (T.testTerm F) (T.testTerm F') C
  | _, _, P, .leaf, _, F, F', hd, _, hF, hF', h => leaf_reflect hps P hd F F' hF hF' h
  | _, _, P, .node f arg htrg l r, _, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hf, hnew, hkl, hkr⟩ := hk
    obtain ⟨hFl, hFr⟩ := hF
    obtain ⟨hFl', hFr'⟩ := hF'
    have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
    have left := test_reflect hps (P.left f arg htrg) l F.1 F'.1 ⟨hnew, hd⟩ hkl hFl hFl' (by
      intro ch htot ρ sep hc
      obtain ⟨hc, hpin⟩ := hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot
        ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
      rw [env_snoc_eta ρ]
      exact (SumPayloadProofs.mrun_query_inl htrg arg (l.testDerivation F.1)
        (r.testDerivation F.2) (tail ρ) pinned).symm.trans
        (run.trans (SumPayloadProofs.mrun_query_inl htrg arg (l.testDerivation F'.1)
          (r.testDerivation F'.2) (tail ρ) pinned)))
    have right := test_reflect hps (P.right f arg htrg) r F.2 F'.2 ⟨hnew, hd⟩ hkr hFr hFr' (by
      intro ch htot ρ sep hc
      obtain ⟨hc, hpin⟩ := hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot
        ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
      rw [env_snoc_eta ρ]
      exact (SumPayloadProofs.mrun_query_inr htrg arg (l.testDerivation F.1)
        (r.testDerivation F.2) (tail ρ) pinned).symm.trans
        (run.trans (SumPayloadProofs.mrun_query_inr htrg arg (l.testDerivation F'.1)
          (r.testDerivation F'.2) (tail ρ) pinned)))
    exact Refinement.case (Refinement.refl (opDerivation htrg arg.derivation).toHasType) left right
  | _, _, P, .req g a t, _, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hg, hkt⟩ := hk
    have child := test_reflect hps (P.req _) t F F' hd hkt hF hF' (by
      intro ch htot ρ sep hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      change mrun _ (.let₁ (.op (f := g) a.derivation) (t.testDerivation F)) (tail ρ) =
        mrun _ (.let₁ (.op (f := g) a.derivation) (t.testDerivation F')) (tail ρ) at run
      rw [ReplyQueryProofs.mrun_request hg, ReplyQueryProofs.mrun_request hg] at run
      rw [env_snoc_eta ρ]
      exact ReplyQueryProofs.pending_cancel run (ρ 0))
    exact ReplyQueryProofs.request_congr a child
  | _, _, P, .pair g a htrg t, _, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hg, hkt⟩ := hk
    have child := test_reflect hps ((P.req _).req _) t F F' hd hkt hF hF' (fun ch htot ρ sep hc =>
      ControlTreeProofs.pair_child hg a htrg _ _ ρ
        (h ch htot (tail (tail ρ)) (separated_tail (separated_tail sep)) hc))
    exact ControlTreeProofs.pair_congr a htrg child
  | _, _, P, .sum g a htrg l r, _, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hg, hkl, hkr⟩ := hk
    have left := test_reflect hps (P.req _) l F.1 F'.1 hd hkl hF.1 hF'.1
      (fun ch htot ρ sep hc => ControlTreeProofs.sum_left hg a htrg _ _ _ _ ρ
        (h ch htot (tail ρ) (separated_tail sep) hc))
    have right := test_reflect hps (P.req _) r F.2 F'.2 hd hkr hF.2 hF'.2
      (fun ch htot ρ sep hc => ControlTreeProofs.sum_right hg a htrg _ _ _ _ ρ
        (h ch htot (tail ρ) (separated_tail sep) hc))
    exact ControlTreeProofs.sum_congr a htrg left right

/-- **Completeness with different test trees below a shared control tree.** -/
theorem test_iff (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (T : ControlTree Φ Δ) {C : Ty α} (F F' : T.TestFill C) (hk : T.KeysOK pe .root)
    (hF : T.TestOK pe .root F) (hF' : T.TestOK pe .root F') :
    AbortEquiv pe Γ₀ Δ (T.testTerm F) (T.testTerm F') C ↔
      ValidAt pe (T.testDerivation F) (T.testDerivation F') :=
  ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => test_reflect hps .root T F F' trivial hk hF hF'
    (fun _ htot ρ _ _ => SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ)⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTestProofs
