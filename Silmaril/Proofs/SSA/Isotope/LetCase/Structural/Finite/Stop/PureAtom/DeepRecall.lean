module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SegSpec
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Recall

/-! # Recalling a pure key at any depth below its case

- **`tree_recall_left`, `tree_recall_right`.** Under `case e`, the whole
  continuation, an arbitrary control tree with any number of intervening
  cases and request binders, is natively its one-round pruning with `e`
  known as `inl` or `inr` of the payload. Every later repeat of `e` is
  specialized by typed contraction; requests stay in place. The equality is
  for the enclosing case, which binds the key.
- **`seg_recall_left`, `seg_recall_right`.** For a continuation that is a
  request followed by a later fixed test tree with lawful residuals, the
  pruned continuation reads back as the request followed by `spec` of the
  tree. A repeat anywhere in the tree, including below fresh later cases,
  is specialized. Surviving keys avoid the recalled key, and residuals stay
  `ok` (`SegSpecProofs.spec_avoid`, `spec_ok`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepRecallProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open TreeRepeatProofs (liftK known_left_typed known_right_typed)
open TreePruneProofs (shape_left shape_right)
open ControlNormalProofs (rnd rndF termP termQ termP_nil termP_termQ termQ_rnd)
open TestBasisProofs (toCtl toCtlF toCtl_term toCtl_opsOK)
open DeepSegProofs (Lawful)
open SegSpecProofs (spec spec_term)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

variable {n : Nat} {Γ : BoundCtx (Ty α) n} {f g : Φ} {A B C : Ty α}

/-- **Recall at any depth, `inl` side.** -/
theorem tree_recall_left (hf : IsPure pe f) (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Γ (instrSrc (τ := Ty α) f)) (l : ControlTree Φ (Γ.snoc A)) (F : l.Fill C)
    (hl : l.OpsOK pe) {R : Tm Empty Φ (n + 1)} (tR : HasType Φ Γ₀ (Γ.snoc B) R C) :
    Equiv pe Γ₀ Γ (.case (.op f arg.term) (l.term F) R)
      (.case (.op f arg.term)
        ((rnd l [(branchKey f arg A, .inl (.bv 0))]).term
          (rndF l [(branchKey f arg A, .inl (.bv 0))] F)) R) C := by
  have N := ControlNormalProofs.nodeP_left (pe := pe) hf htrg arg l F (Kn := [])
    (fun _ h => by cases h) tR
  rw [show liftK A ([] : List (Query Φ Γ × Tm Empty Φ n)) = [] from rfl, termP_nil] at N
  have hK := known_left_typed htrg arg (Kn := []) (fun _ h => by cases h)
  have hS := shape_left htrg arg (Kn := []) (fun _ h => by cases h)
  exact N.trans (Equiv.case (.refl (opDerivation htrg arg.derivation).toHasType)
    ((termP_termQ l F hK hl).trans (termQ_rnd l F hK hS)) (.refl tR))

/-- **Recall at any depth, `inr` side.** -/
theorem tree_recall_right (hf : IsPure pe f) (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Γ (instrSrc (τ := Ty α) f)) (r : ControlTree Φ (Γ.snoc B)) (F : r.Fill C)
    (hr : r.OpsOK pe) {L : Tm Empty Φ (n + 1)} (tL : HasType Φ Γ₀ (Γ.snoc A) L C) :
    Equiv pe Γ₀ Γ (.case (.op f arg.term) L (r.term F))
      (.case (.op f arg.term) L
        ((rnd r [(branchKey f arg B, .inr (.bv 0))]).term
          (rndF r [(branchKey f arg B, .inr (.bv 0))] F))) C := by
  have N := ControlNormalProofs.nodeP_right (pe := pe) hf htrg arg r F (Kn := [])
    (fun _ h => by cases h) tL
  rw [show liftK B ([] : List (Query Φ Γ × Tm Empty Φ n)) = [] from rfl, termP_nil] at N
  have hK := known_right_typed htrg arg (Kn := []) (fun _ h => by cases h)
  have hS := shape_right htrg arg (Kn := []) (fun _ h => by cases h)
  exact N.trans (Equiv.case (.refl (opDerivation htrg arg.derivation).toHasType) (.refl tL)
    ((termP_termQ r F hK hr).trans (termQ_rnd r F hK hS)))

variable {K : LeafKit Φ C}

private theorem req_seg_term {Θ : BoundCtx (Ty α) n} (g : Φ) (a : Symbol Θ (instrSrc (τ := Ty α) g))
    (T : TestTree Φ (Θ.snoc (instrTrg (τ := Ty α) g)) (Θ.snoc (instrTrg (τ := Ty α) g)))
    (F : T.LFill K) :
    (ControlTree.req g a (toCtl T (BoundCtx.Renaming.id _))).term
        (toCtlF T (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _) (T.toFillL K F)) =
      .let₁ (.op g a.term) (T.term (BoundCtx.Renaming.id _) (T.toFillL K F)) := by
  change Tm.let₁ (.op g a.term) ((toCtl T (BoundCtx.Renaming.id _)).term
    (toCtlF T (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _) (T.toFillL K F))) = _
  rw [toCtl_term T (BoundCtx.Renaming.id _) _ _ (fun _ => rfl)]
  exact congrArg (Tm.let₁ _) (Tm.rename_id _)

private theorem req_seg_rnd (hK : Lawful K) {Θ : BoundCtx (Ty α) n} (g : Φ)
    (a : Symbol Θ (instrSrc (τ := Ty α) g))
    (T : TestTree Φ (Θ.snoc (instrTrg (τ := Ty α) g)) (Θ.snoc (instrTrg (τ := Ty α) g)))
    (F : T.LFill K) (Kn : List (Query Φ Θ × Tm Empty Φ n)) :
    (rnd (ControlTree.req g a (toCtl T (BoundCtx.Renaming.id _))) Kn).term
        (rndF (ControlTree.req g a (toCtl T (BoundCtx.Renaming.id _))) Kn
          (toCtlF T (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _) (T.toFillL K F))) =
      .let₁ (.op g a.term)
        ((spec K T (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _) (liftK _ Kn) F).1.term
          (BoundCtx.Renaming.id _)
          ((spec K T (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _) (liftK _ Kn) F).1.toFillL K
            (spec K T (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _) (liftK _ Kn) F).2)) := by
  change Tm.let₁ (.op g a.term) ((rnd (toCtl T (BoundCtx.Renaming.id _)) (liftK _ Kn)).term
    (rndF (toCtl T (BoundCtx.Renaming.id _)) (liftK _ Kn)
      (toCtlF T (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _) (T.toFillL K F)))) = _
  rw [spec_term hK]

/-- **Recalling into a later segment, `inl` side.** Under `case e of inl x`,
a request `r ← g(a)` followed by a later test tree is natively the request
followed by the tree specialized at `e ↦ inl x`, weakened across the reply.
-/
theorem seg_recall_left (hK : Lawful K) (hf : IsPure pe f)
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) (arg : Symbol Γ (instrSrc (τ := Ty α) f))
    (a : Symbol (Γ.snoc A) (instrSrc (τ := Ty α) g))
    (T : TestTree Φ ((Γ.snoc A).snoc (instrTrg (τ := Ty α) g)) ((Γ.snoc A).snoc (instrTrg (τ := Ty α) g)))
    (F : T.LFill K) (hT : T.TestsPure pe) (hg : ¬ IsPure pe g) {R : Tm Empty Φ (n + 1)}
    (tR : HasType Φ Γ₀ (Γ.snoc B) R C) :
    Equiv pe Γ₀ Γ
      (.case (.op f arg.term) (.let₁ (.op g a.term) (T.term (BoundCtx.Renaming.id _) (T.toFillL K F))) R)
      (.case (.op f arg.term) (.let₁ (.op g a.term)
        ((spec K T (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _)
            (liftK _ [(branchKey f arg A, .inl (.bv 0))]) F).1.term (BoundCtx.Renaming.id _)
          ((spec K T (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _)
            (liftK _ [(branchKey f arg A, .inl (.bv 0))]) F).1.toFillL K
            (spec K T (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _)
              (liftK _ [(branchKey f arg A, .inl (.bv 0))]) F).2))) R) C := by
  have E := tree_recall_left (pe := pe) hf htrg arg (ControlTree.req g a (toCtl T (BoundCtx.Renaming.id _)))
    (toCtlF T (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _) (T.toFillL K F))
    ⟨hg, toCtl_opsOK T _ hT⟩ tR
  rw [req_seg_term, req_seg_rnd hK] at E
  exact E

/-- **Recalling into a later segment, `inr` side.** -/
theorem seg_recall_right (hK : Lawful K) (hf : IsPure pe f)
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) (arg : Symbol Γ (instrSrc (τ := Ty α) f))
    (a : Symbol (Γ.snoc B) (instrSrc (τ := Ty α) g))
    (T : TestTree Φ ((Γ.snoc B).snoc (instrTrg (τ := Ty α) g)) ((Γ.snoc B).snoc (instrTrg (τ := Ty α) g)))
    (F : T.LFill K) (hT : T.TestsPure pe) (hg : ¬ IsPure pe g) {L : Tm Empty Φ (n + 1)}
    (tL : HasType Φ Γ₀ (Γ.snoc A) L C) :
    Equiv pe Γ₀ Γ
      (.case (.op f arg.term) L (.let₁ (.op g a.term) (T.term (BoundCtx.Renaming.id _) (T.toFillL K F))))
      (.case (.op f arg.term) L (.let₁ (.op g a.term)
        ((spec K T (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _)
            (liftK _ [(branchKey f arg B, .inr (.bv 0))]) F).1.term (BoundCtx.Renaming.id _)
          ((spec K T (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _)
            (liftK _ [(branchKey f arg B, .inr (.bv 0))]) F).1.toFillL K
            (spec K T (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _)
              (liftK _ [(branchKey f arg B, .inr (.bv 0))]) F).2)))) C := by
  have E := tree_recall_right (pe := pe) hf htrg arg (ControlTree.req g a (toCtl T (BoundCtx.Renaming.id _)))
    (toCtlF T (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _) (T.toFillL K F))
    ⟨hg, toCtl_opsOK T _ hT⟩ tL
  rw [req_seg_term, req_seg_rnd hK] at E
  exact E

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepRecallProofs
