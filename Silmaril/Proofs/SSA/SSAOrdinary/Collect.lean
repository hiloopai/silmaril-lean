module

public import Silmaril.Proofs.SSA.SSAOrdinary.Atomic
public import Silmaril.Proofs.SSA.SSAOrdinary.Normalize

/-! Typing and equality for every resolution of the accumulator rules. -/

public section

namespace SSA.Ord.Paper.Proofs

variable {named : Bool} {S : Sig} {Γ L M N : Ctx S} {A B : S.Ty} {ε : Eff}

private theorem append_basic {W : Blocks S Γ L N} {U : Blocks S Γ (N ++ L) M}
    (h : ∀ ⦃A⦄ i, BasicForm named (W (A := A) i)) (g : ∀ ⦃A⦄ i, BasicForm named (U (A := A) i))
    (j : Var (M ++ N) B) : BasicForm named (appendGroup W U j) := by
  unfold appendGroup
  refine Var.appCases M (motive := fun j =>
    BasicForm named (Rgn.catBlocks (fun _ i => (W i).lren (Ren.appR M)) U j)) ?_ ?_ j
  · intro x
    rw [Rgn.catBlocks_appL, basic_lren]
    exact g x
  · intro x
    rw [Rgn.catBlocks_appR, basic_lren, basic_lren]
    exact h x

private theorem arms_basic {s : Rgn S (A :: Γ) L} {t : Rgn S (B :: Γ) L}
    (hs : BasicForm named s) (ht : BasicForm named t) {C : S.Ty} (i : Var [A, B] C) : BasicForm named (arms s t i) := by
  cases i with
  | z => exact (basic_lren _ _).mpr hs
  | s i =>
    cases i with
    | z => exact (basic_lren _ _).mpr ht
    | s i => exact nomatch i

theorem collect_basic {r : Rgn S Γ (N ++ L)} {W : Blocks S Γ L N} {s : Rgn S Γ L}
    (c : Collect S N r W s) (h : NormalForm named r) (g : ∀ ⦃A⦄ i, BasicForm named (W (A := A) i)) :
    BasicForm named s := by
  induction c with
  | term ht => exact ⟨ht, g⟩
  | let_ _ _ ih | letpair _ _ ih =>
    exact ⟨h.1, ih h.2 fun _ i => (basic_ren _ _).mpr (g i)⟩
  | case_ _ _ _ ih ik =>
    have hs := ih (anf_normal _) (fun _ i => nomatch i)
    have ht := ik (anf_normal _) (fun _ i => nomatch i)
    refine ⟨(term_lren _ _).mpr ⟨h.1, rfl, rfl⟩, ?_⟩
    exact fun _ j => append_basic g (fun _ i => arms_basic hs ht i) j
  | wh _ _ ih ik =>
    exact ik ((normal_lren _ _).mpr h.1)
      fun _ j => append_basic g (fun _ i => ih i (anf_normal _) (fun _ x => nomatch x)) j

/-- The two fresh blocks can be inlined and then removed. -/
private theorem branch_eqv (e : Tm S ε Γ (.sum A B))
    (r : Rgn S (A :: Γ) L) (s : Rgn S (B :: Γ) L) :
    Rgn.Eqv (.wh [A, B] (branch e) (arms r s)) (.case e r s) := by
  refine (Rgn.wh_case _ _ _ _).trans (Rgn.Eqv.case_congr _ ?_ ?_)
  · refine (Rgn.cfg_beta₁ (.z : Var [A, B] A) (.var .z) _).trans ?_
    exact (Rgn.Eqv.wh_congr (Rgn.let_var_wk _) (fun _ _ => .refl _)).trans (Rgn.wh_dead _ _)
  · refine (Rgn.cfg_beta₁ (.s .z : Var [A, B] B) (.var .z) _).trans ?_
    exact (Rgn.Eqv.wh_congr (Rgn.let_var_wk _) (fun _ _ => .refl _)).trans (Rgn.wh_dead _ _)

private theorem finish {r s : Rgn S Γ L} (h : Rgn.Eqv s (.wh [] (anf r) empty)) :
    Rgn.Eqv s r :=
  h.trans ((Rgn.wh_nil _ _).trans (anf_eqv r))

theorem collect_eqv {r : Rgn S Γ (N ++ L)} {W : Blocks S Γ L N} {s : Rgn S Γ L}
    (c : Collect S N r W s) : Rgn.Eqv s (.wh N r W) := by
  induction c with
  | term => exact .refl _
  | let_ a _ ih => exact (Rgn.Eqv.let_congr a ih).trans (Rgn.wh_let _ _ _).symm
  | letpair a _ ih => exact (Rgn.Eqv.letpair_congr a ih).trans (Rgn.wh_letpair _ _ _).symm
  | case_ a _ _ ih ik =>
    refine (Rgn.wh_fuse_a _ _ _).symm.trans (Rgn.Eqv.wh_congr ?_ (fun _ _ => .refl _))
    exact (branch_eqv a _ _).trans (Rgn.Eqv.case_congr a (finish ih) (finish ik))
  | wh _ _ ih ik =>
    refine ik.trans ((Rgn.wh_fuse_a _ _ _).symm.trans (Rgn.Eqv.wh_congr ?_ (fun _ _ => .refl _)))
    exact Rgn.Eqv.wh_congr (.refl _) (fun _ i => finish (ih i))

end SSA.Ord.Paper.Proofs
