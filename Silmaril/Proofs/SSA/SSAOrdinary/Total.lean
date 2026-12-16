module

public import Silmaril.Proofs.SSA.SSAOrdinary.Atomic

/-! ANF may introduce lets repeatedly. Count cases and groups first. -/

public section

namespace SSA.Ord.Paper.Proofs

open SSA.Sharing (blockSum rgnSize)

variable {S : Sig} {Γ Δ K L N : Ctx S} {A : S.Ty} {ε : Eff}

private theorem controls_ren (r : Rgn S Γ L) (ρ : Ren Γ Δ) :
    controls (r.ren ρ) = controls r := by
  induction r generalizing Δ <;> simp only [controls, Rgn.ren, *]

private theorem controls_lren (r : Rgn S Γ L) (κ : Ren L K) :
    controls (r.lren κ) = controls r := by
  induction r generalizing K <;> simp only [controls, Rgn.lren, *]

private theorem controls_let (a : Tm S ε Γ A) (r : Rgn S (A :: Γ) L) (h : atomic a) :
    controls (anfLet a r) = controls r := by
  rw [anfLet, name_atom _ _ _ h, controls]

theorem controls_anf (r : Rgn S Γ L) (h : Normal r) : controls (anf r) = controls r := by
  induction r with
  | br _ a => exact controls_let _ _ (isVar_atomic a h)
  | let_ _ _ ih => exact (controls_let _ _ h.1).trans (ih h.2)
  | letpair _ _ ih =>
    rw [anf, controls_let _ _ h.1, controls, controls_ren, ih h.2, controls]
  | case a _ _ ih ik =>
    rw [anf, controls_let _ _ (isVar_atomic a h.1), controls, controls_ren,
      controls_ren, ih h.2.1, ik h.2.2, controls]
  | wh N r W ih ik =>
    have g ⦃A⦄ (i : Var N A) := ik i (h.2 i)
    simp only [anf, controls, ih h.1, g]

private theorem member_le_sum (f : ∀ ⦃A⦄, Var N A → Nat) (i : Var N A) :
    f i ≤ blockSum N f := by
  induction i with
  | z => exact Nat.le_add_right _ _
  | s i ih => exact (ih (fun _ j => f (.s j))).trans (Nat.le_add_left _ _)

private def testTerm : {Γ L : Ctx S} → (r : Rgn S Γ L) → Decidable (Terminator r)
  | _, _, .br _ a => inferInstanceAs (Decidable (isVar a = true))
  | _, _, .case a s t =>
    letI := testTerm s
    letI := testTerm t
    inferInstanceAs (Decidable (isVar a = true ∧ Terminator s ∧ Terminator t))
  | _, _, .let_ .. | _, _, .letpair .. | _, _, .wh .. => isFalse id

/-- Every well-typed ANF input admits an output satisfying the actual
recursive rules, including the second ANF pass on each child. -/
def run (keepCases : Bool) {Γ L N : Ctx S} (r : Rgn S Γ (N ++ L)) (h : Normal r) (W : Blocks S Γ L N) :
    {s // Collect S N r W s} := by
  cases r with
  | br i a => exact ⟨_, .term h⟩
  | let_ a r =>
    obtain ⟨s, hs⟩ := run keepCases r h.2 (fun _ i => (W i).ren Ren.wk.lift)
    exact ⟨_, .let_ a hs⟩
  | letpair a r =>
    obtain ⟨s, hs⟩ := run keepCases r h.2 (fun _ i => (W i).ren (Ren.wk.comp Ren.wk).lift)
    exact ⟨_, .letpair a hs⟩
  | case a s t =>
    letI := testTerm (.case a s t)
    if ht : keepCases = true ∧ Terminator (.case a s t) then
      exact ⟨_, .term ht.2⟩
    else
      obtain ⟨s', hs⟩ := run keepCases (N := []) (anf s) (anf_normal s) empty
      obtain ⟨t', ht⟩ := run keepCases (N := []) (anf t) (anf_normal t) empty
      exact ⟨_, .case_ a hs ht⟩
  | wh M b V =>
    have child ⦃A⦄ (i : Var M A) : {u // Collect S [] (anf (V i)) empty u} :=
      run keepCases (N := []) (anf (V i)) (anf_normal _) empty
    let U : Blocks S Γ (N ++ L) M := fun _ i => (child i).1
    obtain ⟨s, hs⟩ := run keepCases (b.lren (Ren.assocInv M))
      ((normal_lren _ _).mpr h.1) (appendGroup W U)
    exact ⟨s, .wh (fun _ i => (child i).2) hs⟩
termination_by (controls r, rgnSize r)
decreasing_by
  all_goals simp_wf
  all_goals subst_vars
  all_goals simp only [controls, rgnSize, controls_lren]
  all_goals try {apply Prod.Lex.right; omega}
  all_goals apply Prod.Lex.left
  · rw [controls_anf _ h.2.1]; omega
  · rw [controls_anf _ h.2.2]; omega
  · rw [controls_anf _ (h.2 i)]
    have := member_le_sum (fun _ j => controls (V j)) i
    omega
  · omega

end SSA.Ord.Paper.Proofs
