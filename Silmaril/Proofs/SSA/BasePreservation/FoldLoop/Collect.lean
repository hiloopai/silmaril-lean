module

public import Silmaril.Proofs.SSA.BasePreservation.FoldLoop.Close

/-! Generation leaves one rule, a meet of alternatives or a hidden argument.
Collect one loop certificate through all three cases. -/

public section

namespace SSA.BasePreservation.FoldLoop.Proofs
open Ref Nom SSA.Std BaseStructure BaseStructure.Standard

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l i k : sig.LTy}
  {S : Specs (model N)} {m : Mode} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
  {s : RTm (model N) Γ l (.lab i)} {t : RTm (model N) Γ (.prod i k) (.lab k)}

local notation "E" => HeapTypicality.effects N
local macro "ok" : term => `(by unfold NoReplace; decide)

private def any (N : Type) [DecidableEq N] [Infinite N] : Rank N .part where
  sort := .unit
  rel _ _ := True
  perm _ _ _ := id
  wf h := by cases h

private theorem loop {c : Rule} (hc : c.isStr = false)
    (h : Step S E (On S E Regular) c (.lab m L (.fix s t) M)) : Ranked S m L s t M := by
  rcases fix_inv hc h with ⟨rfl, K, a, b⟩ | ⟨rfl, O, K, V, ρ, eq, wf, rfl, a, b⟩
  · let R := any N
    refine ⟨R, K, M.wk, erase a, exits (extend (erase b) .unit) ?_, unit_cover M⟩
    rintro ⟨γ, j⟩ (x | x) w hw
    · exact hw
    · change w ∈ ((M.wk (A := R.sort)).lower R.rel R.perm).at (γ, j) x
      rw [LTyR.at_lower R.rel R.perm _ γ j x]
      exact ⟨j, trivial, hw⟩
  · exact ⟨⟨O, ρ, eq, fun _ => wf⟩, K, V, erase a, erase b, fun _ _ => Set.Subset.rfl⟩

private theorem collect {u : RTm (model N) Γ l (.lab k)}
    (h : GenLab S Regular (On S E Regular) m L u M)
    (s : RTm (model N) Γ l (.lab i)) (t : RTm (model N) Γ (.prod i k) (.lab k))
    (eq : u = .fix s t) : Ranked S m L s t M := by
  induction h with
  | rule _ _ hc hs hm hl hv =>
    subst_vars
    obtain ⟨R, K, V, d, b, a⟩ := loop hc hs
    exact ⟨⟨R.sort, R.rel, R.perm, fun h => R.wf (hm h)⟩, K, V, below (exits d hl.sound.1) hm,
      below b hm, trans a hv.sound.1⟩
  | meet _ _ hv ih ik => exact restrict (merge (ih s t eq) (ik s t eq)) hv.sound.1
  | ex _ hv ih =>
    subst_vars
    exact restrict (close (ih s.wk t.wk rfl)) hv.sound.1

theorem of_loop (d : On S E Regular (.lab m L (.fix s t) M)) : Ranked S m L s t M :=
  collect (regular_gen (heap_structural N).some d) s t rfl

theorem check (p : Ranked S m L s t M) : Bare S m L (.fix s t) M := by
  obtain ⟨R, K, V, d, b, a⟩ := p
  apply inputs _ a
  unfold Bare at d b ⊢
  simp only [LTyR.seq_prod, ← LTyR.seq_wk, LTyR.lower_seq] at b
  rw [LTyR.ex_seq]
  cases m with
  | tot => exact .fixTotal ok R.rel R.perm (R.wf rfl) d b
  | part =>
    exact .fix ok d (.exLab ok (.narrowLab ok b (.prod (SubD.refl _) (SubD.ex_wk_lower R.rel R.perm _))))

end SSA.BasePreservation.FoldLoop.Proofs
