module

public import Silmaril.SSA.OuterSoundness.Thms

/-! New inversion and partial validity tests for Neel Krishnaswami's *ssa-v2*,
concurrent model §5.12 and Lean comparison §4 items 12–14.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.ConcurrentAudit.Proofs

open Nom SepAlg Ref
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : Model A S W} {T : ThrModel I} {Γ : Ctx S} {k : S.LTy} {L : LTyR T.parts Γ k}
  {E : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {r : CTm T Γ k .reg} {μ : Mode}
  {P : CAssn T Γ} {ε : E.E Γ} {γ : I.env Γ} {q : LPart A W T.Fml}

private def allowed (μ : Mode) : CTm T Γ k .reg → Prop
  | .acquire .. | .release .. => False
  | .join .. => μ = .part
  | _ => True

private theorem fewer (a : allowed .tot r) : allowed .part r := by
  cases r <;> first | exact trivial | exact a | rfl

private theorem unweak {B : S.Ty} (h : allowed μ (r.wk (A := B))) : allowed μ r := by
  cases r <;> exact h

private theorem absent_left {p q t : LPart A W T.Fml}
    (j : Join p q t) (no : t.2 = .none) : p.2 = .none := by
  rcases j.2 with h | h
  · exact h.1
  · exact h.2.symm.trans no

private def claim : CJudg T E → Prop
  | .reg μ _ r P _ => ∀ γ q, q ∈ P.sat γ → q.2 = .none → allowed μ r
  | _ => True

private theorem step {c : CRule} (s : CStep Sg E Ax claim c (.reg μ L r P ε)) :
    claim (.reg μ L r P ε) := by
  intro γ q mem no
  cases s with
  | conseq _ h sub => exact h γ q (sub γ mem) no
  | frameReg _ h _ =>
    obtain ⟨a, _, ha, _, j⟩ := mem
    exact h γ a ha (absent_left j no)
  | roInv _ h _ _ _ _ =>
    obtain ⟨a, _, ha, _, j⟩ := mem
    exact h γ a ha.1 (absent_left j no)
  | forgetReg h => exact fewer (h γ q mem no)
  | exReg _ h =>
    obtain ⟨x, hx⟩ := mem
    exact unweak (h (γ, x) q hx no)
  | or _ a b => exact mem.elim (fun ha => a γ q ha no) (fun hb => b γ q hb no)
  | narrowReg _ h _ => exact h γ q mem no
  | subEffectReg _ h _ => exact h γ q mem no
  | thenReg _ h _ => exact h γ q mem no
  | eqEffectReg _ h _ _ => exact h γ q mem no
  | join => rfl
  | release =>
    obtain ⟨_, _, ⟨_, _, ⟨_, _, obs, _, i⟩, _, j⟩, _, k⟩ := mem
    cases obs.2.symm.trans (absent_left i (absent_left j (absent_left k no)))
  | acquire | acquire1 | joinTotal =>
    obtain ⟨_, _, ⟨_, _, obs, _, i⟩, _, j⟩ := mem
    cases obs.2.symm.trans (absent_left i (absent_left j no))
  | _ => trivial

private theorem necessary {j : CJudg T E} (h : CDer Sg E Ax j) : claim j := by
  refine CDerOn.induction_step (motive := claim) ?_ (cDer_iff_on.mp h)
  intro c j _ hs
  cases j with
  | reg => exact step (CStep.mono (Y := claim) (fun _ h => h.2) hs)
  | lab | eqReg | eqLab => trivial

theorem acquire_needs_obs {v : Tm S .pure Γ (.base T.lck)}
    (h : CDer Sg E Ax (.reg μ L (.acquire v r) P ε)) (mem : q ∈ P.sat γ) : q.2 ≠ Obs.none := by
  exact necessary h γ q mem

theorem release_needs_obs {v : Tm S .pure Γ (.base T.lck)}
    (h : CDer Sg E Ax (.reg μ L (.release v r) P ε)) (mem : q ∈ P.sat γ) : q.2 ≠ Obs.none := by
  exact necessary h γ q mem

theorem total_join_needs_obs {v : Tm S .pure Γ (.base T.tid)}
    (h : CDer Sg E Ax (.reg .tot L (.join v r) P ε)) (mem : q ∈ P.sat γ) : q.2 ≠ Obs.none := by
  intro no
  cases necessary h γ q mem no

theorem total_acquire_valid_needs_obs {v : Tm S .pure Γ (.base T.lck)}
    (h : CValidRegT L (.acquire v r) P) (mem : q ∈ P.sat γ) : q.2 ≠ Obs.none := by
  intro no
  have safe := h γ q mem _ Finset.subset_union_left Finset.subset_union_right 0 ∅ (.inl no)
  rw [CTm.den_acquire] at safe
  obtain ⟨cl, _, _, _, lt, _⟩ := (Machine.SafeDTot.unfold safe).acquire _ _ rfl
  exact not_lt_of_ge (bot_le : (0 : WithTop ℕ) ≤ _) (lt trivial).1

theorem total_join_valid_needs_obs {v : Tm S .pure Γ (.base T.tid)}
    (h : CValidRegT L (.join v r) P) (mem : q ∈ P.sat γ) : q.2 ≠ Obs.none := by
  intro no
  have safe := h γ q mem _ Finset.subset_union_left Finset.subset_union_right 0 ∅ (.inl no)
  rw [CTm.den_join] at safe
  obtain ⟨_, _, _, lt, _⟩ := (Machine.SafeDTot.unfold safe).join _ _ rfl
  exact not_lt_of_ge (bot_le : (0 : WithTop ℕ) ≤ _) (lt trivial).1

open SSA.Std OuterSoundness DeterministicRule

variable {Δ : Ctx sig} (v : Tm sig .pure Δ (.base .lck)) (R : FmlIn (thr A) Δ)

theorem roundTrip_partial :
    CValidReg (unitExit (thr A) Δ) (roundTrip v) (lockA 1 one_pos (le_refl 1) v R) ∧
    CEffReg (effSem A) (unitExit (thr A) Δ) (roundTrip v) (lockA 1 one_pos (le_refl 1) v R) Fx.none := by
  refine ⟨?_, fun π h => by cases π <;> exact h.elim⟩
  intro γ q mem D hg hq
  let o := Obs.obs ⊤ ∅
  have inWhole : (q.1, o) ∈ (whole v R).sat γ :=
    ⟨(q.1, o), emp, ⟨(emp, o), q, ⟨rfl, rfl⟩, mem, join_comm (join_emp _), by rw [mem.2]; exact join_emp o⟩,
      rfl, join_emp _⟩
  exact (OuterSoundness.region (roundTrip_eq v R)).1 γ (q.1, o) inWhole D hg hq

theorem roundTrip_not_typed (γ : (model A).env Δ) (ε : (eff A).E Δ) (μ : Mode) :
    ¬ CDer (specs A) (eff A) (ax A) (.reg μ (unitExit (thr A) Δ) (roundTrip v)
      (lockA 1 one_pos (le_refl 1) v R) ε) := by
  intro h
  exact acquire_needs_obs h (γ := γ) (q := (cellAt 1 one_pos (le_refl 1) false v R γ, .none))
    ⟨rfl, rfl⟩ rfl

end SSA.ConcurrentAudit.Proofs
