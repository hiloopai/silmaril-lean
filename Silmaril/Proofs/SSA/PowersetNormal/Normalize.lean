module

public import Silmaril.SSA.PowersetNormal.Defs

/-! # Reconstructing one finite typing tree from the requirement transformer -/

public section

namespace Silmaril.SSA.PowersetNormal.Proofs

open _root_.SSA AssertionPowerset PowersetC1.Finite

variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S}
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy}
    {I : Type} {U : Pred C I Γ P} {Q : Pred C I Γ (.lab L)}

theorem typing {t : LTm S Γ L P} (h : Normal C t U Q) : Typing C t U Q := by
  induction h with
  | stoup sub => exact .conseq (.stoup _) sub le_rfl
  | top => exact .top _ _
  | fst _ sub ih => exact .conseq (.fst ih) sub le_rfl
  | snd _ sub ih => exact .conseq (.snd ih) sub le_rfl
  | pair _ _ sub left right => exact .conseq (.pair left right) sub le_rfl
  | lam _ sub ih => exact .conseq (.lam ih) sub le_rfl
  | app v _ sub ih => exact .conseq (.app v ih) sub le_rfl
  | let_ v _ ih => exact .let_ v ih
  | letpair v _ ih => exact .letpair v ih
  | case v _ _ left right => exact .case v left right
  | abort v => exact .abort v
  | op a _ sub ih => exact .conseq (.existsGhost (.op a ih)) sub le_rfl
  | slet _ _ left right => exact .slet left right
  | fix _ _ sub left right => exact .conseq (.fix left right) sub le_rfl

variable (G : Ghosts C) (f : S.EOp) (v : Tm S .pure Γ (S.esrc f))
    (r : Reg S (S.etrg f :: Γ) L)

theorem op_post : (opWitness C G f v r Q).post ≤ need C r (extend (fun ij => Q ij.1)) := by
  rintro ⟨i, e⟩ ⟨γ, y⟩ ⟨⟩ w ⟨a, g, ha, hg, j⟩
  exact hg y ⟨a, g, ha, rfl, j⟩

theorem op_pre : need C (.op f v r) Q ≤ hide C (opWitness C G f v r Q).pre := by
  rintro i γ ⟨⟩ w ⟨e, F, ⟨a, g, ha, hg, j⟩, next⟩
  let ξ := G.atInput f (C.interp.interpP v γ)
  obtain ⟨b, rfl⟩ := ξ.surjective e
  refine Set.mem_iUnion.mpr ⟨b, a, g, ha, ?_, j⟩
  rintro y z ⟨k, _, hk, rfl, jk⟩
  exact next y ⟨k, _, hk, hg, jk⟩

theorem normalize (G : Ghosts C) (t : LTm S Γ L P) (hle : U ≤ need C t Q) : Normal C t U Q := by
  induction t generalizing I with
  | stoup => exact .stoup hle
  | top => exact .top
  | fst t it => exact .fst (it (Q := Q) le_rfl) hle
  | snd t it => exact .snd (it (Q := Q) le_rfl) hle
  | pair t s it is =>
    refine .pair (it (Q := Q) le_rfl) (is (Q := Q) le_rfl) ?_
    intro i γ x
    cases x <;> apply hle
  | lam r it => exact .lam (it (Q := extend Q) le_rfl) hle
  | app t v it => exact .app v (it (Q := Q) le_rfl) hle
  | let_ v r it =>
    refine .let_ v (it ?_)
    rintro i ⟨γ, y⟩ ⟨⟩ w ⟨h, eq⟩
    change C.interp.interpP v γ = y at eq
    subst y
    exact hle i γ .unit h
  | letpair v r it =>
    refine .letpair v (it ?_)
    rintro i ⟨⟨γ, a⟩, b⟩ ⟨⟩ w ⟨h, eq⟩
    have hh := hle i γ .unit h
    change w ∈ C.need r ((γ, (C.interp.interpP v γ).1), (C.interp.interpP v γ).2) .unit (Q i γ) at hh
    rw [eq] at hh
    exact hh
  | case v r s ir is =>
    refine .case v (ir ?_) (is ?_)
    all_goals
      rintro i ⟨γ, y⟩ ⟨⟩ w ⟨h, eq⟩
      have hh := hle i γ .unit h
      simp only [need, Spec.need, Spec.eval_case, eq] at hh
      exact hh
  | abort v => exact .abort v
  | op f v r ir =>
    exact .op (opWitness C G f v r Q) (ir (op_post G f v r)) (hle.trans (op_pre G f v r))
  | slet s t is it =>
    refine .slet (is (Q := Q) le_rfl) (it ?_)
    intro i γ x
    have h := hle i γ x
    simp only [need, Spec.need, Spec.eval_slet] at h
    exact h
  | fix s t is it =>
    let K := need C s Q
    let V := fun i γ a => Req.loop (C.need t γ) a (K i γ)
    refine .fix (V := V) (is (Q := Q) le_rfl) (it ?_) hle
    exact fun i γ a => (Req.loop_fix (C.need t γ) (K i γ) a).le

end Silmaril.SSA.PowersetNormal.Proofs
