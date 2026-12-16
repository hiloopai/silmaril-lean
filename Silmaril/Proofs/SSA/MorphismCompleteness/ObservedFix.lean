module

public import Silmaril.Proofs.SSA.MorphismCompleteness.Guard

/-! Neel Krishnaswami's C3. The fix rules on terms, including the well-founded variant rule. -/

@[expose] public section

namespace Silmaril.SSA.MorphismCompleteness.Counter.Proofs

open _root_.SSA Ref Nom
open scoped Conservativity.Uniformity

variable {Γ : Ctx sig} {l k j i : sig.LTy} (γ : model.env Γ)
    (s : RTm model Γ l (.lab k)) (t : RTm model Γ (.prod k j) (.lab j))

theorem beta :
    see (.fix s t) γ = see (t.ssubst (.pair s (.fix s t))) γ := by
  funext x
  rw [see_stoup]
  simp only [compose, see]
  rw [Obs.unroll, Obs.assoc]
  apply Obs.bind_congr
  rintro (y | b) _
  · exact Obs.ret_bind ..
  · rfl

theorem natural (u : RTm model Γ k (.lab i)) (v : RTm model Γ (.prod i j) (.lab j)) :
    see (.fix (u.ssubst s) v) γ =
      see (.fix s (v.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) γ := by
  funext x
  simp only [see, see_stoup, compose]
  rw [← Obs.assoc, Obs.natural]
  rfl

theorem diagonal (v : RTm model Γ (.prod (.prod k j) j) (.lab j)) :
    see (.fix s (.fix .stoup v)) γ = see (.fix s (v.ssubst (.pair .stoup (.snd .stoup)))) γ := by
  funext x
  simp only [see, see_stoup, compose, Obs.bind_ret]
  rw [Obs.diagonal]
  rfl

variable {s t} {K : LTyR model Γ k} {M : LTyR model Γ j} {M' : LTyR model Γ i}

theorem cong_fix {s' t'} (ht : TypLab (.prod K M) t M)
    (hs : LabSame K s s') (he : LabSame M t t') : LabSame M (.fix s t) (.fix s' t') := by
  intro γ x hx
  let I := fun a => PUnit.unit ∈ M.at γ a
  have inv (a b) (ha : I a) (e : Obs.back (see t γ) a b) : I b := lab_post ht ha e
  simp only [see]
  rw [← Obs.iter_congr inv (he γ) hx]
  apply Obs.bind_congr
  rintro y ⟨a, r, p⟩
  exact hs γ y (lab_post ht (Obs.star_inv (I := I) inv hx r) p)

theorem unique {O : sig.Ty} {V : LTyR model (O :: Γ) j} {u : RTm model Γ l (.lab j)}
    (ρ : model.ty O → model.ty O → Prop) (e : ∀ (π : FinPerm ℕ) m n, ρ m n → ρ (π • m) (π • n))
    (wf : WellFounded ρ) (ht : TypLab (.prod K.wk (V.lower ρ e)) t.wk V)
    (hu : LabSame V.ex u (t.ssubst (.pair s u))) : LabSame V.ex u (.fix s t) := by
  intro γ x hx
  rw [LTyR.at_ex] at hx
  obtain ⟨n, hn⟩ := hx
  induction n using wf.induction generalizing x with
  | h n ih =>
    have hm : PUnit.unit ∈ V.ex.at γ x := by rw [LTyR.at_ex]; exact ⟨n, hn⟩
    rw [hu γ x hm, beta γ s t, see_stoup, see_stoup]
    apply Obs.bind_congr
    rintro (y | a) r
    · rfl
    · have step : (see t.wk (γ, n) x).out (.inr a) := by rwa [see_wk]
      have q : PUnit.unit ∈ (V.lower ρ e).at (γ, n) a := lab_post ht hn step
      rw [LTyR.at_lower] at q
      obtain ⟨m, p, q⟩ := q
      exact ih m p a q

theorem sim {u : RTm model Γ (.prod k i) (.lab i)} {h : RTm model Γ i (.lab j)}
    {m n : Mode} {φ ψ χ : Fx}
    (guard : χ.det ∨ (φ.det ∧ ψ.nb))
    (dt : Der specs (Grades.blind model) (.lab m ((LTyR.prod K M).set .one) t (M.set φ)))
    (du : Der specs (Grades.blind model) (.lab n ((LTyR.prod K M').set .one) u (M'.set ψ)))
    (dh : Der specs (Grades.blind model) (.lab .tot (M'.set .one) h (M.set χ)))
    (sq : EqLab (.prod K M') (left t h) (h.ssubst u) M) (eq : LabSame M (left t h) (h.ssubst u)) :
    LabSame M (.fix s t) (h.ssubst (.fix s u)) := by
  intro γ x hx
  rw [see_stoup]
  simp only [compose, see]
  rw [guarded dt du dh sq guard eq hx, Obs.assoc]

end Silmaril.SSA.MorphismCompleteness.Counter.Proofs
