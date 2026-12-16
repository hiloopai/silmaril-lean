module

public import Silmaril.SSA.AssertionCompleteness.Targets.Defs

public section

namespace Silmaril.SSA.AssertionCompleteness.Proofs

open _root_.SSA SepAlg
variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Ref.Model N S W} {Γ : Ctx S} {l : S.LTy} {sg : Ref.Specs I} {e : Ref.EffAlg I}

theorem fragment_mono {f g : S.EOp → Prop} {a b : Prop} {p : S.CTy}
    (hab : a → b) (hfg : ∀ op, f op → g op) (t : LTm S Γ l p) :
    fragment a f t → fragment b g t := by
  induction t <;> simp only [fragment] <;> aesop

theorem split_eq {L : Ref.LTyR I Γ l} {r s : Ref.RTm I Γ l .reg}
    (P : Ref.Assn I Γ) (tests : List (Ref.Assn I Γ)) :
    Ref.Der sg e (.eqReg L r s P) ↔
      ∀ q ∈ splits P tests, Ref.Der sg e (.eqReg L r s q) := by
  induction tests generalizing P with
  | nil => simp [splits]
  | cons t ts ih =>
    rw [splits, List.forall_mem_append, ← ih, ← ih]
    constructor
    · exact fun h => ⟨h.conseqEq (fun _ _ hw => hw.1), h.conseqEq (fun _ _ hw => hw.1)⟩
    · rintro ⟨a, b⟩
      apply (a.orEq b).conseqEq
      intro γ w hw
      exact (em (w ∈ t.sat γ)).imp (fun h => ⟨hw, h⟩) (fun h => ⟨hw, h⟩)

variable {A : S.Ty} {P : Ref.Assn I Γ} {Q : Ref.Assn I (A :: Γ)} {φ : Fx}
    {v u : Tm S .pure Γ A}

private theorem safe_jump_iff :
    Ref.ValidReg .part (.arr A Q φ) (.app .stoup v) P .none ↔ P.Entails (Q.subst v) := by
  rw [Ref.validReg_none_iff]
  constructor
  · intro h γ w hw
    obtain ⟨w', hj, hm⟩ := (h γ).exits (Ref.LTyR.supports_post _ γ) hw (join_emp w)
      (Machine.Exits.ret (I.val v γ) w) (by simp)
    have : w' = w := join_cancel hj (join_emp w)
    subst w'
    exact hm
  · intro h γ
    exact Machine.Triple.ret (Ref.LTyR.supports_post _ γ) (h γ)

theorem jumps_iff :
    Ref.EqReg (.arr A Q φ) (.app .stoup v) (.app .stoup u) P ↔
      P.Entails (Q.subst v) ∧ ∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val u γ := by
  rw [Ref.EqReg, safe_jump_iff, safe_jump_iff]
  constructor
  · rintro ⟨hv, _, eq⟩
    refine ⟨hv, fun γ ⟨w, hw⟩ => ?_⟩
    have h := eq γ w hw emp w (join_emp w)
    change I.M.out (Tree.ret (I.val v γ)) w = I.M.out (Tree.ret (I.val u γ)) w at h
    rw [Machine.out_ret, Machine.out_ret] at h
    have hh := Option.some.inj (Set.singleton_injective (Option.some.inj h))
    exact (Prod.mk.inj (Nom.Res.eq_of_mk_eq_mk_empty hh).1).1
  · rintro ⟨hv, eq⟩
    refine ⟨hv, fun γ w hw => ?_, fun γ w hw _ _ _ => ?_⟩
    · change w ∈ Q.sat (γ, I.val u γ)
      rw [← eq γ ⟨w, hw⟩]
      exact hv γ hw
    · simp only [Ref.RTm.den, eq γ ⟨w, hw⟩]

theorem jumps_complete (h : Ref.EqReg (.arr A Q φ) (.app .stoup v) (.app .stoup u) P) :
    Ref.Der sg e (.eqReg (.arr A Q φ) (.app .stoup v) (.app .stoup u) P) := by
  have typed (x : Tm S .pure Γ A) (hx : P.Entails (Q.subst x)) :
      Ref.Der sg e (.reg .part (.arr A Q .one) (.app .stoup x) P e.one) :=
    (Ref.Der.app .stoup x (Fx.one_le _)).conseq hx
  let j : Ref.RTm I (A :: Γ) (.arr A) .reg := .app .stoup (.var .z)
  have subst (x : Tm S .pure Γ A) : j.subst₁ x = .app .stoup x := by
    simp only [j, Ref.RTm.subst₁, Ref.RTm.subst, Tm.subst, Subst.cons, Tm.up_pure]
  have ht (x : Tm S .pure Γ A) (hx : P.Entails (Q.subst x)) :
      Ref.Der sg e (.reg .part (.arr A Q .one) (j.subst₁ x) P e.one) := by
    rw [subst]
    exact typed x hx
  have he := Ref.Der.rewrite j (jumps_iff.mp h).2
    (ht v (safe_jump_iff.mp h.1)) (ht u (safe_jump_iff.mp h.2.1))
  rw [subst, subst] at he
  exact he.effEq rfl

end Silmaril.SSA.AssertionCompleteness.Proofs
