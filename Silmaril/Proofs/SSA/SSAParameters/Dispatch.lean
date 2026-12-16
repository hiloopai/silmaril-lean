module

public import Silmaril.SSA.SSAParameters.Dispatch.Defs

/-! Sending a tag and its environment through a fresh block parameter. -/

public section

namespace SSA.Parameters.Proofs

variable {S : Sig} {Γ Δ L : Ctx S} {n : Nat} {A : S.Ty} {ε : Eff} (c : Table S L A n)

theorem invoke_pack (i : Fin n) (v : Tm S .pure Γ (c.env i)) (a : Tm S .pure Γ A) :
    Rgn.Eqv (c.invoke (c.pack i v) a) (.br (c.target i) (.pair v a)) := by
  refine (Indexed.Lex.cases_inj _ i v _).trans ((Rgn.let_beta _ _).trans (.of_eq ?_))
  simp only [Rgn.subst₁, Rgn.subst, Tm.subst, Subst.cons, Tm.up_pure]
  exact congrArg (fun z => Rgn.br (c.target i) (.pair v z)) (a.subst₁_wk v)

theorem invoke_subst (f : Tm S ε Γ c.code) (a : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (c.invoke f a).subst σ = c.invoke (f.subst σ) (a.subst σ) := by
  unfold Table.invoke
  rw [Indexed.Lex.cases_subst]
  simp only [Rgn.subst, Tm.subst, Subst.lift, Tm.up_pure, Tm.subst_wk]

theorem pass_eqv (f : Tm S .pure Γ c.code) (a : Tm S .pure Γ A) :
    Rgn.Eqv (c.pass f a) (c.invoke f a) := by
  let r : Rgn S (c.code :: Γ) L := c.invoke (.var (ε := .pure) .z) a.wk
  let W := Rgn.Blocks.one (r.lren Ren.wk)
  refine (Rgn.cfg_beta₁ (N := [c.code]) .z f W).trans ?_
  refine (Rgn.wh_dead (.let_ f r) W).trans ((Rgn.let_beta f r).trans (.of_eq ?_))
  unfold r Rgn.subst₁
  rw [invoke_subst]
  simp only [Tm.subst, Subst.cons, Tm.up_pure]
  exact congrArg (c.invoke f) (a.subst₁_wk f)

theorem invokeVal_rgn (f : Ord.Val S Γ c.code) (a : Ord.Val S Γ A) :
    Rgn.Eqv (c.invokeVal f a).rgn (c.invoke f.tm a.tm) := by
  refine (Indexed.Ord.cases_rgn _ _ _).trans (.of_eq ?_)
  simp only [Ord.Tmr.rgn, Ord.Val.tm, Ord.Val.tm_ren, Table.invoke]

end SSA.Parameters.Proofs
