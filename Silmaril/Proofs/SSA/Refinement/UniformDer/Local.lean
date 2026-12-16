module

public import Silmaril.SSA.Refinement.UniformDer.Local.Defs
public import Silmaril.SSA.Refinement.UniformDer.Base.Thms

/-!
# Reflecting the square for local loop bodies

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
  {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {t' : CTm T Γ ξ (.prod k m') (.lab m')}

namespace Proofs

theorem reflect_lab {u v : CTm T Γ ξ l (.lab m)}
    (empty : AdmitsEmpty M)
    (a : ∀ γ x, Machine.Acts (I.Mt.LocalNode T.Fml) (u.den γ x))
    (b : ∀ γ x, Machine.Acts (I.Mt.LocalNode T.Fml) (v.den γ x))
    (eq : CEqLab (EqSem.pool T he hi hw hl) L u v M) :
    CEqLab (EqSem.ofTEq T he hi hw) L u v M := by
  intro γ x q hq D hD hp
  obtain ⟨o, ho⟩ := empty γ x q hq
  have hp' : supp (𝔸 := A) ((q.1.1, emp) : Part A W T.Fml) ⊆ D := by
    rw [supp_prod, supp_emp, Finset.union_empty]
    rw [supp_prod] at hp
    exact Finset.subset_union_left.trans hp
  have run := eq γ x _ ho D hD hp'
  have safe := eq γ x q hq D hD hp
  refine ⟨(fun _ _ sub _ h => ⟨h.1, h.2.trans sub⟩), monotone_const, ?_⟩
  exact Refinement.UniformDer.reflect hw (Model.mt_equivariant he)
    (Model.mt_noInvent hi hw) T.sem_smul hp (a γ x) (b γ x) safe.1 safe.2.1 run.2.2

theorem reflect_square (empty : AdmitsEmpty M) (pure : h.Pure) (a : t.Local) (b : t'.Local)
    (eq : Square (EqSem.pool T he hi hw hl) K M M' t t' h) :
    Square (EqSem.ofTEq T he hi hw) K M M' t t' h := by
  refine reflect_lab he hi hw hl empty ?_ ?_ eq
  · intro γ x
    rw [CTm.den_ssubst_lab]
    refine (CTm.den_local hl hw t a γ x).bind ?_
    intro y
    cases y with
    | inl z => exact Machine.Acts.ret _ _
    | inr z =>
      change Machine.Acts _ ((h.ssubst (.snd .stoup)).den γ z)
      obtain ⟨e, hr⟩ := pure.isRet γ z
      erw [CTm.den_ssubst_lab, hr, Tree.ret_bind]
      exact Machine.Acts.ret _ _
  · intro γ x
    obtain ⟨e, hr⟩ := pure.isRet γ x
    erw [CTm.den_ssubst_lab, hr, Tree.ret_bind]
    exact CTm.den_local hl hw t' b γ e

end Proofs

end SSA.Designated.Ref.UniformDer
