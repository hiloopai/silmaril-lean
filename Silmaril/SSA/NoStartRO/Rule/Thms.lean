module

public import Silmaril.SSA.NoStartRO.Exit.Thms
public import Silmaril.SSA.NoStartRO.Rule.Defs
public import Silmaril.SSA.TotalRuns.Hereditary.Thms
import Silmaril.Proofs.SSA.NoStartRO.Rule

/-! Independent semantic read-only laws for Neel Krishnaswami's SC
total relations. Neither the rule table nor the meaning of totality changes. -/

public section

namespace SSA.NoStartRO

open _root_.SSA.Ref _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P J F : CAssn T Γ}

/-- The original hereditary premise suffices for the stronger pointwise
conclusion. Only unstartable entries in the intersection need extra evidence. -/
theorem strengthen_below
    (hw : NomSepAlg.W1 A W) (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (localAct : ∀ a, I.mach.LocalAct a) (indep : ∀ γ x, NoLockset (L.at γ x))
    (valid : (scTotCl T).ValidReg L r P)
    (ro : ∀ γ q, q ∈ P.sat γ → ∀ D, supp γ ⊆ D → supp q.1 ⊆ D → Pool.RoR I.Mt T.sem D (r.den γ) q.1)
    (unfit : AdmitsReturn L P J) (φ : Fx) :
    (scTotBelow T).ValidReg (((L.and J).star F).seq φ) r ((P.and J).star F) :=
  Proofs.strengthen_below hw he hi localAct indep valid ro unfit φ

/-- Hereditary strengthening with an arbitrary separating frame. -/
theorem strengthen
    (hw : NomSepAlg.W1 A W) (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (localAct : ∀ a, I.mach.LocalAct a) (indep : ∀ γ x, NoLockset (L.at γ x))
    (valid : (scTotCl T).ValidReg L r P)
    (ro : ∀ γ q, q ∈ P.sat γ → ∀ D, supp γ ⊆ D → supp q.1 ⊆ D → Pool.RoR I.Mt T.sem D (r.den γ) q.1)
    (unfit : AdmitsReturn L P J) (φ : Fx) :
    (scTotCl T).ValidReg (((L.and J).star F).seq φ) r ((P.and J).star F) :=
  fun γ => scTotBelow_validAt_cl (strengthen_below hw he hi localAct indep valid ro unfit φ γ)

/-- For an invariant that determines the part at a fixed token, an
empty-frame conclusion forces the exit condition wherever the input has
reserved deposits and admits a level test that disables every wait. -/
theorem admitsReturn_of_strengthened {φ : Fx}
    (exactJ : ∀ γ q u, q ∈ J.sat γ → u ∈ J.sat γ → q.2 = u.2 → q = u)
    (domain : ∀ γ q, q ∈ P.sat γ → q ∈ J.sat γ → ¬ Pool.HasStart I.sig (I.lab l) T.sem ∅ q.1 →
      Reserved T.sem q.1 ∧ ∃ m O, q.2.Allows m O ∧ ∀ R, ¬ Below (T.lvl R) m O)
    (valid : (scTotCl T).ValidReg (((L.and J).star .emp).seq φ) r ((P.and J).star .emp)) :
    AdmitsReturn L P J :=
  Proofs.admitsReturn_of_strengthened exactJ domain valid

/-- Under these hypotheses the local return test characterizes validity
for every frame, even if the original precondition admits impossible starts. -/
theorem strengthen_iff
    (hw : NomSepAlg.W1 A W) (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (localAct : ∀ a, I.mach.LocalAct a) (indep : ∀ γ x, NoLockset (L.at γ x))
    (valid : (scTotCl T).ValidReg L r P)
    (ro : ∀ γ q, q ∈ P.sat γ → ∀ D, supp γ ⊆ D → supp q.1 ⊆ D → Pool.RoR I.Mt T.sem D (r.den γ) q.1)
    (exactJ : ∀ γ q u, q ∈ J.sat γ → u ∈ J.sat γ → q.2 = u.2 → q = u)
    (domain : ∀ γ q, q ∈ P.sat γ → q ∈ J.sat γ → ¬ Pool.HasStart I.sig (I.lab l) T.sem ∅ q.1 →
      Reserved T.sem q.1 ∧ ∃ m O, q.2.Allows m O ∧ ∀ R, ¬ Below (T.lvl R) m O)
    (φ : Fx) :
    (∀ F : CAssn T Γ, (scTotCl T).ValidReg (((L.and J).star F).seq φ) r ((P.and J).star F)) ↔
      AdmitsReturn L P J :=
  ⟨fun h => admitsReturn_of_strengthened exactJ domain (h .emp),
    fun h _ => strengthen hw he hi localAct indep valid ro h φ⟩

end SSA.NoStartRO
