module

public import Silmaril.SSA.Refinement.UniformDer.Local.Defs
public import Silmaril.SSA.Refinement.UniformDer.Base.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRTEq.Thms
import Silmaril.Proofs.SSA.Refinement.UniformDer.Local

/-!
# Unrestricted change of state for local bodies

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

/-- Recover the full label comparison at its original postcondition. -/
theorem reflect_lab {u v : CTm T Γ ξ l (.lab m)}
    (empty : AdmitsEmpty M)
    (a : ∀ γ x, Machine.Acts (I.Mt.LocalNode T.Fml) (u.den γ x))
    (b : ∀ γ x, Machine.Acts (I.Mt.LocalNode T.Fml) (v.den γ x))
    (eq : CEqLab (EqSem.pool T he hi hw hl) L u v M) :
    CEqLab (EqSem.ofTEq T he hi hw) L u v M :=
  Proofs.reflect_lab he hi hw hl empty a b eq

/-- An outer square on local bodies is already a typed square. -/
theorem reflect_square (empty : AdmitsEmpty M) (pure : h.Pure) (a : t.Local) (b : t'.Local)
    (eq : Square (EqSem.pool T he hi hw hl) K M M' t t' h) :
    Square (EqSem.ofTEq T he hi hw) K M M' t t' h :=
  Proofs.reflect_square he hi hw hl empty pure a b eq

/-- The exit continuation may use threads. Only the two bodies must be local. -/
theorem feedback_local (empty : AdmitsEmpty M) (pure : h.Pure) (a : t.Local) (b : t'.Local)
    (hs : CValidLab L s K) (ht : CValidLab (.prod K M) t M)
    (ht' : CValidLab (.prod K M') t' M') (hh : CValidLab M' h M)
    (eq : Square (EqSem.pool T he hi hw hl) K M M' t t' h) :
    CEqLab (EqSem.ofTEq T he hi hw) L (.fix s t) (h.ssubst (.fix s t')) M :=
  CEqLab.fixUnif he hw (EqSem.ofTEq_unif he hi hw) pure hs ht ht' hh
    (reflect_square he hi hw hl empty pure a b eq)

include hl in
/-- P7 on runs for the actual label judgment. -/
theorem label_runs (h0 : ∀ a w, I.Mt.step a w ≠ some ∅)
    {u v : CTm T Γ ξ l (.lab m)} (e : CEqLab (EqSem.ofTEq T he hi hw) L u v M) :
    ∀ γ x, ∀ q ∈ M.at γ x, ∀ D : Finset A, supp γ ∪ supp x ⊆ D → supp q.1 ⊆ D →
      Pool.EquivRet I.Mt T.sem D (u.den γ x) (v.den γ x) q.1 :=
  fun γ x q had D env part =>
    let a := e γ x q had D env part
    a.2.2.equivR hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
      (Model.mt_noInvent hi hw) T.sem_smul h0 a.1 a.2.1

end SSA.Designated.Ref.UniformDer
