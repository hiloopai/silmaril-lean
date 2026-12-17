module

public import Silmaril.SSA.Refinement.RunUniformity.Stuck.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolUnifEqR.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Paths.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Footprint.Thms
import Silmaril.Proofs.SSA.Refinement.RunUniformity.Typed

/-!
# Feedback for a typed square on runs

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.RunUniformity

open _root_.SSA.Designated.Ref.UniformDer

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

variable (pure : h.Pure) (hs : CValidLab L s K)
  (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
  (hh : CValidLab M' h M) (eq : UniformDer.Square (EqSem.poolR T he hi hw hl) K M M' t t' h)

include he hi hw hl pure hs ht ht' hh eq

omit pure hs ht ht' hh in
/-- Forget the deadlock observation in the round premise alone. -/
theorem forget_square : Square (EqSem.pool T he hi hw hl) K M M' t t' h :=
  Proofs.forget_square he hi hw hl eq

/-- Forward deadlock transfer and all five reverse inclusions.
The exit need not be pure and the map may discard private names. -/
theorem feedback_stuck (γ : I.env Γ) (x : I.lab m) (q : LPart A W T.Fml) (admitX : q ∈ M.at γ x)
    (D : Finset A) (env : supp γ ∪ supp x ⊆ D) (part : supp q.1 ⊆ D) :
    let u := (CTm.fix s t).den γ x
    let v := (h.ssubst (.fix s t')).den γ x
    ShowsStuckS I.Mt T.sem (fun _ => ∅) D u v q.1 ∧ LeRet I.Mt T.sem D v u q.1 :=
  Proofs.feedback_stuck he hi hw hl pure hs ht ht' hh eq γ x q admitX D env part

/-- Under this square on runs, the loop equation on runs holds
exactly when it holds for the four earlier observations. -/
theorem feedback_iff_pool :
    CEqLab (EqSem.poolR T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M ↔
      CEqLab (EqSem.pool T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M :=
  Proofs.feedback_iff_pool he hi hw hl pure hs ht ht' hh eq

end SSA.Designated.Ref.RunUniformity
