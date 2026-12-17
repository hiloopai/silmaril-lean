module

public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelowRo.Thms
public import Silmaril.SSA.UniformTotal.Invariant.Thms
import Silmaril.Proofs.SSA.TotalClosureBounds.Invariant

/-! Independent Silmaril proofs for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/total-runs.md` §10.5 at
`60339516e2b6f1faa0aac140207081adfca4c53e`. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.TotalBounds

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {Post : PostL T l} {s D : Finset A} {c : T.Tr (I.lab l)} {q : LPart A W T.Fml}
  {P J F : Set (LPart A W T.Fml)}

/-- A witness serving each reservation at one holding gives Krishnaswami's
pointwise closure. Run validity at the original reservation follows under W1. -/
theorem pointwise_below (hw : NomSepAlg.W1 A W) (h : Pointwise Post s c P) :
    (SSA.Ref.scTotBelow T).ValidAt Post s c P :=
  Proofs.Closure.pointwise_below hw h

/-- Recover a return at the original reservation. Compatibility of the
entry token with held locks lets the exit post inspect the lockset. -/
theorem recover_below_held (hw : NomSepAlg.W1 A W) (free : ∀ f v, v ∈ T.sem f → NoHeld v)
    (h : (SSA.Ref.scTotBelow T).safe Post D c q) (st : HasStart I.sig (I.lab l) T.sem D q.1)
    (ro : RoR I.Mt T.sem D c q.1)
    (ok : q.2 = Obs.none ∨ ∃ m O, q.2.Allows m O ∧ HeldInv T.lvl q.1 O) :
    ∃ x, LeRet I.Mt T.sem D c (Tree.ret x) q.1 ∧ q ∈ Post x :=
  Proofs.Closure.recover_below_held hw free h st ro ok

/-- For a read-only subject at compatible holdings with starts, extra
witness names and choosing a fresh tree at each reservation add no power. -/
theorem below_iff_pointwise_held (hw : NomSepAlg.W1 A W) (free : ∀ f v, v ∈ T.sem f → NoHeld v)
    (ok : ∀ q ∈ P, q.2 = Obs.none ∨ ∃ m O, q.2.Allows m O ∧ HeldInv T.lvl q.1 O)
    (ro : ∀ q ∈ P, RoR I.Mt T.sem (s ∪ supp q.1) c q.1)
    (fit : ∀ q ∈ P, HasStart I.sig (I.lab l) T.sem (s ∪ supp q.1) q.1) :
    (SSA.Ref.scTotBelow T).ValidAt Post s c P ↔ Pointwise Post s c P :=
  Proofs.Closure.below_iff_pointwise_held hw free ok ro fit

/-- Starting with a witness that may know extra names, obtain one return
tree per strengthened holding that works at every supporting reservation. -/
theorem below_pointwise_held (hw : NomSepAlg.W1 A W) (free : ∀ f v, v ∈ T.sem f → NoHeld v)
    (h : (SSA.Ref.scTotBelow T).ValidAt Post s c P)
    (ok : ∀ q ∈ P ∩ J, q.2 = Obs.none ∨ ∃ m O, q.2.Allows m O ∧ HeldInv T.lvl q.1 O)
    (ro : ∀ q ∈ P ∩ J, RoR I.Mt T.sem (s ∪ supp q.1) c q.1)
    (fit : ∀ q ∈ P ∩ J, HasStart I.sig (I.lab l) T.sem (s ∪ supp q.1) q.1) :
    Pointwise (T := T) (fun x => star (Post x ∩ J) F) s c (star (P ∩ J) F) :=
  Proofs.Closure.below_pointwise_held hw free h ok ro fit

/-- The region inference of §10.5 with the compatibility test on the
original holding, at a model whose formula parts contain no held lock. -/
theorem below_roInv_held {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg}
    {P J F : CAssn T Γ} {δ : Fx} (hw : NomSepAlg.W1 A W)
    (free : ∀ f v, v ∈ T.sem f → NoHeld v)
    (ok : ∀ γ q, q ∈ (P.and J).sat γ → q.2 = Obs.none ∨
      ∃ m O, q.2.Allows m O ∧ HeldInv T.lvl q.1 O)
    (fit : ∀ γ q, q ∈ (P.and J).sat γ → HasStart I.sig (I.lab l) T.sem (supp γ ∪ supp q.1) q.1)
    (h : (SSA.Ref.scTotBelow T).ValidReg L r P) (effect : V4b3f8f5b.SC.CEffRegR L r P δ)
    (ro : δ.ro) (φ : Fx) :
    (SSA.Ref.scTotBelow T).ValidReg (((L.and J).star F).seq φ) r ((P.and J).star F) :=
  Proofs.Closure.below_roInv_held hw free ok fit h effect ro φ

end SSA.Pool.TotalBounds
