module

import Silmaril.SSA.KrishnaswamiJudgRuns.Thms
import Silmaril.SSA.KrishnaswamiLoopRuns.Conc.EqPoolRuns.Thms

/-! Silmaril examples using Neel Krishnaswami’s judgments and two SC run relations. -/

namespace SSA.Designated.Ref

open _root_.SSA.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model 𝔸 B W}
  {T : ThrModel I.toInterpretation N} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg}
  {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T} {E : EqSemRuns T}

-- The change of safety reading preserves the effect of the original judgment.
example {j : CJudg T 𝓔} (h : j.Valid Es) : j.ValidRuns Es :=
  h.validRuns

-- A total typing still requires the total triple.
example (ε : 𝓔.E Γ) :
    (CJudg.reg .tot L r P ε : CJudg T 𝓔).SafeRuns ↔ CValidRegT L r P :=
  Iff.rfl

-- Only the predicates requested by the effect are needed. Transport goes
-- from the right side of the equation to the left.
example (hW : NomSepAlg.W1 𝔸 W) {δ : Fx} (hk : ∀ π, δ.has π → E.KeepsEffAt Es π)
    (heq : CEqRegRuns E L r r' P) (heff : CEffReg Es L r' P δ) :
    (scRuns T).ValidReg L r P ∧ CEffReg Es L r P δ :=
  ⟨heq.left, CEffReg.of_eq_at_runs hW hk heq heff⟩

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

-- Specialize one node rule to the concrete observation-based pool relation.
example {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure ξ.ctx (.base T.tid)}
    (h : PoolRelRuns.Reg L r r' (Q.assn.star F)) :
    PoolRelRuns.Reg L (.join v r) (.join v r') ((handle v.lg Q).star F) :=
  CEqRegRuns.join (E := EqSemRuns.pool T hE hI hW hL) hE hW hI hL h

-- Every run equality implies the coarse relation, using just safety and symmetry.
example {X : Type} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' : T.Tr X}
    {p : Part 𝔸 W T.Fml} (h : E.Rel Q Sp D c c' p) :
    (EqSemRuns.ofValid T hE hI hW hL).Rel Q Sp D c c' p :=
  ⟨E.safe h, E.safe (E.symm h)⟩

-- These three laws use the coarse relation. No start witness is required here.
example :
    let V := EqSemRuns.ofValid T hE hI hW hL
    V.Sat Es 𝓔 Ax false ∧ V.DetSound Es ∧ V.Unif :=
  ⟨EqSemRuns.Sat.mono (EqSemRuns.ofValid_sat hE hI hW hL Es true),
    EqSemRuns.ofValid_detSound hE hI hW hL Es, EqSemRuns.ofValid_unif hE hI hW hL⟩

-- Use the lifted operation specifications of the moded safety relation.
variable {Sg : Specs I.toInterpretation}

example (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (j : CJudg T 𝓔) :
    let M : SSA.Specified.Ref.Safety.Moded T Sg.lift :=
      SSA.Specified.Ref.scRunsSafety hE hI hW hL hSg
    (SSA.Specified.Ref.CJudg.SafeIn M j ∧ j.Eff Es) ↔ j.ValidRuns Es :=
  and_congr_left' (CJudg.safeIn_scRuns hE hI hW hL hSg j)

-- This is the law case with premises from a restricted derivation. Use its
-- induction hypotheses to reindex the law. No change of calculus is needed.
example {R : Bool → CRuleD16 → Prop} {b : Bool} {Ty : CJudg T 𝓔 → Prop}
    (hSat : E.Sat Es 𝓔 Ax b) (hl : SSA.RunOrder.Ref.CLaw 𝓔 Ax Ty b L r r' P)
    (ht : ∀ j, Ty j → SSA.RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R j)
    (ih : ∀ j, SSA.RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R j → j.ValidRuns Es)
    (hv : (scRuns T).ValidReg L r P) (hv' : (scRuns T).ValidReg L r' P) :
    CEqRegRuns E L r r' P :=
  hSat (hl.mono fun j hj => ih j (ht j hj)) hv hv'

end SSA.Designated.Ref
