module

public import Silmaril.SSA.Krishnaswami9BA.Conc.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqPoolRoCutLaw.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolLawGoals.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/UnitPred.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}

section FromEff

variable {hE : I.mach.Equivariant} {hI : I.mach.NoInvent} {hW1 : NomSepAlg.W1 𝔸 W}
  {hL : ∀ a, I.mach.LocalAct a} {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
  {q : LPart 𝔸 W T.Fml}

/-- **(c1), for a judgement.**  A typing that is valid in the partial mode, with the predicates of
the model: where its effect has `ro`, `det` or `nb`, the unit of the region has it. -/
theorem Graded.CJudg.unit_of_valid {𝓔 : Graded.CEffAlg T} {ε : 𝓔.E Γ}
    (h : (Graded.CJudg.reg .part L r P ε).Valid (EffSemD16.std hE hI hW1 hL)) {π : Pred}
    (hπ : (𝓔.fx ε).has π) : CUnitReg π r P :=
  CEffReg9BA.unit h.1 h.2 hπ

end FromEff

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

/-- **(d), for a law.**  Each instance of a law that the equality of pools satisfies, with two valid
sides, keeps the predicates of the unit. -/
theorem Graded.CLaw.unit_iff {Es : EffSemD16 I} {𝓔 : Graded.CEffAlg T} {Ax : CAx9BA T} {b : Bool}
    (hSat : (EqSemD16.pool T hE hI hW1 hL).SatGraded Es 𝓔 Ax b)
    (hl : Graded.CLaw 𝓔 Ax (fun j => j.Valid Es) b L r r' P) (hv : CValidReg9BA L r P)
    (hv' : CValidReg9BA L r' P) (π : Pred) : CUnitReg π r P ↔ CUnitReg π r' P :=
  CEqReg9BA.unit_iff hE hI hW1 hL (hSat hl hv hv') π

include hE hI hW1 hL in
/-- **(e), `fork-first`.**  For a child `c` that is local and always ends,
`let a = fork[P, Q] c; (d ; x. join a; r)` has the predicates of the unit of `c ; d ; x. r`. -/
theorem Graded.unit_forkFirst {Es : EffSemD16 I} {𝓔 : Graded.CEffAlg T} {P₀ Φ : CAssnD16 T Γ} {A : S.Ty}
    (P Q : FmlInD16 T Γ) {c : CTm9BA T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTm9BA T Γ ξ (.arr A) .reg) (r : CTm9BA T (A :: Γ) ξ.c l .reg) (hc : c.Local)
    (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : (Graded.CJudg.reg .tot (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc).Valid Es)
    (hv : CValidReg9BA L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀)
    (hv' : CValidReg9BA L (.slet (.lam (CTm9BA.wk (.slet (.lam r) d))) c) P₀) (π : Pred) :
    CUnitReg π (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
        P₀ ↔
      CUnitReg π (.slet (.lam (CTm9BA.wk (.slet (.lam r) d))) c) P₀ :=
  PoolEqAt9BA.unit_iff hv hv' (Graded.poolLaw_forkFirst hE hI hW1 hL P Q d r hc hΦ hent hct hv hv') π

end Laws

end Ref

end SSA
