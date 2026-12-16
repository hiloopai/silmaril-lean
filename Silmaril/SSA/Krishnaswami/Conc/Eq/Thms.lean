module

public import Silmaril.SSA.Krishnaswami.Conc.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Eq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The equality judgement of the concurrent calculus (notes/concurrent/equations.md §4)

The rules of equality are rules of `CDer` (`Conc/Rules.lean`), at the judgements `.eqReg b L r r' P`
and `.eqLab b L t t' M`.  Here the equations are named as a judgement of their own.

* `CEqJ T`: the two forms of equation, `Γ | k : L ⊢ r = r' : P` and `Γ | k : L ⊢ t = t' : M`.
  `CEqJ.judg b j`: the equation `j` with the flag `b`, as a judgement.
* `CEq Sg 𝓔 Ax b j`: the equation `j` is derivable; without a law of threads and locks if `b` is
  `false`.
* `CDer.law'`: the rule `law`, with the typings that the law has as premises read as derivability.
* `CJudg.thr`, `CDer.thr`, `CEq.thr`: an equation derived without a law of threads is derived.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- The forms of equation. -/
inductive CEqJ (T : ThrModel I) : Type
  /-- `Γ | k : L ⊢ r = r' : P` -/
  | reg {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) (r r' : CTm T Γ l .reg) (P : CAssn T Γ)
  /-- `Γ | k : L ⊢ t = t' : M` -/
  | lab {Γ : Ctx S} {l k : S.LTy} (L : LTyR T.parts Γ l) (t t' : CTm T Γ l (.lab k))
      (M : LTyR T.parts Γ k)

variable {T : ThrModel I} {𝓔 : CEffAlg T}

/-- An equation with its flag, as a judgement. -/
@[reducible] def CEqJ.judg (b : Bool) : CEqJ T → CJudg T 𝓔
  | .reg L r r' P => .eqReg b L r r' P
  | .lab L t t' M => .eqLab b L t t' M

/-- The equations: the judgements of equality that are derivable.  `b` is `true` where the laws
of threads and locks may be used; `CEq Sg 𝓔 Ax false` is "derived without a law of threads"
(decision 23 of notes/lab-assertions-fork.md §9). -/
abbrev CEq (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (b : Bool) (j : CEqJ T) : Prop :=
  CDer Sg 𝓔 Ax (j.judg b)

variable {Sg : Specs I} {Ax : CAx T}

/-- The rule `law`, with the typings that the law has as premises read as derivability. -/
theorem CDer.law' {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ l .reg} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (hl : CLaw 𝓔 Ax (CDer Sg 𝓔 Ax) b L r r' P) (d : CDer Sg 𝓔 Ax (.reg .part L r P ε))
    (d' : CDer Sg 𝓔 Ax (.reg .part L r' P ε')) : CDer Sg 𝓔 Ax (.eqReg b L r r' P) :=
  .law hl (fun _ h => h) d d'

/-- A law is a law where the laws of threads are allowed. -/
theorem CLaw.toTrue {Ty : CJudg T 𝓔 → Prop} {b : Bool} {Γ : Ctx S} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ}
    (h : CLaw 𝓔 Ax Ty b L r r' P) : CLaw 𝓔 Ax Ty true L r r' P := by
  cases b with
  | false => exact h.thr
  | true => exact h

/-- The judgement with the laws of threads allowed: the flag of an equation is set. -/
def CJudg.thr : CJudg T 𝓔 → CJudg T 𝓔
  | .eqReg _ L r r' P => .eqReg true L r r' P
  | .eqLab _ L t t' M => .eqLab true L t t' M
  | j => j

/-- An equation derived without a law of threads is derived. -/
theorem CDer.thr {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) : CDer Sg 𝓔 Ax j.thr := by
  induction h with
  | law hl h₁ h₂ h₃ => exact .law hl.toTrue h₁ h₂ h₃
  | _ => rule_by_tag SSA.Ref.CDer <;> assumption

/-- An equation derived without a law of threads is derived. -/
theorem CEq.thr {j : CEqJ T} (h : CEq Sg 𝓔 Ax false j) : CEq Sg 𝓔 Ax true j := by
  cases j <;> exact CDer.thr h

end Ref

end SSA
