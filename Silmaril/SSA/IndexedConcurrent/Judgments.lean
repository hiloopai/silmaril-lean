module

public import Silmaril.SSA.IndexedConcurrent.Retract
public import Silmaril.SSA.Krishnaswami.Conc.Judg.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Judge.Thms

/-!
# Annotated judgments in an ordered dialect

Neel Krishnaswami, *ssa-v2*, `lean/SSA/Ref/Judge.lean` and
`lean/SSA/Conc/Judg.lean`. Only the term operands change.
Label refinements, effect expressions and equality flags are retained.
-/

@[expose] public section

namespace SSA.Indexed

open Ref
open scoped ProdAlg
open Silmaril.SSA.IndexedProducts (Split)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

inductive RJudgment (d : Dialect) (I : Model 𝔸 S W) (𝓔 : EffAlg I) : Type
  /-- `Γ | k : L ⊢ᵐ r : P ! ε` -/
  | reg (m : Mode) {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r : RControl d I Γ l .reg) (P : Assn I Γ)
      (ε : 𝓔.E Γ)
  /-- `Γ | k : L ⊢ᵐ t : M` -/
  | lab (m : Mode) {Γ : Ctx S} {l k : S.LTy} (L : LTyR I Γ l) (t : RControl d I Γ l (.lab k))
      (M : LTyR I Γ k)
  /-- `Γ | k : L ⊢ r = r' : P` -/
  | eqReg {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RControl d I Γ l .reg) (P : Assn I Γ)
  /-- `Γ | k : L ⊢ t = t' : M` -/
  | eqLab {Γ : Ctx S} {l k : S.LTy} (L : LTyR I Γ l) (t t' : RControl d I Γ l (.lab k))
      (M : LTyR I Γ k)

namespace RJudgment

variable {E : EffAlg I}

def expand : RJudgment d I E → Judg I E
  | .reg μ L r P ε => .reg μ L r.expand P ε
  | .lab μ L t K => .lab μ L t.expand K
  | .eqReg L r r' P => .eqReg L r.expand r'.expand P
  | .eqLab L t t' K => .eqLab L t.expand t'.expand K

def quote (d : Dialect) : Judg I E → RJudgment d I E
  | .reg μ L r P ε => .reg μ L (RControl.quote d r) P ε
  | .lab μ L t K => .lab μ L (RControl.quote d t) K
  | .eqReg L r r' P => .eqReg L (RControl.quote d r) (RControl.quote d r') P
  | .eqLab L t t' K => .eqLab L (RControl.quote d t) (RControl.quote d t') K

@[simp] theorem expand_quote (d : Dialect) (j : Judg I E) : (quote d j).expand = j := by
  cases j <;> simp only [expand, quote, RControl.expand_quote]

def split (d : Dialect) : Split (RJudgment d I E) (Judg I E) :=
  ⟨expand, quote d, expand_quote d⟩

end RJudgment

inductive CJudgment (d : Dialect) (T : ThrModel I) (𝓔 : CEffAlg T) : Type
  /-- `Γ | k : L ⊢ᵐ r : P ! ε` -/
  | reg (μ : Mode) {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) (r : CControl d T Γ l .reg)
      (P : CAssn T Γ) (ε : 𝓔.E Γ)
  /-- `Γ | k : L ⊢ᵐ t : M` -/
  | lab (μ : Mode) {Γ : Ctx S} {l k : S.LTy} (L : LTyR T.parts Γ l) (t : CControl d T Γ l (.lab k))
      (M : LTyR T.parts Γ k)
  /-- `Γ | k : L ⊢ r = r' : P` -/
  | eqReg (b : Bool) {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) (r r' : CControl d T Γ l .reg)
      (P : CAssn T Γ)
  /-- `Γ | k : L ⊢ t = t' : M` -/
  | eqLab (b : Bool) {Γ : Ctx S} {l k : S.LTy} (L : LTyR T.parts Γ l)
      (t t' : CControl d T Γ l (.lab k)) (M : LTyR T.parts Γ k)

namespace CJudgment

variable {E : CEffAlg T}

def expand : CJudgment d T E → CJudg T E
  | .reg μ L r P ε => .reg μ L r.expand P ε
  | .lab μ L t K => .lab μ L t.expand K
  | .eqReg b L r r' P => .eqReg b L r.expand r'.expand P
  | .eqLab b L t t' K => .eqLab b L t.expand t'.expand K

def quote (d : Dialect) : CJudg T E → CJudgment d T E
  | .reg μ L r P ε => .reg μ L (CControl.quote d r) P ε
  | .lab μ L t K => .lab μ L (CControl.quote d t) K
  | .eqReg b L r r' P => .eqReg b L (CControl.quote d r) (CControl.quote d r') P
  | .eqLab b L t t' K => .eqLab b L (CControl.quote d t) (CControl.quote d t') K

@[simp] theorem expand_quote (d : Dialect) (j : CJudg T E) : (quote d j).expand = j := by
  cases j <;> simp only [expand, quote, CControl.expand_quote]

def split (d : Dialect) : Split (CJudgment d T E) (CJudg T E) :=
  ⟨expand, quote d, expand_quote d⟩

end CJudgment

end SSA.Indexed
