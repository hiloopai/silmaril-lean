module

public import Silmaril.SSA.HavocDerivations.Cover.Thms
public import Silmaril.SSA.HavocDerivations.Response.Thms
import Silmaril.Proofs.SSA.HavocDerivations.Local

/-! # Eliminating the two cuts in the pinned commute-local derivation -/

public section

namespace SSA.HavocDerivations

open Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ}
  {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)} {e : Tm sig .pure Γ ((specs 𝔸).sp f).G}
  {r : CTm (thr 𝔸) (sig.etrg f :: Γ) k .reg} {ε : Fx}

/-- Use the pinned commute-local derivation on two total local prefixes.
The fork transfers the formula for Q and the join returns emp. -/
theorem formula_exhale (φ : FmlIn (thr 𝔸) Γ) (rep : φ.assn = liftA T Q)
    (h : D (.reg .part L.wk r ((liftA T ((spec f).postAt v e)).star F.wk) ε)) :
    D (.eqReg true L (.exhale .unit Q.wk (CTm.op f v r).wk)
      (.op f v (.exhale .unit Q.wk.wk r.wk)) (input Q ((spec f).preAt v e) F)) :=
  Proofs.formula_exhale φ rep h

end SSA.HavocDerivations
