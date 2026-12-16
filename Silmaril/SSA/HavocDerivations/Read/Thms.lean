module

public import Silmaril.SSA.HavocDerivations.Defs
import Silmaril.Proofs.SSA.HavocDerivations.Read

/-! # Forward the read on both sides of the reset -/

public section

namespace SSA.HavocDerivations

open Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {b : Bool}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {l : Tm sig .pure Γ (.base .loc)}
  {w : Tm sig .pure Γ (.base .val)} {r : CTm (thr 𝔸) (.base .val :: Γ) k .reg} {ε : Fx}

/-- The witness of the declared read precondition supplies the read
result. The continuation may use this result and contain thread nodes. -/
theorem read_commute (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.read).postAt l w) F.wk) ε)) :
    D (.eqReg b L (CTm.havoc Q (.op SEOp.read l r)) (.op SEOp.read l (CTm.havoc Q.wk r))
      (input Q (pt l w) F)) :=
  Proofs.read_commute hd h

/-- Absorption at the same split, with only the suffix typing. -/
theorem read_past (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.read).postAt l w) F.wk) ε)) :
    D (.eqReg b L (CTm.havoc Q (.op SEOp.read l (CTm.havoc Q.wk r)))
      (.op SEOp.read l (CTm.havoc Q.wk r)) (input Q (pt l w) F)) :=
  Proofs.read_past hd h

end SSA.HavocDerivations
