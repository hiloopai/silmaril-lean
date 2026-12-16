module

public import Silmaril.SSA.HavocDerivations.Defs
import Silmaril.Proofs.SSA.HavocDerivations.Free

/-! # Cancel the first havoc by exchanging two removals -/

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
  {x : Tm sig .pure Γ (.base .loc)} {r : CTm (thr 𝔸) (.unit :: Γ) k .reg} {ε : Fx}

/-- If the reset describes a single cell at a named address, a second
reset after freeing a separate cell absorbs the first. Contents may be
restricted arbitrarily. The suffix may depend on the free result. -/
theorem free_past (cell : Q.Entails (ptAny x))
    (h : D (.reg .part L.wk r ((liftA T Q.wk).star F.wk) ε)) :
    D (.eqReg b L (CTm.havoc Q (.op SEOp.free l (CTm.havoc Q.wk r)))
      (.op SEOp.free l (CTm.havoc Q.wk r)) (input Q (ptAny l) F)) :=
  Proofs.free_past cell h

end SSA.HavocDerivations
