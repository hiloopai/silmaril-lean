module

public import Silmaril.SSA.Refinement.UniformReserve.Fork.Defs
import Silmaril.Proofs.SSA.Refinement.UniformReserve.Fork

/-!
# Fork and immediate join in the fixed standard rules

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.UniformReserve

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer _root_.SSA.Designated.Ref.UniformReserve
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {l : sigD16.LTy} {L : LTyR (thr A).parts Γ l} {P : CAssn (thr A) Γ}
  {r : CTm (thr A) Γ ξ l .reg}

/-- The fresh child needs no data or lock permissions. -/
theorem forkSkip_ty (d : Fixed A (.reg .part L r P Fx.none)) :
    Fixed A (.reg .part L (forkSkip r) P Fx.none) :=
  Proofs.forkSkip_ty d

/-- An outer use of `CLaw.forkJoin` followed by stoup and arrow beta. -/
theorem forkSkip_eq (d : Fixed A (.reg .part L r P Fx.none)) :
    Fixed A (.eqReg true L (forkSkip r) r P) :=
  Proofs.forkSkip_eq d

variable {u v : CTm (thr A) (.base (thr A).tid :: Γ) ξ.c l .reg}

/-- A joined child leaves the original part available. -/
theorem forkThen_ty (d : Fixed A (.reg .part L.wk u P.wk Fx.none)) :
    Fixed A (.reg .part L (forkThen u) P Fx.none) :=
  Proofs.forkThen_ty d

/-- After the join, rewrite even a continuation mentioning the fresh ID. -/
theorem forkThen_cong {b : Bool} (d : Fixed A (.eqReg b L.wk u v P.wk)) :
    Fixed A (.eqReg b L (forkThen u) (forkThen v) P) :=
  Proofs.forkThen_cong d

end SSA.Designated.SC.Std.UniformReserve
