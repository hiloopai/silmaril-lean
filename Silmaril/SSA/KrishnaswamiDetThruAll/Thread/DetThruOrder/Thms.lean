module

public import Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThruOrder.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDetThruAll.Thread.DetThruOrder

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/DetThruOrder.lean
   Revision b0560279ae0041ad8f793478473b08c933f2d774. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vb0560279

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

open _root_.SSA.Pool
export _root_.SSA.V54a6cc9d.SC.Pool (DetThru)
export _root_.SSA.V4b3f8f5b.SC.Pool (DetR DetConv)

namespace Cfg
export _root_.SSA.V54a6cc9d.SC.Pool.Cfg (done)
end Cfg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : SSA.Pool.Env 𝔸 W Fml X}

section RetLe

variable [MulAction (FinPerm 𝔸) E.Q]

/-- Returning a value is below the recorded return even without a known-state premise. -/
theorem ShLe.ret_done (G D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (y : X) (r : Part 𝔸 W Fml)
    (o : Option Fml) (q : E.Q) :
    ShLeB387 M sem E G (D, Cfg.one T t (Tree.ret y) r o, q) (D, Cfg.done T t y r o, q) :=
  Proofs.SC.Pool.ShLe.ret_done G D T t y r o q

end RetLe

end SC.Pool

end SSA.Vb0560279
