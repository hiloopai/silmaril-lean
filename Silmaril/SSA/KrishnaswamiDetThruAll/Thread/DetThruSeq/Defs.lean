module

public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruOrder.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/DetThruSeq.lean
   Revision b0560279ae0041ad8f793478473b08c933f2d774. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.Vb0560279

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

open _root_.SSA.Pool
open SSA.V54a6cc9d.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- An empty pool with no lock table entries, tokens, outputs or residual resources. -/
def Cfg.idle : Cfg 𝔸 S W Fml X := ⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩

end SC.Pool

end SSA.Vb0560279
