module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.RelayDefs

/-! The postcondition and effects of serial transfer in Neel Krishnaswami's CSL. -/

@[expose] public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay
open Silmaril.X86.MemoryModel.Tso (Byte)
open _root_.SSA
open scoped ProdAlg

/-- The returned payload is independent of binder choices and layout. -/
def result (b : Byte) (ds : List Byte) : Byte := ds.foldl (fun _ d => d) b

def bodyEffect (ds : List Byte) : Fx :=
  ds.foldr (fun _ k => Fx.nbOnly.both (Std.eff1c.both (Fx.none.both k)))
    (Fx.one.both (Fx.detNb.both Fx.one))

namespace Legacy
open Ref Std

def post {Γ : Ctx sig} (v : Byte) : CAssn (thr Nat) (Ty.base SBase.val :: Γ) :=
  (Ref.obsA (thr Nat) _ ⊤ ∅).star (liftA (thr Nat) (isNum (.var .z) v.toNat))

def judgment (μ : Mode) (b : Byte) (ds : List Byte) : Ref.CJudg (thr Nat) (eff Nat) :=
  .reg μ (.arr (Ty.base SBase.val) (post (result b ds)) Fx.one) (program b ds)
    (Ref.obsA (thr Nat) [] ⊤ ∅) (Fx.detNb.both (bodyEffect ds))
end Legacy

open Designated Designated.SC
open Designated.Ref (CAssn)
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open SSA.Std (SBase sigD16)

def post {Γ : Ctx sigD16} (v : Byte) : CAssn (thr Nat) (Ty.base SBase.val :: Γ) :=
  (Designated.Ref.obsA (thr Nat) _ ⊤ ∅).star (Designated.Ref.liftA (thr Nat) (isNum (.var .z) v.toNat))

def judgment (μ : Mode) (b : Byte) (ds : List Byte) : SSA.Vff77e904.Ref.CJudg (thr Nat) (eff Nat) :=
  .reg μ (.arr (Ty.base SBase.val) (post (result b ds)) Fx.one) (program b ds)
    (Designated.Ref.obsA (thr Nat) [] ⊤ ∅) (Fx.detNb.both (bodyEffect ds))
end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay
