module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.OpSpec.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/SafetyNode.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Specified

open _root_.SSA.Designated _root_.SSA.Designated.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

namespace SafeRel

variable (R : Designated.Ref.SafeRel T)

/-- (op): each operation has the clause of its specification, in the form (op-x). -/
def Op (Sg : OpSpecs T) : Prop := ∀ f : S.EOp, R.OpXAt (Sg.sp f) (Sg.fresh f)

end SafeRel

/-! ## The interface -/

/-- **A safety relation** for the thread model `T`, the specifications `Sg` and the mode `μ`
(safety.md §1): a relation with the laws and the clause of each node. -/
structure Safety (T : ThrModel I 𝒩) (Sg : OpSpecs T) (μ : Mode) extends Designated.Ref.SafeRel T where
  knMono : toSafeRel.KnMono
  ret : toSafeRel.Ret
  cons : toSafeRel.Cons
  seq : toSafeRel.Seq
  frame : toSafeRel.Frame
  forget : toSafeRel.Forget
  loop : μ = .part → toSafeRel.Loop
  loopT : μ = .tot → toSafeRel.LoopT
  op : SafeRel.Op toSafeRel Sg
  observe : toSafeRel.Observe
  fork : μ = .part → toSafeRel.Fork
  forkT : μ = .tot → toSafeRel.ForkT
  join : μ = .part → toSafeRel.Join
  joinT : μ = .tot → toSafeRel.JoinT
  detach : toSafeRel.Detach
  newlock : toSafeRel.Newlock (μ = .tot)
  acquire : toSafeRel.Acquire (μ = .tot)
  release : toSafeRel.Release (μ = .tot)
  destroy : toSafeRel.Destroy

/-- **A moded safety relation** (safety.md 2.2): a safety relation for each mode, and the map
from the total one to the partial one, in the form of validity. -/
structure Safety.Moded (T : ThrModel I 𝒩) (Sg : OpSpecs T) where
  /-- the relation of a mode -/
  rel : (μ : Mode) → Safety T Sg μ
  /-- what is valid in the total mode is valid in the partial mode -/
  forget : ∀ {l : S.LTy} {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {A : Set (LPart 𝔸 W T.Fml)},
    (rel .tot).toSafeRel.ValidAt Post s c A → (rel .part).toSafeRel.ValidAt Post s c A

end Ref

end SSA.Specified
