module

public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.Relabel.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Safe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/RelabelX.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem] {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X] {f : ActSig.Hom 𝔸 S S'}
  {M' : Machine 𝔸 (S'.withView 𝔸) Mem} {E' : XFam 𝔸 S' Mem Fml} {Q : RPostQ 𝔸 Mem Fml X}
  {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 Mem Fml}

/-! ## A family of clauses along a map of signatures -/

/-- A clause at the image of the kind `k`, as a clause at `k`: of the image of the argument, and
of what follows at the result read back. -/
def XCl.comap (f : ActSig.Hom 𝔸 S S') (k : S.Kind) (C : XCl 𝔸 S' Mem Fml (f.kind k)) :
    XCl 𝔸 S Mem Fml k where
  holds v D V p K := C.holds (f.arg k v) D V p fun D' V' b' p' => K D' V' (f.ret k b') p'
  mono hK h := C.mono (fun D' V' b' p' => hK D' V' (f.ret k b') p') h
  grow h := C.grow h
  weaken hD h := C.weaken hD h
  frame hj h := C.frame hj h
  above hV h := C.above hV h

/-- A family of clauses over `S'`, as a family over `S`: at a kind, the clause at its image. -/
def XFam.comap (f : ActSig.Hom 𝔸 S S') (E' : XFam 𝔸 S' Mem Fml) : XFam 𝔸 S Mem Fml :=
  fun k => (E' (f.kind k)).map (XCl.comap f k)

end RAV

end SSA
