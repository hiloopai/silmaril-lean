module

public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.RelabelX.Defs
import Silmaril.Proofs.SSA.KrishnaswamiGuarded.RA.Atomic.RelabelX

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

/-! ## One unfolding -/

/-- One unfolding of the image of a tree on `M'`, from one unfolding of the tree on the
restriction `f*M'`. -/
theorem RSafeXF.relabel (hf : f.RetBij) {R : RSafeRel 𝔸 S Mem Fml X}
    {R' : RSafeRel 𝔸 S' Mem Fml X}
    (hR : ∀ Q Sp D V c p, R Q Sp D V c p → R' Q Sp D V (Tree.relabel f hf c) p)
    (hF : RSafeXF (M'.restrict f.withView) semR (XFam.comap f E') R Q Sp D V c p) :
    RSafeXF M' semR E' R' Q Sp D V (Tree.relabel f hf c) p :=
  RSafeXF.proof_relabel hf hR hF

/-- One unfolding of a tree on the restriction `f*M'`, from one unfolding of its image on `M'`. -/
theorem RSafeXF.of_relabel (hf : f.RetBij) (hi : f.Inj) {R' : RSafeRel 𝔸 S' Mem Fml X}
    (hF : RSafeXF M' semR E' R' Q Sp D V (Tree.relabel f hf c) p) :
    RSafeXF (M'.restrict f.withView) semR (XFam.comap f E')
      (fun Q Sp D V c p => R' Q Sp D V (Tree.relabel f hf c) p) Q Sp D V c p :=
  RSafeXF.proof_of_relabel hf hi hF

/-! ## RA-safety with clauses, of the relabelled tree -/

/-- A tree that is safe on the restriction `f*M'`, with the clauses read along `f`, has an image
that is safe on `M'`. -/
theorem RSafeX.relabel (hf : f.RetBij)
    (hs : RSafeX (M'.restrict f.withView) semR (XFam.comap f E') Q Sp D V c p) :
    RSafeX M' semR E' Q Sp D V (Tree.relabel f hf c) p :=
  RSafeX.proof_relabel hf hs

/-- **RA-safety with clauses, of the relabelled tree.**  For an injective map of signatures with
the same results, the image of a tree is safe on `M'` with the clauses `E'` exactly if the tree is
safe on the restriction `f*M'` with the clauses read along `f`. -/
theorem rSafeX_relabel_iff (hf : f.RetBij) (hi : f.Inj) :
    RSafeX M' semR E' Q Sp D V (Tree.relabel f hf c) p ↔
      RSafeX (M'.restrict f.withView) semR (XFam.comap f E') Q Sp D V c p :=
  proof_rSafeX_relabel_iff hf hi

end RAV

end SSA
