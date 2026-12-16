module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.Relabel.Thms
public import Silmaril.SSA.Krishnaswami599.RA.SafeLaws.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Restrict.Thms
import Silmaril.Proofs.SSA.KrishnaswamiBridge.RA.Atomic.Relabel

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Relabel.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

/-!
# RA-safety of a tree read along a map of signatures (notes/concurrent/ra/cas.md 5.3, (TR2))

The relabelling of a thread tree along a map `f` of signatures of actions with the same results
is `Tree.relabel f` (`Generic/Thread/Relabel.lean`).

* `RSafeDF.relabel`, `RSafeDF.of_relabel`, `rSafeD_relabel_iff`: **RA-safety of the relabelled tree
  on a machine `M'` is RA-safety of the tree on the restriction `f*M'`**, with the same meaning of
  the formulas, the same postconditions and the same part.  From the tree to its image nothing is
  asked of `f` but `RetBij`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

/-! ## RA-safety of the relabelled tree -/

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem] {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X] {f : ActSig.Hom 𝔸 S S'}
  {M' : Machine 𝔸 (S'.withView 𝔸) Mem} {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml}
  {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

omit [Infinite 𝔸] in
/-- A map with the same results has the same results at views. -/
theorem _root_.SSA.ActSig.Hom.RetBij.withView (hf : f.RetBij) : f.withView.RetBij :=
  _root_.SSA.ActSig.Hom.RetBij.proof_withView hf

/-- One unfolding of the image of a tree on `M'`, from one unfolding of the tree on the
restriction `f*M'`. -/
theorem RSafeDF.relabel (hf : f.RetBij) {R : RSafeRel 𝔸 S Mem Fml X}
    {R' : RSafeRel 𝔸 S' Mem Fml X}
    (hR : ∀ Q Sp D V c p, R Q Sp D V c p → R' Q Sp D V (Tree.relabel f hf c) p)
    (hF : RSafeDF (M'.restrict f.withView) semR R Q Sp D V c p) :
    RSafeDF M' semR R' Q Sp D V (Tree.relabel f hf c) p :=
  RSafeDF.proof_relabel hf hR hF

/-- One unfolding of a tree on the restriction `f*M'`, from one unfolding of its image on `M'`. -/
theorem RSafeDF.of_relabel (hf : f.RetBij) (hi : f.Inj) {R' : RSafeRel 𝔸 S' Mem Fml X}
    (hF : RSafeDF M' semR R' Q Sp D V (Tree.relabel f hf c) p) :
    RSafeDF (M'.restrict f.withView) semR
      (fun Q Sp D V c p => R' Q Sp D V (Tree.relabel f hf c) p) Q Sp D V c p :=
  RSafeDF.proof_of_relabel hf hi hF

/-- A tree that is RA-safe on the restriction `f*M'` has an image that is RA-safe on `M'`. -/
theorem RSafeD.relabel (hf : f.RetBij)
    (hs : RSafeD (M'.restrict f.withView) semR Q Sp D V c p) :
    RSafeD M' semR Q Sp D V (Tree.relabel f hf c) p :=
  RSafeD.proof_relabel hf hs

/-- **RA-safety of the relabelled tree.**  For an injective map of signatures with the same
results, the image of a tree is RA-safe on `M'` exactly if the tree is RA-safe on the restriction
`f*M'`: the same meaning of the formulas, the same postconditions, the same part. -/
theorem rSafeD_relabel_iff (hf : f.RetBij) (hi : f.Inj) :
    RSafeD M' semR Q Sp D V (Tree.relabel f hf c) p ↔
      RSafeD (M'.restrict f.withView) semR Q Sp D V c p :=
  proof_rSafeD_relabel_iff hf hi

end RAV

end SSA
