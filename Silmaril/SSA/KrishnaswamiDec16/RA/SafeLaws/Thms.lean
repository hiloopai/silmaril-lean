module

public import Silmaril.SSA.KrishnaswamiDec16.RA.SafeLaws.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.SafeLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafeLaws.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X]

/-! ## A node with the same action and other subtrees -/

/-- One unfolding of a node, from one unfolding of a node with the same action.  The subtrees of
the first node are in `R₀`; those of the other node are asked to be in `R`: for the postconditions
of the node, and, for the child of a `fork`, for the postconditions of a child. -/
theorem RSafeDF.node_map {Y : Type} [Nominal 𝔸 Y] {R₀ : RSafeRel 𝔸 S Mem Fml X}
    {R : RSafeRel 𝔸 S Mem Fml Y} {Q : RPostQ 𝔸 Mem Fml X} {Q' : RPostQ 𝔸 Mem Fml Y}
    {Sp Sp' : RPostS 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml}
    {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    {κ' : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y}
    (hsup : Supports (↑D : Set 𝔸) (Tree.node a κ'))
    (hF : RSafeDF MR semR R₀ Q Sp D V (Tree.node a κ) p)
    (hstop : (V, p) ∈ Sp D → (V, p) ∈ Sp' D)
    (hmain : ∀ D' V' r p', D ⊆ D' → R₀ Q Sp D' V' (κ r) p' → R Q' Sp' D' V' (κ' r) p')
    (hchild : ∀ D' V' r p' (Qf : Fml), D ⊆ D' →
      R₀ (fun _ => ∅) (stopPost semR Qf) D' V' (κ r) p' →
      R (fun _ => ∅) (stopPost semR Qf) D' V' (κ' r) p') :
    RSafeDF MR semR R Q' Sp' D V (Tree.node a κ') p :=
  RSafeDF.proof_node_map hsup hF hstop hmain hchild

/-! ## Sequencing -/

/-- **Sequencing.**  The second tree is RA-safe from each result, view and part of the
postcondition of the first, whatever names the first has shown; the names of the view are known.
The postcondition at `stop` is the same: `stop ; d` is `stop`.  A child of a `fork` of the first
tree does not return, so nothing is asked of the second tree for it. -/
theorem RSafeD.bind {Y : Type} [Nominal 𝔸 Y] {D : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 Mem Fml}
    {Q : RPostQ 𝔸 Mem Fml X} {Q' : RPostQ 𝔸 Mem Fml Y} {Sp : RPostS 𝔸 Mem Fml} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (hc : RSafeD MR semR Q Sp D V c p)
    (hk : ∀ D' x V' p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      supp (𝔸 := 𝔸) V' ⊆ D' → (x, V', p') ∈ Q D' → RSafeD MR semR Q' Sp D' V' (d x) p') :
    RSafeD MR semR Q' Sp D V (Tree.bind c d) p :=
  RSafeD.proof_bind hd hsd hc hk

/-- **The frame rule.**  A part that the thread does not use is left as it is: at the end the part
is a part of the postcondition beside the frame itself.  At `fork` the frame goes to the parent;
the child keeps its part and its postconditions.  Nothing is asked of the frame, of the meaning of
the formulas or of the postconditions. -/
theorem RSafeD.frame {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸}
    {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 Mem Fml}
    (hs : RSafeD MR semR Q Sp D V c p) (hj : Join p f pf) :
    RSafeD MR semR (framePostR Q f) (frameStopR Sp f) D V c pf :=
  RSafeD.proof_frame hs hj

/-- The machine of an RA machine over an SC machine does not lower the view ((RA-A′)). -/
theorem Over.viewGrows {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} (R : Over M Mem) :
    ViewGrows R.MR :=
  fun k v V m B b V' m' h => (R.act_erase k v V m B b V' m' h).2

/-- If no step lowers the view, the view at the end is above the view at the start.  A child of a
`fork` keeps its postconditions. -/
theorem RSafeD.above (hmono : ViewGrows MR) {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml}
    {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}
    (hs : RSafeD MR semR Q Sp D V c p) :
    RSafeD MR semR (abovePostR Q V) (aboveStopR Sp V) D V c p :=
  RSafeD.proof_above hmono hs

/-- **The frame rule, for a frame in an assertion.**  `F` is a family of sets of parts that is
monotone in the view, and the frame is in it at the view of the start.  If no step lowers the
view, at the end the part is a part of the postcondition beside the frame, and the frame is in the
family at the view of the end. -/
theorem RSafeD.frame_sem (hmono : ViewGrows MR) {F : RA.View 𝔸 → Set (Part 𝔸 Mem Fml)}
    (hF : ∀ V V', V ≤ V' → F V ⊆ F V') {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml}
    {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 Mem Fml}
    (hs : RSafeD MR semR Q Sp D V c p) (hj : Join p f pf) (hf : f ∈ F V) :
    RSafeD MR semR
      (fun D => {y | ∃ p' f', Join p' f' y.2.2 ∧ (y.1, y.2.1, p') ∈ Q D ∧ f' ∈ F y.2.1})
      (fun D => {y | ∃ p' f', Join p' f' y.2 ∧ (y.1, p') ∈ Sp D ∧ f' ∈ F y.1}) D V c pf :=
  RSafeD.proof_frame_sem hmono hF hs hj hf

end RAV

end SSA
