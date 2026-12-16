module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Safe.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Over.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafeLaws.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The laws of RA-safety, for all postconditions (notes/concurrent/ra/proofs.md (RA-D))

The frame rule and sequencing for `RSafeD`, natively: for any machine over the signature with
views, any meaning of the formulas at a view, and any postconditions.  Nothing is asked of the
meaning of the formulas, of the frame or of the postconditions; in particular no monotonicity in
the view, and no currency.

* `RSafeDF.node_map`: one unfolding of a node, from one unfolding of a node with the same action.
* `RSafeD.bind`: **sequencing**.  The second tree is safe from each result, view and part of the
  postcondition of the first.
* `framePostR`, `frameStopR`, `RSafeD.frame`: **the frame rule**.  The frame is a part; it is
  beside the part at the end, as it is.
* `ViewGrows MR`: a step of the machine does not lower the view.  `Over.viewGrows`.
* `RSafeD.above`: for such a machine the view at the end is above the view at the start.
* `RSafeD.frame_sem`: the frame rule for a frame that is in a family of sets of parts that is
  monotone in the view: at the end the frame is in the family at the view of the end.  This is where
  the monotonicity of an assertion in the view is used, with `ViewGrows`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X]

/-! ## The frame rule -/

/-- A postcondition at `ret` beside a frame. -/
def framePostR (Q : RPostQ 𝔸 Mem Fml X) (f : Part 𝔸 Mem Fml) : RPostQ 𝔸 Mem Fml X :=
  fun D => {y | ∃ p, Join p f y.2.2 ∧ (y.1, y.2.1, p) ∈ Q D}

/-- A postcondition at `stop` beside a frame. -/
def frameStopR (Sp : RPostS 𝔸 Mem Fml) (f : Part 𝔸 Mem Fml) : RPostS 𝔸 Mem Fml :=
  fun D => {y | ∃ p, Join p f y.2 ∧ (y.1, p) ∈ Sp D}

/-! ## The view grows -/

/-- A step of the machine does not lower the view. -/
def ViewGrows (MR : Machine 𝔸 (S.withView 𝔸) Mem) : Prop :=
  ∀ (k : S.Kind) (v : S.Arg k) (V : RA.View 𝔸) (m : Mem) (B : Finset 𝔸) (b : S.Ret k)
    (V' : RA.View 𝔸) (m' : Mem),
    MR.ActStep (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m B (b, V') m' → V ≤ V'

/-- A postcondition at `ret`, at the views above `V₀`. -/
def abovePostR (Q : RPostQ 𝔸 Mem Fml X) (V₀ : RA.View 𝔸) : RPostQ 𝔸 Mem Fml X :=
  fun D => {y | y ∈ Q D ∧ V₀ ≤ y.2.1}

/-- A postcondition at `stop`, at the views above `V₀`. -/
def aboveStopR (Sp : RPostS 𝔸 Mem Fml) (V₀ : RA.View 𝔸) : RPostS 𝔸 Mem Fml :=
  fun D => {y | y ∈ Sp D ∧ V₀ ≤ y.1}

end RAV

end SSA
