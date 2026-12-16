module

public import Silmaril.SSA.KrishnaswamiDec16.RA.SafeTot.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.SafeLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafeTotLaws.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The laws of RA-safety with levels, for all postconditions (notes/concurrent/ra/proofs.md (RA-D))

The laws of `RA/Safe.lean` and `RA/SafeLaws.lean` for the least relation `RSafeDTot`, natively: for
any machine over the signature with views, any meaning of the formulas at a view, any level, and
any postconditions.  Each is an induction on the least relation.

* `rSafeDTF_bot`, `rSafeDTot_bot`: `⊥` is safe exactly outside the total mode.
* `RSafeDTot.rel`, `RSafeDTot.conseq`, `RSafeDTot.weaken`: weaker postconditions, more names known.
* `RSafeDTF.node_map`: one unfolding of a node, from one unfolding of a node with the same action.
* `RSafeDTot.bind`: **sequencing**.
* `framePostRT`, `frameStopRT`, `RSafeDTot.frame`: **the frame rule**; the frame is kept as it is.
* `abovePostRT`, `aboveStopRT`, `RSafeDTot.above`: if no step lowers the view (`ViewGrows`), the
  view at the end is above the view at the start.
* `RSafeDTot.frame_sem`: the frame rule for a frame in a family that is monotone in the view.

Nothing is asked of the meaning of the formulas, of the frame or of the postconditions.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {tot : Prop} {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {lvl : Fml → ℕ} {X : Type} [Nominal 𝔸 X]

/-! ## The frame rule -/

/-- A postcondition at `ret` beside a frame. -/
def framePostRT (Q : RPostQT 𝔸 Mem Fml X) (f : Part 𝔸 Mem Fml) : RPostQT 𝔸 Mem Fml X :=
  fun O => framePostR (Q O) f

/-- A postcondition at `stop` beside a frame. -/
def frameStopRT (Sp : RPostST 𝔸 Mem Fml) (f : Part 𝔸 Mem Fml) : RPostST 𝔸 Mem Fml :=
  fun O => frameStopR (Sp O) f

/-! ## The view grows -/

/-- A postcondition at `ret`, at the views above `V₀`. -/
def abovePostRT (Q : RPostQT 𝔸 Mem Fml X) (V₀ : RA.View 𝔸) : RPostQT 𝔸 Mem Fml X :=
  fun O => abovePostR (Q O) V₀

/-- A postcondition at `stop`, at the views above `V₀`. -/
def aboveStopRT (Sp : RPostST 𝔸 Mem Fml) (V₀ : RA.View 𝔸) : RPostST 𝔸 Mem Fml :=
  fun O => aboveStopR (Sp O) V₀

end RAV

end SSA
