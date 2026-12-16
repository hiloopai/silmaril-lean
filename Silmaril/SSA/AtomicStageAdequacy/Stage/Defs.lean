module

public import Silmaril.SSA.AtomicStageAdequacy.SC.Thms
public import Silmaril.SSA.KrishnaswamiErasure.RA.Atomic.StageRel.Thms

/-! Physical interpretations of a single logical postcondition of
Neel Krishnaswami's atomic stage. -/

@[expose] public section
namespace Silmaril.SSA.AtomicStageAdequacy
open _root_.SSA SSA.Nom SSA.RAV SSA.RAV.Atomic SSA.SepAlg
open SSA.Designated.RAV.Atomic (erasure)
open scoped ProdAlg

variable {𝔸 Fam Fml X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fam]
  [Nominal 𝔸 Fml] [Nominal 𝔸 X]

/-- Read the main thread's postcondition on a current RA part. -/
noncomputable def postView (Q : Set (X × Part 𝔸 (StW 𝔸 Fam) Fml)) : Set (X × RA.View 𝔸 × Mem 𝔸) :=
  postRA ((erasure 𝔸 Fam).upQ (fun _ => Q) ∅)

/-- Hide the protocol cells after taking the subpart closure. -/
def postSC (Q : Set (X × Part 𝔸 (StW 𝔸 Fam) Fml)) : Set (X × Heap 𝔸) :=
  {y | ∃ cells, (y.1, (y.2, cells)) ∈ Machine.plus Q}

/-- Partial correctness on both physical schedulers. The frame in
each triple is universally quantified, outside the postcondition. -/
structure Triples (c : SSA.Tree (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R X) (P : Set (Heap 𝔸))
    (Q : Set (X × Part 𝔸 (StW 𝔸 Fam) Fml)) : Prop where
  ra : RPoolTripleV (machW 𝔸 Fam) (St.init (Tree.forget c)) ((over 𝔸).upPre P) (postView Q)
  sc : (MixedSCBounds.sc 𝔸 Fam (SSA.Ref.TyDen (Std.base 𝔸))).withSched.Triple
    (run (St.init (Tree.forget c))) P (postSC Q)

end Silmaril.SSA.AtomicStageAdequacy
