module

public import Silmaril.SSA.RunInvariance.Segment.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.EffRo.Thms
import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFrame.Thms

/-!
# Read-only exits of arbitrary run triples

Neel Krishnaswami's `EffAt.ro_ends` supplies the exit assertion at the original
obligation token, including its lockset. See [the guide](../../../../docs/ssa/ssa-v2/run-invariance.md).
-/

public section

namespace SSA.RunInvariance.Proofs

open Nom SepAlg Guarded.Ref Guarded.SC
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation} {Es : EffSem I}
  {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {γ : I.env Γ}
  {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
  {Post : Finset 𝔸 → Set (I.lab l × Part 𝔸 W T.Fml)}

/-- Retain any run post and stop clause. Every result returns the entry part,
and the read-only exit assertion holds at the full entry holding. -/
theorem validRuns_ro {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)}
    (hv : Pool.ValidRuns I.Mt T.sem Post Sp D c q.1)
    (he : EffAt Es .ro L γ D c q) (hq : supp q.1 ⊆ D) :
    Pool.ValidRuns I.Mt T.sem (fun K => {y | y ∈ Post K ∧ y.2 = q.1 ∧
      q ∈ L.at γ y.1 ∧ (L.fx y.1).ro}) Sp D c q.1 := by
  have h := validRuns_of_ends hv (he.ro_ends hq) (fun _ _ _ => subset_rfl)
  refine h.conseq ?_ (fun _ => subset_rfl)
  rintro K y ⟨hy, ⟨⟨⟨O, hL, hO⟩, hfx⟩, hw⟩, hτ⟩
  exact ⟨hy, Prod.ext hw hτ, by rwa [hw, hO rfl] at hL, hfx⟩

/-- Frame a non-stopping read-only triple. The result restores the whole
framed part and satisfies the original post on the unframed entry part. -/
theorem validRuns_ro_frame (hW : NomSepAlg.W1 𝔸 W) {f pf : Part 𝔸 W T.Fml}
    (hv : Pool.ValidRuns I.Mt T.sem Post (fun _ => ∅) D c q.1)
    (he : EffAt Es .ro L γ D c q) (hq : supp q.1 ⊆ D) (hj : Join q.1 f pf) :
    Pool.ValidRuns I.Mt T.sem (fun K => {y | (y.1, q.1) ∈ Post K ∧ y.2 = pf ∧
      q ∈ L.at γ y.1 ∧ (L.fx y.1).ro}) (fun _ => ∅) D c pf := by
  have h := Pool.ValidRuns.frame hW T.sem_smul (validRuns_ro hv he hq) hj
  refine h.conseq ?_ (fun _ => subset_rfl)
  rintro K y ⟨r, hr, hpost, rfl, hL, hfx⟩
  exact ⟨hpost, join_func hr hj, hL, hfx⟩

end SSA.RunInvariance.Proofs
