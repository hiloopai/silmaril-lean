module

public import Silmaril.SSA.RunInvariance.Segment.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffRo.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyRuns.Thms
import Silmaril.Proofs.SSA.DesignatedRuns.ReadOnly

/-!
# Read-only exits of arbitrary run triples

Neel Krishnaswami's `EffAt.ro_ends` supplies the exit assertion at the original
obligation token, including its lockset. See [the guide](../../../../docs/ssa/ssa-v2/designated-runs.md).
-/

public section

namespace SSA.DesignatedRuns

open Nom SepAlg Designated.Ref Designated.SC
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Es : EffSem I}
  {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {γ : I.env Γ}
  {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
  {Post : Finset 𝔸 → Set (I.lab l × Part 𝔸 W T.Fml)}

/-- Retain any run post and stop clause. Every result returns the entry part,
and the read-only exit assertion holds at the full entry holding. -/
theorem validRuns_ro {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)}
    (hv : Pool.ValidRuns I.Mt T.sem Post Sp D c q.1)
    (he : EffAt Es .ro L γ D c q) (hq : supp q.1 ⊆ D) :
    Pool.ValidRuns I.Mt T.sem (fun K => {y | y ∈ Post K ∧ y.2 = q.1 ∧
      q ∈ L.at γ y.1 ∧ (L.fx y.1).ro}) Sp D c q.1 :=
  Proofs.validRuns_ro hv he hq

/-- Frame a non-stopping read-only triple. The result restores the whole
framed part and satisfies the original post on the unframed entry part. -/
theorem validRuns_ro_frame (hW : NomSepAlg.W1 𝔸 W) {f pf : Part 𝔸 W T.Fml}
    (hv : Pool.ValidRuns I.Mt T.sem Post (fun _ => ∅) D c q.1)
    (he : EffAt Es .ro L γ D c q) (hq : supp q.1 ⊆ D) (hj : Join q.1 f pf) :
    Pool.ValidRuns I.Mt T.sem (fun K => {y | (y.1, q.1) ∈ Post K ∧ y.2 = pf ∧
      q ∈ L.at γ y.1 ∧ (L.fx y.1).ro}) (fun _ => ∅) D c pf :=
  Proofs.validRuns_ro_frame hW hv he hq hj

/-- On a bare return the read-only segment clause uses the original
holding. Choosing a different exit lockset cannot establish this premise. -/
theorem effAt_ro_ret_iff {x : I.lab l} :
    EffAt Es .ro L γ D (Tree.ret x) q ↔ supp x ⊆ D ∧ q ∈ L.at γ x ∧ (L.fx x).ro :=
  Proofs.effAt_ro_ret_iff

/-- K3 with segment effects. Given run validity, `CEffReg Es L r P δ` and `δ.ro`,
the exit assertion holds at the entry token. For the order-based partial
rule, decision 69 requires the added assertion to ignore the lockset. -/
theorem scRuns_roInv (hW : NomSepAlg.W1 𝔸 W) : (scRuns T).RoInv Es :=
  Proofs.scRuns_roInv hW

end SSA.DesignatedRuns
