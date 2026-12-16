module

public import Silmaril.SSA.RunInvariance.Segment.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffRo.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyRuns.Thms

/-!
# Read-only exits of arbitrary run triples

Neel Krishnaswami's `EffAt.ro_ends` supplies the exit assertion at the original
obligation token, including its lockset. See [the guide](../../../../docs/ssa/ssa-v2/designated-runs.md).
-/

public section

namespace SSA.DesignatedRuns.Proofs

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
      q ∈ L.at γ y.1 ∧ (L.fx y.1).ro}) Sp D c q.1 := by
  have h := RunInvariance.validRuns_of_ends hv (he.ro_ends hq) (fun _ _ _ => subset_rfl)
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

/-- On a bare return the read-only segment clause uses the original
holding. Choosing a different exit lockset cannot establish this premise. -/
theorem effAt_ro_ret_iff {x : I.lab l} :
    EffAt Es .ro L γ D (Tree.ret x) q ↔ supp x ⊆ D ∧ q ∈ L.at γ x ∧ (L.fx x).ro := by
  constructor
  · intro h
    have hx := h.unfold.exit D x q.1.1 (by rw [Tree.cut_ret]; exact .ret _ _ _)
    obtain ⟨⟨_, hL, hO⟩, hfx⟩ := hx
    exact ⟨Ref.supp_of_supports_ret h.unfold.sup, by rwa [hO rfl] at hL, hfx⟩
  · rintro ⟨hx, hL, hfx⟩
    obtain ⟨O, hO⟩ := q.2.exists_set
    refine Machine.piSafe_retRev (Ref.supports_ret_of hx) ((Es.laws .ro).ret _ _ _)
      ⟨⟨O, ?_, fun _ => hO⟩, hfx⟩
    rwa [hO]

/-- K3 with segment effects. Given run validity, `CEffReg Es L r P δ` and `δ.ro`,
the exit assertion holds at the entry token. For the order-based partial
rule, decision 69 requires the added assertion to ignore the lockset. -/
theorem scRuns_roInv (hW : NomSepAlg.W1 𝔸 W) : (scRuns T).RoInv Es := by
  intro Γ ξ l L P F' F r δ hv he hro φ
  rw [scRuns_validReg] at hv ⊢
  rintro γ q ⟨q₁, f, ⟨hP, hF'⟩, hf, hj⟩ D hγ hq
  have h₁ := (supp_left_of_join hW hj).trans hq
  have hr := validRuns_ro_frame hW (hv γ q₁ hP D hγ h₁)
    (he .ro hro γ q₁ hP D hγ h₁) h₁ hj.1
  refine hr.conseq ?_ (fun _ => subset_rfl)
  rintro K y ⟨_, hy, hL, _⟩
  obtain ⟨O, hO⟩ := q.2.exists_set
  refine ⟨O, ?_⟩
  rw [hy, hO, LTyR.at_seq, LTyR.at_star, LTyR.at_and]
  exact ⟨q₁, f, ⟨hL, hF'⟩, hf, hj⟩

end SSA.DesignatedRuns.Proofs
