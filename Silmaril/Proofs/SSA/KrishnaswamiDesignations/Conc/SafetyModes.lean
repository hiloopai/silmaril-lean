module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyModes.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/SafetyModes.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

namespace SafeRel

variable {R : SafeRel T}

theorem proof_loopT_of_loop (hC : R.Cons) (hF : R.Forget) (hL : R.Loop) : R.LoopT := by
  intro N _ k k' K M r _ _ s D b e ρ n₀ hb hKs hM hsD hbody he hKn hρ
  have hMs : PostSupp (T := T) (l := k') s fun x => {q | ∃ n, q ∈ M n x} :=
    fun π hπ x q ⟨n, hq⟩ => ⟨π • n, hM π hπ n x q hq⟩
  refine hL (M := fun x => {q | ∃ n, q ∈ M n x}) hb hKs hMs hsD ?_ he hKn ⟨n₀, hρ⟩
  rintro x ρ' D' hsD' hx hKn' ⟨n, hq⟩
  have h1 : R.safe (l := .prod k k') (Sum.elim K fun y => {q | ∃ n, q ∈ M n y})
      (D' ∪ supp n) (b x) ρ' :=
    hC (fun z => by
      cases z with
      | inl y => exact subset_rfl
      | inr y => exact fun q ⟨n', _, hq'⟩ => ⟨n', hq'⟩) (hbody n x ρ' D' hsD' hx hKn' hq)
  refine hF ?_ (hb.apply_of hsD' fun π hπ => smul_eq_of_fixes_supp fun a ha => hπ a (hx ha))
    Finset.subset_union_left hKn' h1
  intro π hπ z q hq
  cases z with
  | inl y => exact hKs π (fun a ha => hπ a (hsD' ha)) y q hq
  | inr y => exact hMs π (fun a ha => hπ a (hsD' ha)) y q hq

theorem proof_forkT_of_fork (hC : R.Cons) (hF : R.Fork) : R.ForkT := by
  intro Γ l Post P Q F φ γ c d hP _ hc hd
  refine hF (φ := φ) hP (fun ρ hρ D hD hKn => hC (fun e q hq => ?_) (hc ρ hρ D hD hKn)) hd
  obtain ⟨a, b, ha, hb, hj⟩ := hq
  exact ⟨a, b, ⟨ha.1, by rw [ha.2]; exact fun h => nomatch h⟩, hb, hj⟩

theorem proof_joinT_of_join (hJ : R.Join) : R.JoinT := by
  intro Γ l Post Q F v m O γ c _ h
  have h1 : R.ValidAt Post (supp γ) c ((Q.assn.star ((obsA T Γ m O).star F)).sat γ) := by
    rintro ρ ⟨q, x, hq, ⟨o, f, ho, hf, hj₁⟩, hj⟩
    obtain ⟨y, hj₂, hj₃⟩ := join_assoc' hj hj₁
    exact h ρ ⟨y, f, ⟨o, q, ho, hq, join_comm hj₂⟩, hf, hj₃⟩
  rintro ρ ⟨y, f, ⟨o, q, ho, hq, hj₁⟩, hf, hj⟩
  obtain ⟨x, hj₂, hj₃⟩ := join_assoc (join_comm hj₁) hj
  exact hJ h1 ρ ⟨q, x, hq, ⟨o, f, ho, hf, hj₂⟩, hj₃⟩

end SafeRel

end Ref

end SSA.Designated
