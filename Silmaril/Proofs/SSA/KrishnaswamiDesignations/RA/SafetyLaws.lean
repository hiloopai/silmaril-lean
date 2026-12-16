module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.SafeNames.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.SafetyLaws.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.RA.SafetyRel.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyLaws.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {Mem : Type} [NomSepAlg 𝔸 Mem] {R : RAV.Over I.Mt Mem}
  {T : ThrModel I.toInterpretation 𝒩}

theorem proof_eraseP_smul (R : RAV.Over I.Mt Mem) (π : FinPerm 𝔸) (p : Part 𝔸 Mem T.Fml) :
    R.eraseP (π • p) = π • R.eraseP p :=
  Prod.ext (R.erase_smul π p.1) rfl

theorem proof_semUp_smul (R : RAV.Over I.Mt Mem) (T : ThrModel I.toInterpretation 𝒩) (π : FinPerm 𝔸)
    (φ : T.Fml)
    (V : RA.View 𝔸) (p : Part 𝔸 Mem T.Fml) (hp : p ∈ R.semUp T.sem φ V) :
    π • p ∈ R.semUp T.sem (π • φ) (π • V) :=
  ⟨by rw [proof_eraseP_smul]; exact T.sem_smul π _ _ hp.1, R.cur_smul hp.2 π⟩

theorem proof_supports_upQ {l : S.LTy} {s : Finset 𝔸} {Post : PostL T l} (h : PostSupp s Post)
    (o : Obs) : Supports (↑s : Set 𝔸) (R.upQ (fun _ => postP Post o) ∅) :=
  supports_set fun π hπ y hy => by
    refine ⟨?_, R.cur_smul hy.2 π⟩
    have h1 := Supports.smul_mem (supports_postP h o) hπ (p := (y.1, R.eraseP y.2.2)) hy.1
    have e : π • ((y.1, R.eraseP y.2.2) : I.lab l × Part 𝔸 W T.Fml) =
        ((π • y).1, R.eraseP (π • y).2.2) := Prod.ext rfl (proof_eraseP_smul R π y.2.2).symm
    rwa [e] at h1

theorem proof_supports_upS_empty (s : Set 𝔸) :
    Supports s (R.upS (fun _ => (∅ : Set (Part 𝔸 W T.Fml))) ∅) :=
  supports_set fun _ _ _ hy => hy.1.elim

theorem proof_raPart_seq : (raPart R T).Seq :=
  fun {_ _ M Post _ D _ d ρ} hd _ hsD hK hc hk => by
    obtain ⟨V, q⟩ := ρ
    refine RAV.RSafeD.bind hd hsD
      ((RAV.RSafeD.names_via_map R.w1 hc hK.2.2).conseq (fun _ => subset_rfl) fun _ _ hy => hy.1)
      fun D' x V' p' hDD hx hV' hm => ?_
    obtain ⟨⟨⟨O, hO⟩, hcp⟩, hp'⟩ := hm
    have : RSafeP R Post D' V' (d x) (p', q.2.set O) :=
      hk x (V', (p', q.2.set O)) D' hDD (supp_of_supports_ret hx) ⟨hcp, hV', hp'⟩ hO
    unfold RSafeP at this
    rwa [postP_set] at this

theorem proof_raPart_forget : (raPart R T).Forget :=
  fun {_ Post D D' c ρ} hP hc hDD hK h => by
    obtain ⟨V, q⟩ := ρ
    have e : D' = D ∪ D' := (Finset.union_eq_right.2 hDD).symm
    have h' : RSafeP R Post (D ∪ D') V c q := e ▸ h
    exact RAV.RSafeD.conseq
      (RAV.RSafeD.forget_names_via_map R.equivariant R.w1 (proof_semUp_smul R T)
        (Q₀ := R.upQ (fun _ => postP Post q.2) ∅)
        (S₀ := R.upS (fun _ => (∅ : Set (Part 𝔸 W T.Fml))) ∅)
        (proof_supports_upQ hP q.2) (proof_supports_upS_empty _) hc hK.2.1 hK.2.2 h')
      (fun _ _ hy => hy.1) fun _ _ hy => hy.1

theorem proof_raPart_loop : (raPart R T).Loop :=
  fun {k k' K M s D b e ρ} hb _ _ hsD hbody he hKn hρ => by
    obtain ⟨V, q⟩ := ρ
    obtain ⟨O₀, hO₀⟩ := q.2.exists_set
    -- the loop, for the postcondition `K` with the names of the part known
    have hloop : RAV.RSafeD R.MR (R.semUp T.sem)
        (fun D => {y | y ∈ R.upQ (fun _ => postP K q.2) D ∧ supp (𝔸 := 𝔸) y.2.2 ⊆ D})
        (R.upS fun _ => (∅ : Set (Part 𝔸 W T.Fml))) D V (Tree.dagger b e) q.1 := by
      refine RAV.RSafeD.dagger hb
        (J := fun D => {y | y ∈ R.upQ (fun _ => postP M q.2) D ∧ supp (𝔸 := 𝔸) y.2.2 ⊆ D})
        (fun D' x V' p hsc hx hV' hm => ?_) hsD (supports_ret_of he) hKn.2.1
        ⟨⟨⟨O₀, by rw [hO₀]; exact hρ⟩, hKn.1⟩, hKn.2.2⟩
      obtain ⟨⟨⟨O, hO⟩, hcp⟩, hp⟩ := hm
      have h1 : RSafeP R (l := .prod k k') (Sum.elim K M) D' V' (b x) (p, q.2.set O) :=
        hbody x (V', (p, q.2.set O)) D' hsc (supp_of_supports_ret hx) ⟨hcp, hV', hp⟩ hO
      refine RAV.RSafeD.conseq (RAV.RSafeD.names_via_map R.w1 h1 hp) (fun D'' y hy => ?_)
        fun _ _ hy => hy.1
      obtain ⟨⟨⟨O', hO'⟩, hc'⟩, hy2⟩ := hy
      rw [Obs.set_set] at hO'
      obtain ⟨z, V'', p'⟩ := y
      cases z with
      | inl a => exact ⟨⟨⟨O', hO'⟩, hc'⟩, hy2⟩
      | inr b => exact ⟨⟨⟨O', hO'⟩, hc'⟩, hy2⟩
    exact hloop.conseq (fun _ _ hy => hy.1) fun _ => subset_rfl

end Ref

end SSA.Designated
