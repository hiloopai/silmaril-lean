module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ValidTot.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/ValidTot.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

section Rel

variable {l k k' : S.LTy}

theorem proof_postPT_set_subset (Post : PostL T l) (o : Obs) {O O' : Finset ℕ}
    (h : o = Obs.none → O' = O) (O'' : Finset ℕ) :
    postPT Post (o.set O') O' O'' ⊆ postPT Post o O O'' := fun y hy => by
  obtain ⟨h1, h2⟩ := hy
  rw [Obs.set_set] at h1
  exact ⟨h1, fun ho => (h2 (Obs.set_eq_none.2 ho)).trans (h ho)⟩

theorem proof_supports_postPT {s : Finset 𝔸} {Post : PostL T l} (h : PostSupp s Post) (o : Obs)
    (O O' : Finset ℕ) : Supports (↑s : Set 𝔸) (postPT Post o O O') :=
  supports_set fun π hπ y ⟨hy, h2⟩ => ⟨h π hπ y.1 _ hy, h2⟩

theorem _root_.SSA.Designated.SC.SafePT.proof_names (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {s D : Finset 𝔸}
    {Post : PostL T l} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (hP : PostSupp s Post) (hD : s ⊆ D) (hq : supp q.1 ⊆ D)
    (h : SafePT Post D c q m O) :
    I.Mt.SafeDTotRev True T.sem T.lvl (Machine.namesPostT (postPT Post q.2 O)) (fun _ _ => ∅) D c q.1
      m O :=
  Machine.SafeDTotRev.conseq
    (Machine.SafeDTotRev.names (Model.mt_equivariant hE) hW1 T.sem_smul T.lvl_smul
      (S₀ := fun _ => ∅) (fun O' => supports_mono hD (proof_supports_postPT hP q.2 O O'))
      (fun _ => supports_emptyParts _) h.supports hq h)
    (fun _ _ => subset_rfl) fun _ _ _ hy => hy.1

theorem _root_.SSA.Designated.SC.SafePT.proof_frame {Post : PostL T l} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q f qf : LPart 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ} (h : SafePT Post D c q m O)
    {F : Set (LPart 𝔸 W T.Fml)} (hf : f ∈ F) (hj : Join q f qf) (ha : qf.2.Allows m O) :
    SafePT (fun e => SepAlg.star (Post e) F) D c qf m O := by
  refine Machine.SafeDTotRev.conseq (Machine.SafeDTotRev.frame h (f := f.1) (pf := qf.1) hj.1)
    (fun O' _ y hy => ?_) (fun _ _ y hy => ?_)
  · obtain ⟨p, hp, hO, hnone⟩ := hy
    show _ ∈ SepAlg.star (Post y.1) F ∧ _
    rcases Obs.join_iff.1 hj.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hO' : O' = O := hnone h1
      refine ⟨⟨(p, q.2.set O'), f, hO, hf, hp, ?_⟩, fun _ => hO'⟩
      show Join (q.2.set O') f.2 (qf.2.set O')
      have hfa : f.2.Allows m O := h2 ▸ ha
      rw [h1, h2, hO', hfa.set_self]
      exact Obs.join_none_left _
    · refine ⟨⟨(p, q.2.set O'), f, hO, hf, hp, ?_⟩, fun hn => hnone (h2 ▸ hn)⟩
      show Join (q.2.set O') f.2 (qf.2.set O')
      rw [h1, h2]
      exact Obs.join_none_right _
  · obtain ⟨p, -, hp⟩ := hy
    exact hp

theorem proof_scTot_ret : (scTot T).Ret := fun {_ Post _ e q} he _ hq m O ha => by
  refine Machine.safeDTot_retRev (supports_ret_of he) ⟨?_, fun _ => rfl⟩
  show ((q.1, q.2.set O) : LPart 𝔸 W T.Fml) ∈ Post e
  rw [ha.set_self]
  exact hq

theorem proof_scTot_seq (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) : (scTot T).Seq :=
  fun {_ _ _ Post _ D _ d q} hd hM hsD hq hc hk m O ha => by
    refine Machine.SafeDTotRev.bind hd hsD (SafePT.proof_names hE hW1 hM hsD hq (hc m O ha))
      fun O' D' x p' hDD hx hm => ?_
    obtain ⟨⟨hO, hnone⟩, hp'⟩ := hm
    have : SafePT Post D' (d x) (p', q.2.set O') m O' :=
      hk x (p', q.2.set O') D' hDD (supp_of_supports_ret hx) hp' hO m O' (ha.set O')
    exact Machine.SafeDTotRev.conseq this (fun O'' _ => proof_postPT_set_subset Post q.2 hnone O'')
      fun _ _ => subset_rfl

theorem proof_scTot_forget_names (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) :
    (scTot T).Forget := fun {_ Post D D' c q} hP hc hDD hq h m O ha => by
  have e : D' = D ∪ D' := (Finset.union_eq_right.2 hDD).symm
  have h' : SafePT Post (D ∪ D') c q m O := e ▸ h m O ha
  exact Machine.SafeDTotRev.conseq
    (Machine.SafeDTotRev.forget_names (Model.mt_equivariant hE) hW1 T.sem_smul T.lvl_smul
      (S₀ := fun _ => ∅) (fun O' => proof_supports_postPT hP q.2 O O')
      (fun _ => supports_emptyParts _) hc hq h')
    (fun _ _ _ hy => hy.1) fun _ _ _ hy => hy.1

theorem proof_scTot_loopT (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) : (scTot T).LoopT :=
  fun {N _ k k' K M} ρ hρ hwf {s D b e q n₀} hb hK hM hsD hbody he hqD hq m O₀ ha => by
    have hE' := Model.mt_equivariant (I := I) hE
    -- the invariant at a variant
    let J : N → PostT 𝔸 W T.Fml (I.lab k') := fun n O' D' =>
      {y | (∃ π : FinPerm 𝔸, ((y.2, q.2.set O') : LPart 𝔸 W T.Fml) ∈ M (π • n) y.1) ∧
        (q.2 = Obs.none → O' = O₀) ∧ supp y.2 ⊆ D'}
    -- the loop, for the postcondition `K` with the names of the part known
    have hloop : I.Mt.SafeDTotRev True T.sem T.lvl (Machine.namesPostT (postPT K q.2 O₀))
        (fun _ _ => ∅) D (Tree.dagger b e) q.1 m O₀ := by
      have hJ₀ : (e, q.1) ∈ J n₀ O₀ D := by
        refine ⟨⟨1, ?_⟩, fun _ => rfl, hqD⟩
        show ((q.1, q.2.set O₀) : LPart 𝔸 W T.Fml) ∈ M ((1 : FinPerm 𝔸) • n₀) e
        rw [one_smul, ha.set_self]
        exact hq
      refine Machine.SafeDTotRev.dagger (r := ρ) hwf (c := b) (sc := s) hb
        (Q := Machine.namesPostT (postPT K q.2 O₀)) (J := J)
        (Sp := fun _ _ => ∅) (m := m) ?_ (n := n₀) (D := D) (x := e) (p := q.1) (O := O₀) hsD
        (supports_ret_of he) hJ₀
      intro n O' D' x p hsc hx hm
      obtain ⟨⟨π, hπ⟩, hnone, hp⟩ := hm
      have hxD : supp x ⊆ D' := supp_of_supports_ret hx
      -- the body at the variant, knowing its names
      have h1 : SafePT (l := .prod k k')
          (Sum.elim K fun y => {q' | ∃ n', ρ n' (π • n) ∧ q' ∈ M n' y})
          (D' ∪ supp (π • n)) (b x) (p, q.2.set O') m O' :=
        hbody (π • n) x (p, q.2.set O') D' hsc hxD hp hπ m O' (ha.set O')
      -- its postcondition, which does not have the names of the variant
      let Q₀ : Finset ℕ → Set ((I.lab k ⊕ I.lab k') × Part 𝔸 W T.Fml) := fun O'' =>
        sumPost (postPT K q.2 O₀ O'')
          {y | (∃ n', ρ n' n ∧ ∃ π' : FinPerm 𝔸,
            ((y.2, q.2.set O'') : LPart 𝔸 W T.Fml) ∈ M (π' • n') y.1) ∧
            (q.2 = Obs.none → O'' = O₀)}
      have h2 : I.Mt.SafeDTotRev True T.sem T.lvl (fun O'' _ => Q₀ O'') (fun _ _ => ∅)
          (D' ∪ supp (π • n)) (b x) p m O' := by
        refine Machine.SafeDTotRev.conseq h1 (fun O'' _ y hy => ?_) fun _ _ => subset_rfl
        obtain ⟨hy1, hy2⟩ := hy
        rw [Obs.set_set] at hy1
        have hn' : q.2 = Obs.none → O'' = O₀ := fun ho =>
          (hy2 (Obs.set_eq_none.2 ho)).trans (hnone ho)
        obtain ⟨z, p'⟩ := y
        cases z with
        | inl a => exact ⟨hy1, hn'⟩
        | inr b =>
          obtain ⟨m', hm', hw⟩ := hy1
          refine ⟨⟨π⁻¹ • m', ?_, π, ?_⟩, hn'⟩
          · have := hρ π⁻¹ _ _ hm'
            rwa [inv_smul_smul] at this
          · rw [smul_inv_smul]
            exact hw
      have hQ₀ : ∀ O'', Supports (↑D' : Set 𝔸) (Q₀ O'') := fun O'' =>
        supports_set fun σ hσ y hy => by
          obtain ⟨z, p'⟩ := y
          cases z with
          | inl a =>
            exact Supports.smul_mem (proof_supports_postPT hK q.2 O₀ O'') (fun a ha => hσ a (hsc ha))
              (p := (a, p')) hy
          | inr b =>
            obtain ⟨⟨n', hn', π', hw⟩, hno⟩ := hy
            refine ⟨⟨n', hn', σ * π', ?_⟩, hno⟩
            have := hM σ (fun a ha => hσ a (hsc ha)) (π' • n') b _ hw
            rw [mul_smul]
            exact this
      have h3 := Machine.SafeDTotRev.forget_names hE' hW1 T.sem_smul T.lvl_smul (S₀ := fun _ => ∅)
        hQ₀ (fun _ => supports_emptyParts _)
        (supports_mono (Finset.union_subset hsc hxD) (hb.apply x)) hp h2
      refine Machine.SafeDTotRev.conseq h3 (fun O'' D'' y hy => ?_) fun _ _ _ hy => hy.1
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨z, p'⟩ := y
      cases z with
      | inl a => exact ⟨hy1, hy2⟩
      | inr b =>
        obtain ⟨⟨n', hn', π', hw⟩, hno⟩ := hy1
        exact ⟨n', hn', ⟨π', hw⟩, hno, hy2⟩
    exact Machine.SafeDTotRev.conseq hloop (fun _ _ _ hy => hy.1) fun _ _ => subset_rfl

end Rel

end Ref

end SSA.Designated
