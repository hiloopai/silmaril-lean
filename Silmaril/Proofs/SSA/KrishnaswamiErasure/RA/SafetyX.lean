module

public import Silmaril.SSA.KrishnaswamiErasure.RA.SafetyX.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyX.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W] {I : Interpretation 𝔸 𝒟 W} {Mem : Type} [NomSepAlg 𝔸 Mem]
  {T : ThrModel I 𝒩} {l : S.LTy}

variable {Er : RAV.Erasure 𝔸 W Mem} {MR : Machine 𝔸 (I.sig.withView 𝔸) Mem}
  {E : RAV.XFam 𝔸 I.sig Mem T.Fml}

theorem proof_supports_upQ_erasure {s : Finset 𝔸} {Post : PostL T l} (h : PostSupp s Post) (o : Obs) :
    Supports (↑s : Set 𝔸) (Er.upQ (fun _ => poolPost Post o) ∅) :=
  supports_set fun π hπ y hy => by
    refine ⟨?_, Er.cur_smul hy.2 π⟩
    have h1 := Supports.smul_mem (supports_poolPost h o) hπ (p := (y.1, Er.eraseP y.2.2)) hy.1
    have e : π • ((y.1, Er.eraseP y.2.2) : I.lab l × Part 𝔸 W T.Fml) =
        ((π • y).1, Er.eraseP (π • y).2.2) := Prod.ext rfl (Er.eraseP_smul π y.2.2).symm
    rwa [e] at h1

theorem proof_supports_upS_empty_erasure (s : Set 𝔸) :
    Supports s (Er.upS (fun _ => (∅ : Set (Part 𝔸 W T.Fml))) ∅) :=
  supports_set fun _ _ _ hy => hy.1.elim

theorem proof_xPart_ret : (xPart Er MR T E).Ret := fun {_ Post D e ρ} he hK hρ => by
  obtain ⟨O, hO⟩ := ρ.2.2.exists_set
  refine RAV.rSafeX_ret_iff.2 ⟨supports_ret_of he, hK.2.1, ⟨O, ?_⟩, hK.1⟩
  show ((Er.eraseP ρ.2.1, ρ.2.2.set O) : LPart 𝔸 W T.Fml) ∈ Post e
  rw [hO]
  exact hρ

theorem proof_xPart_frame (hvg : RAV.ViewGrows MR) : (xPart Er MR T E).Frame :=
  fun {_ Post A F D c ρ} h hρ hK => by
    obtain ⟨V, q⟩ := ρ
    obtain ⟨q₁, f, hq₁, hf, hj⟩ := hρ
    obtain ⟨r₁, r₂, hjr, e1, e2⟩ := Er.eraseP_split hj.1
    have hc := (Er.cur_join hjr.1).1 hK.1
    have hr₁ : supp (𝔸 := 𝔸) r₁ ⊆ D := by
      refine Finset.Subset.trans ?_ hK.2.2
      rw [part_W1 Er.w1 _ _ _ hjr]
      exact Finset.subset_union_left
    have hs : RSafeXP Er MR E Post D V c (r₁, q₁.2) :=
      h (V, (r₁, q₁.2)) (by
        show ((Er.eraseP r₁, q₁.2) : LPart 𝔸 W T.Fml) ∈ A
        rw [e1]
        exact hq₁) ⟨hc.1, hK.2.1, hr₁⟩
    have h2 := RAV.RSafeX.frame_sem hvg
      (F := fun V => {r : Part 𝔸 Mem T.Fml | Er.eraseP r = f.1 ∧ Er.Cur V r.1})
      (fun _ _ hV _ hr => ⟨hr.1, Er.cur_mono hr.2 hV⟩) hs hjr ⟨e2, hc.2⟩
    refine RAV.RSafeX.conseq h2 (fun _ y hy => ?_) (fun _ y hy => ?_)
    · obtain ⟨p', f', hj', ⟨⟨O, hO⟩, hcur⟩, ef, hcf⟩ := hy
      have hje : Join (Er.eraseP p') f.1 (Er.eraseP y.2.2) := ef ▸ Er.eraseP_join hj'
      refine ⟨?_, (Er.cur_join hj'.1).2 ⟨hcur, hcf⟩⟩
      show ∃ O', _ ∈ SepAlg.star (Post y.1) F
      have hjo : Join q₁.2 f.2 q.2 := hj.2
      rcases Obs.join_iff.1 hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨O', hO'⟩ := f.2.exists_set
        refine ⟨O', (Er.eraseP p', q₁.2.set O), f, hO, hf, hje, ?_⟩
        show Join (q₁.2.set O) f.2 (q.2.set O')
        rw [h1, h2, hO']
        exact Obs.join_none_left _
      · refine ⟨O, (Er.eraseP p', q₁.2.set O), f, hO, hf, hje, ?_⟩
        show Join (q₁.2.set O) f.2 (q.2.set O)
        rw [h1, h2]
        exact Obs.join_none_right _
    · obtain ⟨p', f', -, hp, -⟩ := hy
      exact hp.1.elim

theorem proof_xPart_seq (hN : RAV.XFam.Names E) : (xPart Er MR T E).Seq :=
  fun {_ _ M Post _ D _ d ρ} hd _ hsD hK hc hk => by
    obtain ⟨V, q⟩ := ρ
    refine RAV.RSafeX.bind hd hsD
      ((RAV.RSafeX.names Er.w1 hN hc hK.2.2).conseq (fun _ => subset_rfl) fun _ _ hy => hy.1)
      fun D' x V' p' hDD hx hV' hm => ?_
    obtain ⟨⟨⟨O, hO⟩, hcp⟩, hp'⟩ := hm
    have : RSafeXP Er MR E Post D' V' (d x) (p', q.2.set O) :=
      hk x (V', (p', q.2.set O)) D' hDD (supp_of_supports_ret hx) ⟨hcp, hV', hp'⟩ hO
    unfold RSafeXP at this
    rwa [poolPost_set] at this

theorem proof_xPart_forget (hE : MR.Equivariant) (hEq : RAV.XFam.Equiv E) (hFg : RAV.XFam.Forget E) :
    (xPart Er MR T E).Forget :=
  fun {_ Post D D' c ρ} hP hc hDD hK h => by
    obtain ⟨V, q⟩ := ρ
    have e : D' = D ∪ D' := (Finset.union_eq_right.2 hDD).symm
    have h' : RSafeXP Er MR E Post (D ∪ D') V c q := e ▸ h
    exact RAV.RSafeX.conseq
      (RAV.RSafeX.forget_names hE Er.w1 hEq hFg (semUp_smul_erasure Er T)
        (Q₀ := Er.upQ (fun _ => poolPost Post q.2) ∅)
        (S₀ := Er.upS (fun _ => (∅ : Set (Part 𝔸 W T.Fml))) ∅)
        (proof_supports_upQ_erasure hP q.2) (proof_supports_upS_empty_erasure _) hc hK.2.1 hK.2.2 h')
      (fun _ _ hy => hy.1) fun _ _ hy => hy.1

theorem proof_xPart_loop (hN : RAV.XFam.Names E) : (xPart Er MR T E).Loop :=
  fun {k k' K M s D b e ρ} hb _ _ hsD hbody he hKn hρ => by
    obtain ⟨V, q⟩ := ρ
    obtain ⟨O₀, hO₀⟩ := q.2.exists_set
    -- the loop, for the postcondition `K` with the names of the part known
    have hloop : RAV.RSafeX MR (Er.semUp T.sem) E
        (fun D => {y | y ∈ Er.upQ (fun _ => poolPost K q.2) D ∧ supp (𝔸 := 𝔸) y.2.2 ⊆ D})
        (Er.upS fun _ => (∅ : Set (Part 𝔸 W T.Fml))) D V (Tree.dagger b e) q.1 := by
      refine RAV.RSafeX.dagger hb
        (J := fun D => {y | y ∈ Er.upQ (fun _ => poolPost M q.2) D ∧ supp (𝔸 := 𝔸) y.2.2 ⊆ D})
        (fun D' x V' p hsc hx hV' hm => ?_) hsD (supports_ret_of he) hKn.2.1
        ⟨⟨⟨O₀, by rw [hO₀]; exact hρ⟩, hKn.1⟩, hKn.2.2⟩
      obtain ⟨⟨⟨O, hO⟩, hcp⟩, hp⟩ := hm
      have h1 : RSafeXP Er MR E (l := .prod k k') (Sum.elim K M) D' V' (b x) (p, q.2.set O) :=
        hbody x (V', (p, q.2.set O)) D' hsc (supp_of_supports_ret hx) ⟨hcp, hV', hp⟩ hO
      refine RAV.RSafeX.conseq (RAV.RSafeX.names Er.w1 hN h1 hp) (fun D'' y hy => ?_)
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
