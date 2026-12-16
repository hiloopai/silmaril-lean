module

public import Silmaril.SSA.KrishnaswamiDec16.RA.SafeLaws.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafeLaws.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

private theorem join_xchg {L : Type} [SepAlg L] {a f af b w : L} (h1 : Join a f af)
    (h2 : Join af b w) : ∃ ab, Join a b ab ∧ Join ab f w := by
  obtain ⟨fb, h3, h4⟩ := join_assoc h1 h2
  exact join_assoc' h4 (join_comm h3)

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X]

theorem RSafeDF.proof_node_map {Y : Type} [Nominal 𝔸 Y] {R₀ : RSafeRel 𝔸 S Mem Fml X}
    {R : RSafeRel 𝔸 S Mem Fml Y} {Q : RPostQ 𝔸 Mem Fml X} {Q' : RPostQ 𝔸 Mem Fml Y}
    {Sp Sp' : RPostS 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml}
    {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    {κ' : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y}
    (hsup : Supports (↑D : Set 𝔸) (Tree.node a κ'))
    (hF : RSafeDF MR semR R₀ Q Sp D V (Tree.node a κ) p)
    (hstop : (V, p) ∈ Sp D → (V, p) ∈ Sp' D)
    (hmain : ∀ D' V' r p', D ⊆ D' → R₀ Q Sp D' V' (κ r) p' → R Q' Sp' D' V' (κ' r) p')
    (hchild : ∀ D' V' r p' (Qf : Fml), D ⊆ D' →
      R₀ (fun _ => ∅) (stopPost semR Qf) D' V' (κ r) p' →
      R (fun _ => ∅) (stopPost semR Qf) D' V' (κ' r) p') :
    RSafeDF MR semR R Q' Sp' D V (Tree.node a κ') p where
  sup := hsup
  view := hF.view
  ret x e := (Tree.ret_ne_node _ _ _ e.symm).elim
  stop κ₁ e := by
    obtain rfl := Tree.node_act_inj e
    exact hstop (hF.stop κ rfl)
  base k v κ₁ e := by
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    intro g m hj
    obtain ⟨hnf, hst⟩ := hF.base k v κ rfl g m hj
    refine ⟨hnf, fun B b V' m' hs hd => ?_⟩
    obtain ⟨p', hj', hr⟩ := hst B b V' m' hs hd
    exact ⟨p', hj', hmain _ _ b _ (Finset.subset_union_left.trans Finset.subset_union_left) hr⟩
  fork P Qf κ₁ e := by
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    obtain ⟨hP, pc, pp, hpc, hj, h⟩ := hF.fork P Qf κ rfl
    exact ⟨hP, pc, pp, hpc, hj, fun a ha =>
      ⟨hchild _ _ _ _ Qf (Finset.subset_insert a D) (h a ha).1, fun pp' hpp =>
        hmain _ _ _ _ (Finset.subset_insert a D) ((h a ha).2 pp' hpp)⟩⟩
  join a₁ κ₁ e := by
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    obtain ⟨Qf, p₀, hj, h⟩ := hF.join a₁ κ rfl
    exact ⟨Qf, p₀, hj, fun Va pq hpq p' hp' =>
      hmain _ _ _ _ (Finset.subset_union_left.trans Finset.subset_union_left) (h Va pq hpq p' hp')⟩
  detach a₁ κ₁ e := by
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a₁ κ rfl
    exact ⟨Qf, p₀, hj, he, hmain _ _ _ _ subset_rfl h⟩
  newlock Rf κ₁ e := by
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    obtain ⟨hP, pR, p₀, hm, hj, h⟩ := hF.newlock Rf κ rfl
    exact ⟨hP, pR, p₀, hm, hj, fun ℓ hl p' hp' =>
      hmain _ _ _ _ (Finset.subset_insert ℓ D) (h ℓ hl p' hp')⟩
  acquire ℓ κ₁ e := by
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire ℓ κ rfl
    exact ⟨cl, p₀, hh, hj, fun Vl pR hpR p₁ p' h1 h2 =>
      hmain _ _ _ _ (Finset.subset_union_left.trans Finset.subset_union_left)
        (h Vl pR hpR p₁ p' h1 h2)⟩
  release ℓ κ₁ e := by
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', h⟩ := hF.release ℓ κ rfl
    exact ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', fun p' hp' =>
      hmain _ _ _ _ subset_rfl (h p' hp')⟩
  destroy ℓ κ₁ e := by
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ rfl
    exact ⟨Rf, p₀, hj, fun Vl pR hpR p' hp' =>
      hmain _ _ _ _ (Finset.subset_union_left.trans Finset.subset_union_left)
        (h Vl pR hpR p' hp')⟩

theorem RSafeD.proof_bind {Y : Type} [Nominal 𝔸 Y] {D : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 Mem Fml}
    {Q : RPostQ 𝔸 Mem Fml X} {Q' : RPostQ 𝔸 Mem Fml Y} {Sp : RPostS 𝔸 Mem Fml} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (hc : RSafeD MR semR Q Sp D V c p)
    (hk : ∀ D' x V' p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      supp (𝔸 := 𝔸) V' ⊆ D' → (x, V', p') ∈ Q D' → RSafeD MR semR Q' Sp D' V' (d x) p') :
    RSafeD MR semR Q' Sp D V (Tree.bind c d) p := by
  refine RSafeD.coind (R := fun Q' Sp D' V t k => RSafeD MR semR Q' Sp D' V t k ∨
    ∃ (Q : RPostQ 𝔸 Mem Fml X) (c : Tree (thrSigF 𝔸 Fml S).R X),
      t = Tree.bind c d ∧ D ⊆ D' ∧ RSafeD MR semR Q Sp D' V c k ∧
      ∀ D'' x V' p', D ⊆ D'' →
        Supports (↑D'' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
        supp (𝔸 := 𝔸) V' ⊆ D'' → (x, V', p') ∈ Q D'' →
        RSafeD MR semR Q' Sp D'' V' (d x) p') ?_ (Or.inr ⟨Q, c, rfl, subset_rfl, hc, hk⟩)
  rintro Q' Sp D' V t k (hs | ⟨Q, c, rfl, hDD, hc, hk⟩)
  · exact hs.unfold.mono fun _ _ _ _ _ _ h => Or.inl h
  · rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind]
      exact rSafeDF_bot hc.supp_view
    · rw [Tree.ret_bind]
      exact (hk D' x V k hDD hc.supports hc.supp_view (hc.unfold.ret x rfl)).unfold.mono
        fun _ _ _ _ _ _ h => Or.inl h
    · have hsup := Tree.supports_bind hc.supports hd
      rw [← Finset.coe_union, Tree.bind_node] at hsup
      rw [Tree.bind_node]
      exact hc.unfold.proof_node_map
        (supports_mono (Finset.union_subset subset_rfl (hsd.trans hDD)) hsup) id
        (fun D'' V' r p' hD h => Or.inr ⟨Q, κ r, rfl, hDD.trans hD, h, hk⟩)
        (fun D'' V' r p' Qf hD h => Or.inr ⟨fun _ => ∅, κ r, rfl, hDD.trans hD, h,
          fun _ _ _ _ _ _ _ hm => False.elim hm⟩)

theorem RSafeD.proof_frame {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸}
    {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 Mem Fml}
    (hs : RSafeD MR semR Q Sp D V c p) (hj : Join p f pf) :
    RSafeD MR semR (framePostR Q f) (frameStopR Sp f) D V c pf := by
  refine RSafeD.coind (R := fun Q' Sp' D V c k => RSafeD MR semR Q' Sp' D V c k ∨
    ∃ (Q : RPostQ 𝔸 Mem Fml X) (Sp : RPostS 𝔸 Mem Fml) (h : Part 𝔸 Mem Fml),
      Q' = framePostR Q f ∧ Sp' = frameStopR Sp f ∧ Join h f k ∧ RSafeD MR semR Q Sp D V c h) ?_
    (Or.inr ⟨Q, Sp, p, rfl, rfl, hj, hs⟩)
  clear hs hj Q Sp D V c p pf
  rintro Q' Sp' D V c pf (hs | ⟨Q, Sp, p, rfl, rfl, hj, hs⟩)
  · exact hs.unfold.mono fun _ _ _ _ _ _ h => Or.inl h
  have hF := hs.unfold
  have hmain : ∀ (D' : Finset 𝔸) (V' : RA.View 𝔸) (c' : Tree (thrSigF 𝔸 Fml S).R X)
      (p' pf' : Part 𝔸 Mem Fml), Join p' f pf' → RSafeD MR semR Q Sp D' V' c' p' →
      (RSafeD MR semR (framePostR Q f) (frameStopR Sp f) D' V' c' pf' ∨
        ∃ (Q₁ : RPostQ 𝔸 Mem Fml X) (Sp₁ : RPostS 𝔸 Mem Fml) (h : Part 𝔸 Mem Fml),
          framePostR Q f = framePostR Q₁ f ∧ frameStopR Sp f = frameStopR Sp₁ f ∧ Join h f pf' ∧
            RSafeD MR semR Q₁ Sp₁ D' V' c' h) :=
    fun _ _ _ p' _ hj' h => Or.inr ⟨Q, Sp, p', rfl, rfl, hj', h⟩
  exact
    { sup := hF.sup
      view := hF.view
      ret := fun x e => ⟨p, hj, hF.ret x e⟩
      stop := fun κ e => ⟨p, hj, hF.stop κ e⟩
      base := fun k v κ e g m hm => by
        obtain ⟨g₁, hg₁, hm₁⟩ := join_assoc hj.1 hm
        obtain ⟨hnf, hst⟩ := hF.base k v κ e g₁ m hm₁
        refine ⟨hnf, fun B b V' m' hstep hd => ?_⟩
        obtain ⟨p', hj', hr⟩ := hst B b V' m' hstep hd
        obtain ⟨p'', h1, h2⟩ := join_assoc' hj' hg₁
        exact ⟨p'', h2, hmain _ _ _ (p', p.2) _ ⟨h1, hj.2⟩ hr⟩
      fork := fun P Qf κ e => by
        obtain ⟨hP, pc, pp, hpc, hj₀, hh⟩ := hF.fork P Qf κ e
        obtain ⟨ppf, h1, h2⟩ := join_assoc hj₀ hj
        refine ⟨hP, pc, ppf, hpc, h2, fun a ha => ⟨Or.inl (hh a ha).1, fun pp' hpp => ?_⟩⟩
        obtain ⟨pp'', h3, h4⟩ := join_xchg h1 hpp
        exact hmain _ _ _ _ _ h4 ((hh a ha).2 pp'' h3)
      join := fun a κ e => by
        obtain ⟨Qf, p₀, hj₀, hh⟩ := hF.join a κ e
        obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
        refine ⟨Qf, p₀f, h2, fun Va pq hpq p' hp' => ?_⟩
        obtain ⟨p'', h3, h4⟩ := join_xchg h1 hp'
        exact hmain _ _ _ _ _ h4 (hh Va pq hpq p'' h3)
      detach := fun a κ e => by
        obtain ⟨Qf, p₀, hj₀, he, hh⟩ := hF.detach a κ e
        obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
        exact ⟨Qf, p₀f, h2, he, hmain _ _ _ _ _ h1 hh⟩
      newlock := fun Rf κ e => by
        obtain ⟨hP, pR, p₀, hm, hj₀, hh⟩ := hF.newlock Rf κ e
        obtain ⟨p₀f, h1, h2⟩ := join_assoc hj₀ hj
        refine ⟨hP, pR, p₀f, hm, h2, fun ℓ hl p' hp' => ?_⟩
        obtain ⟨p'', h3, h4⟩ := join_xchg h1 hp'
        exact hmain _ _ _ _ _ h4 (hh ℓ hl p'' h3)
      acquire := fun ℓ κ e => by
        obtain ⟨cl, p₀, hh, hj₀, hc⟩ := hF.acquire ℓ κ e
        obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
        refine ⟨cl, p₀f, hh, h2, fun Vl pR hpR p₁' p' hp₁ hp' => ?_⟩
        obtain ⟨p₁, h3, h4⟩ := join_xchg h1 hp₁
        obtain ⟨p'', h5, h6⟩ := join_xchg h4 hp'
        exact hmain _ _ _ _ _ h6 (hc Vl pR hpR p₁ p'' h3 h5)
      release := fun ℓ κ e => by
        obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj₀, hm, hj₁, hc⟩ := hF.release ℓ κ e
        obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
        obtain ⟨p₁f, h3, h4⟩ := join_assoc hj₁ h1
        refine ⟨cl, p₀f, pR, p₁f, hh, hpr, h2, hm, h4, fun p' hp' => ?_⟩
        obtain ⟨p'', h5, h6⟩ := join_xchg h3 hp'
        exact hmain _ _ _ _ _ h6 (hc p'' h5)
      destroy := fun ℓ κ e => by
        obtain ⟨Rf, p₀, hj₀, hh⟩ := hF.destroy ℓ κ e
        obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
        refine ⟨Rf, p₀f, h2, fun Vl pR hpR p' hp' => ?_⟩
        obtain ⟨p'', h3, h4⟩ := join_xchg h1 hp'
        exact hmain _ _ _ _ _ h4 (hh Vl pR hpR p'' h3) }

theorem RSafeD.proof_above (hmono : ViewGrows MR) {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml}
    {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}
    (hs : RSafeD MR semR Q Sp D V c p) :
    RSafeD MR semR (abovePostR Q V) (aboveStopR Sp V) D V c p := by
  refine RSafeD.coind (R := fun Q' Sp' D V c p => RSafeD MR semR Q' Sp' D V c p ∨
    ∃ (Q : RPostQ 𝔸 Mem Fml X) (Sp : RPostS 𝔸 Mem Fml) (V₀ : RA.View 𝔸),
      Q' = abovePostR Q V₀ ∧ Sp' = aboveStopR Sp V₀ ∧ V₀ ≤ V ∧ RSafeD MR semR Q Sp D V c p) ?_
    (Or.inr ⟨Q, Sp, V, rfl, rfl, le_rfl, hs⟩)
  clear hs Q Sp D V c p
  rintro Q' Sp' D V c p (hs | ⟨Q, Sp, V₀, rfl, rfl, hV, hs⟩)
  · exact hs.unfold.mono fun _ _ _ _ _ _ h => Or.inl h
  have hF := hs.unfold
  have mk : ∀ (D' : Finset 𝔸) (V' : RA.View 𝔸) (c' : Tree (thrSigF 𝔸 Fml S).R X)
      (p' : Part 𝔸 Mem Fml), V₀ ≤ V' → RSafeD MR semR Q Sp D' V' c' p' →
      (RSafeD MR semR (abovePostR Q V₀) (aboveStopR Sp V₀) D' V' c' p' ∨
        ∃ (Q₁ : RPostQ 𝔸 Mem Fml X) (Sp₁ : RPostS 𝔸 Mem Fml) (V₁ : RA.View 𝔸),
          abovePostR Q V₀ = abovePostR Q₁ V₁ ∧ aboveStopR Sp V₀ = aboveStopR Sp₁ V₁ ∧ V₁ ≤ V' ∧
            RSafeD MR semR Q₁ Sp₁ D' V' c' p') :=
    fun _ _ _ _ h hs => Or.inr ⟨Q, Sp, V₀, rfl, rfl, h, hs⟩
  exact
    { sup := hF.sup
      view := hF.view
      ret := fun x e => ⟨hF.ret x e, hV⟩
      stop := fun κ e => ⟨hF.stop κ e, hV⟩
      base := fun k v κ e g m hj => by
        obtain ⟨hnf, hst⟩ := hF.base k v κ e g m hj
        refine ⟨hnf, fun B b V' m' hstep hd => ?_⟩
        obtain ⟨p', hj', hr⟩ := hst B b V' m' hstep hd
        exact ⟨p', hj', mk _ _ _ _ (hV.trans (hmono k v V m B b V' m' hstep)) hr⟩
      fork := fun P Qf κ e => by
        obtain ⟨hP, pc, pp, hpc, hj, h⟩ := hF.fork P Qf κ e
        exact ⟨hP, pc, pp, hpc, hj, fun a ha =>
          ⟨Or.inl (h a ha).1, fun pp' hpp => mk _ _ _ _ hV ((h a ha).2 pp' hpp)⟩⟩
      join := fun a κ e => by
        obtain ⟨Qf, p₀, hj, h⟩ := hF.join a κ e
        exact ⟨Qf, p₀, hj, fun Va pq hpq p' hp' =>
          mk _ _ _ _ (hV.trans (RA.View.le_sup_left V Va)) (h Va pq hpq p' hp')⟩
      detach := fun a κ e => by
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
        exact ⟨Qf, p₀, hj, he, mk _ _ _ _ hV h⟩
      newlock := fun Rf κ e => by
        obtain ⟨hP, pR, p₀, hm, hj, h⟩ := hF.newlock Rf κ e
        exact ⟨hP, pR, p₀, hm, hj, fun ℓ hl p' hp' => mk _ _ _ _ hV (h ℓ hl p' hp')⟩
      acquire := fun ℓ κ e => by
        obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire ℓ κ e
        exact ⟨cl, p₀, hh, hj, fun Vl pR hpR p₁ p' h1 h2 =>
          mk _ _ _ _ (hV.trans (RA.View.le_sup_left V Vl)) (h Vl pR hpR p₁ p' h1 h2)⟩
      release := fun ℓ κ e => by
        obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', h⟩ := hF.release ℓ κ e
        exact ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', fun p' hp' => mk _ _ _ _ hV (h p' hp')⟩
      destroy := fun ℓ κ e => by
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
        exact ⟨Rf, p₀, hj, fun Vl pR hpR p' hp' =>
          mk _ _ _ _ (hV.trans (RA.View.le_sup_left V Vl)) (h Vl pR hpR p' hp')⟩ }

theorem RSafeD.proof_frame_sem (hmono : ViewGrows MR) {F : RA.View 𝔸 → Set (Part 𝔸 Mem Fml)}
    (hF : ∀ V V', V ≤ V' → F V ⊆ F V') {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml}
    {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 Mem Fml}
    (hs : RSafeD MR semR Q Sp D V c p) (hj : Join p f pf) (hf : f ∈ F V) :
    RSafeD MR semR
      (fun D => {y | ∃ p' f', Join p' f' y.2.2 ∧ (y.1, y.2.1, p') ∈ Q D ∧ f' ∈ F y.2.1})
      (fun D => {y | ∃ p' f', Join p' f' y.2 ∧ (y.1, p') ∈ Sp D ∧ f' ∈ F y.1}) D V c pf :=
  ((hs.proof_frame hj).proof_above hmono).conseq
    (fun _ _ hy => by
      obtain ⟨⟨p', hj', hq⟩, hV⟩ := hy
      exact ⟨p', f, hj', hq, hF _ _ hV hf⟩)
    (fun _ _ hy => by
      obtain ⟨⟨p', hj', hq⟩, hV⟩ := hy
      exact ⟨p', f, hj', hq, hF _ _ hV hf⟩)

end RAV

end SSA
