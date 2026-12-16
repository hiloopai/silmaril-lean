module

public import Silmaril.SSA.KrishnaswamiDec16.RA.SafeTotLaws.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafeTotLaws.lean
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
  [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {tot : Prop} {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {lvl : Fml → ℕ} {X : Type} [Nominal 𝔸 X]

theorem proof_rSafeDTF_bot {R : RSafeRelT 𝔸 S Mem Fml X} {Q : RPostQT 𝔸 Mem Fml X}
    {Sp : RPostST 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (hV : supp (𝔸 := 𝔸) V ⊆ D) (ht : ¬ tot) :
    RSafeDTF MR tot semR lvl R Q Sp D V (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p m O where
  sup π _ := Tree.smul_bot π
  view := hV
  bot _ := ht
  ret x e := (Tree.bot_ne_ret x e).elim
  stop κ e := (Tree.bot_ne_node _ κ e).elim
  base _ _ κ e := (Tree.bot_ne_node _ κ e).elim
  fork _ _ κ e := (Tree.bot_ne_node _ κ e).elim
  join _ κ e := (Tree.bot_ne_node _ κ e).elim
  detach _ κ e := (Tree.bot_ne_node _ κ e).elim
  newlock _ κ e := (Tree.bot_ne_node _ κ e).elim
  acquire _ κ e := (Tree.bot_ne_node _ κ e).elim
  release _ κ e := (Tree.bot_ne_node _ κ e).elim
  destroy _ κ e := (Tree.bot_ne_node _ κ e).elim

section Weaken

variable {Q Q' : RPostQT 𝔸 Mem Fml X} {Sp Sp' : RPostST 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} {m : WithTop ℕ}
  {O : Finset ℕ}

theorem RSafeDTot.proof_rel (r : Finset 𝔸 → Finset 𝔸 → Prop) (hsub : ∀ D₁ D₂, r D₁ D₂ → D₁ ⊆ D₂)
    (hun : ∀ D₁ D₂ s, r D₁ D₂ → r (D₁ ∪ s) (D₂ ∪ s))
    (hins : ∀ D₁ D₂ a, r D₁ D₂ → r (insert a D₁) (insert a D₂))
    (hs : RSafeDTot MR tot semR lvl Q Sp D V c p m O) (hD : r D D')
    (hQ : ∀ O D₁ D₂, r D₁ D₂ → Q O D₁ ⊆ Q' O D₂)
    (hSp : ∀ O D₁ D₂, r D₁ D₂ → Sp O D₁ ⊆ Sp' O D₂) :
    RSafeDTot MR tot semR lvl Q' Sp' D' V c p m O := by
  refine RSafeDTot.induction (P := fun Q Sp D V c p m O => ∀ (Q' : RPostQT 𝔸 Mem Fml X)
    (Sp' : RPostST 𝔸 Mem Fml) (D' : Finset 𝔸), r D D' →
      (∀ O D₁ D₂, r D₁ D₂ → Q O D₁ ⊆ Q' O D₂) → (∀ O D₁ D₂, r D₁ D₂ → Sp O D₁ ⊆ Sp' O D₂) →
      RSafeDTot MR tot semR lvl Q' Sp' D' V c p m O) ?_ hs Q' Sp' D' hD hQ hSp
  intro Q Sp D V c p m O hF Q' Sp' D' hD hQ hSp
  have hDD := hsub D D' hD
  exact RSafeDTot.fold
    { sup := supports_mono hDD hF.sup
      view := hF.view.trans hDD
      bot := hF.bot
      ret := fun x e => hQ O D D' hD (hF.ret x e)
      stop := fun κ e => hSp O D D' hD (hF.stop κ e)
      base := fun k v κ e g w hj => by
        obtain ⟨hnf, hne, hst⟩ := hF.base k v κ e g w hj
        refine ⟨hnf, hne, fun B b V' w' hstep hd => ?_⟩
        obtain ⟨p', hj', hr⟩ := hst B b V' w' hstep (hd.mono_right hDD)
        exact ⟨p', hj', hr.2 Q' Sp' _ (hun _ _ _ (hun _ _ _ hD)) hQ hSp⟩
      fork := fun P Qf κ e => by
        obtain ⟨hP, pc, pp, hpc, hj, hn, h⟩ := hF.fork P Qf κ e
        refine ⟨hP, pc, pp, hpc, hj, hn, fun a ha => ?_⟩
        have ha' : a ∉ D := fun h' => ha (hDD h')
        exact ⟨(h a ha').1.2 _ _ _ (hins _ _ a hD) (fun _ _ _ _ => Set.Subset.rfl)
            (fun _ _ _ _ => Set.Subset.rfl),
          fun pp' hpp => ((h a ha').2 pp' hpp).2 Q' Sp' _ (hins _ _ a hD) hQ hSp⟩
      join := fun a κ e => by
        obtain ⟨Qf, p₀, hj, hb, h⟩ := hF.join a κ e
        exact ⟨Qf, p₀, hj, hb, fun Va pq hpq p' hp' =>
          (h Va pq hpq p' hp').2 Q' Sp' _ (hun _ _ _ (hun _ _ _ hD)) hQ hSp⟩
      detach := fun a κ e => by
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
        exact ⟨Qf, p₀, hj, he, h.2 Q' Sp' _ hD hQ hSp⟩
      newlock := fun Rf κ e => by
        obtain ⟨hP, pR, p₀, hm, hj, hn, h⟩ := hF.newlock Rf κ e
        exact ⟨hP, pR, p₀, hm, hj, hn, fun ℓ hl p' hp' =>
          (h ℓ (fun h' => hl (hDD h')) p' hp').2 Q' Sp' _ (hins _ _ ℓ hD) hQ hSp⟩
      acquire := fun ℓ κ e => by
        obtain ⟨cl, p₀, hh, hj, hb, h⟩ := hF.acquire ℓ κ e
        exact ⟨cl, p₀, hh, hj, hb, fun Vl pR hpR p₁ p' h1 h2 =>
          (h Vl pR hpR p₁ p' h1 h2).2 Q' Sp' _ (hun _ _ _ (hun _ _ _ hD)) hQ hSp⟩
      release := fun ℓ κ e => by
        obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', hn, h⟩ := hF.release ℓ κ e
        exact ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', hn, fun p' hp' =>
          (h p' hp').2 Q' Sp' _ hD hQ hSp⟩
      destroy := fun ℓ κ e => by
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
        exact ⟨Rf, p₀, hj, fun Vl pR hpR p' hp' =>
          (h Vl pR hpR p' hp').2 Q' Sp' _ (hun _ _ _ (hun _ _ _ hD)) hQ hSp⟩ }

theorem RSafeDTot.proof_conseq (hs : RSafeDTot MR tot semR lvl Q Sp D V c p m O)
    (hQ : ∀ O D, Q O D ⊆ Q' O D) (hSp : ∀ O D, Sp O D ⊆ Sp' O D) :
    RSafeDTot MR tot semR lvl Q' Sp' D V c p m O :=
  RSafeDTot.proof_rel (fun D₁ D₂ => D₁ = D₂) (fun _ _ e => e ▸ subset_rfl) (fun _ _ _ e => e ▸ rfl)
    (fun _ _ _ e => e ▸ rfl) hs rfl (fun O D₁ _ e => e ▸ hQ O D₁) (fun O D₁ _ e => e ▸ hSp O D₁)

end Weaken

theorem RSafeDTF.proof_node_map {Y : Type} [Nominal 𝔸 Y] {R₀ : RSafeRelT 𝔸 S Mem Fml X}
    {R : RSafeRelT 𝔸 S Mem Fml Y} {Q : RPostQT 𝔸 Mem Fml X} {Q' : RPostQT 𝔸 Mem Fml Y}
    {Sp Sp' : RPostST 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml}
    {m : WithTop ℕ} {O : Finset ℕ}
    {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    {κ' : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y}
    (hsup : Supports (↑D : Set 𝔸) (Tree.node a κ'))
    (hF : RSafeDTF MR tot semR lvl R₀ Q Sp D V (Tree.node a κ) p m O)
    (hstop : (V, p) ∈ Sp O D → (V, p) ∈ Sp' O D)
    (hmain : ∀ D' V' r p' O', D ⊆ D' → R₀ Q Sp D' V' (κ r) p' m O' →
      R Q' Sp' D' V' (κ' r) p' m O')
    (hchild : ∀ D' V' r p' (Qf : Fml), D ⊆ D' →
      R₀ (fun _ _ => ∅) (stopPostT tot semR Qf) D' V' (κ r) p' (lvl Qf) ∅ →
      R (fun _ _ => ∅) (stopPostT tot semR Qf) D' V' (κ' r) p' (lvl Qf) ∅) :
    RSafeDTF MR tot semR lvl R Q' Sp' D V (Tree.node a κ') p m O where
  sup := hsup
  view := hF.view
  bot e := (Tree.bot_ne_node _ _ e.symm).elim
  ret x e := (Tree.ret_ne_node _ _ _ e.symm).elim
  stop κ₁ e := by
    obtain rfl := Tree.node_act_inj e
    exact hstop (hF.stop κ rfl)
  base k v κ₁ e := by
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    intro g w hj
    obtain ⟨hnf, hne, hst⟩ := hF.base k v κ rfl g w hj
    refine ⟨hnf, hne, fun B b V' w' hs hd => ?_⟩
    obtain ⟨p', hj', hr⟩ := hst B b V' w' hs hd
    exact ⟨p', hj', hmain _ _ b _ _ (Finset.subset_union_left.trans Finset.subset_union_left) hr⟩
  fork P Qf κ₁ e := by
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    obtain ⟨hP, pc, pp, hpc, hj, hn, h⟩ := hF.fork P Qf κ rfl
    exact ⟨hP, pc, pp, hpc, hj, hn, fun a ha =>
      ⟨hchild _ _ _ _ Qf (Finset.subset_insert a D) (h a ha).1, fun pp' hpp =>
        hmain _ _ _ _ _ (Finset.subset_insert a D) ((h a ha).2 pp' hpp)⟩⟩
  join a₁ κ₁ e := by
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    obtain ⟨Qf, p₀, hj, hb, h⟩ := hF.join a₁ κ rfl
    exact ⟨Qf, p₀, hj, hb, fun Va pq hpq p' hp' =>
      hmain _ _ _ _ _ (Finset.subset_union_left.trans Finset.subset_union_left)
        (h Va pq hpq p' hp')⟩
  detach a₁ κ₁ e := by
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a₁ κ rfl
    exact ⟨Qf, p₀, hj, he, hmain _ _ _ _ _ subset_rfl h⟩
  newlock Rf κ₁ e := by
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    obtain ⟨hP, pR, p₀, hm, hj, hn, h⟩ := hF.newlock Rf κ rfl
    exact ⟨hP, pR, p₀, hm, hj, hn, fun ℓ hl p' hp' =>
      hmain _ _ _ _ _ (Finset.subset_insert ℓ D) (h ℓ hl p' hp')⟩
  acquire ℓ κ₁ e := by
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    obtain ⟨cl, p₀, hh, hj, hb, h⟩ := hF.acquire ℓ κ rfl
    exact ⟨cl, p₀, hh, hj, hb, fun Vl pR hpR p₁ p' h1 h2 =>
      hmain _ _ _ _ _ (Finset.subset_union_left.trans Finset.subset_union_left)
        (h Vl pR hpR p₁ p' h1 h2)⟩
  release ℓ κ₁ e := by
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', hn, h⟩ := hF.release ℓ κ rfl
    exact ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', hn, fun p' hp' =>
      hmain _ _ _ _ _ subset_rfl (h p' hp')⟩
  destroy ℓ κ₁ e := by
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ rfl
    exact ⟨Rf, p₀, hj, fun Vl pR hpR p' hp' =>
      hmain _ _ _ _ _ (Finset.subset_union_left.trans Finset.subset_union_left)
        (h Vl pR hpR p' hp')⟩

theorem RSafeDTot.proof_bind {Y : Type} [Nominal 𝔸 Y] {D : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 Mem Fml}
    {m : WithTop ℕ} {O : Finset ℕ} {Q : RPostQT 𝔸 Mem Fml X} {Q' : RPostQT 𝔸 Mem Fml Y}
    {Sp : RPostST 𝔸 Mem Fml} {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : RSafeDTot MR tot semR lvl Q Sp D V c p m O)
    (hk : ∀ O' D' x V' p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      supp (𝔸 := 𝔸) V' ⊆ D' → (x, V', p') ∈ Q O' D' →
      RSafeDTot MR tot semR lvl Q' Sp D' V' (d x) p' m O') :
    RSafeDTot MR tot semR lvl Q' Sp D V (Tree.bind c d) p m O := by
  refine RSafeDTot.induction (P := fun Q Sp D V c p m O => ∀ Q' : RPostQT 𝔸 Mem Fml Y, sd ⊆ D →
    (∀ O' D' x V' p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      supp (𝔸 := 𝔸) V' ⊆ D' → (x, V', p') ∈ Q O' D' →
      RSafeDTot MR tot semR lvl Q' Sp D' V' (d x) p' m O') →
    RSafeDTot MR tot semR lvl Q' Sp D V (Tree.bind c d) p m O) ?_ hc Q' hsd hk
  intro Q Sp D V c p m O hF Q' hsd hk
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [Tree.bot_bind]
    exact RSafeDTot.fold (proof_rSafeDTF_bot hF.view (hF.bot rfl))
  · rw [Tree.ret_bind]
    exact hk O D x V p subset_rfl hF.sup hF.view (hF.ret x rfl)
  · have hsup := Tree.supports_bind hF.sup hd
    rw [← Finset.coe_union, Tree.bind_node] at hsup
    rw [Tree.bind_node]
    exact RSafeDTot.fold (hF.proof_node_map
      (supports_mono (Finset.union_subset subset_rfl hsd) hsup) id
      (fun D' V' r p' O' hD h => h.2 Q' (hsd.trans hD) fun O'' D'' x V'' p'' hD' =>
        hk O'' D'' x V'' p'' (hD.trans hD'))
      (fun D' V' r p' Qf hD h => h.2 (fun _ _ => ∅) (hsd.trans hD)
        fun _ _ _ _ _ _ _ _ hm => False.elim hm))

theorem RSafeDTot.proof_frame {Q : RPostQT 𝔸 Mem Fml X} {Sp : RPostST 𝔸 Mem Fml} {D : Finset 𝔸}
    {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 Mem Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (hs : RSafeDTot MR tot semR lvl Q Sp D V c p m O) (hj : Join p f pf) :
    RSafeDTot MR tot semR lvl (framePostRT Q f) (frameStopRT Sp f) D V c pf m O := by
  refine RSafeDTot.induction (P := fun Q Sp D V c p m O => ∀ pf, Join p f pf →
    RSafeDTot MR tot semR lvl (framePostRT Q f) (frameStopRT Sp f) D V c pf m O) ?_ hs pf hj
  intro Q Sp D V c p m O hF pf hj
  exact RSafeDTot.fold
    { sup := hF.sup
      view := hF.view
      bot := hF.bot
      ret := fun x e => ⟨p, hj, hF.ret x e⟩
      stop := fun κ e => ⟨p, hj, hF.stop κ e⟩
      base := fun k v κ e g w hw => by
        obtain ⟨g₁, hg₁, hw₁⟩ := join_assoc hj.1 hw
        obtain ⟨hnf, hne, hst⟩ := hF.base k v κ e g₁ w hw₁
        refine ⟨hnf, hne, fun B b V' w' hstep hd => ?_⟩
        obtain ⟨p', hj', hr⟩ := hst B b V' w' hstep hd
        obtain ⟨p'', h1, h2⟩ := join_assoc' hj' hg₁
        exact ⟨p'', h2, hr.2 (p'', pf.2) ⟨h1, hj.2⟩⟩
      fork := fun P Qf κ e => by
        obtain ⟨hP, pc, pp, hpc, hj₀, hn, hh⟩ := hF.fork P Qf κ e
        obtain ⟨ppf, h1, h2⟩ := join_assoc hj₀ hj
        refine ⟨hP, pc, ppf, hpc, h2, hn, fun a ha => ⟨(hh a ha).1.1, fun pp' hpp => ?_⟩⟩
        obtain ⟨pp'', h3, h4⟩ := join_xchg h1 hpp
        exact ((hh a ha).2 pp'' h3).2 _ h4
      join := fun a κ e => by
        obtain ⟨Qf, p₀, hj₀, hb, hh⟩ := hF.join a κ e
        obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
        refine ⟨Qf, p₀f, h2, hb, fun Va pq hpq p' hp' => ?_⟩
        obtain ⟨p'', h3, h4⟩ := join_xchg h1 hp'
        exact (hh Va pq hpq p'' h3).2 _ h4
      detach := fun a κ e => by
        obtain ⟨Qf, p₀, hj₀, he, hh⟩ := hF.detach a κ e
        obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
        exact ⟨Qf, p₀f, h2, he, hh.2 _ h1⟩
      newlock := fun Rf κ e => by
        obtain ⟨hP, pR, p₀, hm, hj₀, hn, hh⟩ := hF.newlock Rf κ e
        obtain ⟨p₀f, h1, h2⟩ := join_assoc hj₀ hj
        refine ⟨hP, pR, p₀f, hm, h2, hn, fun ℓ hl p' hp' => ?_⟩
        obtain ⟨p'', h3, h4⟩ := join_xchg h1 hp'
        exact (hh ℓ hl p'' h3).2 _ h4
      acquire := fun ℓ κ e => by
        obtain ⟨cl, p₀, hh, hj₀, hb, hc⟩ := hF.acquire ℓ κ e
        obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
        refine ⟨cl, p₀f, hh, h2, hb, fun Vl pR hpR p₁' p' hp₁ hp' => ?_⟩
        obtain ⟨p₁, h3, h4⟩ := join_xchg h1 hp₁
        obtain ⟨p'', h5, h6⟩ := join_xchg h4 hp'
        exact (hc Vl pR hpR p₁ p'' h3 h5).2 _ h6
      release := fun ℓ κ e => by
        obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj₀, hm, hj₁, hn, hc⟩ := hF.release ℓ κ e
        obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
        obtain ⟨p₁f, h3, h4⟩ := join_assoc hj₁ h1
        refine ⟨cl, p₀f, pR, p₁f, hh, hpr, h2, hm, h4, hn, fun p' hp' => ?_⟩
        obtain ⟨p'', h5, h6⟩ := join_xchg h3 hp'
        exact (hc p'' h5).2 _ h6
      destroy := fun ℓ κ e => by
        obtain ⟨Rf, p₀, hj₀, hh⟩ := hF.destroy ℓ κ e
        obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
        refine ⟨Rf, p₀f, h2, fun Vl pR hpR p' hp' => ?_⟩
        obtain ⟨p'', h3, h4⟩ := join_xchg h1 hp'
        exact (hh Vl pR hpR p'' h3).2 _ h4 }

theorem RSafeDTot.proof_above_of_le (hmono : ViewGrows MR) {Q : RPostQT 𝔸 Mem Fml X}
    {Sp : RPostST 𝔸 Mem Fml} {D : Finset 𝔸} {V V₀ : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : RSafeDTot MR tot semR lvl Q Sp D V c p m O) (hV : V₀ ≤ V) :
    RSafeDTot MR tot semR lvl (abovePostRT Q V₀) (aboveStopRT Sp V₀) D V c p m O := by
  refine RSafeDTot.induction (P := fun Q Sp D V c p m O => V₀ ≤ V →
    RSafeDTot MR tot semR lvl (abovePostRT Q V₀) (aboveStopRT Sp V₀) D V c p m O) ?_ hs hV
  intro Q Sp D V c p m O hF hV
  exact RSafeDTot.fold
    { sup := hF.sup
      view := hF.view
      bot := hF.bot
      ret := fun x e => ⟨hF.ret x e, hV⟩
      stop := fun κ e => ⟨hF.stop κ e, hV⟩
      base := fun k v κ e g w hj => by
        obtain ⟨hnf, hne, hst⟩ := hF.base k v κ e g w hj
        refine ⟨hnf, hne, fun B b V' w' hstep hd => ?_⟩
        obtain ⟨p', hj', hr⟩ := hst B b V' w' hstep hd
        exact ⟨p', hj', hr.2 (hV.trans (hmono k v V w B b V' w' hstep))⟩
      fork := fun P Qf κ e => by
        obtain ⟨hP, pc, pp, hpc, hj, hn, h⟩ := hF.fork P Qf κ e
        exact ⟨hP, pc, pp, hpc, hj, hn, fun a ha =>
          ⟨(h a ha).1.1, fun pp' hpp => ((h a ha).2 pp' hpp).2 hV⟩⟩
      join := fun a κ e => by
        obtain ⟨Qf, p₀, hj, hb, h⟩ := hF.join a κ e
        exact ⟨Qf, p₀, hj, hb, fun Va pq hpq p' hp' =>
          (h Va pq hpq p' hp').2 (hV.trans (RA.View.le_sup_left V Va))⟩
      detach := fun a κ e => by
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
        exact ⟨Qf, p₀, hj, he, h.2 hV⟩
      newlock := fun Rf κ e => by
        obtain ⟨hP, pR, p₀, hm, hj, hn, h⟩ := hF.newlock Rf κ e
        exact ⟨hP, pR, p₀, hm, hj, hn, fun ℓ hl p' hp' => (h ℓ hl p' hp').2 hV⟩
      acquire := fun ℓ κ e => by
        obtain ⟨cl, p₀, hh, hj, hb, h⟩ := hF.acquire ℓ κ e
        exact ⟨cl, p₀, hh, hj, hb, fun Vl pR hpR p₁ p' h1 h2 =>
          (h Vl pR hpR p₁ p' h1 h2).2 (hV.trans (RA.View.le_sup_left V Vl))⟩
      release := fun ℓ κ e => by
        obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', hn, h⟩ := hF.release ℓ κ e
        exact ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', hn, fun p' hp' => (h p' hp').2 hV⟩
      destroy := fun ℓ κ e => by
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
        exact ⟨Rf, p₀, hj, fun Vl pR hpR p' hp' =>
          (h Vl pR hpR p' hp').2 (hV.trans (RA.View.le_sup_left V Vl))⟩ }

theorem RSafeDTot.proof_above (hmono : ViewGrows MR) {Q : RPostQT 𝔸 Mem Fml X}
    {Sp : RPostST 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : RSafeDTot MR tot semR lvl Q Sp D V c p m O) :
    RSafeDTot MR tot semR lvl (abovePostRT Q V) (aboveStopRT Sp V) D V c p m O :=
  hs.proof_above_of_le hmono le_rfl

theorem RSafeDTot.proof_frame_sem (hmono : ViewGrows MR) {F : RA.View 𝔸 → Set (Part 𝔸 Mem Fml)}
    (hF : ∀ V V', V ≤ V' → F V ⊆ F V') {Q : RPostQT 𝔸 Mem Fml X} {Sp : RPostST 𝔸 Mem Fml}
    {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 Mem Fml}
    {m : WithTop ℕ} {O : Finset ℕ}
    (hs : RSafeDTot MR tot semR lvl Q Sp D V c p m O) (hj : Join p f pf) (hf : f ∈ F V) :
    RSafeDTot MR tot semR lvl
      (fun O D => {y | ∃ p' f', Join p' f' y.2.2 ∧ (y.1, y.2.1, p') ∈ Q O D ∧ f' ∈ F y.2.1})
      (fun O D => {y | ∃ p' f', Join p' f' y.2 ∧ (y.1, p') ∈ Sp O D ∧ f' ∈ F y.1}) D V c pf m O :=
  ((hs.proof_frame hj).proof_above hmono).proof_conseq
    (fun _ _ _ hy => by
      obtain ⟨⟨p', hj', hq⟩, hV⟩ := hy
      exact ⟨p', f, hj', hq, hF _ _ hV hf⟩)
    (fun _ _ _ hy => by
      obtain ⟨⟨p', hj', hq⟩, hV⟩ := hy
      exact ⟨p', f, hj', hq, hF _ _ hV hf⟩)

end RAV

end SSA
