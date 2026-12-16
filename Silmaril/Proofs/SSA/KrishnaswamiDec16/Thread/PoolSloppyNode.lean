module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyNode.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyNode.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

section Ret

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X']

theorem RelNom.proof_ret_inv {ρ : Finset 𝔸 → X → X' → W → Prop} {s : Finset 𝔸} {x : X} {x' : X'}
    {h : W} (hr : M.RelNom ρ s (Tree.ret x : Tree S.R X) (Tree.ret x' : Tree S.R X') h) :
    ρ s x x' h := by
  obtain ⟨B', y, ex, -, hρ⟩ := hr.left.exits (Env.triv 𝔸 W) s PUnit.unit subset_rfl
    (Env.triv_named s) (Env.triv_supports _ _) (Env.triv_fits h _) ∅ ∅ x h PUnit.unit
    (AExits.ret s x h _) ∅
  obtain ⟨rfl, rfl, -⟩ := ex.of_ret
  simpa using hρ

end Ret

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

theorem TEqRev.proof_thr_inv {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : M.TEqRev sem Q Sp D c c' p) (hc : Pool.IsThr c) (hc' : Pool.IsThr c') :
    ∃ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
      (κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X),
      c = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ ∧
      c' = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ' ∧
      NodeRel sem (M.TEqRev sem) Q Sp D k v κ κ' p := by
  obtain ⟨k₀, v₀, κ₀, rfl⟩ := hc
  obtain ⟨k₀', v₀', κ₀', rfl⟩ := hc'
  have hF := h.unfold
  have hseg := hF.seg
  rw [Tree.cut_thr, Tree.cut_thr] at hseg
  rcases hseg.proof_ret_inv with ⟨x, hx, -⟩ | ⟨t, t', k, v, κ, κ', e1, e2, e3, e4, hn⟩
  · cases hx
  · obtain rfl := Sum.inr.inj e1
    obtain rfl := Sum.inr.inj e2
    rw [Tree.fs_val hF.safe.supports] at e3
    rw [Tree.fs_val hF.safe'.supports] at e4
    exact ⟨k, v, κ, κ', e3, e4, hn⟩

end Machine

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

theorem proof_push_links (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {b : Option ℕ} {q : E.Q}
    (hL : Links M sem D₀ σ τ) {D : Finset 𝔸} {K : KMap 𝔸} (hD : D₀ ⊆ D) (hFm : E.Marks F D)
    (hG : GInv M sem E (D, σ, (b, K, q))) (hi : (gsys M sem E F).Inf (D, σ, (b, K, q))) :
    ∃ (D' : Finset 𝔸) (K' : KMap 𝔸), D ⊆ D' ∧ GInv M sem E (D', τ, (b, K', q)) ∧
      (gsys M sem E F).Inf (D', τ, (b, K', q)) := by
  induction hL generalizing D K with
  | refl σ => exact ⟨D, K, subset_rfl, hG, hi⟩
  | cons hs hl hID _ ih =>
    obtain ⟨D₁, K₁, hD₁, hG₁, hi₁⟩ :=
      push hW hM hE hI hsem hFm hG hs hl (hID.trans hD) hi
    obtain ⟨D₂, K₂, hD₂, hG₂, hi₂⟩ := ih (hD.trans hD₁) (hFm.mono hD₁) hG₁ hi₁
    exact ⟨D₂, K₂, hD₁.trans hD₂, hG₂, hi₂⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem fmap_fork_eq {β : Type u} (m : FMap 𝔸 β) {t a : 𝔸} (h : t ≠ a)
    (x y y₀ z z₀ : β) :
    ((m.insert t x).insert a y).insert t z =
      (((m.insert a y₀).insert t z₀).insert a y).insert t z :=
  FMap.ext_val (funext fun k => by
    by_cases hkt : k = t
    · subst hkt
      simp
    · by_cases hka : k = a
      · subst hka
        simp [hkt]
      · simp [hkt, hka])

/-- The link of the thread after a step at a thread node that is not a `fork` or a `stop`. -/
private theorem Links.main {σ : Cfg 𝔸 S W Fml X} {T' : Tbl 𝔸 W Fml} {t : 𝔸}
    {G G' N : Finset 𝔸} {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml}
    {c₀ : Tree (thrSigF 𝔸 Fml S).R X} {r : ThrKind.Ret 𝔸 k}
    (hn : NodeRel sem (M.TEqRev sem) (fun _ => Set.univ) (σ.stopPost sem t) G k v κ κ' p)
    (hg : Gives sem G p k v r .main G' p') (hG' : G' ⊆ G ∪ N) :
    Links M sem (G ∪ N) ((σ.withTbl T').setThr t (κ r) p')
      (((σ.setThr t c₀ p).withTbl T').setThr t (κ' r) p') := by
  have e : ((σ.setThr t c₀ p).withTbl T').setThr t (κ' r) p' =
      ((σ.withTbl T').setThr t (κ r) p').setThr t (κ' r) p' := by
    simp [Cfg.setThr, Cfg.withTbl, FMap.insert_insert]
  rw [e]
  exact Links.cons (FMap.val_insert_self _ _ _) (hn r .main G' p' hg) hG' (Links.refl _)

theorem Step.proof_node_link {σ σ' : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸}
    {B N G : Finset 𝔸} {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ, p))
    (hn : NodeRel sem (M.TEqRev sem) (fun _ => Set.univ) (σ.stopPost sem t) G k v κ κ' p)
    (hB : Disjoint B G) (hs : Step M sem σ g t B N σ') :
    ∃ σ'', Step M sem (σ.setThr t (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p) g t
      B N σ'' ∧ Links M sem (G ∪ N) σ' σ'' := by
  have ht' : (σ.setThr t (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p).pool.val t =
      some (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ', p) :=
    FMap.val_insert_self _ _ _
  cases hs with
  | base h₁ _ _ _ _ =>
    obtain ⟨e, -⟩ := Prod.mk.inj (Option.some.inj (h₁.symm.trans ht))
    cases Tree.node_act_inj e
  | ret h₁ =>
    obtain ⟨e, -⟩ := Prod.mk.inj (Option.some.inj (h₁.symm.trans ht))
    exact (Tree.ret_ne_node _ _ _ e).elim
  | @fork P Q κ₁ p₁ pc pp pp' _ a T' h₁ hprec hpc hj ha hao hact hprod haz =>
    obtain ⟨e, hp⟩ := Prod.mk.inj (Option.some.inj (h₁.symm.trans ht))
    subst hp
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    have hta : t ≠ a := fun e' => ha (e' ▸ FMap.mem_dom_of_eq_some ht)
    have haG : a ∉ G := Finset.disjoint_singleton_left.1 hB
    have hjh : Join pp (hdl W a Q) pp' := by
      cases hact
      assumption
    have hgc : Gives sem G p₁ .fork (P, Q) (Sum.inr PUnit.unit) (.child Q) (insert a G) pc :=
      ⟨pc, pp, hpc, hj, a, haG, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    have hgp : Gives sem G p₁ .fork (P, Q) (Sum.inl a) .main (insert a G) pp' :=
      ⟨pc, pp, hpc, hj, a, haG, rfl, Or.inr ⟨rfl, rfl, hjh⟩⟩
    have hsub : insert a G ⊆ G ∪ {a} := by
      rw [Finset.insert_eq, Finset.union_comm]
    refine ⟨_, Step.fork ht' hprec hpc hj (by rw [Cfg.dom_setThr_tree ht]; exact ha) hao hact
      ((prod_setThr_tree ht).2 hprod) haz, ?_⟩
    have e' : ((((σ.setThr t (Tree.node (⟨.inr .fork, (P, Q)⟩ : (thrSigF 𝔸 Fml S).Act) κ')
          p₁).setThr a (κ' (Sum.inr PUnit.unit)) pc).withTbl T').setThr t (κ' (Sum.inl a))
          pp').setTok a Q =
        (((((σ.setThr a (κ₁ (Sum.inr PUnit.unit)) pc).withTbl T').setThr t (κ₁ (Sum.inl a))
          pp').setTok a Q).setThr a (κ' (Sum.inr PUnit.unit)) pc).setThr t (κ' (Sum.inl a))
          pp' := by
      simp only [Cfg.setThr, Cfg.withTbl, Cfg.setTok]
      congr 1
      exact fmap_fork_eq σ.pool hta _ _ _ _ _
    rw [e']
    refine Links.cons (c := κ₁ (Sum.inr PUnit.unit)) (p := pc) ?_
      ((hn _ _ _ _ hgc).weaken subset_rfl (fun _ _ _ _ _ => Set.mem_univ _)
        fun _ _ _ y hy => ⟨Q, FMap.val_insert_self _ _ _, hy⟩) hsub ?_
    · show ((σ.pool.insert a _).insert t _).val a = _
      rw [FMap.val_insert_of_ne _ hta.symm, FMap.val_insert_self]
    · refine Links.cons (c := κ₁ (Sum.inl a)) (p := pp') ?_ ?_ hsub (Links.refl _)
      · show (((σ.pool.insert a _).insert t _).insert a _).val t = _
        rw [FMap.val_insert_of_ne _ hta, FMap.val_insert_self]
      · have etok : (((((σ.setThr a (κ₁ (Sum.inr PUnit.unit)) pc).withTbl T').setThr t
            (κ₁ (Sum.inl a)) pp').setTok a Q).setThr a (κ' (Sum.inr PUnit.unit))
            pc).stopPost sem t = σ.stopPost sem t :=
          Cfg.stopPost_congr (FMap.val_insert_of_ne _ hta _)
        rw [etok]
        exact hn _ _ _ _ hgp
  | @stop κ₁ p₁ Q h₁ htok hth hpQ =>
    obtain ⟨e, hp⟩ := Prod.mk.inj (Option.some.inj (h₁.symm.trans ht))
    subst hp
    cases Tree.node_act_inj e
    refine ⟨_, Step.stop ht' htok hth hpQ, ?_⟩
    have e' : (((σ.setThr t (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ')
        p₁).withTbl ((σ.setThr t (Tree.node (⟨.inr .stop, PUnit.unit⟩ :
          (thrSigF 𝔸 Fml S).Act) κ') p₁).toTbl.thIns t (Q, .stopped p₁))).dropThr t).dropTok t =
        ((σ.withTbl (σ.toTbl.thIns t (Q, .stopped p₁))).dropThr t).dropTok t := by
      simp [Cfg.setThr, Cfg.withTbl, Cfg.dropThr, Cfg.dropTok, fmap_erase_insert_self]
    rw [e']
    exact Links.refl _
  | @stopRest κ₁ p₁ r' Q h₁ htok hpQ hth hjr =>
    obtain ⟨e, hp⟩ := Prod.mk.inj (Option.some.inj (h₁.symm.trans ht))
    subst hp
    cases Tree.node_act_inj e
    refine ⟨_, Step.stopRest ht' htok hpQ hth hjr, ?_⟩
    have e' : (((σ.setThr t (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ')
        p₁).dropThr t).setRest r').dropTok t = ((σ.dropThr t).setRest r').dropTok t := by
      simp [Cfg.setThr, Cfg.dropThr, Cfg.setRest, Cfg.dropTok, fmap_erase_insert_self]
    rw [e']
    exact Links.refl _
  | @join a κ₁ p₁ pq p' T' h₁ hact =>
    obtain ⟨e, hp⟩ := Prod.mk.inj (Option.some.inj (h₁.symm.trans ht))
    subst hp
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    have hg : Gives sem G p₁ .join a PUnit.unit .main (G ∪ supp pq) p' := by
      cases hact with
      | join _ Qf _ hj₁ hth hj₂ =>
        exact ⟨Qf, _, pq, hj₁, hF.good.stopped _ _ _ hth, hj₂, rfl, rfl⟩
    exact ⟨_, Step.join ht' hact, Links.main hn hg subset_rfl⟩
  | @detach a κ₁ p₁ p' T' h₁ hact =>
    obtain ⟨e, hp⟩ := Prod.mk.inj (Option.some.inj (h₁.symm.trans ht))
    subst hp
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    have hg : Gives sem G p₁ .detach a PUnit.unit .main G p' := by
      cases hact with
      | detach _ Qf _ hj₁ hemp _ _ => exact ⟨Qf, hj₁, hemp, rfl, rfl⟩
    exact ⟨_, Step.detach ht' hact, Links.main hn hg Finset.subset_union_left⟩
  | @newlock R κ₁ p₁ r p' ℓ T' h₁ hact =>
    obtain ⟨e, hp⟩ := Prod.mk.inj (Option.some.inj (h₁.symm.trans ht))
    subst hp
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    have hℓ : ℓ ∉ G := Finset.disjoint_singleton_left.1 hB
    have hg : Gives sem G p₁ .newlock R ℓ .main (insert ℓ G) p' := by
      cases hact with
      | newlock _ _ _ _ _ hr hj₁ hj₂ => exact ⟨r, _, hr, hj₁, hℓ, hj₂, rfl, rfl⟩
    exact ⟨_, Step.newlock ht' hact, Links.main hn hg (by
      rw [Finset.insert_eq, Finset.union_comm])⟩
  | @acquire ℓ κ₁ p₁ r p' T' h₁ hact =>
    obtain ⟨e, hp⟩ := Prod.mk.inj (Option.some.inj (h₁.symm.trans ht))
    subst hp
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    have hg : Gives sem G p₁ .acquire ℓ PUnit.unit .main (G ∪ supp r) p' := by
      cases hact with
      | acquire _ cl _ hh hj₁ hlk hj₂ hj₃ =>
        exact ⟨cl, _, r, _, hh, hj₁, hF.good.free _ _ _ hlk, hj₂, hj₃, rfl, rfl⟩
    exact ⟨_, Step.acquire ht' hact, Links.main hn hg subset_rfl⟩
  | @release ℓ κ₁ p₁ r p' T' h₁ hact =>
    obtain ⟨e, hp⟩ := Prod.mk.inj (Option.some.inj (h₁.symm.trans ht))
    subst hp
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    have hg : Gives sem G p₁ .release ℓ PUnit.unit .main G p' := by
      cases hact with
      | release _ cl _ hh hj₁ _ hpR hj₂ hj₃ =>
        exact ⟨cl, _, r, _, hh, hj₁, hpR, hj₂, hj₃, rfl, rfl⟩
    exact ⟨_, Step.release ht' hact, Links.main hn hg Finset.subset_union_left⟩
  | @destroy ℓ κ₁ p₁ r p' T' h₁ hact =>
    obtain ⟨e, hp⟩ := Prod.mk.inj (Option.some.inj (h₁.symm.trans ht))
    subst hp
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    have hg : Gives sem G p₁ .destroy ℓ PUnit.unit .main (G ∪ supp r) p' := by
      cases hact with
      | destroy _ Rf _ hj₁ hlk hj₂ =>
        exact ⟨Rf, _, r, hj₁, hF.good.free _ _ _ hlk, hj₂, rfl, rfl⟩
    exact ⟨_, Step.destroy ht' hact, Links.main hn hg subset_rfl⟩

omit [Infinite 𝔸] in
theorem proof_stopPost_supports
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} (hσ : Supports (↑D : Set 𝔸) σ) (ht : t ∈ D)
    (D₁ : Finset 𝔸) : Supports (↑D : Set 𝔸) (σ.stopPost sem t D₁) := by
  have key : ∀ π : FinPerm 𝔸, (∀ a ∈ (↑D : Set 𝔸), π a = a) →
      ∀ y ∈ σ.stopPost sem t D₁, π • y ∈ σ.stopPost sem t D₁ := by
    intro π hπ y hy
    have h := stopPost_smul hsem π σ t D₁ y hy
    rw [hσ π hπ, hπ t (Finset.mem_coe.2 ht)] at h
    exact h
  intro π hπ
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.1 hy
    exact key π hπ x hx
  · intro hy
    exact Set.mem_smul_set.2 ⟨π⁻¹ • y,
      key π⁻¹ (fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha)) y hy, smul_inv_smul π y⟩

theorem proof_link_known (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D I : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hσ : Supports (↑D : Set 𝔸) σ) (ht : t ∈ D) (hp : supp p ⊆ D)
    (hc : M.SafeDRev sem (fun _ => Set.univ) (σ.stopPost sem t) D c p)
    (hc' : Supports (↑D : Set 𝔸) c')
    (hl : M.TEqRev sem (fun _ => Set.univ) (σ.stopPost sem t) I c c' p) :
    M.SafeDRev sem (fun _ => Set.univ) (σ.stopPost sem t) D c' p ∧
      M.TEqRev sem (fun _ => Set.univ) (σ.stopPost sem t) D c c' p := by
  have hs' : M.SafeDRev sem (fun _ => Set.univ) (σ.stopPost sem t) D c' p := by
    have h1 : M.SafeDRev sem (fun _ => (Set.univ : Set (X × Part 𝔸 W Fml)))
        (fun _ => σ.stopPost sem t ∅) (D ∪ I) c' p :=
      hl.unfold.safe'.weaken Finset.subset_union_right (fun _ _ _ => subset_rfl)
        (fun _ _ _ => subset_rfl)
    have h2 := Machine.SafeDRev.forget_names hE hW hsem (Q₀ := Set.univ)
      (S₀ := σ.stopPost sem t ∅) (D := D) (s := I) (fun π _ => Set.smul_set_univ)
      (proof_stopPost_supports hsem hσ ht ∅) hc' hp h1
    exact h2.weaken subset_rfl (fun _ _ _ _ _ => Set.mem_univ _) (fun _ _ _ _ h => h.1)
  exact ⟨hs', Machine.TEqRev.forget hE hI hW hsem (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) hp hl
    hc hs'⟩

theorem proof_unexchange (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D D₁ : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {b b' : Option ℕ} {K K₁ : KMap 𝔸} {q : E.Q}
    {t : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hG : GInv M sem E (D, σ, (b, K, q)))
    (ht : σ.pool.val t = some (c, p)) (hc : IsThr c)
    (hch : Chain M sem (σ.stopPost sem t) (K.get t) p c c')
    (hF : FitsAt sem σ (E.part q) z)
    (hs : Step M sem (σ.setThr t c' p) (E.part q) t B N σ')
    (hd : Disjoint B (D ∪ supp z.1)) (hD₁ : D ∪ N ∪ supp z.1 ⊆ D₁) (hFm : E.Marks F D₁)
    (hG₁ : GInv M sem E (D₁, σ', (b', K₁, q)))
    (hi : (gsys M sem E F).Inf (D₁, σ', (b', K₁, q))) :
    ∃ (σ'' : Cfg 𝔸 S W Fml X) (D'' : Finset 𝔸) (K'' : KMap 𝔸),
      Step M sem σ (E.part q) t B N σ'' ∧ D₁ ⊆ D'' ∧
      GInv M sem E (D'', σ'', (b', K'', q)) ∧ (gsys M sem E F).Inf (D'', σ'', (b', K'', q)) := by
  obtain ⟨htD, -, hp⟩ := Cfg.supports_thr hG.known.pool ht
  have hKD : K.get t ⊆ D := KMap.get_subset (ghost_supports_iff.1 hG.known.state).1 t
  have key : ∀ c₁ c₂ : Tree (thrSigF 𝔸 Fml S).R X,
      Chain M sem (σ.stopPost sem t) (K.get t) p c₁ c₂ → IsThr c₁ →
      M.SafeDRev sem (fun _ => Set.univ) (σ.stopPost sem t) D c₁ p →
      (∃ (σ'' : Cfg 𝔸 S W Fml X) (D'' : Finset 𝔸) (K'' : KMap 𝔸),
        Step M sem (σ.setThr t c₂ p) (E.part q) t B N σ'' ∧ D₁ ⊆ D'' ∧
        GInv M sem E (D'', σ'', (b', K'', q)) ∧
        (gsys M sem E F).Inf (D'', σ'', (b', K'', q))) →
      ∃ (σ'' : Cfg 𝔸 S W Fml X) (D'' : Finset 𝔸) (K'' : KMap 𝔸),
        Step M sem (σ.setThr t c₁ p) (E.part q) t B N σ'' ∧ D₁ ⊆ D'' ∧
        GInv M sem E (D'', σ'', (b', K'', q)) ∧
        (gsys M sem E F).Inf (D'', σ'', (b', K'', q)) := by
    intro c₁ c₂ hch₁
    induction hch₁ with
    | refl => exact fun _ _ h => h
    | @cons c₁ c₂ c₃ I hl hthr₂ hsup₂ _ ih =>
      intro hthr₁ hsafe₁ hend
      obtain ⟨hsafe₂, hlD⟩ := proof_link_known hW hE hI hsem hG.known.pool htD hp hsafe₁
        (hsup₂.mono (Finset.coe_subset.2 hKD)) hl
      obtain ⟨σ₂, D₂, K₂, hs₂, hD₂, hG₂, hi₂⟩ := ih hthr₂ hsafe₂ hend
      obtain ⟨k, v, κ₂, κ₁, rfl, rfl, hn⟩ := hlD.symm.proof_thr_inv hthr₂ hthr₁
      obtain ⟨σ₁, hs₁, hL⟩ := Step.proof_node_link ((fitsAt_setThr_tree ht).2 hF)
        (FMap.val_insert_self _ _ _) hn (hd.mono_right Finset.subset_union_left) hs₂
      rw [Cfg.setThr_setThr] at hs₁
      obtain ⟨D₃, K₃, hD₃, hG₃, hi₃⟩ := proof_push_links hW hM hE hI hsem hL
        ((Finset.subset_union_left.trans hD₁).trans hD₂) (hFm.mono hD₂) hG₂ hi₂
      exact ⟨σ₁, D₃, K₃, hs₁, hD₂.trans hD₃, hG₃, hi₃⟩
  have h := key c c' hch hc (hG.good.safe t c p ht) ⟨σ', D₁, K₁, hs, subset_rfl, hG₁, hi⟩
  rwa [Cfg.setThr_self ht] at h

end Pool

end SSA
