module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed3.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed4.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_not_base_node {t : 𝔸} {k₀ : ThrKind.{u}} {v₀ : (thrSigF 𝔸 Fml S).Arg (.inr k₀)}
    {κ₀ : (thrSigF 𝔸 Fml S).R ⟨.inr k₀, v₀⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (Tree.node ⟨.inr k₀, v₀⟩ κ₀, p)) :
    ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p' : Part 𝔸 W Fml),
      σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p') := by
  intro k v κ p' h
  rw [ht] at h
  have h1 := Tree.node_act_inj (congrArg Prod.fst (Option.some.inj h))
  cases h1

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_not_base_ret {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (Tree.ret x, p)) :
    ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p' : Part 𝔸 W Fml),
      σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p') := by
  intro k v κ p' h
  rw [ht] at h
  exact Tree.ret_ne_node _ _ _ (congrArg Prod.fst (Option.some.inj h))

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_whole {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml} (hst : Step M sem σ g t B N σ')
    (hF : FitsAt sem σ g (w, τ))
    (hnb : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p)) :
    ∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w, τ') := by
  obtain ⟨⟨w₁, τ₁⟩, hF', e⟩ := hst.fitsAt_fst hF hnb
  have e' : w₁ = w := e
  subst e'
  exact ⟨τ₁, hF'⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_runs_sub {t : 𝔸} {B N : Finset 𝔸} {z z' : Part 𝔸 W Fml}
    (hst : Step M sem σ g t B N σ') (hF : FitsAt sem σ g z) (hF' : FitsAt sem σ' g z') :
    z'.2.2.2.dom ⊆ z.2.2.2.dom ∪ N := by
  obtain ⟨z₁, hF₁, -, h⟩ := hst.fitsAt hF
  obtain rfl := hF'.prod.func hF₁.prod
  exact h

namespace Corr

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_of_eq (hc : Corr t₀ D σs σ) {τ : Cfg 𝔸 S W Fml X} (ht : τ.toTbl = σ.toTbl)
    (hp : τ.pool = σ.pool) (ho : τ.out = σ.out) : Corr t₀ D σs τ := by
  obtain ⟨T, pool, tok, out, rest⟩ := σ
  obtain ⟨T', pool', tok', out', rest'⟩ := τ
  obtain rfl : T' = T := ht
  obtain rfl : pool' = pool := hp
  obtain rfl : out' = out := ho
  exact ⟨hc.main, hc.fresh, hc.thrD, hc.lkD, hc.sup, hc.tree, hc.pool, hc.out, hc.th, hc.run,
    hc.lk⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_mono3 (hc : Corr t₀ D σs σ) (N E : Finset 𝔸) : Corr t₀ (D ∪ N ∪ E) σs σ :=
  hc.mono (Finset.subset_union_left.trans Finset.subset_union_left)

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_pool_sub (hc : Corr t₀ D σs σ) : σ.pool.dom ⊆ D := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := hc.pool a ha
  cases i with
  | inl b => exact hc.thrD (St.inl_mem_threads.1 hi)
  | inr u => exact hc.main

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_out_sub (hc : Corr t₀ D σs σ) : σ.out.dom ⊆ D := by
  intro a ha
  rw [hc.out a ha]
  exact hc.main

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_th_thr (hc : Corr t₀ D σs σ) {a : 𝔸} (ha : a ∈ σ.th.dom) : a ∈ σs.thr.dom := by
  have hm := (hc.th a).2 ha
  unfold St.mode at hm
  cases e : σs.thr.val a with
  | none => rw [e] at hm; cases hm
  | some p => exact FMap.mem_dom_of_eq_some e

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_th_sub (hc : Corr t₀ D σs σ) : σ.th.dom ⊆ D := fun _ ha => hc.thrD (hc.proof_th_thr ha)

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_lk_none (hc : Corr t₀ D σs σ) {ℓ : 𝔸} (h : ℓ ∉ D) : σ.lk.val ℓ = none := by
  have h1 : σs.lk.val ℓ = none := FMap.not_mem_dom_iff.1 fun h' => h (hc.lkD h')
  have h2 := hc.lk ℓ
  rw [h1] at h2
  cases e : σ.lk.val ℓ with
  | none => rfl
  | some x => rw [e] at h2; cases h2

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_lk_free (hc : Corr t₀ D σs σ) {ℓ : 𝔸} (h : σs.lk.val ℓ = some LockSt.free) :
    ∃ (R : Fml) (r : Part 𝔸 W Fml), σ.lk.val ℓ = some (R, .free r) := by
  have h2 := hc.lk ℓ
  rw [h] at h2
  cases e : σ.lk.val ℓ with
  | none => rw [e] at h2; cases h2
  | some x =>
    obtain ⟨R, e'⟩ := x
    rw [e] at h2
    cases e' with
    | free r => exact ⟨R, r, rfl⟩
    | held =>
      have h3 : LockSt.free = LockSt.held := Option.some.inj h2
      cases h3

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_lk_held (hc : Corr t₀ D σs σ) {ℓ : 𝔸} (h : σs.lk.val ℓ = some LockSt.held) :
    ∃ R : Fml, σ.lk.val ℓ = some (R, .held) := by
  have h2 := hc.lk ℓ
  rw [h] at h2
  cases e : σ.lk.val ℓ with
  | none => rw [e] at h2; cases h2
  | some x =>
    obtain ⟨R, e'⟩ := x
    rw [e] at h2
    cases e' with
    | free r =>
      have h3 : LockSt.held = LockSt.free := Option.some.inj h2
      cases h3
    | held => exact ⟨R, rfl⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_supports (hc : Corr t₀ D σs σ) : Supports (↑D : Set 𝔸) σs :=
  St.supports_of (hc.sup Thr.main _ (St.tree_main σs))
    (fun a e he => hc.sup (Sum.inl a) _ (by rw [St.tree_inl, he]; rfl)) hc.thrD hc.lkD

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_node (hc : Corr t₀ D σs σ) {i : Thr 𝔸} {k : (thrSig 𝔸 S).Kind}
    {v' : (thrSig 𝔸 S).Arg k} {κ : (thrSig 𝔸 S).Ret k → Tree (thrSig 𝔸 S).R X}
    (htr : σs.tree i = some (Tree.node (⟨k, v'⟩ : (thrSig 𝔸 S).Act) κ)) (hk : k ≠ .inr .stop) :
    ∃ (v : (thrSigF 𝔸 Fml S).Arg k)
      (κ' : (thrSigF 𝔸 Fml S).Ret k → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val (tid t₀ i) = some (Tree.node (⟨k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ', p) ∧
        thrSigF.forgetArg 𝔸 Fml S k v = v' ∧ κ = fun r => Tree.forget (κ' r) := by
  obtain ⟨c, p, hp, hc'⟩ := hc.of_tree htr (not_ended_node hk)
  obtain ⟨v, κ', rfl, hv, hκ⟩ := Tree.forget_eq_node hc'.symm
  exact ⟨v, κ', p, hp, hv, hκ⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_joinReady (hc : Corr t₀ D σs σ) {a : 𝔸} {Q : Fml} {pq : Part 𝔸 W Fml}
    (hth : σ.th.val a = some (Q, .stopped pq)) : σs.JoinReady a := by
  have ha := FMap.mem_dom_of_eq_some hth
  refine St.joinReady_iff.2 ⟨(hc.th a).2 ha, ?_⟩
  obtain ⟨tr, htr⟩ := St.mem_threads.1 (St.inl_mem_threads.2 (hc.proof_th_thr ha))
  refine ⟨tr, htr, ?_⟩
  rcases hc.tree _ tr htr with ⟨c₁, p₁, h1, -⟩ | ⟨-, ⟨-, κ₁, rfl⟩ | ⟨x, p₁, -, rfl⟩⟩
  · have h2 := (hc.run a Q _ hth).2 (FMap.mem_dom_of_eq_some h1)
    cases h2
  · exact ended_stop κ₁
  · exact ended_ret x

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_stop (hc : Corr t₀ D σs σ) {a : 𝔸} {p : Part 𝔸 W Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (ht : σ.pool.val a = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) (hao : a ∉ σ.out.dom)
    {Q : Fml} {e : ThrE (Part 𝔸 W Fml)} (hth : σ.th.val a = some (Q, e))
    (pq : Part 𝔸 W Fml) :
    Corr t₀ D σs ((σ.withTbl (σ.toTbl.thIns a (Q, .stopped pq))).dropThr a) := by
  refine hc.leave ht hao rfl rfl rfl ?_ fun b Q' e' h => ?_
  · show (σ.th.insert a _).dom = σ.th.dom
    rw [FMap.dom_insert]
    exact Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some hth)
  · have h' : (σ.th.insert a (Q, ThrE.stopped pq)).val b = some (Q', e') := h
    by_cases hb : b = a
    · rw [hb, FMap.val_insert_self] at h'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h')
      exact Or.inr ⟨hb, fun h => nomatch h⟩
    · rw [FMap.val_insert_of_ne _ hb] at h'
      exact Or.inl ⟨hb, h'⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_stopRest (hc : Corr t₀ D σs σ) {a : 𝔸} {p : Part 𝔸 W Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (ht : σ.pool.val a = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) (hao : a ∉ σ.out.dom)
    (hth : σ.th.val a = none) (r' : Part 𝔸 W Fml) :
    Corr t₀ D σs ((σ.dropThr a).setRest r') := by
  refine hc.leave ht hao rfl rfl rfl rfl fun b Q' e' h => ?_
  have h' : σ.th.val b = some (Q', e') := h
  refine Or.inl ⟨fun hb => ?_, h'⟩
  rw [hb, hth] at h'
  cases h'

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] in
theorem proof_fork (hc : Corr t₀ D σs σ) {i : Thr 𝔸} (hi : i ∈ σs.threads)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val (tid t₀ i) = some (c, p)) {a : 𝔸} (haD : a ∈ D) (ha : a ∉ σs.thr.dom)
    (hat : a ≠ t₀) (hap : a ∉ σ.pool.dom) (c₁ c₂ : Tree (thrSigF 𝔸 Fml S).R X)
    (pp' pc : Part 𝔸 W Fml) (Q : Fml) (h1 : Supports (↑D : Set 𝔸) c₁)
    (h2 : Supports (↑D : Set 𝔸) c₂) :
    Corr t₀ D ((σs.setTree i (Tree.forget c₁)).addThr a (Tree.forget c₂))
      (((σ.setThr a c₂ pc).withTbl (σ.toTbl.thIns a (Q, .running))).setThr (tid t₀ i) c₁ pp') := by
  have hta : tid t₀ i ≠ a := fun e => hap (e ▸ FMap.mem_dom_of_eq_some ht)
  have h3 := (hc.setThr hi ht c₁ pp' h1).addThr (a := a)
    (by rw [St.thr_dom_setTree]; exact ha) hat haD c₂ pc Q h2
  have e : ((σ.setThr (tid t₀ i) c₁ pp').setThr a c₂ pc).withTbl
      ((σ.setThr (tid t₀ i) c₁ pp').toTbl.thIns a (Q, .running)) =
      ((σ.setThr a c₂ pc).withTbl (σ.toTbl.thIns a (Q, .running))).setThr (tid t₀ i) c₁ pp' := by
    rw [Cfg.setThr_comm σ hta]
    rfl
  rw [e] at h3
  exact h3

end Corr

namespace Rel

theorem proof_good (hR : Rel M sem t₀ g D σs w σ) : GoodQ M sem (mainPost t₀) D σ g := by
  obtain ⟨τ, hF⟩ := hR.whole
  exact ⟨⟨_, hF⟩, hR.safe⟩

theorem proof_whole_eq (hR : Rel M sem t₀ g D σs w σ) {z : Part 𝔸 W Fml} (hF : FitsAt sem σ g z) :
    ∃ τ : Tok 𝔸 Fml, z = (w, τ) := by
  obtain ⟨τ, h⟩ := hR.whole
  exact ⟨τ, hF.prod.func h.prod⟩

theorem proof_of_step {t : 𝔸} {B N : Finset 𝔸} (hR : Rel M sem t₀ g D σs w σ)
    (hst : Step M sem σ g t B N σ') (hd : Disjoint B D)
    (hw : ∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w', τ'))
    (hc : (∀ t c p, σ'.pool.val t = some (c, p) → Supports (↑(D ∪ N ∪ supp w) : Set 𝔸) c) →
      Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    Rel M sem t₀ g (D ∪ N ∪ supp w) σs' w' σ' := by
  have hG := hR.proof_good.step (fun _ _ _ _ _ h => h) hst hd
  have hsafe : ∀ t c p, σ'.pool.val t = some (c, p) →
      M.SafeD sem (mainPost t₀ t) (σ'.stopPost sem t) (D ∪ N ∪ supp w) c p :=
    fun t c p h => (hG.safe t c p h).weaken Finset.subset_union_left (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h)
  refine ⟨hc fun t c p h => (hsafe t c p h).supports, hw, hsafe, fun τ' hF' => ?_⟩
  obtain ⟨τ, hF⟩ := hR.whole
  exact (hst.proof_runs_sub hF hF').trans (Finset.union_subset
    ((hR.runs τ hF).trans (Finset.subset_union_left.trans Finset.subset_union_left))
    (Finset.subset_union_right.trans Finset.subset_union_left))

theorem proof_gstep {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml} (hR : Rel M sem t₀ g D σs w σ)
    (hF : FitsAt sem σ g (w, τ)) (hst : Step M sem σ g t B N σ') (hd : Disjoint B D)
    (hdw : Disjoint B (supp w)) (hw : ∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w', τ'))
    (hc : (∀ t c p, σ'.pool.val t = some (c, p) → Supports (↑(D ∪ N ∪ supp w) : Set 𝔸) c) →
      Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    ∃ D', GStep M sem g D σ B D' σ' ∧ Rel M sem t₀ g D' σs' w' σ' :=
  ⟨_, GStep.mk hF hst (Finset.disjoint_union_right.2 ⟨hd, hdw⟩), hR.proof_of_step hst hd hw hc⟩

theorem proof_gstep' {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml} (hR : Rel M sem t₀ g D σs w σ)
    (hF : FitsAt sem σ g (w, τ)) (hst : Step M sem σ g t B N σ') (hd : Disjoint B D)
    (hdw : Disjoint B (supp w))
    (hnb : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hc : (∀ t c p, σ'.pool.val t = some (c, p) → Supports (↑(D ∪ N ∪ supp w) : Set 𝔸) c) →
      Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    ∃ D', GStep M sem g D σ B D' σ' ∧ Rel M sem t₀ g D' σs' w σ' :=
  hR.proof_gstep hF hst hd hdw (hst.proof_whole hF hnb) hc

theorem proof_leave (hR : Rel M sem t₀ g D σs w σ) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) (he : Ended (Tree.forget c)) :
    ∃ D' σ', GStep M sem g D σ ∅ D' σ' ∧ Rel M sem t₀ g D' σs w σ' ∧
      σ'.pool = σ.pool.erase t := by
  obtain ⟨τ, hF⟩ := hR.whole
  have hc := hR.corr
  have hs := hR.safe t c p ht
  have hao : t ∉ σ.out.dom := Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some ht)
  have h0 : Disjoint (∅ : Finset 𝔸) D := Finset.disjoint_empty_left _
  have h0w : Disjoint (∅ : Finset 𝔸) (supp w) := Finset.disjoint_empty_left _
  rcases he with ⟨x, hx⟩ | ⟨κ', hκ⟩
  · obtain rfl := Tree.forget_eq_ret hx
    have ht0 : t = t₀ := hs.unfold.ret x rfl
    subst ht0
    obtain ⟨D', h1, h2⟩ := hR.proof_gstep' hF (Step.ret ht) h0 h0w (proof_not_base_ret ht)
      fun _ => (hc.proof_mono3 _ _).ret ht
    exact ⟨D', _, h1, h2, rfl⟩
  · obtain ⟨v, κ, rfl, -, -⟩ := Tree.forget_eq_node hκ
    obtain ⟨Q, htok, hp⟩ : ∃ Q, σ.tok.val t = some Q ∧ p ∈ sem Q := hs.unfold.stop κ rfl
    cases hth : σ.th.val t with
    | none =>
      obtain ⟨r', hst⟩ := can_stopRest (M := M) hF ht htok hp hth
      obtain ⟨D', h1, h2⟩ := hR.proof_gstep' hF hst h0 h0w (proof_not_base_node ht)
        fun _ => ((hc.proof_mono3 _ _).proof_stopRest ht hao hth r').proof_of_eq rfl rfl rfl
      exact ⟨D', _, h1, h2, rfl⟩
    | some e =>
      obtain ⟨Q', e⟩ := e
      obtain rfl : e = .running := (hc.run t Q' e hth).2 (FMap.mem_dom_of_eq_some ht)
      obtain rfl : Q' = Q := by
        have h1 := hF.agree.runs t Q' hth
        rw [Cfg.tok_whole hF.prod htok] at h1
        exact (congrArg Excl.val (Option.some.inj h1)).symm
      have hst := can_stop (M := M) (g := g) ht htok hth hp
      obtain ⟨D', h1, h2⟩ := hR.proof_gstep' hF hst h0 h0w (proof_not_base_node ht)
        fun _ => ((hc.proof_mono3 _ _).proof_stop ht hao hth p).proof_of_eq rfl rfl rfl
      exact ⟨D', _, h1, h2, rfl⟩

theorem proof_flush (hR : Rel M sem t₀ g D σs w σ) (hdone : ∀ i tr, σs.tree i = some tr → Ended tr) :
    ∃ D' σ', RunG M sem g D σ ∅ D' σ' ∧ Rel M sem t₀ g D' σs w σ' ∧ σ'.pool.dom = ∅ := by
  generalize hn : σ.pool.dom.card = n
  induction n using Nat.strong_induction_on generalizing D σ with
  | _ n ih =>
    by_cases h0 : σ.pool.dom = ∅
    · exact ⟨D, σ, RunG.refl D σ, hR, h0⟩
    · obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2 h0
      obtain ⟨⟨c, p⟩, hcp⟩ := FMap.mem_dom_iff.1 ht
      obtain ⟨i, hi, -, htr⟩ := hR.corr.of_pool hcp
      obtain ⟨D₁, σ₁, hs, hR₁, hp⟩ := hR.proof_leave hcp (hdone i _ htr)
      have hlt : σ₁.pool.dom.card < n := by
        rw [← hn, hp, FMap.dom_erase]
        exact Finset.card_erase_lt_of_mem ht
      obtain ⟨D', σ', hrun, hR', h0'⟩ := ih _ hlt hR₁ rfl
      have hrun' := RunG.step hs hrun
      rw [Finset.union_empty] at hrun'
      exact ⟨D', σ', hrun', hR', h0'⟩

theorem proof_forward {B : Finset 𝔸} (hR : Rel M sem t₀ g D σs w σ)
    (hs : M.PoolStep σs w B σs' w') (hd : Disjoint B D) :
    ∃ D₁ σ₁ D' σ', RunG M sem g D σ ∅ D₁ σ₁ ∧ GStep M sem g D₁ σ₁ B D' σ' ∧
      Rel M sem t₀ g D' σs' w' σ' := by
  obtain ⟨τ, hF⟩ := hR.whole
  have hc := hR.corr
  have hdw := hs.disjoint_w
  cases hs with
  | @base i k v κ _ _ _ b htr hact hB =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.proof_node htr (fun h => nomatch h)
    obtain rfl : v = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨h', hst, hF'⟩ := can_base hF hp (hR.safe _ _ _ hp) hact hd
    obtain ⟨D', h1, h2⟩ := hR.proof_gstep hF hst hd hdw ⟨τ, hF'⟩ fun hsup =>
      (hc.proof_mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩
  | @fork i κ _ a htr ha haw =>
    obtain ⟨v₁, κ', p, hp, -, rfl⟩ := hc.proof_node htr (fun h => nomatch h)
    obtain ⟨P, Qf⟩ := v₁
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have haD : a ∉ D := Finset.disjoint_singleton_left.1 hd
    have hap : a ∉ σ.pool.dom := fun h => haD (hc.proof_pool_sub h)
    have hao : a ∉ σ.out.dom := fun h => haD (hc.proof_out_sub h)
    have hath : σ.th.val a = none := FMap.not_mem_dom_iff.1 fun h => haD (hc.proof_th_sub h)
    have hta : tid t₀ i ≠ a := fun e => hap (e ▸ FMap.mem_dom_of_eq_some hp)
    obtain ⟨pc, pp', hst⟩ := can_fork (a := a) hF hp (hR.safe _ _ _ hp) hap hao hath
      (fun h => haD (hR.runs τ hF h))
    obtain ⟨D', h1, h2⟩ := hR.proof_gstep' hF hst hd hdw (proof_not_base_node hp) fun hsup =>
      ((hc.proof_mono3 _ _).proof_fork hi hp (by simp) (fun h => haD (hc.thrD h))
        (fun e => haD (by rw [e]; exact hc.main)) hap _ _ _ _ _
        (hsup _ _ _ (FMap.val_insert_self _ _ _))
        (hsup a _ _ ((FMap.val_insert_of_ne _ (Ne.symm hta) _).trans
          (FMap.val_insert_self _ _ _)))).proof_of_eq rfl rfl rfl
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩
  | @join i a κ _ htr hjr =>
    obtain ⟨hm, tr, hta, hend⟩ := St.joinReady_iff.1 hjr
    have hi := St.mem_threads.2 ⟨_, htr⟩
    -- the child leaves the pool, if it has not
    obtain ⟨D₁, σ₁, hrun, hR₁, hap⟩ : ∃ D₁ σ₁, RunG M sem g D σ ∅ D₁ σ₁ ∧
        Rel M sem t₀ g D₁ σs w σ₁ ∧ a ∉ σ₁.pool.dom := by
      by_cases hap : a ∈ σ.pool.dom
      · obtain ⟨⟨ca, pa⟩, hca⟩ := FMap.mem_dom_iff.1 hap
        obtain ⟨j, hj, hja, htj⟩ := hc.of_pool hca
        obtain rfl : j = Sum.inl a := hc.tid_inj hj (St.mem_threads.2 ⟨_, hta⟩) hja
        rw [hta] at htj
        obtain rfl := Option.some.inj htj
        obtain ⟨D₁, σ₁, hs₁, hR₁, hp₁⟩ := hR.proof_leave hca hend
        exact ⟨D₁, σ₁, RunG.single hs₁, hR₁, by
          rw [hp₁, FMap.dom_erase]; exact Finset.notMem_erase _ _⟩
      · exact ⟨D, σ, RunG.refl _ _, hR, hap⟩
    have hc₁ := hR₁.corr
    obtain ⟨τ₁, hF₁⟩ := hR₁.whole
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc₁.proof_node htr (fun h => nomatch h)
    obtain rfl : a = v₁ := hv.symm
    obtain ⟨⟨Qa, e⟩, hth⟩ := FMap.mem_dom_iff.1 ((hc₁.th a).1 hm)
    cases e with
    | running => exact (hap ((hc₁.run a Qa _ hth).1 rfl)).elim
    | stopped pq =>
      obtain ⟨p', hst⟩ := can_join hF₁ hp (hR₁.safe _ _ _ hp) hth
      obtain ⟨D', h1, h2⟩ := hR₁.proof_gstep' hF₁ hst (Finset.disjoint_empty_left _)
        (Finset.disjoint_empty_left _) (proof_not_base_node hp) fun hsup =>
        ((hc₁.proof_mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).dropThr hth
      exact ⟨D₁, σ₁, D', _, hrun, h1, h2⟩
  | @detach i a κ _ htr hj =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.proof_node htr (fun h => nomatch h)
    obtain rfl : a = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hath : a ∈ σ.th.dom := (hc.th a).1 (St.joinable_iff.1 hj)
    obtain ⟨⟨Qa, e⟩, hth⟩ := FMap.mem_dom_iff.1 hath
    obtain ⟨p', hst⟩ := can_detach hF hp (hR.safe _ _ _ hp) hth
    obtain ⟨D', h1, h2⟩ := hR.proof_gstep' hF hst hd hdw (proof_not_base_node hp) fun hsup =>
      ((hc.proof_mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).detach hath
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩
  | @newlock i κ _ ℓ htr hl hlw =>
    obtain ⟨R, κ', p, hp, -, rfl⟩ := hc.proof_node htr (fun h => nomatch h)
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hlD : ℓ ∉ D := Finset.disjoint_singleton_left.1 hd
    obtain ⟨r, p', hst⟩ := can_newlock (ℓ := ℓ) hF hp (hR.safe _ _ _ hp) (hc.proof_lk_none hlD)
    obtain ⟨D', h1, h2⟩ := hR.proof_gstep' hF hst hd hdw (proof_not_base_node hp) fun hsup =>
      ((hc.proof_mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        (by simp) R (.free r)
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩
  | @acquire i ℓ κ _ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.proof_node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨R, r, hlk⟩ := hc.proof_lk_free hl
    obtain ⟨p', hst⟩ := can_acquire hF hp (hR.safe _ _ _ hp) hlk
    obtain ⟨D', h1, h2⟩ := hR.proof_gstep' hF hst hd hdw (proof_not_base_node hp) fun hsup =>
      ((hc.proof_mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.proof_mono3 _ _).lkD (FMap.mem_dom_of_eq_some hl)) R .held
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩
  | @release i ℓ κ _ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.proof_node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨R, hlk⟩ := hc.proof_lk_held hl
    obtain ⟨r, p', hst⟩ := can_release hF hp (hR.safe _ _ _ hp) hlk
    obtain ⟨D', h1, h2⟩ := hR.proof_gstep' hF hst hd hdw (proof_not_base_node hp) fun hsup =>
      ((hc.proof_mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.proof_mono3 _ _).lkD (FMap.mem_dom_of_eq_some hl)) R (.free r)
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩
  | @destroy i ℓ κ _ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.proof_node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨R, r, hlk⟩ := hc.proof_lk_free hl
    obtain ⟨p', hst⟩ := can_destroy hF hp (hR.safe _ _ _ hp) hlk
    obtain ⟨D', h1, h2⟩ := hR.proof_gstep' hF hst hd hdw (proof_not_base_node hp) fun hsup =>
      ((hc.proof_mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).dropLock ℓ
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩

theorem proof_backward_step {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml}
    (hR : Rel M sem t₀ g D σs w σ) (hFz : FitsAt sem σ g (w, τ))
    (hst : Step M sem σ g t B N σ') (hd : Disjoint B (D ∪ supp w)) :
    (B = ∅ ∧ Rel M sem t₀ g (D ∪ N ∪ supp w) σs w σ' ∧
        σ'.pool.dom.card < σ.pool.dom.card) ∨
      ∃ σs' w', M.PoolStep σs w B σs' w' ∧ Rel M sem t₀ g (D ∪ N ∪ supp w) σs' w' σ' := by
  have hdD := (Finset.disjoint_union_right.1 hd).1
  have hdw := (Finset.disjoint_union_right.1 hd).2
  have hc := hR.corr
  have hdσ : Disjoint B (supp σs) := hdD.mono_right (supp_subset hc.proof_supports)
  have hof : ∀ (σs' : St 𝔸 S X) (w' : W), (∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w', τ')) →
      ((∀ t c p, σ'.pool.val t = some (c, p) → Supports (↑(D ∪ N ∪ supp w) : Set 𝔸) c) →
        Corr t₀ (D ∪ N ∪ supp w) σs' σ') → Rel M sem t₀ g (D ∪ N ∪ supp w) σs' w' σ' :=
    fun σs' w' hw hcorr => hR.proof_of_step hst hdD hw hcorr
  have hwh := fun hnb => hst.proof_whole hFz hnb
  cases hst with
  | @base k v κ p e z₀ B b w' h' ht he hpe hact hj' =>
    obtain ⟨i, hi, rfl, htr⟩ := hc.of_pool ht
    replace htr := htr.trans (congrArg some (Tree.forget_node _ _ κ))
    obtain ⟨rfl, hF'⟩ := fitsAt_base hFz ht he hpe hj' (κ b)
    refine Or.inr ⟨_, _, Machine.PoolStep.base htr hact hdσ, hof _ _ ⟨τ, hF'⟩ fun hs => ?_⟩
    exact (hc.proof_mono3 _ _).setThr hi ht _ _ (hs _ _ _ (FMap.val_insert_self _ _ _))
  | @fork P Q κ p pc pp pp' z₀ a T' ht hP hpc hsplit hap hao hact hz₀ haz =>
    obtain ⟨i, hi, rfl, htr⟩ := hc.of_pool ht
    replace htr := htr.trans (congrArg some (Tree.forget_node _ _ κ))
    cases hact with
    | fork _ _ hath hj =>
      have haD : a ∉ D := Finset.disjoint_singleton_left.1 hdD
      have hta : tid t₀ i ≠ a := fun e => hap (e ▸ FMap.mem_dom_of_eq_some ht)
      refine Or.inr ⟨_, _, Machine.PoolStep.fork htr (Finset.disjoint_singleton_left.1 hdσ)
        (Finset.disjoint_singleton_left.1 hdw), hof _ _ (hwh (proof_not_base_node ht)) fun hs => ?_⟩
      exact ((hc.proof_mono3 _ _).proof_fork hi ht (by simp) (fun h => haD (hc.thrD h))
        (fun e => haD (by rw [e]; exact hc.main)) hap _ _ _ _ _
        (hs _ _ _ (FMap.val_insert_self _ _ _))
        (hs a _ _ ((FMap.val_insert_of_ne _ (Ne.symm hta) _).trans
          (FMap.val_insert_self _ _ _)))).proof_of_eq rfl rfl rfl
  | @stop κ p Q ht htok hth hpQ =>
    have hao : t ∉ σ.out.dom := Finset.disjoint_left.1 hFz.out (FMap.mem_dom_of_eq_some ht)
    refine Or.inl ⟨rfl, hof σs w (hwh (proof_not_base_node ht)) fun _ =>
      ((hc.proof_mono3 _ _).proof_stop ht hao hth _).proof_of_eq rfl rfl rfl, ?_⟩
    show (σ.pool.dom.erase t).card < _
    exact Finset.card_erase_lt_of_mem (FMap.mem_dom_of_eq_some ht)
  | @stopRest κ p r' Q ht htok hpQ hth hj =>
    have hao : t ∉ σ.out.dom := Finset.disjoint_left.1 hFz.out (FMap.mem_dom_of_eq_some ht)
    refine Or.inl ⟨rfl, hof σs w (hwh (proof_not_base_node ht)) fun _ =>
      ((hc.proof_mono3 _ _).proof_stopRest ht hao hth r').proof_of_eq rfl rfl rfl, ?_⟩
    show (σ.pool.dom.erase t).card < _
    exact Finset.card_erase_lt_of_mem (FMap.mem_dom_of_eq_some ht)
  | @ret x p ht =>
    have ht0 : t = t₀ := (hR.safe _ _ _ ht).unfold.ret x rfl
    subst ht0
    refine Or.inl ⟨rfl, hof σs w (hwh (proof_not_base_ret ht)) fun _ => (hc.proof_mono3 _ _).ret ht, ?_⟩
    show (σ.pool.dom.erase t).card < _
    exact Finset.card_erase_lt_of_mem (FMap.mem_dom_of_eq_some ht)
  | @join a κ p pq p' T' ht hact =>
    obtain ⟨i, hi, rfl, htr⟩ := hc.of_pool ht
    replace htr := htr.trans (congrArg some (Tree.forget_node _ _ κ))
    cases hact with
    | join _ Q _ hj hth hj' =>
      refine Or.inr ⟨_, _, Machine.PoolStep.join htr (hc.proof_joinReady hth),
        hof _ _ (hwh (proof_not_base_node ht)) fun hs => ?_⟩
      exact ((hc.proof_mono3 _ _).setThr hi ht _ _ (hs _ _ _ (FMap.val_insert_self _ _ _))).dropThr hth
  | @detach a κ p p' T' ht hact =>
    obtain ⟨i, hi, rfl, htr⟩ := hc.of_pool ht
    replace htr := htr.trans (congrArg some (Tree.forget_node _ _ κ))
    cases hact with
    | detach _ Q e hj hQ hth he =>
      have hath : a ∈ σ.th.dom := FMap.mem_dom_of_eq_some hth
      refine Or.inr ⟨_, _, Machine.PoolStep.detach htr (St.joinable_iff.2 ((hc.th a).2 hath)),
        hof _ _ (hwh (proof_not_base_node ht)) fun hs => ?_⟩
      exact ((hc.proof_mono3 _ _).setThr hi ht _ _ (hs _ _ _ (FMap.val_insert_self _ _ _))).detach hath
  | @newlock R κ p r p' ℓ T' ht hact =>
    obtain ⟨i, hi, rfl, htr⟩ := hc.of_pool ht
    replace htr := htr.trans (congrArg some (Tree.forget_node _ _ κ))
    cases hact with
    | newlock _ _ _ hP hl hpR hj hj' =>
      refine Or.inr ⟨_, _, Machine.PoolStep.newlock htr (Finset.disjoint_singleton_left.1 hdσ)
        (Finset.disjoint_singleton_left.1 hdw), hof _ _ (hwh (proof_not_base_node ht)) fun hs => ?_⟩
      exact ((hc.proof_mono3 _ _).setThr hi ht _ _ (hs _ _ _ (FMap.val_insert_self _ _ _))).setLock
        (by simp) R (.free r)
  | @acquire ℓ κ p r p' T' ht hact =>
    obtain ⟨i, hi, rfl, htr⟩ := hc.of_pool ht
    replace htr := htr.trans (congrArg some (Tree.forget_node _ _ κ))
    cases hact with
    | acquire _ cl _ hh hj hl hj₁ hj' =>
      have hls : σs.lk.val ℓ = some LockSt.free := by rw [hc.lk ℓ, hl]; rfl
      refine Or.inr ⟨_, _, Machine.PoolStep.acquire htr hls,
        hof _ _ (hwh (proof_not_base_node ht)) fun hs => ?_⟩
      exact ((hc.proof_mono3 _ _).setThr hi ht _ _ (hs _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.proof_mono3 _ _).lkD (FMap.mem_dom_of_eq_some hls)) cl.fml .held
  | @release ℓ κ p r p' T' ht hact =>
    obtain ⟨i, hi, rfl, htr⟩ := hc.of_pool ht
    replace htr := htr.trans (congrArg some (Tree.forget_node _ _ κ))
    cases hact with
    | release _ cl _ hh hj hl hpR hj₀ hj' =>
      have hls : σs.lk.val ℓ = some LockSt.held := by rw [hc.lk ℓ, hl]; rfl
      refine Or.inr ⟨_, _, Machine.PoolStep.release htr hls,
        hof _ _ (hwh (proof_not_base_node ht)) fun hs => ?_⟩
      exact ((hc.proof_mono3 _ _).setThr hi ht _ _ (hs _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.proof_mono3 _ _).lkD (FMap.mem_dom_of_eq_some hls)) cl.fml (.free r)
  | @destroy ℓ κ p r p' T' ht hact =>
    obtain ⟨i, hi, rfl, htr⟩ := hc.of_pool ht
    replace htr := htr.trans (congrArg some (Tree.forget_node _ _ κ))
    cases hact with
    | destroy _ R _ hj hl hj' =>
      have hls : σs.lk.val ℓ = some LockSt.free := by rw [hc.lk ℓ, hl]; rfl
      refine Or.inr ⟨_, _, Machine.PoolStep.destroy htr hls,
        hof _ _ (hwh (proof_not_base_node ht)) fun hs => ?_⟩
      exact ((hc.proof_mono3 _ _).setThr hi ht _ _ (hs _ _ _ (FMap.val_insert_self _ _ _))).dropLock ℓ

theorem proof_backward {B : Finset 𝔸} (hR : Rel M sem t₀ g D σs w σ)
    (h : GStep M sem g D σ B D' σ') :
    (B = ∅ ∧ Rel M sem t₀ g D' σs w σ' ∧ σ'.pool.dom.card < σ.pool.dom.card) ∨
      ∃ σs' w', M.PoolStep σs w B σs' w' ∧ Rel M sem t₀ g D' σs' w' σ' := by
  cases h with
  | mk hFz hst hd =>
    obtain ⟨τ, rfl⟩ := hR.proof_whole_eq hFz
    exact hR.proof_backward_step hFz hst hd

end Rel

end Pool

end SSA
