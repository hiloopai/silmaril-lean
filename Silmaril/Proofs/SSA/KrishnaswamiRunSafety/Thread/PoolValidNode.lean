module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFork.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidLoop.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolWeak.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidNode.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml X}
  {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_pool_dom_of_not_fork {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} (h : Step M sem σ g s B N σ')
    (hnf : ∀ P Q κ p, σ.pool.val s ≠ some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p)) :
    σ'.pool.dom ⊆ σ.pool.dom := by
  have hm : s ∈ σ.pool.dom := h.mem_pool
  have hins : ∀ (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      (σ.pool.insert s (c, p)).dom ⊆ σ.pool.dom := by
    intro c p
    rw [FMap.dom_insert]
    exact Finset.insert_subset hm (Finset.Subset.refl _)
  have hers : (σ.pool.erase s).dom ⊆ σ.pool.dom := Finset.erase_subset _ _
  cases h with
  | fork ht => exact (hnf _ _ _ _ ht).elim
  | base => exact hins _ _
  | stop => exact hers
  | stopRest => exact hers
  | ret => exact hers
  | join => exact hins _ _
  | detach => exact hins _ _
  | newlock => exact hins _ _
  | acquire => exact hins _ _
  | release => exact hins _ _
  | destroy => exact hins _ _

theorem _root_.SSA.Machine.SafeDFRev.proof_not_thrFault {R : SafeRelD 𝔸 S W Fml X} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {o : Option Fml}
    (hs : M.SafeDFRev sem R Post Sp D c p)
    (hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) : ¬ ThrFault M sem D c p o := by
  intro hf
  cases hf with
  | act hc hj hn => exact (hs.base _ _ _ hc _ _ hj).1 hn
  | frame hc hj hst hd hn =>
    obtain ⟨h', hj', -⟩ := (hs.base _ _ _ hc _ _ hj).2 _ _ _ hst hd
    exact hn h' hj'
  | fork hc hn =>
    obtain ⟨hP, pc, pp, hpc, hj, -⟩ := hs.fork _ _ _ hc
    exact hn ⟨hP, pc, pp, hpc, hj⟩
  | stop hc hn => exact hstop _ hc
  | join hc hn =>
    obtain ⟨Qf, p₀, hj, -⟩ := hs.join _ _ hc
    exact hn ⟨Qf, p₀, hj⟩
  | detach hc hn =>
    obtain ⟨Qf, p₀, hj, he, -⟩ := hs.detach _ _ hc
    exact hn ⟨Qf, p₀, hj, he⟩
  | newlock hc hn =>
    obtain ⟨hP, pR, p₀, hm, hj, -⟩ := hs.newlock _ _ hc
    exact hn ⟨hP, pR, p₀, hm, hj⟩
  | acquire hc hn =>
    obtain ⟨cl, p₀, hh, hj, -⟩ := hs.acquire _ _ hc
    exact hn ⟨cl, p₀, hh, hj⟩
  | release hc hn =>
    obtain ⟨cl, p₀, pR, p₁, hh, -, hj, hm, hj', -⟩ := hs.release _ _ hc
    exact hn ⟨cl, p₀, pR, p₁, hh, hj, hm, hj'⟩
  | destroy hc hn =>
    obtain ⟨Rf, p₀, hj, -⟩ := hs.destroy _ _ hc
    exact hn ⟨Rf, p₀, hj⟩

variable [MulAction (FinPerm 𝔸) E.Q]

theorem proof_both_one (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q)
    (hfit : Fits sem σ (E.part q)) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (c, p)) (hpool : σ.pool.dom ⊆ {t}) (hout : σ.out.dom = ∅)
    (hval : ∀ g₁, Start (E.beside M sem fun _ => False) D σ.toTbl t p (σ.tok.val t)
        (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q) →
      Fits sem (Cfg.one σ.toTbl t c p (σ.tok.val t)) g₁ →
      Valid M sem (E.beside M sem fun _ => False) Post Sp t
        (D, Cfg.one σ.toTbl t c p (σ.tok.val t),
          (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q))) :
    Both M sem E (ParentAt M sem E Post Sp t) (ParentAt M sem E Post Sp t) (D, σ, q) := by
  obtain ⟨g₁, hJ, hS, hF₁⟩ := hK.split_at hW hM hE hI hsem hfit ht
  have hempty : ∀ x, x ∉ (((σ.dropThr t).dropTok t).withTbl Tbl.nil).pool.dom ∪
      (((σ.dropThr t).dropTok t).withTbl Tbl.nil).out.dom := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · have h' : x ∈ σ.pool.dom.erase t := h
      exact (Finset.mem_erase.1 h').1 (Finset.mem_singleton.1 (hpool (Finset.mem_erase.1 h').2))
    · have h' : x ∈ σ.out.dom := h
      rw [hout] at h'
      exact Finset.notMem_empty x h'
  have hv := hval g₁ hS hF₁
  have hA : (sys M sem (E.beside M sem fun _ => False)).Always (ParentAt M sem E Post Sp t)
      (D, Cfg.one σ.toTbl t c p (σ.tok.val t),
        (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q)) := by
    intro v' hr
    refine ⟨(hv v' hr).1, (hv v' hr).2, fun hm => ?_⟩
    exact hempty t ((beside_ids_reach hr fun x hx => (hempty x hx).elim).2.2 t
      (Finset.mem_union_left _ hm) hS.id)
  exact Both.mk hJ hJ hA hA (Finset.disjoint_left.2 fun x hx _ => hempty x hx)

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem Both.proof_okAt_one {t : 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : Both M sem E (ParentAt M sem E Post Sp t) (ParentAt M sem E Post Sp t) u) :
    OkAt M sem Post Sp t u.1 u.2.1 := by
  have hok : Ok M sem E u := h.ok (fun _ h => h.1) (fun _ h => h.1)
  cases h with
  | @mk D σ σ₁ σ₂ τ₁ τ₂ g₁ g₂ q hJA hJB hA hB hd =>
    obtain ⟨-, hAt, hnt⟩ := hA _ Relation.ReflTransGen.refl
    obtain ⟨-, hBt, -⟩ := hB _ Relation.ReflTransGen.refl
    cases hJA with
    | mk hspA _ _ _ _ =>
      cases hJB with
      | mk hspB _ _ _ _ =>
        refine ⟨hok.nofault, fun s x r ho => ?_, fun κ r ht => ?_⟩
        · rcases hspA.left_or_left_out hspB hd ho with h | h
          · exact hAt.out s x r h
          · exact hBt.out s x r h
        · rcases hspA.pool.cases ht with ⟨h, -⟩ | ⟨h, -⟩
          · exact hAt.stop κ r h
          · exact (hnt (FMap.mem_dom_of_eq_some h)).elim

variable {D₀ : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {t : 𝔸} {p : Part 𝔸 W Fml}
  {o : Option Fml}

theorem ForkPre.proof_okAt_node (hnf : ¬ ThrFault M sem D₀ c p o)
    (hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : ForkPre sem E D₀ c t p o u) :
    OkAt M sem Post Sp t u.1 u.2.1 := by
  obtain @⟨D, T, tk, out, rest, q, hD, -, -, hto, hout⟩ := h
  refine ⟨?_, fun s x r ho => ?_, fun κ' r ht => ?_⟩
  · rintro ⟨s, c', p', hs, hf⟩
    have hs' : (FMap.single t (c, p)).val s = some (c', p') := hs
    by_cases hst : s = t
    · rw [hst, FMap.val_single_self] at hs'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
      have hf' : ThrFault M sem D c p (tk.val s) := hf
      rw [hst, hto] at hf'
      exact hnf (hf'.mono hD)
    · rw [FMap.val_single_of_ne hst] at hs'
      cases hs'
  · have hm : s ∈ out.dom := FMap.mem_dom_of_eq_some ho
    rw [hout] at hm
    exact absurd hm (Finset.notMem_empty s)
  · have ht' := (FMap.val_single_self t (c, p)).symm.trans ht
    exact (hstop κ' (Prod.mk.inj (Option.some.inj ht')).1).elim

theorem ForkPre.proof_tr_node (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hret : ∀ x, c ≠ Tree.ret x) (hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hfork : ∀ P Q κ, c ≠ Tree.node ⟨.inr .fork, (P, Q)⟩ κ)
    (hs : M.SafeDFRev sem (fun Q Sp D c p => ValidRuns M sem Q Sp D c p) Post Sp D₀ c p)
    (hSp : StopOk sem Sp o) {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : ForkPre sem E D₀ c t p o u) (htr : (sys M sem E).tr u u') :
    ForkPre sem E D₀ c t p o u' ∨
      Both M sem E (ParentAt M sem E Post Sp t) (ParentAt M sem E Post Sp t) u' := by
  obtain @⟨D, T, tk, out, rest, q, hD, hK, hF, hto, hout⟩ := h
  rcases htr with hstep | ⟨acc, hmove⟩
  · have hK' := hK.step hW hstep
    cases hstep with
    | @mk _ _ σ₁ _ s B N z hF' hst hd =>
      have hfit' : Fits sem σ₁ (E.part q) := hst.fits hF
      obtain rfl : s = t := Finset.mem_singleton.1 hst.mem_pool
      have ht : (⟨T, FMap.single s (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X).pool.val s =
          some (c, p) := FMap.val_single_self _ _
      have hdom : σ₁.pool.dom ⊆ {s} := hst.proof_pool_dom_of_not_fork fun P Q κ p' e =>
        hfork P Q κ (Prod.mk.inj (Option.some.inj (ht.symm.trans e))).1
      have hout₁ : σ₁.out.dom = ∅ := by
        rw [hst.out_eq fun x p' e => hret x (Prod.mk.inj (Option.some.inj (ht.symm.trans e))).1]
        exact hout
      have hsD : s ∈ D := (Cfg.supports_thr hK.pool ht).1
      have hsB : s ∉ B := fun hb =>
        Finset.disjoint_left.1 hd hb (Finset.mem_union_left _ hsD)
      have h₀ : Step M sem
          ((⟨T, FMap.single s (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X).setThr s c p)
          (E.part q) s B N σ₁ := by
        rw [Cfg.setThr_self ht]
        exact hst
      obtain ⟨σ'', c', p', pf', -, -, hj, hσ₁, hval⟩ :=
        h₀.unframe_of ht (join_emp p) (join_emp (E.part q)) hF' hs
          (hd.mono_right (hD.trans Finset.subset_union_left)) hret hstop
      obtain rfl := (join_func hj (join_emp p')).symm
      have ht₁ : σ₁.pool.val s = some (c', p') := by
        rw [hσ₁]
        exact FMap.val_insert_self _ _ _
      have htok : σ₁.tok.val s = o :=
        (hst.tok_of hsB (FMap.mem_dom_of_eq_some ht₁)).trans hto
      have hsub : D₀ ∪ N ⊆ D ∪ N ∪ supp z.1 :=
        (Finset.union_subset_union_left hD).trans Finset.subset_union_left
      refine Or.inr (proof_both_one hW hM hE hI hsem hK' hfit' ht₁ hdom hout₁ fun g₁ hS hF₁ => ?_)
      exact ValidRuns.valid hW hval hsub hS (by rw [htok]; exact hSp) hF₁
  · have hK' := hK.move hmove
    cases hmove with
    | @mk _ _ σ₁ _ q' B N l z hF' hmE hmv hfit hd =>
      obtain ⟨T₁, tk₁, out₁, rfl, htk, -⟩ := hmv.one c
      have hto' : t ∉ out.dom := by
        rw [hout]
        exact Finset.notMem_empty t
      have hout₁ : out₁.dom = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
        obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 hx
        have hm : x ∈ out.dom := FMap.mem_dom_of_eq_some (hmv.out_sub he)
        rw [hout] at hm
        exact absurd hm (Finset.notMem_empty x)
      exact Or.inl (ForkPre.mk (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        hK' hfit ((htk hto').trans hto) hout₁)

omit [MulAction (FinPerm 𝔸) E.Q]

theorem ValidRuns.proof_of_step (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hret : ∀ x, c ≠ Tree.ret x) (hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hfork : ∀ P Q κ, c ≠ Tree.node ⟨.inr .fork, (P, Q)⟩ κ)
    (h : M.SafeDFRev sem (fun Q Sp D c p => ValidRuns M sem Q Sp D c p) Post Sp D₀ c p) :
    ValidRuns M sem Post Sp D₀ c p := by
  refine ⟨h.sup, fun E _ D₁ q t T o hD hSt hSo hF D' σ' q' hr => ?_⟩
  have key : ∀ u', (sys M sem E).Reach (D₁, Cfg.one T t c p o, q) u' →
      ForkPre sem E D₀ c t p o u' ∨
        Both M sem E (ParentAt M sem E Post Sp t) (ParentAt M sem E Post Sp t) u' := by
    intro u' hr
    induction hr with
    | refl =>
      exact Or.inl (ForkPre.mk hD (hSt.known (h.sup.mono (Finset.coe_subset.2 hD))) hF
        (tokOne_val_self t o) rfl)
    | tail _ ht ih =>
      rcases ih with h' | h'
      · exact h'.proof_tr_node hW hM hE hI hsem hret hstop hfork h hSo ht
      · exact Or.inr (h'.tr hW (fun _ h => h.1) (fun _ h => h.1) ht)
  rcases key _ hr with h' | h'
  · exact h'.proof_okAt_node (h.proof_not_thrFault hstop) hstop
  · exact h'.proof_okAt_one

theorem ValidRuns.proof_fold (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hPost : ∀ D₁ D₂, D₁ ⊆ D₂ → Post D₁ ⊆ Post D₂) (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (h : M.SafeDFRev sem (fun Q Sp D c p => ValidRuns M sem Q Sp D c p) Post Sp D₀ c p) :
    ValidRuns M sem Post Sp D₀ c p := by
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨α, κ, rfl⟩
  · exact ValidRuns.bot Post Sp D₀ p
  · exact ValidRuns.ret h.sup fun D' hD => hPost _ _ hD (h.ret x rfl)
  · obtain ⟨k, v⟩ := α
    rcases k with k | k
    · exact ValidRuns.proof_of_step hW hM hE hI hsem (fun x e => Tree.ret_ne_node _ _ _ e.symm)
        (fun κ' e => by cases Tree.node_act_inj e) (fun P Q κ' e => by cases Tree.node_act_inj e) h
    · cases k with
      | fork =>
        obtain ⟨P, Qf⟩ : Fml × Fml := v
        obtain ⟨hP, pc, pp, hpc, hj, hall⟩ := h.fork P Qf κ rfl
        have huniq : ∀ pc' pp', pc' ∈ sem P → Join pc' pp' p → pc' = pc ∧ pp' = pp := by
          intro pc' pp' hpc' hj'
          obtain rfl : pc' = pc :=
            hP _ _ _ hpc' hpc (Sub.of_join_left hj') (Sub.of_join_left hj)
          exact ⟨rfl, join_cancel (join_comm hj') (join_comm hj)⟩
        refine ValidRuns.fork hW hM hE hI hsem h.sup hP ⟨pc, pp, hpc, hj⟩
          (fun a ha pc' pp' hpc' hj' => ?_) fun a ha pc' pp' pp'' hpc' hj' hjh => ?_
        · obtain ⟨rfl, rfl⟩ := huniq pc' pp' hpc' hj'
          exact (hall a ha).1
        · obtain ⟨rfl, rfl⟩ := huniq pc' pp' hpc' hj'
          exact (hall a ha).2 pp'' hjh
      | stop =>
        have h0 : ValidRuns M sem (fun _ => (∅ : Set (X × Part 𝔸 W Fml))) Sp D₀
            (Tree.node ⟨.inr .stop, v⟩ κ) p :=
          Machine.SafeDRev.validRuns (Q := fun _ => (∅ : Set (X × Part 𝔸 W Fml))) (Sp := Sp)
            (fun _ _ _ => Set.Subset.rfl) hSp (Machine.safeD_stopRev h.sup (h.stop κ rfl))
        exact h0.conseq (fun _ => Set.empty_subset _) fun _ => Set.Subset.rfl
      | join =>
        exact ValidRuns.proof_of_step hW hM hE hI hsem (fun x e => Tree.ret_ne_node _ _ _ e.symm)
          (fun κ' e => by cases Tree.node_act_inj e) (fun P Q κ' e => by cases Tree.node_act_inj e) h
      | detach =>
        exact ValidRuns.proof_of_step hW hM hE hI hsem (fun x e => Tree.ret_ne_node _ _ _ e.symm)
          (fun κ' e => by cases Tree.node_act_inj e) (fun P Q κ' e => by cases Tree.node_act_inj e) h
      | newlock =>
        exact ValidRuns.proof_of_step hW hM hE hI hsem (fun x e => Tree.ret_ne_node _ _ _ e.symm)
          (fun κ' e => by cases Tree.node_act_inj e) (fun P Q κ' e => by cases Tree.node_act_inj e) h
      | acquire =>
        exact ValidRuns.proof_of_step hW hM hE hI hsem (fun x e => Tree.ret_ne_node _ _ _ e.symm)
          (fun κ' e => by cases Tree.node_act_inj e) (fun P Q κ' e => by cases Tree.node_act_inj e) h
      | release =>
        exact ValidRuns.proof_of_step hW hM hE hI hsem (fun x e => Tree.ret_ne_node _ _ _ e.symm)
          (fun κ' e => by cases Tree.node_act_inj e) (fun P Q κ' e => by cases Tree.node_act_inj e) h
      | destroy =>
        exact ValidRuns.proof_of_step hW hM hE hI hsem (fun x e => Tree.ret_ne_node _ _ _ e.symm)
          (fun κ' e => by cases Tree.node_act_inj e) (fun P Q κ' e => by cases Tree.node_act_inj e) h

end Pool

end SSA
