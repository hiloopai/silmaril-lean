module

public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidSeq.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X X' Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

section Root

variable {D : Finset 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem proof_not_thrFault_bot :
    ¬ ThrFault M sem D (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p o := by
  intro h
  cases h with
  | act hc _ _ => exact Tree.bot_ne_node _ _ hc
  | frame hc _ _ _ _ => exact Tree.bot_ne_node _ _ hc
  | fork hc _ => exact Tree.bot_ne_node _ _ hc
  | stop hc _ => exact Tree.bot_ne_node _ _ hc
  | join hc _ => exact Tree.bot_ne_node _ _ hc
  | detach hc _ => exact Tree.bot_ne_node _ _ hc
  | newlock hc _ => exact Tree.bot_ne_node _ _ hc
  | acquire hc _ => exact Tree.bot_ne_node _ _ hc
  | release hc _ => exact Tree.bot_ne_node _ _ hc
  | destroy hc _ => exact Tree.bot_ne_node _ _ hc

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem ThrFault.proof_of_root {α : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R X}
    (κ' : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R X')
    (h : ThrFault M sem D (Tree.node α κ) p o) : ThrFault M sem D (Tree.node α κ') p o := by
  cases h with
  | act hc hj hs =>
    obtain rfl := Tree.node_act_inj hc
    exact .act rfl hj hs
  | frame hc hj hs hd hn =>
    obtain rfl := Tree.node_act_inj hc
    exact .frame rfl hj hs hd hn
  | fork hc hn =>
    obtain rfl := Tree.node_act_inj hc
    exact .fork rfl hn
  | stop hc hn =>
    obtain rfl := Tree.node_act_inj hc
    exact .stop rfl hn
  | join hc hn =>
    obtain rfl := Tree.node_act_inj hc
    exact .join rfl hn
  | detach hc hn =>
    obtain rfl := Tree.node_act_inj hc
    exact .detach rfl hn
  | newlock hc hn =>
    obtain rfl := Tree.node_act_inj hc
    exact .newlock rfl hn
  | acquire hc hn =>
    obtain rfl := Tree.node_act_inj hc
    exact .acquire rfl hn
  | release hc hn =>
    obtain rfl := Tree.node_act_inj hc
    exact .release rfl hn
  | destroy hc hn =>
    obtain rfl := Tree.node_act_inj hc
    exact .destroy rfl hn

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem ThrFault.proof_of_bind {a : Tree (thrSigF 𝔸 Fml S).R Z} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    (hnr : ∀ y, a ≠ Tree.ret y) (h : ThrFault M sem D (Tree.bind a d) p o) :
    ThrFault M sem D a p o := by
  rcases Tree.cases a with rfl | ⟨y, rfl⟩ | ⟨α, κ, rfl⟩
  · rw [Tree.bot_bind] at h
    exact (proof_not_thrFault_bot h).elim
  · exact (hnr y rfl).elim
  · rw [Tree.bind_node] at h
    exact h.proof_of_root κ

end Root

section Ret

variable [Nominal 𝔸 X] {E : Env 𝔸 W Fml X} {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
  {s : 𝔸} {x : X} {p : Part 𝔸 W Fml}

theorem Valid.proof_ret_out {z : Part 𝔸 W Fml} (h : Valid M sem E Post Sp t (D, σ, q))
    (hF : FitsAt sem σ (E.part q) z) (hs : σ.pool.val s = some (Tree.ret x, p)) :
    s = t ∧ (x, p) ∈ Post (D ∪ ∅ ∪ supp z.1) :=
  (h.tr (u' := (D ∪ ∅ ∪ supp z.1, (σ.dropThr s).putOut s x p, q))
    (Or.inl (EStep.mk hF (Step.ret hs) (Finset.disjoint_empty_left _)))).here.2.out s x p
    (by simp [Cfg.putOut])

theorem Valid.proof_ret_id (h : Valid M sem E Post Sp t (D, σ, q))
    (hs : σ.pool.val s = some (Tree.ret x, p)) : s = t := by
  obtain ⟨z, hF⟩ := h.here.1.fits
  exact (h.proof_ret_out hF hs).1

theorem ValidRuns.proof_ret
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (h : ∀ D', D ⊆ D' → (x, p) ∈ Post D') : ValidRuns M sem Post Sp D (Tree.ret x) p := by
  have hQ : ∀ D₁ D₂ : Finset 𝔸, D₁ ⊆ D₂ →
      {e : X × Part 𝔸 W Fml | D ⊆ D₁ ∧ e = (x, p)} ⊆ {e | D ⊆ D₂ ∧ e = (x, p)} :=
    fun _ _ h12 _ he => ⟨he.1.trans h12, he.2⟩
  have h0 : ValidRuns M sem (fun D' => {e : X × Part 𝔸 W Fml | D ⊆ D' ∧ e = (x, p)})
      (fun _ => (∅ : Set (Part 𝔸 W Fml))) D (Tree.ret x) p :=
    Machine.SafeDRev.validRuns (Q := fun D' => {e : X × Part 𝔸 W Fml | D ⊆ D' ∧ e = (x, p)})
      (Sp := fun _ => (∅ : Set (Part 𝔸 W Fml))) hQ (fun _ _ _ => Set.Subset.rfl)
      (Machine.safeD_retRev hx ⟨Finset.Subset.refl D, rfl⟩)
  exact h0.conseq (fun D' e he => he.2 ▸ h D' he.1) fun _ => Set.empty_subset _

end Ret

variable [Nominal 𝔸 Y] [Nominal 𝔸 Z]

section Seq

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Post : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸} {o : Option Fml} {D₀ : Finset 𝔸}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_cont_nofault {D : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml Z} {ρ₁ : Cfg 𝔸 S W Fml Y}
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hnr : ∀ s y p, σ₁.pool.val s ≠ some (Tree.ret y, p))
    (hn : ¬ LFault M sem D σ₁) {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (hs : ρ₁.pool.val s = some (c, p)) : ¬ ThrFault M sem D c p (σ₁.tok.val s) := by
  obtain ⟨a, ha, hca⟩ := hP.thr' hs
  intro hf
  rw [show c = Tree.bind a d from hca] at hf
  exact hn ⟨s, a, p, ha, hf.proof_of_bind fun y e => hnr s y p (e ▸ ha)⟩

variable {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

theorem SeqInv.proof_okAt (h : SeqInv M sem E d Mid Post Sp t o D₀ u) :
    OkAt M sem Post Sp t u.1 u.2.1 := by
  cases h with
  | @first D σ ρ₁ σ₂ σ₁ g₁ q hD₀ hK hP hJ hA hnr he htok htD =>
    cases hJ with
    | mk hsp hside hfit _ hids =>
      have hne : ∀ a, a ∉ σ₂.pool.dom ∪ σ₂.out.dom := fun a ha => by
        rw [he] at ha
        exact Finset.notMem_empty _ ha
      refine ⟨?_, fun s x r hs => ?_, fun κ r hs => ?_⟩
      · rintro ⟨s, c, p, hs, hf⟩
        rcases hsp.pool.cases hs with ⟨h, -⟩ | ⟨h, -⟩
        · refine proof_cont_nofault hP hnr hA.here.1.nofault h ?_
          rw [← hP.tok, hsp.tok_left (FMap.mem_dom_of_eq_some h)]
          exact hf
        · exact (hne s (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some h))).elim
      · rcases hsp.out.cases hs with ⟨h, -⟩ | ⟨h, -⟩
        · obtain ⟨_, -, hx, -⟩ := hP.out.right h
          exact hx.elim
        · exact (hne s (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some h))).elim
      · rcases hsp.pool.cases hs with ⟨h, -⟩ | ⟨h, -⟩
        · obtain ⟨a, ha, hca⟩ := hP.thr' h
          rcases Tree.cases a with rfl | ⟨y, rfl⟩ | ⟨α, κ', rfl⟩
          · have e : Tree.node _ κ = (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) := by
              rw [show Tree.node _ κ = Tree.bind (⊥ : Tree (thrSigF 𝔸 Fml S).R Z) d from hca,
                Tree.bot_bind]
            exact (Tree.bot_ne_node _ _ e.symm).elim
          · exact (hnr t y r ha).elim
          · have e : Tree.node _ κ = Tree.bind (Tree.node α κ') d := hca
            rw [Tree.bind_node] at e
            obtain rfl := Tree.node_act_inj e
            exact hA.here.2.stop κ' r ha
        · exact (hne t (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some h))).elim
  | @second D σ ρ₁ σ₂ τ₁ τ₂ σ₁ g₁ g₂ q hK hP hJA hA hnr hJB hB hd htn htD =>
    cases hJA with
    | mk hspA hsideA hfit _ hidsA =>
      cases hJB with
      | mk hspB hsideB _ _ hidsB =>
        refine ⟨?_, fun s x r hs => ?_, fun κ r hs => ?_⟩
        · rintro ⟨s, c, p, hs, hf⟩
          rcases hspA.pool.cases hs with ⟨h, -⟩ | ⟨h, -⟩
          · refine proof_cont_nofault hP hnr hA.here.1.nofault h ?_
            rw [← hP.tok, hspA.tok_left (FMap.mem_dom_of_eq_some h)]
            exact hf
          · rcases hspB.pool.cases hs with ⟨h', -⟩ | ⟨h', -⟩
            · refine hB.here.1.nofault ⟨s, c, p, h', ?_⟩
              rw [show τ₁.tok.val s = σ.tok.val s from
                hspB.tok_left (FMap.mem_dom_of_eq_some h')]
              exact hf
            · exact (Finset.disjoint_left.1 hd
                (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some h))
                (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some h'))).elim
        · rcases hspA.out.cases hs with ⟨h, -⟩ | ⟨h, -⟩
          · obtain ⟨_, -, hx, -⟩ := hP.out.right h
            exact hx.elim
          · rcases hspB.out.cases hs with ⟨h', -⟩ | ⟨h', -⟩
            · exact hB.here.2.out s x r h'
            · exact (Finset.disjoint_left.1 hd
                (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some h))
                (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some h'))).elim
        · rcases hspA.pool.cases hs with ⟨h, -⟩ | ⟨h, -⟩
          · have hm : t ∈ ρ₁.pool.dom := FMap.mem_dom_of_eq_some h
            rw [hP.pool.dom_eq] at hm
            exact (htn hm).elim
          · rcases hspB.pool.cases hs with ⟨h', -⟩ | ⟨h', -⟩
            · exact hB.here.2.stop κ r h'
            · exact (Finset.disjoint_left.1 hd
                (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some h))
                (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some h'))).elim

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] [MulAction (FinPerm 𝔸) E.Q] in
theorem proof_resume_tr
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : (W3r M sem E d).joined.tr v v') :
    (sys M sem (E.resume M sem d fun _ => False)).tr v v' := by
  rw [sys_resume]
  exact Sys3.apart_tr_iff.2 h

omit [Nominal 𝔸 Y] [MulAction (FinPerm 𝔸) E.Q] in
theorem proof_beside_tr
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : (W3 M sem E).joined.tr v v') :
    (sys M sem (E.beside M sem fun _ => False)).tr v v' := by
  rw [sys_beside]
  exact Sys3.apart_tr_iff.2 h

section Tr

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hSp : StopOk sem Sp o)
  (hk : ∀ D' z r, D₀ ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) →
    (z, r) ∈ Mid D' → ValidRuns M sem Post Sp D' (d z) r)

include hW hM hE hI hsem hSp hk

theorem SeqInv.proof_of_first {D : Finset 𝔸} {σ ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {σ₁ : Cfg 𝔸 S W Fml Z}
    {g₁ : Part 𝔸 W Fml} {q : E.Q} (hD₀ : D₀ ⊆ D) (hK : Known E D σ q)
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hJ : JRel sem E (D, σ, q) (D, ρ₁, (σ₂, g₁, q)))
    (hA : Valid M sem (E.resume M sem d fun _ => False) Mid Sp t (D, σ₁, (σ₂, g₁, q)))
    (he : σ₂.pool.dom ∪ σ₂.out.dom = ∅) (htok : t ∈ σ.pool.dom → σ.tok.val t = o)
    (htD : t ∈ D) : SeqInv M sem E d Mid Post Sp t o D₀ (D, σ, q) := by
  by_cases hret : ∃ s y p, σ₁.pool.val s = some (Tree.ret y, p)
  · obtain ⟨y, r, hs⟩ : ∃ y r, σ₁.pool.val t = some (Tree.ret y, r) := by
      obtain ⟨s, y, r, hs⟩ := hret
      exact ⟨y, r, (hA.proof_ret_id hs) ▸ hs⟩
    have hne : ∀ a, a ∉ σ₂.pool.dom ∪ σ₂.out.dom := fun a ha => by
      rw [he] at ha
      exact Finset.notMem_empty _ ha
    cases hJ with
    | mk hsp hside hfit _ hids =>
      obtain ⟨z, hF⟩ := hfit
      have hz : supp z.1 ⊆ D := hK.supp_whole hF
      obtain ⟨g₁', ha, hb, hP', hJ'⟩ := rsplit_ret (M := M) hP hsp hside hids hF hz htD hs
      have hA₁ := hA.tr (proof_resume_tr (Or.inl ha))
      have hmid : (y, r) ∈ Mid D := (hA₁.here.2.out t y r (by simp [Cfg.putOut])).2
      have hsupy : Supports (↑D : Set 𝔸) (Tree.ret y : Tree (thrSigF 𝔸 Fml S).R Z) :=
        hA.here.1.sup t _ r hs
      have hA₂ := hA₁.tr (proof_resume_tr (Or.inl hb))
      have hσt : σ.pool.val t = some (d y, r) := by
        cases hJ' with
        | mk hsp' _ _ _ _ => exact hsp'.pool.right (FMap.val_insert_self _ _ _)
      have hto : t ∉ σ.out.dom := fun hm =>
        Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some hσt) hm
      obtain ⟨g₂, hJB, hSt, hFB⟩ := Known.split_at hW hM hE hI hsem hK ⟨z, hF⟩ hσt
      have hB := (hk D y r hD₀ hsupy hmid).valid hW (Finset.Subset.refl D) hSt
        (by rw [htok (FMap.mem_dom_of_eq_some hσt)]; exact hSp) hFB
      refine .second hK hP' hJ' hA₂ (fun s y' p' h => ?_) hJB hB ?_ ?_ htD
      · by_cases hst : s = t
        · subst hst
          simp [Cfg.dropThr, Cfg.dropTok] at h
        · have h' : σ₁.pool.val s = some (Tree.ret y', p') := by
            simpa [Cfg.dropThr, Cfg.dropTok, hst] using h
          exact hst (hA.proof_ret_id h')
      · refine Finset.disjoint_left.2 fun x hx hx' => ?_
        simp only [Cfg.setThr, Cfg.putTok, Cfg.dropThr, Cfg.dropTok, Cfg.withTbl,
          FMap.dom_insert, FMap.dom_erase, Finset.mem_union, Finset.mem_insert,
          Finset.mem_erase] at hx hx'
        rcases hx with (rfl | hx) | hx
        · rcases hx' with ⟨h, -⟩ | h
          · exact h rfl
          · exact hto h
        · exact hne x (Finset.mem_union_left _ hx)
        · exact hne x (Finset.mem_union_right _ hx)
      · simp [Cfg.dropThr, Cfg.dropTok]
  · exact .first hD₀ hK hP hJ hA (fun s y p h => hret ⟨s, y, p, h⟩) he htok htD

theorem SeqInv.proof_tr (h : SeqInv M sem E d Mid Post Sp t o D₀ u) (ht : (sys M sem E).tr u u') :
    SeqInv M sem E d Mid Post Sp t o D₀ u' := by
  cases h with
  | @first D σ ρ₁ σ₂ σ₁ g₁ q hD₀ hK hP hJ hA hnr he htok htD =>
    have hne : ∀ a, a ∉ σ₂.pool.dom ∪ σ₂.out.dom := fun a ha => by
      rw [he] at ha
      exact Finset.notMem_empty _ ha
    cases hJ with
    | mk hsp hside hfit _ hids =>
      rcases ht with hs | ⟨acc, hm⟩
      · have hK' := hK.step hW hs
        cases hs with
        | @mk _ _ σ' _ s B N z hF hst hd' =>
          obtain ⟨σ₁', ρ₁', σ₂', g₁', hv, hP', hJ', hl, -, -⟩ :=
            rsplit_step hW hP hsp hside hids hF hst hd' (fun y p => hnr s y p)
              fun c p h => (hne s (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some h))).elim
          have hs₁ : s ∈ σ₁.pool.dom := by
            obtain ⟨e, hse⟩ := FMap.mem_dom_iff.1 hst.mem_pool
            rcases hsp.pool.cases hse with ⟨h, -⟩ | ⟨h, -⟩
            · rw [← hP.pool.dom_eq]
              exact FMap.mem_dom_of_eq_some h
            · exact (hne s (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some h))).elim
          obtain rfl := hl hs₁
          have htB : t ∉ B := fun hB =>
            Finset.disjoint_left.1 hd' hB (Finset.mem_union_left _ htD)
          exact SeqInv.proof_of_first hW hM hE hI hsem hSp hk
            (hD₀.trans (Finset.subset_union_left.trans Finset.subset_union_left)) hK' hP' hJ'
            (hA.tr (proof_resume_tr (Or.inl hv))) he
            (fun h => by
              rw [hst.tok_of htB h]
              rcases Finset.mem_union.1 (hst.pool_dom h) with h' | h'
              · exact htok h'
              · exact (htB h').elim)
            (Finset.mem_union_left _ (Finset.mem_union_left _ htD))
      · have hK' := hK.move hm
        cases hm with
        | @mk _ _ σ' _ q' B N l z hF hmE hmv hfit' hd' =>
          obtain ⟨σ₁', ρ₁', σ₂', g₁', hv, hP', hJ', hi2, -⟩ :=
            rsplit_move (M := M) hP hsp hside hids hF hmE hmv hfit' hd'
          have he' : σ₂'.pool.dom ∪ σ₂'.out.dom = ∅ := by
            rw [he] at hi2
            exact Finset.subset_empty.1 hi2
          exact SeqInv.proof_of_first hW hM hE hI hsem hSp hk
            (hD₀.trans (Finset.subset_union_left.trans Finset.subset_union_left)) hK' hP' hJ'
            (hA.tr (proof_resume_tr (Or.inr ⟨acc, hv⟩))) he'
            (fun h => by
              have h' : t ∈ σ.pool.dom := by
                rw [← hmv.ids.1]
                exact h
              rw [hmv.tok_of hF.out h']
              exact htok h')
            (Finset.mem_union_left _ (Finset.mem_union_left _ htD))
  | @second D σ ρ₁ σ₂ τ₁ τ₂ σ₁ g₁ g₂ q hK hP hJA hA hnr hJB hB hd htn htD =>
    cases hJA with
    | mk hspA hsideA hfit _ hidsA =>
      cases hJB with
      | mk hspB hsideB _ _ hidsB =>
        rcases ht with hs | ⟨acc, hm⟩
        · have hK' := hK.step hW hs
          cases hs with
          | @mk _ _ σ' _ s B N z hF hst hd' =>
            obtain ⟨e, hse⟩ := FMap.mem_dom_iff.1 hst.mem_pool
            obtain ⟨σ₁', ρ₁', σ₂', g₁', hvA, hP', hJA', hlA, hiA, hi1⟩ :=
              rsplit_step hW hP hspA hsideA hidsA hF hst hd' (fun y p => hnr s y p)
                fun c p h => right_thread hspA hspB hd hB.here.1 h
            obtain ⟨τ₁', τ₂', g₂', hvB, hJB', hlB, hiB⟩ :=
              split_step hW hspB hsideB hidsB hF hst hd' fun c p h => by
                have hσs := hspB.pool.right h
                rcases hspA.pool.cases hσs with ⟨h', -⟩ | ⟨h', -⟩
                · refine ⟨fun k v κ e => ?_, (Cfg.supports_thr hK.pool hσs).2.1⟩
                  subst e
                  exact not_thrFault_step (o := σ₁.tok.val s)
                    (proof_cont_nofault hP hnr hA.here.1.nofault h')
                · exact (Finset.disjoint_left.1 hd
                    (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some h'))
                    (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some h))).elim
            have hBD : ∀ x ∈ B, x ∉ D := fun x hx hxD =>
              Finset.disjoint_left.1 hd' hx (Finset.mem_union_left _ hxD)
            have hA' := hA.tr (proof_resume_tr (Or.inl hvA))
            have htn' : t ∉ σ₁'.pool.dom := fun hm =>
              (Finset.mem_union.1 (hi1 hm)).elim htn fun hB' => hBD t hB' htD
            have hd'' : Disjoint (σ₂'.pool.dom ∪ σ₂'.out.dom)
                (τ₂'.pool.dom ∪ τ₂'.out.dom) := by
              refine Finset.disjoint_left.2 fun x hx hx' => ?_
              rcases hspA.pool.cases hse with ⟨h, -⟩ | ⟨h, -⟩
              · have hs₁ : s ∈ σ₁.pool.dom := by
                  rw [← hP.pool.dom_eq]
                  exact FMap.mem_dom_of_eq_some h
                rw [hlA hs₁] at hx
                rcases Finset.mem_union.1 (hiB hx') with hx'' | hxB
                · exact Finset.disjoint_left.1 hd hx hx''
                · exact hBD x hxB (hidsA hx)
              · rcases hspB.pool.cases hse with ⟨h', -⟩ | ⟨h', -⟩
                · rw [hlB (FMap.mem_dom_of_eq_some h')] at hx'
                  rcases Finset.mem_union.1 (hiA hx) with hx'' | hxB
                  · exact Finset.disjoint_left.1 hd hx'' hx'
                  · exact hBD x hxB (hidsB hx')
                · exact Finset.disjoint_left.1 hd
                    (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some h))
                    (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some h'))
            exact .second hK' hP' hJA' hA'
              (fun s' y' p' h => htn' (hA'.proof_ret_id h ▸ FMap.mem_dom_of_eq_some h)) hJB'
              (hB.tr (proof_beside_tr (Or.inl hvB))) hd'' htn'
              (Finset.mem_union_left _ (Finset.mem_union_left _ htD))
        · have hK' := hK.move hm
          cases hm with
          | @mk _ _ σ' _ q' B N l z hF hmE hmv hfit' hd' =>
            obtain ⟨σ₁', ρ₁', σ₂', g₁', hvA, hP', hJA', hiA, hi1⟩ :=
              rsplit_move (M := M) hP hspA hsideA hidsA hF hmE hmv hfit' hd'
            obtain ⟨τ₁', τ₂', g₂', hvB, hJB', hiB⟩ :=
              split_move (M := M) hspB hsideB hidsB hF hmE hmv hfit' hd'
            exact .second hK' hP' hJA' (hA.tr (proof_resume_tr (Or.inr ⟨acc, hvA⟩)))
              (fun s' y' p' h => hnr s' y' p' (hi1 ▸ h)) hJB'
              (hB.tr (proof_beside_tr (Or.inr ⟨acc, hvB⟩)))
              (Finset.disjoint_of_subset_left hiA (Finset.disjoint_of_subset_right hiB hd))
              (by rw [hi1]; exact htn)
              (Finset.mem_union_left _ (Finset.mem_union_left _ htD))

theorem SeqInv.proof_reach (h : SeqInv M sem E d Mid Post Sp t o D₀ u)
    (hr : (sys M sem E).Reach u u') : SeqInv M sem E d Mid Post Sp t o D₀ u' := by
  induction hr with
  | refl => exact h
  | tail _ ht ih => exact ih.proof_tr hW hM hE hI hsem hSp hk ht

end Tr

end Seq

theorem ValidRuns.proof_bind (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c : Tree (thrSigF 𝔸 Fml S).R Z} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Post : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D sd : Finset 𝔸} {p : Part 𝔸 W Fml}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (hc : ValidRuns M sem Mid Sp D c p)
    (hk : ∀ D' z r, D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) → (z, r) ∈ Mid D' →
      ValidRuns M sem Post Sp D' (d z) r) :
    ValidRuns M sem Post Sp D (Tree.bind c d) p := by
  have hsup : Supports (↑D : Set 𝔸) (Tree.bind c d) :=
    (Tree.supports_bind hc.sup hd).mono (by
      rw [← Finset.coe_union]
      exact Finset.coe_subset.2 (Finset.union_subset (Finset.Subset.refl D) hsd))
  refine ⟨hsup, fun E _ D₁ q t T o hD hS hSo hF D' σ' q' hr => ?_⟩
  obtain ⟨σ₂, g₁, hσ₂, hside, he, hfit₁, hP, hsp⟩ :=
    resume_start (d := d) (c := c) hS (hsup.mono (Finset.coe_subset.2 hD)) hF
  have hSt : Start (E.resume M sem d fun _ => False) D₁ T t p o (σ₂, g₁, q) :=
    hS.resume hW hM hE hI hsem hd (hsd.trans hD) (fun _ _ _ h => h) hσ₂ hside
  have hA := hc.valid hW hD hSt hSo hfit₁
  have hinv : SeqInv M sem E d Mid Post Sp t o D (D₁, Cfg.one T t (Tree.bind c d) p o, q) :=
    SeqInv.proof_of_first hW hM hE hI hsem hSo hk hD
      (hS.known (hsup.mono (Finset.coe_subset.2 hD))) hP
      (JRel.mk hsp hside hF (Finset.Subset.refl _) (by rw [he]; exact Finset.empty_subset _))
      hA he (fun _ => tokOne_val_self t o) hS.id
  exact (hinv.proof_reach hW hM hE hI hsem hSo hk hr).proof_okAt

end Pool

end SSA
