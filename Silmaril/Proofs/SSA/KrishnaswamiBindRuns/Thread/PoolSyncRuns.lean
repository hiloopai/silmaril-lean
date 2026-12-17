module

public import Silmaril.SSA.KrishnaswamiBindRuns.Thread.PoolSyncRuns.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSyncRuns.lean
   Revision 952b94c28e596adacb74fd2256af33d816556940. See docs/ssa/ssa-v2/comparisons/run-cong-bind.md. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

/-! ## Fewer names known -/

section Fewer

variable {E : Env 𝔸 W Fml Y} {D D' : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
theorem proof_reach_fewer (hsub : D' ⊆ D) {D₂ : Finset 𝔸} {σ₂ : Cfg 𝔸 S W Fml Y} {q₂ : E.Q}
    (hr : (sys M sem E).Reach (D, σ, q) (D₂, σ₂, q₂)) :
    ∃ D₂', D₂' ⊆ D₂ ∧ (sys M sem E).Reach (D', σ, q) (D₂', σ₂, q₂) := by
  obtain ⟨⟨D₂', x⟩, hr', hs, e⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).reach
    (u := (D, σ, q)) (v := (D', σ, q)) ⟨hsub, rfl⟩ hr
  obtain rfl : x = (σ₂, q₂) := e
  exact ⟨D₂', hs, hr'⟩

theorem StuckAt.proof_fewer [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D' σ q) (hsub : D' ⊆ D) {q' : E.Q} (hs : StuckAt M sem E D σ q q') :
    StuckAt M sem E D' σ q q' := by
  obtain ⟨D₃, σ₃, hr, hne, hd⟩ := hs
  obtain ⟨D₃', -, hr'⟩ := proof_reach_fewer hsub hr
  exact ⟨D₃', σ₃, hr', hne, dead_names hW hE hsem (Known.reach hW hr' hK) hd⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
theorem PoolLe.proof_of_until_sub
    {R Sw : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop}
    (h : (sys M sem E).Until (sys M sem E) R Sw)
    (hq : ∀ u v, R u v → v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1))
    (hSw : ∀ u v, Sw u v → v.1 ⊆ u.1 ∧ v.2.2 = u.2.2 ∧ PoolLe M sem E u.1 u.2.1 v.2.1 u.2.2)
    {σ' : Cfg 𝔸 S W Fml Y} (hR : R (D, σ, q) (D', σ', q)) :
    (∀ σf q', Ends M sem E D σ q σf q' → Ends M sem E D' σ' q σf q') ∧
      (∀ q', Covers M sem E D σ q q' → Covers M sem E D' σ' q q') ∧
      (∀ q', DivAt M sem E D σ q q' → DivAt M sem E D' σ' q q') ∧
      (Infs M sem E D σ q → Infs M sem E D' σ' q) := by
  have sw : ∀ u v, Sw u v → ∃ D₁' σ₁', v = (D₁', σ₁', u.2.2) ∧ D₁' ⊆ u.1 ∧
      PoolLe M sem E u.1 u.2.1 σ₁' u.2.2 := by
    rintro ⟨D₁, σ₁, q₁⟩ ⟨D₂, σ₂, q₂⟩ hsw
    obtain ⟨e₁, e₂, hle⟩ := hSw _ _ hsw
    obtain rfl : q₂ = q₁ := e₂
    exact ⟨D₂, σ₂, rfl, e₁, hle⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro σf q' ⟨hemp, Df, hr⟩
    refine ⟨hemp, ?_⟩
    rcases h.reach hR hr with ⟨⟨D₂, σ₂, q₂⟩, hv, hR'⟩ | ⟨⟨D₁, σ₁, q₁⟩, v₁, hv₁, hsw, hr₁⟩
    · obtain ⟨e₁, e₂⟩ := hq _ _ hR'
      obtain rfl : q₂ = q' := e₁
      obtain rfl : σ₂ = σf := e₂ hemp
      exact ⟨D₂, hv⟩
    · obtain ⟨D₁', σ₁', rfl, hsub, hle⟩ := sw _ _ hsw
      obtain ⟨-, D₂, hr₂⟩ := hle.ends σf q' ⟨hemp, Df, hr₁⟩
      obtain ⟨D₂', -, hr₂'⟩ := proof_reach_fewer hsub hr₂
      exact ⟨D₂', hv₁.trans hr₂'⟩
  · rintro q' ⟨Df, σf, hr⟩
    rcases h.reach hR hr with ⟨⟨D₂, σ₂, q₂⟩, hv, hR'⟩ | ⟨⟨D₁, σ₁, q₁⟩, v₁, hv₁, hsw, hr₁⟩
    · obtain rfl : q₂ = q' := (hq _ _ hR').1
      exact ⟨D₂, σ₂, hv⟩
    · obtain ⟨D₁', σ₁', rfl, hsub, hle⟩ := sw _ _ hsw
      obtain ⟨D₂, σ₂, hr₂⟩ := hle.covers q' ⟨Df, σf, hr₁⟩
      obtain ⟨D₂', -, hr₂'⟩ := proof_reach_fewer hsub hr₂
      exact ⟨D₂', σ₂, hv₁.trans hr₂'⟩
  · rintro q' ⟨Df, σf, hr, hd⟩
    rcases h.reach hR hr with ⟨⟨D₂, σ₂, q₂⟩, hv, hR'⟩ | ⟨⟨D₁, σ₁, q₁⟩, v₁, hv₁, hsw, hr₁⟩
    · obtain rfl : q₂ = q' := (hq _ _ hR').1
      rcases h.div hR' hd with hd' | ⟨⟨D₁, σ₁, q₁⟩, v₁, hv₁, hsw, hd₁⟩
      · exact ⟨D₂, σ₂, hv, hd'⟩
      · obtain ⟨D₁', σ₁', rfl, hsub, hle⟩ := sw _ _ hsw
        obtain rfl : q₁ = q₂ := sreach_env hv₁
        obtain ⟨D₃, σ₃, hr₃, hd₃⟩ := hle.divAt q₁ ⟨D₁, σ₁, Sys.Reach.refl _, hd₁⟩
        obtain ⟨D₃', hs₃, hr₃'⟩ := proof_reach_fewer hsub hr₃
        exact ⟨D₃', σ₃, (hv.trans (Sys.SReach.reach hv₁)).trans hr₃',
          (fewer_sim (M := M) (sem := sem) (E := E)).div (u := (D₃, σ₃, q₁))
            (v := (D₃', σ₃, q₁)) ⟨hs₃, rfl⟩ hd₃⟩
    · obtain ⟨D₁', σ₁', rfl, hsub, hle⟩ := sw _ _ hsw
      obtain ⟨D₃, σ₃, hr₃, hd₃⟩ := hle.divAt q' ⟨Df, σf, hr₁, hd⟩
      obtain ⟨D₃', hs₃, hr₃'⟩ := proof_reach_fewer hsub hr₃
      exact ⟨D₃', σ₃, hv₁.trans hr₃',
        (fewer_sim (M := M) (sem := sem) (E := E)).div (u := (D₃, σ₃, q'))
          (v := (D₃', σ₃, q')) ⟨hs₃, rfl⟩ hd₃⟩
  · intro hi
    rcases h.inf hR hi with hi' | ⟨⟨D₁, σ₁, q₁⟩, v₁, hv₁, hsw, hi₁⟩
    · exact hi'
    · obtain ⟨D₁', σ₁', rfl, hsub, hle⟩ := sw _ _ hsw
      exact Sys.Inf.of_reach hv₁ ((fewer_sim (M := M) (sem := sem) (E := E)).inf
        (u := (D₁, σ₁', q₁)) (v := (D₁', σ₁', q₁)) ⟨hsub, rfl⟩ (hle.infs hi₁))

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
theorem JRel.proof_inv {D₁ : Finset 𝔸} {σ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ : Part 𝔸 W Fml} {q₁ : E.Q}
    (h : JRel sem E (D, σ, q) (D₁, σ₁, (σ₂, g₁, q₁))) :
    q₁ = q ∧ Split σ σ₁ σ₂ ∧ BigJoin (σ₂.part (E.part q)) σ₂.slots g₁ ∧
      Fits sem σ (E.part q) ∧ D ⊆ D₁ ∧ σ₂.pool.dom ∪ σ₂.out.dom ⊆ D₁ := by
  cases h with
  | mk hsp hside hfit hsub hids => exact ⟨rfl, hsp, hside, hfit, hsub, hids⟩

end Fewer

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_cont_eq_of_empty {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {σ₁ : Cfg 𝔸 S W Fml Z}
    {ρ ρ' : Cfg 𝔸 S W Fml Y} (h : PRel (Cont d) NoRes σ₁ ρ) (h' : PRel (Cont d') NoRes σ₁ ρ')
    (he : σ₁.pool.dom = ∅) : ρ' = ρ := by
  have hp : ρ'.pool = ρ.pool := FMap.ext_val (funext fun a => by
    have h0 : σ₁.pool.val a = none :=
      FMap.not_mem_dom_iff.1 (by rw [he]; exact Finset.notMem_empty a)
    rw [h.pool.none_left h0, h'.pool.none_left h0])
  have ho : ρ'.out = ρ.out := FMap.ext_val (funext fun a => by
    rw [cont_out_none h a, cont_out_none h' a])
  obtain ⟨T, pool, tok, out, rest⟩ := ρ
  obtain ⟨T', pool', tok', out', rest'⟩ := ρ'
  obtain rfl : T' = T := h'.tbl.trans h.tbl.symm
  obtain rfl : tok' = tok := h'.tok.trans h.tok.symm
  obtain rfl : rest' = rest := h'.rest.trans h.rest.symm
  obtain rfl : pool' = pool := hp
  obtain rfl : out' = out := ho
  rfl

/-! ## The two pools, with their reading -/

section Sync

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸}
  {D₀ : Finset 𝔸}

namespace SyncC

variable {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z}
  {ρ₁ ρ₁' σ₂ : Cfg 𝔸 S W Fml Y} {g₁ : Part 𝔸 W Fml}

theorem proof_pool_dom (h : SyncC M sem E d d' Mid Sp t D₀ D D' σ σ' q σ₁ ρ₁ ρ₁' σ₂ g₁) :
    σ'.pool.dom = σ.pool.dom := by
  obtain ⟨-, hsp, -, -, -, -⟩ := h.jl.proof_inv
  obtain ⟨-, hsp', -, -, -, -⟩ := h.jr.proof_inv
  ext a
  rw [hsp'.pool.mem_dom, hsp.pool.mem_dom, h.right.pool.dom_eq, h.left.pool.dom_eq]

theorem proof_eq_of_empty (h : SyncC M sem E d d' Mid Sp t D₀ D D' σ σ' q σ₁ ρ₁ ρ₁' σ₂ g₁)
    (he : σ.pool.dom = ∅) : σ' = σ := by
  obtain ⟨-, hsp, -, -, -, -⟩ := h.jl.proof_inv
  obtain ⟨-, hsp', -, -, -, -⟩ := h.jr.proof_inv
  have h1 : σ₁.pool.dom = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
    have h2 : a ∈ σ.pool.dom :=
      hsp.pool.mem_dom.2 (Or.inl (by rw [h.left.pool.dom_eq]; exact ha))
    rw [he] at h2
    exact Finset.notMem_empty a h2
  obtain rfl : ρ₁' = ρ₁ := proof_cont_eq_of_empty h.left h.right h1
  exact hsp'.func hsp

end SyncC

variable {J' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop} {b r : Prop}
  {u v : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

theorem SyncV.proof_q_eq (h : SyncV M sem E d d' Mid Sp t D₀ J' b r u v) : v.2.2 = u.2.2 := by
  cases h
  rfl

theorem SyncV.proof_pool_ne (h : SyncV M sem E d d' Mid Sp t D₀ J' b r u v)
    (hne : u.2.1.pool.dom ≠ ∅) : v.2.1.pool.dom ≠ ∅ := by
  cases h with
  | mk hC _ _ _ =>
    rw [hC.proof_pool_dom]
    exact hne

theorem SyncV.proof_eq_of_empty (h : SyncV M sem E d d' Mid Sp t D₀ J' b r u v)
    (he : u.2.1.pool.dom = ∅) : v.2.1 = u.2.1 := by
  cases h with
  | mk hC _ _ _ => exact hC.proof_eq_of_empty he

theorem proof_syncV_until (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hJ' : ∀ u u', J' u → (sys M sem E).tr u u' → J' u') :
    (sys M sem E).Until (sys M sem E) (SyncV M sem E d d' Mid Sp t D₀ J' b False)
      (SyncV M sem E d d' Mid Sp t D₀ J' b True) where
  step := by
    rintro u v u' hR hstep
    obtain @⟨D, D', σ, σ', q, σ₁, ρ₁, ρ₁', σ₂, g₁, hC, hb, hr, hj⟩ := hR
    have hnr : ∀ s y p, σ₁.pool.val s ≠ some (Tree.ret y, p) := fun s y p e =>
      hr.2 ⟨s, y, p, e⟩
    have hG₁ := hC.sound.step hstep
    have hK₁ := hC.known.step hW hstep
    obtain ⟨-, hsp, hside, hfit, -, hids⟩ := hC.jl.proof_inv
    cases hstep with
    | @mk _ _ σ₃ _ s B N z hF hst hd =>
      have htB : t ∉ B := fun h =>
        Finset.disjoint_left.1 hd h (Finset.mem_union_left _ hC.id)
      obtain ⟨σ₁', ρ₁n, σ₂', g₁', hv, hPn, hJn, -, -, hdom⟩ :=
        rsplit_step hW hC.left hsp hside hids hF hst hd (fun y p => hnr s y p)
          fun c p h => ⟨fun k v κ e => by
            subst e
            exact not_thrFault_step (hC.sound.thread (hsp.pool.right h)).1,
            (hC.sound.thread (hsp.pool.right h)).2⟩
      obtain ⟨⟨D₃, σ₃', q₃⟩, ρ₁n', hv', hPn', hJn'⟩ :=
        rmerge_step (v := (D, σ₁, (σ₂, g₁, q))) hW hM hC.right hC.jr hnr hv
      obtain ⟨rfl, -⟩ := hJn'.proof_inv
      have hC' : SyncC M sem E d d' Mid Sp t D₀ (D ∪ N ∪ supp z.1) D₃ σ₃ σ₃' q σ₁' ρ₁n ρ₁n'
          σ₂' g₁' :=
        ⟨hC.sub.trans (Finset.subset_union_left.trans Finset.subset_union_left), hPn, hPn', hJn,
          hJn', hC.valid.tr (resume_tr (Or.inl hv)), hG₁, hK₁, hC.known'.step hW hv',
          Finset.mem_union_left _ (Finset.mem_union_left _ hC.id), fun ht => by
            rw [hst.tok_of htB ht]
            exact hC.stop ((Finset.mem_union.1 (hst.pool_dom ht)).resolve_right htB)⟩
      have hb' : b → t ∉ σ₁'.pool.dom := fun h hm =>
        (Finset.mem_union.1 (hdom hm)).elim (hb h) htB
      have hj' := hJ' _ _ hj (Or.inl hv')
      refine ⟨_, hv', ?_⟩
      by_cases hsw : ∃ s y p, σ₁'.pool.val s = some (Tree.ret y, p)
      · exact Or.inr (SyncV.mk hC' hb' (iff_of_true trivial hsw) hj')
      · exact Or.inl (SyncV.mk hC' hb' (iff_of_false id hsw) hj')
  move := by
    rintro u v acc u' hR hmove
    obtain @⟨D, D', σ, σ', q, σ₁, ρ₁, ρ₁', σ₂, g₁, hC, hb, hr, hj⟩ := hR
    have hG₁ := hC.sound.move hmove
    have hK₁ := hC.known.move hmove
    obtain ⟨-, hsp, hside, hfit, -, hids⟩ := hC.jl.proof_inv
    cases hmove with
    | @mk _ _ σ₃ _ q' B N l z hF hmE hmv hfit₃ hd =>
      obtain ⟨σ₁', ρ₁n, σ₂', g₁', hv, hPn, hJn, -, hpool⟩ :=
        rsplit_move (M := M) hC.left hsp hside hids hF hmE hmv hfit₃ hd
      obtain ⟨acc', ⟨D₃, σ₃', q₃⟩, ρ₁n', hv', hacc, hPn', hJn'⟩ :=
        rmerge_move (v := (D, σ₁, (σ₂, g₁, q))) hW hM hC.right hC.jr hv
      obtain ⟨rfl, -⟩ := hJn'.proof_inv
      have hC' : SyncC M sem E d d' Mid Sp t D₀ (D ∪ N ∪ supp z.1) D₃ σ₃ σ₃' q' σ₁' ρ₁n ρ₁n'
          σ₂' g₁' :=
        ⟨hC.sub.trans (Finset.subset_union_left.trans Finset.subset_union_left), hPn, hPn', hJn,
          hJn', hC.valid.tr (resume_tr (Or.inr ⟨acc, hv⟩)), hG₁, hK₁, hC.known'.move hv',
          Finset.mem_union_left _ (Finset.mem_union_left _ hC.id), fun ht => by
            rw [hmv.ids.1] at ht
            rw [hmv.tok_of hF.out ht]
            exact hC.stop ht⟩
      exact ⟨acc', _, hv', hacc, Or.inl (SyncV.mk hC' (by rw [hpool]; exact hb)
        (by rw [hpool]; exact hr) (hJ' _ _ hj (Or.inr ⟨acc', hv'⟩)))⟩
  bot := by
    rintro _ _ ⟨hC, -, hr, -⟩ hbot
    obtain ⟨-, hsp, -, -, -, -⟩ := hC.jl.proof_inv
    obtain ⟨-, hsp', -, -, -, -⟩ := hC.jr.proof_inv
    exact hsp'.atBot_iff.2 ((hsp.atBot_iff.1 hbot).imp_left
      (cont_atBot hC.left hC.right fun s y p e => hr.2 ⟨s, y, p, e⟩))

theorem SyncV.proof_dead (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hR : SyncV M sem E d d' Mid Sp t D₀ J' b False u v) (hd : (sys M sem E).Dead u) :
    (sys M sem E).Dead v := by
  obtain @⟨D, D', σ, σ', q, σ₁, ρ₁, ρ₁', σ₂, g₁, hC, hb, hr, hj⟩ := hR
  have hnr : ∀ s y p, σ₁.pool.val s ≠ some (Tree.ret y, p) := fun s y p e =>
    hr.2 ⟨s, y, p, e⟩
  obtain ⟨-, hsp, hside, hfit, -, hids⟩ := hC.jl.proof_inv
  obtain ⟨-, hsp', hside', hfit', -, hids'⟩ := hC.jr.proof_inv
  refine dead_names (D' := D) hW hE hsem hC.known' ⟨fun hb' => hd.1 ?_, ?_⟩
  · exact hsp.atBot_iff.2 ((hsp'.atBot_iff.1 hb').imp_left (cont_atBot hC.right hC.left hnr))
  · rintro u' (hs | ⟨acc, hm⟩)
    · cases hs with
      | @mk _ _ σ₃ _ s B N z hF hst hdj =>
        obtain ⟨σ₁', ρ₁n, σ₂', g₁', hv, -⟩ :=
          rsplit_step hW hC.right hsp' hside' hids' hF hst hdj (fun y p => hnr s y p)
            fun c p h => ⟨fun k v κ e => by
              subst e
              exact not_thrFault_step (hC.sound.thread (hsp.pool.right h)).1,
              (hC.sound.thread (hsp.pool.right h)).2⟩
        obtain ⟨u'', -, hu'', -⟩ :=
          rmerge_step (v := (D, σ₁, (σ₂, g₁, q))) hW hM hC.left hC.jl hnr hv
        exact hd.2 u'' (Or.inl hu'')
    · cases hm with
      | @mk _ _ σ₃ _ q' B N l z hF hmE hmv hfit₃ hdj =>
        obtain ⟨σ₁', ρ₁n, σ₂', g₁', hv, -⟩ :=
          rsplit_move (M := M) hC.right hsp' hside' hids' hF hmE hmv hfit₃ hdj
        obtain ⟨acc', u'', -, hu'', -⟩ :=
          rmerge_move (v := (D, σ₁, (σ₂, g₁, q))) hW hM hC.left hC.jl hv
        exact hd.2 u'' (Or.inr ⟨acc', hu''⟩)

/-! ## Once `t` has gone on -/

theorem SyncV.proof_sw_gone (h : SyncV M sem E d d' Mid Sp t D₀ J' True True u v) : False := by
  obtain @⟨D, D', σ, σ', q, σ₁, ρ₁, ρ₁', σ₂, g₁, hC, hb, hr, hj⟩ := h
  obtain ⟨s, y, p, e⟩ := hr.1 trivial
  exact hb trivial (FMap.mem_dom_of_eq_some ((hC.valid.ret_id e) ▸ e))

variable {D D' : Finset 𝔸} {σ σ' τ : Cfg 𝔸 S W Fml Y} {q : E.Q}

theorem SyncV.proof_poolLe_gone (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (h : SyncV M sem E d d' Mid Sp t D₀ (fun _ => True) True False (D, σ, q) (D, τ, q)) :
    PoolLe M sem E D σ τ q := by
  obtain ⟨h1, h2, h3, h4⟩ := PoolLe.of_until
    (proof_syncV_until (M := M) (sem := sem) (E := E) (d := d) (d' := d') (Mid := Mid) (Sp := Sp)
      (t := t) (D₀ := D₀) (J' := fun _ => True) (b := True) hW hM (fun _ _ _ _ => trivial))
    (fun _ _ hR => ⟨hR.proof_q_eq, hR.proof_eq_of_empty⟩) (fun _ _ hsw => hsw.proof_sw_gone.elim) h
  exact ⟨h1, h2, h3, h4⟩

theorem SyncV.proof_stuck_gone (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : SyncV M sem E d d' Mid Sp t D₀ (fun _ => True) True False (D, σ, q) (D, τ, q))
    {q' : E.Q} (hs : StuckAt M sem E D σ q q') : StuckAt M sem E D τ q q' :=
  stuck_of_until (u := (D, σ, q)) (v := (D, τ, q))
    (proof_syncV_until (M := M) (sem := sem) (E := E) (d := d) (d' := d') (Mid := Mid) (Sp := Sp)
      (t := t) (D₀ := D₀) (J' := fun _ => True) (b := True) hW hM (fun _ _ _ _ => trivial))
    (fun _ _ hR hd hne => ⟨hR.proof_q_eq, hR.proof_pool_ne hne, hR.proof_dead hW hM hE hsem hd⟩)
    (fun _ _ hsw => hsw.proof_sw_gone.elim) h hs

/-! ## The switch -/

theorem SyncV.proof_gone
    (h : SyncV M sem E d d' Mid Sp t D₀ J' False True (D, σ, q) (D', σ', q)) :
    ∃ y r, (y, r) ∈ Mid D ∧
      Supports (↑D : Set 𝔸) (Tree.ret y : Tree (thrSigF 𝔸 Fml S).R Z) ∧
      σ.pool.val t = some (d y, r) ∧ σ'.pool.val t = some (d' y, r) ∧
      σ'.tok.val t = σ.tok.val t ∧ Fits sem (σ'.setThr t (d y) r) (E.part q) ∧
      SyncV M sem E d d' Mid Sp t D₀ (fun _ => True) True False (D, σ, q)
        (D, σ'.setThr t (d y) r, q) := by
  obtain @⟨D, D', σ, σ', q, σ₁, ρ₁, ρ₁', σ₂, g₁, hC, hb, hr, hj⟩ := h
  obtain ⟨y, r, hs⟩ : ∃ y r, σ₁.pool.val t = some (Tree.ret y, r) := by
    obtain ⟨s, y, r, hs⟩ := hr.1 trivial
    exact ⟨y, r, (hC.valid.ret_id hs) ▸ hs⟩
  obtain ⟨-, hsp, hside, hfit, -, hids⟩ := hC.jl.proof_inv
  obtain ⟨-, hsp', hside', hfit', hsub', hids'⟩ := hC.jr.proof_inv
  obtain ⟨z, hF⟩ := hfit
  have hz : supp z.1 ⊆ D := hC.known.supp_whole hF
  -- the thread returns, and its result goes on
  obtain ⟨g₁', ha, hb₂, hP₂, hJ₂⟩ :=
    rsplit_ret (M := M) hC.left hsp hside hids hF hz hC.id hs
  have hA₁ := hC.valid.tr (resume_tr (Or.inl ha))
  have hmid : (y, r) ∈ Mid D := (hA₁.here.2.out t y r (by simp [Cfg.putOut])).2
  have hsupy : Supports (↑D : Set 𝔸) (Tree.ret y : Tree (thrSigF 𝔸 Fml S).R Z) :=
    hC.valid.here.1.sup t _ r hs
  have hA₂ := hA₁.tr (resume_tr (Or.inl hb₂))
  -- the thread in the two pools
  obtain ⟨c, hc, hbc⟩ := hC.left.thr hs
  obtain rfl : c = d y := by
    rw [show c = Tree.bind (Tree.ret y) d from hbc, Tree.ret_bind]
  obtain ⟨c', hc', hbc'⟩ := hC.right.thr hs
  obtain rfl : c' = d' y := by
    rw [show c' = Tree.bind (Tree.ret y) d' from hbc', Tree.ret_bind]
  have hσt : σ.pool.val t = some (d y, r) := hsp.pool.left hc
  have hσt' : σ'.pool.val t = some (d' y, r) := hsp'.pool.left hc'
  have htok : σ'.tok.val t = σ.tok.val t := by
    rw [← hsp'.tok_left (FMap.mem_dom_of_eq_some hc'), ← hsp.tok_left (FMap.mem_dom_of_eq_some hc),
      hC.right.tok, hC.left.tok]
  have hfitτ : Fits sem (σ'.setThr t (d y) r) (E.part q) := by
    obtain ⟨g₀, -, -, hrest⟩ := replace_start hσt' hfit'
    exact (hrest (d y)).2
  -- the second pool with `d y` for `t`: its reading
  have hsp₂ : Split (σ'.setThr t (d y) r) ((ρ₁'.dropThr t).dropTok t)
      ((σ₂.setThr t (d y) r).putTok t (σ₁.tok.val t)) := by
    have h1 := (hsp'.shift hc' (cont_out_none hC.right t)).setThr_right (s := t)
      (show ((ρ₁'.dropThr t).dropTok t).pool.val t = none from FMap.val_erase_self _ _)
      (show ((ρ₁'.dropThr t).dropTok t).tok.val t = none from FMap.val_erase_self _ _) (d y) r
    have e : ((σ₂.setThr t (d' y) r).putTok t (ρ₁'.tok.val t)).setThr t (d y) r =
        (σ₂.setThr t (d y) r).putTok t (σ₁.tok.val t) := by
      rw [hC.right.tok]
      show ((σ₂.setThr t (d' y) r).setThr t (d y) r).putTok t (σ₁.tok.val t) = _
      rw [Cfg.setThr_setThr]
    rwa [e] at h1
  obtain ⟨-, -, hside₂, -, -, hids₂⟩ := hJ₂.proof_inv
  have hK₂ : Known E D (σ'.setThr t (d y) r) q :=
    (hC.known'.mono hsub').setThr hσt' (hC.sound.thread hσt).2
  refine ⟨y, r, hmid, hsupy, hσt, hσt', htok, hfitτ, SyncV.mk
    ⟨hC.sub, hP₂, (hC.right.dropThr t).dropTok t, hJ₂,
      JRel.mk hsp₂ hside₂ hfitτ (Finset.Subset.refl _) hids₂, hA₂, hC.sound, hC.known, hK₂,
      hC.id, hC.stop⟩
    (fun _ => by simp [Cfg.dropThr, Cfg.dropTok]) (iff_of_false id ?_) trivial⟩
  rintro ⟨s', y', p', h'⟩
  by_cases hst : s' = t
  · subst hst
    simp [Cfg.dropThr, Cfg.dropTok] at h'
  · have h'' : σ₁.pool.val s' = some (Tree.ret y', p') := by
      simpa [Cfg.dropThr, Cfg.dropTok, hst] using h'
    exact hst (hC.valid.ret_id h'')

theorem SyncV.proof_switch (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hle : ∀ D z r, D₀ ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) → (z, r) ∈ Mid D →
      LeR M sem Sp D (d z) (d' z) r)
    (h : SyncV M sem E d d' Mid Sp t D₀ (Sound M sem E) False True (D, σ, q) (D', σ', q)) :
    PoolLe M sem E D σ σ' q ∧ ∀ q', StuckAt M sem E D σ q q' → StuckAt M sem E D σ' q q' := by
  obtain ⟨y, r, hmid, hsupy, hσt, hσt', htok, hfitτ, h₂⟩ := h.proof_gone
  obtain ⟨hD₀, hsub', hG', hSp⟩ : D₀ ⊆ D ∧ D' ⊆ D ∧ Sound M sem E (D', σ', q) ∧
      (t ∈ σ.pool.dom → StopOk sem Sp (σ.tok.val t)) := by
    cases h with
    | mk hC _ _ hj => exact ⟨hC.sub, hC.jr.proof_inv.2.2.2.2.1, hj, hC.stop⟩
  have hK₂ : Known E D (σ'.setThr t (d y) r) q := by
    cases h₂ with
    | mk hC _ _ _ => exact hC.known'
  have hz := hle D y r hD₀ hsupy hmid
  have ht₁ : (σ'.setThr t (d y) r).pool.val t = some (d y, r) := FMap.val_insert_self _ _ _
  have hback : (σ'.setThr t (d y) r).setThr t (d' y) r = σ' := by
    rw [Cfg.setThr_setThr, Cfg.setThr_self hσt']
  have hSp₂ : StopOk sem Sp ((σ'.setThr t (d y) r).tok.val t) := by
    have e : (σ'.setThr t (d y) r).tok.val t = σ.tok.val t := htok
    rw [e]
    exact hSp (FMap.mem_dom_of_eq_some hσt)
  have hG₂ : Sound M sem E (D, (σ'.setThr t (d y) r).setThr t (d' y) r, q) := by
    rw [hback]
    exact hG'.mono hsub'
  have hG₁ : Sound M sem E (D, σ'.setThr t (d y) r, q) :=
    hz.shows.sound_back hW hM hE hI hsem (Finset.Subset.refl _) hz.valid ht₁ hK₂ hfitτ hSp₂ hG₂
  refine ⟨?_, fun q' hs => ?_⟩
  · have h3 := hz.shows.poolLe hW hM hE hI hsem hz.valid'.sup (Finset.Subset.refl _) ht₁ hK₂
      hG₁ hSp₂
    rw [hback] at h3
    exact (h₂.proof_poolLe_gone hW hM).trans h3
  · have h2 := hz.shows.replace_stuck hW hM hE hI hsem hz.valid'.sup hz.stuck
      (Finset.Subset.refl _) ht₁ hK₂ hG₁ hG₂ hSp₂ q' (h₂.proof_stuck_gone hW hM hE hsem hs)
    rwa [hback] at h2

/-! ## The five clauses -/

theorem SyncC.proof_poolLeR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hle : ∀ D z r, D₀ ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) → (z, r) ∈ Mid D →
      LeR M sem Sp D (d z) (d' z) r)
    {σ₁ : Cfg 𝔸 S W Fml Z} {ρ₁ ρ₁' σ₂ : Cfg 𝔸 S W Fml Y} {g₁ : Part 𝔸 W Fml}
    (hC : SyncC M sem E d d' Mid Sp t D₀ D D σ σ' q σ₁ ρ₁ ρ₁' σ₂ g₁)
    (hG' : Sound M sem E (D, σ', q)) : PoolLeR M sem E D σ σ' q := by
  by_cases hret : ∃ s y p, σ₁.pool.val s = some (Tree.ret y, p)
  · have h := (SyncV.mk (J' := Sound M sem E) (b := False) (r := True) hC (fun h => h.elim)
      (iff_of_true trivial hret) hG').proof_switch hW hM hE hI hsem hle
    exact ⟨h.1, h.2⟩
  · have hU := proof_syncV_until (M := M) (sem := sem) (E := E) (d := d) (d' := d') (Mid := Mid)
      (Sp := Sp) (t := t) (D₀ := D₀) (J' := Sound M sem E) (b := False) hW hM
      (fun _ _ h ht => h.tr ht)
    have hR : SyncV M sem E d d' Mid Sp t D₀ (Sound M sem E) False False (D, σ, q) (D, σ', q) :=
      SyncV.mk hC (fun h => h.elim) (iff_of_false (fun h => h) hret) hG'
    have hsw : ∀ u v, SyncV M sem E d d' Mid Sp t D₀ (Sound M sem E) False True u v →
        v.1 ⊆ u.1 ∧ v.2.2 = u.2.2 ∧ Known E v.1 v.2.1 v.2.2 ∧
          PoolLe M sem E u.1 u.2.1 v.2.1 u.2.2 ∧
          ∀ q', StuckAt M sem E u.1 u.2.1 u.2.2 q' → StuckAt M sem E u.1 v.2.1 u.2.2 q' := by
      rintro _ _ hsw
      cases hsw with
      | mk hC₁ hb hr hj =>
        have h := (SyncV.mk hC₁ hb hr hj).proof_switch hW hM hE hI hsem hle
        exact ⟨hC₁.jr.proof_inv.2.2.2.2.1, rfl, hC₁.known', h.1, h.2⟩
    refine ⟨?_, fun q' hs => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := PoolLe.proof_of_until_sub hU
        (fun _ _ hR => ⟨hR.proof_q_eq, hR.proof_eq_of_empty⟩)
        (fun u v h => ⟨(hsw u v h).1, (hsw u v h).2.1, (hsw u v h).2.2.2.1⟩) hR
      exact ⟨h1, h2, h3, h4⟩
    · refine stuck_of_until (u := (D, σ, q)) (v := (D, σ', q)) hU
        (fun _ _ hR hd hne => ⟨hR.proof_q_eq, hR.proof_pool_ne hne, hR.proof_dead hW hM hE hsem hd⟩)
        (fun u v h q' hs => ?_) hR hs
      obtain ⟨hsub, hq, hK, -, hst⟩ := hsw u v h
      obtain ⟨D₁, σ₁, q₁⟩ := u
      obtain ⟨D₂, σ₂, q₂⟩ := v
      obtain rfl : q₂ = q₁ := hq
      exact StuckAt.proof_fewer hW hE hsem hK hsub (hst q' hs)

end Sync

end Pool

end SSA
