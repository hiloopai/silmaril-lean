module

public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolSeq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRSeq.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
theorem proof_fits_reach {E : Env 𝔸 W Fml Y} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hr : (sys M sem E).Reach u u') (hF : Fits sem u.2.1 (E.part u.2.2)) :
    Fits sem u'.2.1 (E.part u'.2.2) := by
  induction hr with
  | refl => exact hF
  | tail _ ht ih =>
    rcases ht with hs | ⟨b, hm⟩
    · have hs' : EStep M sem E.part _ _ := hs
      cases hs' with
      | mk hFz hst _ => exact hst.fits ⟨_, hFz⟩
    · have hm' : EMove sem E.part (fun q B N l q' => E.move q B N l b q') _ _ := hm
      cases hm' with
      | mk _ _ _ hfit _ => exact hfit

section Resume

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {F : E.Q → Prop}
  {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_dead_resume_iff :
    (sys M sem (E.resume M sem d F)).Dead v ↔
      ((W3r M sem E d).apart fun v => F v.2.2.2.2).Dead v :=
  Iff.of_eq (congrArg (fun U : Sys _ => U.Dead v) (sys_resume E d F))

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
theorem FRelOf.proof_brel {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (h : FRelOf sem E I d u v) :
    BRel sem E d v (v.1, u.2.1, u.2.2) := by
  obtain ⟨ρ₁, hP, hJ, -, -, -, hids⟩ := h
  have ho : v.2.1.out.dom = ∅ := Finset.eq_empty_of_forall_notMem fun a ha => by
    obtain ⟨y, hy⟩ := FMap.mem_dom_iff.1 ha
    obtain ⟨y', -, hx, -⟩ := hP.out.left hy
    exact hx
  refine ⟨v.2.1, ρ₁, ?_, hP, hJ, hids⟩
  rw [ho]
  exact Unret.refl _

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
theorem BRel.proof_frel {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hB : BRel sem E d v u) (ho : v.2.1.out.dom = ∅)
    (hI : I (v.1, u.2.1, u.2.2)) : FRelOf sem E I d (v.1, u.2.1, u.2.2) v := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨τ₁, ρ₁, hU, hP, hJ, hids⟩ := hB
  have hU' : Unret ∅ σ₁ τ₁ := ho ▸ hU
  obtain rfl := hU'.eq_of_empty
  cases hJ with
  | mk hsp hside hfit hsub hids₂ =>
    exact ⟨ρ₁, hP, JRel.mk hsp hside hfit (Finset.Subset.refl _) hids₂, Finset.Subset.refl _,
      fun _ _ => Finset.subset_union_left, hI, hids⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
theorem BRel.proof_names {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hB : BRel sem E d v u) :
    u.1 ⊆ v.1 := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨τ₁, ρ₁, -, -, hJ, -⟩ := hB
  cases hJ with
  | mk _ _ _ hsub _ => exact hsub

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
theorem BRel.proof_pool_sub {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hB : BRel sem E d v u) :
    v.2.1.pool.dom ⊆ u.2.1.pool.dom ∧ v.2.2.1.pool.dom ⊆ u.2.1.pool.dom := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨τ₁, ρ₁, hU, hP, hJ, -⟩ := hB
  cases hJ with
  | mk hsp _ _ _ _ =>
    refine ⟨fun a ha => hsp.pool_sub_left ?_, hsp.pool_sub_right⟩
    rw [hP.pool.dom_eq, hU.pool_dom]
    exact Finset.mem_union_left _ ha

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
theorem BRel.proof_pool_cases {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hB : BRel sem E d v u) {a : 𝔸}
    (ha : a ∈ u.2.1.pool.dom) :
    a ∈ v.2.1.pool.dom ∪ v.2.1.out.dom ∨ a ∈ v.2.2.1.pool.dom := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨τ₁, ρ₁, hU, hP, hJ, -⟩ := hB
  cases hJ with
  | mk hsp _ _ _ _ =>
    rcases hsp.pool.mem_dom.1 ha with h | h
    · rw [hP.pool.dom_eq, hU.pool_dom] at h
      exact Or.inl h
    · exact Or.inr h

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_brel_take {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml Z} {σ₂ : Cfg 𝔸 S W Fml Y}
    {g₁ : Part 𝔸 W Fml} {q : E.Q} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hB : BRel sem E d (D₁, σ₁, (σ₂, g₁, q)) u) (hfit : Fits sem σ₁ g₁) {s : 𝔸} {y : Z}
    {r : Part 𝔸 W Fml} (ho : σ₁.out.val s = some (y, r)) :
    ∃ v', (W3r M sem E d).b (D₁, σ₁, (σ₂, g₁, q)) v' := by
  obtain ⟨D, σ, q₀⟩ := u
  obtain ⟨τ₁, ρ₁, hU, hP, hJ, -⟩ := hB
  cases hJ with
  | mk hsp hside hF hsub hids₂ =>
    obtain ⟨z, hFz⟩ := hfit
    obtain ⟨z₀, hF₀⟩ := hF
    -- the thread of the result is a thread of the pool that goes on, and none of the pool beside `E`
    obtain ⟨x, p, -, -, hτ, -⟩ := hU.pend s (FMap.mem_dom_of_eq_some ho)
    obtain ⟨c', hρs, -⟩ := hP.thr hτ
    have hs₂ : σ₂.pool.val s = none := hsp.pool.right_none hρs
    have hs₂' : s ∉ σ₂.out.dom := fun hm => Finset.disjoint_left.1 hF₀.out
      (FMap.mem_dom_of_eq_some (hsp.pool.left hρs)) (hsp.out_sub_right hm)
    have hk₂ : σ₂.tok.val s = none :=
      hsp.tokR s (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hρs))
    obtain ⟨p', g₁', hp', hj⟩ := Cfg.cont_exists hFz.prod ho
    have hp'' : Join r (optTok W s (σ₁.tok.val s)) p' := hp'
    have hside' := Cfg.bigJoin_resume (c := d y) hside (FMap.not_mem_dom_iff.2 hs₂) hk₂ hp'' hj
    have hm : Move sem σ₁ g₁ (.cont s y r (σ₁.tok.val s)) ((σ₁.dropOut s).dropTok s) g₁' :=
      Move.cont ho hp' hj
    have hfit₂ : Fits sem ((σ₁.dropOut s).dropTok s) g₁' :=
      ⟨z, Cfg.bigJoin_cont hFz.prod ho hp' hj, hFz.agree, hFz.good,
        hFz.out.mono_right (by
          show (σ₁.out.erase s).dom ⊆ σ₁.out.dom
          rw [FMap.dom_erase]
          exact Finset.erase_subset _ _)⟩
    exact ⟨(D₁ ∪ ∅ ∪ supp z.1, (σ₁.dropOut s).dropTok s,
        ((σ₂.setThr s (d y) r).putTok s (σ₁.tok.val s), g₁', q)),
      EMove.mk (part := fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => x.2.1)
        (q := (σ₂, g₁, q)) hFz (RsThr.resume (FMap.not_mem_dom_iff.2 hs₂) hs₂' hside') hm hfit₂
        (Finset.disjoint_empty_left _)⟩

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_brel_dead_out {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml Z} {σ₂ : Cfg 𝔸 S W Fml Y}
    {g₁ : Part 𝔸 W Fml} {q : E.Q} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hB : BRel sem E d (D₁, σ₁, (σ₂, g₁, q)) u) (hfit : Fits sem σ₁ g₁)
    (hd : (W3r M sem E d).joined.Dead (D₁, σ₁, (σ₂, g₁, q))) : σ₁.out.dom = ∅ :=
  Finset.eq_empty_of_forall_notMem fun s hs => by
    obtain ⟨⟨y, r⟩, ho⟩ := FMap.mem_dom_iff.1 hs
    obtain ⟨v', hv'⟩ := proof_brel_take (M := M) hB hfit ho
    exact hd.2 v' (Or.inl (Or.inr hv'))

end Resume

section Core

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {D : Finset 𝔸} {σ₁ σ₁' : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
  {u u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

theorem proof_seq_stuck (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hle : PoolLe M sem (E.resume M sem d fun _ => False) D σ₁ σ₁' x)
    (hst : ∀ x', StuckAt M sem (E.resume M sem d fun _ => False) D σ₁ x x' →
      StuckAt M sem (E.resume M sem d fun _ => False) D σ₁' x x')
    (hR : FRelOf sem E (Sound M sem E) d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    (hfit : Fits sem σ₁' x.2.1)
    (hK₁ : Known (E.resume M sem d fun _ => False) D σ₁' x)
    (hK₂ : Known E u₂.1 u₂.2.1 u₂.2.2) (hG₂ : Sound M sem E u₂) {q' : E.Q}
    (h : StuckAt M sem E u.1 u.2.1 u.2.2 q') : StuckAt M sem E u₂.1 u₂.2.1 u₂.2.2 q' := by
  obtain ⟨D', σ', hr, hne, hdead⟩ := h
  -- the dead state, as a state of `σ₁` beside the environment that goes on
  obtain ⟨⟨D₁, σ₁₁, x'⟩, hr₁, hF'⟩ := (resume_split_sound hW).reach hR hr
  have hB' : BRel sem E d (D₁, σ₁₁, x') (D₁, σ', q') := hF'.proof_brel
  have hD' : D' ⊆ D₁ := by
    obtain ⟨_, -, -, h, -⟩ := hF'
    exact h
  have hdead' : (sys M sem E).Dead (D₁, σ', q') :=
    (fewer_sim (M := M) (sem := sem) (E := E)).dead (u := (D₁, σ', q')) (v := (D', σ', q'))
      ⟨hD', rfl⟩ hdead
  -- the threads at `ret` return and their results go on, until none can
  obtain ⟨⟨D₁', σ₁₂, x''⟩, hr₁', hB'', hdead''⟩ := (resume_merge hW hM).dead hB' hdead'
  have hr₁'' : (W3r M sem E d).joined.Reach (D, σ₁, x) (D₁', σ₁₂, x'') :=
    hr₁.trans hr₁'.reach
  obtain ⟨hdeadA, hbot₂⟩ := (Sys3.dead_apart_iff (F := fun _ => False)).1 hdead''
  have hq : q' = x''.2.2 := hB''.q_eq
  -- the pool `σ₁'` comes to a dead state at the same state of the environment that goes on
  have key : ∃ D₂ σ₁₃, (sys M sem (E.resume M sem d fun _ => False)).Reach (D, σ₁', x)
        (D₂, σ₁₃, x'') ∧
      (sys M sem (E.resume M sem d fun _ => False)).Dead (D₂, σ₁₃, x'') ∧
      (σ₁₃.pool.dom ≠ ∅ ∨ (σ₁₃ = σ₁₂ ∧ σ₁₂.pool.dom = ∅)) := by
    by_cases he : σ₁₂.pool.dom = ∅
    · obtain ⟨-, D₂, hr₂⟩ := hle.ends _ _ ⟨he, D₁', reach_resume_iff.2 hr₁''⟩
      exact ⟨D₂, σ₁₂, hr₂, dead_names hW hE hsem (Known.reach hW hr₂ hK₁)
        (proof_dead_resume_iff.2 hdeadA), Or.inr ⟨rfl, he⟩⟩
    · obtain ⟨D₂, σ₁₃, hr₂, hne₂, hd₂⟩ :=
        hst x'' ⟨D₁', σ₁₂, reach_resume_iff.2 hr₁'', he, proof_dead_resume_iff.2 hdeadA⟩
      exact ⟨D₂, σ₁₃, hr₂, hd₂, Or.inl hne₂⟩
  obtain ⟨D₂, σ₁₃, hr₂, hd₂, hcase⟩ := key
  have hdJ : (W3r M sem E d).joined.Dead (D₂, σ₁₃, x'') :=
    (Sys3.dead_apart_iff (F := fun _ => False)).2 ⟨proof_dead_resume_iff.1 hd₂, hbot₂⟩
  -- it is a state of the pool that goes on after `σ₁'`
  obtain ⟨⟨D₃, σ'', q''⟩, hr₃, hB₃⟩ := (resume_merge hW hM).reach hB (reach_resume_iff.1 hr₂)
  have hfit₂ : Fits sem σ₁₃ x''.2.1 :=
    proof_fits_reach (E := E.resume M sem d fun _ => False) (u := (D, σ₁', x)) (u' := (D₂, σ₁₃, x''))
      hr₂ hfit
  obtain ⟨σ₂, g₂, q₂⟩ := x''
  have ho : σ₁₃.out.dom = ∅ := proof_brel_dead_out hB₃ hfit₂ hdJ
  obtain rfl : q'' = q₂ := hB₃.q_eq
  obtain rfl : q' = q'' := hq
  have hG₃ : Sound M sem E (D₃, σ'', q') := hG₂.reach hr₃
  have hK₃ : Known E D₃ σ'' q' := Known.reach hW hr₃ hK₂
  have hFR : FRelOf sem E (Sound M sem E) d (D₂, σ'', q') (D₂, σ₁₃, (σ₂, g₂, q')) :=
    hB₃.proof_frel ho (hG₃.mono hB₃.proof_names)
  have hd₃ : (sys M sem E).Dead (D₂, σ'', q') := (resume_split_sound hW).dead_zero hFR hdJ
  refine ⟨D₃, σ'', hr₃, ?_, dead_names hW hE hsem hK₃ hd₃⟩
  rcases hcase with hne₂ | ⟨rfl, he⟩
  · exact fun he => hne₂ (Finset.subset_empty.1 (he ▸ hB₃.proof_pool_sub.1))
  · -- the pool of `σ₁` has ended: a thread of the pool beside `E` is left
    intro he₃
    refine hne (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
    rcases hB''.proof_pool_cases ha with h | h
    · rw [he, ho, Finset.union_empty] at h
      exact Finset.notMem_empty a h
    · exact Finset.notMem_empty a (he₃ ▸ hB₃.proof_pool_sub.2 h)

end Core

section Left

variable {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R Z}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}

theorem ShowsLe.proof_bind_left_stuck (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (h : ShowsLe M sem D c c' p)
    (hst : ShowsStuckS M sem (fun _ => ∅) D c c' p) (hc' : Supports (↑D : Set 𝔸) c')
    (hsup : Supports (↑D : Set 𝔸) (Tree.bind c d)) (hsup' : Supports (↑D : Set 𝔸) (Tree.bind c' d))
    {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸} {q : E.Q} {t : 𝔸}
    {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q))
    (hG : Sound M sem E (D₁, Cfg.one T t (Tree.bind c d) p o, q))
    (hG' : Sound M sem E (D₁, Cfg.one T t (Tree.bind c' d) p o, q)) {q' : E.Q}
    (hs : StuckAt M sem E D₁ (Cfg.one T t (Tree.bind c d) p o) q q') :
    StuckAt M sem E D₁ (Cfg.one T t (Tree.bind c' d) p o) q q' := by
  obtain ⟨g₁, hside, hfit₁, hFR, hBR⟩ := seq_start_via_sound (D := D₁) (d := d) (c := c) hK.id hF
  -- the names of the state of the environment that goes on are known
  have hK₁ : Known E D₁ (Cfg.one T t (Tree.bind c d) p o) q :=
    hK.known (hsup.mono (Finset.coe_subset.2 hD))
  have hσ₂ : Supports (↑D₁ : Set 𝔸)
      ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil) :=
    Cfg.supports_withTbl (Cfg.supports_dropTok
      (Cfg.supports_dropThr hK₁.pool (Finset.mem_coe.2 hK.id)) (Finset.mem_coe.2 hK.id))
      Tbl.supports_nil
  have hg₁ : Supports (↑D₁ : Set 𝔸) g₁ := Cfg.supports_prod hσ₂
    (supports_iff_supp.2 (hK.env.supp_part (Finset.Subset.refl _) hK.state)) hside
  have hStart : Start (E.resume M sem d fun _ => False) D₁ T t p o
      ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil, g₁, q) :=
    ⟨hK.env.resume hW hM hE hI hsem hd (hsd.trans hD) fun _ _ _ h => h, hK.id, hK.tbl, hK.part,
      hK.tok, supports_pair hσ₂ (supports_pair hg₁ hK.state)⟩
  exact proof_seq_stuck hW hM hE hsem
    (showsLe_iff.1 h (E.resume M sem d fun _ => False) D₁ _ t T o hD hStart hfit₁)
    (hst (E.resume M sem d fun _ => False) D₁ _ t T o hD hStart (stopOk_empty o) hfit₁)
    (hFR (Sound M sem E) hG) (hBR c') (fits_one_iff.1 hfit₁)
    (hStart.known (hc'.mono (Finset.coe_subset.2 hD)))
    (hK.known (hsup'.mono (Finset.coe_subset.2 hD))) hG' hs

theorem LeRet.proof_bind_left (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (h : LeRet M sem D c c' p)
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D (Tree.bind c d) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D (Tree.bind c' d) p) :
    LeR M sem Sp D (Tree.bind c d) (Tree.bind c' d) p :=
  ⟨hv, hv', showsLeS_iff.2 fun _ _ _ _ _ _ _ hD hK hSp hF =>
    ShowsLe.bind_left_poolLe hW hM hE hI hsem hd hsd h.shows hv.sup hv'.sup hD hK hF
      (hv.valid hW hD hK hSp hF).sound,
    fun _ _ _ _ _ _ _ hD hK hSp hF _ hs =>
      ShowsLe.proof_bind_left_stuck hW hM hE hI hsem hd hsd h.shows h.stuck h.valid'.sup hv.sup hv'.sup
        hD hK hF (hv.valid hW hD hK hSp hF).sound
        (hv'.valid hW hD hK hSp (fits_one_iff.1 hF)).sound hs⟩

end Left

end Pool

end SSA
