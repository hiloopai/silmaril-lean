module

public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawForkJoin.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkJoinR.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

section Tbl

variable {a t : 𝔸} {Q : Fml} {σ τ : Cfg 𝔸 S W Fml X}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJ.proof_th_of_ne (h : FJ a t Q σ τ) {b : 𝔸} (hb : b ≠ a) : τ.th.val b = σ.th.val b := by
  have e : τ.th = σ.th.insert a (Q, .running) := congrArg Tbl.th h.tbl
  rw [e, FMap.val_insert_of_ne _ hb]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJ.proof_lk_eq (h : FJ a t Q σ τ) : τ.lk = σ.lk := by
  have e := congrArg Tbl.lk h.tbl
  exact e

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJ.proof_th_down (h : FJ a t Q σ τ) (b : 𝔸) (Q₁ : Fml) (pq : Part 𝔸 W Fml)
    (e : σ.th.val b = some (Q₁, .stopped pq)) (Q' : Fml) :
    τ.th.val b ≠ some (Q', .running) := by
  intro e'
  by_cases hb : b = a
  · rw [hb, h.na] at e
    cases e
  · rw [h.proof_th_of_ne hb, e] at e'
    cases (Prod.mk.inj (Option.some.inj e')).2

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJ.proof_th_up (h : FJ a t Q σ τ) (b : 𝔸) (Q₁ : Fml) (pq : Part 𝔸 W Fml)
    (e : τ.th.val b = some (Q₁, .stopped pq)) (Q' : Fml) :
    σ.th.val b ≠ some (Q', .running) := by
  intro e'
  by_cases hb : b = a
  · rw [hb, h.th_a] at e
    cases (Prod.mk.inj (Option.some.inj e)).2
  · rw [← h.proof_th_of_ne hb, e] at e'
    cases (Prod.mk.inj (Option.some.inj e')).2

end Tbl

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Z : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Z} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

theorem FJStoppedRel.proof_dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FJStoppedRel M sem E t P Q κs c r p n u w) (hG : Sound M sem E u)
    (hK' : Known E w.1 w.2.1 w.2.2) (hne : u.2.1.pool.dom ≠ ∅) (hd : (sys M sem E).Dead u) :
    ∃ w', (sys M sem E).SReach w w' ∧ w'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead w' := by
  cases h with
  | @start D D' T tk out rest q hD hsafe =>
    obtain ⟨z, -, hw⟩ := waits_of_dead_sound hG hd (FMap.val_single_self _ _)
    rcases hw.kind with e | e | ⟨k, e⟩ <;> cases e
  | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe =>
    obtain ⟨z', hF', hwa⟩ := waits_of_dead_sound hG hd hM.thr_a
    obtain ⟨z, hFσ, ez, -, haz⟩ := hM.fits_down hF'
    rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
    · rw [Tree.bot_bind] at hwa
      obtain ⟨α, κ, e⟩ := hwa.node
      exact (Tree.bot_ne_node _ _ e).elim
    · rw [Tree.ret_bind] at hwa
      rcases hwa.kind with e | e | ⟨k, e⟩ <;> cases e
    · rw [Tree.bind_node] at hwa
      have hts : σ.pool.val t = some (Tree.node α fun b => (κ b).bind fun _ => r, ps) := by
        rw [hM.thr_s, Tree.bind_node]
      have hdead : (sys M sem E).Dead (D, σ, q) := by
        refine ⟨?_, ?_⟩
        · rintro ⟨s, p₁, hs⟩
          by_cases hst : s = t
          · rw [hst] at hs
            exact Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj (hs.symm.trans hts))).1
          · have hsa : s ≠ a := fun e => by
              rw [e, hM.fj.no_a] at hs
              cases hs
            exact hd.1 ⟨s, p₁, (hM.fj.thr s hst hsa).trans hs⟩
        · rintro u' (hs | ⟨acc, hm⟩)
          · cases hs with
            | @mk _ _ σ₁ _ s B N z₁ hF₁ hs hdis =>
              obtain rfl : z₁ = z := hF₁.prod.func hFσ.prod
              have hdB : Disjoint B D := hdis.mono_right Finset.subset_union_left
              by_cases hst : s = t
              · rw [hst] at hs
                exact Step.not_of_waits hwa hFσ ez hM.fj.proof_th_down
                  (fun ℓ R e => by rw [← hM.fj.proof_lk_eq]; exact e) hts hs hdB
              · have hsa : s ≠ a := fun e =>
                  FMap.not_mem_dom_iff.2 hM.fj.no_a (e ▸ hs.mem_pool)
                obtain ⟨⟨cs', ps'⟩, hcs⟩ :=
                  Option.ne_none_iff_exists'.1 ((σ.pool.hdom s).1 hs.mem_pool)
                have hτs : τ.pool.val s = some (cs', ps') := (hM.fj.thr s hst hsa).trans hcs
                obtain ⟨z'', hF'', hws⟩ := waits_of_dead_sound hG hd hτs
                obtain rfl : z'' = z' := hF''.prod.func hF'.prod
                obtain ⟨α', κ', rfl⟩ := hws.node
                exact Step.not_of_waits hws hFσ ez hM.fj.proof_th_down
                  (fun ℓ R e => by rw [← hM.fj.proof_lk_eq]; exact e) hcs hs hdB
          · cases hm with
            | @mk _ _ σ₁ _ q' B N l z₁ hF₁ hmE hmv hfit' hdis =>
              obtain rfl : z₁ = z := hF₁.prod.func hFσ.prod
              have haB : a ∉ B := fun h' =>
                Finset.disjoint_left.1 hdis h' (Finset.mem_union_left _ haD)
              have hmade : a ∉ l.made := fun h' => haB (hK'.env.fresh _ _ _ _ _ _ hmE h')
              obtain ⟨τ₁, hmvτ, hM'⟩ := hM.move_up hF' hmv hmade
              obtain ⟨z₂, hF₂⟩ := hfit'
              obtain ⟨z₂', hF₂', -⟩ := hM'.fits_up hF₂ (hmv.no_run hFσ hF₂.prod haz hmade)
              exact hd.2 _ (Or.inr ⟨acc, EMove.mk hF' hmE hmvτ ⟨z₂', hF₂'⟩ (by
                rw [← ez]
                exact hdis)⟩)
      exact ⟨_, Relation.ReflTransGen.refl,
        fun e => absurd (FMap.mem_dom_of_eq_some hM.thr_s) (by rw [e]; simp),
        dead_names hW hE hsem hK' hdead⟩
  | @ahead n u w a pp pp' px ps hj hj' hA hst₀ =>
    cases hA with
    | @mid D D' σ τ q hD haD hA' =>
      obtain ⟨z, -, hw⟩ := waits_of_dead_sound hG hd hA'.1
      cases hw with
      | act hc _ _ => cases Tree.node_act_inj hc
      | join hc hrun =>
        cases Tree.node_act_inj hc
        cases (Prod.mk.inj (Option.some.inj (hrun.symm.trans (hst₀ rfl)))).2
      | acquire hc _ => cases Tree.node_act_inj hc
    | done h1 h2 =>
      obtain ⟨D, σ, q⟩ := u
      obtain ⟨D', σ', q'⟩ := w
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (σ', q') = (σ, q) from h2)
      exact ⟨_, Relation.ReflTransGen.refl, hne, dead_names hW hE hsem hK' hd⟩

theorem JFRel.proof_dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : JFRel M sem E t Q κs Z r n u w) (hG : Sound M sem E u)
    (hK' : Known E w.1 w.2.1 w.2.2) (hne : u.2.1.pool.dom ≠ ∅) (hd : (sys M sem E).Dead u) :
    ∃ w', (sys M sem E).SReach w w' ∧ w'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead w' := by
  cases h with
  | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe hsa hK hfit =>
    obtain ⟨z, hFσ, hwt⟩ := waits_of_dead_sound hG hd hM.thr_s
    obtain ⟨z', hF'⟩ := hfit
    obtain ⟨z₀, hF₀, ez, -, -⟩ := hM.fits_down hF'
    obtain rfl : z = z₀ := hFσ.prod.func hF₀.prod
    rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
    · rw [Tree.bot_bind] at hwt
      obtain ⟨α, κ, e⟩ := hwt.node
      exact (Tree.bot_ne_node _ _ e).elim
    · -- the body has returned: the child stops and the parent joins it
      have hpx : px ∈ sem Q := hsa.unfold.stop κs (by rw [Tree.ret_bind])
      obtain ⟨v₁, D'', h1, h2, -⟩ := hM.finish (M := M) (E := E) (q := q) hF' hpx D'
      have hr : (sys M sem E).SReach (D', τ, q) (D'', σ, q) :=
        Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)
      exact ⟨_, hr, hne, dead_names hW hE hsem (Known.reach hW hr.reach hK') hd⟩
    · rw [Tree.bind_node] at hwt
      have hta : τ.pool.val a =
          some (Tree.node α fun b => (κ b).bind fun _ => stopN κs, px) := by
        rw [hM.thr_a, Tree.bind_node]
      have hdead : (sys M sem E).Dead (D, τ, q) := by
        refine ⟨?_, ?_⟩
        · rintro ⟨s, p₁, hs⟩
          by_cases hsa' : s = a
          · rw [hsa'] at hs
            exact Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj (hs.symm.trans hta))).1
          · by_cases hst : s = t
            · rw [hst] at hs
              exact Tree.bot_ne_node _ _
                (Prod.mk.inj (Option.some.inj (hs.symm.trans hM.thr_t))).1
            · exact hd.1 ⟨s, p₁, (hM.fj.thr s hst hsa').symm.trans hs⟩
        · rintro u' (hs | ⟨acc, hm⟩)
          · cases hs with
            | @mk _ _ τ₁ _ s B N z₁ hF₁ hs hdis =>
              obtain rfl : z₁ = z' := hF₁.prod.func hF'.prod
              have hdB : Disjoint B D := hdis.mono_right Finset.subset_union_left
              by_cases hsa' : s = a
              · rw [hsa'] at hs
                exact Step.not_of_waits hwt hF' ez.symm hM.fj.proof_th_up
                  (fun ℓ R e => by rw [hM.fj.proof_lk_eq]; exact e) hta hs hdB
              · by_cases hst : s = t
                · rw [hst] at hs
                  exact Step.not_join hs hM.thr_t (not_stopped_of_running hM.fj.th_a)
                · obtain ⟨⟨cs', ps'⟩, hcs⟩ :=
                    Option.ne_none_iff_exists'.1 ((τ.pool.hdom s).1 hs.mem_pool)
                  have hσs : σ.pool.val s = some (cs', ps') :=
                    (hM.fj.thr s hst hsa').symm.trans hcs
                  obtain ⟨z'', hF'', hws⟩ := waits_of_dead_sound hG hd hσs
                  obtain rfl : z = z'' := hFσ.prod.func hF''.prod
                  obtain ⟨α', κ', rfl⟩ := hws.node
                  exact Step.not_of_waits hws hF' ez.symm hM.fj.proof_th_up
                    (fun ℓ R e => by rw [hM.fj.proof_lk_eq]; exact e) hcs hs hdB
          · cases hm with
            | @mk _ _ τ₁ _ q' B N l z₁ hF₁ hmE hmv hfit' hdis =>
              obtain rfl : z₁ = z' := hF₁.prod.func hF'.prod
              obtain ⟨σ₁, hmvσ, hM'⟩ := hM.move_down hF' hmv
              obtain ⟨z₂', hF₂'⟩ := hfit'
              obtain ⟨z₂, hF₂, -⟩ := hM'.fits_down hF₂'
              exact hd.2 _ (Or.inr ⟨acc, EMove.mk hFσ hmE hmvσ ⟨z₂, hF₂⟩ (by
                rw [ez]
                exact hdis)⟩)
      exact ⟨_, Relation.ReflTransGen.refl,
        fun e => absurd (FMap.mem_dom_of_eq_some hM.thr_t) (by rw [e]; simp),
        dead_names hW hE hsem hK' hdead⟩
  | done h1 h2 =>
    obtain ⟨D, σ, q⟩ := u
    obtain ⟨D', σ', q'⟩ := w
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (σ', q') = (σ, q) from h2)
    exact ⟨_, Relation.ReflTransGen.refl, hne, dead_names hW hE hsem hK' hd⟩

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem LeR.proof_fork_join (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    LeR M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r))
      (Tree.bind c fun _ => r) p :=
  LeR.of_leS_pools hW (fun _ _ _ => subset_rfl) (LeSRev.fork_join hc hs hs')
    fun E _ D₁ q t T o hD _ _ hK hK' hG hG' =>
      stuck_of_isim hW (fj_stopped_isim hc) (fun _ _ _ h => h.same.1)
        (fun _ _ _ h hGu _ _ hKv hne hd => h.proof_dead hW hE hsem hGu hKv hne hd)
        (FJStoppedRel.start (M := M) (sem := sem) (E := E) (t := t) (P := P) (Q := Q) (κs := κs)
          (c := c) (r := r) (p := p) (T := T) (tk := tokOne t o) (out := FMap.empty)
          (rest := emp) (q := q) (Finset.Subset.refl D₁)
          (hs'.weaken hD (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))) hK hK' hG hG'

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem LeR.proof_join_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    LeR M sem (fun _ => ∅) D (Tree.bind c fun _ => r)
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p :=
  LeR.of_leS_pools hW (fun _ _ _ => subset_rfl) (LeSRev.join_fork hW hE hsem hc hs hs')
    fun E _ D₁ q t T o hD _ _ hK hK' hG hG' => by
      obtain ⟨z, hFz⟩ := hG'.here.fits
      obtain ⟨hP, pc, pp, hpc, hsplit, hch⟩ := hs.unfold.fork P Q _ rfl
      obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
        (D₁ ∪ supp z.1 ∪ T.th.dom ∪ z.2.1.dom ∪ z.2.2.2.dom ∪ {t})
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at ha
      obtain ⟨⟨⟨⟨⟨haD, haz1⟩, haT⟩, hah⟩, har⟩, hat⟩ := ha
      have hTa : T.th.val a = none := FMap.not_mem_dom_iff.1 haT
      have ht₀ : (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p o :
          Cfg 𝔸 S W Fml X).pool.val t =
            some (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r), p) :=
        FMap.val_single_self _ _
      obtain ⟨e₀, -, hpe⟩ :=
        hFz.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht₀))
      rw [Cfg.part_thr_of ht₀] at hpe
      have hpa : a ∉ pp.2.1.dom := FMap.not_mem_dom_iff.2
        (hdl_none_of_sub (Sub.trans ⟨pc, hsplit⟩ (Sub.of_join_left hpe))
          (FMap.not_mem_dom_iff.1 hah))
      have hpp' := join_hdl_of_not_mem Q hpa
      have step1 := Step.fork (M := M) (sem := sem) (g := E.part q) ht₀ hP hpc hsplit
        (show a ∉ (FMap.single t _).dom from FMap.not_mem_dom_iff.2 (by simp [hat]))
        (show a ∉ (FMap.empty : FMap 𝔸 (X × Part 𝔸 W Fml)).dom by simp)
        (TAct.fork a Q hTa hpp') hFz.prod har
      have e1 := EStep.mk (D := D₁) hFz step1
        (Finset.disjoint_singleton_left.2 fun h => (Finset.mem_union.1 h).elim haD haz1)
      have hD₂ : D₁ ⊆ D₁ ∪ {a} ∪ supp z.1 :=
        Finset.subset_union_left.trans Finset.subset_union_left
      have haD₂ : a ∈ D₁ ∪ {a} ∪ supp z.1 :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self a))
      refine stuck_of_sreach_le hW hE hsem hK hK' hD₂ (Relation.ReflTransGen.single e1) ?_
      exact stuck_of_isim hW (jf_isim hW) (fun _ _ _ h => h.same.1)
        (fun _ _ _ h hGu _ _ hKv hne hd => h.proof_dead hW hE hsem hGu hKv hne hd)
        (JFRel.mid (Finset.Subset.refl _) haD₂
          (FJMid.start hat hTa (tokOne_val_of_ne hat o) rfl hsplit hpp') hc
          (hs'.weaken (hD.trans hD₂) (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
          ((hch a fun h => haD (hD h)).1.weaken (Finset.insert_subset haD₂ (hD.trans hD₂))
            (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
          (hK.mono hD₂) (step1.fits ⟨z, hFz⟩))
        (hK.mono hD₂) (Known.step hW hK' e1) (hG.mono hD₂) (hG'.reach (Sys.Reach.step e1))

end Pool

end SSA
