module

public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawForkJoinR.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkJoin.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolLawRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkJoinR.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fork-scheduling.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace Ve04d168e.SC.Pool.Proofs

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Z : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Z} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

theorem FJRel.dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FJRel M sem E t P Q κs c r p n u w) (hG : Sound M sem E u)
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
                exact Step.not_of_waits hwa hFσ ez hM.fj.th_down
                  (fun ℓ R e => by rw [← hM.fj.lk_eq]; exact e) hts hs hdB
              · have hsa : s ≠ a := fun e =>
                  FMap.not_mem_dom_iff.2 hM.fj.no_a (e ▸ hs.mem_pool)
                obtain ⟨⟨cs', ps'⟩, hcs⟩ :=
                  Option.ne_none_iff_exists'.1 ((σ.pool.hdom s).1 hs.mem_pool)
                have hτs : τ.pool.val s = some (cs', ps') := (hM.fj.thr s hst hsa).trans hcs
                obtain ⟨z'', hF'', hws⟩ := waits_of_dead_sound hG hd hτs
                obtain rfl : z'' = z' := hF''.prod.func hF'.prod
                obtain ⟨α', κ', rfl⟩ := hws.node
                exact Step.not_of_waits hws hFσ ez hM.fj.th_down
                  (fun ℓ R e => by rw [← hM.fj.lk_eq]; exact e) hcs hs hdB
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

theorem JFRel.dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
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
    ·
      have hpx : px ∈ sem Q := hM.fj.stop_mem hsa (by rw [hM.thr_a, Tree.ret_bind])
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
                exact Step.not_of_waits hwt hF' ez.symm hM.fj.th_up
                  (fun ℓ R e => by rw [hM.fj.lk_eq]; exact e) hta hs hdB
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
                  exact Step.not_of_waits hws hF' ez.symm hM.fj.th_up
                    (fun ℓ R e => by rw [hM.fj.lk_eq]; exact e) hcs hs hdB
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
theorem LeR.fork_join_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    LeR M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r))
      (Tree.bind c fun _ => r) p :=
  LeR.of_pools_valid hW hv hv' fun E _ D₁ q t T o _ _ _ hK hK' hV hV' =>
    PoolLeR.of_isim hW (fj_isim hc) (fun _ _ _ h => h.same)
      (fun _ _ _ h hGu _ _ hKv hne hd => FJRel.dead hW hE hsem h hGu hKv hne hd)
      (FJRel.start (M := M) (sem := sem) (E := E) (t := t) (P := P) (Q := Q) (κs := κs)
        (c := c) (r := r) (p := p) (T := T) (tk := tokOne t o) (out := FMap.empty)
        (rest := emp) (q := q) (Finset.Subset.refl D₁) hV') hK hK' hV.sound hV'.sound

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem LeR.join_fork_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    LeR M sem (fun _ => ∅) D (Tree.bind c fun _ => r)
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p :=
  LeR.of_pools_valid hW hv' hv fun E _ D₁ q t T o _ _ _ hK hK' hV hV' => by
    obtain ⟨D₂, τ, hD₂, e1, hR⟩ := jf_start (M := M) (P := P) (Q := Q) (κs := κs) hc hK hV
      hV'.sound
    exact ⟨PoolLe.of_sreach_le hW hE hsem hK hK' hD₂ (Relation.ReflTransGen.single e1)
        (PoolLe.of_isim (jf_isim hW) (fun _ _ _ h => h.same) hR),
      stuck_of_sreach_le hW hE hsem hK hK' hD₂ (Relation.ReflTransGen.single e1)
        (stuck_of_isim hW (jf_isim hW) (fun _ _ _ h => h.same.1)
          (fun _ _ _ h hGu _ _ hKv hne hd => JFRel.dead hW hE hsem h hGu hKv hne hd) hR
          (hK.mono hD₂) (Known.step hW hK' e1) (hV.sound.mono hD₂)
          (hV'.sound.reach (Sys.Reach.step e1)))⟩

end Ve04d168e.SC.Pool.Proofs

end SSA
