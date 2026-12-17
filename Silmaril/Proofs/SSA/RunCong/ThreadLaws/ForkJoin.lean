module

public import Silmaril.Proofs.SSA.RunCong.ThreadLaws.Common
public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawForkJoinR.Thms

/-!
Adaptation of Krishnaswami’s PoolLawForkJoin and PoolLawForkJoinR.
The sequential pool remains valid as it follows the child.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 9,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. New Silmaril proofs, 17 December 2026.
-/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

private inductive FJRun (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (t : 𝔸)
    (P Q : Fml)
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    {Z : Type u} (c : Tree (thrSigF 𝔸 Fml S).R Z) (r : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- before the `fork` -/
  | start {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q} : D' ⊆ D →
      Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t
        (D', ⟨T, FMap.single t (Tree.bind c fun _ => r, p), tk, out, rest⟩, q) →
      FJRun M sem E t P Q κs c r p 3
        (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r), p), tk, out, rest⟩, q)
        (D', ⟨T, FMap.single t (Tree.bind c fun _ => r, p), tk, out, rest⟩, q)
  /-- in the middle of the body -/
  | mid {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' px ps : Part 𝔸 W Fml} {x : Tree (thrSigF 𝔸 Fml S).R Z} : D' ⊆ D → a ∈ D →
      FJMid a t Q κs r pp pp' x px ps σ τ → Tree.ChildStops x →
      Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t (D', σ, q) →
      FJRun M sem E t P Q κs c r p 2 (D, τ, q) (D', σ, q)
  /-- the child has stopped -/
  | ahead {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {a : 𝔸}
      {pp pp' px ps : Part 𝔸 W Fml} : Join pp (hdl W a Q) pp' → Join pp px ps →
      AheadRelD16 sem E t a Q px (joinN a r) r pp' ps n u w →
      (n = 1 → u.2.1.th.val a = some (Q, .stopped px)) → FJRun M sem E t P Q κs c r p n u w

variable {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Z : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Z} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

private theorem fj_run_isim (hc : Tree.ChildStops c) :
    (sys M sem E).ISim (sys M sem E) (FJRun M sem E t P Q κs c r p) where
  step n u w u' hR hstep := by
    cases hR with
    | @start D D' T tk out rest q hD hsafe =>
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain rfl : s = t := one_thr_eq hs.mem_pool
        obtain ⟨pc, pp, pp', z₀, b, T', rfl, rfl, hP, hpc, hjc, hbp, hbo, hact, hz₀, hbz, rfl⟩ :=
          hs.fork_inv (FMap.val_single_self _ _)
        obtain ⟨hbT, hjb, rfl⟩ := hact.fork_inv
        obtain rfl := hz₀.func hF.prod
        have hbt : b ≠ s := fun e => hbp (by
          rw [e]
          exact FMap.mem_dom_of_eq_some (FMap.val_single_self _ _))
        have htk : tk.val b = none := by
          cases htk : tk.val b with
          | none => rfl
          | some Q' =>
            obtain ⟨r₁, -, hr₁⟩ := hF.prod.take
              (Cfg.tok_mem_slots.2 (FMap.mem_dom_of_eq_some htk))
            rw [Cfg.part_tok_of htk] at hr₁
            exact (hbz (FMap.mem_dom_of_eq_some (runTok_sub ⟨r₁, join_comm hr₁⟩))).elim
        exact Or.inr ⟨2, by decide, FJRun.mid
          (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self b)))
          (FJMid.start hbt hbT htk (FMap.not_mem_dom_iff.1 hbo) hjc hjb) hc hsafe⟩
    | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe =>
      cases hstep with
      | @mk _ _ τ₁ _ s B N z' hF hs hd =>
        have haB : a ∉ B := fun h' =>
          Finset.disjoint_left.1 hd h' (Finset.mem_union_left _ haD)
        have hsub : ∀ {z : Part 𝔸 W Fml}, z.1 = z'.1 →
            D' ∪ N ∪ supp z.1 ⊆ D ∪ N ∪ supp z'.1 := fun ez => by
          rw [ez]
          exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)
        have hdis : ∀ {z : Part 𝔸 W Fml}, z.1 = z'.1 → Disjoint B (D' ∪ supp z.1) := fun ez => by
          rw [ez]
          exact hd.mono_right (Finset.union_subset_union_left hD)
        have haD' : a ∈ D ∪ N ∪ supp z'.1 :=
          Finset.mem_union_left _ (Finset.mem_union_left _ haD)
        by_cases hsa : s = a
        · rw [hsa] at hs
          rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
          · obtain ⟨-, α, κ, -, -, -, -, hxe, -⟩ := hM.step_child hx
              (fun v => Tree.bot_ne_ret v) (fun κ => Tree.bot_ne_node _ κ) hF hs haB
            exact (Tree.bot_ne_node _ _ hxe).elim
          · have hta : τ.pool.val a = some (stopN κs, px) := by rw [hM.thr_a, Tree.ret_bind]
            obtain ⟨rfl, rfl, hpx, rfl⟩ := hs.stop_inv hta hM.fj.th_a hM.fj.tok_a
            exact Or.inr ⟨1, by decide, FJRun.ahead hM.hd (join_comm hM.split)
              (AheadRelD16.mid (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
                haD' ⟨(FMap.val_erase_of_ne _ hM.ne.symm).trans hM.thr_t,
                  fun hm => absurd hm (by
                    show a ∉ (τ.pool.erase a).dom
                    rw [FMap.dom_erase]
                    exact Finset.notMem_erase _ _),
                  .stopped hpx (FMap.val_insert_self _ _ _), (hM.stop_join_eq rfl).symm⟩)
              fun _ => FMap.val_insert_self _ _ _⟩
          · have hnr : ∀ v, Tree.node α κ ≠ Tree.ret v := fun v e =>
              Tree.ret_ne_node _ _ _ e.symm
            by_cases hns : ∀ κ', Tree.node α κ ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ'
            · obtain ⟨σ', α', κ', b, px', ps', z, hxe, hFσ, ez, hstepσ, hM'⟩ :=
                hM.step_child hx hnr hns hF hs haB
              have hx' : Tree.ChildStops (κ' b) := (hxe ▸ hx).sub b
              have hsafe' := hsafe.tr (Or.inl (EStep.mk hFσ hstepσ (hdis ez)))
              exact Or.inl ⟨2, _, _, EStep.mk hFσ hstepσ (hdis ez), Relation.ReflTransGen.refl,
                FJRun.mid (hsub ez) haD' hM' hx' hsafe'⟩
            · obtain ⟨κ', e⟩ := not_forall_not.1 hns
              exact (hsafe.here.2.stop _ _ (by rw [hM.thr_s, e, Tree.bind_node])).elim
        · by_cases hst : s = t
          · rw [hst] at hs
            obtain ⟨pq, p', T', -, -, hact, -⟩ := hs.join_inv hM.thr_t
            obtain ⟨Q', p₀, -, ha₁, -, -⟩ := hact.join_inv
            rw [hM.fj.th_a] at ha₁
            cases (Prod.mk.inj (Option.some.inj ha₁)).2
          · obtain ⟨σ', z, hFσ, ez, hstepσ, hM'⟩ := hM.step_other_down hF hs hst hsa haB
            exact Or.inl ⟨2, _, _, EStep.mk hFσ hstepσ (hdis ez), Relation.ReflTransGen.refl,
              FJRun.mid (hsub ez) haD' hM' hx (hsafe.tr (Or.inl (EStep.mk hFσ hstepσ (hdis ez))))⟩
    | @ahead n u w a pp pp' px ps hj hj' hA hst₀ =>
      cases hA with
      | @mid D D' σ τ q hD haD hA' =>
        have hth := sys_tr_th_stopped (Or.inl hstep) (hst₀ rfl)
        rcases (ahead_isim_join (M := M) hj hj').step _ _ _ u' (AheadRelD16.mid hD haD hA')
          hstep with ⟨m, w₁, w', h1, h2, h3⟩ | ⟨m, hm, h3⟩
        · exact Or.inl ⟨m, w₁, w', h1, h2,
            FJRun.ahead hj hj' h3 fun e => h3.stopped_of e hth⟩
        · exact Or.inr ⟨m, hm, FJRun.ahead hj hj' h3 fun e => h3.stopped_of e hth⟩
      | @done u w h1 h2 =>
        obtain ⟨w', hw', hR'⟩ :=
          (fewer_sim (M := M) (sem := sem) (E := E)).step u w u' ⟨h1, h2⟩ hstep
        exact Or.inl ⟨0, w', w', hw', Relation.ReflTransGen.refl,
          FJRun.ahead hj hj' (AheadRelD16.done hR'.1 hR'.2) fun e => absurd e (by decide)⟩
  move n u w acc u' hR hmove := by
    cases hR with
    | @start D D' T tk out rest q hD hsafe =>
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, hDD, hsub, -, hmv⟩ :=
        EMove.one_tbl (f := id) (Inv := fun _ => True)
          (c' := Tree.bind c fun _ => r) (p' := p)
          (fun _ => rfl) (fun _ _ _ _ _ _ _ _ h => ⟨trivial, h⟩)
          (fun T tk out rest g z _ hF => ⟨z, (prel_one T t _ _ p tk out rest).fitsAt hF, rfl⟩)
          hD trivial hmove
      exact ⟨3, acc, _, hmv, id, FJRun.start hsub (hsafe.tr (Or.inr ⟨_, hmv⟩))⟩
    | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe =>
      cases hmove with
      | @mk _ _ τ₁ _ q' B N l z' hF hmE hmv hfit' hd =>
        obtain ⟨z, hFσ, ez, -, -⟩ := hM.fits_down hF
        obtain ⟨σ₁, hmvσ, hM'⟩ := hM.move_down hF hmv
        obtain ⟨z₂', hF₂'⟩ := hfit'
        obtain ⟨z₂, hF₂, -⟩ := hM'.fits_down hF₂'
        have mv : (sys M sem E).move (D', σ, q) acc _ := EMove.mk hFσ hmE hmvσ ⟨z₂, hF₂⟩ (by
          rw [ez]
          exact hd.mono_right (Finset.union_subset_union_left hD))
        refine ⟨2, acc, _, mv, id, FJRun.mid ?_
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hM' hx (hsafe.tr (Or.inr ⟨_, mv⟩))⟩
        rw [ez]
        exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)
    | @ahead n u w a pp pp' px ps hj hj' hA hst₀ =>
      cases hA with
      | @mid D D' σ τ q hD haD hA' =>
        have hth := sys_tr_th_stopped (Or.inr ⟨acc, hmove⟩) (hst₀ rfl)
        obtain ⟨m, b', w', h1, h2, h3⟩ :=
          (ahead_isim_join (M := M) hj hj').move _ _ _ acc u' (AheadRelD16.mid hD haD hA') hmove
        exact ⟨m, b', w', h1, h2, FJRun.ahead hj hj' h3 fun e => h3.stopped_of e hth⟩
      | @done u w h1 h2 =>
        obtain ⟨b', w', hw', hb, hR'⟩ :=
          (fewer_sim (M := M) (sem := sem) (E := E)).move u w acc u' ⟨h1, h2⟩ hmove
        exact ⟨0, b', w', hw', hb,
          FJRun.ahead hj hj' (AheadRelD16.done hR'.1 hR'.2) fun e => absurd e (by decide)⟩
  bot n u w hR hb := by
    cases hR with
    | start hD hsafe => exact (one_not_atBot hb).elim
    | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe =>
      obtain ⟨s, p₁, hs⟩ := hb
      by_cases hsa : s = a
      · rw [hsa] at hs
        have e := (Prod.mk.inj (Option.some.inj (hM.thr_a.symm.trans hs))).1
        rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
        · exact ⟨_, Relation.ReflTransGen.refl, t, ps, by rw [hM.thr_s, Tree.bot_bind]⟩
        · rw [Tree.ret_bind] at e
          exact (Tree.bot_ne_node _ _ e.symm).elim
        · rw [Tree.bind_node] at e
          exact (Tree.bot_ne_node _ _ e.symm).elim
      · by_cases hst : s = t
        · rw [hst] at hs
          exact (Tree.bot_ne_node _ _
            (Prod.mk.inj (Option.some.inj (hM.thr_t.symm.trans hs))).1.symm).elim
        · exact ⟨_, Relation.ReflTransGen.refl, s, p₁, (hM.fj.thr s hst hsa).symm.trans hs⟩
    | @ahead n u w a pp pp' px ps hj hj' hA _ =>
      exact (ahead_isim_join (M := M) hj hj').bot n u w hA hb

private theorem FJRun.same {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FJRun M sem E t P Q κs c r p n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) := by
  cases h with
  | start hD hsafe => exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩
  | mid hD haD hM hx hsafe =>
    exact ⟨rfl, fun he => absurd (FMap.mem_dom_of_eq_some hM.thr_t) (by rw [he]; simp)⟩
  | ahead hj hj' hA _ =>
    cases hA with
    | mid hD haD hA =>
      exact ⟨rfl, fun he => absurd (FMap.mem_dom_of_eq_some hA.1) (by rw [he]; simp)⟩
    | done h1 h2 => exact ⟨by rw [h2], fun _ => by rw [h2]⟩

private theorem FJRun.dead [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FJRun M sem E t P Q κs c r p n u w) (hG : Sound M sem E u)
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

theorem RunLaw.fork_join (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hs : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hs' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    LeR M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r))
      (Tree.bind c fun _ => r) p := by
  refine RunLaw.of_valid_pools hW hs hs' fun E _ D₁ q t T o _ _ hK hK' hv hv' => ?_
  exact PoolLeR.of_isim hW (fj_run_isim hc) (fun _ _ _ h => h.same)
    (fun _ _ _ h hGu _ _ hKv hne hd => h.dead hW hE hsem hGu hKv hne hd)
    (FJRun.start (M := M) (sem := sem) (E := E) (t := t) (P := P) (Q := Q) (κs := κs)
      (c := c) (r := r) (p := p) (T := T) (tk := tokOne t o) (out := FMap.empty)
      (rest := emp) (q := q) (Finset.Subset.refl D₁) hv') hK hK' hv.sound hv'.sound

end SSA.Pool
