module

public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkJoin.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkJoin.lean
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
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml X}

theorem Valid.of_safeD [MulAction (FinPerm 𝔸) E.Q] {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {D D₁ : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {q : E.Q} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {o : Option Fml} (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p) (hD : D ⊆ D₁)
    (hK : Start E D₁ T t p o q) (hSo : StopOk sem Sp o)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q)) :
    Valid M sem E (fun _ => Set.univ) Sp t (D₁, Cfg.one T t c p o, q) :=
  fun u' hr =>
    ⟨GoodRev.sound (u := (D₁, Cfg.one T t c p o, q)) (good_one_of_safeDRev hs hD hSo hF) u' hr,
      (hs.validRuns (fun _ _ _ => subset_rfl) hSp).runs E D₁ q t T o hD hK hSo hF
        u'.1 u'.2.1 u'.2.2 hr⟩

theorem Valid.mono {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Post D₁ ⊆ Post D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {t : 𝔸} {D D' : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (h : Valid M sem E Post Sp t (D, σ, q)) (hD : D ⊆ D') :
    Valid M sem E Post Sp t (D', σ, q) := by
  intro u' hr
  obtain ⟨v', hr', hsub, he⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).reach
    (u := (D', σ, q)) (v := (D, σ, q)) ⟨hD, rfl⟩ hr
  have hv := h v' hr'
  obtain ⟨D₁, σ₁, q₁⟩ := u'
  obtain ⟨D₂, τ⟩ := v'
  obtain rfl : τ = (σ₁, q₁) := he
  exact ⟨⟨hv.1.fits, fun hf => hv.1.nofault (hf.mono hsub), fun t c p ht =>
      (hv.1.sup t c p ht).mono (Finset.coe_subset.2 hsub)⟩,
    fun hf => hv.2.nofault (hf.mono hsub),
    fun s x r ho => ⟨(hv.2.out s x r ho).1, hQ _ _ hsub (hv.2.out s x r ho).2⟩,
    fun κ r ht => hSp _ _ hsub (hv.2.stop κ r ht)⟩

theorem Sound.safeDF {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    (h : Sound M sem E (D, σ, q)) {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : σ.pool.val s = some (c, p)) :
    M.SafeDFRev sem (fun _ _ _ _ _ => True) (fun _ => Set.univ) (fun _ => Set.univ) D c p := by
  obtain ⟨z, hF⟩ := h.here.fits
  exact safeDF_of_not_thrFault hF hs (h.thread hs).1 (h.thread hs).2 (fun _ _ => trivial)
    (fun _ _ => trivial)

theorem Valid.safeDF {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (h : Valid M sem E (fun _ => Set.univ) Sp t (D, σ, q))
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) :
    M.SafeDFRev sem (fun _ _ _ _ _ => True) (fun _ => Set.univ) Sp D c p := by
  obtain ⟨z, hF⟩ := h.here.1.fits
  exact safeDF_of_not_thrFault hF ht (h.sound.thread ht).1 (h.sound.thread ht).2
    (fun _ _ => trivial) (fun κ e => h.here.2.stop κ p (e ▸ ht))

theorem FJ.stop_mem {a t : 𝔸} {Q : Fml} {σ τ : Cfg 𝔸 S W Fml X} (h : FJ a t Q σ τ)
    {D : Finset 𝔸} {q : E.Q} (hG : Sound M sem E (D, τ, q))
    {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {px : Part 𝔸 W Fml} (hta : τ.pool.val a = some (stopN κs, px)) : px ∈ sem Q := by
  obtain ⟨Q', e, hp⟩ := not_thrFault_stop (hG.thread hta).1
  rw [h.tok_a] at e
  cases e
  exact hp

section Sim

variable {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Z : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Z} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

theorem fj_isim (hc : Tree.ChildStops c) :
    (sys M sem E).ISim (sys M sem E) (FJRel M sem E t P Q κs c r p) where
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
        exact Or.inr ⟨2, by decide, FJRel.mid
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
            exact Or.inr ⟨1, by decide, FJRel.ahead hM.hd (join_comm hM.split)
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
              have e1 := EStep.mk (M := M) (D := D') hFσ hstepσ (hdis ez)
              exact Or.inl ⟨2, _, _, e1, Relation.ReflTransGen.refl,
                FJRel.mid (hsub ez) haD' hM' hx' (hsafe.tr (Or.inl e1))⟩
            ·
              obtain ⟨κ', e⟩ := not_forall_not.1 hns
              have hts := hM.thr_s
              rw [e, Tree.bind_node] at hts
              exact absurd (hsafe.here.2.stop _ _ hts) (Set.notMem_empty _)
        · by_cases hst : s = t
          · rw [hst] at hs
            obtain ⟨pq, p', T', -, -, hact, -⟩ := hs.join_inv hM.thr_t
            obtain ⟨Q', p₀, -, ha₁, -, -⟩ := hact.join_inv
            rw [hM.fj.th_a] at ha₁
            cases (Prod.mk.inj (Option.some.inj ha₁)).2
          · obtain ⟨σ', z, hFσ, ez, hstepσ, hM'⟩ := hM.step_other_down hF hs hst hsa haB
            have e1 := EStep.mk (M := M) (D := D') hFσ hstepσ (hdis ez)
            exact Or.inl ⟨2, _, _, e1, Relation.ReflTransGen.refl,
              FJRel.mid (hsub ez) haD' hM' hx (hsafe.tr (Or.inl e1))⟩
    | @ahead n u w a pp pp' px ps hj hj' hA hst₀ =>
      cases hA with
      | @mid D D' σ τ q hD haD hA' =>
        have hth := sys_tr_th_stopped (Or.inl hstep) (hst₀ rfl)
        rcases (ahead_isim_join (M := M) hj hj').step _ _ _ u' (AheadRelD16.mid hD haD hA')
          hstep with ⟨m, w₁, w', h1, h2, h3⟩ | ⟨m, hm, h3⟩
        · exact Or.inl ⟨m, w₁, w', h1, h2,
            FJRel.ahead hj hj' h3 fun e => h3.stopped_of e hth⟩
        · exact Or.inr ⟨m, hm, FJRel.ahead hj hj' h3 fun e => h3.stopped_of e hth⟩
      | @done u w h1 h2 =>
        obtain ⟨w', hw', hR'⟩ :=
          (fewer_sim (M := M) (sem := sem) (E := E)).step u w u' ⟨h1, h2⟩ hstep
        exact Or.inl ⟨0, w', w', hw', Relation.ReflTransGen.refl,
          FJRel.ahead hj hj' (AheadRelD16.done hR'.1 hR'.2) fun e => absurd e (by decide)⟩
  move n u w acc u' hR hmove := by
    cases hR with
    | @start D D' T tk out rest q hD hsafe =>
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, hDD, hsub, -, hmv⟩ :=
        EMove.one_tbl (f := id) (Inv := fun _ => True)
          (c' := Tree.bind c fun _ => r) (p' := p)
          (fun _ => rfl) (fun _ _ _ _ _ _ _ _ h => ⟨trivial, h⟩)
          (fun T tk out rest g z _ hF => ⟨z, (prel_one T t _ _ p tk out rest).fitsAt hF, rfl⟩)
          hD trivial hmove
      exact ⟨3, acc, _, hmv, id, FJRel.start hsub (hsafe.tr (Or.inr ⟨acc, hmv⟩))⟩
    | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe =>
      cases hmove with
      | @mk _ _ τ₁ _ q' B N l z' hF hmE hmv hfit' hd =>
        obtain ⟨z, hFσ, ez, -, -⟩ := hM.fits_down hF
        obtain ⟨σ₁, hmvσ, hM'⟩ := hM.move_down hF hmv
        obtain ⟨z₂', hF₂'⟩ := hfit'
        obtain ⟨z₂, hF₂, -⟩ := hM'.fits_down hF₂'
        have hmv' : (sys M sem E).move (D', σ, q) acc (D' ∪ N ∪ supp z.1, σ₁, q') :=
          EMove.mk hFσ hmE hmvσ ⟨z₂, hF₂⟩ (by
            rw [ez]
            exact hd.mono_right (Finset.union_subset_union_left hD))
        refine ⟨2, acc, _, hmv', id, FJRel.mid ?_
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hM' hx
          (hsafe.tr (Or.inr ⟨acc, hmv'⟩))⟩
        rw [ez]
        exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)
    | @ahead n u w a pp pp' px ps hj hj' hA hst₀ =>
      cases hA with
      | @mid D D' σ τ q hD haD hA' =>
        have hth := sys_tr_th_stopped (Or.inr ⟨acc, hmove⟩) (hst₀ rfl)
        obtain ⟨m, b', w', h1, h2, h3⟩ :=
          (ahead_isim_join (M := M) hj hj').move _ _ _ acc u' (AheadRelD16.mid hD haD hA') hmove
        exact ⟨m, b', w', h1, h2, FJRel.ahead hj hj' h3 fun e => h3.stopped_of e hth⟩
      | @done u w h1 h2 =>
        obtain ⟨b', w', hw', hb, hR'⟩ :=
          (fewer_sim (M := M) (sem := sem) (E := E)).move u w acc u' ⟨h1, h2⟩ hmove
        exact ⟨0, b', w', hw', hb,
          FJRel.ahead hj hj' (AheadRelD16.done hR'.1 hR'.2) fun e => absurd e (by decide)⟩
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

theorem FJRel.same {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FJRel M sem E t P Q κs c r p n u w) :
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

theorem LeS.fork_join {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    LeSRev M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r))
      (Tree.bind c fun _ => r) p :=
  ⟨hs, hs', showsLeS_iff.2 fun E _ D₁ q t T o hD hSt hSo hF =>
    PoolLe.of_isim (fj_isim hc) (fun _ _ _ h => FJRel.same h)
      (FJRel.start (M := M) (sem := sem) (E := E) (t := t) (P := P) (Q := Q) (κs := κs) (c := c)
        (r := r) (p := p) (T := T) (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q)
        (Finset.Subset.refl D₁)
        (Valid.of_safeD (fun _ _ _ => subset_rfl) hs' hD hSt hSo (fits_one_iff.1 hF)))⟩

theorem jf_isim [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) :
    (sys M sem E).ISim (sys M sem E) (JFRel M sem E t Q κs Z r) where
  step n u w u' hR hstep := by
    cases hR with
    | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe hsa hK hfit =>
      have hK' := Known.step hW (s := (D, σ, q)) hK hstep
      have hsafe' := hsafe.tr (Or.inl hstep)
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain ⟨z', hFτ⟩ := hfit
        obtain ⟨z₀, hF₀, ez, er, haz⟩ := hM.fits_down hFτ
        obtain rfl : z = z₀ := hF.prod.func hF₀.prod
        have haB : a ∉ B := fun h' =>
          Finset.disjoint_left.1 hd h' (Finset.mem_union_left _ haD)
        have hdB : Disjoint B D := hd.mono_right Finset.subset_union_left
        have hdis : Disjoint B (D' ∪ supp z'.1) := by
          rw [← ez]
          exact hd.mono_right (Finset.union_subset_union_left hD)
        have hsub : D' ∪ N ∪ supp z'.1 ⊆ D ∪ N ∪ supp z.1 := by
          rw [← ez]
          exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)
        have haD' : a ∈ D ∪ N ∪ supp z.1 :=
          Finset.mem_union_left _ (Finset.mem_union_left _ haD)

        have hsaF := Sound.safeDF hsa hM.thr_a
        have hdB' : Disjoint B D' := hdB.mono_right hD
        by_cases hst : s = t
        · rw [hst] at hs
          rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
          · obtain ⟨-, α, κ, -, -, -, hxe, -⟩ := hM.step_body_of hx
              (fun v => Tree.bot_ne_ret v) (fun κ => Tree.bot_ne_node _ κ) hFτ hs haB hsaF hdB'
            exact (Tree.bot_ne_node _ _ hxe).elim
          · have hpx : px ∈ sem Q :=
              FJ.stop_mem hM.fj hsa (by rw [hM.thr_a, Tree.ret_bind])
            obtain ⟨v₁, D'', e1, e2, hD''⟩ := hM.finish (M := M) (E := E) (q := q) hFτ hpx D'
            rw [← ez] at hD''
            have hps : supp (𝔸 := 𝔸) px ⊆ D := by
              have h1 := (Cfg.supports_thr hK.pool hM.thr_s).2.2
              rw [part_W1 hW _ _ _ hM.split] at h1
              exact Finset.subset_union_left.trans h1
            have hD₃ : D'' ⊆ D ∪ supp z.1 := by
              intro b hb
              have h1 := hD'' hb
              simp only [Finset.mem_union] at h1 ⊢
              rcases h1 with (h1 | h1) | h1
              · exact Or.inl (hD h1)
              · exact Or.inr h1
              · exact Or.inl (hps h1)
            have e3 := EStep.mk (D := D'') hF hs
              (hd.mono_right (Finset.union_subset hD₃ Finset.subset_union_right))
            refine Or.inl ⟨0, v₁, _, e1, (Relation.ReflTransGen.single e2).tail e3,
              JFRel.done ?_ rfl⟩
            intro b hb
            simp only [Finset.mem_union] at hb ⊢
            rcases hb with (h1 | h1) | h1
            · rcases Finset.mem_union.1 (hD₃ h1) with h1 | h1
              · exact Or.inl (Or.inl h1)
              · exact Or.inr h1
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h1
          · have hnr : ∀ v, Tree.node α κ ≠ Tree.ret v := fun v e =>
              Tree.ret_ne_node _ _ _ e.symm
            by_cases hns : ∀ κ', Tree.node α κ ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ'
            · obtain ⟨τ', α', κ', b, px', ps', hxe, hstepτ, hM', -⟩ :=
                hM.step_body_of hx hnr hns hFτ hs haB hsaF hdB'
              have hx' : Tree.ChildStops (κ' b) := (hxe ▸ hx).sub b
              have e1 := EStep.mk (M := M) (D := D') hFτ hstepτ hdis
              exact Or.inl ⟨0, _, _, e1, Relation.ReflTransGen.refl,
                JFRel.mid hsub haD' hM' hx' hsafe' (hsa.step e1) hK' (hstepτ.fits ⟨z', hFτ⟩)⟩
            ·
              obtain ⟨κ', e⟩ := not_forall_not.1 hns
              have hts := hM.thr_s
              rw [e, Tree.bind_node] at hts
              exact absurd (hsafe.here.2.stop _ _ hts) (Set.notMem_empty _)
        · obtain ⟨τ', hstepτ, hM'⟩ := hM.step_other_up hFτ hs hst haB
          have e1 := EStep.mk (M := M) (D := D') hFτ hstepτ hdis
          exact Or.inl ⟨0, _, _, e1, Relation.ReflTransGen.refl,
            JFRel.mid hsub haD' hM' hx hsafe' (hsa.step e1) hK' (hstepτ.fits ⟨z', hFτ⟩)⟩
    | @done u w h1 h2 =>
      obtain ⟨w', hw', hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).step u w u' ⟨h1, h2⟩
        hstep
      exact Or.inl ⟨0, w', w', hw', Relation.ReflTransGen.refl, JFRel.done hR'.1 hR'.2⟩
  move n u w acc u' hR hmove := by
    cases hR with
    | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe hsa hK hfit =>
      have hK' := Known.move (s := (D, σ, q)) hK hmove
      have hsafe' := hsafe.tr (Or.inr ⟨acc, hmove⟩)
      cases hmove with
      | @mk _ _ σ₁ _ q' B N l z hF hmE hmv hfit' hd =>
        obtain ⟨z', hFτ⟩ := hfit
        obtain ⟨z₀, hF₀, ez, er, haz⟩ := hM.fits_down hFτ
        obtain rfl : z = z₀ := hF.prod.func hF₀.prod
        have hmade : a ∉ l.made := fun h' => Finset.disjoint_left.1 hd
          (hK.env.fresh _ _ _ _ _ _ hmE h') (Finset.mem_union_left _ haD)
        obtain ⟨τ₁, hmvτ, hM'⟩ := hM.move_up hFτ hmv hmade
        obtain ⟨z₂, hF₂⟩ := hfit'
        obtain ⟨z₂', hF₂', -⟩ := hM'.fits_up hF₂ (hmv.no_run hF hF₂.prod haz hmade)
        have hmv' : (sys M sem E).move (D', τ, q) acc (D' ∪ N ∪ supp z'.1, τ₁, q') :=
          EMove.mk hFτ hmE hmvτ ⟨z₂', hF₂'⟩ (by
            rw [← ez]
            exact hd.mono_right (Finset.union_subset_union_left hD))
        refine ⟨0, acc, _, hmv', id, JFRel.mid ?_
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hM' hx hsafe' (hsa.move hmv')
          hK' ⟨z₂', hF₂'⟩⟩
        rw [← ez]
        exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)
    | @done u w h1 h2 =>
      obtain ⟨b', w', hw', hb, hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).move u w acc u'
        ⟨h1, h2⟩ hmove
      exact ⟨0, b', w', hw', hb, JFRel.done hR'.1 hR'.2⟩
  bot n u w hR hb := by
    cases hR with
    | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe hsa hK hfit =>
      obtain ⟨s, p₁, hs⟩ := hb
      by_cases hst : s = t
      · rw [hst] at hs
        have e := (Prod.mk.inj (Option.some.inj (hM.thr_s.symm.trans hs))).1
        rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
        · exact ⟨_, Relation.ReflTransGen.refl, a, px, by rw [hM.thr_a, Tree.bot_bind]⟩
        · have hpx : px ∈ sem Q := FJ.stop_mem hM.fj hsa (by rw [hM.thr_a, Tree.ret_bind])
          obtain ⟨z', hFτ⟩ := hfit
          obtain ⟨v₁, D'', e1, e2, -⟩ := hM.finish (M := M) (E := E) (q := q) hFτ hpx D'
          exact ⟨_, (Relation.ReflTransGen.single e1).tail e2, t, p₁, hs⟩
        · rw [Tree.bind_node] at e
          exact (Tree.bot_ne_node _ _ e.symm).elim
      · have hsa' : s ≠ a := fun e => by
          rw [e, hM.fj.no_a] at hs
          cases hs
        exact ⟨_, Relation.ReflTransGen.refl, s, p₁, (hM.fj.thr s hst hsa').trans hs⟩
    | @done u w h1 h2 =>
      refine ⟨w, Relation.ReflTransGen.refl, ?_⟩
      show w.2.1.AtBot
      rw [h2]
      exact hb

theorem JFRel.same [MulAction (FinPerm 𝔸) E.Q] {n : ℕ}
    {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : JFRel M sem E t Q κs Z r n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) := by
  cases h with
  | mid hD haD hM hx hsafe hsa hK hfit =>
    exact ⟨rfl, fun he => absurd (FMap.mem_dom_of_eq_some hM.thr_s) (by rw [he]; simp)⟩
  | done h1 h2 => exact ⟨by rw [h2], fun _ => by rw [h2]⟩

theorem jf_start [MulAction (FinPerm 𝔸) E.Q] (hc : Tree.ChildStops c) {D₁ : Finset 𝔸}
    {T : Tbl 𝔸 W Fml} {o : Option Fml} {q : E.Q}
    (hK : Known E D₁ (Cfg.one T t (Tree.bind c fun _ => r) p o) q)
    (hV : Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t
      (D₁, Cfg.one T t (Tree.bind c fun _ => r) p o, q))
    (hG' : Sound M sem E
      (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p o, q)) :
    ∃ (D₂ : Finset 𝔸) (τ : Cfg 𝔸 S W Fml X), D₁ ⊆ D₂ ∧
      (sys M sem E).step
        (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p o, q) (D₂, τ, q) ∧
      JFRel M sem E t Q κs Z r 0 (D₂, Cfg.one T t (Tree.bind c fun _ => r) p o, q) (D₂, τ, q) := by
  obtain ⟨z, hFz⟩ := hG'.here.fits
  have ht₀ : (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p o :
      Cfg 𝔸 S W Fml X).pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r), p) :=
    FMap.val_single_self _ _
  obtain ⟨hP, pc, pp, hpc, hsplit⟩ := not_thrFault_fork (hG'.thread ht₀).1
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    (D₁ ∪ supp z.1 ∪ T.th.dom ∪ z.2.1.dom ∪ z.2.2.2.dom ∪ {t})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at ha
  obtain ⟨⟨⟨⟨⟨haD, haz1⟩, haT⟩, hah⟩, har⟩, hat⟩ := ha
  have hTa : T.th.val a = none := FMap.not_mem_dom_iff.1 haT
  obtain ⟨e₀, -, hpe⟩ := hFz.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht₀))
  rw [Cfg.part_thr_of ht₀] at hpe
  have hpa : a ∉ pp.2.1.dom := FMap.not_mem_dom_iff.2
    (hdl_none_of_sub (Sub.trans ⟨pc, hsplit⟩ (Sub.of_join_left hpe)) (FMap.not_mem_dom_iff.1 hah))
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
  exact ⟨_, _, hD₂, e1, JFRel.mid (Finset.Subset.refl _) haD₂
    (FJMid.start hat hTa (tokOne_val_of_ne hat o) rfl hsplit hpp') hc
    (Valid.mono (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) hV hD₂) (hG'.step e1)
    (hK.mono hD₂) (step1.fits ⟨z, hFz⟩)⟩

theorem LeS.join_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    LeSRev M sem (fun _ => ∅) D (Tree.bind c fun _ => r)
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p := by
  refine ⟨hs', hs, showsLeS_iff.2 fun E _ D₁ q t T o hD hSt hSo hF => ?_⟩
  have hKU := hSt.known (c := Tree.bind c fun _ => r)
    (hs'.supports.mono (Finset.coe_subset.2 hD))
  obtain ⟨D₂, τ, hD₂, e1, hR⟩ := jf_start (M := M) (P := P) (Q := Q) (κs := κs) hc hKU
    (Valid.of_safeD (fun _ _ _ => subset_rfl) hs' hD hSt hSo hF)
    (Valid.of_safeD (fun _ _ _ => subset_rfl) hs hD hSt hSo (fits_one_iff.1 hF)).sound
  exact PoolLe.of_sreach_le hW hE hsem hKU
    (hSt.known (hs.supports.mono (Finset.coe_subset.2 hD))) hD₂ (Relation.ReflTransGen.single e1)
    (PoolLe.of_isim (jf_isim hW) (fun _ _ _ h => JFRel.same h) hR)

end Sim

end Ve04d168e.SC.Pool.Proofs

end SSA
