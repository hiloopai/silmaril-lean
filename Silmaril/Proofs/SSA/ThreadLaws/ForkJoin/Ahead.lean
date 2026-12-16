module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawDetach.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolThSet.Thms

/-! Neel Krishnaswami, *SSA v2*, `lean/SSA/Thread/PoolAheadSim.lean` at
`d313f96b7fd926454ca15d676f23000fc438d9ce`. Adapted to the pinned pool semantics.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool.ThreadLaws.ChildJoin

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X} {t a : 𝔸}

/-! ## The relation -/

/-- The pool `σ` has the thread `t` at `c₀`, which is `join a; c` or `detach a; c`, with the part `p`, and `τ` is
`σ` after that node: the table without `a`, and `t` at `c` with the part `p'`.  The entry of `a` in `σ` is one
that the node takes off, and `a` is not another thread of the pool. -/
def AhR (sem : Fml → Set (Part 𝔸 W Fml)) (a t : 𝔸) (Q : Fml) (pq : Part 𝔸 W Fml)
    (c₀ c : Tree (thrSigF 𝔸 Fml S).R X) (p p' : Part 𝔸 W Fml) (σ τ : Cfg 𝔸 S W Fml X) : Prop :=
  σ.pool.val t = some (c₀, p) ∧ (a ∈ σ.pool.dom → a = t) ∧
    Behind sem a Q pq σ.toTbl ∧ τ = (σ.withTbl (σ.toTbl.thDel a)).setThr t c p'

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The relation is kept by what the other threads do. -/
theorem ahR_carries {Q : Fml} {pq : Part 𝔸 W Fml} {c₀ c : Tree (thrSigF 𝔸 Fml S).R X}
    {p p' : Part 𝔸 W Fml} :
    CarriesTh (AhR (S := S) (X := X) sem a t Q pq c₀ c p p') (fun s => s ≠ t ∧ s ≠ a) a none where
  tbl T h hT := by
    obtain ⟨ht, hap, hB, rfl⟩ := h
    exact ⟨ht, hap, hB.of_eq hT, rfl⟩
  setThr c' p₁ h hs := by
    obtain @⟨ht, hap, hB, rfl⟩ := h
    rename_i σ s
    refine ⟨(FMap.val_insert_of_ne _ hs.1.symm _).trans ht, fun hm => ?_, hB, ?_⟩
    · rcases Finset.mem_insert.1 hm with e | hm
      · exact (hs.2 e.symm).elim
      · exact hap hm
    · exact congrArg (fun pl => (⟨σ.toTbl.thDel a, pl, σ.tok, σ.out, σ.rest⟩ :
        Cfg 𝔸 S W Fml X)) (fmap_insert_comm σ.pool hs.1.symm _ _)
  dropThr h hs := by
    obtain @⟨ht, hap, hB, rfl⟩ := h
    rename_i σ s
    refine ⟨(FMap.val_erase_of_ne _ hs.1.symm).trans ht,
      fun hm => hap (Finset.mem_of_mem_erase hm), hB, ?_⟩
    exact congrArg (fun pl => (⟨σ.toTbl.thDel a, pl, σ.tok, σ.out, σ.rest⟩ :
      Cfg 𝔸 S W Fml X)) (fmap_erase_insert_comm σ.pool hs.1.symm _)
  putOut x p₁ h _ := by
    obtain ⟨ht, hap, hB, rfl⟩ := h
    exact ⟨ht, hap, hB, rfl⟩
  setTok Q' h _ := by
    obtain ⟨ht, hap, hB, rfl⟩ := h
    exact ⟨ht, hap, hB, rfl⟩
  dropTok h _ := by
    obtain ⟨ht, hap, hB, rfl⟩ := h
    exact ⟨ht, hap, hB, rfl⟩

/-- A pool whose thread `t` is at `c₀`, and the pool in which it has done that node; or the same
pool, when it has. -/
inductive AheadRel (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (t a : 𝔸) (Q : Fml)
    (pq : Part 𝔸 W Fml) (c₀ c : Tree (thrSigF 𝔸 Fml S).R X) (p p' : Part 𝔸 W Fml) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- the left has not done the node -/
  | mid {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} : D' ⊆ D → a ∈ D →
      AhR sem a t Q pq c₀ c p p' σ τ → AheadRel sem E t a Q pq c₀ c p p' 1 (D, σ, q) (D', τ, q)
  /-- it has -/
  | done {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : w.1 ⊆ u.1 → w.2 = u.2 →
      AheadRel sem E t a Q pq c₀ c p p' 0 u w

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The pool ahead fits where the pool behind does, with the same state of the model and the same
run tokens. -/
theorem AhR.fitsAt {Q : Fml} {pq : Part 𝔸 W Fml} {c₀ c : Tree (thrSigF 𝔸 Fml S).R X}
    {p p₀ p' : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X} (h : AhR sem a t Q pq c₀ c p p' σ τ)
    (hj : Join p₀ (hdl W a Q) p) (hj' : Join p₀ pq p') {g z : Part 𝔸 W Fml}
    (hF : FitsAt sem σ g z) :
    ∃ z', FitsAt sem τ g z' ∧ z'.1 = z.1 ∧ z'.2.2.2 = z.2.2.2 := by
  obtain ⟨ht, -, hB, rfl⟩ := h
  obtain ⟨l, hl, hact⟩ := hB.tact hj hj'
  exact TAct.fitsAt_thr_fst hact hl hF ht c

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A pool that is behind by a `join` or a `detach`, with any other threads, is simulated by the pool
ahead.**  A step of another thread is its step on the table without `a`; a move is a move; and the
node is no step of the pool ahead.  The step of the thread `t` at `c₀` is that node. -/
theorem ahead_isim {Q : Fml} {pq : Part 𝔸 W Fml} {c₀ c : Tree (thrSigF 𝔸 Fml S).R X}
    {p p₀ p' : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Q) p) (hj' : Join p₀ pq p')
    (hstp : ∀ {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {B N : Finset 𝔸},
      Step M sem σ g t B N σ' → σ.pool.val t = some (c₀, p) → Behind sem a Q pq σ.toTbl →
        σ' = (σ.withTbl (σ.toTbl.thDel a)).setThr t c p')
    (hbot : (⊥ : Tree (thrSigF 𝔸 Fml S).R X) ≠ c₀) :
    (sys M sem E).ISim (sys M sem E) (AheadRel (S := S) sem E t a Q pq c₀ c p p') where
  step n u w u' hR hstep := by
    cases hR with
    | @mid D D' σ τ q hD haD hA =>
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain ⟨z', hz', ez, er⟩ := hA.fitsAt hj hj' hF
        obtain ⟨ht, hap, hB, rfl⟩ := id hA
        by_cases hst : s = t
        · subst hst
          obtain rfl := hstp hs ht hB
          exact Or.inr ⟨0, by decide, AheadRel.done
            (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left)) rfl⟩
        · have hsp : s ∈ σ.pool.dom := hs.mem_pool
          have hsa : s ≠ a := fun e => hst ((hap (e ▸ hsp)) ▸ e)
          have haB : a ∉ B := fun h' =>
            Finset.disjoint_left.1 hd h' (Finset.mem_union_left _ haD)
          have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
          obtain ⟨τ', hstep', hA'⟩ := Step.carry_th (g' := E.part q) ahR_carries hs hA
            ⟨hst, hsa⟩ rfl hsa haB
            (fun c' p₁ hs' => by
              obtain ⟨y, hy⟩ := bigJoin_join (Cfg.thr_mem_slots.2 hsp) (Cfg.thr_mem_slots.2 htm)
                (fun e => hst (Slot.thr.inj e)) hF.prod
              rw [Cfg.part_thr_of hs', Cfg.part_thr_of ht] at hy
              exact no_hdl_of_join hy hj)
            (FMap.val_insert_of_ne _ hst _) rfl
            (fun z₂ hz₂ => by
              obtain rfl := hz₂.func hF.prod
              exact ⟨z', hz'.prod, ez, fun b _ hb => by rw [er]; exact hb⟩)
            (fun b hb hbp hbo => by
              have hbt : b ≠ t := fun e => hbp (e ▸ htm)
              have hbA : b ≠ a := fun e => haB (by
                rw [hb, e]
                exact Finset.mem_singleton_self a)
              refine ⟨fun hm => ?_, hbo, hbt, hbA⟩
              rcases Finset.mem_insert.1 hm with e | hm
              · exact hbt e
              · exact hbp hm)
            (fun c' p₁ r' hs' hr => by
              refine ⟨r', hr, (FMap.val_erase_of_ne _ (Ne.symm hst)).trans ht,
                fun hm => hap (Finset.mem_of_mem_erase hm), hB, ?_⟩
              exact congrArg (fun pl => (⟨σ.toTbl.thDel a, pl, σ.tok, σ.out, r'⟩ :
                Cfg 𝔸 S W Fml X)) (fmap_erase_insert_comm σ.pool (Ne.symm hst) _))
          have e1 := EStep.mk (D := D') hz' hstep' (by
            rw [ez]
            exact hd.mono_right (Finset.union_subset_union_left hD))
          refine Or.inl ⟨1, _, _, e1, Relation.ReflTransGen.refl, AheadRel.mid ?_
            (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hA'⟩
          rw [ez]
          exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)
    | @done u w h1 h2 =>
      obtain ⟨w', hw', hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).step u w u' ⟨h1, h2⟩
        hstep
      exact Or.inl ⟨0, w', w', hw', Relation.ReflTransGen.refl, AheadRel.done hR'.1 hR'.2⟩
  move n u w acc u' hR hmove := by
    cases hR with
    | @mid D D' σ τ q hD haD hA =>
      cases hmove with
      | @mk _ _ σ₁ _ q' B N l z hF hmE hmv hfit' hd =>
        obtain ⟨z', hz', ez, -⟩ := hA.fitsAt hj hj' hF
        obtain ⟨ht, hap, hB, rfl⟩ := id hA
        have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
        obtain ⟨x, hx⟩ := hF.join_env (join_comm (join_emp (E.part q))) ht
        obtain ⟨y, hy, -⟩ := join_xchg (join_comm hj) hx
        have key : ∀ (g g' y : Part 𝔸 W Fml), Join (hdl W a Q) g y → Move sem σ g l σ₁ g' →
            ∃ τ₁, AhR sem a t Q pq c₀ c p p' σ₁ τ₁ ∧
              Move sem ((σ.withTbl (σ.toTbl.thDel a)).setThr t c p') g l τ₁ g' := by
          intro g g' y hy hmv
          cases hmv with
          | quiet h => exact ⟨_, hA, .quiet h⟩
          | @node _ l₀ T' h hn =>
            obtain ⟨h1, h2⟩ := hB.eact_up h hy
            refine ⟨_, ⟨ht, hap, h2, rfl⟩, .node h1 ?_⟩
            rw [show (Cfg.pool _).dom = insert t σ.pool.dom from rfl,
              Finset.insert_eq_of_mem htm]
            exact hn
          | cont ho hr hj₁ => exact ⟨_, ⟨ht, hap, hB, rfl⟩, .cont ho hr hj₁⟩
        obtain ⟨τ₁, hA₁, hmv'⟩ := key _ _ y hy hmv
        obtain ⟨z₂, hF₂⟩ := hfit'
        obtain ⟨z₂', hF₂', -⟩ := hA₁.fitsAt hj hj' hF₂
        refine ⟨1, acc, _, EMove.mk hz' hmE hmv' ⟨z₂', hF₂'⟩ (by
          rw [ez]
          exact hd.mono_right (Finset.union_subset_union_left hD)), id, AheadRel.mid ?_
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hA₁⟩
        rw [ez]
        exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)
    | @done u w h1 h2 =>
      obtain ⟨b', w', hw', hb, hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).move u w acc u'
        ⟨h1, h2⟩ hmove
      exact ⟨0, b', w', hw', hb, AheadRel.done hR'.1 hR'.2⟩
  bot n u w hR hb := by
    cases hR with
    | @mid D D' σ τ q hD haD hA =>
      obtain ⟨ht, -, -, rfl⟩ := hA
      obtain ⟨s, p₁, hs⟩ := hb
      have hst : s ≠ t := by
        rintro rfl
        exact hbot (Prod.mk.inj (Option.some.inj (hs.symm.trans ht))).1
      exact ⟨_, Relation.ReflTransGen.refl, s, p₁, (FMap.val_insert_of_ne _ hst _).trans hs⟩
    | @done u w h1 h2 =>
      refine ⟨w, Relation.ReflTransGen.refl, ?_⟩
      show w.2.1.AtBot
      rw [h2]
      exact hb

/-! ## The step of the thread that is behind -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The step of a thread at `join a; c`, when `a` has stopped with `pq`. -/
theorem joinN_eq {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {B N : Finset 𝔸} {Q : Fml}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ p' pq : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Q) p)
    (hj' : Join p₀ pq p') (hs : Step M sem σ g t B N σ')
    (ht : σ.pool.val t = some (joinN a c, p)) (ha : σ.th.val a = some (Q, .stopped pq)) :
    σ' = (σ.withTbl (σ.toTbl.thDel a)).setThr t c p' := by
  obtain ⟨pq₁, p₁, T', rfl, rfl, hact, rfl⟩ := hs.join_inv ht
  obtain ⟨Q', p₀', hj₁, ha₁, hj₁', rfl⟩ := hact.join_inv
  obtain ⟨rfl, hpq⟩ := Prod.mk.inj (Option.some.inj (ha₁.symm.trans ha))
  obtain rfl : pq₁ = pq := ThrE.stopped.inj hpq
  obtain rfl := join_cancel hj₁ hj
  obtain rfl := join_func hj₁' hj'
  rfl

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A pool that is behind by a `join` of a thread that has stopped is simulated by the pool
ahead.** -/
theorem ahead_isim_join {Q : Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ p' pq : Part 𝔸 W Fml}
    (hj : Join p₀ (hdl W a Q) p) (hj' : Join p₀ pq p') :
    (sys M sem E).ISim (sys M sem E)
      (AheadRel (S := S) sem E t a Q pq (joinN a c) c p p') :=
  ahead_isim hj hj' (fun h ht hB => by
    cases hB with
    | stopped _ ha => exact joinN_eq hj hj' h ht ha
    | running hpq hQ ha =>
      obtain ⟨pq₁, p₁, T', -, -, hact, -⟩ := h.join_inv ht
      obtain ⟨Q', p₀', -, ha₁, -⟩ := hact.join_inv
      rw [ha] at ha₁
      cases (Prod.mk.inj (Option.some.inj ha₁)).2) (Tree.bot_ne_node _ _)

end Pool.ThreadLaws.ChildJoin

end SSA
