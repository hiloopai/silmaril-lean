module

public import Silmaril.SSA.RAOpenRuns.Transfer.Defs

/-! Ownership equations for Neel Krishnaswami’s pool and observer moves. -/

public section

namespace SSA.RAOpenRuns.Proofs

open Nom SepAlg Pool RAV
open scoped ProdAlg

variable {A W Mem F X : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  [Nominal A F] [Nominal A X] {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {σ σ' : Cfg A S W F X} {g g' p p' z : Part A W F} {T : Tbl A W F}
  {i : Slot A} {l : Pool.Lbl A W F} {r : Transfer A}

private theorem token {p q u : Part A W F} (h : Join p q u) (he : q.1 = emp) : u.1 = p.1 :=
  join_func h.1 (he ▸ join_emp p.1)

@[local simp] private theorem empty_fst : (emp : Part A W F).1 = emp := rfl

omit [Infinite A] [NomSepAlg A W] [Nominal A F] in
private theorem update_fst (f : Slot A → Part A W F) (i : Slot A) (p : Part A W F) :
    (fun k => (Function.update f i p k).1) = Function.update (fun k => (f k).1) i p.1 := by
  funext k
  by_cases hk : k = i <;> simp [hk]

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
private theorem table (h : TAct sem σ.toTbl p l T p')
    (hi : ∀ a, i ≠ .lock a ∧ i ≠ .ent a) (hp : owned σ g i = p.1) :
    (tableRoute i l).Moves (owned σ g) (Function.update (owned (σ.withTbl T) g) i p'.1) := by
  cases h with
  | fork a Q ha hj =>
    refine ⟨(hi a).2, by simp [owned, Cfg.part, ha], ?_, ?_⟩
    · simp only [Function.update_of_ne (hi a).2.symm, Function.update_self, hp, token hj rfl]
      simpa [owned, Cfg.part_thIns, ThrE.part] using join_comm (join_emp p.1)
    · intro k hki hka
      simp [hki, hka, owned, Cfg.part_thIns]
  | stop a Q pq ha _ hj =>
    refine ⟨(hi a).2, by simp [owned, Cfg.part, ha, ThrE.part], ?_, ?_⟩
    · simp only [Function.update_of_ne (hi a).2.symm, Function.update_self, hp]
      simpa [owned, Cfg.part_thIns, ThrE.part] using hj.1
    · intro k hki hka
      simp [hki, hka, owned, Cfg.part_thIns]
  | join a Q pq hh ha hj =>
    refine ⟨(hi a).2.symm, ?_, ?_, ?_⟩
    · simp [Function.update_of_ne (hi a).2.symm, owned, Cfg.part_thDel]
    · rw [Function.update_self, hp, token hh rfl]
      simpa [owned, Cfg.part, ha, ThrE.part] using hj.1
    · intro k hka hki
      simp [hki, hka, owned, Cfg.part_thDel]
  | detach a Q e hh _ ha he =>
    funext k
    by_cases hki : k = i
    · subst k
      rw [Function.update_self, hp, token hh rfl]
    · by_cases hka : k = .ent a
      · subst k
        rw [Function.update_of_ne hki]
        simp [owned, Cfg.part_thDel, Cfg.part_ent_of ha, he]
      · simp [hki, hka, owned, Cfg.part_thDel]
  | newlock a R pr _ ha _ hj hh =>
    refine ⟨(hi a).1, by simp [owned, Cfg.part, ha], ?_, ?_⟩
    · rw [Function.update_of_ne (hi a).1.symm, Function.update_self, hp, token hh rfl]
      simpa [owned, Cfg.part_lkIns, LockE.part] using hj.1
    · intro k hki hka
      simp [hki, hka, owned, Cfg.part_lkIns]
  | release a cl pr _ hd ha _ hj hh =>
    refine ⟨(hi a).1, by simp [owned, Cfg.part, ha, LockE.part], ?_, ?_⟩
    · rw [Function.update_of_ne (hi a).1.symm, Function.update_self, hp, token hd rfl, token hh rfl]
      simpa [owned, Cfg.part_lkIns, LockE.part] using hj.1
    · intro k hki hka
      simp [hki, hka, owned, Cfg.part_lkIns]
  | acquire a cl pr _ hd ha hh hj =>
    refine ⟨(hi a).1.symm, ?_, ?_, ?_⟩
    · simp [Function.update_of_ne (hi a).1.symm, owned, Cfg.part_lkIns, LockE.part]
    · rw [Function.update_self, hp, token hd rfl, ← token hh rfl]
      simpa [owned, Cfg.part, ha, LockE.part] using hj.1
    · intro k hka hki
      simp [hki, hka, owned, Cfg.part_lkIns]
  | destroy a R pr hd ha hj =>
    refine ⟨(hi a).1.symm, ?_, ?_, ?_⟩
    · simp [Function.update_of_ne (hi a).1.symm, owned, Cfg.part_lkDel]
    · rw [Function.update_self, hp, token hd rfl]
      simpa [owned, Cfg.part, ha, LockE.part] using hj.1
    · intro k hka hki
      simp [hki, hka, owned, Cfg.part_lkDel]

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
private theorem env_update (σ : Cfg A S W F X) (g g' : Part A W F) :
    owned σ g' = Function.update (owned σ g) .env g'.1 := by
  unfold owned
  rw [Cfg.part_env σ g g', update_fst]

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
theorem observer_moves {m : MvLbl A W F X} (h : Move sem σ g m σ' g')
    (hr : observerRoute σ m = some r) : r.Moves (owned σ g) (owned σ' g') := by
  cases h with
  | quiet => cases hr
  | node act _ =>
    have plain : ∀ l : Pool.Lbl A W F, l.plain →
        observerRoute σ (.node l) = some (tableRoute .env l) := by
      intro l hl
      cases l <;> first | rfl | exact hl.elim
    rw [env_update _ g g']
    have hi : ∀ a : A, Slot.env ≠ .lock a ∧ Slot.env ≠ .ent a := by simp
    cases act with
    | fork a Q ha hj =>
      cases hr
      rw [token hj rfl]
      exact table ha hi rfl
    | stop a Q pq hj ha ht =>
      simp [observerRoute, ha] at hr
      subst r
      exact table ht hi (token hj rfl)
    | gone a Q pq hj ha _ =>
      simp [observerRoute, ha] at hr
      subst r
      rw [← token hj rfl]
      exact (Function.update_eq_self .env (owned σ g)).symm
    | node hl ht =>
      rw [plain _ hl, Option.some.injEq] at hr
      subst r
      exact table ht hi rfl
  | @cont _ t x p p' ho hj hg =>
    cases hr
    have htok : (σ.tokPart t).1 = emp := by cases h : σ.tok.val t <;> simp [Cfg.tokPart, h, runTok]
    refine ⟨by simp, by simp [owned, Cfg.part_dropTok, Cfg.part_dropOut], ?_, ?_⟩
    · change Join g.1 (owned σ g (.out t)) g'.1
      rw [owned, Cfg.part_out_of ho, ← token hj htok]
      exact hg.1
    · intro k hko hke
      by_cases hk : k = .tok t
      · subst k
        rw [owned, Cfg.part_dropTok, Function.update_self]
        exact htok.symm
      · rw [env_update _ g g', Function.update_of_ne hke]
        simp [owned, Cfg.part_dropTok, Cfg.part_dropOut, hk, hko]

variable {t a : A} {B N : Finset A}

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
private theorem table_thread {c c' : Tree (thrSigF A F S).R X}
    (ht : σ.pool.val t = some (c, p)) (h : TAct sem σ.toTbl p l T p') :
    (tableRoute (.thr t) l).Moves (owned σ g) (owned ((σ.withTbl T).setThr t c' p') g) := by
  unfold owned
  rw [Cfg.part_setThr, update_fst]
  exact table h (by simp) (congrArg Prod.fst (Cfg.part_thr_of ht))

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem thread_moves (s : Step M sem σ g t B N σ') (hf : FitsAt sem σ g z)
    (hn : B = ∅ ∨ B = {a}) (hr : threadRoute σ t a = some r) :
    r.Moves (owned σ g) (owned σ' g) := by
  cases s with
  | base hp _ _ _ _ => simp [threadRoute, hp, Tree.elim_node] at hr
  | join hp h | acquire hp h | release hp h | destroy hp h | detach hp h =>
    simp [threadRoute, hp, Tree.elim_node] at hr
    subst r
    exact table_thread hp h
  | newlock hp h =>
    simp at hn
    subst a
    simp [threadRoute, hp, Tree.elim_node] at hr
    subst r
    exact table_thread hp h
  | fork hp _ _ hj ha _ act _ _ =>
    simp at hn
    obtain rfl := hn.symm
    cases act with
    | fork _ _ he hh =>
      simp [threadRoute, hp, Tree.elim_node] at hr
      subst r
      have swap : ∀ c p T, (σ.setThr a c p).withTbl T = (σ.withTbl T).setThr a c p :=
        fun _ _ _ => rfl
      rw [swap]
      have ne : t ≠ a := fun eq => ha (eq ▸ FMap.mem_dom_of_eq_some hp)
      refine ⟨by simp [ne], by simp [owned, Cfg.part, FMap.not_mem_dom_iff.mp ha], ?_, ?_⟩
      · simpa [owned, Cfg.part_setTok, Cfg.part_setThr, Cfg.part_thIns,
          Cfg.part_thr_of hp, ne.symm, token hh rfl] using hj.1
      · intro k hkt hka
        by_cases htok : k = .tok a
        · subst k
          cases h : σ.tok.val a <;> simp [owned, Cfg.part, Cfg.tokPart, Cfg.setTok, h, runTok]
        · by_cases hent : k = .ent a
          · subst k
            simp [owned, Cfg.part, Cfg.setTok, Cfg.setThr, Cfg.withTbl, Tbl.thIns, he, ThrE.part]
          · simp [owned, Cfg.part_setTok, Cfg.part_setThr, Cfg.part_thIns, hkt, hka, htok, hent]
  | stop hp htok hth _ =>
    simp [threadRoute, hp, Tree.elim_node, hth] at hr
    subst r
    refine ⟨by simp, by simp [owned, Cfg.part, hth, ThrE.part], ?_, ?_⟩
    · simp [owned, Cfg.part_dropTok, Cfg.part_dropThr, Cfg.part_thIns, Cfg.part_thr_of hp,
        ThrE.part, join_emp]
    · intro k hkt hke
      by_cases hk : k = .tok t
      · subst k
        simp [owned, Cfg.part_dropTok, Cfg.part_tok_of htok, runTok]
      · simp [owned, Cfg.part_dropTok, Cfg.part_dropThr, Cfg.part_thIns, hk, hkt, hke]
  | stopRest hp htok _ hth hj =>
    simp [threadRoute, hp, Tree.elim_node, hth] at hr
    subst r
    refine ⟨by simp, by simp [owned, Cfg.part_dropTok, Cfg.part_setRest, Cfg.part_dropThr], ?_, ?_⟩
    · simpa [owned, Cfg.part, hp, Cfg.dropTok, Cfg.setRest] using join_comm hj.1
    · intro k hkt hkr
      by_cases hk : k = .tok t
      · subst k
        simp [owned, Cfg.part_dropTok, Cfg.part_tok_of htok, runTok]
      · simp [owned, Cfg.part_dropTok, Cfg.part_setRest, Cfg.part_dropThr, hk, hkt, hkr]
  | ret hp =>
    simp [threadRoute, hp, Tree.elim_ret] at hr
    subst r
    have ho := FMap.not_mem_dom_iff.mp (Finset.disjoint_left.mp hf.out (FMap.mem_dom_of_eq_some hp))
    refine ⟨by simp, by simp [owned, Cfg.part, ho], ?_, ?_⟩
    · simp [owned, Cfg.part_putOut, Cfg.part_dropThr, Cfg.part_thr_of hp, join_emp]
    · intro k hkt hko
      simp [owned, Cfg.part_putOut, Cfg.part_dropThr, hkt, hko]

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
theorem outside (hi : i ∉ σ.slots) : owned σ g i = emp := by
  cases i <;> simp [FMap.not_mem_dom_iff] at hi
  all_goals simp [owned, Cfg.part, Cfg.tokPart, hi]

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
theorem product {s : Finset (Slot A)} (h : BigJoin (σ.part g) s z) : BigJoin (owned σ g) s z.1 :=
  h.map Prod.fst rfl (fun _ _ _ hj => hj.1)

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
private theorem enlarge (h : BigJoin (σ.part g) σ.slots z) (s : Finset (Slot A)) :
    BigJoin (owned σ g) (s ∪ σ.slots) z.1 := by
  induction s using Finset.induction_on with
  | empty => simpa using product h
  | insert j s _ ih =>
    rw [Finset.insert_union]
    by_cases hj : j ∈ s ∪ σ.slots
    · rwa [Finset.insert_eq_of_mem hj]
    · exact .insert hj ih (by rw [outside (fun hm => hj (Finset.mem_union_right s hm))]
                              exact join_comm (join_emp _))

omit [Infinite A] in
private theorem collect_eq {s : Finset (Slot A)} {i j : Slot A} {f f' : Slot A → W} {w w' : W}
    (hf : BigJoin f s w) (hg : BigJoin f' s w') (hi : i ∈ s) (hj : j ∈ s)
    (h : (Transfer.collect i j).Moves f f') : w = w' := by
  obtain ⟨hne, hem, hab, heq⟩ := h
  obtain ⟨e, E, he, hb, _, ha⟩ := hf.take2 hj hi hne.symm
  obtain ⟨ab, hj', hz⟩ := join_assoc' ha hb
  rw [join_func hj' hab] at hz
  have he' : BigJoin f' ((s.erase j).erase i) e := he.congr fun k hk =>
    (heq k (Finset.ne_of_mem_erase hk) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))).symm
  have hh : Join (f' i) e e := hem ▸ join_comm (join_emp _)
  exact (BigJoin.of_take hj (BigJoin.of_take (Finset.mem_erase.mpr ⟨hne, hi⟩) he' hh) hz).func hg

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
theorem conserved {z' : Part A W F} (h : r.Moves (owned σ g) (owned σ' g'))
    (h₁ : BigJoin (σ.part g) σ.slots z) (h₂ : BigJoin (σ'.part g') σ'.slots z') : z.1 = z'.1 := by
  have pad (u : Finset (Slot A)) :
      BigJoin (owned σ g) (u ∪ σ.slots ∪ σ'.slots) z.1 ∧
      BigJoin (owned σ' g') (u ∪ σ.slots ∪ σ'.slots) z'.1 :=
    ⟨by rw [Finset.union_right_comm]; exact enlarge h₁ _, enlarge h₂ _⟩
  cases r with
  | keep =>
    change owned σ g = owned σ' g' at h
    obtain ⟨hx, hy⟩ := pad ∅
    rw [h] at hx
    exact hx.func hy
  | collect i j =>
    obtain ⟨hx, hy⟩ := pad {i, j}
    exact collect_eq hx hy (by simp) (by simp) h
  | publish i j =>
    obtain ⟨hx, hy⟩ := pad {i, j}
    have hr : (Transfer.collect j i).Moves (owned σ' g') (owned σ g) :=
      ⟨h.1.symm, h.2.1, join_comm h.2.2.1, fun k hj hi => (h.2.2.2 k hi hj).symm⟩
    exact (collect_eq hy hx (by simp) (by simp) hr).symm

end SSA.RAOpenRuns.Proofs
