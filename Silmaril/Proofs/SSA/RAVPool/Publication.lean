module

public import Silmaril.Proofs.SSA.RAVPool.Laws
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolUnframe.Thms

public section

namespace SSA.RAV.OpenPool.Proofs

open Pool Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W U F X : Type} [NomSepAlg A W] [NomSepAlg A U] [Nominal A F] [Nominal A X]
  {M : Machine A S W}
  {H : Over M U} {sem : F → Set (Part A W F)}
  {s s' : Cfg A S W F X} {g : Part A W F}
  {r r' : Store A U} {D B N : Finset A} {l t : A}

private def Returns (s : Cfg A S W F X) : Prop :=
  ∀ t c p, s.pool.val t = some (c, p) → ∃ x, c = Tree.ret x

omit [Nominal A X] in
private theorem untouched (hr : Returns s) (hn : Next H sem s g t r B N s' r') :
    Returns s' ∧ r' (.lock l) = r (.lock l) := by
  cases hn with
  | base ht _ _ _ _ _ _ _ _ =>
    obtain ⟨x, he⟩ := hr _ _ _ ht
    exact (Tree.ret_ne_node x _ _ he.symm).elim
  | control hs hc hh =>
    cases hc with
    | node ht _ =>
      obtain ⟨x, he⟩ := hr _ _ _ ht
      exact (Tree.ret_ne_node x _ _ he.symm).elim
    | ret ht =>
      obtain ⟨_, _, rfl⟩ := hs.ret_inv ht
      cases hh
      refine ⟨?_, by simp⟩
      intro i c p he
      change (s.pool.erase t).val i = _ at he
      by_cases h : i = t
      · simp [h] at he
      · exact hr i c p (by simpa [h] using he)

omit [Nominal A X] in
private theorem unchanged {x y : State S (Pool.Env.still X g) U} (hr : Returns x.1.2.1)
    (h : (system H sem (Pool.Env.still X g)).Reach x y) :
    Returns y.1.2.1 ∧ y.2 (.lock l) = x.2 (.lock l) := by
  induction h with
  | refl => exact ⟨hr, rfl⟩
  | tail _ h ih =>
    rcases h with ⟨_, hs, _⟩ | ⟨_, _, hm, _⟩
    · cases hs with
      | mk _ hn _ =>
        obtain ⟨ha, hb⟩ := untouched (l := l) ih.1 hn
        exact ⟨ha, hb.trans ih.2⟩
    · cases hm with | mk _ h _ _ _ _ => exact h.elim

omit [Nominal A X] in
theorem return_lock {T : Tbl A W F} {p : Part A W F} {x : X} {o : Option F}
    {y : State S (Pool.Env.still X g) U}
    (h : (system H sem (Pool.Env.still X g)).Reach
      ((D, Cfg.one T t (Tree.ret x) p o, PUnit.unit), r) y) :
    y.2 (.lock l) = r (.lock l) := by
  refine (unchanged (l := l) ?_ h).2
  intro i c q hi
  by_cases he : i = t
  · subst i
    have e := (FMap.val_single_self _ _).symm.trans hi
    exact ⟨x, (Prod.mk.inj (Option.some.inj e)).1.symm⟩
  · simp [Cfg.one, he] at hi

variable {E : Pool.Env A W F X} {q : E.Q}

omit [Nominal A X] in
private theorem perform {f : Flow A} (hf : Fits sem s (E.part q)) (hv : Valid H E ((D, s, q), r))
    (hs : Step M sem s (E.part q) t ∅ N s') (hc : Control s t ∅ f) (hn : f ≠ .quiet)
    (ha : Route f (footprint s (E.part q)) (footprint s' (E.part q))) :
    ∃ K r', (system H sem E).step ((D, s, q), r) ((K, s', q), r') ∧ Transfer f r r' := by
  obtain ⟨z, hz⟩ := hf
  obtain ⟨r', hu, hr⟩ := realize hv ha (fun e => (hn e).elim)
  exact ⟨_, r', ⟨hv, .mk hz (.control hs hc hu) (Finset.disjoint_empty_left _),
    mono hr (Finset.subset_union_left.trans Finset.subset_union_left)⟩, hu⟩

omit [Nominal A X] in
theorem publish {x : X} {cl : LCell F} {p p₀ w : Part A W F}
    (hf : Fits sem s (E.part q)) (hv : Valid H E ((D, s, q), r))
    (ht : s.pool.val t = some (acquireN l (releaseN l (Tree.ret x)), p))
    (hh : cl.held = false) (hj : Join p₀ (SSA.cell W l cl) p)
    (hl : s.lk.val l = some (cl.fml, .free w)) :
    ∃ K r', (system H sem E).SReach ((D, s, q), r) ((K, (s.dropThr t).putOut t x p, q), r') ∧
      r' (.lock l) = ((r (.lock l)).1, (r (.thr t)).2 ⊔ (r (.lock l)).2) ∧
      r' (.out t) = ((r (.thr t)).1, (r (.thr t)).2 ⊔ (r (.lock l)).2) := by
  obtain ⟨z, hz⟩ := hf
  obtain ⟨_, _, p₁, _, _, ha⟩ := hz.acquire ht hh hj hl
  let s₁ := (s.withTbl (s.toTbl.lkIns l (cl.fml, .held))).setThr t (releaseN l (Tree.ret x)) p₁
  have st₁ : Step M sem s (E.part q) t ∅ (supp w) s₁ := .acquire ht ha
  obtain ⟨D₁, r₁, h₁, tr₁⟩ := perform ⟨z, hz⟩ hv st₁ (f := .take (.thr t) (.lock l))
    (.node ht rfl) (by simp) (threadTable ht ha)
  have v₁ : (r₁ (.thr t)).2 = (r (.thr t)).2 ⊔ (r (.lock l)).2 := by cases tr₁; simp
  obtain ⟨Q, hheld, he, _⟩ := Held.of_acquire ha hz.good
  rw [hl] at he
  obtain rfl : Q = cl.fml := (Prod.mk.inj (Option.some.inj he)).1.symm
  have ht₁ : s₁.pool.val t = some (releaseN l (Tree.ret x), p₁) := FMap.val_insert_self _ _ _
  have hl₁ : s₁.lk.val l = some (cl.fml, .held) := FMap.val_insert_self _ _ _
  have hb := hheld.release hl₁
  let s₂ := (s₁.withTbl (s₁.toTbl.lkIns l (cl.fml, .free w))).setThr t (Tree.ret x) p
  have st₂ : Step M sem s₁ (E.part q) t ∅ ∅ s₂ := .release ht₁ hb
  have hf₁ := st₁.fits ⟨z, hz⟩
  obtain ⟨D₂, r₂, h₂, tr₂⟩ := perform hf₁ h₁.2.2 st₂ (f := .send (.thr t) (.lock l))
    (.node ht₁ rfl) (by simp) (threadTable ht₁ hb)
  have v₂ : (r₂ (.lock l)).2 = (r₁ (.thr t)).2 ∧ (r₂ (.thr t)).2 = (r₁ (.thr t)).2 := by
    cases tr₂; simp
  have ht₂ : s₂.pool.val t = some (Tree.ret x, p) := FMap.val_insert_self _ _ _
  have hf₂ := st₂.fits hf₁
  obtain ⟨K, r', h₃, tr₃⟩ := perform hf₂ h₂.2.2 (.ret ht₂) (.ret ht₂) (by simp) (returnRoute hf₂ ht₂)
  -- Both splits of the acquired history have the same thread erasure,
  -- so the release restores the two actual histories.
  have j₁ : Join (r (.thr t)).1 (r (.lock l)).1 (r₁ (.thr t)).1 := by
    cases tr₁ with | take _ h => simpa using h
  have j₂ : Join (r₂ (.thr t)).1 (r₂ (.lock l)).1 (r₁ (.thr t)).1 := by
    cases tr₂ with | send _ _ h => simpa using h
  have sameThr : (r₂ (.thr t)).1 = (r (.thr t)).1 := by
    apply H.erase_split_unique j₂ j₁
    have ha := (h₂.2.2 (.thr t)).erase
    have hb := (hv (.thr t)).erase
    exact (ha.trans (congrArg Prod.fst (Cfg.part_thr_of ht₂))).trans
      (hb.trans (congrArg Prod.fst (Cfg.part_thr_of ht))).symm
  have sameLock : (r₂ (.lock l)).1 = (r (.lock l)).1 := by
    rw [sameThr] at j₂
    exact join_cancel (join_comm j₂) (join_comm j₁)
  have zero : (r' (.thr t)).1 = emp := by
    apply H.eq_emp_of_erase
    have h := (h₃.2.2 (.thr t)).erase
    change H.erase (r' (.thr t)).1 = footprint ((s₂.dropThr t).putOut t x p) (E.part q) (.thr t) at h
    simpa [putOut, dropThr] using h
  have last : r' (.lock l) = r₂ (.lock l) ∧ r' (.out t) = r₂ (.thr t) := by
    cases tr₃ with
    | @send _ _ _ m n _ _ hj =>
      have e : m = emp := by simpa using zero
      rw [e] at hj
      have eq : (r₂ (.thr t)).1 = n := join_func hj (join_comm (join_emp _))
      simp [← eq]
  have e : s₂.dropThr t = s.dropThr t := by
    unfold s₂ s₁
    simp [Cfg.dropThr, Cfg.setThr, Cfg.withTbl, Tbl.lkIns_lkIns, Tbl.lkIns_self hl]
    exact FMap.ext_val (funext fun a => by by_cases h : a = t <;> simp [h])
  rw [e] at h₃
  refine ⟨K, r', ((Relation.ReflTransGen.single h₁).tail h₂).tail h₃, ?_, ?_⟩
  · rw [last.1]; exact Prod.ext sameLock (v₂.1.trans v₁)
  · rw [last.2]; exact Prod.ext sameThr (v₂.2.trans v₁)

end SSA.RAV.OpenPool.Proofs
