module

public import Silmaril.Proofs.SSA.Refinement.RunBind.Projection
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms

/-! A pool and its two projections at a common reservation.
Uses Neel Krishnaswami's live stop and outbox tests from *ssa-v2*. -/

@[expose] public section

namespace SSA.Refinement.RunBind.Proofs

open Nom SepAlg Pool LocalOutcomes
open scoped ProdAlg

universe u

variable {A W F X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] [Nominal A Y] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Pool.Env A W F Y} {d : X → Tree (thrSigF A F S).R Y}
  {K K' : Finset A} {q q' : E.Q} {σ σ' l r l' r' : Cfg A S W F Y} {τ : Cfg A S W F X}
  {t : A} {Mid : Finset A → Set (X × Part A W F)} {Post : Finset A → Set (Y × Part A W F)}
  {Sp : Finset A → Set (Part A W F)}

/-- The fixed-environment suffix of a run-validity premise. -/
def Future (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F Y)
    (Post : Finset A → Set (Y × Part A W F)) (Sp : Finset A → Set (Part A W F)) (t : A)
    (u : Finset A × Cfg A S W F Y × E.Q) : Prop :=
  ∀ v, (sys M sem E).Reach u v → OkAt M sem Post Sp t v.1 v.2.1

omit [∀ k, Nominal A (S.Arg k)] [Nominal A Y] in
theorem Future.after {u v : Finset A × Cfg A S W F Y × E.Q}
    (h : Future M sem E Post Sp t u) (hr : (sys M sem E).Reach u v) :
    Future M sem E Post Sp t v :=
  fun _ hv => h _ (hr.trans hv)

omit [∀ k, Nominal A (S.Arg k)] [Nominal A Y] in
theorem Future.now {u : Finset A × Cfg A S W F Y × E.Q}
    (h : Future M sem E Post Sp t u) : OkAt M sem Post Sp t u.1 u.2.1 :=
  h _ (.refl _)

omit [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] [Nominal A X] [Nominal A Y] in
theorem empty_out (h : PRel (Cont d) NoRes τ l) : l.out.dom = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨v, hv⟩ := FMap.mem_dom_iff.mp hs
  obtain ⟨_, _, hn, _⟩ := h.out.right hv
  exact hn

omit [DecidableEq A] [Infinite A] in
private theorem complement {V : Type u} {a b c f g : FMap A V}
    (h : Mix a b c) (j : Mix a f g) (e : c.dom = f.dom) : b.dom = g.dom := by
  ext s
  constructor
  · intro hs
    rcases j.mem_dom.mp (h.dom_left hs) with hf | hg
    · exact (Finset.disjoint_left.mp h.disjoint hs (e.symm ▸ hf)).elim
    · exact hg
  · intro hs
    rcases h.mem_dom.mp (j.dom_right hs) with hb | hc
    · exact hb
    · exact (Finset.disjoint_left.mp j.disjoint (e ▸ hc) hs).elim

omit [DecidableEq A] [Infinite A] in
private theorem at_left {V : Type u} {a b c : FMap A V} {s : A} {v : V}
    (h : Mix a b c) (hv : a.val s = some v) (hm : s ∈ b.dom) : b.val s = some v := by
  obtain ⟨x, hx⟩ := FMap.mem_dom_iff.mp hm
  exact hx.trans ((h.left hx).symm.trans hv)

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A Y] in
private theorem aligned {a : Option A} {m n m' n' : Cfg A S W F Y}
    (h : Split σ l r) (j : Split σ m n) (he : r.pool.dom = m.pool.dom) (hn : n.out.dom = ∅)
    (hl : l.out.dom = ∅) (h' : Split σ' l' r') (j' : Split σ' m' n') (hl' : l'.out.dom = ∅)
    (u : Update a l r l' r') (v : Update a m n m' n') :
    r'.pool.dom = m'.pool.dom ∧ n'.out.dom = ∅ := by
  cases a with
  | none =>
    exact ⟨by rw [u.2.1, v.1, he], Finset.subset_empty.mp (hn ▸ v.2.2)⟩
  | some s =>
    rcases u with ⟨hs, rfl⟩ | ⟨hs, el, _⟩
    · rcases v with ⟨ht, _⟩ | ⟨_, em, eo⟩
      · exact (Finset.disjoint_left.mp h.pool.disjoint hs (he.symm ▸ ht)).elim
      · have eq := complement h.out.symm j.out.symm (hl.trans hn.symm)
        exact ⟨by rw [em, he], (complement h'.out j'.out (by rw [eo, eq])).symm.trans hl'⟩
    · rcases v with ⟨_, rfl⟩ | ⟨ht, _⟩
      · exact ⟨complement h'.pool.symm j'.pool.symm (by rw [el, complement h.pool j.pool he]), hn⟩
      · exact (Finset.disjoint_left.mp j.pool.disjoint (he ▸ hs) ht).elim

/-- The second unit starts only once. It owns the continuation's
descendants and all results. The first unit may keep running. -/
def Second (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F Y)
    (Post : Finset A → Set (Y × Part A W F)) (Sp : Finset A → Set (Part A W F)) (t : A)
    (K : Finset A) (σ l r : Cfg A S W F Y) (q : E.Q) : Prop :=
  (r.pool.dom = ∅ ∧ r.out.dom = ∅) ∨
    (t ∉ l.pool.dom ∧ ∃ m n g, Split σ m n ∧ BigJoin (n.part (E.part q)) n.slots g ∧
      r.pool.dom = m.pool.dom ∧ n.out.dom = ∅ ∧
      Future M sem (E.beside M sem (fun _ => True)) Post Sp t (K, m, (n, g, q)))

omit [Nominal A Y] in
private theorem Second.advance {act : Option A}
    (k : Second M sem E Post Sp t K σ l r q) (h : Split σ l r) (hl : l.out.dom = ∅)
    (proj : Projects M sem E act (K, σ, q) (K', σ', q'))
    (h' : Split σ' l' r') (hl' : l'.out.dom = ∅) (u : Update act l r l' r')
    (keep : t ∈ l'.pool.dom → t ∈ l.pool.dom) : Second M sem E Post Sp t K' σ' l' r' q' := by
  rcases k with ⟨hp, ho⟩ | ⟨ht, m, n, g, j, prod, he, hn, fut⟩
  · left
    cases act with
    | none => exact ⟨by rw [u.2.1, hp], Finset.subset_empty.mp (ho ▸ u.2.2)⟩
    | some s =>
      rcases u with ⟨_, rfl⟩ | ⟨hs, _⟩
      · exact ⟨hp, ho⟩
      · exact (Finset.notMem_empty s (hp ▸ hs)).elim
  · obtain ⟨m', n', g', j', prod', tr, v⟩ := proj m n g j prod
    obtain ⟨he', hn'⟩ := aligned h j he hn hl h' j' hl' u v
    exact Or.inr ⟨fun hs => ht (keep hs), m', n', g', j', prod', he', hn',
      fut.after (.single tr)⟩

omit [Nominal A X] [Nominal A Y] in
theorem combined (h : Split σ l r) (rel : PRel (Cont d) NoRes τ l) (nr : NoReturn τ)
    (old : OkAt M sem Mid Sp t K τ) (k : Second M sem E Post Sp t K σ l r q) :
    OkAt M sem Post Sp t K σ := by
  have reflect : ∀ s (a : (thrSigF A F S).Act) κ p,
      l.pool.val s = some (Tree.node a κ, p) →
      ∃ κ', τ.pool.val s = some (Tree.node a κ', p) := by
    intro s a κ p hc
    obtain ⟨b, hb, _⟩ := rel.thr' hc
    obtain ⟨κ', rfl, _⟩ := (same_head rel nr hc hb (Tree.bot_ne_node a κ).symm).flip.node_inv
    exact ⟨κ', hb⟩
  constructor
  · rintro ⟨s, c, p, hc, hf⟩
    rcases h.pool.cases hc with ⟨hl, _⟩ | ⟨hr, _⟩
    · obtain ⟨a, κ, rfl, bad⟩ := thrFault_iff.mp hf
      obtain ⟨κ', hb⟩ := reflect s a κ p hl
      rw [← h.tok_left (FMap.mem_dom_of_eq_some hl), rel.tok] at bad
      exact old.nofault ⟨s, _, p, hb, thrFault_iff.mpr ⟨a, κ', rfl, bad⟩⟩
    · have hm := FMap.mem_dom_of_eq_some hr
      rcases k with ⟨hp, _⟩ | ⟨_, m, n, g, j, _, he, _, fut⟩
      · exact Finset.notMem_empty s (hp ▸ hm)
      · have hs := he ▸ hm
        rw [← j.tok_left hs] at hf
        exact fut.now.nofault ⟨s, c, p, at_left j.pool hc hs, hf⟩
  · intro s y p ho
    rcases k with ⟨_, hp⟩ | ⟨_, m, n, g, j, _, _, hn, fut⟩
    · have hm := h.out.mem_dom.mp (FMap.mem_dom_of_eq_some ho)
      simp [empty_out rel, hp] at hm
    · rcases j.out.cases ho with ⟨hm, _⟩ | ⟨hs, _⟩
      · exact fut.now.out s y p hm
      · exact (Finset.notMem_empty s (hn ▸ FMap.mem_dom_of_eq_some hs)).elim
  · intro κ p hc
    rcases h.pool.cases hc with ⟨hl, _⟩ | ⟨hr, _⟩
    · obtain ⟨κ', hb⟩ := reflect t _ κ p hl
      exact old.stop κ' p hb
    · have hm := FMap.mem_dom_of_eq_some hr
      rcases k with ⟨hp, _⟩ | ⟨_, m, n, g, j, _, he, _, fut⟩
      · exact (Finset.notMem_empty t (hp ▸ hm)).elim
      · exact fut.now.stop κ p (at_left j.pool hc (he ▸ hm))

omit [∀ k, Nominal A (S.Arg k)] [Nominal A Y] in
theorem principal {u v : Finset A × Cfg A S W F Y × E.Q}
    (h : (sys M sem E).tr u v) (ht : t ∈ u.1) (live : t ∈ v.2.1.pool.dom) :
    t ∈ u.2.1.pool.dom ∧ v.2.1.tok.val t = u.2.1.tok.val t := by
  rcases h with st | ⟨acc, mv⟩
  · cases st with
    | mk fit step fresh =>
      have hn := Finset.disjoint_right.mp fresh (Finset.mem_union_left _ ht)
      exact ⟨(Finset.mem_union.mp (step.pool_dom live)).resolve_right hn, step.tok_of hn live⟩
  · cases mv with
    | mk fit env move fit' fresh =>
      have hs := move.ids.1 ▸ live
      exact ⟨hs, move.tok_of fit.out hs⟩

variable [MulAction (FinPerm A) E.Q]

/-- Inductive invariant before and after the root's return. -/
def Invariant (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F Y)
    [MulAction (FinPerm A) E.Q] (d : X → Tree (thrSigF A F S).R Y)
    (Mid : Finset A → Set (X × Part A W F)) (Post : Finset A → Set (Y × Part A W F))
    (Sp : Finset A → Set (Part A W F)) (t : A) (K : Finset A) (σ : Cfg A S W F Y)
    (q : E.Q) (τ : Cfg A S W F X) : Prop :=
  ∃ l r g, PRel (Cont d) NoRes τ l ∧ Split σ l r ∧ BigJoin (r.part (E.part q)) r.slots g ∧
    Known (E.resume M sem d (fun _ => True)) K τ (r, g, q) ∧
    Future M sem (E.resume M sem d (fun _ => True)) Mid Sp t (K, τ, (r, g, q)) ∧
    Second M sem E Post Sp t K σ l r q

theorem advance (hw : NomSepAlg.W1 A W) (hn : Known E K σ q) (ht : t ∈ K)
    (h : Invariant M sem E d Mid Post Sp t K σ q τ) (nr : NoReturn τ)
    (tr : (sys M sem E).tr (K, σ, q) (K', σ', q')) :
    ∃ τ', Invariant M sem E d Mid Post Sp t K' σ' q' τ' := by
  obtain ⟨l, r, g, rel, sp, prod, names, old, k⟩ := h
  obtain ⟨act, proj⟩ := projects hw hn (combined sp rel nr old.now k).nofault tr
  obtain ⟨l', r', g', sp', prod', tr', u⟩ := proj l r g sp prod
  obtain ⟨τ', rel', tr₀⟩ := unbind rel nr tr'
  exact ⟨τ', l', r', g', rel', sp', prod', Known.reach hw (.single tr₀) names,
    old.after (.single tr₀), k.advance sp (empty_out rel) proj sp' (empty_out rel') u
      (fun hs => (principal tr' ht hs).1)⟩

end SSA.Refinement.RunBind.Proofs
