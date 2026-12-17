module

public import Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThruOrder.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms
public import Silmaril.SSA.PoolTraces.History.Thms

/-! A local action cannot claim an absent heap cell at an old name.
Independent proof for Neel Krishnaswami's SC pools. -/

public section
namespace SSA.LoopConversion.HeapCoverage.Proofs

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A F X : Type} [DecidableEq A] [Infinite A] {S : ActSig}
  [Nominal A F] [Nominal A X] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {sem : F → Set (Part A (Heap A) F)}
  {E : Pool.Env A (Heap A) F X} [MulAction (FinPerm A) E.Q]
  {T : Tbl A (Heap A) F} {t : A} {o : Option F} {k : Tok A F}
  {D U : Finset A} {q : E.Q}

theorem domain_step {a : S.Act} {h h' : Heap A} {B : Finset A} {b : S.Ret a.kind}
    (locality : M.LocalAct a) (step : M.ActStep a h B b h') (fresh : Disjoint B (supp a)) :
    h'.dom ⊆ h.dom ∪ B := by
  intro l hit
  by_contra bad
  rw [Finset.mem_union, not_or] at bad
  let g := Heap.single l (.num 0)
  have hj : Join h g (h.union g) := Heap.join_iff.mpr ⟨by simpa [g, Heap.single_dom] using bad.1, rfl⟩
  have hd : Disjoint B (supp g) := by simpa [g, Heap.supp_single, Val.supp_num] using bad.2
  obtain ⟨O, eq, mem, sub, dis⟩ := step
  obtain ⟨_, _, out, _⟩ := locality.move (by rw [eq]; simp) (join_emp h) eq mem sub fresh dis
    (join_emp h') hj hd
  exact Finset.disjoint_left.mp (Heap.join_iff.mp out).1 hit (by simp [g, Heap.single_dom])

/-- The base tree is either still running or has put its result in the outbox. -/
@[expose] noncomputable def waiting (T : Tbl A (Heap A) F) (t : A) (o : Option F) (k : Tok A F)
    (c : Tree S.R X ⊕ X) (h : Heap A) : Cfg A S (Heap A) F X :=
  match c with
  | .inl b => Cfg.one T t b.thrF (h, k) o
  | .inr x => V54a6cc9d.SC.Pool.Cfg.done T t x (h, k) o

variable {c : Tree S.R X ⊕ X} {h : Heap A}

theorem step_waiting (hl : ∀ a, M.LocalAct a) (known : Known E D (waiting T t o k c h) q)
    {v : Finset A × Cfg A S (Heap A) F X × E.Q}
    (mv : (sys M sem E).step (D, waiting T t o k c h, q) v) :
    ∃ c' h', v.2.1 = waiting T t o k c' h' ∧ h'.dom ∩ D ⊆ h.dom := by
  cases mv with
  | @mk _ _ _ _ i B N _ _ st fresh =>
    cases c with
    | inr x =>
      have hit := st.mem_pool
      rw [waiting, V54a6cc9d.SC.Pool.Cfg.done, one_done_pool] at hit
      simp at hit
    | inl b =>
      obtain rfl : i = t := Finset.mem_singleton.mp st.mem_pool
      have sup := (Cfg.supports_thr known.pool (FMap.val_single_self ..)).2.1
      rw [waiting] at st
      rcases Tree.cases b with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
      · rw [Tree.thrF_bot] at st
        exact (st.not_bot (FMap.val_single_self ..)).elim
      · rw [Tree.thrF_ret] at st
        exact ⟨.inr y, h, (st.ret_inv (FMap.val_single_self ..)).2.2, Finset.inter_subset_left⟩
      · rw [Tree.thrF_node] at sup st
        obtain ⟨g, z, y, w, h', _, hj, act, hj', _, rfl⟩ := st.base_inv (FMap.val_single_self ..)
        refine ⟨.inl (κ y), h', by rw [Cfg.one_setThr']; rfl, ?_⟩
        have arg := Tree.supports_node_arg sup
        have sub : supp a ⊆ D := by rw [ActSig.supp_act]; exact supp_subset arg
        have bound := domain_step (hl a) act (fresh.mono_right (sub.trans Finset.subset_union_left))
        intro l hit
        obtain ⟨new, old⟩ := Finset.mem_inter.mp hit
        have inW : l ∈ w.dom := by rw [Heap.join_dom hj']; exact Finset.mem_union_left _ new
        have inZ := (Finset.mem_union.mp (bound inW)).resolve_right
          (Finset.disjoint_right.mp fresh (Finset.mem_union_left _ old))
        rw [Heap.join_dom hj.1] at inZ
        exact (Finset.mem_union.mp inZ).resolve_right (Finset.disjoint_left.mp (Heap.join_iff.mp hj').1 new)

@[expose] noncomputable def blank (S : ActSig) (X : Type) (T : Tbl A (Heap A) F) :
    Cfg A S (Heap A) F X :=
  ⟨T, FMap.empty, FMap.empty, FMap.empty, emp⟩

@[expose] noncomputable def hole (S : ActSig) (X : Type) (T : Tbl A (Heap A) F)
    (t : A) (o : Option F) (k : Tok A F) : Cfg A S (Heap A) F X :=
  Cfg.one T t ⊥ (emp, k) o

variable {g : Part A (Heap A) F}

omit [Nominal A X] [∀ j, Nominal A (S.Arg j)] in
theorem fits_waiting : Fits sem (waiting T t o k c h) g ↔
    ∃ z, FitsAt sem (hole S X T t o k) g z ∧ Disjoint h.dom z.1.dom := by
  have live (b : Tree (thrSigF A F S).R X) :
      Fits sem (Cfg.one T t b (h, k) o) g ↔
        ∃ z, FitsAt sem (hole S X T t o k) g z ∧ Disjoint h.dom z.1.dom := by
    let σ := Cfg.one T t b (h, k) o
    have eq : σ.hole t k = hole S X T t o k := Cfg.one_hole ..
    constructor
    · rintro ⟨_, fit⟩
      obtain ⟨z, fit', j, _⟩ := fit.hole (FMap.val_single_self ..)
      exact ⟨z, eq ▸ fit', (Heap.join_iff.mp j).1⟩
    · rintro ⟨z, fit, dj⟩
      rw [← eq] at fit
      exact ⟨_, fit.fill (FMap.val_single_self ..) (Heap.join_iff.mpr ⟨dj, rfl⟩)⟩
  cases c with
  | inl b => exact live b.thrF
  | inr x =>
    rw [← live (Tree.ret x)]
    let σ := Cfg.one T t (Tree.ret x : Tree (thrSigF A F S).R X) (h, k) o
    have hit : σ.pool.val t = some (Tree.ret x, (h, k)) := FMap.val_single_self ..
    exact ⟨fun ⟨z, f⟩ => ⟨z, ((Unret.refl σ).ret hit (by simp) rfl).fitsAt f⟩,
      (Step.ret (M := ⟨fun _ _ => none⟩) hit).fits⟩

theorem waiting_known (kn : Known E D (waiting T t o k c h) q) : h.dom ⊆ D := by
  have sub : supp (𝔸 := A) (h, k) ⊆ D := by
    cases c with
    | inl b => exact (Cfg.supports_thr kn.pool (FMap.val_single_self ..)).2.2
    | inr y => exact (Cfg.supports_out kn.pool one_done_out).2.2
  rw [supp_prod] at sub
  exact (Heap.dom_subset_supp h).trans (Finset.subset_union_left.trans sub)

end SSA.LoopConversion.HeapCoverage.Proofs
