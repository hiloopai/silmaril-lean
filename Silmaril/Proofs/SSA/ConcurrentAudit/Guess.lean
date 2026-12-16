module

public import Silmaril.SSA.ConcurrentAudit.Guess.Defs

/-! Direct steps and inversion for Neel Krishnaswami's example in
`notes/concurrent/model.md` §5.10. See `NOTICES/KrishnaswamiSSA`.
The one-thread shape argument adapts his `Thread/PoolUnbridgeRun`.
Here we cannot use its simulation, which assumes a named observer. -/

public section

namespace SSA.ConcurrentAudit.Guess.Proofs

open Nom SepAlg SSA.Std Pool
open scoped ProdAlg

noncomputable section
local instance : SepAlg (Tok ℕ F) := (inferInstance : NomSepAlg ℕ (Tok ℕ F)).toSepAlg

local instance : SepAlg (Part ℕ (Heap ℕ) (thr ℕ).Fml) :=
  (inferInstance : NomSepAlg ℕ (Part ℕ (Heap ℕ) F)).toSepAlg

private abbrev H := Heap ℕ
private abbrev C := Cfg ℕ S H F ℕ
private abbrev start := ({0, 2} : Finset ℕ)
private abbrev cell := Heap.single (0 : ℕ) (.num 0)

private theorem lookup (c : T) (h : H) :
    (one c h).pool.val 2 = some (Tree.thrF c, (h, emp)) :=
  FMap.val_single_self _ _

private theorem base {a : S.Act} {k : S.R a → T} {q : frames.Q} {b : S.R a}
    {h h' w w' : H} {B D : Finset ℕ} (j : Join h (frames.frame q) w)
    (hs : M.Step (Tree.op a) w B (Tree.ret b) w') (j' : Join h' (frames.frame q) w')
    (hd : Disjoint B (D ∪ supp w)) :
    ∃ D', sys.Reach (D, one (Tree.node a k) h, q) (D', one (k b) h', q) := by
  obtain ⟨O, y, he, hm, hb, -, hw, eq⟩ := Machine.step_op_iff.mp hs
  obtain rfl := Tree.ret_inj eq
  rcases a with ⟨i, v⟩
  let c : T := Tree.node ⟨i, v⟩ k
  have hf : FitsAt (thr ℕ).sem (one c h) (observer.part q) (w, emp) := fitsAt_one j
  have ht := lookup c h
  have hslot : Slot.thr 2 ∈ (one c h).slots := Cfg.thr_mem_slots.mpr (Finset.mem_singleton_self _)
  obtain ⟨e, he', -⟩ := hf.prod.take hslot
  have eh : e.1 = frames.frame q := one_rest_fst he'
  have hj := hf.thr_join ht he'
  rw [← eh] at j'
  unfold c at ht
  rw [Tree.thrF_node_mk] at ht
  have hact : M.ActStep ⟨i, v⟩ w B b w' := ⟨O, he, hm, hb, hw⟩
  have st := Step.base (M := M) (sem := (thr ℕ).sem) ht he' hj hact j'
  unfold one at st
  rw [Cfg.one_setThr'] at st
  exact ⟨_, Sys.Reach.step (EStep.mk hf st hd)⟩

private theorem quiet (D : Finset ℕ) (c : T) :
    ∃ D', sys.Reach (D, one c emp, false) (D', one c emp, true) := by
  have fit (q : frames.Q) : FitsAt (thr ℕ).sem (one c emp) (observer.part q)
      (frames.frame q, emp) := fitsAt_one (join_comm (join_emp _))
  have mv : observer.move false ∅ ∅ .quiet true true := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  exact ⟨_, Sys.Reach.move (b := true)
    (EMove.mk (fit false) mv (.quiet rfl) ⟨_, fit true⟩ (Finset.disjoint_empty_left _))⟩

private theorem finish {w : H} (j : Join cell (frames.frame true) w) (D : Finset ℕ) :
    ∃ D', sys.Reach (D, one (Tree.ret 1) cell, true) (D', done 1, true) := by
  have hf : FitsAt (thr ℕ).sem (one (Tree.ret 1) cell) (observer.part true) (w, emp) :=
    fitsAt_one j
  have ht := lookup (Tree.ret 1) cell
  rw [Tree.thrF_ret] at ht
  have st := Step.ret (M := M) (sem := (thr ℕ).sem) (g := observer.part true) ht
  unfold one at st
  rw [Cfg.one_dropThr_putOut] at st
  exact ⟨_, Sys.Reach.step (EStep.mk hf st (Finset.disjoint_empty_left _))⟩

theorem ends_before :
    Ends M (thr ℕ).sem observer {0, 2} (one before emp) false (done 1) true := by
  have hd : 1 ∉ start ∪ supp (frames.frame false) := by
    change 1 ∉ start ∪ supp (Heap.single (0 : ℕ) (.num 5))
    simp [start, Heap.supp_single, Val.supp_num]
  have hn := step_new_iff.mpr ⟨rfl, fun hi => hd (Finset.mem_union_right _ hi), rfl⟩
  have hj := join_comm (join_emp (frames.frame false))
  obtain ⟨d, hs⟩ := base (a := newA' ℕ) (k := fun x : ℕ => Tree.node addCell fun _ => Tree.ret x)
    hj hn hj (Finset.disjoint_singleton_left.mpr hd)
  obtain ⟨d', hm⟩ := quiet d (Tree.node addCell fun _ => Tree.ret 1)
  have room : 0 ∉ (frames.frame true).dom := by
    change 0 ∉ (Heap.single (1 : ℕ) (.num 7)).dom
    simp
  have hi := Heap.join_single room (.num 0)
  obtain ⟨d'', hs'⟩ := base (D := d') (a := addCell) (k := fun _ => Tree.ret 1)
    (join_comm (join_emp (frames.frame true)))
    (step_inhale_pt_iff.mpr ⟨hi, rfl⟩ : M.Step _ _ ∅ (Tree.ret PUnit.unit) _)
    (join_comm hi) (Finset.disjoint_empty_left _)
  obtain ⟨d₃, ht⟩ := finish (join_comm hi) d''
  exact ⟨rfl, d₃, ((hs.trans hm).trans hs').trans ht⟩

private theorem invert {a : S.Act} {k : S.R a → T} {q : frames.Q}
    {h : H} {σ : C} {t : ℕ} {B N : Finset ℕ}
    (st : Step M (thr ℕ).sem (one (Tree.node a k) h) (observer.part q) t B N σ) :
    ∃ w b w' h', Join h (frames.frame q) w ∧ M.ActStep a w B b w' ∧
      Join h' (frames.frame q) w' ∧ σ = one (k b) h' := by
  obtain rfl : t = 2 := Finset.mem_singleton.mp st.mem_pool
  rcases a with ⟨i, v⟩
  have ht := lookup (Tree.node ⟨i, v⟩ k) h
  rw [Tree.thrF_node_mk] at ht
  obtain ⟨e, z, b, w', h', he, hj, act, hj', -, eq⟩ := st.base_inv ht
  have e1 : e.1 = frames.frame q := one_rest_fst he
  unfold one at eq
  rw [Cfg.one_setThr'] at eq
  exact ⟨_, b, _, h', e1 ▸ hj.1, act, e1 ▸ hj', eq⟩

private theorem act_op {a : S.Act} {w w' : H} {B : Finset ℕ} {b : S.R a}
    (act : M.ActStep a w B b w') (hd : Disjoint B (supp a)) :
    M.Step (Tree.op a) w B (Tree.ret b) w' := by
  obtain ⟨O, hs, hm, hb, hw⟩ := act
  exact Machine.step_op_iff.mpr ⟨O, b, hs, hm, hb, hd, hw, rfl⟩

private theorem blocked {w w' : H} {B : Finset ℕ} {b : PUnit}
    (j : Join emp (frames.frame false) w) (act : M.ActStep addCell w B b w') : False := by
  obtain rfl : w = frames.frame false := join_func j (join_comm (join_emp _))
  have inside : 0 ∈ (frames.frame false).dom := mem_dom_single _ _
  have hd : Disjoint B (supp (𝔸 := ℕ) addCell) := by
    obtain ⟨O, -, -, -, hd⟩ := act
    apply hd.mono_right
    rw [ActSig.supp_act]
    refine (supp_ptF (0 : ℕ) (.num 0)).trans ?_
    rw [Val.supp_num, Finset.insert_empty]
    exact Finset.singleton_subset_iff.mpr (Heap.dom_subset_supp _ inside)
  exact (of_join_single (step_inhale_pt_iff.mp (act_op act hd)).1).2.1 inside

private def out (x : ℕ) (h : H) : C := .oneRet .nil 2 x (h, emp) none

/-- Once the inhale has passed, the frame can no longer move and
location 1 is in every whole heap from which new may choose. -/
private inductive Good : C → observer.Q → Prop
  | init (q) : Good (one after emp) q
  | fresh (h) : Good (one (Tree.node (newA' ℕ) Tree.ret) h) true
  | ret (x h) : x ≠ 1 → Good (one (Tree.ret x) h) true
  | sent (x h) : x ≠ 1 → Good (out x h) true

private theorem Good.step {σ σ' : C} {q : observer.Q} {t : ℕ} {B N : Finset ℕ}
    (hg : Good σ q) (hst : Step M (thr ℕ).sem σ (observer.part q) t B N σ') :
    Good σ' q := by
  cases hg with
  | init =>
    obtain ⟨w, b, w', h', j, act, -, rfl⟩ := invert hst
    cases q
    · exact (blocked j act).elim
    · exact .fresh _
  | fresh =>
    obtain ⟨w, x, w', h', j, act, -, rfl⟩ := invert hst
    have hd : Disjoint B (supp (𝔸 := ℕ) (newA' ℕ)) := by
      rw [supp_newA]
      exact Finset.disjoint_empty_right _
    have hx := (step_new_iff.mp (act_op act hd)).2.1
    refine .ret _ _ fun e => hx (e ▸ Heap.dom_subset_supp w ?_)
    exact mem_dom_left (join_comm j) (mem_dom_single _ _)
  | ret x h hx =>
    obtain rfl : t = 2 := Finset.mem_singleton.mp hst.mem_pool
    have ht := lookup (Tree.ret x) h
    rw [Tree.thrF_ret] at ht
    obtain ⟨-, -, eq⟩ := hst.ret_inv ht
    unfold one at eq
    rw [Cfg.one_dropThr_putOut] at eq
    exact eq.symm ▸ Good.sent x h hx
  | sent => exact (Finset.notMem_empty _ hst.mem_pool).elim

private theorem Good.next {u v : Finset ℕ × C × observer.Q}
    (hg : Good u.2.1 u.2.2) (tr : sys.tr u v) : Good v.2.1 v.2.2 := by
  rcases tr with hs | ⟨acc, hm⟩
  · cases hs with | mk _ st _ => exact hg.step st
  · cases hm with
    | mk _ mv h _ _ =>
      obtain ⟨⟨rfl, -, -, rfl⟩, -, rfl⟩ := mv
      cases h
      cases hg
      exact .init _

private theorem Good.reach {u v : Finset ℕ × C × observer.Q}
    (hg : Good u.2.1 u.2.2) (hr : sys.Reach u v) : Good v.2.1 v.2.2 := by
  induction hr with
  | refl => exact hg
  | tail _ ht ih => exact ih.next ht

private theorem Good.excludes {σ : C} {q : observer.Q} (hg : Good σ q)
    {p : Part ℕ H F} (h : σ.out.val 2 = some (1, p)) : False := by
  cases hg with
  | sent x h' hx =>
    change (FMap.single 2 (x, (h', emp))).val 2 = _ at h
    rw [FMap.val_single_self] at h
    exact hx (congrArg Prod.fst (Option.some.inj h))
  | init | fresh | ret => cases h

theorem excludes_after (D : Finset ℕ) {σ : Cfg ℕ S (Heap ℕ) F ℕ} {q : observer.Q}
    (e : Ends M (thr ℕ).sem observer D (one after emp) false σ q)
    (p : Part ℕ (Heap ℕ) F) : σ.out.val 2 ≠ some (1, p) := by
  obtain ⟨-, d, h⟩ := e
  exact (Good.reach (u := (D, _, _)) (.init false) h).excludes

theorem not_ends_after (D : Finset ℕ) :
    ¬ Ends M (thr ℕ).sem observer D (one after emp) false (done 1) true := by
  intro h
  exact excludes_after D h (cell, emp) (FMap.val_single_self _ _)

theorem not_named : ¬ observer.Named {0, 2} := by
  intro hn
  have hs : Supports (↑start : Set ℕ) (true : observer.Q) := fun _ _ => rfl
  have hh := hn.supp_part subset_rfl hs
  change supp (𝔸 := ℕ) (Heap.single (1 : ℕ) (.num 7), (emp : Tok ℕ F)) ⊆ start at hh
  rw [supp_prod, Heap.supp_single] at hh
  have hm := hh (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  simp [start] at hm

end
end SSA.ConcurrentAudit.Guess.Proofs
