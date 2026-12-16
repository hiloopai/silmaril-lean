module

public import Silmaril.Proofs.SSA.RAModelBridge.Memory

public section

/-! Projection at current accesses, and realization of standard scheduler turns. -/
namespace SSA.RAModelBridge.Proofs
open Nom SepAlg
open scoped Pointwise ProdAlg
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]
variable {m m' : Memory A} {a : (Sig A).Act} {B : Finset A} {b : (Sig A).Ret a.kind} {t : A}

theorem access_project (hw : m.WF)
    (ht : ∀ x, target a = some x → x ∈ m.heap.dom → m.clock.ts x ≤ (m.view (.inl t)).ts x)
    (h : Access m t a B b m') : (Std.model A).Mt.ActStep a m.heap B b m'.heap := by
  cases h with
  | @read x n b U hx hle e =>
    have eN : n = m.clock.ts x := le_antisymm
      ((hw.last x).2 n (by rw [e]; exact Option.some_ne_none _)) ((ht x rfl hx).trans hle)
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp ((m.heap.hdom x).mp hx)
    obtain ⟨W, he⟩ := hw.value _ _ hv
    rw [eN, he] at e
    obtain rfl : v = b := (Prod.mk.inj (Option.some.inj e)).1
    refine ⟨_, (Std.mt_step .read x _).trans ((Std.step_read _ _).trans ?_),
      Set.mem_singleton _, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    rw [hv]; rfl
  | @write x n v hx hle _ =>
    have hlt := lt_of_le_of_lt (ht x rfl hx) hle
    simp only [Memory.write, ite_eq_left hlt]
    exact ⟨_, (Std.mt_step .write (x, v) _).trans ((Std.step_write _ _ _).trans (ite_eq_left hx)),
      Set.mem_singleton _, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  | @alloc x v hx hv _ =>
    exact ⟨_, (Std.mt_step .alloc v _).trans (Std.step_alloc _ _),
      ⟨x, hx, hv, rfl⟩, singleton_subset_supp_pair x _, Finset.disjoint_singleton_left.mpr hx⟩
  | @free x hx =>
    exact ⟨_, (Std.mt_step .free x _).trans ((Std.step_free _ _).trans (ite_eq_left hx)),
      Set.mem_singleton _, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  | choice h | logical h => rwa [ghost_heap]

variable {X : Type} [Nominal A X] {root : A} {s s' : Scheduler A X} {c d : Config A X}

theorem move_project (hw : m.WF) (hc : Current root s m) (h : Move root s m B s' m') :
    (Std.model A).Mt.PoolStep s m.heap B s' m'.heap := by
  cases h with
  | base hn ha hd => exact .base hn (access_project hw (fun x => hc _ _ _ _ x hn) ha) hd
  | fork hn hs hw => exact .fork hn hs hw
  | join hn h => exact .join hn h
  | detach hn h => exact .detach hn h
  | newlock hn hs hw => exact .newlock hn hs hw
  | acquire hn h => exact .acquire hn h
  | release hn h => exact .release hn h
  | destroy hn h => exact .destroy hn h

theorem chain_project (hw : c.mem.WF)
    (hc : ∀ B e, Run root c B e → Current root e.pool e.mem) (hr : Run root c B d) :
    (Std.model A).Mt.PoolReaches c.pool c.mem.heap d.pool d.mem.heap ∧
      ∀ x, d.pool.Done x → (Std.model A).Mt.PoolExits c.pool c.mem.heap B x d.mem.heap := by
  induction hr with
  | refl => exact ⟨.refl _ _, fun _ h => .done h⟩
  | step hs _ ih =>
    have h := move_project hw (hc _ _ (.refl _)) hs.1
    obtain ⟨h1, h2⟩ := ih (move_wf hw hs.1) (fun _ _ h' => hc _ _ (.step hs h'))
    exact ⟨.step h h1, fun x hx => .step h (h2 x hx)⟩

theorem faults_project (hw : c.mem.WF)
    (hc : ∀ B e, Run root c B e → Current root e.pool e.mem) (hf : Faults root c) :
    (Std.model A).Mt.PoolFaults c.pool c.mem.heap := by
  obtain ⟨_, _, hr, h⟩ := hf
  exact ⟨_, _, (chain_project hw hc hr).1, (fault_iff (run_wf hw hr)).mp h⟩

theorem access_realize {w' : Heap A} (hw : m.WF) (ha : (Std.model A).Mt.ActStep a m.heap B b w')
    (hd : Disjoint B (supp a)) (hclock : Disjoint B (supp m.clock)) :
    ∃ m', Access m t a B b m' ∧ m'.heap = w' := by
  obtain ⟨k, arg⟩ := a
  cases k with
  | inr k => exact ⟨_, .logical ha, ghost_heap _ _⟩
  | inl k =>
    cases k with
    | ch => exact ⟨_, .choice ha, ghost_heap _ _⟩
    | read =>
      change A at arg
      obtain ⟨O, e, ho, hsub, _⟩ := ha
      have hst := (Std.mt_step .read arg _).symm.trans e
      obtain ⟨v, hv⟩ := Std.read_ne_none (hst ▸ Option.some_ne_none _)
      obtain ⟨rfl, rfl, rfl⟩ := Std.read_mem hv hst ho hsub
      obtain ⟨U, hu⟩ := hw.value _ _ hv
      exact ⟨_, .read (Heap.mem_dom_of_eq_some hv) (fits_le hw (hw.owner _) _) hu, rfl⟩
    | write =>
      obtain ⟨x, v⟩ : A × Val A := arg
      obtain ⟨O, e, ho, hsub, _⟩ := ha
      have hst := (Std.mt_step .write (x, v) _).symm.trans e
      have hx := Std.write_ne_none (hst ▸ Option.some_ne_none _)
      obtain ⟨rfl, rfl⟩ := Std.write_mem hx hst ho hsub
      obtain ⟨n, hn, he⟩ := (m.log x).exists_fresh (m.clock.ts x)
      exact ⟨_, .write hx (lt_of_le_of_lt (fits_le hw (hw.owner _) _) hn) he,
        by simp [Memory.write, hn]⟩
    | alloc =>
      change Val A at arg
      change A at b
      change Disjoint B (supp (Std.allocA arg)) at hd
      obtain ⟨O, e, ho, hsub, hdis⟩ := ha
      have hst := (Std.mt_step .alloc arg _).symm.trans e
      rw [Std.supp_allocA] at hd
      obtain ⟨rfl, hx, hv, rfl⟩ := Std.alloc_mem hst ho hsub hd hdis
      have h0 : m.clock.ts b = 0 := by
        by_contra ne
        exact Finset.disjoint_singleton_left.mp hclock (RA.View.ts_ne_zero_mem_supp _ ne)
      exact ⟨_, .alloc hx hv h0, rfl⟩
    | free =>
      change A at arg
      obtain ⟨O, e, ho, hsub, _⟩ := ha
      have hst := (Std.mt_step .free arg _).symm.trans e
      have hx := Std.free_ne_none (hst ▸ Option.some_ne_none _)
      obtain ⟨rfl, rfl⟩ := Std.free_mem hx hst ho hsub
      exact ⟨_, .free hx, rfl⟩

theorem move_realize {w w' : Heap A} (hw : m.WF) (hheap : m.heap = w)
    (hs : (Std.model A).Mt.PoolStep s w B s' w') (hd : Disjoint B (supp m.clock)) :
    ∃ m', Move root s m B s' m' ∧ m'.heap = w' := by
  cases hs with
  | @base i k arg κ _ _ _ b hn ha hB =>
    subst w
    have hv : supp (⟨k, arg⟩ : (Sig A).Act) ⊆ supp (𝔸 := A) s := by
      rw [ActSig.supp_act]
      exact supp_subset (Tree.supports_node_arg (S := thrSig A (Sig A)) (k := .inl k) (St.supports_tree (supp_supports s) hn))
    obtain ⟨m', hm, he⟩ := access_realize (t := Pool.tid root i) hw ha (hB.mono_right hv) hd
    exact ⟨m', .base hn hm hB, he⟩
  | fork hn hs hw => exact ⟨_, .fork hn hs (hheap ▸ hw), hheap⟩
  | join hn h => exact ⟨_, .join hn h, hheap⟩
  | detach hn h => exact ⟨_, .detach hn h, hheap⟩
  | newlock hn hs hw => exact ⟨_, .newlock hn hs (hheap ▸ hw), hheap⟩
  | acquire hn h => exact ⟨_, .acquire hn h, hheap⟩
  | release hn h => exact ⟨_, .release hn h, hheap⟩
  | destroy hn h => exact ⟨_, .destroy hn h, hheap⟩

theorem exits_realize {w' : Heap A} {x : X} (hw : c.mem.WF)
    (h : (Std.model A).Mt.PoolExits c.pool c.mem.heap B x w') :
    ∃ B' y d, Exits root c B' y d ∧ Res.mk B (x, w') = Res.mk B' (y, d.mem.heap) := by
  let R := fun s w (e : Config A X) => e.pool = s ∧ e.mem.heap = w ∧ e.mem.WF
  obtain ⟨B', y, _, _, d, hrun, ⟨rfl, rfl, _⟩, hdone, he⟩ :=
    Machine.PoolExits.chain Std.mt_equivariant R (fun e => e.known ∪ supp e.mem.clock)
      (Step root) (by
        rintro s w e B s' w' ⟨rfl, he, hw⟩ hs hd
        obtain ⟨h1, h2⟩ := Finset.disjoint_union_right.mp hd
        obtain ⟨m', hm, hw'⟩ := move_realize (root := root) hw he hs h2
        exact ⟨⟨s', m', e.known ∪ B⟩, ⟨hm, h1, rfl⟩, rfl, hw', move_wf hw hm⟩) h
      (show R _ _ c from ⟨rfl, rfl, hw⟩)
  exact ⟨B', y, d, ⟨hrun, hdone⟩, he⟩

end
end SSA.RAModelBridge.Proofs
