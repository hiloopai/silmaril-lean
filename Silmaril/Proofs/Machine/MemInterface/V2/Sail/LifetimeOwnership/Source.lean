module

public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Trace
public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.LifetimeOwnership.Route

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Proofs

open _root_.SSA Nom RAModelBridge
open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (site Source Both Site)
open SchedulerRA (value agrees)
variable {X : Type} [Nominal Nat X] {root : Nat} {c d : Source X} {e : Event} {es : List Event}
  {B : Finset Nat} {m n : Mem} {l : Ledger} {h k : Alloc.Heap}

private theorem keeps_zero {u v : Memory Nat} {σ τ : Scheduler Nat X} {x : Nat}
    (go : Move root σ u B τ v) (hx : x ∉ u.heap.dom) (zero : u.clock.ts x = 0) :
    v.clock.ts x = 0 := by
  cases go with
  | base _ act _ =>
    cases act with
    | write live _ _ =>
      have ne := fun eq => hx (Eq.mp (congrArg (· ∈ u.heap.dom) eq) live)
      simpa [Memory.write, SSA.RA.View.set, Ne.symm ne] using zero
    | choice | logical => unfold Memory.ghost; split <;> first | exact zero | rfl
    | _ => exact zero
  | _ => exact zero

private theorem bounded (cert : Certified root c) : supp (𝔸 := Nat) c.mem.heap ⊆ c.known := by
  obtain ⟨_, _, _, _, _, _, _, _, bound⟩ := cert
  exact bound

theorem clock_step (cert : Certified root c) (hf : FreshClock c) (go : Step root c B d) : FreshClock d := by
  intro x hx
  have hn : x ∉ c.known := fun hx' => hx (go.2.2.symm ▸ Finset.mem_union_left B hx')
  exact keeps_zero go.1 (fun h => hn (bounded cert (Heap.dom_subset_supp _ h))) (hf _ hn)

private theorem cases_turn (go : Turn root c e B d) : Both root c B d ∨ (B = ∅ ∧ c = d) := by
  cases e with
  | alloc | free => exact .inl go.2.1
  | _ => exact MixedScheduler.turn_cases go

theorem erase (go : Path root c h es B d k) :
    Run root c B d ∧ agrees k.bytes d.mem.heap ∧ Execution Calls h es k := by
  induction go with
  | nil eq => exact ⟨.refl _, eq, .nil _⟩
  | cons _ turn act _ ih =>
    refine ⟨?_, ih.2.1, .cons act ih.2.2⟩
    rcases cases_turn turn with st | ⟨rfl, rfl⟩
    · exact .step st.1 ih.1
    · simpa using ih.1

private theorem data {a : XEvent Nat} {z : Site X} (cert : Certified root c)
    (eq : agrees m c.mem.heap) (node : MixedScheduler.Issue root (site c) (.mem a) z)
    (sc : SCStep m a n) :
    ∃ d, site d = z ∧ MixedScheduler.Turn root c (.mem a) ∅ d ∧ agrees n d.mem.heap := by
  obtain ⟨_, inv⟩ := RangeOwnership.of_certified cert eq
  have dom : ∀ x, Covers a x → x ∈ c.mem.heap.dom := by
    intro x hx
    apply (c.mem.heap.hdom _).mpr
    rw [eq]
    simpa using (data_owns inv node x hx).2.2
  cases node with
  | mem st =>
    have mapped : SchedulerRA.mapped c.mem.heap a := by
      cases st <;> exact dom _ (by simp [Covers, span])
    obtain ⟨d, he, go, out, _⟩ := MixedScheduler.data_step st sc cert.1 eq mapped
    exact ⟨d, he, go, out⟩

theorem issue_step {z : Site X} (cert : Certified root c) (hf : FreshClock c)
    (eq : agrees (l.heap m).bytes c.mem.heap) (st : Issue root (site c) e z)
    (ok : l.admits e) (sc : Protocol.step m e.action n) :
    ∃ B d, site d = z ∧ Turn root c e B d ∧ agrees ((l.next e).heap n).bytes d.mem.heap := by
  cases st with
  | read node =>
    obtain ⟨d, he, go, out⟩ := data cert eq node (project_read ok.1 sc)
    exact ⟨∅, d, he, go, out⟩
  | write node =>
    obtain ⟨d, he, go, out⟩ := data cert eq node (project_write ok.1 sc)
    exact ⟨∅, d, he, go, out⟩
  | sync node =>
    change n = m at sc
    subst n
    obtain ⟨B, d, he, go, out⟩ := MixedScheduler.sync_step node (bounded cert)
    exact ⟨B, d, he, go, out.symm ▸ eq⟩
  | @alloc i x b f node fresh tree =>
    cases sc
    let d : Source X := ⟨c.pool.setTree i (f x.addr), c.mem.alloc (Pool.tid root i) x.addr (value b),
      c.known ∪ {x.addr}⟩
    have hx : x.addr ∉ supp (𝔸 := Nat) c.mem.heap := fun h => fresh (bounded cert h)
    have dis : Disjoint {x.addr} (supp (𝔸 := Nat) c.pool) := Finset.disjoint_singleton_left.mpr tree
    have both : Both root c {x.addr} d :=
      ⟨⟨.base node (.alloc hx (by simp [value, Val.supp_num]) (hf _ fresh)) dis,
        Finset.disjoint_singleton_left.mpr fresh, rfl⟩, .base node (alloc_act hx) dis⟩
    exact ⟨_, d, rfl, ⟨.alloc node fresh tree, both, rfl, rfl⟩, alloc_agrees eq ok.1⟩
  | @free i x f node =>
    cases sc
    let d : Source X := ⟨c.pool.setTree i (f .unit), c.mem.free x.addr, c.known⟩
    obtain ⟨_, inv⟩ := RangeOwnership.of_certified cert eq
    have hx : x.addr ∈ c.mem.heap.dom := by
      apply (c.mem.heap.hdom _).mpr
      rw [eq]
      simpa using (free_owns inv node).2.2
    have dis := Finset.disjoint_empty_left (supp (𝔸 := Nat) c.pool)
    have both : Both root c ∅ d :=
      ⟨⟨.base node (.free hx) dis, Finset.disjoint_empty_left _, (Finset.union_empty _).symm⟩,
        .base node (free_act hx) dis⟩
    exact ⟨_, d, rfl, ⟨.free node, both, rfl, rfl⟩, free_agrees eq⟩

theorem source {q z : Cut X} (offers : Execution (Offer root) q es z)
    (sc : Execution Protocol.step m (es.map Event.action) n)
    (cert : Certified root c) (hf : FreshClock c)
    (ctrl : site c = q.site) (eq : agrees (q.ledger.heap m).bytes c.mem.heap) :
    ∃ B d, Path root c (q.ledger.heap m) es B d (z.ledger.heap n) ∧ site d = z.site ∧
      Certified root d ∧ FreshClock d := by
  induction offers generalizing c m with
  | nil => cases sc; exact ⟨_, c, .nil eq, ctrl, cert, hf⟩
  | cons offer _ ih =>
    cases sc with
    | cons step rest =>
      obtain ⟨_, d, he, turn, agree⟩ := issue_step cert hf eq (ctrl.symm ▸ offer.issue) offer.admits step
      have call := calls offer.admits step
      rw [← offer.next] at agree call
      have keep : Certified root d ∧ FreshClock d := by
        rcases cases_turn turn with st | ⟨_, rfl⟩
        · exact ⟨step_certified cert st.1, clock_step cert hf st.1⟩
        · exact ⟨cert, hf⟩
      obtain ⟨_, _, path, out⟩ := ih rest keep.1 keep.2 he agree
      exact ⟨_, _, .cons eq turn call path, out⟩

private theorem names_step {q z : Site X} (go : Issue root q e z) :
    z.known = q.known ∪ e.binder.toList.toFinset ∧ Disjoint e.binder.toList.toFinset q.known := by
  cases go with
  | alloc _ fresh _ => simp [Event.binder, fresh]
  | free => simp [Event.binder]
  | read st | write st => cases st; simp [Event.binder]
  | sync st => cases st <;> simp_all [Event.binder]

theorem fresh_binders {q z : Cut X} (go : Execution (Offer root) q es z) :
    (es.filterMap Event.binder).Nodup ∧ Disjoint (es.filterMap Event.binder).toFinset q.site.known ∧
      z.site.known = q.site.known ∪ (es.filterMap Event.binder).toFinset := by
  induction go with
  | nil => simp
  | @cons q y z a xs st _ ih =>
    obtain ⟨eq, dis⟩ := names_step st.issue
    rw [eq] at ih
    cases hb : a.binder <;> simp [hb] at dis ih ⊢
    · exact ih
    · aesop

private theorem issued (st : Turn root c e B d) : Issue root (site c) e (site d) := by
  cases e with
  | alloc | free => exact st.1
  | read => exact .read st.1
  | write => exact .write st.1
  | sync => exact .sync st.1

private theorem bound (st : Turn root c e B d) : B = e.binder.toList.toFinset := by
  obtain ⟨eq, dis⟩ := names_step (issued st)
  change d.known = c.known ∪ _ at eq
  change Disjoint _ c.known at dis
  have born : d.known = c.known ∪ B ∧ Disjoint B c.known := by
    rcases cases_turn st with go | ⟨rfl, rfl⟩
    · exact ⟨go.1.2.2, go.1.2.1⟩
    · simp
  ext x
  by_cases hx : x ∈ c.known
  · simp [Finset.disjoint_right.mp born.2 hx, Finset.disjoint_right.mp dis hx]
  · have := congrArg (x ∈ ·) (born.1.symm.trans eq)
    simpa [hx] using this

theorem path_binders (go : Path root c h es B d k) : B = (es.filterMap Event.binder).toFinset := by
  induction go with
  | nil => rfl
  | @cons _ _ _ _ _ _ a _ _ _ _ turn _ _ ih =>
    rw [bound turn, ih]
    cases hb : a.binder <;> simp [hb]

end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Proofs
