module

public import Silmaril.Machine.MemInterface.V2.Sail.AxiomaticBridge.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.AxiomaticBridge.Proofs

open Silmaril.X86.MemoryModel
open Tso
open Silmaril.X86.MemoryModel.Litmus (ACfg AStep)
open Relation (ReflTransGen)

variable {es : Word} {p : List Word}

private theorem lane_cons (e : XEvent Nat) (es : Word) (t : Nat) :
    lane t (e :: es) = if e.thread = t then e :: lane t es else lane t es := by
  simp [lane, List.filter_cons]

private theorem empty_above (es : Word) (t : Nat)
    (h : es.foldr (fun e n => max (e.thread + 1) n) 0 ≤ t) : lane t es = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp h
    rw [lane_cons, ite_eq_right (by omega), ih h₂]

theorem projects_lanes (es : Word) : Projects es (lanes es) := by
  intro t
  rw [lanes, List.getElem?_ofFn]
  split
  · rfl
  · exact empty_above es t (by omega)

theorem threadsOk (h : Projects es p) : OpAx.ThreadsOk p := by
  intro t row hr e he
  have eq : lane t es = row := by simpa [hr] using h t
  rw [← eq] at he
  exact of_decide_eq_true (List.mem_filter.mp he).2

private theorem next {e : XEvent Nat} (h : Projects (e :: es) p) :
    p[e.thread]? = some (e :: lane e.thread es) := by
  have eq := h e.thread
  rw [lane_cons, ite_eq_left rfl] at eq
  cases hn : p[e.thread]? <;> simp_all

private theorem consume {e : XEvent Nat} (h : Projects (e :: es) p) :
    Projects es (p.set e.thread (lane e.thread es)) := by
  intro t
  by_cases ht : e.thread = t
  · subst t
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp (next h)).1]
    rfl
  · rw [List.getElem?_set_ne ht, ← h t, lane_cons, ite_eq_right ht]

private theorem flush (p : List Word) {s u : XState Nat} (h : XFlushes s u) :
    ReflTransGen AStep ⟨p, s⟩ ⟨p, u⟩ :=
  h.lift (ACfg.mk p) (fun _ _ f => .flush _ _ _ f)

private theorem issue {s u : XState Nat} (h : Execution XWeakStep s es u) (proj : Projects es p) :
    ReflTransGen AStep ⟨p, s⟩ ⟨List.replicate p.length [], u⟩ := by
  induction h generalizing p with
  | nil =>
    have eq : p = List.replicate p.length [] := by
      apply List.ext_getElem?
      intro t
      have hp := proj t
      by_cases ht : t < p.length
      · simpa [lane, ht] using hp.symm
      · simp [ht]
    rw [← eq]
  | @cons s mid u e es step _ ih =>
    obtain ⟨a, b, pre, event, post⟩ := step
    have tick := AStep.ev p a b e.thread e _ (next proj) event
    have tail := ih (consume proj)
    rw [List.length_set] at tail
    exact ((flush p pre).tail tick).trans ((flush _ post).trans tail)

theorem run_of_execution {m u : Mem} (h : Execution XWeakStep (xembed m) es (xembed u))
    (proj : Projects es p) : OpAx.Run p m (xembed u) := by
  refine ⟨?_, fun _ => rfl⟩
  simpa [List.map_const, xembed] using issue h proj

private theorem restore {i : Nat} {e : XEvent Nat} {row : Word}
    (hr : p[i]? = some (e :: row)) (hi : e.thread = i) (h : Projects es (p.set i row)) :
    Projects (e :: es) p := by
  intro t
  rw [lane_cons, hi, h]
  by_cases eq : i = t
  · subst t
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hr).1, hr, ite_eq_left rfl]
    rfl
  · rw [List.getElem?_set_ne eq, ite_eq_right eq]

private theorem threads_tail {i : Nat} {e : XEvent Nat} {row : Word}
    (hr : p[i]? = some (e :: row)) (h : OpAx.ThreadsOk p) :
    OpAx.ThreadsOk (p.set i row) := by
  intro t xs hx ev hm
  by_cases eq : i = t
  · subst t
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hr).1] at hx
    cases hx
    exact h i _ hr ev (.tail _ hm)
  · rw [List.getElem?_set_ne eq] at hx
    exact h t xs hx ev hm

-- A suffix with no visible events can still propagate. Keep trailing flushes.
private theorem extract {x y : ACfg} (h : ReflTransGen AStep x y) (ht : OpAx.ThreadsOk x.rest)
    (done : Projects [] y.rest) :
    ∃ es a, Projects es x.rest ∧ Execution XWeakStep x.st es a ∧ XFlushes a y.st := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[], _, done, .nil _, .refl⟩
  | head step _ ih =>
    cases step with
    | ev p s s' i e row hr hs =>
      obtain ⟨es, a, proj, run, tail⟩ := ih (threads_tail hr ht)
      exact ⟨e :: es, a, restore hr (ht i _ hr e (.head _)) proj,
        .cons ⟨_, _, .refl, hs, .refl⟩ run, tail⟩
    | flush p s s' hs =>
      obtain ⟨es, a, proj, run, tail⟩ := ih ht
      cases run with
      | nil => exact ⟨[], s, proj, .nil _, tail.head hs⟩
      | cons step rest =>
        obtain ⟨b, c, pre, ev, post⟩ := step
        exact ⟨_, a, proj, .cons ⟨b, c, pre.head hs, ev, post⟩ rest, tail⟩

theorem extract_run {m u : Mem} (ht : OpAx.ThreadsOk p) (h : OpAx.Run p m (xembed u)) :
    ∃ es a, Projects es p ∧ Execution XWeakStep (xembed m) es a ∧ XFlushes a (xembed u) := by
  apply extract h.1 ht
  intro t
  simp only [lane, List.filter_nil, List.getElem?_map]
  cases p[t]? <;> rfl

end Silmaril.Machine.MemInterface.V2.Sail.AxiomaticBridge.Proofs
