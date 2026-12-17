module

public import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Outcomes

/-! Compare complete returns with the same address and final heap. Refills may differ from the input. -/

@[expose] public section

namespace SSA.HeapTest.Depth

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸


local notation "Result" => 𝔸 × Meter 𝔸
variable {P : Fam 𝔸 Unit (Heap 𝔸)} {w : Val 𝔸} {s : State 𝔸} {u g : Heap 𝔸}

def send (x : 𝔸) (n : Meter 𝔸) : Cmd 𝔸 Result := pureC (x, n)

def first (P : Fam 𝔸 Unit (Heap 𝔸)) (w : Val 𝔸) (again : Bool) :=
  reset P (alloc w (fun x => if again then reset P (send x) else send x))

def last (P : Fam 𝔸 Unit (Heap 𝔸)) (w : Val 𝔸) :=
  alloc w fun x => reset P (send x)

private theorem first_returns (again : Bool) (hh : s.1.Knows s.2) (hp : s.1.Knows P)
    (hw : s.1.Knows w) (hu : u ∈ P.sat ()) (j : Join u g s.2) :
    ∃ x v t, Join v (g.set x w) t.2 ∧
      Out (first P w again 0) s (x, push v.dom (push {x} (pop u.dom 0))) t := by
  obtain ⟨r, v, hv, a, hr, jv, lead⟩ := restore (X := Result) hh hp hu j
  obtain ⟨x, b, i, hb, jb, step⟩ := create (X := Result) hr (hw.up a) jv
  cases again
  · obtain ⟨t, ht, out⟩ := finish b (x, push v.dom (push {x} (pop u.dom 0)))
    refine ⟨x, v, t, ht ▸ jb, lead _ _ _ _ (step _ _ _ _ ?_)⟩
    rw [push_swap]
    exact out
  · obtain ⟨r', v', _, _, _, j', redone⟩ := restore (X := Result) hb ((hp.up a).up i) hv jb
    obtain ⟨t, ht, out⟩ := finish r' (x, push v'.dom (push {x} (pop u.dom 0)))
    refine ⟨x, v', t, ht ▸ j', lead _ _ _ _ (step _ _ _ _ (redone _ _ _ _ ?_))⟩
    rw [push_swap {x} v.dom, pop_push]
    exact out

private theorem last_returns {t : State 𝔸} {x : 𝔸} {m : Meter 𝔸}
    (h : Out (last P w 0) s (x, m) t) (hh : s.1.Knows s.2)
    (d : P.Determinate) (hu : u ∈ P.sat ()) (j : Join u g s.2) :
    ∃ v, Join v (g.set x w) t.2 ∧ m = push v.dom (pop u.dom (push {x} 0)) := by
  unfold last alloc at h
  obtain ⟨y, r, ⟨_, _, _, _, c, rfl, e⟩, h⟩ := h.split
  have ny : y ∉ u.dom := fun k => (c (Finset.mem_singleton_self y)).2 (known_dom ((known_join j).mp hh).1 k)
  have jr : Join u (g.set y w) r.2 := e.symm ▸ join_comm (Heap.join_set (join_comm j) ny w)
  obtain ⟨b, v, jv, _, ret⟩ := restored h d hu jr
  obtain ⟨_, _, eq, et⟩ := pure_out.mp ret
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact ⟨v, et.symm ▸ jv, rfl⟩

/-- A bulk pop at depth zero loses one unit at the returned address.
Every matching refill contributes the same amount, by heap cancellation. -/
theorem first_ne_last (again : Bool) (hh : s.1.Knows s.2) (hp : s.1.Knows P)
    (hw : s.1.Knows w) (hu : u ∈ P.sat ()) (j : Join u g s.2)
    (d : P.Determinate) (big : 1 < u.dom.card) :
    first P w again 0 s ≠ last P w 0 s := by
  intro e
  obtain ⟨x, v, t, jv, a⟩ := first_returns again hh hp hw hu j
  rw [Out, e] at a
  obtain ⟨v', jv', m⟩ := last_returns a hh d hu j
  have eq : v' = v := join_cancel jv' jv
  subst v'
  have height := congrFun m x
  simp [push, pop, weight, big] at height

end SSA.HeapTest.Depth
