module

public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.CSL.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Calloc.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.CSL.Proofs

open Silmaril.SSA.RangeCSL (Agrees In slice whole patch)
open _root_.SSA.SepAlg (Join)
open Alloc (Layout Block Heap)
open Silmaril.X86.MemoryModel.Tso (Mem)

variable {s : Heap} {a : Layout} {n : Nat} {f w : Shares}

theorem install (data : Mem) (room : s.table.room a n) (support : Supported f s)
    (agree : Agrees f s.bytes) :
    let u := s.install a n data
    let z := patch f a.base a.capacity u.bytes
    Join (slice whole a.base a.capacity u.bytes) f z ∧ Supported z u ∧ Agrees z u.bytes := by
  let u := s.install a n data
  have absent (x : Nat) (inside : In a.base a.capacity x) : f.get x = none := by
    cases hv : f.get x with
    | none => rfl
    | some v =>
      obtain ⟨b, hb, hit⟩ := support x v hv
      have sep := room.2 b hb
      unfold Layout.disjoint at sep
      unfold In at inside hit
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases hit : In a.base a.capacity x
    · simp only [patch, slice, ite_eq_left hit, absent x hit]
      exact _root_.SSA.OJoin.none_right _
    · simp only [patch, slice, ite_eq_right hit]
      exact _root_.SSA.OJoin.none_left _
  · intro x v hx
    by_cases hit : In a.base a.capacity x
    · exact ⟨⟨a, n, s.table.next⟩, List.mem_cons_self, hit⟩
    · simp only [patch, ite_eq_right hit] at hx
      obtain ⟨b, hb, inside⟩ := support x v hx
      exact ⟨b, List.mem_cons_of_mem _ hb, inside⟩
  · intro x v hx
    by_cases hit : In a.base a.capacity x
    · simp only [patch, ite_eq_left hit, Option.some.injEq] at hx
      exact hx ▸ rfl
    · simp only [patch, ite_eq_right hit] at hx
      simpa only [Heap.install, Alloc.overlay, ite_eq_right hit] using agree x v hx

private theorem unique {xs : List Block} {b c : Block}
    (sorted : xs.Pairwise (fun b c => b.toLayout.disjoint c.toLayout ∧ c.generation < b.generation))
    (hb : b ∈ xs) (hc : c ∈ xs) (eq : b.generation = c.generation) : b = c := by
  induction xs with
  | nil => cases hb
  | cons d xs ih =>
    obtain ⟨before, tail⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp hb with rfl | hbTail <;> rcases List.mem_cons.mp hc with rfl | hcTail
    · rfl
    · have := (before _ hcTail).2
      omega
    · have := (before _ hbTail).2
      omega
    · exact ih tail hbTail hcTail

theorem retire {b : Block} (valid : s.table.Valid) (live : b ∈ s.table.live)
    (j : Join (slice whole b.base b.capacity s.bytes) f w)
    (support : Supported f s) (agree : Agrees w s.bytes) :
    Supported f (s.retire b) ∧ Agrees f (s.retire b).bytes := by
  have outside {x v} (hx : f.get x = some v) : ¬ In b.base b.capacity x := by
    intro hit
    obtain ⟨_, hw⟩ := Silmaril.SSA.RangeCSL.writes_slice b.base b.capacity s.bytes x hit
    have := (Silmaril.SSA.RangeCSL.exclusive j hw).1
    rw [hx] at this
    cases this
  constructor
  · intro x v hx
    obtain ⟨c, hc, hit⟩ := support x v hx
    have ne : c.generation ≠ b.generation := by
      intro eq
      exact outside hx ((unique valid.2 hc live eq) ▸ hit)
    exact ⟨c, List.mem_filter.mpr ⟨hc, by simp [ne]⟩, hit⟩
  · intro x v hx
    have part := Silmaril.SSA.RangeCSL.agrees_part (_root_.SSA.SepAlg.join_comm j) agree
    simpa only [Heap.retire, Alloc.overlay, ite_eq_right (outside hx)] using part x v hx

theorem calloc_frame {p : Alloc.Policy} {c : Alloc.Choice} {args : Alloc.ArraySize} {r : Alloc.Ref}
    (ok : (Alloc.calloc p s c args).1 = .ok (some r)) (support : Supported f s)
    (agree : Agrees f s.bytes) :
    let cap := (p.select (Alloc.scaled args) c).layout.capacity
    let u := (Alloc.calloc p s c args).2
    let z := patch f r.base cap u.bytes
    Join (slice whole r.base cap u.bytes) f z ∧ Supported z u ∧ Agrees z u.bytes :=
  by
    unfold Alloc.calloc at ok ⊢
    split at ok
    · cases ok
    · rename_i small
      rw [ite_eq_right small]
      obtain ⟨room, rfl, eq⟩ := Alloc.replace_success ok
      rw [eq]
      exact install _ room support agree

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.CSL.Proofs
