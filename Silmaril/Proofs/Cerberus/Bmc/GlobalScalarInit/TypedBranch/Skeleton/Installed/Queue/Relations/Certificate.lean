module

public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Relations.Agreement
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Relations.Grids

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Relations.Proofs
open Silmaril.Logic.Smt Packet

theorem union_rows {r : Nat × SE} : r ∈ combined ↔ r ∈ roots ∨ r ∈ bulk := by
  have splitRows : r ∈ roots ↔ r ∈ roots.take 522 ∨ r ∈ roots.drop 522 := by
    rw [← List.mem_append,List.take_append_drop]
  rw [splitRows]
  simp only [combined,List.mem_append,or_left_comm,or_comm]

theorem all_true : AllTrue extended chosen combined := by
  intro r hr
  rcases union_rows.mp hr with old | fresh
  · unfold TrueAt
    rw [original r old]
    exact Queue.certified.2.2.2 r old
  · exact grids r fresh

set_option maxRecDepth 4096 in
theorem bulk_slots : bulk.map Prod.fst = List.range' 710 1001 := by decide +kernel

set_option maxRecDepth 4096 in
theorem coverage :
    combined.map Prod.fst = selected ∧ selected.Pairwise (· < ·) ∧ selected.length = 1526 ∧
    remaining.length = 188 ∧ ∀ i, i ∈ remaining ↔ i < 1714 ∧ i ∉ selected := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [combined,List.map_append,List.map_take,List.map_drop,Queue.coverage.1,bulk_slots]
    decide +kernel
  · simp only [selected,List.pairwise_append,List.mem_append,List.mem_range'_1]
    repeat' first | apply And.intro | exact List.pairwise_lt_range' | (intro a ha b hb; omega)
  · simp [selected]
  · simp [remaining]
  · intro i
    simp only [remaining,selected,List.mem_append,List.mem_range,List.mem_range'_1]
    omega

theorem display_order :
    additional.length = 18 ∧ bodies.length = 46 ∧ (bodies.map Prod.fst).Pairwise (· < ·) := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem sample :
    readout extended chosen = some observed ∧ readout extended counter = some observed := by
  decide +kernel

private theorem hits {get : Nat → Option SE} {rs : Rows} (h : matchesRows get rs = true) :
    Attached get rs := by
  rintro ⟨i,x⟩ hr
  exact of_decide_eq_true (List.all_eq_true.mp h (i,x) hr)

theorem linked {ins gen defs} {t : Tape} (h : link ins gen defs = some t) :
    Linked ins gen defs t := by
  unfold link at h
  split at h
  · rename_i ok
    obtain ⟨hd,hi⟩ := Bool.and_eq_true_iff.mp ok
    have old := Queue.accepted h
    have insHits : Attached (ins[·]?) combined := fun r hr =>
      (union_rows.mp hr).elim (old.installed r) (hits hi r)
    refine ⟨old,?_,insHits,?_,?_⟩
    · exact fun d hd' => (mem_bodies.mp hd').elim (hits hd d) (old.model d)
    · intro r hr
      have mem : r.1 ∈ bulk.map Prod.fst := List.mem_map_of_mem hr
      rw [bulk_slots,List.mem_range'_1] at mem
      obtain ⟨_,len,_,block⟩ := (connected old.earlier).2.1
      change gen[r.1 - 179]? = some r.2
      have genAt := congrArg (fun xs : List SE => xs[r.1 - 179]?) block
      rw [← genAt,List.getElem?_take_of_lt (by omega),List.getElem?_drop,
          show 179 + (r.1 - 179) = r.1 by omega]
      exact hits hi r hr
    · intro i hi'
      rw [← coverage.1] at hi'
      obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hi'
      exact ⟨r.2,insHits r mem,all_true r mem⟩
  · contradiction

theorem sample_limit : ¬ AllTrue extended counter fields := by
  intro all
  apply Queue.observations.2.2
  intro r hr
  have old : r ∈ roots :=
    List.mem_flatten.mpr ⟨fields,.tail _ (.tail _ (.head _)),hr⟩
  unfold TrueAt
  rw [← original r old]
  exact all r hr

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Relations.Proofs
