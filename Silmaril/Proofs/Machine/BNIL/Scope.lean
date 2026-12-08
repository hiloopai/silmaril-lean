module

public import Silmaril.Machine.BNIL.VeIRScope

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL VeIR.Plan

/-- Facts needed at a static activation, independently of the execution path. -/
structure Covered (c : Config) (a : Site) : Prop where
  mem : a ∈ sites c
  lookup : c.p.functions[a.id]? = some (a.fn c)
  bounded : a.base + 2 * (a.fn c).locals ≤ c.size
  lo : c.output ≤ a.base

variable {c : Config} {a child : Site} {i ix dst target : Nat} {b : Block} {args : List Expr}

private theorem site_valid (ok : checkSites c = true) (mem : a ∈ sites c) :
    a.id < c.p.functions.size ∧ a.id ∉ a.ancestors ∧
      a.ancestors.length < c.p.functions.size ∧ c.output ≤ a.base ∧
      a.base + 2 * (a.fn c).locals ≤ c.size :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 a mem)

theorem covered_of_mem (ok : checkSites c = true) (mem : a ∈ sites c) : Covered c a := by
  obtain ⟨bound, _, _, lo, hi⟩ := site_valid ok mem
  exact ⟨mem, by rw [Site.fn, Array.getElem?_eq_getElem bound]; rfl, hi, lo⟩

private theorem children_depth (mem : child ∈ children c a) :
    child.ancestors = a.id :: a.ancestors := by
  obtain ⟨block, _, here⟩ := List.mem_flatMap.mp mem
  rcases List.mem_append.mp here with stmt | term
  · obtain ⟨⟨s, j⟩, _, eq⟩ := List.mem_filterMap.mp stmt
    cases s <;> cases eq
    rfl
  · cases termEq : block.term <;> simp [termEq] at term
    subst child
    rfl

private theorem expand_self (c : Config) (fuel : Nat) (a : Site) : a ∈ expand c fuel a := by
  cases fuel <;> simp [expand]

private theorem expand_nodup {root : Site} {fuel : Nat}
    (ok : checkSites c = true) (ancestors : root.ancestors.Nodup)
    (part : ∀ x ∈ expand c fuel root, x ∈ sites c)
    (mem : a ∈ expand c fuel root) : (a.id :: a.ancestors).Nodup := by
  have safe : (root.id :: root.ancestors).Nodup :=
    List.nodup_cons.mpr ⟨(site_valid ok (part _ (expand_self _ _ _))).2.1, ancestors⟩
  induction fuel generalizing root with
  | zero =>
    simp [expand] at mem
    subst a
    exact safe
  | succ fuel ih =>
    rw [expand, List.mem_cons] at mem
    rcases mem with rfl | desc
    · exact safe
    · split at desc
      · contradiction
      · rename_i continuing
        obtain ⟨next, edge, below⟩ := List.mem_flatMap.mp desc
        have childPart (x : Site) (hx : x ∈ expand c fuel next) : x ∈ sites c := by
          apply part
          rw [expand, ite_eq_right continuing]
          exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨next, edge, hx⟩)
        have distinct : next.ancestors.Nodup := by rw [children_depth edge]; exact safe
        exact ih distinct childPart below
          (List.nodup_cons.mpr ⟨(site_valid ok (childPart _ (expand_self _ _ _))).2.1, distinct⟩)

/-- The complete static call chain at a covered site has no repeated function,
    including when an edge is a tail call. -/
theorem Covered.acyclic (cov : Covered c a) (ok : checkSites c = true) :
    (a.id :: a.ancestors).Nodup := by
  obtain ⟨⟨call, index⟩, pair, mem⟩ := List.mem_flatMap.mp cov.mem
  refine expand_nodup (root := rootSite c index call) ok List.nodup_nil ?_ mem
  exact fun x hx => List.mem_flatMap.mpr ⟨(call, index), pair, hx⟩

/-- A valid site lies strictly before the depth cutoff. The expansion must
    therefore contain every immediate child, even for a block never executed. -/
private theorem expand_child {root : Site} {fuel : Nat}
    (depth : root.ancestors.length + fuel = c.p.functions.size)
    (mem : a ∈ expand c fuel root) (fresh : a.id ∉ a.ancestors)
    (short : a.ancestors.length < c.p.functions.size) (sub : child ∈ children c a) :
    child ∈ expand c fuel root := by
  induction fuel generalizing root with
  | zero =>
    simp [expand] at mem
    subst a
    omega
  | succ fuel ih =>
    rw [expand, List.mem_cons] at mem ⊢
    right
    rcases mem with rfl | desc
    · rw [ite_eq_right fresh]
      exact List.mem_flatMap.mpr ⟨child, sub, expand_self _ _ _⟩
    · split at desc
      · contradiction
      · rename_i continuing
        rw [ite_eq_right continuing]
        obtain ⟨next, edge, below⟩ := List.mem_flatMap.mp desc
        refine List.mem_flatMap.mpr ⟨next, edge, ih ?_ below⟩
        rw [children_depth edge, List.length_cons]
        omega

theorem root_covered {call : Invocation} (ok : checkSites c = true) (get : c.calls[i]? = some call) :
    Covered c (rootSite c i call) ∧ ((rootSite c i call).fn c).params.length = call.args.length := by
  have pair : (call, i) ∈ c.calls.zipIdx := List.mem_zipIdx_iff_getElem?.mpr get
  constructor
  · exact covered_of_mem ok (List.mem_flatMap.mpr ⟨(call, i), pair, expand_self _ _ _⟩)
  · exact eq_of_beq (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ pair)

theorem Covered.descend (cov : Covered c a) (ok : checkSites c = true) (edge : child ∈ children c a) :
    Covered c child := by
  obtain ⟨_, fresh, short, _, _⟩ := site_valid ok cov.mem
  obtain ⟨⟨call, index⟩, pair, mem⟩ := List.mem_flatMap.mp cov.mem
  refine covered_of_mem ok (List.mem_flatMap.mpr ⟨(call, index), pair, ?_⟩)
  exact expand_child (root := rootSite c index call) (by simp [rootSite]) mem fresh short edge

theorem Covered.call (cov : Covered c a) (ok : checkSites c = true)
    (mem : b ∈ (a.fn c).blocks) (get : b.body[ix]? = some (.call dst target args)) :
    Covered c (a.call c b.label ix dst target) := by
  apply cov.descend ok
  refine List.mem_flatMap.mpr ⟨b, by simpa using mem, List.mem_append.mpr (.inl ?_)⟩
  exact List.mem_filterMap.mpr ⟨(.call dst target args, ix),
    List.mem_zipIdx_iff_getElem?.mpr get, rfl⟩

theorem Covered.tail (cov : Covered c a) (ok : checkSites c = true)
    (mem : b ∈ (a.fn c).blocks) (get : b.term = .tailCall target args) :
    Covered c (a.tail c b.label target) := by
  apply cov.descend ok
  refine List.mem_flatMap.mpr ⟨b, by simpa using mem, List.mem_append.mpr (.inr ?_)⟩
  simp [get]

end Silmaril.Proofs.Machine.BNIL.Simulation
