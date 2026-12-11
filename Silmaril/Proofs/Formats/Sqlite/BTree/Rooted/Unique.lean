module

public import Silmaril.Formats.Sqlite.BTree.Rooted.Defs

public section
namespace Silmaril.Proofs.Formats.Sqlite.BTree.Rooted

open Silmaril.Formats.Sqlite.BTree.Wire.Tree Silmaril.Formats.Sqlite.BTree.Rooted

theorem linksOk_iff (t : PhysicalTree) : linksOk t = true ↔ Linked t := by
  cases t with
  | leaf p =>
    simp [linksOk]
    exact ⟨fun ⟨k, e⟩ => .leaf k e, fun h => by cases h; constructor <;> assumption⟩
  | node p cs =>
    simp only [linksOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.forall_mem_map, id_eq]
    constructor
    · rintro ⟨⟨⟨k, l⟩, r⟩, h⟩
      exact .node k l r (fun child mem => (linksOk_iff child).mp (h child mem))
    · intro h
      cases h with
      | node k l r below =>
        exact ⟨⟨⟨k, l⟩, r⟩, fun child mem => (linksOk_iff child).mpr (below child mem)⟩
termination_by sizeOf t

private theorem align {xs ys : List PhysicalTree}
    (ids : xs.map PhysicalTree.number = ys.map PhysicalTree.number)
    (agree : ∀ x ∈ xs, ∀ y ∈ ys, x.number = y.number → x = y) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using ids
  | cons x xs ih =>
    cases ys with
    | nil => cases ids
    | cons y ys =>
      obtain ⟨head, tail⟩ := List.cons.inj ids
      exact congrArg₂ List.cons (agree x (by simp) y (by simp) head)
        (ih tail (fun a ha b hb => agree a (by simp [ha]) b (by simp [hb])))

private theorem inside {p : PageEvidence} {cs : List PhysicalTree} {child : PhysicalTree}
    (h : child ∈ cs) {q : PageEvidence} (hq : q ∈ child.pagesEvidence) :
    q ∈ (PhysicalTree.node p cs).pagesEvidence := by
  simp only [PhysicalTree.pagesEvidence, List.mem_cons, List.mem_flatten, List.mem_map]
  exact .inr ⟨_, ⟨child, h, rfl⟩, hq⟩

theorem linked_eq {s t : PhysicalTree} (hs : Linked s) (ht : Linked t)
    (root : s.number = t.number)
    (agree : ∀ p ∈ s.pagesEvidence, ∀ q ∈ t.pagesEvidence, p.number = q.number → p = q) :
    s = t := by
  induction hs generalizing t with
  | @leaf p kind ends =>
    cases ht with
    | @leaf q _ _ =>
      exact congrArg PhysicalTree.leaf
        (agree p (by simp [PhysicalTree.pagesEvidence]) q (by simp [PhysicalTree.pagesEvidence]) root)
    | @node q _ interior _ _ _ =>
      have eq := agree p (by simp [PhysicalTree.pagesEvidence]) q (by simp [PhysicalTree.pagesEvidence]) root
      rw [eq, interior] at kind
      cases kind
  | @node p cs kind links roots below ih =>
    cases ht with
    | @leaf q leaf _ =>
      have eq := agree p (by simp [PhysicalTree.pagesEvidence]) q (by simp [PhysicalTree.pagesEvidence]) root
      rw [eq, leaf] at kind
      cases kind
    | @node q ds _ _ ids kids =>
      have eq := agree p (by simp [PhysicalTree.pagesEvidence]) q (by simp [PhysicalTree.pagesEvidence]) root
      subst q
      apply congrArg (PhysicalTree.node p)
      apply align (roots.trans ids.symm)
      intro x hx y hy same
      apply ih x hx (kids y hy) same
      exact fun a ha b hb => agree a (inside hx ha) b (inside hy hb)

theorem assembles_eq {left right root covered other a b}
    (ha : Assembles left root covered a) (hb : Assembles right root other b)
    (agree : ∀ n, covered n → other n → ∀ p q, left n p → right n q → p = q) :
    a = b ∧ ∀ n, covered n ↔ other n := by
  have tree : a.tree = b.tree := by
    apply linked_eq ((linksOk_iff _).mp ha.links) ((linksOk_iff _).mp hb.links) (ha.rooted.trans hb.rooted.symm)
    intro p hp q hq same
    have cp := (ha.covers _).mpr (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
    have cq := (hb.covers _).mpr (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
    exact agree p.number cp (same ▸ cq) p q (ha.reads p hp) (same ▸ hb.reads q hq)
  have family : a.family = b.family := by
    have present : ∃ p, p ∈ a.tree.pagesEvidence := by
      cases a.tree <;> simp [PhysicalTree.pagesEvidence]
    obtain ⟨p, hp⟩ := present
    exact (ha.family p hp).symm.trans (hb.family p (tree ▸ hp))
  refine ⟨?_, fun n => by rw [ha.covers, hb.covers, tree]⟩
  have selected := ha.selected.trans hb.selected.symm
  have claim := ha.treeClaim.trans ((congrArg PhysicalTree.treeClaim tree).trans hb.treeClaim.symm)
  have chains := ha.chains.trans ((congrArg PhysicalTree.overflowClaims tree).trans hb.chains.symm)
  cases a; cases b
  cases selected; cases family; cases tree; cases claim; cases chains
  rfl

end Silmaril.Proofs.Formats.Sqlite.BTree.Rooted
