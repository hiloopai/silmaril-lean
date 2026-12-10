module

public import Silmaril.Machine.X86.Paging.Walk.Defs
public import Silmaril.Machine.X86.Paging.Tree.Thms
import Silmaril.Proofs.Machine.X86.Paging.Walk.Basic
import Silmaril.Proofs.Machine.X86.Paging.Walk.Profile

public section

namespace Silmaril.Machine.X86.Paging

variable {p : Profile} {n : Nat} {read : Read p} {root : Table p}
variable {tree : Tree p n} {w : BitVec 64} {t : Translation p}

theorem fetch_iff {a : Physical p} (e : Entry p n) :
    fetch read n a = .ok e ↔ Holds read a e :=
  Proofs.Machine.X86.Paging.Walk.fetch_iff e

/-- The partial map of an arbitrary snapshot keeps exactly its successes. -/
theorem lookup_unfold (read : Read p) (w : BitVec 64) (n : Nat) (root : Table p) :
    lookup w (unfoldTable read n root) = (walkFrom read w n root).toOption :=
  Proofs.Machine.X86.Paging.Walk.lookup_unfold read w n root

theorem walkFrom_iff :
    walkFrom read w n root = .ok t ↔ Maps w (unfoldTable read n root) t := by
  rw [← lookup_iff, lookup_unfold]
  cases walkFrom read w n root <;> simp [Except.toOption]

theorem Represents.unfold_eq (h : Represents read root tree) :
    unfoldTable read n root = tree :=
  funext fun i => Proofs.Machine.X86.Paging.Walk.stored_eq (h i) root i rfl

/-- Correspondence with an independently supplied tree, including the
physical address, frame, full path flags and leaf attributes. -/
theorem Represents.walk_iff (h : Represents read root tree) :
    walkFrom read w n root = .ok t ↔ Maps w tree t := by
  rw [walkFrom_iff, h.unfold_eq]

theorem WellFormed.represents {m : Mode} (h : WellFormed read m root) :
    Represents read root (unfoldTable read m.top root) := by
  obtain ⟨tree, ht⟩ := h
  rwa [ht.unfold_eq]

theorem WellFormed.fault {m : Mode} (h : WellFormed read m root) {err : Fault p}
    (he : walkFrom read w m.top root = .error err) :
    err.cause = .notPresent ∧ err.level ≤ m.top :=
  Proofs.Machine.X86.Paging.Walk.stored_fault (h.represents _) root w rfl he

theorem Represents.walk_addressMap {m : Mode} {tree : Root p m}
    (h : Represents read root tree) (v : m.Input) :
    (walk m read root v).toOption = addressMap m tree v := by
  rw [walk, ← lookup_unfold, h.unfold_eq, addressMap]

theorem Represents.walk_maps {m : Mode} {tree : Root p m}
    (h : Represents read root tree) (v : m.Input) :
    walk m read root v = .ok t ↔ Maps v.raw.toBitVec tree t :=
  h.walk_iff

theorem walk_profile {m : Mode} {v : m.Input} (h : walk m read root v = .ok t) :
    (p.nxe = false → t.rights.executable = true) ∧ (t.size = .g1 → p.page1G = true) :=
  Proofs.Machine.X86.Paging.Walk.profile h

/-- No validity premise on unvisited slots is needed. -/
theorem walk_within_page {m : Mode} {v : m.Input} (h : walk m read root v = .ok t)
    (u : m.Input) (same : u.raw.toNat / t.size.bytes = v.raw.toNat / t.size.bytes) :
    walk m read root u = .ok { t with physical := t.frame.translate u.raw.toBitVec } :=
  walkFrom_iff.mpr ((walkFrom_iff.mp h).within_page u.raw.toBitVec same)

end Silmaril.Machine.X86.Paging
