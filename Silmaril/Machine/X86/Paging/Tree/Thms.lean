module

public import Silmaril.Machine.X86.Paging.Tree.Defs
public import Silmaril.Machine.X86.Paging.Thms
import Silmaril.Proofs.Machine.X86.Paging.Tree.Basic

public section

namespace Silmaril.Machine.X86.Paging

variable {p : Profile} {n : Nat} {w : BitVec 64} {tree : Tree p n} {t : Translation p}

theorem lookup_iff : lookup w tree = some t ↔ Maps w tree t :=
  Proofs.Machine.X86.Paging.Tree.lookup_iff

theorem Maps.unique {u : Translation p} (ht : Maps w tree t) (hu : Maps w tree u) : t = u :=
  Option.some.inj ((lookup_iff.mpr ht).symm.trans (lookup_iff.mpr hu))

theorem Maps.geometry (h : Maps w tree t) :
    t.physical = t.frame.translate w ∧ t.links.length + t.size.level = n :=
  Proofs.Machine.X86.Paging.Tree.geometry h

theorem Maps.offset (h : Maps w tree t) :
    t.physical.val % t.size.bytes = w.toNat % t.size.bytes := by
  rw [h.geometry.1, Frame.translate_offset]

/-- Every address in this aligned virtual page has the same frame,
path and attributes. Only the physical byte offset changes. -/
theorem Maps.within_page (h : Maps w tree t) (v : BitVec 64)
    (same : v.toNat / t.size.bytes = w.toNat / t.size.bytes) :
    Maps v tree { t with physical := t.frame.translate v } :=
  Proofs.Machine.X86.Paging.Tree.within_page h v same

theorem Translation.user_iff (t : Translation p) :
    t.rights.user = true ↔ t.flags.rights.user = true ∧
      ∀ f ∈ t.links, f.rights.user = true :=
  Proofs.Machine.X86.Paging.Tree.rights_iff t Rights.user fun _ _ => rfl

theorem Translation.writable_iff (t : Translation p) :
    t.rights.writable = true ↔ t.flags.rights.writable = true ∧
      ∀ f ∈ t.links, f.rights.writable = true :=
  Proofs.Machine.X86.Paging.Tree.rights_iff t Rights.writable fun _ _ => rfl

theorem Translation.executable_iff (t : Translation p) :
    t.rights.executable = true ↔ t.flags.rights.executable = true ∧
      ∀ f ∈ t.links, f.rights.executable = true :=
  Proofs.Machine.X86.Paging.Tree.rights_iff t Rights.executable fun _ _ => rfl

end Silmaril.Machine.X86.Paging
