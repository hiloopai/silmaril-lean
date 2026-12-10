module

public import Silmaril.Machine.X86.Paging.Access.Defs
import Silmaril.Proofs.Machine.X86.Paging.Access.Basic

public section

namespace Silmaril.Machine.X86.Paging

variable {p : Profile} (t : Translation p) (op : Operation)

theorem Translation.mark_physical : (t.mark op).physical = t.physical := rfl

theorem Translation.mark_rights : (t.mark op).rights = t.rights :=
  Proofs.Machine.X86.Paging.Access.mark_rights t op

theorem Translation.mark_accessed :
    (t.mark op).flags.accessed = true ∧ ∀ f ∈ (t.mark op).links, f.accessed = true := by
  simp [Translation.mark, Flags.mark]

theorem Translation.mark_dirty :
    (t.mark op).attributes.dirty = true ↔ t.attributes.dirty = true ∨ op = .write := by
  simp [Translation.mark]

theorem Request.apply?_iff (q : Request) (u : Translation p) :
    q.apply? t = some u ↔ q.allowed t.rights = true ∧ t.mark q.op = u := by
  simp [Request.apply?]

end Silmaril.Machine.X86.Paging
