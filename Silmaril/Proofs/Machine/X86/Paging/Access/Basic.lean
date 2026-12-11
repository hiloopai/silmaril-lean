module

public import Silmaril.Machine.X86.Paging.Access.Defs

public section

namespace Silmaril.Proofs.Machine.X86.Paging.Access

open Silmaril.Machine.X86.Paging

theorem mark_rights {p : Profile} (t : Translation p) (op : Operation) :
    (t.mark op).rights = t.rights := by
  simp only [Translation.rights, Translation.mark, Flags.mark]
  generalize t.links = links
  induction links with
  | nil => rfl
  | cons f fs ih => simp only [List.map_cons, List.foldr_cons, Flags.mark, ih]

end Silmaril.Proofs.Machine.X86.Paging.Access
