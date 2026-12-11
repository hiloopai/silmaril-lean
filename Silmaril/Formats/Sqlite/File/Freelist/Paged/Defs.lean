module

public import Silmaril.Formats.Sqlite.File.Freelist.Chain.Defs
public import Silmaril.Formats.Sqlite.File.PageRead.Defs

/-! # Freelist observations on one-based full pages -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File

/-- Use an established descriptor and logical count. The requested trunk
must be a complete storage page. Only its usable prefix is interpreted.
This local relation does not require reads of free leaf bodies. -/
def FreelistTrunk.OnPages (h : Header) (count : Nat) (read : PageRead) (number : Nat)
    (t : FreelistTrunk) : Prop :=
  t.Local h count number ∧ t.Fits h.usableSize ∧
    ∃ bs, read number = some bs ∧ bs.length = h.pageSize ∧
      FreelistTrunk.Wire (View.ofBytes (Bytes.ofList (bs.take h.usableSize))) t

/-- Link and role checks over the same descriptor and page observation.
The caller binds the header to page one and establishes the count separately. -/
def Freelist.OnPages (h : Header) (count : Nat) (read : PageRead) (fl : Freelist) : Prop :=
  Freelist.Valid (FreelistTrunk.OnPages h count read) h.freelistTrunk h.freelistCount fl

end Silmaril.Formats.Sqlite.File
