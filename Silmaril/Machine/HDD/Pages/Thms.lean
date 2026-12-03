module

public import Silmaril.Machine.HDD.Pages.Defs
public import Silmaril.Machine.HDD.Thms
public import Silmaril.Prelude.Paged.Defs
public import Silmaril.Prelude.PackedNat.Bytes.Defs
import Silmaril.Proofs.Machine.HDD.Pages

/-! # HDD files against a list of pages: theorems

* `Tree.toList_eq_pages`: the dense bytes of a tree are its physical pages in order.
* `File.toList_eq_of_pagesAgree`: if the file's first `⌈byteLength / 2 ^ pageLog⌉` physical
  pages are `ps` (`pagesAgree`, one comparison per page), its logical bytes are the first
  `byteLength` bytes of `ps`. Padding past the end of the file is not part of either side.
-/

@[expose] public section

namespace Silmaril.Machine.HDD

theorem Tree.toList_eq_pages {pageLog height : Nat} (t : Tree pageLog height) :
    t.toList = (List.range (2 ^ height)).flatMap fun i => PackedNat.toListLE (t.readPage i) :=
  Proofs.Machine.HDD.Pages.toList_eq_pages t

/-- **The logical bytes of an HDD file from a list of its pages.** -/
theorem File.toList_eq_of_pagesAgree {pageLog : Nat} (f : File pageLog) (ps : List (Sector pageLog))
    (hlen : ps.length = pageCount (2 ^ pageLog) f.byteLength) (hagree : f.root.pagesAgree ps 0 = true) :
    f.toList = (ps.flatMap PackedNat.toListLE).take f.byteLength :=
  Proofs.Machine.HDD.Pages.toList_eq_of_pagesAgree f ps hlen hagree

end Silmaril.Machine.HDD
