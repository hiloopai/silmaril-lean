module

public import Silmaril.Machine.HDD.Defs

/-! # HDD files against a list of pages

`Tree.pagesAgree t ps i` checks, one number comparison per page, that physical pages
`i, i + 1, …` of the complete tree `t` are the pages `ps`. With `Silmaril.Machine.HDD.Pages.Thms`
it identifies a `File`'s logical bytes with the first `byteLength` bytes of `ps`, so a statement
proved about another representation of the same pages (for example a left-balanced page tree)
transfers to the HDD file without reading its bytes.
-/

@[expose] public section

namespace Silmaril.Machine.HDD.Tree

/-- Physical pages `i, i + 1, …` of `t` have the values of `ps`. -/
def pagesAgree {pageLog height : Nat} (t : Tree pageLog height) :
    List (Sector pageLog) → Nat → Bool
  | [], _ => true
  | p :: ps, i => Nat.beq (t.readPage i).val p.val && pagesAgree t ps (i + 1)

end Silmaril.Machine.HDD.Tree
