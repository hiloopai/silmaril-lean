module

public import Silmaril.Prelude.Page.Defs

/-! # Sized list adapter for `PageLike`

The subtype `{l : List UInt8 // l.length = n}` is a `PageLike` page of `n` bytes.

- `get p i = p.1[i.val]'(p.2 ▸ i.isLt)` — the `i`-th byte.
- `set p i b = ⟨p.1.set i.val b, ...⟩` — replace byte `i` with `b`.

Laws `GetSetSame` and `GetSetOther` hold via `List.getElem_set_self` and
`List.getElem_set_ne`.

**Cost note**: `List.set` and list indexing are both O(i) since `List` is
a linked list. For large pages or frequent random access, prefer the
`Fin n → UInt8` instance (O(1) each) or the `KBytes` adapter
(`Silmaril.Prelude.Page.KBytesAdapter`, O(log n) each on a balanced tree).
-/

@[expose] public section

namespace Silmaril

universe u

/-- A concrete sized page backed by a list of exactly `n` bytes. -/
abbrev SizedList (n : Nat) := {l : List UInt8 // l.length = n}

namespace SizedList

/-- The all-zeros page of `n` bytes. -/
def zeros (n : Nat) : SizedList n :=
  ⟨List.replicate n 0, by simp⟩

end SizedList

namespace PageLike

variable {n : Nat}

/-- Sized list page: get is list indexing, set is `List.set`. -/
instance instSizedList : PageLike (SizedList n) n where
  get p i := p.1[i.val]'(Nat.lt_of_lt_of_eq i.isLt p.2.symm)
  set p i b := ⟨p.1.set i.val b, by rw [List.length_set, p.2]⟩

instance : GetSetSame (SizedList n) n where
  get_set_same p i b :=
    show (p.1.set i.val b)[i.val]'_ = b from List.getElem_set_self _

instance : GetSetOther (SizedList n) n where
  get_set_other p i j b h :=
    show (p.1.set i.val b)[j.val]'_ = p.1[j.val]'_ from
      List.getElem_set_ne (fun heq => h (Fin.ext heq)) _

end PageLike

end Silmaril
