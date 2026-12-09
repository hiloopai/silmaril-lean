module

public import Silmaril.Prelude.Page.Defs
public import Silmaril.Prelude.Page.ListAdapter
public import Silmaril.Prelude.Page.KBytesAdapter

/-! # Page theorems header

Re-exports all page definitions and instances, and provides `SetToList`
instances for `Fin n → UInt8` and `SizedList n`.

## `SetToList` via `instSetToListOfLaws`

`SetToList P n` holds when `toList (set p i b) = (toList p).set i.val b`.
Any page type that satisfies `GetSetSame P n` and `GetSetOther P n` automatically
satisfies `SetToList P n` via the shared constructor:

```lean
PageLike.instSetToListOfLaws
  [PageLike P n] [GetSetSame P n] [GetSetOther P n] : SetToList P n
```

Downstream PRs (e.g. #6720, #6734) can use this directly instead of
reproducing the proof:

```lean
instance : SetToList MyPage n := PageLike.instSetToListOfLaws
```

**Proof strategy**: `List.ext_getElem` reduces to pointwise equality.
Split on whether query position `k` equals write position `i.val`:

- **Same** (`k = i.val`): `List.getElem_set_self` gives `b` on the RHS;
  `GetSetSame` gives `b` on the LHS.
- **Different** (`k ≠ i.val`): `List.getElem_set_ne` leaves the RHS unchanged;
  `GetSetOther` leaves the LHS unchanged.
-/

@[expose] public section

namespace Silmaril

namespace PageLike

universe u

/-- Derive `SetToList P n` from `GetSetSame P n` and `GetSetOther P n`.

This is the **shared constructor** for `SetToList` proofs.  Every page type
with the get-set laws automatically satisfies this:

```lean
instance : SetToList MyPage n := PageLike.instSetToListOfLaws
```

Module: `Silmaril.Prelude.Page.Thms`

Signature:
```lean
theorem PageLike.instSetToListOfLaws
    [PageLike P n] [GetSetSame P n] [GetSetOther P n] : SetToList P n
``` -/
theorem instSetToListOfLaws {P : Type u} {n : Nat}
    [PageLike P n] [GetSetSame P n] [GetSetOther P n] : SetToList P n where
  set_toList p i b := by
    simp only [toList]
    apply List.ext_getElem (by simp [List.length_set])
    intro k hk _
    rw [List.getElem_ofFn]
    have hk' : k < n := by simpa [List.length_ofFn] using hk
    by_cases h : k = i.val
    · subst h
      rw [List.getElem_set_self]
      exact get_set_same p i b
    · rw [List.getElem_set_ne (fun heq => h heq.symm), List.getElem_ofFn]
      exact get_set_other p i ⟨k, hk'⟩ b (fun heq => h (congrArg Fin.val heq).symm)

variable {n : Nat}

/-- `SetToList` for `Fin n → UInt8` via `GetSetSame` and `GetSetOther`. -/
instance : SetToList (Fin n → UInt8) n := instSetToListOfLaws

/-- `SetToList` for `SizedList n` via `GetSetSame` and `GetSetOther`. -/
instance : SetToList (SizedList n) n := instSetToListOfLaws

end PageLike

end Silmaril
