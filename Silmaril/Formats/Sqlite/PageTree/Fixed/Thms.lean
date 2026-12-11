module

public import Silmaril.Formats.Sqlite.File.Observation.Thms
public import Silmaril.Formats.Sqlite.PageTree.Fixed.Defs
import Silmaril.Proofs.Formats.Sqlite.PageTree.Fixed

/-! Terminality of canonical fixed-length SQLite page stores. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.PageTree

open Silmaril.Formats.Sqlite.File.Observation

namespace Store
namespace CanonicalFixed

@[simp] theorem byte_ofFn {n : Nat} (f : Fin n → UInt8) (i : Fin n) :
    byte (ofFn f) i = f i := by
  unfold byte ofFn
  simp

/-- Canonical fixed stores are extensionally equal when their fixed byte observations agree. -/
theorem ext {n : Nat} (x y : CanonicalFixed n)
    (h : ∀ i, byte x i = byte y i) : x = y :=
  Silmaril.Proofs.Formats.Sqlite.PageTree.Fixed.ext x y h

end CanonicalFixed

/-- Canonical fixed page-tree stores are terminal among fixed-width byte implementations. -/
def canonicalFixed_canonical {n : Nat} :
    ObservableBytes.FixedBytes.Canonical (canonicalFixedBytes n) where
  repr := CanonicalFixed.ofFn
  byte_repr := CanonicalFixed.byte_ofFn
  ext := CanonicalFixed.ext

/-- Terminality for checked canonical fixed page-tree store normal forms. -/
theorem canonicalFixed_isTerminal {n : Nat} (A : ObservableBytes.FixedBytes n) :
    ∃! _f : A ⟶ canonicalFixedBytes n, True :=
  ObservableBytes.FixedBytes.canonical_isTerminal canonicalFixed_canonical A

/-- The 512-byte canonical page-tree store normal form is terminal for fixed-width observations. -/
theorem canonicalFixed512_isTerminal (A : ObservableBytes.FixedBytes 512) :
    ∃! _f : A ⟶ canonicalFixedBytes 512, True :=
  canonicalFixed_isTerminal A

/-- The 4 KiB canonical page-tree store normal form is terminal for fixed-width observations. -/
theorem canonicalFixed4096_isTerminal (A : ObservableBytes.FixedBytes 4096) :
    ∃! _f : A ⟶ canonicalFixedBytes 4096, True :=
  canonicalFixed_isTerminal A

end Store

end Silmaril.Formats.Sqlite.PageTree
