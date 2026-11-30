module

public import Silmaril.Compiler.C.Compact.LayoutScalar.Thms
public import Silmaril.Compiler.C.Compact.Scalar.Thms

@[expose] public section
namespace CompilesToExamples.CompactLayoutScalar

open Silmaril.Compiler.C Silmaril.Compiler.C.Compact

def code : Scalar.ErasedExpr := .cast .int (.cast .uchar (.slot .int 0))

def fieldSlot : Scalar.Expr [.int] .int := .slot Scalar.Slot.here
def narrowed : Scalar.Expr [.int] .uchar := .cast .uchar fieldSlot
def typed : Scalar.Expr [.int] .int := .cast .int narrowed

theorem admits : code.asSignedInt [.int] = .ok typed := rfl

def entryEnv (n : Int) : Scalar.Env [.int] := Scalar.Env.ofRead (LayoutScalar.scalarRead n)

theorem slotEvaluates {n : Int} (fits : Layout.SignedType.sint.fits n = true) :
    fieldSlot.eval (entryEnv n) = .ok n := by
  have inRange := LayoutScalar.signedIntRange fits
  simp [fieldSlot, entryEnv, LayoutScalar.scalarRead, Scalar.Slot.here, Scalar.Env.ofRead,
    Scalar.Expr.eval, Scalar.IntType.readSlot, inRange, Except.pure, Pure.pure]

theorem innerEvaluates {n : Int} (fits : Layout.SignedType.sint.fits n = true) :
    narrowed.eval (entryEnv n) = .ok (n % 256) := by
  change (do Scalar.IntType.uchar.cast (← fieldSlot.eval (entryEnv n))) = .ok (n % 256)
  rw [slotEvaluates fits]
  exact Scalar.cast_unsigned (ty := .uchar) rfl n

theorem outerRange (n : Int) : Scalar.IntType.int.inRange (n % 256) = true := by
  have lo := Int.emod_nonneg n (by decide : (256 : Int) ≠ 0)
  have hi := Int.emod_lt_of_pos n (by decide : (0 : Int) < 256)
  change decide (-2147483648 ≤ n % 256 ∧ n % 256 < 2147483648) = true
  exact decide_eq_true ⟨by omega, by omega⟩

theorem innerDefined {n : Int} (fits : Layout.SignedType.sint.fits n = true) :
    narrowed.defined (entryEnv n) :=
  (Scalar.Expr.defined_cast (entryEnv n) .uchar fieldSlot).2 ⟨n, slotEvaluates fits, rfl⟩

theorem outerDefined {n : Int} (fits : Layout.SignedType.sint.fits n = true) :
    typed.defined (entryEnv n) :=
  (Scalar.Expr.defined_cast (entryEnv n) .int narrowed).2 ⟨n % 256, innerEvaluates fits, outerRange n⟩

theorem typedEvaluates {n : Int} (fits : Layout.SignedType.sint.fits n = true) :
    typed.eval (entryEnv n) = .ok (n % 256) := by
  change (do Scalar.IntType.int.cast (← narrowed.eval (entryEnv n))) = .ok (n % 256)
  rw [innerEvaluates fits]
  exact Scalar.cast_inRange (outerRange n)

def view (tag object : Nat) : Layout.Projection := ⟨⟨object, tag, .padded⟩, .value, ⟨.sint, 4⟩⟩

def cells (n : Int) : Layout.Field → Option Int
  | .prefix => some (-3)
  | .value => some n
  | .tail => some 9

def entry (tag object : Nat) (n : Int) : Layout.State where
  objects id := if id = object then some (.struct tag .padded (cells n)) else none

def projected (n : Int) : LayoutScalar.ProjectedState :=
  ⟨{ observed := some n }, LayoutScalar.scalarEntry n⟩

theorem entries {tag object base : Nat} {n : Int} (aligned : base % 4 = 0)
    (fits : Layout.SignedType.sint.fits n = true) :
    LayoutScalar.EntryRel (view tag object) base n (entry tag object n) (projected n) :=
  ⟨⟨cells n, by simp [entry, view], rfl, rfl, rfl⟩, aligned, rfl, rfl, fits, rfl⟩

theorem compactResult (tag object : Nat) {n : Int} (fits : Layout.SignedType.sint.fits n = true) :
    LayoutScalar.run (view tag object) .int code (entry tag object n) =
      .ok (⟨.int, n % 256⟩, entry tag object n) := by
  have atField := (LayoutScalar.memberEntry (entries (tag := tag) (object := object)
    (base := 0) (n := n) rfl fits)).1
  have loaded : Layout.readMember (entry tag object n) (view tag object).ref (view tag object).field =
      .ok (.signed .sint n) := by
    unfold Layout.readMember
    rw [atField]
    change Layout.readSigned .sint (some n) = _
    simp [Layout.readSigned, fits]
  have evaluated : Layout.semantics.eval (.member (view tag object).ref (view tag object).field) (entry tag object n) =
      .ok (.signed .sint n, entry tag object n) := by
    simp [Layout.semantics, Layout.evalValue, loaded, Except.map]
  have admitted : code.admit [.int] .int = .ok typed := admits
  have casted := typedEvaluates fits
  change typed.eval (Scalar.Env.ofRead (LayoutScalar.scalarRead n)) = _ at casted
  simp [LayoutScalar.run, LayoutScalar.readLayout, Flow.Step.bind, evaluated,
    LayoutScalar.resume, admitted, casted, Except.mapError, Except.map]

theorem modelAgrees (tag object : Nat) {n : Int} (fits : Layout.SignedType.sint.fits n = true) :
    Flow.ResultRel (LayoutScalar.EntryRel (view tag object) 0 n) Eq Eq
      (.ok (⟨.int, n % 256⟩, entry tag object n))
      (LayoutScalar.runProjected (view tag object) .int code (projected n)) := by
  rw [← compactResult tag object fits]
  exact LayoutScalar.run_agrees (view tag object) 0 n .int code (entries rfl fits)

example : LayoutScalar.run (view 3 7) .int code (entry 4 7 (-1)) =
    .error (.inl .identityMismatch) := rfl

example : LayoutScalar.run (view 3 7) .int (.slot .int 1) (entry 3 7 37) =
    .error (.inr (.unsupported "compact scalar literal or slot outside typed scope")) := rfl

example : LayoutScalar.run (view 3 7) .schar (.cast .schar (.slot .int 0)) (entry 3 7 300) =
    .error (.inr (.unsupported "compact scalar signed cast outside destination range")) := rfl

end CompilesToExamples.CompactLayoutScalar
