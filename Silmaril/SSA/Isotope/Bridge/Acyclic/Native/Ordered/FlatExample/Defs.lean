module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExitExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.ReqExample.Defs

/-! # A checked flat table with a reachable join and two equal-payload exits

The signature of `PreTestKTreeReqExample` (the test, requests `s_l : () → ()`),
input `a`, ordered exits `[(), ()]` (`MultiExitExample.exits`). The captured
flat table `table l sw` has four rows over the ambient `a`:

    0 (x : ())          : case test(x) → 1 | 2          (entry, from `br 0 a`)
    1 (u : unit)        : jump inl(s_l(a)) → 3
    2 (u : unit)        : jump inr(a)      → 3
    3 (p : () + ())     : case p → exit 0 | exit 1      (sw = false)
                          case p → exit 1 | exit 0      (sw = true)

Row `3` is a reachable join of rows `1` and `2`. `flatTerm l sw` is the packed
LetCase term the checked compiler emits (`FlatExample` proves the equality),
and `dFlat l sw` is an explicit derivation of it. `written l sw` is the
structured two-exit code of `MultiExitExample` with the same behaviour
(`twoExit l`, or `swapExit l` when `sw`).
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.FlatExample

open Positional.Capture (Table Scope)
open LetCase.LocallyNameless (Derivation)
open LetCase.Structural.Reply (Γ₀)
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (Sig exitT exitS exitTy dExitT dExitS)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig)
open MultiExitExample (exits twoExit swapExit)

set_option backward.isDefEq.respectTransparency false

/-- Row packet types. -/
abbrev types : Fin 4 → Ty Unit := ![N, .unit, .unit, .coprod N N]

/-- Row `0`: `test(x)`. -/
abbrev classify : Operand Sig (Δa.snoc N) (.coprod .unit .unit) :=
  ⟨.op TSig.test (.bv 0), .op (f := TSig.test) (.bv (ι := 0))⟩

/-- Row `1`: `inl(s_l(a))`. -/
abbrev leftArm (l : Lv) : Operand Sig (Δa.snoc .unit) (.coprod N N) :=
  ⟨.inl (.op (TSig.eprim false l : Sig) (.bv 1)), .inl (.op (f := (TSig.eprim false l : Sig)) (.bv (ι := 1)))⟩

/-- Row `2`: `inr(a)`. -/
abbrev rightArm : Operand Sig (Δa.snoc .unit) (.coprod N N) := ⟨.inr (.bv 1), .inr (.bv (ι := 1))⟩

/-- Row `3` reads its packet. -/
abbrev packet : Operand Sig (Δa.snoc (.coprod N N)) (.coprod N N) := ⟨.bv 0, .bv (ι := 0)⟩

/-- The join row, with the two exits swapped when `sw`. -/
abbrev joinRow : Bool → Positional.Capture.Block Sig Δa types exits (types 3)
  | false => .case packet (.exit (i := 0) rfl) (.exit (i := 1) rfl)
  | true => .case packet (.exit (i := 1) rfl) (.exit (i := 0) rfl)

/-- The flat table. -/
abbrev table (l : Lv) (sw : Bool) : Table Sig Δa exits 3 where
  types := types
  block := fun i =>
    Fin.cases (motive := fun j => Positional.Capture.Block Sig Δa types exits (types j))
      (.case classify (.local 1) (.local 2))
      (fun j => Fin.cases (motive := fun j => Positional.Capture.Block Sig Δa types exits (types j.succ))
        (.jump (leftArm l) (.local 3))
        (fun j => Fin.cases (motive := fun j => Positional.Capture.Block Sig Δa types exits (types j.succ.succ))
          (.jump rightArm (.local 3))
          (fun j => Fin.cases
            (motive := fun j => Positional.Capture.Block Sig Δa types exits (types j.succ.succ.succ))
            (joinRow sw)
            (fun j => j.elim0) j) j) j) i

/-- The entry jumps to row `0` with the input `a`. -/
abbrev entryArg : Operand Sig Δa N := ⟨.bv 0, .bv (ι := 0)⟩

/-- The exit continuation of the join row, after the packet binder. -/
abbrev exitCase : Bool → LetCase.LocallyNameless.Tm Empty Sig 4
  | false => .case (.bv 0) (.inl (.bv 0)) (.inr (.inl (.bv 0)))
  | true => .case (.bv 0) (.inr (.inl (.bv 0))) (.inl (.bv 0))

/-- The packed LetCase term emitted for the table. -/
abbrev flatTerm (l : Lv) (sw : Bool) : LetCase.LocallyNameless.Tm Empty Sig 1 :=
  .let₁ (.bv 0) (.case (.op TSig.test (.bv 0))
    (.let₁ (.inl (.op (TSig.eprim false l : Sig) (.bv 2))) (exitCase sw))
    (.let₁ (.inr (.bv 2)) (exitCase sw)))

/-- An explicit derivation of `flatTerm`. -/
def dFlat (l : Lv) : (sw : Bool) → Derivation Sig Γ₀ Δa (flatTerm l sw) exitTy
  | false => .let₁ .bv (.case (.op (f := TSig.test) .bv)
      (.let₁ (.inl (B := N) (.op (f := (TSig.eprim false l : Sig)) (.bv (ι := 2))))
        (.case (.bv (ι := 0)) (.inl (.bv (ι := 0))) (.inr (.inl (.bv (ι := 0))))))
      (.let₁ (.inr (A := N) (.bv (ι := 2)))
        (.case (.bv (ι := 0)) (.inl (.bv (ι := 0))) (.inr (.inl (.bv (ι := 0)))))))
  | true => .let₁ .bv (.case (.op (f := TSig.test) .bv)
      (.let₁ (.inl (B := N) (.op (f := (TSig.eprim false l : Sig)) (.bv (ι := 2))))
        (.case (.bv (ι := 0)) (.inr (.inl (.bv (ι := 0)))) (.inl (.bv (ι := 0)))))
      (.let₁ (.inr (A := N) (.bv (ι := 2)))
        (.case (.bv (ι := 0)) (.inr (.inl (.bv (ι := 0)))) (.inl (.bv (ι := 0))))))

/-- The structured two-exit code with the same behaviour. -/
abbrev written (l : Lv) : Bool → FiniteExit Sig exits Δa
  | false => twoExit l
  | true => swapExit l

/-- Its packed term (`exitT l`, or `exitS l` when `sw`). -/
abbrev writtenTerm (l : Lv) : Bool → LetCase.LocallyNameless.Tm Empty Sig 1
  | false => exitT l
  | true => exitS l

abbrev dWritten (l : Lv) : (sw : Bool) → Derivation Sig Γ₀ Δa (writtenTerm l sw) exitTy
  | false => dExitT l
  | true => dExitS l

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.FlatExample
