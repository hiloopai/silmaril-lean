module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Exit.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.PairReply.Example.Defs

/-! # A reachable-ranked flat table destructuring an effectful pair reply

The signature of `PreTestPairReplyExample`: the pure test
`test : () → unit + unit` and requests `r_l : () → () × ()` whose reply is a
pair of atoms. Captured input `a`, one exit of payload `()`. `graph l sw` is a
typed `FiniteCFG` with rows `0 … 2`; the exit is label `3`:

    entry           : let (y, z) = r_l(a) in
                      case test(y) of inl _ => br 0 z | inr _ => br 0 y     (sw = false)
                      case test(y) of inl _ => br 0 y | inr _ => br 0 z     (sw = true)
    0 (x : ())      : br 3 x
    1 (u : ())      : let (y', z') = r_l(a) in br 2 z'                       (unreachable)
    2 (u : ())      : br 1 u                                                 (unreachable)

The entry evaluates the effectful pair-producing request once, binds its
first and second component, tests the first, and jumps to the row `0` with
the selected component. Rows `1` and `2` form an unreachable cycle, and row
`1` itself destructures a pair. `flatTerm l sw` is the packed term emitted by
`compileReachable`; `pickTerm l sw` is the LetCase term of
`PreTestPairReplyExample.pick` (or `swapped`).
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.FlatPairExample

open FlatLetCase
open LetCase.LocallyNameless (Derivation)
open LetCase.Structural.Reply (Γ₀)
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestPairReplyExample (Sig r Δa)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig)

set_option backward.isDefEq.respectTransparency false

abbrev rowTypes : Fin 3 → Ty Unit := fun _ => N
abbrev exitTypes : Fin 1 → Ty Unit := fun _ => N
abbrev exits : LCtx (Ty Unit) := List.ofFn exitTypes
abbrev L4 := SSA.FiniteSum.append rowTypes exitTypes

/-- The entry: destructure `r_l(a)`, test the first component, jump to row `0`
with the second (or, when `sw`, the first). -/
abbrev entryF (l : Lv) : Bool → Flat Sig 4 1
  | false => .let₂ (.op (r l) (.bv 0)) (.case (.op TSig.test (.bv 1)) (.br 0 (.bv 1)) (.br 0 (.bv 2)))
  | true => .let₂ (.op (r l) (.bv 0)) (.case (.op TSig.test (.bv 1)) (.br 0 (.bv 2)) (.br 0 (.bv 1)))

abbrev row0 : Flat Sig 4 2 := .br 3 (.bv 0)
abbrev row1 (l : Lv) : Flat Sig 4 2 := .let₂ (.op (r l) (.bv 1)) (.br 2 (.bv 0))
abbrev row2 : Flat Sig 4 2 := .br 1 (.bv 0)

abbrev graph (l : Lv) (sw : Bool) : FiniteCFG Sig 3 1 1 where
  entry := entryF l sw
  block := ![row0, row1 l, row2]

def bodyE (l : Lv) : (sw : Bool) → FlatLetCase.Body Sig L4 Δa (entryF l sw)
  | false => .let₂ (A := N) (B := N) ⟨.op (r l) (.bv 0), .op (f := r l) (.bv (ι := 0))⟩
      (.case ⟨.op TSig.test (.bv 1), .op (f := TSig.test) (.bv (ι := 1))⟩
        (.br (L := L4) 0 ⟨.bv 1, .bv (ι := 1)⟩) (.br (L := L4) 0 ⟨.bv 2, .bv (ι := 2)⟩))
  | true => .let₂ (A := N) (B := N) ⟨.op (r l) (.bv 0), .op (f := r l) (.bv (ι := 0))⟩
      (.case ⟨.op TSig.test (.bv 1), .op (f := TSig.test) (.bv (ι := 1))⟩
        (.br (L := L4) 0 ⟨.bv 2, .bv (ι := 2)⟩) (.br (L := L4) 0 ⟨.bv 1, .bv (ι := 1)⟩))

def body0 : FlatLetCase.Body Sig L4 (Δa.snoc N) row0 := .br (L := L4) 3 ⟨.bv 0, .bv (ι := 0)⟩

def body1 (l : Lv) : FlatLetCase.Body Sig L4 (Δa.snoc N) (row1 l) :=
  .let₂ (A := N) (B := N) ⟨.op (r l) (.bv 1), .op (f := r l) (.bv (ι := 1))⟩
    (.br (L := L4) 2 ⟨.bv 0, .bv (ι := 0)⟩)

def body2 : FlatLetCase.Body Sig L4 (Δa.snoc N) row2 := .br (L := L4) 1 ⟨.bv 0, .bv (ι := 0)⟩

/-- The typed witness (all rows, including the dead cycle, are typed). -/
def witness (l : Lv) (sw : Bool) : Witness (graph l sw) Δa rowTypes exitTypes where
  entry := bodyE l sw
  block
    | ⟨0, _⟩ => body0
    | ⟨1, _⟩ => body1 l
    | ⟨2, _⟩ => body2

/-- The packed term emitted by `compileReachable`. -/
abbrev flatTerm (l : Lv) : Bool → LetCase.LocallyNameless.Tm Empty Sig 1
  | false => .let₂ (.op (r l) (.bv 0))
      (.case (.op TSig.test (.bv 1)) (.let₁ (.bv 1) (.inl (.bv 0))) (.let₁ (.bv 2) (.inl (.bv 0))))
  | true => .let₂ (.op (r l) (.bv 0))
      (.case (.op TSig.test (.bv 1)) (.let₁ (.bv 2) (.inl (.bv 0))) (.let₁ (.bv 1) (.inl (.bv 0))))

def dFlat (l : Lv) : (sw : Bool) → Derivation Sig Γ₀ Δa (flatTerm l sw) (.coprod N .empty)
  | false => .let₂ (A := N) (B := N) (.op (f := r l) .bv)
      (.case (A := .unit) (B := .unit) (.op (f := TSig.test) (.bv (ι := 1)))
        (.let₁ (.bv (ι := 1)) (.inl .bv)) (.let₁ (.bv (ι := 2)) (.inl .bv)))
  | true => .let₂ (A := N) (B := N) (.op (f := r l) .bv)
      (.case (A := .unit) (B := .unit) (.op (f := TSig.test) (.bv (ι := 1)))
        (.let₁ (.bv (ι := 2)) (.inl .bv)) (.let₁ (.bv (ι := 1)) (.inl .bv)))

/-- `PreTestPairReplyExample.pick` (or `swapped`) as a LetCase term. -/
abbrev pickTerm (l : Lv) : Bool → LetCase.LocallyNameless.Tm Empty Sig 1
  | false => .let₂ (.op (r l) (.bv 0)) (.case (.op TSig.test (.bv 1)) (.bv 1) (.bv 2))
  | true => .let₂ (.op (r l) (.bv 0)) (.case (.op TSig.test (.bv 1)) (.bv 2) (.bv 1))

def dPick (l : Lv) : (sw : Bool) → Derivation Sig Γ₀ Δa (pickTerm l sw) N
  | false => .let₂ (A := N) (B := N) (.op (f := r l) .bv)
      (.case (A := .unit) (B := .unit) (.op (f := TSig.test) (.bv (ι := 1))) (.bv (ι := 1)) (.bv (ι := 2)))
  | true => .let₂ (A := N) (B := N) (.op (f := r l) .bv)
      (.case (A := .unit) (B := .unit) (.op (f := TSig.test) (.bv (ι := 1))) (.bv (ι := 2)) (.bv (ι := 1)))

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.FlatPairExample
