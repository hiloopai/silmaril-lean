module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Exit.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FlatExample.Defs

/-! # A reachable-ranked flat table with a join, a `let` row and a dead cycle

The signature of `PreTestKTreeReqExample` (the test, requests `s_l : () → ()`),
captured input `a`, ordered exits `[(), ()]`. `graph l sw` is a typed
`FiniteCFG` with five rows; local labels are `0 … 4`, exits are `5`, `6`:

    entry               : case test(a) → br 1 u | br 2 u
    0 (p : () + ())     : case p → br 5 y | br 6 z           (sw = false)
                          case p → br 6 y | br 5 z           (sw = true)
    1 (u : unit)        : let y = s_l(a) in let p = inl y in br 0 p
    2 (u : unit)        : let p = inr a in br 0 p
    3 (u : unit)        : br 4 u                              (unreachable)
    4 (u : unit)        : br 3 u                              (unreachable)

Row `0` is a reachable join of rows `1` and `2`. Rows `3` and `4` form a
cycle that the entry never reaches. `flatTerm l sw` is the packed term
emitted by `compileReachable` (proved in `FlatReachExample`), and `dFlat` is
an explicit derivation of it.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.FlatReachExample

open FlatLetCase
open LetCase.LocallyNameless (Derivation)
open LetCase.Structural.Reply (Γ₀)
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (Sig exitTy)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig)
open MultiExitExample (exitTypes)

set_option backward.isDefEq.respectTransparency false

/-- Row packet types. -/
abbrev rowTypes : Fin 5 → Ty Unit := ![.coprod N N, .unit, .unit, .unit, .unit]

abbrev L7 := SSA.FiniteSum.append rowTypes exitTypes

/-- Row `0`, the join: return the packet's summand at exit `0` or `1`. -/
abbrev row0 : Bool → Flat Sig 7 2
  | false => .case (.bv 0) (.br 5 (.bv 0)) (.br 6 (.bv 0))
  | true => .case (.bv 0) (.br 6 (.bv 0)) (.br 5 (.bv 0))

/-- Row `1`: `let y = s_l(a) in let p = inl y in br 0 p`. -/
abbrev row1 (l : Lv) : Flat Sig 7 2 :=
  .let₁ (.op (TSig.eprim false l : Sig) (.bv 1)) (.let₁ (.inl (.bv 0)) (.br 0 (.bv 0)))

/-- Row `2`: `let p = inr a in br 0 p`. -/
abbrev row2 : Flat Sig 7 2 := .let₁ (.inr (.bv 1)) (.br 0 (.bv 0))

/-- Rows `3` and `4`: an unreachable cycle. -/
abbrev row3 : Flat Sig 7 2 := .br 4 (.bv 0)
abbrev row4 : Flat Sig 7 2 := .br 3 (.bv 0)

/-- Entry: `case test(a) of inl u => br 1 u | inr u => br 2 u`. -/
abbrev entryF : Flat Sig 7 1 := .case (.op TSig.test (.bv 0)) (.br 1 (.bv 0)) (.br 2 (.bv 0))

/-- The flat table. -/
abbrev graph (l : Lv) (sw : Bool) : FiniteCFG Sig 5 2 1 where
  entry := entryF
  block := ![row0 sw, row1 l, row2, row3, row4]

def body0 : (sw : Bool) → FlatLetCase.Body Sig L7 (Δa.snoc (.coprod N N)) (row0 sw)
  | false => .case ⟨.bv 0, .bv (ι := 0)⟩ (.br 5 ⟨.bv 0, .bv (ι := 0)⟩) (.br 6 ⟨.bv 0, .bv (ι := 0)⟩)
  | true => .case ⟨.bv 0, .bv (ι := 0)⟩ (.br 6 ⟨.bv 0, .bv (ι := 0)⟩) (.br 5 ⟨.bv 0, .bv (ι := 0)⟩)

def body1 (l : Lv) : FlatLetCase.Body Sig L7 (Δa.snoc .unit) (row1 l) :=
  .let₁ ⟨.op (TSig.eprim false l : Sig) (.bv 1), .op (f := (TSig.eprim false l : Sig)) (.bv (ι := 1))⟩
    (.let₁ ⟨.inl (.bv 0), .inl (B := N) (.bv (ι := 0))⟩ (.br (L := L7) 0 ⟨.bv 0, .bv (ι := 0)⟩))

def body2 : FlatLetCase.Body Sig L7 (Δa.snoc .unit) row2 :=
  .let₁ ⟨.inr (.bv 1), .inr (A := N) (.bv (ι := 1))⟩ (.br (L := L7) 0 ⟨.bv 0, .bv (ι := 0)⟩)

def body3 : FlatLetCase.Body Sig L7 (Δa.snoc .unit) row3 := .br (L := L7) 4 ⟨.bv 0, .bv (ι := 0)⟩

def body4 : FlatLetCase.Body Sig L7 (Δa.snoc .unit) row4 := .br (L := L7) 3 ⟨.bv 0, .bv (ι := 0)⟩

def bodyE : FlatLetCase.Body Sig L7 Δa entryF :=
  .case ⟨.op TSig.test (.bv 0), .op (f := TSig.test) (.bv (ι := 0))⟩
    (.br 1 ⟨.bv 0, .bv (ι := 0)⟩) (.br 2 ⟨.bv 0, .bv (ι := 0)⟩)

/-- The typed witness of the written table (all five rows, including the dead
cycle, are typed). -/
def witness (l : Lv) (sw : Bool) : Witness (graph l sw) Δa rowTypes exitTypes where
  entry := bodyE
  block
    | ⟨0, _⟩ => body0 sw
    | ⟨1, _⟩ => body1 l
    | ⟨2, _⟩ => body2
    | ⟨3, _⟩ => body3
    | ⟨4, _⟩ => body4

/-- The join row's packed continuation (after the packet binder). -/
abbrev joinTerm {m : Nat} : Bool → LetCase.LocallyNameless.Tm Empty Sig (m + 1)
  | false => .case (.bv 0) (.inl (.bv 0)) (.inr (.inl (.bv 0)))
  | true => .case (.bv 0) (.inr (.inl (.bv 0))) (.inl (.bv 0))

/-- The packed term emitted by `compileReachable`. -/
abbrev flatTerm (l : Lv) (sw : Bool) : LetCase.LocallyNameless.Tm Empty Sig 1 :=
  .case (.op TSig.test (.bv 0))
    (.let₁ (.bv 0) (.let₁ (.op (TSig.eprim false l : Sig) (.bv 2))
      (.let₁ (.inl (.bv 0)) (.let₁ (.bv 0) (joinTerm sw)))))
    (.let₁ (.bv 0) (.let₁ (.inr (.bv 2)) (.let₁ (.bv 0) (joinTerm sw))))

/-- An explicit derivation of `flatTerm`. -/
def dFlat (l : Lv) : (sw : Bool) → Derivation Sig Γ₀ Δa (flatTerm l sw) exitTy
  | false => .case (.op (f := TSig.test) .bv)
      (.let₁ .bv (.let₁ (.op (f := (TSig.eprim false l : Sig)) (.bv (ι := 2)))
        (.let₁ (.inl (B := N) .bv) (.let₁ .bv
          (.case (A := N) (B := N) (.bv (ι := 0)) (.inl (.bv (ι := 0))) (.inr (.inl (.bv (ι := 0)))))))))
      (.let₁ .bv (.let₁ (.inr (A := N) (.bv (ι := 2))) (.let₁ .bv
          (.case (A := N) (B := N) (.bv (ι := 0)) (.inl (.bv (ι := 0))) (.inr (.inl (.bv (ι := 0))))))))
  | true => .case (.op (f := TSig.test) .bv)
      (.let₁ .bv (.let₁ (.op (f := (TSig.eprim false l : Sig)) (.bv (ι := 2)))
        (.let₁ (.inl (B := N) .bv) (.let₁ .bv
          (.case (A := N) (B := N) (.bv (ι := 0)) (.inr (.inl (.bv (ι := 0)))) (.inl (.bv (ι := 0))))))))
      (.let₁ .bv (.let₁ (.inr (A := N) (.bv (ι := 2))) (.let₁ .bv
          (.case (A := N) (B := N) (.bv (ι := 0)) (.inr (.inl (.bv (ι := 0)))) (.inl (.bv (ι := 0)))))))

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.FlatReachExample
