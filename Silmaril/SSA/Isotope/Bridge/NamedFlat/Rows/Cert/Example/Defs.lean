module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Rows.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OpenCert.Defs

/-! # A two-request RTL block whose later request reads a capture

The read-only capture register `x = 7` has type `unit + unit`. Exits go to
label `9` with a `unit + unit` value.

`twoReqR` has two blocks. Block `0` makes two requests:
```
r1 := poll(()); p := r1; r2 := poll(());
case r2 { r3 ⇒ case x { r5 ⇒ br 1 () } { r6 ⇒ br 0 () } }
        { r8 ⇒ br 9 p }
```
After its second request it reads the capture `x` directly to choose a
jump, and on exit it returns the first request's result `p`. Block `1`
polls once and either jumps back to block `0` or exits with its result.

`splitR` is the same program written with one request per block:
- block `0` polls and jumps to block `2` with the result;
- block `1` is unchanged;
- block `2`, with parameter `p`, makes the capture-reading request.

On the SSA side:
- `twoReqG` and `splitG` are the capture-exposing elaborations, where the
  capture is the oldest slot of every block row;
- `row0` certifies `twoReqG`'s block `0` as the first segment `seg1`, which
  passes `r1` on, inlined with the capture-reading tail `tail`;
- `twoReqC` and `splitC` are the open certified graphs.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.CertExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.RunExample (PollOp)
open ObserveExample (N)
open SSA.FiniteSum (append)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- Block `0`: two requests; the later one reads the capture `x` and jumps. -/
def twoReqBlock : CFG.Block (ULift.{1} Nat) (ULift.{1} Nat) PollOp :=
  ⟨N 0, .let1 (N 1) (.app .poll .unit) (.let1 (N 4) (.val (.var (N 1))) (.let1 (N 2) (.app .poll .unit)
    (.term (.case (.val (.var (N 2))) (N 3)
      (.case (.val (.var (N 7))) (N 5) (.br (N 1) .unit) (N 6) (.br (N 0) .unit))
      (N 8) (.br (N 9) (.var (N 4)))))))⟩

/-- Block `1`: one request; back to block `0`, or exit with the result. -/
def pollBack : CFG.Block (ULift.{1} Nat) (ULift.{1} Nat) PollOp :=
  ⟨N 0, .let1 (N 1) (.app .poll .unit)
    (.term (.case (.val (.var (N 1))) (N 2) (.br (N 0) .unit) (N 3) (.br (N 9) (.var (N 1)))))⟩

def twoReqR : CFG (ULift.{1} Nat) (ULift.{1} Nat) PollOp :=
  ⟨.term (.br (N 0) .unit), [(N 0, twoReqBlock), (N 1, pollBack)]⟩

/-- The split table: one request per block. -/
def splitR : CFG (ULift.{1} Nat) (ULift.{1} Nat) PollOp :=
  ⟨.term (.br (N 0) .unit),
    [(N 0, ⟨N 0, .let1 (N 1) (.app .poll .unit) (.term (.br (N 2) (.var (N 1))))⟩),
     (N 1, pollBack),
     (N 2, ⟨N 4, .let1 (N 2) (.app .poll .unit) (.term (.case (.val (.var (N 2))) (N 3)
        (.case (.val (.var (N 7))) (N 5) (.br (N 1) .unit) (N 6) (.br (N 0) .unit))
        (N 8) (.br (N 9) (.var (N 4)))))⟩)]⟩

/-! ## Elaborated SSA -/

/-- The capture context: `x : unit + unit`. -/
abbrev capCtx : BoundCtx (Ty Unit) 1 := (BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU

abbrev exitD : Fin 1 → Ty Unit := fun _ => UU
abbrev twoRows : Fin 2 → Ty Unit := fun _ => Un
abbrev splitRows : Fin 3 → Ty Unit := ![Un, Un, UU]

/-- The first segment: poll, and pass the result on. -/
def seg1 : LambdaSSA.Flat PollOp (1 + 1) 2 := .let₁ (.op .poll .unit) (.br 0 (.bv 0))

def seg1W : Body PollOp (append ![UU] exitD) (capCtx.snoc Un) seg1 :=
  Body.let₁ (A := UU) ⟨.op PollOp.poll .unit, .op .unit⟩ (Body.br 0 ⟨.bv 0, castLD (append_head (M := UU) (D := exitD) 0 rfl).symm
    (LetCase.LocallyNameless.Derivation.bv (β := (capCtx.snoc Un).snoc UU) (ι := 0))⟩)

/-- The tail, parameter `p`: poll, read `x` (`bv 3`), jump; or exit with `p` (`bv 2`). -/
def tail {rows : Nat} (t₁ t₀ : Fin rows) : LambdaSSA.Flat PollOp (rows + 1) 2 :=
  .let₁ (.op .poll .unit) (.case (.bv 0)
    (.case (.bv 3) (.br ⟨t₁.val, by omega⟩ .unit) (.br ⟨t₀.val, by omega⟩ .unit)) (.br (Fin.last rows) (.bv 2)))

theorem append_un {rows : Nat} {R : Fin rows → Ty Unit} (t : Fin rows) (h : R t = Un) :
    append R exitD ⟨t.val, by omega⟩ = Un := by
  rw [show (⟨t.val, by omega⟩ : Fin (rows + 1)) = Fin.castAdd 1 t from rfl, SSA.FiniteSum.append_left, h]

theorem append_exit {rows : Nat} (R : Fin rows → Ty Unit) : append R exitD (Fin.last rows) = UU := by
  rw [show Fin.last rows = Fin.natAdd rows (0 : Fin 1) from rfl, SSA.FiniteSum.append_right]

def tailW {rows : Nat} (R : Fin rows → Ty Unit) (t₁ t₀ : Fin rows) (h₁ : R t₁ = Un) (h₀ : R t₀ = Un) :
    Body PollOp (append R exitD) (capCtx.snoc UU) (tail t₁ t₀) :=
  Body.let₁ (A := UU) ⟨.op PollOp.poll .unit, .op .unit⟩
    (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
      (Body.case (A := Un) (B := Un) ⟨.bv 3, .bv⟩ (Body.br _ ⟨.unit, castLD (append_un t₁ h₁).symm .unit⟩)
        (Body.br _ ⟨.unit, castLD (append_un t₀ h₀).symm .unit⟩))
      (Body.br _ ⟨.bv 2, castLD (append_exit R).symm .bv⟩))

/-- Poll; on `inl` jump to `t`, on `inr` exit with the result (`bv 1`). -/
def back {rows : Nat} (t : Fin rows) : LambdaSSA.Flat PollOp (rows + 1) 2 :=
  .let₁ (.op .poll .unit) (.case (.bv 0) (.br ⟨t.val, by omega⟩ .unit) (.br (Fin.last rows) (.bv 1)))

def backW {rows : Nat} (R : Fin rows → Ty Unit) (t : Fin rows) (h : R t = Un) :
    Body PollOp (append R exitD) (capCtx.snoc Un) (back t) :=
  Body.let₁ (A := UU) ⟨.op PollOp.poll .unit, .op .unit⟩
    (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩ (Body.br _ ⟨.unit, castLD (append_un t h).symm .unit⟩)
      (Body.br _ ⟨.bv 1, castLD (append_exit R).symm .bv⟩))

/-- Poll; jump to `t` with the result. -/
def pass {rows : Nat} (t : Fin rows) : LambdaSSA.Flat PollOp (rows + 1) 2 :=
  .let₁ (.op .poll .unit) (.br ⟨t.val, by omega⟩ (.bv 0))

def passW {rows : Nat} (R : Fin rows → Ty Unit) (t : Fin rows) (h : R t = UU) :
    Body PollOp (append R exitD) (capCtx.snoc Un) (pass t) :=
  Body.let₁ (A := UU) ⟨.op PollOp.poll .unit, .op .unit⟩
    (Body.br _ ⟨.bv 0, castLD (by
      rw [show (⟨t.val, by omega⟩ : Fin (rows + 1)) = Fin.castAdd 1 t from rfl, SSA.FiniteSum.append_left, h]
      rfl) .bv⟩)

/-- Block `0`'s certificate: `seg1`, then the capture-reading tail. -/
def row0 : ORowChain PollOp capCtx twoRows exitD Un := .cons UU seg1W (.last (tailW twoRows 1 0 rfl rfl))

def twoReqG : LambdaSSA.FiniteCFG PollOp 2 1 1 := ⟨.br 0 .unit, ![row0.code, back 0]⟩

def twoReqW : Witness twoReqG capCtx twoRows exitD where
  entry := Body.br 0 ⟨.unit, castLD (append_un (R := twoRows) 0 rfl).symm .unit⟩
  block j := Fin.cases row0.codeW (fun k => Fin.cases (backW twoRows 0 rfl) (fun k => k.elim0) k) j

def splitG : LambdaSSA.FiniteCFG PollOp 3 1 1 := ⟨.br 0 .unit, ![pass 2, back 0, tail 1 0]⟩

def splitW : Witness splitG capCtx splitRows exitD where
  entry := Body.br 0 ⟨.unit, castLD (append_un (R := splitRows) 0 rfl).symm .unit⟩
  block j := Fin.cases (passW splitRows 2 rfl) (fun k => Fin.cases (backW splitRows 0 rfl)
    (fun k => Fin.cases (tailW splitRows 1 0 rfl rfl) (fun k => k.elim0) k) k) j

theorem capCtx_enum (i : Fin 1) : IsEnum (capCtx.get i) := Fin.cases (IsEnum.coprod .unit .unit) (fun k => k.elim0) i

theorem row0_oneRequest : row0.OneRequest :=
  ⟨fun s hs => by
    simp only [row0, ORowChain.mids, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs; rfl, rfl⟩

/-- `twoReqG`, certified: block `0` has one pending split. -/
def twoReqC : OCertGraph Unit PollOp capCtx exitD where
  n := 1
  R := twoRows
  g := twoReqG
  w := twoReqW
  chain := ![row0, .last (backW twoRows 0 rfl)]
  block j := by fin_cases j <;> rfl
  one
    | 0 => row0_oneRequest
    | 1 => ⟨fun s hs => by simp [ORowChain.mids] at hs, rfl⟩
  enum
    | 0 => (⟨.coprod .unit .unit, trivial⟩ : row0.Enum)
    | 1 => trivial
  rowEnum _ := .unit
  entryRow := 0
  entryArg := .unit
  hentry := rfl
  da := .unit
  hfa := rfl

/-- `splitG`, certified: nothing pending. -/
def splitC : OCertGraph Unit PollOp capCtx exitD where
  n := 2
  R := splitRows
  g := splitG
  w := splitW
  chain
    | 0 => .last (passW splitRows 2 rfl)
    | 1 => .last (backW splitRows 0 rfl)
    | 2 => .last (tailW splitRows 1 0 rfl rfl)
  block
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  one
    | 0 => ⟨fun s hs => by simp [ORowChain.mids] at hs, rfl⟩
    | 1 => ⟨fun s hs => by simp [ORowChain.mids] at hs, rfl⟩
    | 2 => ⟨fun s hs => by simp [ORowChain.mids] at hs, rfl⟩
  enum
    | 0 => trivial
    | 1 => trivial
    | 2 => trivial
  rowEnum j := by fin_cases j <;> first | exact .unit | exact .coprod .unit .unit
  entryRow := 0
  entryArg := .unit
  hentry := rfl
  da := .unit
  hfa := rfl

end Silmaril.Isotope.Bridge.NamedFlat.CertExample
