module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OpenCert.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Example.Defs

/-! # An inlined row that reads a capture in its later segment

The graph has one read-only capture `b : unit + unit`. Every block polls,
and on `inr` exits with `()`.
- Row `0` is inlined from two segments:
  - `seg1` polls and, on `inl`, continues to the second segment;
  - `readSeg 1 0` polls again and, on `inl`, reads `b` *directly*: it jumps
    to row `1` on `inl` and back to row `0` on `inr`.
- Row `1` is `pollTo2 0`: it polls, then jumps back to row `0`.

`capG` is that open graph. In its inlined row the second segment reads `b`
under the first segment's binders.

`capSplit` is the hand-split form, with three one-request rows:
- row `0` is the first segment, jumping to the fresh row `2`;
- row `1` is unchanged;
- row `2` is the capture-reading segment.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CapExample

open SSA.FiniteSum (append)
open RunExample (PollOp)
open InlineExample (exitTy append_seg)
open InlineRowExample (append_units)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- One read-only capture `b : unit + unit`. -/
abbrev capβ : BoundCtx (Ty Unit) 1 := (BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU

/-- `r := poll(()); case r {_ ⇒ next ()} {_ ⇒ exit ()}`, under the capture. -/
def seg1 : Flat PollOp (1 + 1) 2 := .let₁ (.op .poll .unit) (.case (.bv 0) (.br 0 .unit) (.br 1 .unit))

def seg1W : Body PollOp (append ![Un] exitTy) (capβ.snoc Un) seg1 :=
  Body.let₁ (A := UU) ⟨.op PollOp.poll .unit, .op .unit⟩
    (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩ (Body.br _ ⟨.unit, castLD (append_seg _).symm .unit⟩)
      (Body.br _ ⟨.unit, castLD (append_seg _).symm .unit⟩))

/-- `r := poll(()); case r {_ ⇒ br t ()} {_ ⇒ exit ()}`, under the capture. -/
def pollTo2 {rows : Nat} (t : Fin rows) : Flat PollOp (rows + 1) 2 :=
  .let₁ (.op .poll .unit) (.case (.bv 0) (.br ⟨t.val, by omega⟩ .unit) (.br (Fin.last rows) .unit))

def pollTo2W {rows : Nat} (t : Fin rows) :
    Body PollOp (append (fun _ : Fin rows => Un) exitTy) (capβ.snoc Un) (pollTo2 t) :=
  Body.let₁ (A := UU) ⟨.op PollOp.poll .unit, .op .unit⟩
    (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩ (Body.br _ ⟨.unit, castLD (append_units _).symm .unit⟩)
      (Body.br _ ⟨.unit, castLD (append_units _).symm .unit⟩))

/-- `r := poll(()); case r {_ ⇒ case b {_ ⇒ br t₁ ()} {_ ⇒ br t₀ ()}} {_ ⇒ exit ()}`:
the capture `b` is `bv 3` under the two local binders and the parameter. -/
def readSeg {rows : Nat} (t₁ t₀ : Fin rows) : Flat PollOp (rows + 1) 2 :=
  .let₁ (.op .poll .unit) (.case (.bv 0)
    (.case (.bv 3) (.br ⟨t₁.val, by omega⟩ .unit) (.br ⟨t₀.val, by omega⟩ .unit)) (.br (Fin.last rows) .unit))

def readSegW {rows : Nat} (t₁ t₀ : Fin rows) :
    Body PollOp (append (fun _ : Fin rows => Un) exitTy) (capβ.snoc Un) (readSeg t₁ t₀) :=
  Body.let₁ (A := UU) ⟨.op PollOp.poll .unit, .op .unit⟩
    (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
      (Body.case (A := Un) (B := Un) ⟨.bv 3, .bv⟩ (Body.br _ ⟨.unit, castLD (append_units _).symm .unit⟩)
        (Body.br _ ⟨.unit, castLD (append_units _).symm .unit⟩))
      (Body.br _ ⟨.unit, castLD (append_units _).symm .unit⟩))

abbrev capR : Fin 2 → Ty Unit := fun _ => Un
abbrev splitR : Fin 3 → Ty Unit := fun _ => Un

/-- Row `0`: poll, poll again, then read `b` and jump. -/
def capRow : ORowChain PollOp capβ capR exitTy Un := .cons Un seg1W (.last (readSegW 1 0))

def capG : FiniteCFG PollOp 2 1 1 := ⟨.br 0 .unit, ![capRow.code, pollTo2 0]⟩

def capW : Witness capG capβ capR exitTy where
  entry := Body.br 0 ⟨.unit, castLD (append_units 0).symm .unit⟩
  block j := Fin.cases capRow.codeW (fun k => Fin.cases (pollTo2W 0) (fun k => k.elim0) k) j

/-- The hand-split form: three one-request rows. -/
def capSplit : FiniteCFG PollOp 3 1 1 := ⟨.br 0 .unit, ![pollTo2 2, pollTo2 0, readSeg 1 0]⟩

def capSplitW : Witness capSplit capβ splitR exitTy where
  entry := Body.br 0 ⟨.unit, castLD (append_units 0).symm .unit⟩
  block j := Fin.cases (pollTo2W 2) (fun k => Fin.cases (pollTo2W 0) (fun k => Fin.cases (readSegW 1 0)
    (fun k => k.elim0) k) k) j

theorem capβ_enum (i : Fin 1) : IsEnum (capβ.get i) := Fin.cases (IsEnum.coprod .unit .unit) (fun k => k.elim0) i

/-- The open graph, certified (one pending split). -/
def capC : OCertGraph Unit PollOp capβ exitTy where
  n := 1
  R := capR
  g := capG
  w := capW
  chain := ![capRow, .last (pollTo2W 0)]
  block j := by fin_cases j <;> rfl
  one
    | 0 => ⟨fun s hs => by
        simp only [Matrix.cons_val_zero, capRow, ORowChain.mids, List.mem_cons, List.not_mem_nil,
          or_false] at hs
        subst hs; rfl, rfl⟩
    | 1 => ⟨fun s hs => by simp [ORowChain.mids] at hs, rfl⟩
  enum
    | 0 => (⟨.unit, trivial⟩ : capRow.Enum)
    | 1 => trivial
  rowEnum _ := .unit
  entryRow := 0
  entryArg := .unit
  hentry := rfl
  da := .unit
  hfa := rfl

/-- The hand-split form, certified (nothing pending). -/
def capSplitC : OCertGraph Unit PollOp capβ exitTy where
  n := 2
  R := splitR
  g := capSplit
  w := capSplitW
  chain := ![(.last (pollTo2W 2) : ORowChain PollOp capβ splitR exitTy Un), .last (pollTo2W 0),
    .last (readSegW 1 0)]
  block j := by fin_cases j <;> rfl
  one j := by fin_cases j <;> exact ⟨fun s hs => by simp [ORowChain.mids] at hs, rfl⟩
  enum j := by fin_cases j <;> trivial
  rowEnum _ := .unit
  entryRow := 0
  entryArg := .unit
  hentry := rfl
  da := .unit
  hfa := rfl

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CapExample
