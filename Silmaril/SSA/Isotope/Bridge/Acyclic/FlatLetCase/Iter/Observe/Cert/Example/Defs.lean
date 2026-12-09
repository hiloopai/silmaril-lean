module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Cert.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Example.Defs

/-! # Certified graphs: a three-segment row and two inlined rows

- `threeRow` is a row with three polling segments: poll, poll again, poll a
  third time, then jump back to itself. Its depth is `2`.
- `threeC` is the one-row certified graph whose block is `threeRow`.
- `oneC` is the one-block polling graph of #8030, certified with depth `0`.
- `twoC` is #8082's `twoInl`, with both inlined rows certified, so its
  `pending` is `2`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CertExample

open RunExample (PollOp)
open InlineExample (exitTy pollSeg pollSegW)
open InlineRowExample (rowTy row0 oneRow append_units)
open UninlineExample (row1 twoInl twoInlW)

local notation "Un" => (Ty.unit : Ty Unit)

/-- Three polling segments in one row; the last jumps back to row `0`. -/
def threeRow : RowChain PollOp ![Un] exitTy Un := .cons Un pollSegW (.cons Un pollSegW (.last pollSegW))

def threeG : FiniteCFG PollOp 1 1 0 := ⟨.br 0 .unit, fun _ => threeRow.code⟩

def threeW : Witness threeG BoundCtx.nil ![Un] exitTy where
  entry := Body.br 0 ⟨.unit, castLD (append_head 0 rfl).symm .unit⟩
  block j := Fin.cases threeRow.codeW (fun k => k.elim0) j

theorem row0_oneRequest : row0.OneRequest :=
  ⟨fun s hs => by simp only [row0, RowChain.mids, List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs; rfl, rfl⟩

theorem row1_oneRequest : row1.OneRequest :=
  ⟨fun s hs => by simp only [row1, RowChain.mids, List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs; rfl, rfl⟩

theorem oneRow_oneRequest : oneRow.OneRequest := ⟨fun s hs => by simp [oneRow, RowChain.mids] at hs, rfl⟩

theorem threeRow_oneRequest : threeRow.OneRequest :=
  ⟨fun s hs => by simp only [threeRow, RowChain.mids, List.mem_cons, List.not_mem_nil, or_false] at hs
                  rcases hs with rfl | rfl <;> rfl, rfl⟩

/-- The three-segment row, certified. -/
def threeC : CertGraph Unit PollOp exitTy where
  n := 0
  R := ![Un]
  g := threeG
  w := threeW
  chain j := Fin.cases threeRow (fun k => k.elim0) j
  block j := Fin.cases rfl (fun k => k.elim0) j
  one j := Fin.cases threeRow_oneRequest (fun k => k.elim0) j
  enum j := Fin.cases (⟨.unit, .unit, trivial⟩ : threeRow.Enum) (fun k => k.elim0) j
  rowEnum j := Fin.cases IsEnum.unit (fun k => k.elim0) j
  entryRow := 0
  entryArg := .unit
  hentry := rfl
  da := .unit
  hfa := rfl

/-- The one-block polling graph, certified. -/
def oneC : CertGraph Unit PollOp exitTy where
  n := 0
  R := ![Un]
  g := chainGraph InlineExample.one .unit
  w := chainGraphW InlineExample.one (a := .unit) .unit
  chain j := Fin.cases oneRow (fun k => k.elim0) j
  block j := Fin.cases rfl (fun k => k.elim0) j
  one j := Fin.cases oneRow_oneRequest (fun k => k.elim0) j
  enum j := Fin.cases (trivial : oneRow.Enum) (fun k => k.elim0) j
  rowEnum j := Fin.cases IsEnum.unit (fun k => k.elim0) j
  entryRow := 0
  entryArg := .unit
  hentry := rfl
  da := .unit
  hfa := rfl

/-- #8082's two inlined rows, certified. -/
def twoC : CertGraph Unit PollOp exitTy where
  n := 1
  R := rowTy
  g := twoInl
  w := twoInlW
  chain := ![row0, row1]
  block j := by fin_cases j <;> rfl
  one
    | 0 => row0_oneRequest
    | 1 => row1_oneRequest
  enum
    | 0 => (⟨.unit, trivial⟩ : row0.Enum)
    | 1 => (⟨.unit, trivial⟩ : row1.Enum)
  rowEnum _ := .unit
  entryRow := 0
  entryArg := .unit
  hentry := rfl
  da := .unit
  hfa := rfl

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CertExample
