module

public import Silmaril.Calculi.MLIRSSA.CF.Scalar.Thms
public import Silmaril.Calculi.MLIRSSA.CF.Validation
public import Silmaril.Calculi.MLIRSSA.CF.WordModel.Thms

/-! Argument order, same-typed destinations, capture, modular arithmetic and feedback. -/

namespace Silmaril.MLIRSSA.CF.Checks

open MLIR.Arith (Width Env)
open MLIR.Pure (i1)
open SSA.SeaOfNodes.Loop.MLIR.CF (WordOp evalWord)

private abbrev byte : Width := ⟨8, by decide⟩
private abbrev pair := [byte, byte]
private abbrev inputs := [i1, byte, byte]

/-- Both destinations receive the last two inputs in reverse order. Only
the first destination adds them and reads the captured original first byte. -/
private def branch : Graph WordOp [pair, pair] inputs pair where
  entry := .terminator (.condBr .here
    ⟨.head, .cons (.there (.there .here)) (.cons (.there .here) .nil)⟩
    ⟨.tail .head, .cons (.there (.there .here)) (.cons (.there .here) .nil)⟩)
  block
    | .head => .letOp (.binary byte .addi) (.cons .here (.cons (.there .here) .nil))
        (.terminator (.ret (.cons .here (.cons (.there (.there (.there (.there .here)))) .nil))))
    | .tail .head => .terminator (.ret (.cons .here (.cons (.there .here) .nil)))
    | .tail (.tail l) => nomatch l

private def input (b : BitVec 1) : Env inputs := .cons b (.cons 200#8 (.cons 61#8 .nil))
private def result (v : BitVec 8) : Env pair := .cons v (.cons 200#8 .nil)

example : branch.run evalWord 1 (input 1#1) = none := rfl

example : jumps evalWord (native branch) (input 1#1) 0 (wordPacket evalWord (result 5#8)) :=
  (native_iff _ _ _ _).2 ⟨2, rfl⟩

example : resultTag evalWord (result 61#8) ∈
    (interp evalWord).interpL ((ordinary branch).der.reg (ordinary branch).prog).tr
      (initial evalWord (input 0#1)) :=
  (ordinary_iff _ _ _ _).2 ⟨2, rfl⟩

private def spin : Graph WordOp [[]] [] [] where
  entry := .terminator (.br ⟨.head, .nil⟩)
  block | .head => .terminator (.br ⟨.head, .nil⟩) | .tail l => nomatch l

private theorem spins (n : Nat) : spin.run evalWord n .nil = none := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

example : ¬ ∃ l v, jumps evalWord (native spin) (.nil : Env []) l v :=
  (diverges_iff _ _ _).1 spins

private def immediate : Graph WordOp [] [] [] where
  entry := .terminator (.ret .nil)
  block l := nomatch l

example : jumps evalWord (native immediate) (.nil : Env []) 0 .unit :=
  (native_iff evalWord immediate .nil .nil).2 ⟨1, rfl⟩

private abbrev bits := [i1, i1]
private abbrev boundary : Interface := ⟨bits, bits⟩

private def relay : Graph WordOp [bits] bits bits where
  entry := .terminator (.br ⟨.head, .cons (.there .here) (.cons .here .nil)⟩)
  block
    | .head => .terminator (.ret (.cons .here (.cons (.there .here) .nil)))
    | .tail l => nomatch l

private def direct (swap : Bool) : Graph WordOp [] bits bits where
  entry := .terminator (.ret (if swap then .cons (.there .here) (.cons .here .nil)
    else .cons .here (.cons (.there .here) .nil)))
  block l := nomatch l

/-- Eliminate the forwarding block. All four input assignments are checked. -/
private theorem cert : Validation.check relay evalWord (direct true) evalWord 2 1 = true := by decide

example : Validation.check relay evalWord (direct false) evalWord 2 1 = false := by decide

example : Validation.check spin evalWord spin evalWord 2 2 = false := by decide

example : Presentation.ordinary.observe (a := boundary) ⟨evalWord⟩ (ordinary relay) =
    Presentation.lambdaSSA.observe (a := boundary) ⟨evalWord⟩ (native (direct true)) :=
  Validation.checked (a := boundary) ⟨_, relay⟩ ⟨evalWord⟩
    .ordinary .lambdaSSA ⟨_, direct true⟩ cert

/-- One edge sends three heterogeneous slots. The byte occurs twice. -/
private abbrev triple := [byte, i1, byte]

private def repeatByte : Graph WordOp [triple] [i1, byte] triple where
  entry := .terminator (.br ⟨.head, .cons (.there .here) (.cons .here (.cons (.there .here) .nil))⟩)
  block
    | .head => .terminator (.ret (.cons .here (.cons (.there .here) (.cons (.there (.there .here)) .nil))))
    | .tail l => nomatch l

example : resultTag evalWord (.cons 7#8 (.cons 1#1 (.cons 7#8 .nil)) : Env triple) ∈
    (interp evalWord).interpL (Indexed.tree .indexed repeatByte).expand.tr
      (initial evalWord (.cons 1#1 (.cons 7#8 .nil) : Env [i1, byte])) :=
  (Indexed.tree_returns _ _ _ _ _).2 ⟨2, _, rfl, rfl⟩

example : (Indexed.flat .mixed spin).expand = ordinary spin :=
  Indexed.flat_expand _ _

example : (Presentation.forms .unaryBinary .flat).observe (a := boundary) ⟨evalWord⟩
    (Indexed.flat .unaryBinary relay) = (Presentation.forms .mixed .lambdaSSA).observe
      (a := boundary) ⟨evalWord⟩ (SSA.IndexedLambdaSSA.Region.quote .mixed (native (direct true))) :=
  Validation.checked (a := boundary) ⟨_, relay⟩ ⟨evalWord⟩
    (.forms .unaryBinary .flat) (.forms .mixed .lambdaSSA) ⟨_, direct true⟩ cert

/-- A map into the same vocabulary may collapse two symbols. -/
private abbrev twoOps : MLIR.Pure.OpSignature := fun _ _ => Bool

open CategoryTheory

private def collapse : twoOps ⟶ twoOps := fun _ _ => ↾fun _ => false

example : (wordMaps twoOps twoOps).symm (toWordMap collapse) = collapse :=
  (wordMaps twoOps twoOps).symm_apply_apply _

end Silmaril.MLIRSSA.CF.Checks
