module

import Silmaril.Machine.Ghidra.Varint.VexGhidra.Normalize.Thms

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Normalize
open Vex
open Codec (Layout State)
open Raw (Block)

def ret : Block :=
  { address := 12, types := [64,64,64,64], next := .tmp 1, jumpKind := "Ijk_Ret"
    statements := [.mark 12 1 0, .wrTmp 0 (.get 48 64), .wrTmp 1 (.load .le 64 (.tmp 0)),
      .wrTmp 2 (.op "Iop_Add64" [.tmp 0, .const 64 8]), .put 48 (.tmp 2),
      .wrTmp 3 (.op "Iop_Sub64" [.tmp 2, .const 64 128]), .abiHint (.tmp 3) 128 (.tmp 1)] }

def extend (a : Nat) (b : Block) : Block :=
  { b with address := a, statements := .mark a (b.address-a) 0 :: .put offRIP (.const 64 b.address) :: b.statements }

def mid := extend 11 ret
def long := extend 10 mid
def src := [mid, ret]
def dst := [shorten mid 12, ret]

example : normalize [] = some [] := rfl
example : normalize src = some dst := rfl
example : normalize dst = some dst := rfl
example : normalize [ret,long,mid] = some [ret,shorten long 11,shorten mid 12] := rfl
example : normalize [ret,ret] = none := rfl
example : normalize [extend 10 ret,mid] = none := rfl
example : normalize [long,{ mid with statements := [.mark 11 1 0] }] = none := rfl
example : normalize [{ ret with statements := [.mark 12 0 0] }] = none := rfl

variable (m : Mode) (l : Layout) (g : Guest) (s : State)

theorem certificate : Certified m l src.length src := by
  change Compatible m l src dst ∧ Compatible m l dst dst ∧ True
  refine ⟨?_, fun _ _ _ => .inl rfl, trivial⟩
  intro pc u t
  by_cases e : pc = 11
  · subst pc
    exact .inr ⟨12, { u with rip := 12 }, t, rfl, rfl⟩
  · left
    simp [step, src, dst, shorten, mid, extend, Ne.symm e]

theorem cost :
    execute m src l 1 11 g s = .ok ({ g with rip := 12 }, s) ∧
    execute m dst l 1 11 g s = .error .exhausted ∧
    execute m dst l 2 11 g s = execute m src l 1 11 g s := ⟨rfl,rfl,rfl⟩

#print axioms addresses
#print axioms shape
#print axioms simulate
#print axioms preservation
#print axioms certificate
#print axioms cost
#print axioms idempotent

/-- Omitting the explicit RIP update gives a structurally valid but unsafe split. -/
def stale : Block := { mid with statements := .mark 11 1 0 :: ret.statements }

example : normalize [stale,ret] = some [shorten stale 12,ret] := rfl
example : execute m [stale,ret] l 1 11 g s = .ok (g,s) := rfl
example : execute m [shorten stale 12,ret] l 2 11 g s = .ok ({ g with rip := 12 },s) := rfl
#print axioms disjoint

def tailBlock := boring 11 [64]
  [.mark 11 1 0, .wrTmp 0 (.get offRAX 64), .put offRCX (.tmp 0)] 12

def effect (xs : List Raw.Stmt) :=
  boring 10 [64] (.mark 10 1 0 :: xs ++ sync 11 :: tailBlock.statements) 12

def writeRax := Raw.Stmt.put offRAX (.const 64 42)
def effectSrc := [effect [writeRax], tailBlock, ret]
def effectDst := [shorten (effect [writeRax]) 11, tailBlock, ret]

example : normalize effectSrc = some effectDst := rfl
example : checkRounds 3 effectSrc := by decide +kernel

example : checkRounds 3 [effect [.wrTmp 0 (.const 64 1)], tailBlock, ret] = false := by
  decide +kernel
example : checkRounds 3 [boring 10 [64] (.mark 10 1 0 :: tailBlock.statements) 12,
    tailBlock, ret] = false := by decide +kernel

theorem effectCost :
    execute m effectSrc l 2 10 g s = .ok ({g with rax := 42, rcx := 42, rip := 12},s) ∧
    execute m effectDst l 2 10 g s = .error .exhausted ∧
    execute m effectDst l 3 10 g s = execute m effectSrc l 2 10 g s := ⟨rfl,rfl,rfl⟩

#print axioms effectCost
#print axioms checkedRound
#print axioms checked
#print axioms result_iff
#print axioms checked_result_iff
#print axioms acceptsRound
