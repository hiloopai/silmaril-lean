module

import Silmaril.Machine.Ghidra.Varint.VexGhidra.NormalizeCalls.Thms

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.NormalizeCalls
open Calls Vex

def layout : Codec.Layout := { buffer := 15, result := 24 }
def start : Machine := ⟨{ rsp := 32 }, {}, [99]⟩

def call (pc dest resume sp : Nat) : Block :=
  ⟨{ address := pc, types := [], next := .const 64 dest, jumpKind := "Ijk_Call"
     statements := [.mark pc 1 0, .put offRSP (.const 64 sp),
       .store .le (.get offRSP 64) (.const 64 resume)] }, some resume⟩

def pop (pc sp : Nat) : Block :=
  ⟨{ address := pc, types := [64], next := .tmp 0, jumpKind := "Ijk_Ret"
     statements := [.mark pc 1 0, .wrTmp 0 (.load .le 64 (.get offRSP 64)),
       .put offRSP (.const 64 sp)] }, none⟩

def outer := call 1 10 2 24
def pre : List Raw.Stmt :=
  [.mark 0 1 0, .put offRAX (.const 64 42), .put offRIP (.const 64 1)]
def whole : Block :=
  ⟨{ outer.raw with address := 0, statements := pre ++ outer.raw.statements }, some 2⟩
def jump : Block :=
  ⟨{ address := 0, types := [], statements := pre, next := .const 64 1 }, none⟩
def external : Block :=
  ⟨{ address := 2, types := [], statements := [.mark 2 1 0],
     next := .const 64 99, jumpKind := "Ijk_Ret" }, none⟩
def rest := [outer, call 10 20 11 16, pop 20 24, pop 11 32, external]
def src := whole :: rest
def dst := jump :: rest

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem accepted : normalize src = some dst := rfl

theorem localSplit : Compatible layout src dst := by
  intro s _
  by_cases e : s.guest.rip = 0
  · right
    let t := { s with guest := { s.guest with rax := 42, rip := 1 } }
    have ready : Ready layout outer pre s t := ⟨rfl, rfl, fun _ _ => rfl⟩
    have pair := splitStep (by decide +kernel) rfl (by rw [e]; decide +kernel)
      (by decide +kernel) ready
    rw [e] at pair
    refine ⟨t, ?_, rfl, ?_⟩
    · rw [e]
      exact pair.1
    · rw [e]
      exact pair.2
  · left
    simp [fetch, lookup, src, dst, whole, jump, Ne.symm e]

theorem certified : Certified layout src.length src := by
  have steady (n : Nat) : Certified layout n dst := by
    induction n with
    | zero => trivial
    | succ n ih =>
      change Compatible layout dst dst ∧ Certified layout n dst
      exact ⟨fun _ _ => .inl rfl, ih⟩
  exact ⟨localSplit, steady 5⟩

theorem nestedIff (s : Machine) (r : Except Error Machine)
    (hr : r ≠ .error (.vex .exhausted)) :
    (∃ f, Calls.execute layout src f s = r) ↔ (∃ k, Calls.execute layout dst k s = r) :=
  result_iff accepted certified s r hr

def observe (s : Machine) :=
  (s.guest.rip, s.guest.rsp, s.guest.rax, s.expected,
    s.memory.events.toList.map fun e => (e.kind, e.addr, e.value))

def result := (99, 32, 42, ([] : List Nat),
  [(Codec.Kind.store, 24, 2), (.store, 16, 11), (.load, 16, 11), (.load, 24, 2)])

theorem nestedStack :
    ((step layout whole start).bind (step layout (call 10 20 11 16))).map Machine.expected =
      .ok [11,2,99] := by cbv

theorem nestedResult : (Calls.execute layout src 5 start).map observe = .ok result := by cbv

theorem exactResult : Calls.execute layout dst 6 start = Calls.execute layout src 5 start := by
  cbv

theorem extraStep : Calls.execute layout dst 5 start = .error (.vex .exhausted) := by cbv

#print axioms projection
#print axioms raw_normalize
#print axioms simulate
#print axioms round_iff
#print axioms result_iff
#print axioms accepted
#print axioms localSplit
#print axioms certified
#print axioms nestedIff
#print axioms nestedStack
#print axioms nestedResult
#print axioms exactResult
#print axioms extraStep
#print axioms splitStep
