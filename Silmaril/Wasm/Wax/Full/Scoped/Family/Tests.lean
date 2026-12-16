module

public import Silmaril.Wasm.Wax.Full.Scoped.Family.Thms
public import Silmaril.Wasm.Validation.Intrinsic.Numeric.Thms

/-! The ordered integer family already proves the production arrow. Reuse it for a
forward call with two independent parameter widths, a declared local, and a store. -/

@[expose] public section

namespace Silmaril.Wasm.Tests.ScopedForward

open Validation Validation.Intrinsic.Numeric Wax.Full.Scoped
open Wax.Full.Decompile.ExportOrder
open Wax.Full.Decompile.Param.NumericBody (Operand Family Member Value)

def caller (a b : IntType) : Signature := ⟨[.int a, .int b], [.int b]⟩
def callee (a b : IntType) : Signature := ⟨[.int b, .int a], [.int b]⟩

def header (a b : IntType) (reversed : Bool) : Header :=
  let ports : List Outgoing := [⟨"run", ⟨0⟩, caller a b⟩, ⟨"pick", ⟨1⟩, callee a b⟩]
  ⟨[caller a b, callee a b], [],
    [⟨caller a b, ⟨⟨0⟩, rfl⟩⟩, ⟨callee a b, ⟨⟨1⟩, rfl⟩⟩],
    if reversed then ports.reverse else ports⟩

theorem ready (a b : IntType) (reversed : Bool) : Ready (header a b reversed) := by
  apply Ready.ofChecks
  all_goals cases reversed <;> cases a <;> cases b <;> decide +kernel

def program (a b : IntType) (reversed : Bool) : Wax.Full.Scoped.Module (header a b reversed) :=
  ⟨ready a b reversed,
   .cons ⟨[.int b], .set (t := .int b) ⟨⟨2⟩, rfl⟩ (.get ⟨⟨1⟩, rfl⟩)
     (.result (.call (callee a b) ⟨⟨1⟩, rfl⟩ (.cons (.get ⟨⟨2⟩, rfl⟩) (.cons (.get ⟨⟨0⟩, rfl⟩) .nil))))⟩
   (.cons ⟨[], .result (.get ⟨⟨0⟩, rfl⟩)⟩ .nil)⟩

def forward (a b : IntType) : Member :=
  let x := Operand.get ⟨1⟩ (.int b)
  let y := Operand.call ⟨1⟩ (.int b) [.get ⟨2⟩ (.int b), .get ⟨0⟩ (.int a)]
  ⟨⟨fun _ => [a, b], b, [b]⟩, [.node (.localSet ⟨2⟩) 0 [x.term] [], y.term],
    [Wax.Full.Decompile.Param.setWax 2 x.wax, y.wax]⟩

def pick (a b : IntType) : Member :=
  let x := Operand.get ⟨0⟩ (.int b)
  ⟨⟨fun _ => [b, a], b, []⟩, [x.term], [x.wax]⟩

def family (a b : IntType) : Family := [("run", forward a b), ("pick", pick a b)]

theorem source (a b : IntType) (reversed : Bool) :
    Wax.Full.relocModule Wax.Full.Loc.dummy (program a b reversed).erase = (family a b).ast := by
  cases reversed <;> cases a <;> cases b <;> rfl

theorem target (a b : IntType) (reversed : Bool) :
    withFieldOrderExports (program a b reversed).compile.erase = (family a b).core := by
  cases reversed <;> rfl

theorem typed (a b : IntType) : (family a b).Typed := by
  intro p hp
  simp only [family, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · apply Wax.Full.Decompile.Param.NumericBody.Body.put ⟨2⟩ (Value.get ⟨1⟩ (.int b) rfl) rfl
    refine .last (.call ⟨1⟩ (.int b) [.get ⟨2⟩ (.int b), .get ⟨0⟩ (.int a)]
      (d := (callee a b).closed) rfl rfl rfl rfl ?_) rfl
    simp only [List.forall_mem_cons]
    exact ⟨.get _ _ rfl, .get _ _ rfl, by simp⟩
  · exact .last (.get ⟨0⟩ (.int b) rfl) rfl

theorem agreement (a b : IntType) (reversed : Bool) :
    let m := program a b reversed
    FieldCommutes m ∧ Wax.Full.Pipeline.openConds m.erase = [] ∧
      Wax.Full.Correspondence.Projects {} m.erase (withFieldOrderExports m.compile.erase) :=
  agreement_of_family _ _ (by simp [family]) (by simp [family])
    (typed a b) (source a b reversed) (target a b reversed)

theorem square (a b : IntType) : Commutes (program a b false) :=
  (agreement a b false).1.exact_iff.mpr rfl

theorem reversed_not_exact (a b : IntType) : ¬ Commutes (program a b true) := by
  rw [(agreement a b true).1.exact_iff]
  intro eq
  exact (by decide +kernel : ["run", "pick"] ≠ ["pick", "run"]) (congrArg (List.map Prod.fst) eq)

theorem admitted (a b : IntType) (reversed : Bool) : DefaultAdmission (program a b reversed) :=
  ⟨by simp [header], lowered_of_compileCore (agreement a b reversed).1⟩

end Silmaril.Wasm.Tests.ScopedForward
