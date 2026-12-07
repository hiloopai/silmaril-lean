module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.LocalBody.Thms

@[expose] public section

/-! # Proofs: every operator-tree module round-trips through canonical Core WAT

`treeMod t body` is `LocalBody`'s composed module with:
* one numeric declaration `([t, t], [t])`;
* one function of type 0 with no locals and body `body`;
* the export `"run"`.

`treeMod_member_of`: any body of `LocalStraightInstr` instructions puts `treeMod t body` in
`LocalFunctionsExports`. The code of any tree is `local.get k` leaves and integer binary
operators, all `LocalStraightInstr`, so every `treeMod t (e.code t)` is in it (`treeMod_member`).
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem treeMod_shape (t : IntType) (body : List Instr) :
    treeMod t body =
      typeImportsMemoriesGlobalsFuncsExportsModule
        [([.num (.int t), .num (.int t)], [.num (.int t)])] [] [] []
        [⟨⟨⟨0, by decide⟩⟩, [], body⟩] [⟨"run", .func ⟨⟨0, by decide⟩⟩⟩] :=
  rfl

theorem code_localStraight (t : IntType) :
    ∀ e : OpTree, ∀ i ∈ e.code t, LocalStraightInstr i
  | .param k => by
    intro i hi
    simp only [OpTree.code, List.mem_singleton] at hi
    subst hi
    exact .localGet _
  | .bin o a b => by
    intro i hi
    simp only [OpTree.code, List.mem_append, List.mem_singleton] at hi
    rcases hi with (h | h) | rfl
    · exact code_localStraight t a i h
    · exact code_localStraight t b i h
    · exact .num (.intBinOp t o)

theorem intVal (t : IntType) : NumVal (.num (.int t)) := by
  cases t
  · exact .i32
  · exact .i64

/-- Any body made of `LocalStraightInstr` instructions puts `treeMod t body` in
`LocalFunctionsExports`. -/
theorem treeMod_member_of (t : IntType) (body : List Instr)
    (hb : ∀ i ∈ body, LocalStraightInstr i) : LocalFunctionsExports (treeMod t body) := by
  rw [treeMod_shape]
  refine ⟨_, _, _, _, _, _, ?_, by simp, by simp, by simp, ?_, ?_, rfl⟩
  · intro d hd
    rw [List.mem_singleton] at hd
    subst hd
    refine ⟨?_, ?_, by simp, by simp⟩
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> exact intVal t
    · intro v hv
      rw [List.mem_singleton] at hv
      subst hv
      exact intVal t
  · intro f hf
    rw [List.mem_singleton] at hf
    subst hf
    exact ⟨by simp, by simp, hb, _, _, rfl⟩
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨by decide, trivial⟩

theorem treeMod_member (t : IntType) (e : OpTree) :
    LocalFunctionsExports (treeMod t (e.code t)) :=
  treeMod_member_of t (e.code t) (code_localStraight t e)

theorem treeMod_canonicalReadback (t : IntType) (e : OpTree) :
    canonicalReadback? (treeMod t (e.code t)) = some (treeMod t (e.code t)) :=
  localFunctionsExports_canonicalReadback (treeMod_member t e)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
