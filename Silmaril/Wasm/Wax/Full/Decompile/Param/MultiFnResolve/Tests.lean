module

import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolve.Thms

/-! # Multi-function modules with direct calls: a mutually recursive representative

Two `i32` functions call each other, and both are exported as `"run"`. The resolver accepts
duplicate export names; rejecting them is validation's job.
* `$f_0` has one declared local, `x_2`. Its body is
  `x_2 = f_1(x_0, x_1); do i32 { f_1(x_2, x_1) }`.
* `$f_1` has none. Its body is `if x_0 then i32 { f_0(x_1, x_0) } else { x_1 }`.

The closure lemmas build each body's invariant and Core code, and production resolution followed
by Core projection gives the explicit Core module. A second check splices an arbitrary `KTree`
into a body with a declared local. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolveTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

abbrev lg (k : Nat) : Target.TInstr := .localGet (.id (Convert.localName k))
abbrev ls (k : Nat) : Target.TInstr := .localSet (.id (Convert.localName k))

/-- The lowered bodies. -/
abbrev body₀ : List Target.TInstr :=
  [lg 0] ++ [lg 1] ++ [tcall 1] ++ [ls 2] ++
    [.block none (some (.valType (tval .i32))) ([lg 2] ++ [lg 1] ++ [tcall 1])]

abbrev body₁ : List Target.TInstr :=
  [lg 0] ++ [.if none (some (.valType (tval .i32))) ([lg 1] ++ [lg 0] ++ [tcall 0]) [lg 1]]

/-- The resolved bodies. -/
abbrev bb₀ : List Target.BInstr :=
  [.localGet 0] ++ [.localGet 1] ++ [.call 1] ++ [.localSet 2] ++
    [.block () (some (.valType (bval .i32))) ([.localGet 2] ++ [.localGet 1] ++ [.call 1])]

abbrev bb₁ : List Target.BInstr :=
  [.localGet 0] ++
    [.if () (some (.valType (bval .i32))) ([.localGet 1] ++ [.localGet 0] ++ [.call 0])
      [.localGet 1]]

/-- The Core code. -/
abbrev code₀ : List Silmaril.Wasm.Instr :=
  [.localGet ⟨Convert.idx 0⟩] ++ [.localGet ⟨Convert.idx 1⟩] ++ [.call ⟨Convert.idx 1⟩] ++
    [.localSet ⟨Convert.idx 2⟩] ++
    [.block (.value (.num (.int .i32)))
      ([.localGet ⟨Convert.idx 2⟩] ++ [.localGet ⟨Convert.idx 1⟩] ++ [.call ⟨Convert.idx 1⟩])]

abbrev code₁ : List Silmaril.Wasm.Instr :=
  [.localGet ⟨Convert.idx 0⟩] ++
    [.if_ (.value (.num (.int .i32)))
      ([.localGet ⟨Convert.idx 1⟩] ++ [.localGet ⟨Convert.idx 0⟩] ++ [.call ⟨Convert.idx 0⟩])
      [.localGet ⟨Convert.idx 1⟩]]

/-- The functions, both exported as `"run"`. -/
abbrev fs : List (String × MFn) := [("run", ⟨.i32, 1, body₀⟩), ("run", ⟨.i32, 0, body₁⟩)]

/-- Each function's resolved body and Core code, told apart by the number of locals. -/
abbrev R (f : MFn) : List Target.BInstr := if f.nl = 1 then bb₀ else bb₁
abbrev C (f : MFn) : List Silmaril.Wasm.Instr := if f.nl = 1 then code₀ else code₁

theorem h₀ : ResolvesBodyC 2 (2 + 1) body₀ bb₀ :=
  .append (.append (.append (.append (.ofL (.localGet (by decide))) (.ofL (.localGet (by decide))))
    (.call (by decide))) (.ofL (.localSet (by decide))))
    (.block .i32 (.append (.append (.ofL (.localGet (by decide))) (.ofL (.localGet (by decide))))
      (.call (by decide))))

theorem h₁ : ResolvesBodyC 2 (2 + 0) body₁ bb₁ :=
  .append (.ofL (.localGet (by decide)))
    (.ifElse .i32 (.append (.append (.ofL (.localGet (by decide))) (.ofL (.localGet (by decide))))
      (.call (by decide))) (.ofL (.localGet (by decide))))

theorem c₀ : Bridge.toCoreInstrs bb₀ = .ok code₀ :=
  toCore_app (toCore_app (toCore_app (toCore_app (toCore_localGet (by decide))
    (toCore_localGet (by decide))) (toCore_call (by decide))) (toCore_localSet (by decide)))
    (toCore_block .i32 (toCore_app (toCore_app (toCore_localGet (by decide))
      (toCore_localGet (by decide))) (toCore_call (by decide))))

theorem c₁ : Bridge.toCoreInstrs bb₁ = .ok code₁ :=
  toCore_app (toCore_localGet (by decide))
    (toCore_if .i32 (toCore_app (toCore_app (toCore_localGet (by decide))
      (toCore_localGet (by decide))) (toCore_call (by decide))) (toCore_localGet (by decide)))

/-- **Production resolution then Core projection** of the two-function module. -/
theorem resolveToCore_fs : resolveToCore (multiLowered fs) = .ok (multiMod fs C) := by
  refine resolveToCore_multiLowered fs R C (by decide) ?_ ?_ <;> intro p hp <;>
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl
  exacts [h₀, h₁, c₀, c₁]

/-- An arbitrary `KTree` (calls below `2`) spliced into a body with a declared local. -/
example (c : KTree .i32) (hc : c.callsBelow 2 = true) :
    ∃ bb, ResolvesBodyC 2 (2 + 1) (c.tcode ++ [ls 2] ++ [lg 2]) bb := by
  obtain ⟨bb, hb, -⟩ := ResolvesBodyC.ktree (nf := 2) (n := 2 + 1) (by decide) (by decide) c hc
  exact ⟨_, .append (.append hb (.ofL (.localSet (by decide)))) (.ofL (.localGet (by decide)))⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolveTests
