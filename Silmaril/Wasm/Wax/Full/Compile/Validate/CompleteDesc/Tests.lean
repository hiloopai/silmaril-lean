module

import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDesc.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDesc.Thms

/-! # `ref.get_desc`, from bottom-typed derivations, on a module with descriptors

`descMod` has the recursion group `{ $s: struct (descriptor $d), $d: struct (describes $s) }`
(types 0 and 1, both final), the function types `(ref null $s) → (ref $d)` (type 2) and
`(ref null (exact $s)) → (ref (exact $d))` (type 3), and three functions:
* `f0 : 2`: `local.get 0; ref.get_desc 0`. The operand is inexact; the checker pushes `(ref $d)`.
* `f1 : 3`: the same body. The operand is exact; the checker pushes `(ref (exact $d))`.
* `f2 : 2`: `unreachable; ref.get_desc 0`. On the `bot` operand the checker pushes
  `(ref (exact $d))`, below the declared `(ref $d)` by `Ctx.DescLaws`.

None of the bodies is in `fragKL`; all are in `fragGL`. `descMod_ok` obtains the verdict
from `checkModule_ok_iff_bodyGL` with explicit `BodyB` derivations. The `#guard`s check the
verdicts and fragments, and two negative controls are rejected: `f1`'s body at type 2's
exact result, and the module checked with custom descriptors disabled. -/

namespace Silmaril.Wasm.Wax.Full.Validate.CompleteDescTests

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

def sT : BSubType where
  typ := .struct #[]
  supertype := none
  final := true
  descriptor := some 1
  describes := none

def dT : BSubType where
  typ := .struct #[]
  supertype := none
  final := true
  descriptor := none
  describes := some 0

def pIn : BValType := .ref ⟨true, .type 0⟩
def rIn : BValType := .ref ⟨false, .type 1⟩
def pEx : BValType := .ref ⟨true, .exact 0⟩
def rEx : BValType := .ref ⟨false, .exact 1⟩

def fnT (p r : BValType) : BSubType where
  typ := .func { params := #[(none, p)], results := #[r] }
  supertype := none
  final := true
  descriptor := none
  describes := none

def body01 : List BInstr := [.localGet 0, .refGetDesc 0]

def body2 : List BInstr := [.unreachable, .refGetDesc 0]

def descMod : Module where
  types := [#[(none, sT), (none, dT)], #[(none, fnT pIn rIn)], #[(none, fnT pEx rEx)]]
  functions := [2, 3, 2]
  exports := [{ name := "run", kind := .func, index := 0 }]
  code := [{ locals := [], body := body01 }, { locals := [], body := body01 },
    { locals := [], body := body2 }]

/-- The context of a function with parameter `p` and result `r`. -/
abbrev Cf (p r : BValType) : Ctx :=
  { moduleCtx descMod true with locals := #[p], returns := [r] }

theorem ok_of_toBool {e : Except String Unit} (h : e.toBool = true) : e = .ok () := by
  cases e with
  | error _ => simp [Except.toBool] at h
  | ok u => rfl

theorem hs : (moduleCtx descMod true).types[0]? = some ⟨.struct #[], none, true, some 1, none⟩ :=
  by decide +kernel

theorem typed0 : BodyB (Cf pIn rIn) 1 body01 :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.lift (b := [pIn]) (.localGet (t := pIn) rfl (.inl rfl)) trivial rfl)
      (.cons (pre := []) (a := [.val pIn])
        (.lift (.refGetDesc (C := { Cf pIn rIn with labels := [[rIn]] }) false
          ⟨_, _, _, _, hs⟩) ⟨.inl rfl, trivial⟩ rfl) .nil))
    ⟨.inr (by decide +kernel), trivial⟩⟩

theorem typed1 : BodyB (Cf pEx rEx) 1 body01 :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.lift (b := [pEx]) (.localGet (t := pEx) rfl (.inl rfl)) trivial rfl)
      (.cons (pre := []) (a := [.val pEx])
        (.lift (.refGetDesc (C := { Cf pEx rEx with labels := [[rEx]] }) true
          ⟨_, _, _, _, hs⟩) ⟨.inl rfl, trivial⟩ rfl) .nil))
    ⟨.inr (by decide +kernel), trivial⟩⟩

theorem typed2 : BodyB (Cf pIn rIn) 1 body2 :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.poly (a' := []) (.unreachable (C := { Cf pIn rIn with labels := [[rIn]] }) [] []) rfl
        trivial [.bot])
      (.cons (pre := []) (a := [.bot])
        (.lift (.refGetDesc (C := { Cf pIn rIn with labels := [[rIn]] }) false
          ⟨_, _, _, _, hs⟩) ⟨trivial, trivial⟩ rfl) .nil))
    ⟨.inr (by decide +kernel), trivial⟩⟩

/-- **Validated from bottom-typed derivations.** -/
theorem descMod_ok : checkModule descMod true = .ok := by
  refine (checkModule_ok_iff_bodyGL (by decide)).mpr ⟨.inl rfl,
    ok_of_toBool (by decide +kernel), ok_of_toBool (by decide +kernel), ?_⟩
  intro p hp
  simp only [descMod, List.zipIdx, List.zipIdx_cons, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨[pIn], [rIn], by decide +kernel, rfl, typed0⟩
  · exact ⟨[pEx], [rEx], by decide +kernel, rfl, typed1⟩
  · exact ⟨[pIn], [rIn], by decide +kernel, rfl, typed2⟩

meta section

#guard checkModule descMod true == .ok

-- The bodies are outside `fragKL` and inside `fragGL`.
#guard !fragKL body01 && !fragKL body2 && fragGL body01 && fragGL body2

-- Negative control: at type 2 (an inexact parameter), the result cannot be exact.
#guard checkModule { descMod with types := [#[(none, sT), (none, dT)],
  #[(none, fnT pIn rEx)], #[(none, fnT pEx rEx)]] } true != .ok

-- Negative control: descriptors need the custom-descriptors proposal enabled.
#guard checkModule descMod false != .ok

end

end Silmaril.Wasm.Wax.Full.Validate.CompleteDescTests
