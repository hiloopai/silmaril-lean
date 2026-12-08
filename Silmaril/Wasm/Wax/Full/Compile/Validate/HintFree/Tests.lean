module

import Silmaril.Wasm.Wax.Full.Compile.Validate.HintFree.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.HintFree.Thms

/-! # A hinted payload, through its metadata-erased view

`hMod` has one function `(i32) → i32` whose body carries a branch hint:
`local.get 0; local.get 0; (@metadata.code.branch_hint "\01") br_if 0`. The body is not
hint-free, so `checkModule_ok_iff_bodyB_noHint` does not apply to `hMod`;
`checkModule_eraseMetadata_ok_iff` applies to `hMod.eraseMetadata`, whose body is the
plain `local.get 0; local.get 0; br_if 0`. `erased_ok` obtains its verdict from an explicit
`BodyB` derivation. `out` is the checked output form, with the hint at ordinal 2 in the
metadata; `out_ok` goes through `checkModule_ok_iff_bodyB_of_checkMetadata`. -/

namespace Silmaril.Wasm.Wax.Full.Validate.HintFreeTests

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

def fnS : BSubType where
  typ := .func { params := #[(none, .i32)], results := #[.i32] }
  supertype := none
  final := true
  descriptor := none
  describes := none

def hBody : List BInstr := [.localGet 0, .localGet 0, .hinted { branch := some true } (.brIf 0)]

def plain : List BInstr := [.localGet 0, .localGet 0, .brIf 0]

def hMod : Module where
  types := [#[(none, fnS)]]
  functions := [0]
  exports := [{ name := "run", kind := .func, index := 0 }]
  code := [{ locals := [], body := hBody }]

abbrev C₁ : Ctx :=
  { moduleCtx hMod.eraseMetadata true with locals := #[.i32], returns := [.i32] }

theorem erase_body : eraseHints hBody = plain := rfl

theorem typed : BodyB C₁ 1 plain :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.lift (b := [.i32]) (.localGet (t := .i32) rfl (.inl rfl)) trivial rfl)
      (.cons (pre := [.val .i32]) (a := [])
        (.lift (b := [.i32]) (.localGet (t := .i32) rfl (.inl rfl)) trivial rfl)
        (.cons (pre := []) (a := [.val .i32, .val .i32])
          (.lift (.brIf (C := { C₁ with labels := [[.i32]] }) (L := [.i32]) rfl)
            ⟨.inl rfl, .inl rfl, trivial⟩ rfl) .nil)))
    ⟨.inl rfl, trivial⟩⟩

theorem ok_of_toBool {e : Except String Unit} (h : e.toBool = true) : e = .ok () := by
  cases e with
  | error _ => simp [Except.toBool] at h
  | ok u => rfl

/-- **The erased payload, validated from a bottom-typed derivation.** -/
theorem erased_ok : checkModule hMod.eraseMetadata true = .ok := by
  refine (checkModule_eraseMetadata_ok_iff hMod true).mpr ⟨.inl rfl,
    ok_of_toBool (by decide +kernel), ok_of_toBool (by decide +kernel), ?_⟩
  intro p hp
  simp only [hMod, Module.eraseMetadata, List.map, List.zipIdx, List.zipIdx_cons,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  refine ⟨[.i32], [.i32], by decide +kernel, rfl, ?_⟩
  show BodyB C₁ 1 (eraseHints hBody)
  rw [erase_body]; exact typed

/-- The checked output form: the payload is the erased module, the hint lives in the
metadata. -/
def out : Output where
  payload := hMod.eraseMetadata
  metadata := { code := [(0, { hints := [(2, { branch := some true })] })] }

theorem out_metadata : checkMetadata out = .ok () := ok_of_toBool (by decide +kernel)

/-- **The checked output's payload, validated through `checkMetadata`.** -/
theorem out_ok : checkModule out.payload true = .ok := by
  refine (checkModule_ok_iff_bodyB_of_checkMetadata out_metadata).mpr ⟨.inl rfl,
    ok_of_toBool (by decide +kernel), ok_of_toBool (by decide +kernel), ?_⟩
  intro p hp
  simp only [out, hMod, Module.eraseMetadata, List.map, List.zipIdx, List.zipIdx_cons,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  refine ⟨[.i32], [.i32], by decide +kernel, rfl, ?_⟩
  show BodyB C₁ 1 (eraseHints hBody)
  rw [erase_body]; exact typed

def badBody : List BInstr := [.localGet 0, .hinted { branch := some true } (.brIf 0)]

def badMod : Module := { hMod with code := [{ locals := [], body := badBody }] }

meta section

#guard checkModule hMod.eraseMetadata true == .ok && checkModule hMod true == .ok

-- `checkMetadata` rejects the hint left in the payload.
#guard (checkMetadata { out with payload := hMod }).toBool == false

-- `hMod`'s body has a hint; its detached and erased forms do not.
#guard (preorderList hBody).any isHintedNode &&
  !(preorderList (detachHints hBody).1).any isHintedNode &&
  !(preorderList (eraseHints hBody)).any isHintedNode

-- Negative control: the erased payload is still checked; a `br_if` without its condition
-- is rejected.
#guard checkModule badMod.eraseMetadata true != .ok

end

end Silmaril.Wasm.Wax.Full.Validate.HintFreeTests
