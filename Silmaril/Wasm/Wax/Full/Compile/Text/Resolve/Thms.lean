module

public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Text.Resolve

public section

/-! # Resolution keeps explicit type uses

An explicit `(type $t)` is never re-interned: the resolved index is the index the name
`$t` (or the number) denotes in the module's type space, whatever inline signature
accompanies it, and resolving it leaves the implicit-type state unchanged. This holds
for single type uses and block types, and for the whole module's function section. The
proofs are in `Silmaril/Proofs/Wasm/Wax/Full/Compile/Text/Resolve.lean`.
-/

namespace Silmaril.Wasm.Wax.Full.Resolve

open Target

/-- For a sign-extended packed data literal, resolution returns the unsigned lane
representative of the signed Int32 value: `(n - 2^32) + 2^w` in integer arithmetic. -/
theorem packedDataBits_signExtended {lit : String} {w n : Nat} (hw : w = 8 ∨ w = 16)
    (hx : lit.startsWith "0x" = true) (hr : intBits 32 lit = .ok n)
    (lo : 2 ^ 32 - 2 ^ (w - 1) ≤ n) (hi : n < 2 ^ 32) :
    packedDataBits w lit = .ok (n - (2 ^ 32 - 2 ^ w)) := by
  simp only [packedDataBits, hx, hr, lo, ↓reduceIte, Except.ok.injEq]
  rcases hw with rfl | rfl <;> omega

/-- An explicit type use resolves to its index and adds no implicit type. -/
theorem typeUse_explicit {env : Env} {i : TIdx} {s : Option TFuncType} {st st' : TypeUses}
    {n : Nat} (h : (typeUse env (some i, s)).run st = .ok (n, st')) :
    env.types.resolve "type" i = .ok n ∧ st' = st :=
  Proofs.Wasm.Wax.Full.Compile.Text.Resolve.typeUse_explicit h

/-- A block type with an explicit type use stays a type-index block type. -/
theorem blockType_explicit {env : Env} {i : TIdx} {s : Option TFuncType} {st st' : TypeUses}
    {r : Option (Target.BlockType Spelling.binary)}
    (h : (blockType env (some (.typeUse (some i, s)))).run st = .ok (r, st')) :
    ∃ n, r = some (.typeUse n) ∧ env.types.resolve "type" i = .ok n ∧ st' = st :=
  Proofs.Wasm.Wax.Full.Compile.Text.Resolve.blockType_explicit h

/-- The function section of a resolved module has one entry per defined function, and a
function declared with `(type x)` gets exactly the index `x` denotes in the module's
type space. The module meant is the one the resolver reads: `m` with its Wax notations
expanded (`Silmaril.Wasm.Wax.Full.SugarExpand.expand`), then prepared. -/
theorem module_explicitTypeUse {opts : Options} {m : Target.Text.Module} {o : Output}
    (h : module_ opts m = .ok o) :
    o.payload.functions.length = (funcDecls (prepared opts (Silmaril.Wasm.Wax.Full.SugarExpand.expand m)).fields).length ∧
    ∀ (k : Nat) (i : TIdx) (s : Option TFuncType),
      (funcDecls (prepared opts (Silmaril.Wasm.Wax.Full.SugarExpand.expand m)).fields)[k]? = some (some i, s) →
      ∃ env n, spaces (prepared opts (Silmaril.Wasm.Wax.Full.SugarExpand.expand m)).fields = .ok env ∧ o.payload.functions[k]? = some n ∧
        env.types.resolve "type" i = .ok n :=
  Proofs.Wasm.Wax.Full.Compile.Text.Resolve.module_explicitTypeUse h

end Silmaril.Wasm.Wax.Full.Resolve
