module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LocShellResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PreLayout.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLocShellResolve

@[expose] public section

/-! # Resolution of structured bodies with declared locals, at any integer type

This generalizes the structured one-function resolver (#9772/#9782) beyond the two-local `i32`
shell: **either integer type `t`**, **any number `nl` of declared locals**, and `local.set` and
`local.tee` in the body. A structured model with declared locals then needs only one induction
to supply the body invariant `ResolvesBodyL` and the body's Core code.

**Closure of `ResolvesBodyL n`:**
* `.nil`, `.append`;
* `.localGet`, `.localSet` and `.localTee` of `x_k`, for `k < n`;
* `.binOp` (every operator at `t`, rotations included);
* `.block t` and `.ifElse t` (unlabelled value constructs of type `t`, any nesting).

**The module.** `resolve_locShell`: production `Resolve.module_ o (locShell t nl body)` has the
payload `locPayload t nl bb`, under **any** resolver options, for every body with
`ResolvesBodyL (2 + nl) body bb`.

**Core projection.** The closure lemmas `toCore_local*`, `toCore_binOp`, `toCore_block`,
`toCore_if` and `toCore_app` build the body's Core code. Local indices need `k < 2 ^ 32`, the
Bridge's index range. `toCoreModule_locPayload`: the Bridge then projects the payload to exactly
`locMod t nl code`. `resolveToCore_locShell` composes the two.

**Instances, as checks of generality:**
* `resolveToCore_dLowered_via`: the declared-local model `DFn` (`DResolve`), re-derived;
* `resolveToCore_st_via`: the nested `STree` model at `t = .i32`, `nl = 0` (`STreeResolve`),
  re-derived.

**Premises.** The body invariant, supplied by the closure lemmas, and `k < 2 ^ 32` for local
indices in the Core closure. **Not here:** the full `Output` metadata at symbolic `nl` (the
`name` section's local names), multi-function modules and calls, lowering, the validator and
the writer. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

namespace ResolvesBodyL

theorem nil (n : Nat) : ResolvesBodyL n [] [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP.nil n

theorem append {n : Nat} {b₁ b₂ : List Target.TInstr} {c₁ c₂ : List Target.BInstr}
    (h₁ : ResolvesBodyL n b₁ c₁) (h₂ : ResolvesBodyL n b₂ c₂) :
    ResolvesBodyL n (b₁ ++ b₂) (c₁ ++ c₂) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP.append h₁ h₂

theorem localGet {n k : Nat} (hk : k < n) :
    ResolvesBodyL n [.localGet (.id (Convert.localName k))] [.localGet k] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP.localGet hk

theorem localSet {n k : Nat} (hk : k < n) :
    ResolvesBodyL n [.localSet (.id (Convert.localName k))] [.localSet k] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP.localSet hk

theorem localTee {n k : Nat} (hk : k < n) :
    ResolvesBodyL n [.localTee (.id (Convert.localName k))] [.localTee k] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP.localTee hk

theorem binOp (n : Nat) (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) :
    ResolvesBodyL n [.binOp (tnum t o)] [.binOp (tnum t o)] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP.binOp n t o

theorem block {n : Nat} (t : Silmaril.Wasm.IntType) {b : List Target.TInstr}
    {c : List Target.BInstr} (h : ResolvesBodyL n b c) :
    ResolvesBodyL n [.block none (some (.valType (tval t))) b]
      [.block () (some (.valType (bval t))) c] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP.block t h

theorem ifElse {n : Nat} (t : Silmaril.Wasm.IntType) {th el : List Target.TInstr}
    {ct ce : List Target.BInstr} (ht : ResolvesBodyL n th ct) (he : ResolvesBodyL n el ce) :
    ResolvesBodyL n [.if none (some (.valType (tval t))) th el]
      [.if () (some (.valType (bval t))) ct ce] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP.ifElse t ht he

end ResolvesBodyL

/-- **Production resolution** of the declared-local shell around a body with the invariant: the
payload `locPayload t nl bb`, under any resolver options. -/
theorem resolve_locShell (o : Resolve.Options) (t : Silmaril.Wasm.IntType) (nl : Nat)
    {body : List Target.TInstr} {bb : List Target.BInstr} (h : ResolvesBodyL (2 + nl) body bb) :
    (Resolve.module_ o (locShell t nl body)).map (·.payload) = .ok (locPayload t nl bb) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP.module_of o t nl h

theorem toCore_localGet {k : Nat} (hk : k < 2 ^ 32) :
    Bridge.toCoreInstrs [.localGet k] = .ok [.localGet ⟨Convert.idx k⟩] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP.toCore_localGet hk

theorem toCore_localSet {k : Nat} (hk : k < 2 ^ 32) :
    Bridge.toCoreInstrs [.localSet k] = .ok [.localSet ⟨Convert.idx k⟩] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP.toCore_localSet hk

theorem toCore_localTee {k : Nat} (hk : k < 2 ^ 32) :
    Bridge.toCoreInstrs [.localTee k] = .ok [.localTee ⟨Convert.idx k⟩] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP.toCore_localTee hk

theorem toCore_binOp (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) :
    Bridge.toCoreInstrs [.binOp (tnum t o)] = .ok [.intBinOp t o] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP.toCore_binOp t o

theorem toCore_block (t : Silmaril.Wasm.IntType) {c : List Target.BInstr}
    {code : List Silmaril.Wasm.Instr} (h : Bridge.toCoreInstrs c = .ok code) :
    Bridge.toCoreInstrs [.block () (some (.valType (bval t))) c] =
      .ok [.block (.value (.num (.int t))) code] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP.toCore_block t h

theorem toCore_if (t : Silmaril.Wasm.IntType) {ct ce : List Target.BInstr}
    {codet codee : List Silmaril.Wasm.Instr} (ht : Bridge.toCoreInstrs ct = .ok codet)
    (he : Bridge.toCoreInstrs ce = .ok codee) :
    Bridge.toCoreInstrs [.if () (some (.valType (bval t))) ct ce] =
      .ok [.if_ (.value (.num (.int t))) codet codee] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP.toCore_if t ht he

theorem toCore_app {c₁ c₂ : List Target.BInstr} {k₁ k₂ : List Silmaril.Wasm.Instr}
    (h₁ : Bridge.toCoreInstrs c₁ = .ok k₁) (h₂ : Bridge.toCoreInstrs c₂ = .ok k₂) :
    Bridge.toCoreInstrs (c₁ ++ c₂) = .ok (k₁ ++ k₂) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP.toCore_app h₁ h₂

/-- **Core projection** of the payload: exactly `locMod t nl code`. -/
theorem toCoreModule_locPayload (t : Silmaril.Wasm.IntType) (nl : Nat) {bb : List Target.BInstr}
    {code : List Silmaril.Wasm.Instr} (h : Bridge.toCoreInstrs bb = .ok code) :
    Bridge.toCoreModule (locPayload t nl bb) = .ok (locMod t nl code, {}) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP.toCoreModule_of t nl h

/-- Resolution then Core projection of the declared-local shell. -/
theorem resolveToCore_locShell (t : Silmaril.Wasm.IntType) (nl : Nat)
    {body : List Target.TInstr} {bb : List Target.BInstr} {code : List Silmaril.Wasm.Instr}
    (h : ResolvesBodyL (2 + nl) body bb) (hc : Bridge.toCoreInstrs bb = .ok code) :
    resolveToCore (locShell t nl body) = .ok (locMod t nl code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP.resolveToCore_of t nl h hc

/-! ## Instances -/

/-- The declared-local model's shell is `locShell`. -/
theorem dLowered_eq_locShell (f : DFn) : dLowered f = locShell f.t f.nl (dTcode f) := rfl

/-- `DResolve.resolveToCore_dLowered`, re-derived through the generic theorem. -/
theorem resolveToCore_dLowered_via (f : DFn) : resolveToCore (dLowered f) = .ok (dMod f) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP.resolveToCore_dLowered' f

/-- The nested `STree` model's shell is `locShell` at `t = .i32`, `nl = 0`. -/
theorem stShell_eq_locShell (e : STree) :
    locShell .i32 0 (stTcode e) = oneFuncLowered .i32 (stTcode e) := rfl

/-- `STreeResolve.resolveToCore_stLowered`, re-derived through the generic theorem. -/
theorem resolveToCore_st_via (e : STree) :
    resolveToCore (oneFuncLowered .i32 (stTcode e)) = .ok (treeMod .i32 (stCode e)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP.resolveToCore_st' e

end Silmaril.Wasm.Wax.Full.Decompile.Param
