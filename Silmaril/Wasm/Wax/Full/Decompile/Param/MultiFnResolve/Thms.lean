module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LocShellResolve.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnResolve

@[expose] public section

/-! # Resolution of multi-function modules with direct calls

This lifts the one-function declared-local result (`LocShellResolve`, #9831) to **any number of
functions** that call each other directly, in the module layout of `KTreesResolve`. Each function
`i` has its own width `t`, its own number `nl` of declared locals and an **arbitrary** body.

**Closure of `ResolvesBodyC nf n`** (a body with `n` locals, in a module of `nf` functions):
* `.ofL`: every `ResolvesBodyL n` body, so all of #9831's closure applies (`local.get`,
  `local.set`, `local.tee` of `x_k` for `k < n`, `binOp`, unlabelled `block` and `if`);
* `.append`, `.block t` and `.ifElse t`, which may now contain calls and constants;
* `.call`: `call $f_j` for a **valid function index** `j < nf`;
* `.const` and `.constInt`: constants that `Resolve.const` accepts, e.g. every `tconst t b`;
* `.ktree`: every `KTree` body whose calls are below `nf`, at any `n ≥ 2`.

**The module.** `resolve_multiLowered`: production `Resolve.module_ {} (multiLowered fs)` has the
payload `multiPayload fs R` for **every** list `fs` of functions in which each body satisfies
`ResolvesBodyC fs.length (2 + nl) body (R f)`.

**Core projection.** `toCoreModule_multiPayload` takes the payload to `multiMod fs C`, given each
body's Core code `C f`. The Core closure for calls is `toCore_call` and for constants
`toCore_constInt`; the rest is #9831's `toCore_*`. `resolveToCore_multiLowered` composes the two.

**Premises, stated explicitly:**
* *valid indices:* call targets `j < fs.length`, through `.call`, and locals `k < 2 + nl`,
  through `.ofL`. For the Core step, function indices need `fs.length ≤ 2 ^ 32` and local
  indices need `k < 2 ^ 32`, the Bridge's `u32` index range. These are identifier limits, not
  fuel: no theorem has a fuel or step-count premise.
* *names:* function `i` is `$f_i` (`Convert.funcName i`), so function names are distinct by
  construction and no duplicate-name premise is needed. Export names are **arbitrary**, and
  duplicates are allowed: the resolver accepts them. Rejecting duplicate exports is Core
  validation's job, which is not covered here.
* *metadata:* the statements are about the **payload** only. The `name` section's function and
  local names (the `Output` metadata) are not stated here.
* *options:* the module theorem is at the default resolver options `{}`, which is what
  `resolveToCore` uses.

**Instance, as a check of generality.** `ktreesLowered_eq_multi`: the `KTree` module is
`multiLowered` with `nl = 0` and bodies `c.tcode`. `resolveToCore_ktrees_via` re-derives
`KTreesModule.resolveToCore_ktrees` through the generic theorem.

**Not here:** the `name`-section metadata for several functions, imports, globals, memories,
tables, indirect calls, labelled branches, lowering, the validator and the writer. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

namespace ResolvesBodyC

theorem ofL {nf n : Nat} {body : List Target.TInstr} {bb : List Target.BInstr}
    (h : ResolvesBodyL n body bb) : ResolvesBodyC nf n body bb :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnResolveP.ofL h

theorem append {nf n : Nat} {b₁ b₂ : List Target.TInstr} {c₁ c₂ : List Target.BInstr}
    (h₁ : ResolvesBodyC nf n b₁ c₁) (h₂ : ResolvesBodyC nf n b₂ c₂) :
    ResolvesBodyC nf n (b₁ ++ b₂) (c₁ ++ c₂) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnResolveP.append h₁ h₂

/-- A direct call to a **valid** function index `j < nf`. -/
theorem call {nf n j : Nat} (hj : j < nf) : ResolvesBodyC nf n [tcall j] [.call j] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnResolveP.call hj

theorem const {nf n : Nat} {c : Target.TConst} {bc : Target.BConst}
    (h : Resolve.const c = .ok bc) : ResolvesBodyC nf n [.const c] [.const bc] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnResolveP.const h

/-- An integer constant, with its Core code. -/
theorem constInt {nf n : Nat} (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    ∃ bc, ResolvesBodyC nf n [.const (tconst t b)] [.const bc] ∧
      Bridge.toCoreInstrs [.const bc] = .ok [.intConst t b] :=
  ⟨_, Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnResolveP.const
      (Proofs.Wasm.Wax.Full.Decompile.Param.CTreeResolve.const_tconst t b),
    Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnResolveP.toCore_const t b⟩

theorem block {nf n : Nat} (t : Silmaril.Wasm.IntType) {b : List Target.TInstr}
    {c : List Target.BInstr} (h : ResolvesBodyC nf n b c) :
    ResolvesBodyC nf n [.block none (some (.valType (tval t))) b]
      [.block () (some (.valType (bval t))) c] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnResolveP.block t h

theorem ifElse {nf n : Nat} (t : Silmaril.Wasm.IntType) {th el : List Target.TInstr}
    {ct ce : List Target.BInstr} (ht : ResolvesBodyC nf n th ct) (he : ResolvesBodyC nf n el ce) :
    ResolvesBodyC nf n [.if none (some (.valType (tval t))) th el]
      [.if () (some (.valType (bval t))) ct ce] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnResolveP.ifElse t ht he

/-- A `KTree` body whose calls are below `nf`, at any `n ≥ 2` locals, with its Core code. -/
theorem ktree {t : Silmaril.Wasm.IntType} {nf n : Nat} (hn : 2 ≤ n) (hnf : nf ≤ 2 ^ 32)
    (c : KTree t) (hc : c.callsBelow nf = true) :
    ∃ bb, ResolvesBodyC nf n c.tcode bb ∧ Bridge.toCoreInstrs bb = .ok c.code :=
  ⟨_, Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnResolveP.ktree hn c hc,
    Proofs.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.toCore_kbcode hnf c hc⟩

/-- The resolved body is unique. -/
theorem unique {nf n : Nat} {body : List Target.TInstr} {bb₁ bb₂ : List Target.BInstr}
    (h₁ : ResolvesBodyC nf n body bb₁) (h₂ : ResolvesBodyC nf n body bb₂) : bb₁ = bb₂ :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnResolveP.unique h₁ h₂

end ResolvesBodyC

theorem toCore_call {j : Nat} (hj : j < 2 ^ 32) :
    Bridge.toCoreInstrs [.call j] = .ok [.call ⟨Convert.idx j⟩] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnResolveP.toCore_call hj

/-- **Production resolution** of a multi-function module: the payload `multiPayload fs R`, for
any functions whose bodies have the invariant. -/
theorem resolve_multiLowered (fs : List (String × MFn)) (R : MFn → List Target.BInstr)
    (h : ∀ p ∈ fs, ResolvesBodyC fs.length (2 + p.2.nl) p.2.body (R p.2)) :
    (Resolve.module_ {} (multiLowered fs)).map (·.payload) = .ok (multiPayload fs R) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnResolveP.module_multi fs R h

/-- **Core projection** of the payload: exactly `multiMod fs C`, for at most `2 ^ 32`
functions. -/
theorem toCoreModule_multiPayload (fs : List (String × MFn)) (R : MFn → List Target.BInstr)
    (C : MFn → List Silmaril.Wasm.Instr) (hlen : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, Bridge.toCoreInstrs (R p.2) = .ok (C p.2)) :
    Bridge.toCoreModule (multiPayload fs R) = .ok (multiMod fs C, { tableInit := [] }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnResolveP.toCoreModule_m fs R C hlen hc

/-- Resolution then Core projection of a multi-function module. -/
theorem resolveToCore_multiLowered (fs : List (String × MFn)) (R : MFn → List Target.BInstr)
    (C : MFn → List Silmaril.Wasm.Instr) (hlen : fs.length ≤ 2 ^ 32)
    (h : ∀ p ∈ fs, ResolvesBodyC fs.length (2 + p.2.nl) p.2.body (R p.2))
    (hc : ∀ p ∈ fs, Bridge.toCoreInstrs (R p.2) = .ok (C p.2)) :
    resolveToCore (multiLowered fs) = .ok (multiMod fs C) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnResolveP.resolveToCore_multi fs R C hlen h hc

/-! ## Instance: `KTree` modules -/

/-- The `KTree` module is `multiLowered`, with no declared locals and bodies `c.tcode`. -/
theorem ktreesLowered_eq_multi (fs : List (String × KFn)) :
    ktreesLowered fs = multiLowered (fs.map fun p => (p.1, kmfn p.2)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnResolveP.ktreesLowered_eq fs

/-- `KTreesModule.resolveToCore_ktrees`, re-derived through the generic theorem. -/
theorem resolveToCore_ktrees_via (fs : List (String × KFn)) (hlen : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    resolveToCore (ktreesLowered fs) = .ok (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnResolveP.resolveToCore_ktrees_multi fs hlen hc

end Silmaril.Wasm.Wax.Full.Decompile.Param
