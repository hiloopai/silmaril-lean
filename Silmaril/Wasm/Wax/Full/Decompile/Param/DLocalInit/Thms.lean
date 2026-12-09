module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DLocalElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DSeqElab.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDLocalInit

@[expose] public section

/-! # Declared locals: the precise initialization premise of a read

The question: when does WAX's checker accept a read `x_k` of a declared local? Wasm's zero
default for declared locals is not enough; the answer is the checker's own state. The production
dispatcher's `get` arm fails with "has not been initialized" exactly when the local's cell is in
`State.uninit`.

* **Necessity** (`elabAt_getLocal_uninit`): a read of a bound local whose cell is in `uninit` is
  rejected.
* **Sufficiency** (#9315's `elabAt_getLocal`): a read of a bound local holding `T` whose cell is
  not in `uninit` is accepted, with one fresh cell holding `T`.

So, for a read `x_k` at dispatcher fuel `n + 1` (any `n`), where `x_k` is bound to a local whose
cell holds the integer type `T`, **the read is accepted iff that cell is not in `uninit`.** The
qualifiers are part of the statement. An unbound name, an ill-typed cell or fuel `0` are not
covered. This is a statement about the checker, not about running the program.

**Where the premise comes from in the `DFn` body.** The body invariant `DInv` (#9321) carries
`σ.uninit = []`. Each piece of evidence below is a merged result:
* **Entry.** The function entry state has `uninit = []`. `elabFuncWith_d`'s proof establishes
  `DInv` there (the parameters are bound by `bindLocal`, which never touches `uninit`).
* **Declarations** (`elabAt_declShaped`, #9315). An integer `let x_k: T;` binds a fresh cell and
  leaves `uninit` unchanged. The dispatcher adds a declared cell to `uninit` only for a non-null
  reference type, which is outside the profile.
* **Writes** (`elabAt_setLocal`, #9315). These only `erase` the target's cell from `uninit`.
* **Reads.** These leave `uninit` unchanged.

`read_ok_of_dInv` states the consequence: under `DInv t m base σ`, the read of every visible
local `x_k`, `k < m`, is accepted. A read of a declared local inside a write's value tree, in the
planned operand extension, discharges its initialization premise the same way.

**Scope.** Integer locals of the profile's single type. This is the checker's acceptance
condition, not a runtime semantics claim. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- **Necessity**: the read of a bound local whose cell is uninitialized is rejected. -/
theorem elabAt_getLocal_uninit (cfg : Config) (env : ModuleEnv) {k : Nat} {j : Instr Loc}
    (hsh : GetLocal k j) (n : Nat) (s : State) (l : LocalInfo)
    (hl : s.locals.lookup (Convert.localName k) = some l) (hlu : l.cell ∈ s.uninit) :
    ∃ err, ((elabAt cfg (n + 1) j).run env).run s = .error err :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDLocalInit.elabAt_getLocal_uninit cfg env hsh n s l hl hlu

/-- **Sufficiency under the body invariant**: every visible local is readable. -/
theorem read_ok_of_dInv (cfg : Config) (env : ModuleEnv) (t : Silmaril.Wasm.IntType)
    {m base k : Nat} {σ : State} (hI : DInv t m base σ) (hk : k < m) {j : Instr Loc}
    (hsh : GetLocal k j) (n : Nat) :
    ((elabAt cfg (n + 1) j).run env).run σ =
      .ok (typedGetAt j σ.store.nodes.size,
        { σ with store :=
          (σ.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).2 }) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDLocalInit.read_ok_of_dInv cfg env t hI hk hsh n

end Silmaril.Wasm.Wax.Full.Decompile.Param
