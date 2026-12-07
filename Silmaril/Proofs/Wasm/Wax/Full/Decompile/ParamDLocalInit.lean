module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DLocalElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DSeqElab.Defs

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: the initialization premise of a declared-local read

The dispatcher's `get` arm rejects a read of a bound local exactly when the local's cell is in
`State.uninit` (`elabAt_getLocal_uninit`). With #9315's `elabAt_getLocal` this characterizes
acceptance. `DInv` keeps `uninit = []`, so every visible local is readable (`read_ok_of_dInv`). -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDLocalInit

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **Necessity.** A read of a bound local whose cell is in `uninit` is rejected. -/
theorem elabAt_getLocal_uninit (cfg : Config) (env : ModuleEnv) {k : Nat} {j : Instr Loc}
    (hsh : GetLocal k j) (n : Nat) (s : State) (l : LocalInfo)
    (hl : s.locals.lookup (Convert.localName k) = some l) (hlu : l.cell ∈ s.uninit) :
    ∃ err, ((elabAt cfg (n + 1) j).run env).run s = .error err := by
  obtain ⟨x, info, hints, rfl, hx, -⟩ := hsh
  simp only [ReaderT.run, StateT.run]
  rw [show elabAt cfg (n + 1) (.mk (.get x) info hints) =
      elabDescWith cfg (elabAt cfg n) (elabCheckedAt cfg n) (.mk (.get x) info hints) from rfl]
  unfold elabDescWith
  simp [Instr.desc, Instr.info, Instr.hints, resolveVariable, hx, hl, hlu, bind, ReaderT.bind,
    StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure,
    StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift, fail, throw, throwThe,
    MonadExceptOf.throw, ReaderT.read, read, MonadReader.read, StateT.lift]

/-- **Sufficiency under the body invariant.** In a state satisfying `DInv t m base σ`, the read
of any visible local `x_k`, `k < m`, is accepted: its cell holds `T`, and `uninit` is empty. -/
theorem read_ok_of_dInv (cfg : Config) (env : ModuleEnv) (t : Silmaril.Wasm.IntType)
    {m base k : Nat} {σ : State} (hI : DInv t m base σ) (hk : k < m) {j : Instr Loc}
    (hsh : GetLocal k j) (n : Nat) :
    ((elabAt cfg (n + 1) j).run env).run σ =
      .ok (typedGetAt j σ.store.nodes.size,
        { σ with store :=
          (σ.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).2 }) := by
  obtain ⟨l, hl, hg⟩ := hI.2.2.2 k hk
  exact elabAt_getLocal cfg env t hsh n σ l hl hg (by rw [hI.1]; simp)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDLocalInit
