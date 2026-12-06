module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.ElabFinalI32Cell.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerElabFinalI32Cell

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab

theorem checkValues_number_to_i32 (cfg : Config) (env : ModuleEnv) (loc : Loc) (s : State)
    (hs : s.store = { nodes := #[.root (.valtype ⟨.i32, none⟩), .root .number] }) :
    ((checkValues (mkHooks cfg) loc #[1] #[0]).run env).run s =
      .ok ((), { s with store :=
        { nodes := #[.root (.valtype ⟨.i32, none⟩), .root (.valtype ⟨.i32, none⟩)] } }) := by
  cases s with
  | mk store locals labels returns reachable uninit holes blockArgs seqUninit replayed unfilled =>
    cases hs
    rfl

theorem production_number_cell_get :
    ({ nodes := #[.root (.valtype ⟨.i32, none⟩), .root .number] } : Store).get 1 = .number := by
  rfl

/- The negative literal dispatch reaches this same final store shape: its inner `.int` allocates
cell `1` as `.number`, and unary negation returns that cell without changing the store. -/
theorem checkValues_neg_number_to_i32 :
    ((checkValues (mkHooks {}) Loc.dummy #[1] #[0]).run {}).run
      { store := { nodes := #[.root (.valtype ⟨.i32, none⟩), .root .number] } } =
      .ok ((), { store := { nodes := #[.root (.valtype ⟨.i32, none⟩), .root (.valtype ⟨.i32, none⟩)] } }) := by
  exact checkValues_number_to_i32 {} {} Loc.dummy _ rfl

theorem refined_i32_cell_get :
    ({ nodes := #[.root (.valtype ⟨.i32, none⟩), .root (.valtype ⟨.i32, none⟩)] } : Store).get 1 =
      .valtype ⟨.i32, none⟩ := by
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerElabFinalI32Cell
