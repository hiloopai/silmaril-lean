module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabBinCompose.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabBinCompose

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- One production integer binary constructor step, composed with the child IH store facts.
The child prefix agreement is used to widen the right-child invariant. Allocation ranges derive
strict root order, and the constructor then applies the existing `elabAt_binOp_int` equation. -/
theorem elabAt_binOp_int_compose (cfg : Config) (n : Nat) (op : Located BinOp)
    (a b : Instr Loc) (info : Loc) (hints : Hints) (env : ModuleEnv)
    (s s1 s2 : State) (a' b' : TypedInstr) (ca cb : Cell) (t : IValType)
    (hop : IntCheckOp op.desc) (ht : t.typ = .i32 ∨ t.typ = .i64)
    (ha : ((elabAt cfg n a).run env).run s = .ok (a', s1))
    (hca : a'.info.cells = #[ca])
    (hb : ((elabAt cfg n b).run env).run s1 = .ok (b', s2))
    (hcb : b'.info.cells = #[cb])
    (base base' : Nat) (hi1 : StoreInv s1.store base t)
    (hi2 : StoreInv s2.store base' t) (hbb : base ≤ base')
    (hagree : ∀ i, i < base' → s2.store.nodes[i]? = s1.store.nodes[i]?)
    (hba : base ≤ ca) (hcross : ca < base') (hbbCell : base' ≤ cb)
    (hcaSize : ca < s2.store.nodes.size) (hcbSize : cb < s2.store.nodes.size)
    (hcaType : s2.store.get ca = .valtype t)
    (hcbType : s2.store.get cb = .valtype t) :
    ∃ s', ((elabAt cfg (n + 1) (.mk (.binOp op a b) info hints)).run env).run s =
        .ok (.mk (.binOp op a' b') (annot #[ca] info) hints, s') ∧
      StoreInv s'.store base t ∧
      s'.store.nodes.size = s2.store.nodes.size ∧
      (∀ i, i < base → s'.store.nodes[i]? = s2.store.nodes[i]?) := by
  have hmi := merge_inv_of_ranges s1.store s2.store base base' t hi1 hi2 hbb hagree
    ca cb hba hcross hbbCell hcaSize hcbSize
  have hbin := elabAt_binOp_int cfg n op a b info hints env s s1 s2 a' b' ca cb t
    hop ht ha hca hb hcb hcaType hcbType
  refine ⟨{s2 with store := s2.store.merge ca cb (.valtype t)}, hbin, hmi.1, hmi.2.1, hmi.2.2⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabBinCompose
