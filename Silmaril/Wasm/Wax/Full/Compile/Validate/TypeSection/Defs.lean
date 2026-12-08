module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs

@[expose] public section

/-! # The type section, declaratively

`TypeSectionOk gs` states, without running a checker, when the type section `gs` passes
`checkTypes` (`Thms`: `checkTypes_ok_iff`). Types are read in the environment
`TypeEnv.ofGroups gs`, with binder names erased (`eraseRec`). The recursion group `g` that
starts at type index `base` defines `base`, …, `base + g.size - 1`, and each member must
satisfy `TypeDefOk`:

* every type index it mentions (`subIdx`) is below the end of its group;
* its declared supertype, if any, has a smaller index, is defined, and its composite type
  matches (`coreSuperOk`);
* the extension rules: a `cont` type wraps a function type (`ContDefOk`), and the
  supertype rules of continuations and descriptors hold (`SuperExtOk`, over the subtyping
  `defSub` of defined types).

Each group must also satisfy the descriptor-clause rule (`RecGroupDescriptorsOk`).

Two leaves are stated as `Bool`s here. One is `coreSuperOk`, the Core 3.0 matching of
composite types (`func`/`struct`/`array`). Its declarative counterpart is `CoreSuperOk`
(`CoreSuper.Defs`), and `coreSuperOk_iff` (`CoreSuper.Thms`) rewrites one into the other.
The other is `TypeEnv.defSub`, the subtyping relation of defined types itself. Every other
leaf is a `Prop` from `Types.Defs`.

The run-time coherence check `checkWf` in `checkTypes` never rejects
(`checkTypes_eq_checkTypeDefs`), so it does not appear here.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- The rules for one type definition `s` at type index `x`, in a recursion group that
ends before `stop`. `coreSuperOk` is the matching of composite types (Core 3.0), equivalent
to the declarative `CoreSuperOk` by `coreSuperOk_iff` (`CoreSuper.Thms`). -/
structure TypeDefOk (E : TypeEnv) (stop x : Nat) (s : BSubType) : Prop where
  /-- Every type index the definition mentions is in its group or an earlier one. -/
  refsInScope : ∀ y ∈ subIdx s, y < stop
  /-- The supertype comes earlier. -/
  superBefore : ∀ y, s.supertype = some y → y < x
  /-- The supertype is defined, and the composite types match. -/
  superMatch : ∀ y, s.supertype = some y → ∃ t, E.types[y]? = some t ∧ coreSuperOk E s t = true
  /-- A `cont` type wraps a function type. -/
  cont : ContDefOk E.types s
  /-- The supertype rules of continuations and descriptors. -/
  superExt : SuperExtOk E.types E.defSub s

/-- The recursion groups `gs`, the first starting at type index `base`: every member of a
group satisfies `TypeDefOk`, and every group satisfies the descriptor-clause rule. -/
def GroupsOk (E : TypeEnv) : Nat → List BRecType → Prop
  | _, [] => True
  | base, g :: gs =>
    (∀ j (h : j < g.size), TypeDefOk E (base + g.size) (base + j) g[j].2) ∧
      RecGroupDescriptorsOk base (g.map (·.2)) ∧ GroupsOk E (base + g.size) gs

/-- The type section `gs` is valid: its groups, with binder names erased, satisfy
`GroupsOk` in the environment they define. -/
def TypeSectionOk (gs : List BRecType) : Prop :=
  GroupsOk (TypeEnv.ofGroups gs) 0 (gs.map eraseRec)

end Silmaril.Wasm.Wax.Full.Validate
