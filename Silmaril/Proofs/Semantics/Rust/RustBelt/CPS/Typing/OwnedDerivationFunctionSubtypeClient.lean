module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.FunctionSubtypeClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.FunctionSubtypeClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation OwnedDerivation.FunctionSubtypeClient Lifetime

theorem distinct_variance (L : LocalCtx) (root : Lft) : FunctionSubtype L [] (source root) (target root) := by
  apply FunctionSubtype.variance (.indexed #v[.bound 0])
  · intro selected call
    change Vector Lft 2 at selected
    let short := selected[0]
    let middle := selected[1]
    suffices check : CallOutlives L [(short, middle), (middle, root)] [(short, root)] by
      simpa [SignatureSelection.select, SignatureScheme.instantiate, SignatureArgument.mapLifetime,
        Signature.external, LifetimeRef.resolve, short, middle, narrow, wide,
        SignatureType.mapLifetime, SignatureType.requirements] using check
    intro edge mem
    rcases List.mem_singleton.mp mem with rfl
    exact .trans (.externalEdge List.mem_cons_self) (.externalEdge (List.mem_cons_of_mem _ List.mem_cons_self))
  · intro selected call
    suffices step : ArgumentSubtypes L _ [.core narrow] [.core wide] by
      simpa [SignatureSelection.select, SignatureScheme.instantiate, SignatureArgument.mapLifetime,
        LifetimeRef.resolve, narrow, wide, SignatureType.mapLifetime] using step
    exact .cons (.data rfl rfl (.owned 1 (.layout (.packUnit .integer)))) .nil
  · intro selected call
    suffices step : ArgumentSubtype L _ (.core wide) (.core narrow) by
      simpa [SignatureSelection.select, SignatureScheme.instantiate, SignatureArgument.mapLifetime,
        LifetimeRef.resolve, narrow, wide, SignatureType.mapLifetime] using step
    exact .data rfl rfl (.owned 1 (.layout (.unpackUnit .integer)))

theorem derived : MainDerivation "return" body := by
  intro root
  unfold body
  apply Body.new (n := 2) (by decide)
  apply Body.new (n := 1) (by decide)
  apply Body.intLiteral 37 (by decide)
  apply Body.assign (.layout .integer rfl) (.var (by decide)) (.var (by decide))
    (.whole (.uninit 1) (.initialized .integer) rfl)
    (.cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil))
  apply Body.new (n := 1) (by decide)
  apply Body.assign (.typedWhole leaf) (.var (by decide)) (.var (by decide))
    (.whole (.uninit 1) (Contents.ofCore (narrow (α := Lft)).toCore) rfl)
    (.cons (.perm (.refl _)) (.cons (.perm (.refl _)) .nil))
  apply Body.newLifetime [root]
  intro child
  apply Body.letFunction #v["input"] (source root) (by decide) (by decide) (by decide)
  · intro selected call
    simp [source, SignatureScheme.instantiate, Signature.slots, SignatureArgument.contents, argumentContext,
      SignatureArgument.mapLifetime, wide, SignatureType.mapLifetime]
    unfold callee
    let contents := Contents.ofCore (wide (α := Lft)).toCore
    apply Body.new (n := 1) (by decide)
    apply Body.move (ty := contents) (dst := "moved") (src := "input") (by decide) (by decide) (.refl _)
    apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
    exact .returnBox (by decide) (by decide) (.perm (.refl _))
  · let L : LocalCtx := [(child, [root]), (root, [])]
    let frame : Expr × Slot := (.var "frame", .whole (.uninit 2))
    let arg : Expr × Slot := (.var "arg", .whole (Contents.ofCore (narrow (α := Lft)).toCore))
    have convert : ContextIncl L []
        [(.var "convert", .function (source root)), arg, frame]
        [(.var "convert", .function (target root)), arg, frame] :=
      .frame [arg, frame] (.slot _ (.function (distinct_variance L root)))
    apply Body.consequence (.refl _) (offered := []) (by simp [LocalTargets.Consequence]) convert
    apply Body.letCall (rest := [(.var "convert", .function (target root)), frame]) (target root) #v[child, root] #v["arg"]
      (by decide) (by decide) (by decide) (by decide) (by simp) List.mem_cons_self
    · intro κ mem
      have rootLive : CallLifetime L root := .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
      have which : κ = child ∨ κ = root := by simpa [L] using mem
      rcases which with rfl | rfl
      · apply CallLifetime.fromParents List.mem_cons_self
        intro p member
        rcases List.mem_singleton.mp member with rfl
        exact rootLive
      · exact rootLive
    · simp [target, SignatureScheme.instantiate, Signature.borrowLifetimes, SignatureArgument.mapLifetime,
        narrow, SignatureType.mapLifetime, SignatureType.requirements]
    · intro edge mem
      have found : edge ∈ [(child, root), (root, root)] := by
        simpa [target, SignatureScheme.instantiate, SignatureArgument.mapLifetime, narrow,
          SignatureType.mapLifetime, SignatureType.requirements, LifetimeRef.resolve] using mem
      rcases List.mem_cons.mp found with rfl | last
      · exact .localParent List.mem_cons_self List.mem_cons_self
      · rcases List.mem_singleton.mp last with rfl
        exact .refl root
    · have take : ExtractInputs [(.var "convert", .function (target root)), arg, frame] [arg]
          [(.var "convert", .function (target root)), frame] := .cons (.perm (.swap _ _ _)) .nil
      simpa [target, arg, SignatureScheme.instantiate, SignatureArgument.mapLifetime, narrow,
        SignatureType.mapLifetime, Signature.slots, SignatureArgument.contents, argumentContext] using take
    · unfold cleanup
      apply Body.endLifetime
      simp [unblockContext, Slot.unblock, target, SignatureScheme.instantiate,
        SignatureArgument.mapLifetime, narrow, SignatureType.mapLifetime, SignatureArgument.contents]
      apply Body.forgetFunction (p := .var "convert") (scheme := target root) (.perm (.swap _ _ _))
      apply Body.deref (.typedWhole leaf) (by decide) (.var (by decide))
        (.moveWhole (Contents.ofCore (narrow (α := Lft)).toCore)) (.perm (.refl _))
      apply Body.delete (ty := .initialized .integer) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 1) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.FunctionSubtypeClient
