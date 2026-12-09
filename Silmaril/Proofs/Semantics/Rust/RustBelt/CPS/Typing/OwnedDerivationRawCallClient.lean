module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.RawCallClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RawCallClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation OwnedDerivation.RawCallClient Lifetime

private theorem function_derived (outer : Lft) (selected : Vector Lft 1) (call : Lft) :
    let sig := (scheme outer).instantiate selected
    Body "calleeReturn" [(call, [])] ["calleeReturn", "number", "tag"]
      (argumentContext #v["number", "tag"] sig.slots) RawCallClient.functionBody
      [] [(call, [])] sig.result (sig.external call) := by
  simp [scheme, SignatureScheme.instantiate, Signature.slots, SignatureArgument.mapLifetime,
    SignatureArgument.contents, argumentContext]
  unfold RawCallClient.functionBody
  apply Body.delete (ty := .initialized (.sum [.unit])) (by decide) (.perm (.swap _ _ _))
  exact Body.returnBox (by decide) (by decide) (.perm (.refl _))

theorem derived : MainDerivation "return" body := by
  intro outer
  unfold body
  apply Body.new (n := 2) (by decide)
  apply Body.newLifetime [outer]
  intro inner
  let L : LocalCtx := [(inner, [outer]), (outer, [])]
  let frame : Expr × Slot := (.var "frame", .whole (.uninit 2))
  let receiver : Slot := .whole (.initialized resultLayout)
  let callee : Expr × Slot := (.var "callee", .function (scheme outer))
  let number : Expr × Slot := (.var "arg", .whole (.initialized .integer))
  let tagged : Expr × Slot := (.var "tagArg", .whole (.initialized (.sum [.unit])))
  apply Body.letContWithFrame (entryL := L) #v["answer"] #v[receiver] [frame]
    (by decide) (by decide) (by simp)
  · intro a member
    rcases List.mem_singleton.mp member with rfl
    exact .var (by decide)
  · simp [argumentContext, receiver, frame]
    unfold receive
    apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
    apply Body.delete (ty := .initialized resultLayout) (by decide) (.perm (.refl _))
    apply Body.endLifetime
    apply Body.new (n := 0) (by decide)
    exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
  · apply Body.letFunction #v["number", "tag"] (scheme outer)
      (by decide) (by decide) (by decide) (function_derived outer)
    apply Body.new (n := 1) (by decide)
    apply Body.intLiteral 23 (by decide)
    apply Body.assign (.layout .integer rfl) (.var (by decide)) (.var (by decide))
      (.whole (.uninit 1) (.initialized .integer) rfl)
      (.cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil))
    apply Body.new (n := 1) (by decide)
    apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
    apply Body.call (resultName := "returned") (rest := [callee, frame]) (scheme outer) #v[inner]
      #v[.var "arg", .var "tagArg"] (.var (by decide))
    · intro path member
      simp at member
      rcases member with rfl | rfl <;> exact .var (by decide)
    · decide
    · decide
    · decide
    · simp
    · intro κ member
      have equal : κ = inner ∨ κ = outer := by simpa using member
      have outerLive : CallLifetime L outer [] :=
        .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
      rcases equal with rfl | rfl
      · apply CallLifetime.fromParents List.mem_cons_self
        intro parent parentMem
        rcases List.mem_singleton.mp parentMem with rfl
        exact outerLive
      · exact outerLive
    · intro κ mem
      simp [scheme, SignatureScheme.instantiate, Signature.borrowLifetimes,
        SignatureArgument.mapLifetime, SignatureArgument.lifetime] at mem
    · intro edge member
      have only : edge = (inner, outer) := by
        simpa [scheme, SignatureScheme.instantiate, SignatureArgument.mapLifetime, LifetimeRef.resolve]
          using member
      cases only
      exact .localParent List.mem_cons_self List.mem_cons_self
    · have take : ExtractInputs [tagged, number, callee, frame] [number, tagged] [callee, frame] :=
        .cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil)
      simpa [scheme, SignatureScheme.instantiate, SignatureArgument.mapLifetime, Signature.slots,
        SignatureArgument.contents, pathArgumentContext, number, tagged, callee, frame] using take
    · exact .lexical List.mem_cons_self
    · let r : Expr := .var "returned"
      let before : Expr × Slot := (r, .whole (.initialized .integer))
      let after : Expr × Slot := (r, receiver)
      exact show ContextIncl L [] [before, callee, frame] [frame, after] from
        .trans (.perm (.swap _ _ _))
          (.trans (.frame [before, frame] (.drop callee))
            (.trans (.frame [frame] (.slot r (.whole (.packUnit .integer))))
              (.perm (.swap _ _ _))))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RawCallClient
