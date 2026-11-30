module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CaseClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CaseClient

open Silmaril.Semantics.Rust.RustBelt.CPS
open Typing OwnedDerivation OwnedDerivation.CaseClient

private theorem return_unit {L : LocalCtx} (scope : List String)
    (ret : "return" ∈ scope) (fresh : "result" ∉ scope) :
    Body "return" L scope [] returnUnit := by
  unfold returnUnit
  apply Body.new (n := 0) fresh
  exact Body.jump (ty := .uninit 0) (List.mem_cons_of_mem _ ret)
    List.mem_cons_self (.inr rfl) (.refl _)

private theorem split_derived {L : LocalCtx} (scope : List String)
    (bound : "examined" ∈ scope) (ret : "return" ∈ scope) (fresh : "result" ∉ scope) :
    Body "return" L scope (caseParts (.var "examined") 3 variants shortLayout)
      (splitBranch (.var "examined")) := by
  let p := Expr.var "examined"
  let tag : Expr × Slot := (.binOp .offset p (.lit (.int 0)), .slice 3 (.uninit 1))
  let pad : Expr × Slot := (.binOp .offset p (.lit (.int 2)), .slice 3 (.uninit 1))
  let payload : Slot := .slice 3 (.initialized shortLayout)
  unfold splitBranch
  apply Body.caseOwn (p := sumPayloadPath p) (owner := payload) (variants := [.unit])
    (rest := [tag, pad]) [(cleanup p, .whole)] (.offset (.var bound)) rfl (.perm (.swap _ _ _)) rfl
  intro i ty branch mode lookup arm
  cases i with
  | zero =>
    have pair := Prod.mk.inj (Option.some.inj arm)
    obtain ⟨rfl, rfl⟩ := pair
    unfold cleanup
    apply Body.deleteParts (p := p) (variants := variants) (payload := shortLayout)
      (rest := []) (.var bound) List.mem_cons_self (.swap _ _ _)
    exact return_unit scope ret fresh
  | succ i => simp at lookup

private theorem inspect_derived {L : LocalCtx} (scope : List String)
    (bound : "examined" ∈ scope) (ret : "return" ∈ scope) (fresh : "result" ∉ scope) :
    Body "return" L scope [(.var "examined", .whole (.initialized (.sum variants)))]
      (inspect (.var "examined")) := by
  let p := Expr.var "examined"
  unfold inspect
  apply Body.caseOwn (p := p) (owner := .whole (.initialized (.sum variants)))
    (variants := variants) (rest := []) [(splitBranch p, .split), (cleanup p, .whole)]
    (.var bound) rfl (.perm (.refl _)) rfl
  intro i ty branch mode lookup arm
  cases i with
  | zero =>
    have equal : ty = shortLayout := (Option.some.inj lookup).symm
    subst ty
    have pair := Prod.mk.inj (Option.some.inj arm)
    obtain ⟨rfl, rfl⟩ := pair
    exact split_derived scope bound ret fresh
  | succ i =>
    cases i with
    | zero =>
      have pair := Prod.mk.inj (Option.some.inj arm)
      obtain ⟨rfl, rfl⟩ := pair
      unfold cleanup
      apply Body.delete (ty := .initialized (.sum variants)) (rest := []) bound (.perm (.refl _))
      exact return_unit scope ret fresh
    | succ i => simp [variants] at lookup

theorem case_main_derived {L : LocalCtx} (wide : Bool) : Body "return" L ["return"] [] (caseBody wide) := by
  unfold caseBody
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := [.unit]) (tag := 0) (rest := []) (by decide) rfl (.refl _)
  cases wide with
  | false =>
    change Body "return" L ["payload", "return"] [(.var "payload", .whole (.initialized shortLayout))]
      (inject 0 1 (.var "payload"))
    unfold inject
    apply Body.new (n := 3) (by decide)
    apply Body.sumMove (variants := variants) (tag := 0) (payload := shortLayout)
      (rest := []) (by decide) (by decide) rfl (.refl _)
    apply Body.delete (ty := .uninit 1) (rest := [(.var "examined", .whole (.initialized (.sum variants)))])
      (by decide) (.perm (.swap _ _ _))
    exact inspect_derived _ (by decide) (by decide) (by decide)
  | true =>
    change Body "return" L ["payload", "return"] [(.var "payload", .whole (.initialized shortLayout))]
      (.letIn (.named "wide") (newExpr 2) <|
        .letIn .anon (sumMemcpyExpr 0 1 (.var "wide") (.var "payload")) <|
        .letIn .anon (deleteExpr 1 (.var "payload")) (inject 1 2 (.var "wide")))
    apply Body.new (n := 2) (by decide)
    apply Body.sumMove (variants := [shortLayout]) (tag := 0) (payload := shortLayout)
      (rest := []) (by decide) (by decide) rfl (.refl _)
    apply Body.delete (ty := .uninit 1) (rest := [(.var "wide", .whole (.initialized wideLayout))])
      (by decide) (.perm (.swap _ _ _))
    unfold inject
    apply Body.new (n := 3) (by decide)
    apply Body.sumMove (variants := variants) (tag := 1) (payload := wideLayout)
      (rest := []) (by decide) (by decide) rfl (.refl _)
    apply Body.delete (ty := .uninit 2) (rest := [(.var "examined", .whole (.initialized (.sum variants)))])
      (by decide) (.perm (.swap _ _ _))
    exact inspect_derived _ (by decide) (by decide) (by decide)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CaseClient
