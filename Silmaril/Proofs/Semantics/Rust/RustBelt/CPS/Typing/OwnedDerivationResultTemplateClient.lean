module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ResultTemplateClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ResultTemplateClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation Lifetime
open CPS.Typing.OwnedDerivation.ResultTemplateClient

private def box : Slot := .whole (.initialized (.product fields))

private def unitSlice (p : Expr) : Expr × Slot :=
  (productOffsetPath p 0, .slice 1 (.initialized .unit))

private def intSlice (p : Expr) : Expr × Slot :=
  (productOffsetPath p 0, .slice 1 (.initialized .integer))

private theorem callee_derived (call : Lft) :
    let signature := scheme.instantiate ()
    Body "calleeReturn" [(call, [])] ["calleeReturn", "box"] (argumentContext #v["box"] signature.slots)
      calleeBody [] [(call, [])] signature.result (signature.external call) := by
  simp [scheme, SignatureScheme.instantiate, Signature.slots, SignatureArgument.contents, argumentContext]
  exact .returnBox (by decide) (by decide) (.perm (.refl _))

private theorem receive_derived {root : Lft} :
    Body "return" [(root, [])] ["answer", "frame", "return"]
      (input.plug #v[.var "answer"]) receive := by
  let p := Expr.var "answer"
  let updated : Expr × Slot := (.var "updated", .value .integer)
  change Body "return" [(root, [])] ["answer", "frame", "return"]
    [unitSlice p, frame, intSlice p] receive
  unfold receive
  apply Body.intLiteral 41 (by decide)
  have take : [updated, unitSlice p, frame, intSlice p].Perm
      [intSlice p, updated, unitSlice p, frame] :=
    (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))).trans
      ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
  apply Body.assign (.layout .integer rfl) (.offset (.var (by decide))) (.var (by decide))
    (.slice 1 (.initialized .integer) (.initialized .integer) rfl)
    (.cons (.perm take) (.cons (.perm (.refl _)) .nil))
  apply Body.productContext (ProductContext.merge (p := p) (owner := box) (fields := fields)
    (frame := [frame]) rfl (by simp [fields]) (.swap _ _ _))
  apply Body.delete (ty := .initialized (.product fields)) (by decide) (.perm (.refl _))
  apply Body.delete (ty := .uninit 1) (by decide) (.perm (.refl _))
  apply Body.new (n := 0) (by decide)
  exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

theorem derived : MainDerivation "return" body := by
  intro root
  let L : LocalCtx := [(root, [])]
  let callee : Expr × Slot := (.var "callee", .function scheme)
  let r : Expr := .var "returned"
  let returned : Expr × Slot := (r, box)
  unfold body
  apply Body.new (n := 1) (by decide)
  apply Body.letContWithContract (entryL := L) #v["answer"] (.template input)
    (by decide) (by decide) (by simp)
  · intro path member
    have only : .var "frame" = path := by
      simpa [LocalContract.captures, ContextTemplate.captures, input, TemplatePath.captured, frame] using member
    rw [← only]
    exact .var (by decide)
  · have args : (#v["answer"] : Vector String 1).map Expr.var = #v[.var "answer"] := by
      apply Vector.ext
      intro i hi
      have zero : i = 0 := by omega
      subst i
      rw [Vector.getElem_map]
      rfl
    simpa [LocalContract.bind, args, L] using (receive_derived (root := root))
  · apply Body.letFunction #v["box"] scheme (by decide) (by decide) (by decide) (fun _ => callee_derived)
    apply Body.new (n := 1) (by decide)
    apply Body.intLiteral 23 (by decide)
    apply Body.assign (.layout .integer rfl) (.var (by decide)) (.var (by decide))
      (.whole (.uninit 1) (.initialized .integer) rfl)
      (.cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil))
    apply Body.productContext (ProductContext.packUnit (p := .var "arg") (ty := .integer)
      (frame := [callee, frame]) (.refl _))
    apply Body.callTemplate (resultName := "returned") (input := input) (rest := [callee, frame]) scheme ()
      #v[.var "arg"] (.var (by decide))
    · intro p mem
      rcases List.mem_singleton.mp mem with rfl
      exact .var (by decide)
    · decide
    · decide
    · decide
    · simp [callee]
    · intro κ mem
      have only : κ = root := by simpa [L] using mem
      subst κ
      exact .fromParents List.mem_cons_self (by simp)
    · intro κ mem
      simp [scheme, SignatureScheme.instantiate, Signature.borrowLifetimes, SignatureArgument.lifetime] at mem
    · exact call_outlives_nil _ _
    · have take : ExtractInputs [(.var "arg", box), callee, frame] [(.var "arg", box)] [callee, frame] :=
        .cons (.perm (.refl _)) .nil
      simpa [scheme, SignatureScheme.instantiate, Signature.slots, SignatureArgument.contents,
        pathArgumentContext, box, fields] using take
    · exact .template List.mem_cons_self
    · change ContextIncl L [] [returned, callee, frame] [unitSlice r, frame, intSlice r]
      exact .trans (.perm (.swap _ _ _)) <|
        .trans (.frame [returned, frame] (.drop callee)) <|
        .trans (.product (.split (p := r) (owner := box) (fields := fields) rfl (.refl _)))
          (.perm (.cons _ (.swap _ _ _)))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ResultTemplateClient
