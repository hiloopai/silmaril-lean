module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.FunctionClient.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkFunctionClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation Lifetime
open CPS.Typing.OwnedDerivation.InstructionLinkFunctionClient
open Iris Iris.BI

private def selfSlot : Expr × Slot := (.var "self", .function scheme)
private def runSlot : Expr × Slot := (.var "run", .function scheme)
private def argument (κ : Lft) : Expr × Slot := (.var "arg", .whole (.unique κ .integer))
private def emptyArg : Expr × Slot := (.var "arg", .whole (.uninit 1))
private def outerScope : List String := ["seed", "frame", "ret"]
private def innerScope : List String := ["self", "calleeReturn", "arg", "seed", "frame", "ret"]

private theorem callee_derived : LinkedFunctionBody imports declaration outerScope [seed] := by
  intro selected call
  change Vector Lft 1 at selected
  let κ := selected[0]
  simp [declaration, FunctionIntro.bodyScope, FunctionIntro.binders, visibleScope, outerScope,
    FunctionIntro.bodyContext, scheme, SignatureScheme.instantiate, Signature.slots,
    SignatureArgument.mapLifetime, SignatureArgument.contents, argumentContext, LifetimeRef.resolve,
    Signature.external, SignatureArgument.lifetime]
  change InstructionClient imports "calleeReturn" [(call, [])] innerScope
    [selfSlot, argument κ, seed] callee [] [(call, [])] (.unique κ .integer) (callExternal call κ)
  unfold callee
  have unpack : PrimitiveInstruction innerScope [(call, [])] (callExternal call κ) [argument κ]
      (.read .na1 (.var "arg")) ⟨[emptyArg], some (.unique κ .integer)⟩ :=
    .deref (.unique κ .integer) (.var (by decide)) (.moveWhole (.unique κ .integer))
  apply InstructionClient.letInstr (.source (.primitive unpack)) (by decide)
    (.cons (.perm (.swap _ _ _)) .nil)
  change InstructionClient imports "calleeReturn" [(call, [])] ("view" :: innerScope)
    [emptyArg, view κ, selfSlot, seed] _ [] [(call, [])] (.unique κ .integer) (callExternal call κ)
  have take : ExtractInputs [emptyArg, view κ, selfSlot, seed] [view κ, seed] [emptyArg, selfSlot] :=
    .cons (.perm (.swap _ _ _))
      (.cons (.perm (List.perm_middle (l₁ := [emptyArg, selfSlot]) (l₂ := []))) .nil)
  have imported : ClientInstruction imports ("view" :: innerScope) [(call, [])] (callExternal call κ)
      [view κ, seed] store (capturedOutput [view κ]) :=
    .imported (storeDecl selected call) (.instantiate family List.mem_cons_self selected call)
      (by simp [storeDecl, innerScope, List.subset_def]) rfl (fun _ mem => mem)
  apply InstructionClient.seqInstr imported take
  apply InstructionClient.body
  apply Body.packUnique (κ := κ) (ty := .integer) (by decide) (by decide) (.swap _ _ _)
  apply Body.forgetFunction (scheme := scheme) (.perm (.swap _ _ _))
  exact Body.returnBox (by decide) (by decide) (.perm (.refl _))

theorem source : InstructionMainDerivation (fun _ => imports) "ret" code := by
  intro root
  unfold code
  apply InstructionClient.letInstr (.source (.primitive (.new 2))) (by decide) .nil
  apply InstructionClient.letInstr (.source (.primitive (.intLiteral 41))) (by decide) .nil
  refine InstructionClient.letFunctionInstr declaration (by decide) (by decide) (by decide)
    ?_ callee_derived (by decide) (.cons (.perm (.refl _)) .nil) ?_
  · constructor
    · intro entry mem
      rcases List.mem_singleton.mp mem with rfl
      exact .var (by decide)
    · intro entry mem
      rcases List.mem_singleton.mp mem with rfl
      exact .value .integer
    · intro entry mem
      rcases List.mem_singleton.mp mem with rfl
      exact .value .integer
  · apply InstructionClient.body
    simp only [InstructionOutput.toTemplate, capturedOutput, ContextTemplate.plug, List.map_nil,
      List.nil_append, List.append_nil]
    change Body "ret" [(root, [])] ["run", "seed", "frame", "ret"] [runSlot, frame] invoke
    unfold invoke
    apply Body.newLifetime []
    intro κ
    let L : LocalCtx := [(κ, []), (root, [])]
    let blocked : Expr × Slot := (.var "owner", .blockedBox κ .integer)
    let argumentBox : Expr × Slot := (.var "argument", .whole (.unique κ .integer))
    apply Body.new (n := 1) (by decide)
    apply Body.intLiteral 17 (by decide)
    apply Body.assign (.layout .integer rfl) (.var (by decide)) (.var (by decide))
      (.whole (.uninit 1) (.initialized .integer) rfl)
      (.cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil))
    apply Body.borrowBox (κ := κ) (ty := .integer) (.var (by decide)) (.perm (.refl _))
    apply Body.new (n := 1) (by decide)
    apply Body.packUnique (κ := κ) (ty := .integer) (by decide) (by decide) (.refl _)
    apply Body.letCall (rest := [blocked, runSlot, frame]) scheme #v[κ] #v["argument"]
      (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · intro live mem
      have found : live = κ ∨ live = root := by simpa [L] using mem
      rcases found with rfl | rfl
      · exact .fromParents List.mem_cons_self (by simp)
      · exact .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
    · simp [scheme, SignatureScheme.instantiate, Signature.borrowLifetimes,
        SignatureArgument.mapLifetime, SignatureArgument.lifetime, LifetimeRef.resolve]
    · simpa [scheme, SignatureScheme.instantiate, SignatureArgument.mapLifetime] using (call_outlives_nil L [])
    · have extracted : ExtractInputs [argumentBox, blocked, runSlot, frame] [argumentBox] [blocked, runSlot, frame] :=
        .cons (.perm (.refl _)) .nil
      simpa [scheme, SignatureScheme.instantiate, Signature.slots, SignatureArgument.mapLifetime,
        SignatureArgument.contents, argumentContext, LifetimeRef.resolve, argumentBox] using extracted
    · unfold cleanup
      apply Body.unpackUnique (κ := κ) (ty := .integer) (by decide) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
      apply Body.releaseUnique (κ := κ) (.perm (.refl _))
      apply Body.endLifetime
      simp [unblockContext, Slot.unblock, blocked, runSlot, frame]
      apply Body.delete (ty := .initialized .integer) (by decide) (.perm (.refl _))
      apply Body.forgetFunction (scheme := scheme) (.perm (.refl _))
      apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

private theorem close_store (env : Environment) (p q : Expr) :
    env.close (.write .na1 p q) = .write .na1 (env.close p) (env.close q) := by
  induction env generalizing p q with
  | nil => rfl
  | cons pair env ih =>
    obtain ⟨x, v⟩ := pair
    exact ih (p.subst x v.toExpr) (q.subst x v.toExpr)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem store_certificate (selected : Vector Lft 1) (call : Lft) :
    InstructionCertificate (GF := GF) (storeDecl selected call) := by
  unfold InstructionCertificate
  intro env _
  let κ := selected[0]
  let L : LocalCtx := [(call, [])]
  let E := callExternal call κ
  let reference := (Slot.unique κ .integer).own (GF := GF)
  let int := (Slot.value .integer).own (GF := GF)
  simp only [storeDecl, Context.interp, ContextTemplate.interp, capturedOutput,
    List.map_cons, List.map_nil, TemplatePath.instantiate]
  change ⊢ typedInstruction E L [.hasty (env.close (.var "view")) reference, .hasty (env.close (.var "seed")) int]
    (env.close (.write .na1 (.var "view") (.var "seed")))
    (fun _ => [.hasty (env.close (.var "view")) reference])
  rw [close_store]
  have live : CallLifetime L κ E :=
    .fromExternal List.mem_cons_self (.fromParents List.mem_cons_self (by simp))
  exact type_assign_uniq_path_instr E L κ integerOwnership integer_ownership_has_size
    (call_lifetime_interp E (fun _ h => h) live)
    (env.close (.var "view")) (env.close (.var "seed"))

theorem certificates : InstructionCertificates (GF := GF) imports := by
  intro decl member
  cases member with
  | fixed mem => cases mem
  | instantiate f mem selected call =>
    rcases List.mem_singleton.mp mem with rfl
    exact store_certificate selected call
  | atLifetime _ mem _ => cases mem

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkFunctionClient
