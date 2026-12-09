module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.Client.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.BoxAccess.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Memcpy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation Lifetime
open CPS.Typing.OwnedDerivation.InstructionLinkClient
open Iris Iris.BI

private theorem argument_paths {scope : List String} {T : OwnedDerivation.Context} {p flag : String}
    (pBound : p ∈ scope) (flagBound : flag ∈ scope) :
    ∀ i : Fin 2, JumpArgument scope T (loopArgs p flag)[i.val] := by
  intro i
  by_cases first : i.val = 0
  · have pos : i = (0 : Fin 2) := Fin.ext first
    subst i
    exact .var pBound
  · have inside := i.isLt
    have pos : i = (1 : Fin 2) := Fin.ext (by omega)
    subst i
    exact .var flagBound

theorem source : InstructionMainDerivation imports "ret" code := by
  intro κ
  let L : LocalCtx := [(κ, [])]
  unfold code
  apply InstructionClient.letInstr (.source (.primitive (.new 2))) (by decide) .nil
  apply InstructionClient.letContRecWithContract (entryL := L) #v["p", "flag"] (.template loopInput)
    (by decide) (by decide) (by simp)
  · intro path mem
    have eq : .var "frame" = path := by
      simpa [LocalContract.captures, ContextTemplate.captures, loopInput, frame, TemplatePath.captured] using mem
    rw [← eq]
    exact .var (by decide)
  · simp only [LocalContract.bind, loopInput, ContextTemplate.plug, List.map_cons, List.map_nil,
      TemplatePath.instantiate, Vector.getElem_map, id_eq]
    change InstructionClient (imports κ) "ret" L ["loop", "p", "flag", "frame", "ret"]
      [(box, full), frame, flag "flag"] loop [LocalTarget.withTemplate "loop" L loopInput]
    unfold loop
    apply InstructionClient.ifBool (.var (by decide)) (by simp [flag])
    · let T : OwnedDerivation.Context := [(box, full), frame]
      have omitFlag : ContextIncl L [] (T ++ [flag "flag"]) T :=
        .trans (.perm (List.perm_middle (l₁ := T) (l₂ := []))) (.frame T (.drop (flag "flag")))
      refine InstructionClient.consequence (offered := [LocalTarget.withTemplate "loop" L loopInput])
        (.refl _) ?_ omitFlag ?_
      · intro target mem
        rcases List.mem_singleton.mp mem with rfl
        exact List.mem_cons_self
      · unfold finish
        apply InstructionClient.letInstr
          (.imported (readDecl L) (.fixed List.mem_cons_self) (by simp [readDecl, List.subset_def]) rfl (by simp [readDecl]))
          (by decide) (.cons (.perm (.refl _)) .nil)
        change InstructionClient (imports κ) "ret" L ["result", "loop", "p", "flag", "frame", "ret"]
          [(box, vacant), (result, integer), frame] _ [LocalTarget.withTemplate "loop" L loopInput]
        apply InstructionClient.seqInstr
          (.imported (storeDecl L) (.fixed (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp [storeDecl, List.subset_def])
            rfl (by simp [storeDecl]))
          (.cons (.perm (.refl _)) (.cons (.perm (.refl _)) .nil))
        apply InstructionClient.body
        apply Body.delete (ty := .initialized .integer) (by decide) (.perm (.refl _))
        apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
        apply Body.new (n := 0) (by decide)
        exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
    · apply InstructionClient.body
      unfold retry
      apply Body.releaseValue (p := .var "flag") (ty := .boolean)
        (.perm (List.perm_middle (l₁ := [(box, full), frame]) (l₂ := [])))
      apply Body.boolLiteral true (by decide)
      refine Body.jumpTemplate (label := "loop") (input := loopInput) (loopArgs "p" "ready")
        (argument_paths (by decide) (by decide)) (by decide) List.mem_cons_self (.refl _) ?_
      change ContextIncl L [] [flag "ready", (box, full), frame] [(box, full), frame, flag "ready"]
      exact .perm (List.perm_middle (l₁ := [(box, full), frame]) (l₂ := [])).symm
  · apply InstructionClient.body
    unfold invoke
    apply Body.new (n := 1) (by decide)
    apply Body.intLiteral 17 (by decide)
    apply Body.assign (.layout .integer rfl) (.var (by decide)) (.var (by decide))
      (.whole (.uninit 1) (.initialized .integer) rfl)
      (.cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil))
    apply Body.boolLiteral false (by decide)
    refine Body.jumpTemplate (label := "loop") (input := loopInput) (loopArgs "box" "start")
      (argument_paths (by decide) (by decide)) (by decide) List.mem_cons_self (.refl _) ?_
    change ContextIncl L [] [flag "start", (.var "box", full), frame] [(.var "box", full), frame, flag "start"]
    exact .perm (List.perm_middle (l₁ := [(.var "box", full), frame]) (l₂ := [])).symm

private theorem close_read (env : Environment) (p : Expr) :
    env.close (.read .na1 p) = .read .na1 (env.close p) := by
  induction env generalizing p with
  | nil => rfl
  | cons pair env ih =>
    obtain ⟨x, v⟩ := pair
    exact ih (p.subst x v.toExpr)

private theorem close_write (env : Environment) (p q : Expr) :
    env.close (.write .na1 p q) = .write .na1 (env.close p) (env.close q) := by
  induction env generalizing p q with
  | nil => rfl
  | cons pair env ih =>
    obtain ⟨x, v⟩ := pair
    exact ih (p.subst x v.toExpr) (q.subst x v.toExpr)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem read_certificate (L : LocalCtx) : InstructionCertificate (GF := GF) (readDecl L) := by
  unfold InstructionCertificate
  intro env _
  simp only [readDecl, Context.interp, ContextTemplate.interp, List.map_cons, List.map_nil,
    TemplatePath.instantiate, Vector.getElem_map, close_read]
  change ⊢ typedInstruction [] L
    [.hasty (env.close box) (full.own (GF := GF))] (.read .na1 (env.close box))
    (fun v => [.hasty (env.close box) vacant.own, .hasty v.toExpr integer.own])
  exact type_deref_one_instr [] L full.own integer.own vacant.own
    integer_ownership_has_size (read_box_move [] L 1 integer.own integer_ownership_has_size)
    (env.close box)

theorem store_certificate (L : LocalCtx) : InstructionCertificate (GF := GF) (storeDecl L) := by
  unfold InstructionCertificate
  intro env _
  simp only [storeDecl, capturedOutput, Context.interp, ContextTemplate.interp, List.map_cons, List.map_nil,
    TemplatePath.instantiate, close_write]
  change ⊢ typedInstruction [] L
    [.hasty (env.close box) (vacant.own (GF := GF)), .hasty (env.close result) integer.own]
    (.write .na1 (env.close box) (env.close result)) (fun _ => [.hasty (env.close box) full.own])
  have typedAccess : ⊢ typedWrite [] L (vacant.own (GF := GF)) 1 integer.own full.own :=
    write_box [] L 1 (uninitOwnership 1) integer.own
      (uninit_ownership_has_size 1) integer_ownership_has_size
  exact type_assign_one_instr [] L vacant.own integer.own full.own typedAccess (env.close box) (env.close result)

theorem certificates (κ : Lft) : InstructionCertificates (GF := GF) (imports κ) := by
  intro decl member
  cases member with
  | fixed mem =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact read_certificate _
    · cases List.mem_singleton.mp mem
      exact store_certificate _
  | instantiate _ mem _ _ => cases mem
  | atLifetime _ mem _ => cases mem

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkClient
