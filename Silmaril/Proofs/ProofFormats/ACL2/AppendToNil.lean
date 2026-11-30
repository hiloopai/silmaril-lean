module

public import Silmaril.ProofFormats.ACL2.AppendToNil.Defs
public import Silmaril.Logic.ACL2.Structural.Thms

namespace Silmaril.Proofs.ProofFormats.ACL2.AppendToNil

open Silmaril.Logic.ACL2 Silmaril.ProofFormats.ACL2.AppendToNil
open Silmaril.Logic.ACL2.Recursive
open Silmaril.Logic.ACL2.Structural (atomCase consCase cdrSubstitution)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

abbrev Tm := Term world.signature 1
abbrev Derivation (locals : List Tm) (t : Tm) := Structural.Proof world.theory locals t

def x : Tm := .var 0

def listAt (t : Tm) : Tm := .app trueSymbol (fun _ => t)

def appendAt (a b : Tm) : Tm := .app appendSymbol ![a, b]

def goalAt (t : Tm) : Tm := (listAt t).implies (.equal (appendAt t .nil) t)

theorem targetExact : exportedTarget = Sentence.mk 1 (goalAt x) := rfl

theorem oneArg (a : Tm) (f : Fin 1 → Tm) (h : f 0 = a) :
    f = fun _ => a := funext (Fin.forall_fin_one.2 h)

theorem twoArgs (a b : Tm) (f : Fin 2 → Tm) (h₀ : f 0 = a) (h₁ : f 1 = b) :
    f = ![a, b] := funext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)

def trueInclusion : trueWorld.Extension world :=
  appendBlock.worldExtension trueWorld appendFresh

theorem trueUnfold {locals : List Tm} :
    Derivation locals (.equal (listAt x) (.ite (.consp x) (listAt (.cdr x)) (.equal x .nil))) := by
  have mem := Presentation.equations_map trueInclusion.presentation
    (Block.equation_mem (P := World.initial.presentation) trueBlock trueSelf)
  have d := Structural.Proof.specialize (Γ := world.theory) (locals := locals) (fun _ : Fin 1 => x)
    (Structural.Proof.global (p := (trueBlock.equation trueSelf).map
      trueInclusion.presentation.signature) (Or.inl mem))
  change Derivation locals (.equal (listAt x) (.ite (.consp x)
    (.app trueSymbol _) (.equal x .nil))) at d
  let conclusion (args : Fin 1 → Tm) :=
    Derivation locals (.equal (listAt x) (.ite (.consp x) (.app trueSymbol args) (.equal x .nil)))
  refine (congrArg conclusion (oneArg (.cdr x) _ ?_)).mp d
  rfl

theorem appendUnfold {locals : List Tm} :
    Derivation locals (.equal (appendAt x .nil)
      (.ite (.consp x) (.cons (.car x) (appendAt (.cdr x) .nil)) .nil)) := by
  have mem := Block.equation_mem (P := trueWorld.presentation) appendBlock appendSelf
  have d := Structural.Proof.specialize (Γ := world.theory) (locals := locals) (![x, .nil])
    (Structural.Proof.global (p := appendBlock.equation appendSelf) (Or.inl mem))
  change Derivation locals (.equal (.app appendSymbol _)
    (.ite (.consp x) (.cons (.car x) (.app appendSymbol _)) .nil)) at d
  let conclusion (lhs rhs : Fin 2 → Tm) :=
    Derivation locals (.equal (.app appendSymbol lhs)
      (.ite (.consp x) (.cons (.car x) (.app appendSymbol rhs)) .nil))
  refine (congrArg₂ conclusion (twoArgs x .nil _ ?_ ?_) (twoArgs (.cdr x) .nil _ ?_ ?_)).mp d <;> rfl

theorem refl {locals : List Tm} (a : Tm) : Derivation locals (.equal a a) :=
  .primitive (.refl a)

theorem ifCongr {locals : List Tm} {test value : Tm} (yes no : Tm)
    (h : Derivation locals (.equal test value)) :
    Derivation locals (.equal (.ite test yes no) (.ite value yes no)) :=
  .congr (.ite (.var (0 : Fin 3)) (.var 1) (.var 2)) ![test, yes, no] ![value, yes, no]
    (Fin.forall_fin_succ.2 ⟨h, Fin.forall_fin_two.2 ⟨refl yes, refl no⟩⟩)

theorem ifAtom {locals : List Tm} (yes no : Tm)
    (h : Derivation locals (atomCase (0 : Fin 1))) :
    Derivation locals (.equal (.ite (.consp x) yes no) no) :=
  .trans (ifCongr yes no h) (.primitive (.ifNil yes no))

theorem ifCons {locals : List Tm} (yes no : Tm)
    (h : Derivation locals (consCase (0 : Fin 1))) :
    Derivation locals (.equal (.ite (.consp x) yes no) yes) :=
  .trans (ifCongr yes no h) (.primitive (.ifTruth yes no))

theorem cdrGoal : (goalAt x).subst (cdrSubstitution 0) = goalAt (.cdr x) := by
  change (listAt (.cdr x)).implies (.equal (.app appendSymbol _) (.cdr x)) = _
  exact congrArg (fun args : Fin 2 → Tm => (listAt (.cdr x)).implies
    (.equal (.app appendSymbol args) (.cdr x))) (twoArgs (.cdr x) .nil _ rfl rfl)

theorem baseProof : Derivation [atomCase (0 : Fin 1)] (goalAt x) := by
  apply Structural.Proof.impliesIntro
  have atom : Derivation [listAt x, atomCase (0 : Fin 1)] (atomCase (0 : Fin 1)) :=
    .localHyp (by simp)
  have list : Derivation [listAt x, atomCase (0 : Fin 1)] (listAt x) :=
    .localHyp List.mem_cons_self
  have xNil := Structural.Proof.eqMp
    (.trans trueUnfold (ifAtom (listAt (.cdr x)) (.equal x .nil) atom)) list
  exact .trans (.trans appendUnfold (ifAtom (.cons (.car x) (appendAt (.cdr x) .nil)) .nil atom))
    (.symm xNil)

theorem stepProof :
    Derivation [consCase (0 : Fin 1), (goalAt x).subst (cdrSubstitution 0)] (goalAt x) := by
  apply Structural.Proof.impliesIntro
  let locals : List Tm := [listAt x, consCase (0 : Fin 1), (goalAt x).subst (cdrSubstitution 0)]
  have cons : Derivation locals (consCase (0 : Fin 1)) := .localHyp (by simp [locals])
  have list : Derivation locals (listAt x) := .localHyp List.mem_cons_self
  have ih : Derivation locals (goalAt (.cdr x)) := cdrGoal ▸
    (Structural.Proof.localHyp (p := (goalAt x).subst (cdrSubstitution 0))
      (by simp [locals]) : Derivation locals _)
  have tailList := Structural.Proof.eqMp
    (.trans trueUnfold (ifCons (listAt (.cdr x)) (.equal x .nil) cons)) list
  have tailAppend := Structural.Proof.mp ih tailList
  have replaceTail := Structural.Proof.congr (.cons (.var (0 : Fin 2)) (.var 1))
    ![.car x, appendAt (.cdr x) .nil] ![.car x, .cdr x]
    (Fin.forall_fin_two.2 ⟨refl (.car x), tailAppend⟩)
  exact .trans (.trans appendUnfold (ifCons (.cons (.car x) (appendAt (.cdr x) .nil)) .nil cons))
    (.trans replaceTail (.carCdrElim cons))

public theorem rightIdentity : Structural.World.Provable world exportedTarget := by
  rw [targetExact]
  exact .cdrInduction 0 (goalAt x) baseProof stepProof

public theorem inputChecked : Structural.World.Checked world :=
  .ofWeak (Block.extendWorld_checked (W := trueWorld) (B := appendBlock) (fresh := appendFresh)
    (Block.extendWorld_checked (W := World.initial) (B := trueBlock) (fresh := trueFresh)
      (World.checked_bare Signature.empty)))

public theorem admittedModels {P : Primitives} (size : CdrSize P) :
    world.Models (admittedModel size) := by
  have first : trueWorld.Models (trueModel size) :=
    Block.modelBy_models (W := World.initial) (B := trueBlock) (M := initialModel P) (fresh := trueFresh)
      (measure (size.rank (M := initialModel P) trueArgument)).wf
      (trueTerminates size) (World.valid_bare _ _ fun _ ⟨_, _, _, body, _⟩ => nomatch body)
  exact Block.modelBy_models (W := trueWorld) (B := appendBlock) (M := trueModel size)
    (fresh := appendFresh) (measure (size.rank (M := trueModel size) appendArgument)).wf
    (appendTerminates size) first

end Silmaril.Proofs.ProofFormats.ACL2.AppendToNil
