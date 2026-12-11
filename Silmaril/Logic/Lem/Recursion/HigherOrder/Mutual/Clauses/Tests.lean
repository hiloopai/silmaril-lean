module

import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Probe.File
import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Peers.Automatic
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # Rigid arguments, preceding imports and strict checking of every row -/

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Tests
open Core
open scoped Shallow
variable (isa : Bool)

example : (positions (Probe.bindings .ordered) "f").map Fin.val = [0, 2] := by lem_rfl
example : (positions (Probe.bindings .ordered) "g").map Fin.val = [1, 3] := by lem_rfl
example : (Reconstruction.Whole.operands (Probe.decl .ordered).val).length = 4 := by lem_rfl

example : (positions Peers.bindings "f").map Fin.val = [0, 1] := by lem_rfl
example : (positions Peers.bindings "g").map Fin.val = [2, 3] := by lem_rfl
example : (Reconstruction.Whole.operands Peers.decl.val).length = 4 := by lem_rfl
example : List.ofFn (fun j => (Peers.heads j).rest.length + 1) = [2, 2, 2, 2] := by lem_rfl

private abbrev bits : TyEnv 1 := fun _ => ⟨Bool, false⟩
example : (Peers.exported isa 0).apply bits [true, false] true = true ∧
    (Peers.exported isa 1).apply bits [true, false] true = false := ⟨rfl, rfl⟩

-- This group also passes descent, but the cons row for f calls the wrong peer.
private def wrong (F : Fragment) : Group F Peers.sig where
  rules := Fin.cases (.list (.ret (.lam (.var 0))) (.tail 0 (.var 0))) (fun _ => (Peers.demand F).rules 1)

example (F : Fragment) : (wrong F).structural = true := rfl

private theorem wrong_peer : letI := (Probe.start isa).types
    ¬ ∀ f, (Peers.origin isa).matrix.Unfolds bits f ((wrong _).step (Probe.start isa).runtime f) := by
  intro rows
  let _ := (Probe.start isa).types
  have e := ((Peers.origin isa).matrix.agreement_iff (wrong _) bits).mp rows
  let f : Table Peers.sig bits Id := fun z _ => z.1 == 0
  have clash := congrFun (congrFun (congrFun ((Peers.agreement isa bits).symm.trans e) f) ⟨0,[true]⟩) false
  exact Bool.false_ne_true clash

private def imported := Probe.typed isa .given (by decide)
private def w := (Probe.installation isa .given (by decide)).world
private def lib : Pattern.Linker.Imports (w isa).frame :=
  letI := (w isa).types
  ⟨rfl, Hom.right.comp Hom.left, rfl⟩

private def source := lem_files% ["client.lem" =>
"import Clauses
val carry : forall 'a. 'a -> bool -> bool
let rec carry x false = Clauses.f true true
and carry x true = carry x false
"]

private def bad := lem_files% ["client.lem" =>
"import Clauses
val carry : forall 'a. 'a -> bool -> bool
let rec carry x false = Clauses.f true true
and carry x true = carry x false
and carry x false = x
"]

private def missing := lem_files% ["client.lem" =>
"import Clauses
val carry : forall 'a. 'a -> bool -> bool
let rec carry x true = carry x false
"]

private inductive Input where
  | good | bad | missing

private def file : Input → Surface.File
  | .good => source.val[0]'(by decide)
  | .bad => bad.val[0]'(by decide)
  | .missing => missing.val[0]'(by decide)

variable (c : Input)
private abbrev ps := ["a"]
private abbrev xs := ["carry"]
private abbrev sig : Signature 1 1 := ⟨fun _ => .param 0, fun _ => .arr .bool .bool⟩
private def args : Arguments sig := ⟨fun _ => 1, fun _ _ => .bool, fun _ => .bool, fun _ => rfl⟩

private def layout := Shallow.success
  (Elaboration.layoutWith (Source.hooks (Probe.target isa) .unit).plan (Probe.target isa)
    (Elaboration.origin (file c)) 32
    (Elaboration.fileScope (imported isa).register (w isa) (file c) "Client") (file c).decls)
  (by cases isa <;> cases c <;> lem_rfl)

private def scope := (Probe.site? (layout isa c).val.val.2).get (by cases isa <;> cases c <;> lem_rfl)
private def bs := match ((file c).decls[2]'(by cases c <;> decide)).val with
  | .value (.recursive _ bs) => bs
  | _ => []

private def heads (j : Fin (bs c).length) : Head ((bs c).get j) :=
  (head? _).get (by revert j; cases c <;> decide +kernel)

private def header : Header (w isa) (scope isa c) (bs c) ps xs sig (.shared ps sig) where
  nonempty := by cases c <;> decide
  params := by decide
  names := by cases c <;> lem_rfl
  spec := by
    intro i; apply Spine.Specification.signed <;> revert i <;> cases isa <;> cases c <;> decide +kernel
  slot := by cases isa <;> cases c <;> decide +kernel
  fresh := by
    intro i; have : i = (0 : Fin 1) := Fin.eq_zero i
    subst i; cases isa <;> cases c <;> exact ⟨by lem_rfl, by lem_rfl⟩
  args := args
  head := heads c
  arity := by cases c <;> decide +kernel

private def matrix? := ordinary? (header isa c) ((lib isa).resolver (scope isa c).visible ps)
  rfl rfl (Elaboration.synth (w isa) (scope isa c).visible ps 16) 8

example : (matrix? isa .good).isSome := by cases isa <;> lem_rfl
example : (matrix? isa .bad).isNone := by cases isa <;> lem_rfl
example : (matrix? isa .missing).isNone := by cases isa <;> lem_rfl

private def m := (matrix? isa .good).get (by cases isa <;> lem_rfl)

private theorem carried {D : TypeModel} (δ : TyEnv 1) (ρ : Env δ (peers xs sig).val.ctx)
    (x : Val δ (.param 0)) :
    ((m isa).decision 0).eval (w isa).model δ ρ x false = true ∧
    ((m isa).decision 0).eval (w isa).model δ ρ x true = ρ (0 : Fin 1) x false := by
  cases isa <;> constructor <;> lem_rfl

private theorem unfolds {D : TypeModel} (δ : TyEnv 1) (f : Table sig δ Id) (x : Val δ (.param 0)) :
    let u := step (m isa).bodies (w isa).model δ f ⟨0,x⟩
    u false = true ∧ u true = f ⟨0,x⟩ false := by
  let s := (peers xs sig).property
  have hit := carried isa δ (s.env δ (env f)) x
  rw [eq_of_heq (Matrix.peer (xs := xs) δ f (0 : Fin 1)), ← s.in_out ((m isa).decision 0), s.eval_inward] at hit
  exact hit

private abbrev exports := Exports.shared ps sig
private def answer {D : TypeModel} : Model exports.fragment := fun _ z =>
  z.property ▸ (fun _ _ _ => true)

variable {D : TypeModel} (δ : TyEnv 1)

private theorem solve (f : Table sig δ Id) (x : Val δ (.param 0)) (y : Bool)
    (ok : step (m isa).bodies (w isa).model δ f = f) : f ⟨0,x⟩ y = true := by
  have h := unfolds isa δ f x
  rw [ok] at h
  cases y <;> first | exact h.1 | exact h.2.trans h.1

private theorem stable :
    step (m isa).bodies (@Elaboration.World.model (w isa) D) δ (fun _ _ => true) = (fun _ _ => true) := by
  funext ⟨i,x⟩ y; cases Fin.eq_zero i
  have h := unfolds isa δ (fun _ _ => true) x
  cases y <;> first | exact h.1 | exact h.2

private def pointwise : Mutual.Solution (m isa).bodies (@Elaboration.World.model (w isa) D) δ where
  eval _ _ := true
  solves_iff f := by
    refine ⟨fun ok => ?_, fun eq => eq.symm ▸ stable isa δ⟩
    funext ⟨i,x⟩ y; cases Fin.eq_zero i; exact solve isa δ f x y ok

private def solution : Family.Solution exports.instances (m isa).bodies (@Elaboration.World.model (w isa) D) :=
  Family.ofInstances exports (pointwise isa) answer fun η =>
    funext fun z => congrFun (eq_of_heq (exports.at_instance answer z.1 η)) z.2

private def origin : Origin .standard (w isa) (scope isa .good) (bs .good) ps xs sig exports :=
  ⟨header isa .good, by simp only [xs, List.forall_mem_cons]; cases isa <;> exact ⟨by lem_rfl, by simp⟩,
    lib isa, (), _, m isa⟩

private def implementation : Implementation (origin isa) := ⟨@solution isa .unit, fun [_] => solution isa⟩
private def decl := (file .good).decls[2]'(by decide)
private def installClient : Elaboration.CheckedInstallation (w isa) (scope isa .good) decl {values := xs} :=
  install (origin isa) (implementation isa) (t := Probe.target isa) (.refl _) rfl
    (ts := .all) (by lem_rfl) (by cases isa <;> lem_rfl)

private def jobs := [Elaboration.Job.install (scope isa .good) decl {values := xs}]

private def client : Elaboration.TypedFile (Probe.target isa) (imported isa).register (w isa) (file .good)
    (installClient isa).world :=
  have issued : (layout isa .good).val.val.2 = jobs isa := by cases isa <;> lem_rfl
  ⟨"Client", by lem_rfl, by cases isa <;> lem_rfl, by cases isa <;> decide +kernel,
    (layout isa .good).val.val.1, jobs isa, issued ▸ (layout isa .good).val.property,
    .install (installClient isa) (by cases isa <;> lem_rfl) (.done _), fun bad => (bad (by cases isa <;> lem_rfl)).elim⟩

private def development : Elaboration.DevelopmentWith (rules (Probe.target isa)) .unit (Probe.given.val ++ source.val) :=
  ⟨_, .refl _, _, _, .cons (imported isa) (.cons (client isa) (.nil _ _))⟩

example : (development isa).world.lookup ["Client", "carry"] = some ⟨_, .inr (exports.symbol 0)⟩ := by
  cases isa <;> exact lookup (origin _) (implementation _) 0

example : letI := (Probe.start isa).types
    ClosedTargets ((Probe.origin isa .given).matrix.sides (installClient isa).extension.hom)
      ((installClient isa).world.runtimeAt (installClient isa).extension.types_eq) :=
  later (Probe.origin isa .given) (Probe.implementation isa .given (by decide)) (installClient isa).extension

private def texts {ss : Elaboration.Sources} (_ : Shallow.Parsed ss) := ss

/-- Original input bytes for the optional pinned compiler replay. -/
public def fixtures : List (String × List (String × String)) :=
  [("given", texts Probe.given), ("ordered", texts Probe.ordered), ("cycle", texts Probe.cycle),
    ("peers", texts Peers.source), ("client", texts Probe.given ++ texts source), ("bad", texts Probe.given ++ texts bad),
    ("missing", texts Probe.given ++ texts missing)]

run_elab do
  for n in [``Pattern.Source.functionCode_select, ``positions_ordered, ``Header.original, ``Matrix.lowers,
      ``Matrix.hit, ``Matrix.equations_iff, ``Matrix.targets_iff, ``Matrix.portable, ``Matrix.solution,
      ``ordinary?, ``install, ``source_iff, ``generic_source_iff, ``installed, ``installed_generic, ``named, ``later,
      ``Written.atDeclaration, ``Probe.original, ``Probe.overlap, ``Probe.unfold_step, ``Probe.twice,
      ``Probe.agreement, ``Probe.bounded, ``Probe.total, ``Probe.no_implementation, ``Probe.targets,
      ``Probe.reconstructed, ``development, ``Matrix.unfolds_iff, ``Matrix.agreement_iff,
      ``Matrix.equations_structural, ``Matrix.portable_structural,
      ``structuralInstance, ``ofStructural, ``Peers.agreement, ``Peers.unfolds, ``Peers.decreases, ``Peers.rows_iff,
      ``Peers.equations_iff, ``Peers.named, ``Peers.bounded, ``Peers.targets, ``Peers.portable, ``Peers.reconstructed,
      ``Peers.Automatic.same, ``wrong_peer] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Tests
