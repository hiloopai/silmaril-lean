module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Relay.Thms
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Recover the exact written operands and identify the exported function -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Relay
open Core Reconstruction
open scoped Shallow
variable (isa : Bool) (e : Example)

def installation : Elaboration.Installation (previous isa) (scope isa e) (decl e) (pub e) :=
  Supplied.install (origin isa e) (implementation isa e) rfl (only e) (by cases isa <;> lem_rfl)

def relayTree :=
  (Expression.Read.ordinary? (start isa) (before isa e).visible (ps := Flip.sig.params)
    [] Fin.elim0 rhs.val (relay isa)).get (by cases isa <;> cases e <;> lem_rfl)

def code : Elaboration.Code (start isa) (jobs isa e) (installation isa e).world :=
  let u := relayTree isa e
  have ok := Eq.mp (congrArg (fun a => Elaboration.Admitted (start isa) (before isa e).visible rhs.val none a.1 a.2)
    (inferred isa e)) (checked isa e).val.agrees
  .defn Flip.sig ⟨relay isa, u.property ▸ u.val.ordinary_lowers⟩ ok ⟨rfl, rfl⟩
    (.install (installation isa e).checked (by cases isa <;> cases e <;> lem_rfl) (.done _))

def typed : Elaboration.TypedFile (Flip.target isa) [] (start isa) (file e) (installation isa e).world :=
  ⟨"Probe", by cases e <;> lem_rfl, rfl, by cases e <;> decide +kernel, (layout isa e).val.val.1, jobs isa e,
    (issued isa e) ▸ (layout isa e).val.property, code isa e, fun bad => (bad (by cases e <;> rfl)).elim⟩

def development : Elaboration.DevelopmentWith (Supplied.rules (Flip.target isa)) .unit [file e] :=
  ⟨_, .refl _, _, _, .cons (typed isa e) (.nil _ _)⟩

def exported : Shallow.Value (development isa e) ["Probe", name e] ((sig e).scheme 0) :=
  ⟨["Probe", name e], .child (m := (typed isa e).finalScope.exports) rfl (by cases isa <;> cases e <;> lem_rfl)
    (.value (by cases isa <;> cases e <;> lem_rfl)),
    .inr (.fn 0), by cases isa <;> cases e <;> exact (origin _ _).slots.lookup (implementation _ _) 0⟩

def values (δ : TyEnv (ps e).length) : @Table .unit _ _ (sig e) δ Id :=
  letI : TypeModel := .unit
  (sig e).table ((development isa e).world.runtime.reduct Hom.right) δ

theorem named (δ : TyEnv (ps e).length) (x : @Val _ .unit δ ((sig e).dom 0)) :
    (exported isa e).apply δ x = values isa e δ ⟨0,x⟩ := rfl

theorem equation_iff (δ : TyEnv (ps e).length) (f : @Table .unit _ _ (sig e) δ Id) :
    (origin isa e).denote (previous isa).runtime δ f = f ↔ f = values isa e δ :=
  (origin isa e).implementation_iff (previous isa).runtime δ rfl rfl ((implementation isa e).runtime δ) f

theorem result (δ : TyEnv (ps e).length) : values isa e δ = answer e δ :=
  ((equation_iff isa e δ _).mp
    ((congrFun (reads isa (start isa).runtime e δ) _).trans (correct e δ _))).symm

theorem carry_value (δ : TyEnv 1) (x : (δ 0).carrier) (b : Bool) :
    (exported isa .carry).apply δ x b = x :=
  congrFun (congrFun (result isa .carry δ) ⟨0,x⟩) b

theorem guardbit_value (b : Bool) : (exported isa .guardbit).apply Fin.elim0 b = false :=
  congrFun (result isa .guardbit Fin.elim0) ⟨0,b⟩

/-- The explicit finite-depth proof permits dropping the domain condition here. -/
theorem guardbit_graph (b y : Bool) :
    y ∈ (group _).denote (previous isa).runtime Fin.elim0 ⟨0,b⟩ ↔
      (exported isa .guardbit).apply Fin.elim0 b = y :=
  (((implementation isa .guardbit).runtime Fin.elim0).graph_iff
    (agreement isa (start isa).runtime .guardbit Fin.elim0 rfl rfl) ⟨0,b⟩ y).trans
      (and_iff_right (total (previous isa).runtime Fin.elim0 ⟨0,b⟩))

theorem targets : letI := (previous isa).types
    ClosedTargets (sides (origin isa e).bodies) (development isa e).world.runtime :=
  (origin isa e).slots.installed (implementation isa e)

def operands := Supplied.atDeclaration (d := decl e) (origin isa e) (implementation isa e)
  rfl (only e) (by cases isa <;> lem_rfl)

theorem ready : Whole.Ready (Supplied.alignment (Flip.target isa)) (eraseCode (code isa e)) :=
  Fin.cases ⟨⟨(relayTree isa e).val⟩, congrArg Term.erase (relayTree isa e).property, And.intro trivial trivial⟩
    (Fin.cases ⟨(operands isa e).val, (operands isa e).property⟩ fun i => i.elim0)

theorem reconstructed : ∃ x : Whole.BatchTree (Supplied.profile (Flip.target isa)) (Flip.target isa) [file e]
    (eraseBuild (development isa e)), x.Matches (Supplied.alignment (Flip.target isa)) :=
  (Whole.batch_ready_iff _).mp ⟨build_typed (development isa e), ready isa e, trivial⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Relay
