module

import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Consequence
import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Runtime
import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Classes
import all Silmaril.Logic.Lem.Shallow.Sized.Check
meta import Lean.Util.CollectAxioms

/-! # Separating lexical interpretations and numeric instances -/

namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Tests
open scoped Shallow
open Elaboration (World)
open Core (Hom Model)
open Shallow.Sized (unrestricted operations)
set_option maxRecDepth 12000

private def input := lem_files% ["signals.lem" =>
  "val signal : forall ''m. vector bool ''m -> bool let signal v = true"]
private def d := lem_standard% input .hol
private def goals := lem_files% ["client.lem" => "open import Signals
lemma claim : forall v. (signal : vector bool ''w -> bool) v"]
private def client := lem_sizes% d goals
private def q := lem_size_goal% client ["Client","claim"]
example : client.claims = [q] := by lem_rfl

noncomputable section
attribute [local irreducible] d q

private abbrev w := d.development.world
private abbrev D := Vector.types d.prepared.types
private abbrev init := World.start d.prepared.rules d.prepared.types
private abbrev arg : Ty 0 1 :=
  .named vectorHead ([.var 0] : List (Core.NumExpr 1)).get (Datatype.Template.arguments ([.bool] : List (Ty 0 1)))
private abbrev signal : Scheme 0 1 := ⟨[], .arr arg .bool⟩
private theorem shape : w.frag = init.frag.sum signal.fragment := by lem_rfl
private theorem hd : w.types = D := (operations d).types
private theorem h0 : init.types = D := d.prepared.vectors.symm
private def v0 : @Pattern.Includes D _ _ (init.runtimeAt h0) (Vector.model d.prepared.types) :=
  (Reconstruction.Expression.Read.Mixed.standardAt d.prepared ⟨init, rfl, rfl⟩).vectors.vec
private def V : Hom Vector.fragment w.frag := letI := D; v0.hom.comp d.development.files.extension.hom

private def answer (changed : Bool) (n : Nat) := !(changed && n == 1)
private def signals (changed : Bool) : @Model D signal.fragment
  | _, .mk ν _, _ => fun _ => answer changed (ν 0)

private def table (changed : Bool) : @Model D w.frag :=
  letI := D
  let M : @Model D init.frag := init.runtimeAt h0
  Eq.ndrec (motive := @Model D) (M.sum (signals changed)) shape.symm

private abbrev old (changed : Bool) := pull (w := w.frame) hd (Hom.id w.frag) (table changed)

private theorem basis (changed : Bool) : data w.frame (old changed) := by
  apply (pull_data (w := w.frame) hd (Hom.id _) (table changed)).mpr
  change @Model.reduct D _ _ w.data (table changed) = _
  have eq : @Model.reduct D _ _ w.data (table changed) = @Model.reduct D _ _ init.data (init.runtimeAt h0) := by lem_rfl
  exact eq.trans ((data_at (w := init.frame) h0 _).mpr (init.dataLaw rfl))

private theorem vec (changed : Bool) : @Model.reduct D _ _ V (table changed) = Vector.model d.prepared.types := by
  let _ := D
  have eq : (table changed).reduct V = (init.runtimeAt h0).reduct v0.hom := by lem_rfl
  exact eq.trans v0.agrees

private abbrev sizeArg (i : Nat) : Assignment q.body.params.sizes.length := fun _ => i

private def picked := (Adapter.select signal [] [(signal.body, signal.body)] default).toOption.get (by lem_rfl)
private def hom : Hom signal.fragment w.frag := Eq.ndrec (motive := Hom signal.fragment) Hom.right shape.symm
private def family : Family w.frag := ⟨0,1,signal,hom⟩
private abbrev call : Global w.frag 0 ([] : List (Constraint 1)) :=
  family.global picked.types picked.sizes picked.admitted
private theorem same (ν : Assignment 1) (ok : Satisfies [] ν) : call.type.erase ν = signal.body.erase ν :=
  (Ty.erase_subst ..).trans (picked.agrees ν ok _ (.head _))
private abbrev sig : Signature := ⟨⟨[],["w"]⟩, [], .bool⟩
private abbrev ls : Locals sig := [("v",arg)]
private def matrix : Expr w.frag [] (ctx ls) .bool :=
  .convert (.app (.convert call.expr same) (.convert (var ls 0) (fun _ _ => rfl))) (fun _ _ => rfl)

private theorem inputs (i : Nat) (M : Incoming w.frame) :
    payloads w.frame M (sizeArg i) (unrestricted _) q.body.checked.term := by
  lem_show (payloads w.frame M (fun _ => i) (unrestricted _) matrix)
  exact ⟨global_payloads M call _ _, trivial⟩
private theorem body (i : Nat) (M : @Model D w.frag) :
    (∀ δ ρ, q.body.checked.term.eval M (sizeArg i) (unrestricted _) δ ρ = true) =
      (∀ δ ρ, matrix.eval M (fun _ => i) (unrestricted _) δ ρ = true) := by lem_rfl

private theorem value (changed : Bool) (i : Nat) (δ : Core.TyEnv 0)
    (ρ : @Core.Env _ _ D δ (ctx ls (fun _ => i))) :
    matrix.eval (table changed) (fun _ => i) (unrestricted _) δ ρ = answer changed i := by
  let _ := D
  let ν : Assignment 1 := fun _ => i
  let ok := unrestricted ν
  have obs := family.eval_global (M := table changed) picked.types picked.sizes picked.admitted ν ok δ ρ
  have fn : ((.convert call.expr same : Expr w.frag [] (ctx ls) signal.body).eval (table changed) ν ok δ ρ) =
      (fun _ : Fin i → Bool => answer changed i) := by
    apply eq_of_heq
    refine ((eqRec_heq _ _).trans obs).trans ?_
    exact heq_of_eq (by lem_rfl)
  exact congrFun fn _

private theorem at_size (changed : Bool) (i : Nat) :
    q.matrixHolds hd (sizeArg i) (old changed) ↔ answer changed i = true := by
  let _ := D
  refine (q.matrixHolds_iff hd _ _ (inputs i (old changed))).trans ?_
  have e : atModel (w := w.frame) hd (old changed) = table changed :=
    at_pull (w := w.frame) hd (.id _) (table changed)
  refine (iff_of_eq ((body i _).trans (congrArg (fun M => ∀ δ ρ, matrix.eval M (fun _ => i) (unrestricted _) δ ρ = true) e))).trans ?_
  constructor
  · intro h
    let ρ : Core.Env Fin.elim0 (ctx ls (fun _ => i)) := fun j => ((ctx ls (fun _ => i) j).denote Fin.elim0).point
    exact (value changed i Fin.elim0 ρ).symm.trans (h Fin.elim0 ρ)
  · exact fun h δ ρ => (value changed i δ ρ).trans h

private abbrev goal (i : Nat) := q.ground V (sizeArg i)
private abbrev model (changed : Bool) : Core.Interpretation w.frag := ⟨D, table changed⟩

private theorem ground (changed : Bool) (i : Nat) :
    (goal i).holds (model changed) ↔ answer changed i = true :=
  (Core.Sentence.holds_map (.id _) (model changed) (goal i)).symm.trans
    ((q.matrixHolds_ground_iff hd _ V (.id _) _ (basis changed) (vec changed)
      (inputs i (old changed))).trans (at_size changed i))

-- Each target reflects the counterexample separately. The changed
-- import satisfies the basis laws but violates the defining equation.
private theorem rooms (changed : Bool) (i : Nat) (s : HOL4.FromLem.Family.Supply) :
    (Lem.ToHOL.family.holds (model changed) (Lem.ToHOL.sentence (goal i)) ↔ answer changed i = true) ∧
    (HOL4.FromLem.Family.family.holds (model changed) (HOL4.FromLem.Family.sentence s (goal i)) ↔
      answer changed i = true) ∧
    ((ToIsabelle.translate (goal i)).holds (ToIsabelle.expand (model changed)) ↔ answer changed i = true) := by
  simp only [Lem.ToHOL.sat_iff, HOL4.FromLem.Family.sat_iff, ToIsabelle.satisfaction, ToIsabelle.restrict_expand]
  exact ⟨ground changed i, ground changed i, ground changed i⟩

private theorem separated :
    (∀ i, q.matrixHolds hd (sizeArg i) (old false)) ∧
      ¬ q.matrixHolds hd (sizeArg 1) (old true) ∧ q.matrixHolds hd (sizeArg 0) (old true) :=
  ⟨fun i => (at_size false i).mpr rfl, fun h => Bool.noConfusion ((at_size true 1).mp h),
    (at_size true 0).mpr rfl⟩

end

run_cmd do
  for n in [``occurrence_code, ``occurrence_value, ``read_using, ``read_plain, ``read_qualified,
      ``Whole.open_body_eq, ``authorized, ``linked, ``Definition.equations_iff, ``Definition.runtime_equations,
      ``Class.Qualified.source_varying, ``Class.Qualified.equations_varying_iff,
      ``Shallow.Sized.Claim.matrixHolds_runtime, ``Shallow.Sized.Claim.matrixHolds_target_iff,
      ``Shallow.Sized.History.Goal.family_target_iff, ``Shallow.Sized.History.Goal.family_entails_iff,
      ``rooms, ``separated] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Tests
