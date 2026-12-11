module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Saved
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The linked reader distinguishes the two Garden functions -/

public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Saved.Proofs
open Datatype.Indexed.Ground.Client Core Elaboration
open scoped Shallow
set_option maxRecDepth 30000
attribute [local irreducible] before after d

private def plant := (Shallow.value? after.development ["Garden", "plant"] ⟨0, .arr .bool readType⟩).get (by lem_rfl)
private def swap := (Shallow.value? after.development ["Garden", "swap"] ⟨0, .arr .bool readType⟩).get (by lem_rfl)
private def read := (Shallow.value? after.development ["Client", "read"] ⟨0, .arr readType .bool⟩).get (by lem_rfl)

private theorem read_plant (b : Bool) : tw.runtime _ read.symbol Fin.elim0 (tw.runtime _ plant.symbol Fin.elim0 b) = b := by
  cases b
  · exact Eq.trans (by lem_rfl) Example.miss_false
  · exact Eq.trans (by lem_rfl) Example.hit_holds

private theorem read_swap (b : Bool) : tw.runtime _ read.symbol Fin.elim0 (tw.runtime _ swap.symbol Fin.elim0 b) = !b := by
  cases b
  · exact Eq.trans (by lem_rfl) Example.hit_holds
  · exact Eq.trans (by lem_rfl) Example.miss_false

/-- Identify both linked symbols at the checked result type. -/
theorem different {a : Ty 0} (x : Saved tw ["Garden", "plant"] (.arr .bool a))
    (y : Saved tw ["Garden", "swap"] (.arr .bool a)) (b : Bool) :
    tw.runtime _ x.sym Fin.elim0 b ≠ tw.runtime _ y.sym Fin.elim0 b := by
  have p := Option.some.inj (x.found.symm.trans (show tw.lookup ["Garden", "plant"] = some ⟨_, plant.symbol⟩ by lem_rfl))
  have q := Option.some.inj (y.found.symm.trans (show tw.lookup ["Garden", "swap"] = some ⟨_, swap.symbol⟩ by lem_rfl))
  have he := congrArg (fun s : Entry tw.frag => s.1) p
  have h : Ty.arr .bool a = .arr .bool readType := eq_of_heq (congr_arg_heq Scheme.body he)
  have : a = readType := (Ty.arr.inj h).2
  subst a
  have hp : x.sym = plant.symbol := eq_of_heq (Sigma.mk.inj_iff.mp p).2
  have hq : y.sym = swap.symbol := eq_of_heq (Sigma.mk.inj_iff.mp q).2
  rw [hp, hq]
  intro eq
  have e : b = !b := (read_plant b).symm.trans ((congrArg (tw.runtime _ read.symbol Fin.elim0) eq).trans (read_swap b))
  cases b <;> contradiction

theorem equation_false {a : Ty 0} (x : Saved tw ["Garden", "plant"] (.arr .bool a))
    (y : Saved tw ["Garden", "swap"] (.arr .bool a)) :
    ¬family.holds (Development.runtime tw) (comparison x.body y.body) := by
  intro h
  have eq := (comparison_iff _ _ _).mp h Fin.elim0 (fun i => i.elim0)
  exact different x y true (congrFun ((x.agrees _).trans (eq.trans (y.agrees _).symm)) true)

end Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Saved.Proofs
