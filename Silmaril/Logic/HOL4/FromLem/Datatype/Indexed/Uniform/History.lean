module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Uniform.Thms
public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Elimination.History
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The two solved Graft histories in coherent HOL4 models -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Uniform

open Lem
open ToIsabelle.Variant.Indexed.Uniform (A Graft)
open Development.Target (compileHOL4 hol4)
open scoped Lem.Shallow
set_option maxRecDepth 30000

attribute [local irreducible] before after src dst transport ToIsabelle.Variant.Indexed.Example.g

/-- Both clients are ordinary definitions. Their equations are present,
although neither declaration is an assertion job. -/
theorem rows :
    (compileHOL4 before.development).equations.map Prod.fst = [["Graft", "grow"], ["Graft", "fetch"]] ∧
    (compileHOL4 after.development).equations.map Prod.fst = [["Graft", "grow"], ["Graft", "fetch"]] :=
  ⟨by lem_rfl, by lem_rfl⟩

variable {w : Elaboration.World} (g : Graft w) (V : Family.Supply)

/-- Schematic equality closed over the default, flag and returned field. -/
def equation := Basic.comparison (V 1) g.lhs (.var 2)

private theorem eval_ref (X : @Core.Model w.types w.frag)
    (t : Core.Ty 1) (z : w.frag.Const ⟨1, t⟩) (δ : Core.TyEnv 1) (ρ : @Core.Env _ _ w.types δ Graft.Γ) :
    letI := w.types
    ((Core.Ref.mk _ z Core.Ty.param).term (Core.Ty.subst_id t)).eval X δ ρ = X _ z δ := by
  let _ := w.types; exact eq_of_heq (Core.Ref.eval_term _ _ X δ ρ)

theorem equation_iff (X : @Core.Model w.types w.frag) :
    Family.family.holds ⟨_, X⟩ (equation g V) ↔
      ∀ δ (d f x : A δ), X _ g.read δ d (X _ g.plant δ f x) = x := by
  let _ := w.types; rw [equation, Basic.comparison_iff]
  simp only [Graft.lhs, Core.Term.eval, eval_ref]
  exact ⟨fun ok δ d f x => ok δ (fun j => if j = 0 then d else if j = 1 then f else x), fun ok δ ρ => ok δ _ _ _⟩

theorem equations :
    Family.family.holds (Development.runtime sw) (equation src V) ∧
    Family.family.holds (Development.runtime tw) (equation dst V) :=
  ⟨(equation_iff ..).mpr fetch_grow, (equation_iff ..).mpr regular_grow⟩

/-- The original declaration exports the full indexed group. -/
theorem exports : Exported sw ToIsabelle.Variant.Indexed.Uniform.S :=
  ((exports? before ToIsabelle.Variant.Indexed.Uniform.S).get (by lem_rfl)).down

/-- One coherent model realizes the entire indexed basis, solves both
ordinary definitions and satisfies the open client law. -/
theorem joint :
    (hol4 V).Solves before.development.files.extension (Development.runtime sw) ∧
    Family.family.holds (Development.runtime sw) (equation src V) ∧
    Elimination.Builds (link before exports.layout) (Development.runtime sw) exports.layout ∧
    Elimination.Laws (link before exports.layout) V (Development.runtime sw) :=
  ⟨(((hol4 V).runtime_iff before.development (Development.runtime sw)).mp rfl).1,
    (equations V).1, Elimination.linked V before exports.layout⟩

section
variable {ss} {l : Lem.Standard.Linked .hol ss} {g : Graft l.development.world}
  {M : @Core.Model l.development.world.types l.development.world.frag}
  (ok : (hol4 V).Solves l.development.files.extension ⟨_, M⟩) {δ : Core.TyEnv 1}

include ok in
/-- Agreement at all assignments transfers the open equation. -/
theorem equation_at
    (a : ∀ δ, Inputs l.development.files.extension M l.development.world.runtime g.plant δ)
    (b : ∀ δ, Inputs l.development.files.extension M l.development.world.runtime g.read δ) :
    Family.family.holds ⟨_, M⟩ (equation g V) ↔
      Family.family.holds (Development.runtime l.development.world) (equation g V) := by
  rw [Development.runtime, equation_iff, equation_iff]
  refine forall_congr' fun δ => ?_
  rw [Inputs.runtime V l ok _ _ (a δ), Inputs.runtime V l ok _ _ (b δ)]

include ok in
private theorem plant_eq (a : Inputs l.development.files.extension M l.development.world.runtime g.plant δ)
    (f x : A δ) : M _ g.plant δ f x = g.grow δ f x :=
  congrFun (congrFun (Inputs.runtime V l ok _ _ a) f) x

include ok in
private theorem read_eq (a : Inputs l.development.files.extension M l.development.world.runtime g.read δ)
    (d : A δ) (t : g.Tree δ) : M _ g.read δ d t = g.fetch δ d t :=
  congrFun (congrFun (Inputs.runtime V l ok _ _ a) d) t
end

variable {X : @Core.Model sw.types sw.frag} {Y : @Core.Model tw.types tw.frag}
  (hx : (hol4 V).Solves before.development.files.extension ⟨_, X⟩)
  (hy : (hol4 V).Solves after.development.files.extension ⟨_, Y⟩)
  (δ θ : Core.TyEnv 1) (p : A δ ≃ A θ)

include hx hy in
/-- Determine both functions from the compiled definitions at these
assignments. The compared inputs are occurrences in the residual bodies. -/
theorem grow_at
    (a : Inputs before.development.files.extension X sw.runtime src.plant δ)
    (b : Inputs after.development.files.extension Y tw.runtime dst.plant θ) (f x : A δ) :
    transport δ θ p (X _ src.plant δ f x) = Y _ dst.plant θ (p f) (p x) :=
  (congrArg (transport δ θ p) (plant_eq V (g := src) hx a f x)).trans
    ((grow_eq δ θ p f x).trans (plant_eq V (g := dst) hy b _ _).symm)

include hx hy in
theorem fetch_at
    (a : Inputs before.development.files.extension X sw.runtime src.read δ)
    (b : Inputs after.development.files.extension Y tw.runtime dst.read θ) (d : A δ) (t : src.Tree δ) :
    Y _ dst.read θ (p d) (transport δ θ p t) = p (X _ src.read δ d t) :=
  (read_eq V (g := dst) hy b _ _).trans
    ((fetch_eq δ θ p d t).trans (congrArg p (read_eq V (g := src) hx a d t).symm))

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Uniform
