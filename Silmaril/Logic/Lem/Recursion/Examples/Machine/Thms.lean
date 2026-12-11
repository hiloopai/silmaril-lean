module

public import Silmaril.Logic.Lem.Recursion.Examples.Machine.Meaning
public import Silmaril.Logic.Lem.Recursion.Examples.Machine.Programs
public import Silmaril.Logic.Lem.Recursion.Targets.Defs
public import Silmaril.Logic.HOL4.FromLem.Family.Definition
import Silmaril.Proofs.Logic.Lem.Recursion.Examples.Machine.Filter
import Silmaril.Proofs.Logic.Lem.Recursion.Examples.Machine.Fixed
import Silmaril.Proofs.Logic.Lem.Recursion.Examples.Machine.Position
import Silmaril.Proofs.Logic.Lem.Recursion.Examples.Machine.Take

/-! # Values of the four original recursive PPC exports and their target interpretations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Machine
open Core
noncomputable section
attribute [local irreducible] project value
variable (isa : Bool) (o : Op) (δ : TyEnv o.scheme.arity)

/-- Equality of the entire functions, including all dictionary and
accumulator arguments, under the two mathematical Standard selections. -/
theorem value_eq : (value isa o).apply δ = expected isa o δ :=
  match o, δ with
  | .optMap, η => Proofs.opt_eq isa η
  | .fix, η => Proofs.fix_eq isa η
  | .pos, η => Proofs.pos_eq isa η
  | .take, η => Proofs.take_eq isa η

theorem term_value :
    @Term.value _ (types isa) _ _ (runtime isa) (term isa o) δ = expected isa o δ := by
  let _ := types isa
  let r : Ref (world isa).frag o.scheme.arity := ⟨_, (value isa o).symbol, Ty.param⟩
  exact (eq_of_heq (r.eval_term o.scheme.body.subst_id _ δ (emptyEnv δ))).trans (value_eq isa o δ)

private theorem expansion {D : TypeModel} {w : Elaboration.World} (e : w.types = D) {k sc}
    (b : Elaboration.SavedBody w.runtime w.lookup k) (x : w.frag.Const sc)
    (found : w.lookup k = some ⟨sc, x⟩) (hs : b.scheme = sc) (η : TyEnv sc.arity) :
    @Term.value _ D _ sc.body (w.runtimeAt e) (cast (congrArg (Elaboration.Body w.frag) hs) b.term) η =
      w.runtimeAt e sc x η := by
  cases e; cases hs
  have same : b.sym = x := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj (b.found.symm.trans found))).2
  exact same ▸ (b.agrees η).symm

theorem program_value :
    @Term.value _ (types isa) _ _ (runtime isa) (program isa o) δ = expected isa o δ := by
  unfold program; split <;> rename_i h
  · exact (expansion _ _ _ (value isa o).found (sameScheme isa o h) δ).trans (value_eq isa o δ)
  · exact term_value isa o δ

private theorem preserves {t reg w fs path sig} {b : Elaboration.Build t reg w fs}
    (u : Shallow.Value b path sig) (η : TyEnv sig.arity) {v : Elaboration.World} (e : Elaboration.Extension b.world v) :
    v.runtimeAt (e.types_eq.trans b.files.extension.types_eq) sig (e.hom sig u.symbol) η = u.apply η :=
  congrFun (congrFun (congrFun (e.runtimeAt_reduct b.files.extension.types_eq) sig) u.symbol) η

/-- Later files preserve the original keys and values. -/
theorem after {v : Elaboration.World} (e : Elaboration.Extension (world isa) v) :
    v.lookup (key o.name) = some ⟨o.scheme, e.hom _ (value isa o).symbol⟩ ∧
      v.runtimeAt (e.types_eq.trans (project isa).development.files.extension.types_eq)
        o.scheme (e.hom _ (value isa o).symbol) δ = expected isa o δ :=
  ⟨(congrArg v.lookup (named isa o).symm).trans (e.lookup (value isa o).found),
    (preserves (value isa o) δ e).trans (value_eq isa o δ)⟩

open HOL4.FromLem

theorem hol4_generated :
    letI := types false
    Family.read (Family.supply o.scheme.arity) (program false o) (String.intercalate "." (key o.name))
      (runtime false) δ = expected false o δ :=
  letI := types false
  (Family.read_eq ..).trans (program_value false o δ)

/-- One model realizes all four original exports at every ground instance. -/
theorem hol4_model {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : Library O}
    (L : Link B (world false).frag S) (sep : B.Separated) (inj : Function.Injective L.name) :
    ∃ N : HOL4.Model S, @HOL4.FromLem.Standard _ (types false) B N.families ∧
      Agrees L (runtime false) N ∧ ∀ (o : Op) (σ : Fin o.scheme.arity → HOL4.Ty O 0),
        HEq (((closed L (term false o)).subst σ).closed N) (expected false o (params N.families σ)) := by
  obtain ⟨_, std⟩ := realize_types sep (types false)
  obtain ⟨N, rfl, agree⟩ := realize std inj (runtime false)
  exact ⟨N, std, agree, fun f σ => (closed_agrees std agree σ _).trans (heq_of_eq (term_value false f _))⟩

theorem isabelle (ρ : HOLLight.TypeValuation.{0}) :
    letI := types true
    let h := ToIsabelle.fits (program true o)
    let N := (ToIsabelle.frame (program true o)).model (runtime true) δ
    ∀ ν η, h.checked.denote N ρ ν η = ToIsabelle.encode (types true) δ ρ h.result (expected true o δ) := by
  let _ := types true
  intro h N ν η
  exact (h.denote ν (xs := emptyEnv δ) (fun j => j.elim0)).trans (congrArg _ (program_value true o δ))

end
end Silmaril.Logic.Lem.Recursion.Examples.Machine
