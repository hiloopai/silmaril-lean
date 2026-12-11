module

public import Silmaril.Logic.Lem.Reconstruction.Language.Soundness
public import Silmaril.Logic.Lem.Shallow.Reading

/-! # Equations of open source terms and compiled obligations -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration
variable {w z : World} {g : Store} {ns : Namespace} {e : Surface.ExprNode} {c : Demand}
    {f : Symbols g w} {t : c.Term g ns e}

universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {κ : Silmaril.Inst.Comorphism Core.institution B}

/-- Compare any linked term, for example the public name of a definition,
with the original open operand. Works in each target model whose lexical
reduct implements the used operations, without pinning the other symbols. -/
theorem Emission.equation_iff (a : Emission t f) (i : Extension w z)
    (E : Lem.Development.Target.EquationCompiler κ) (N : B.Mod (κ.sig z.frag))
    (I : Inputs (κ.mod z.frag N).types) (h : letI := (κ.mod z.frag N).types; a.Realized I ((κ.mod z.frag N).terms.reduct i.hom))
    (lhs : Term z.frag c.ctx c.type) :
    let M := κ.mod z.frag N
    letI := M.types
    (B.I.obj (κ.sig z.frag)).Sat N (E.emit lhs (a.code.map i.hom)) ↔
      ∀ δ ρ, lhs.eval M.terms δ ρ = Demand.denote t.val I ((f.after i).read M.terms) δ ρ :=
  ((E.sat N lhs _).trans (ToHOL.equation_holds_iff _ _ _)).trans
    (forall_congr' fun δ => forall_congr' fun ρ => by rw [a.eval_after i _ h δ ρ])

variable {s : Surface.Target} {reg out : Registry} {fs : List Surface.File}

/-- A shallow export reads the same ordinary scheme as the outgoing
source valuation, even if its public spelling is an alias. -/
theorem Symbols.exported {d : Build s reg w fs} {path sig} (b : Symbols g d.world)
    (v : Shallow.Value d path sig) (seen : g.known v.key sig) :
    v.apply = (b.read (d.world.runtimeAt d.files.extension.types_eq)).plain sig ⟨v.key, seen⟩ := by
  have eq := Option.some.inj (v.found.symm.trans (b.found (Store.symbol ⟨v.key, seen⟩)))
  exact congrArg (d.world.runtimeAt d.files.extension.types_eq sig) (eq_of_heq (Sigma.mk.inj eq).2)

/-- The three actual compilations include the equations introduced by
ordinary definitions. Their goals, in the designated interpretations,
require exactly the propositions at their lexical origins. -/
theorem compiled_iff (d : Build s reg w fs) :
    Shallow.TargetsHold d ↔ ∀ p ∈ stated d.obligations, p.2 := by
  rw [Shallow.targets_iff, stated, List.forall_mem_map]
  rfl

/-- A proof in the independent source semantics suffices for all
three compilations. The history supplies a model, so the source proof
cannot be vacuous for lack of interpretations. -/
theorem Development.compiled {a : Selection} {q : Store} {D : TypeModel} {I : Basis D}
    {hd : w.types = D} {b : Symbols q z}
    (x : Language.Development a reg g out q) (d : Files a.target reg w x.order out z)
    (h : History I hd f b x.files d)
    (valid : ∀ Y ls, x.Models I (f.read (w.runtimeAt hd)) Y ls → ∀ p ∈ ls, p.2) :
    Shallow.TargetsHold (x.lower d) :=
  (compiled_iff _).mpr (valid _ _ h.models)

end Silmaril.Logic.Lem.Reconstruction.Language
