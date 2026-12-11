module

public import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Import
public import Silmaril.Logic.Lem.Classes.Adapter.Thms
public import Silmaril.Logic.Lem.Elaboration.Defs
import Silmaril.Proofs.Logic.Lem.Numeric.Constrained.Eval
import Silmaril.Proofs.Logic.Lem.Numeric.Constrained.Link

/-! # Meaning of qualified numeric definitions and their calls -/

public section
namespace Silmaril.Logic.Lem.Numeric.Adapter.Constrained
open Core (TypeModel TyEnv Env Val)
open Elaboration (World Namespace Extension)
variable {T : TypeModel} {w : World} {ns : Namespace} {i : Site w} {s : Source.Signature}

/-- Numeric admission depends on precisely the written ranges. Class
obligations are retained in the resulting scheme. -/
theorem Signature.specializes {q : Signature} {lookup src} (h : q.Specifies ns lookup src)
    (env : String → Nat) :
    let ν := fun i => env (q.plain.params.sizes.get i)
    q.lower.scheme.specialize? ν = some (q.instanceAt ν).lower ↔
      ∀ r ∈ (src.quant.getD ⟨[], [], []⟩).ranges, Source.rangeHolds env r := by
  have hr := h.1.2.2.2.2.1.holds_iff env
  cases src with | mk quant _ => cases quant <;>
    simpa [Scheme.specialize?_iff, ← q.erase_lower, Signature.lower, Classes.Source.withoutClasses] using hr

/-- The class rule fixes the meaning of each specialized occurrence,
even under user lambda and let binders. -/
theorem AtUse.denotes {b : Scope w} {ps : Needs s} {ls : Source.Locals s} {u ν ok t}
    (h : AtUse b ps ls u ν ok t) (enabled : w.rules.isSome) :
    letI := w.types
    let ref := u.atSize ν ok
    ∀ (δ : TyEnv s.params.types.length) (ρ : Env δ (Source.ctx ls ν)) v,
      Classes.Denotes w.runtime b.entries δ ((bindings ps ls ν).values ρ)
        (ref.val.term ref.property) ρ v ↔ v = t.eval w.runtime δ ρ :=
  fun _ ρ v => h.eval_iff (w.dataLaw enabled) ρ v

/-- Ordinary calls and typed imports use the same ordered factory
semantics at the selected instance. -/
theorem Applies.denotes {p ps ls} {c : Callee i ns p} {u : Instance c ps.length}
    {Γ : Core.Ctx ps.length ls.length} {t : Core.Term w.frag Γ u.ref.type}
    (h : Applies (ps := ps) (ls := ls) u t) :
    letI := w.types
    ∃ rs, Classes.Adapter.Installed w (i.inventory ns).context.factories rs ∧
      ∀ (δ : TyEnv ps.length) (ρ : Env δ Γ) v,
        Classes.Denotes w.runtime rs δ ((Classes.Adapter.dictionaries ls Γ).values ρ)
          (.global u.ref) ρ v ↔ v = t.eval w.runtime δ ρ := by
  obtain ⟨_, _, rs, hr, ht⟩ := h
  exact ⟨rs, hr, fun _ ρ v => ht.eval_iff (w.dataLaw (by simp [i.enabled])) ρ v⟩

/-- Original grouped factories, including their prerequisites, uniquely
determine every dictionary supplied to the admitted family symbol. -/
theorem Selection.denotes {p} {ps ls : List String} {c : Callee i ns p} {u : Instance c ps.length}
    {Γ : Core.Ctx ps.length ls.length} {keys : Elaboration.Shape.Locals Γ} {xs}
    (h : Selection (ps := ps) (ls := ls) u keys xs) (δ : TyEnv ps.length) (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    let q := Classes.Symbol.signature u.ref.sym
    ∃ ds : Env δ (q.domains u.ref.args),
      (∀ j v, Classes.Adapter.ValueAt w.runtime δ ρ (Classes.Adapter.dictionaries ls Γ).env h.entries
        (q.goals u.ref.args j) (h.keys.inst.args (q.needs.get j).param) v ↔ v = ds j) ∧
      h.term.eval w.runtime δ ρ = Classes.Symbol.meaning w.runtime δ u.ref.sym u.ref.args ds := by
  let _ := w.types
  exact ⟨fun j => (h.dicts j).eval w.runtime δ ρ, fun j v => (h.chosen j).eval_iff _ _ _ v,
    Classes.Symbol.eval_lower (w.dataLaw (by simp [i.enabled])) _ _ _ ρ⟩

variable {scope : Elaboration.Scope} {x : String} {rhs : Surface.Expr} {v z : World}

/-- Later files preserve previously installed meanings. New uses can
select different factories. -/
theorem Defines.later (e : Extension v z) (h : Defines T i scope x rhs v.frame) :
    Defines T i scope x rhs z.frame := by
  obtain ⟨nc, fresh, unused, b, hw, hv, m, found⟩ := h
  exact ⟨nc, fresh, unused, b, hw, e.types_eq.trans hv, e.includes hv m, e.family found⟩

/-- Dictionary abstraction and lexical supply are inverse at evaluation,
also in a nonempty context. -/
theorem eval_abstract {F} (M : @Core.Model (Vector.types T) F) (ν : Assignment s.params.sizes.length)
    (ok : Satisfies s.scheme.ranges ν) (δ : TyEnv s.params.types.length)
    (ls : Source.Locals s) (ρ : @Env _ _ (Vector.types T) δ (Source.ctx ls ν))
    (a : s.params.Ty) (ps : Needs s) (body : Expr F s.scheme.ranges (Source.ctx (locals ls ps)) a)
    (ds : @Arguments (Vector.types T) _ δ ps) :
    letI := Vector.types T
    Core.Curried.uncurry δ (fun i => (ps.get i).goal.dict) (a.erase ν)
      (erase_arrows ps a ν ▸ (abstract ls a ps body).eval M ν ok δ ρ) ds =
      body.eval M ν ok δ (supply ν δ ls ρ ps ds) :=
  Proofs.eval_abstract M ν ok δ ls ρ a ps body ds

/-- Uncurry the actual installed symbol on arbitrary dictionaries.
The right hand side uses direct vector positions on the checked source
body, with the declared dictionaries bound in order. -/
theorem Body.eval {b : Body i scope x rhs} {hd : w.types = Vector.types T} {hv : v.types = Vector.types T}
    (m : Realization (w.runtimeAt hd) b.sig.lower.scheme b.term (v.runtimeAt hv))
    (ν : Assignment b.sig.plain.params.sizes.length) (ok : Satisfies b.sig.plain.scheme.ranges ν)
    (δ : TyEnv b.sig.plain.params.types.length) (ds : @Arguments (Vector.types T) _ δ b.sig.needs) :
    letI := Vector.types T
    let q := b.sig.instanceAt ν
    Core.Curried.uncurry δ (q.domains Core.Ty.param) q.plain.body
      (v.runtimeAt hv _ (symbol b.sig m.hom ν ok) δ) ds =
        b.checked.term.eval (w.runtimeAt hd) ν ok δ (supply ν δ [] (fun j => j.elim0) b.sig.needs ds) :=
  Proofs.eval_body m ν ok δ ds

open Elaboration (Job InSources bindingRhs)

/-- For a larger linker that attributes a family binding to either
numeric rule, the source prefix determines which rule could justify it. -/
theorem binding_of_classes {t : Surface.Target} {a z : Elaboration.Frame}
    {p : Elaboration.Publication} {ts b x rhs ns ty}
    (h : Adapter.Declaration t T a scope (.value (.plain ts b)) p z ∨
      Declaration t T a scope (.value (.plain ts b)) p z)
    (hb : bindingRhs b = some (x, rhs)) (hs : scope.familySpecs.lookup x.val = some (ns, ty))
    (nonempty : Classes.Source.predicates ty ≠ []) :
    ∃ (w : World) (i : Site w), Defines T i scope x.val rhs z :=
  Proofs.binding_inv h hb hs nonempty

variable {t : Surface.Target} {fs : List Surface.File}
    (dev : Elaboration.DevelopmentWith (combined t T) (Vector.types T) fs)

/-- With the three-component policy, a class-qualified family specification
has both kinds of source obligation and survives at its exact lowered profile. -/
theorem linked_spec {k ns ty} (h : dev.familySpec k = some (ns, ty)) (nonempty : Classes.Source.predicates ty ≠ []) :
    ∃ (w : World) (i : Site w) (q : Signature) (f : Family dev.world.frag),
      q.Specifies ns (i.lookup ns) ty ∧ dev.world.familyAt k = some f ∧ q.lower.profile = f.profile :=
  Proofs.linked_spec dev h nonempty

/-- Recover the body and its realization from an actual installation job.
The ordinary class and numeric rules cannot account for this shape. -/
theorem linked_definition {s : Elaboration.Scope} {p : Elaboration.Publication} {sp ts b x rhs ns ty}
    (job : Job.install s ⟨sp, .value (.plain ts b)⟩ p ∈ dev.files.jobs)
    (family : p.families ≠ []) (hb : bindingRhs b = some (x, rhs))
    (hs : s.familySpecs.lookup x.val = some (ns, ty)) (nonempty : Classes.Source.predicates ty ≠ []) :
    InSources fs s.path (.value (.plain ts b)) ∧
      ∃ (w : World) (i : Site w), Defines T i s x.val rhs dev.world.frame :=
  Proofs.linked_definition dev job family hb hs nonempty

end Silmaril.Logic.Lem.Numeric.Adapter.Constrained
