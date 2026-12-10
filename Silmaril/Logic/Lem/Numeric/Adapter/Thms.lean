module

public import Silmaril.Logic.Lem.Numeric.Adapter.Defs
public import Silmaril.Logic.Lem.Elaboration.Defs
import Silmaril.Proofs.Logic.Lem.Numeric.Adapter

/-! # Observations of linked numeric symbols -/

public section
namespace Silmaril.Logic.Lem.Numeric.Adapter

open Elaboration (Frame Key Namespace components)
open Core (Ctx Term TyEnv Env)

variable {w : Frame}
    {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {e : Surface.ExprNode} {a : Core.Ty ps.length} {t : Term w.frag Γ a}

/-- The same assignment and ordinary arguments work in every environment.
Heterogeneous equality accounts for Core's carrier transport at instantiation. -/
theorem Call.denotes (h : Call w ns ps ls Γ e t) :
    letI := w.types
    ∃ p x f, e = .ident p ∧ ls.finIdxOf? p.root.val = none ∧
      ns.Resolves (components p) x ∧ w.familyAt x = some f ∧
      ∃ (ν : Assignment f.lengths) (ok : Satisfies f.scheme.ranges ν) (τ : Fin f.arity → Core.Ty ps.length),
        a = (f.scheme.body.erase ν).subst τ ∧
        ∀ (δ : TyEnv ps.length) (ρ : Env δ Γ),
          HEq (t.eval w.runtime δ ρ) (w.runtime _ (f.symbol ν ok) (fun i => (τ i).denote δ)) := by
  cases h with
  | instanceOf ν ok τ free resolved found =>
    exact ⟨_, _, _, rfl, free, resolved, found, ν, ok, τ, rfl, fun _ _ => cast_heq _ _⟩

/-- Use a client's interpretation of a particular canonical family, possibly
on the retained carriers of a preceding world. -/
theorem Imported.atKey {v : Elaboration.World} {path : Surface.Path} {sizes : List Nat}
    {args : List (Core.Ty 0)} {a : Core.Ty 0} {D : Core.TypeModel} {k : Key} {f : Family v.frag}
    (u : Imported v ns path sizes args a) (hd : v.types = D)
    (key : ns.Resolves (components path) k) (found : v.familyAt k = some f) :
    InstanceValue (v.runtimeAt hd) f sizes args u.term :=
  Proofs.atKey u hd key found

/-- A later file extension keeps the original lexical derivation and its
entire family of meanings, irrespective of subsequent visible shadowing. -/
theorem Defines.later {T : Core.TypeModel} {s : Elaboration.Scope} {x : String} {rhs : Surface.Expr}
    {v u : Elaboration.World} (e : Elaboration.Extension v u) (h : Defines T w s x rhs v.frame) :
    Defines T w s x rhs u.frame := Proofs.later e h

/-- The imported value agrees with the original symbolic body at the exact
client arguments. Use `Defines.later` first for an import after further files. -/
theorem Defines.eval_import {T : Core.TypeModel} {v : Elaboration.World} {s : Elaboration.Scope}
    {x : String} {rhs : Surface.Expr} {path : Surface.Path} {sizes : List Nat}
    {args : List (Core.Ty 0)} {a : Core.Ty 0}
    (h : Defines T w s x rhs v.frame) (key : ns.Resolves (components path) (s.key x))
    (u : Imported v ns path sizes args a) :
    ∃ (b : Body w s.visible rhs (s.familySpecs.lookup x)) (hd : w.types = Vector.types T)
      (hv : v.types = Vector.types T) (hs : b.sig.params.sizes.length = sizes.length)
      (ht : b.sig.params.types.length = args.length),
      letI := Vector.types T
      let ν := fun i => sizes.get (Fin.cast hs i)
      let τ := fun i => args.get (Fin.cast ht i)
      agreesWithSpec s x b.sig ∧ ∃ ok : Satisfies b.sig.scheme.ranges ν,
        a = (b.sig.scheme.body.erase ν).subst τ ∧
        HEq (u.term.value (v.runtimeAt hv) Fin.elim0)
          (b.checked.term.eval (w.runtimeAt hd) ν ok (fun i => (τ i).denote Fin.elim0) (fun i => i.elim0)) :=
  Proofs.eval_import h key u

open Elaboration

variable {T : Core.TypeModel} {t : Surface.Target} {fs : List Surface.File}
    (dev : DevelopmentWith (rules t T) (Vector.types T) fs)
    {s : Scope} {sp : Surface.Span} {p : Publication}

/-- Under the numeric policy an installed plain binding comes from an
active input and realizes its checked symbolic body in the final world. -/
theorem linked_definition {ts b}
    (h : Job.install s ⟨sp, .value (.plain ts b)⟩ p ∈ dev.files.jobs) :
    InSources fs s.path (.value (.plain ts b)) ∧ selected t ts = true ∧
      ∃ x rhs, bindingRhs b = some (x, rhs) ∧ p = {families := [x.val]} ∧
        ∃ w, Defines T w s x.val rhs dev.world.frame :=
  Proofs.linked_definition dev h

/-- The exported signature comes from its frozen lexical environment.
The final family retains both arities, all ranges and the entire type. -/
theorem linked_spec {k ns ty} (h : dev.familySpec k = some (ns, ty)) :
    ∃ (sig : Source.Signature) (f : Family dev.world.frag), Source.SpecifiesIn ns ty sig ∧
      dev.world.familyAt k = some f ∧ sig.profile = f.profile :=
  Proofs.linked_spec dev h

end Silmaril.Logic.Lem.Numeric.Adapter
