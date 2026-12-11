module

public import Silmaril.Logic.Lem.Numeric.Class.Qualified.Meaning
public import Silmaril.Logic.Lem.Numeric.Shallow.Targets
import Silmaril.Proofs.Logic.Lem.Numeric.Class.Qualified

/-! # Checked length-class elaboration and the installed all-size meaning -/

public section
namespace Silmaril.Logic.Lem.Numeric.Class.Qualified
open Source (Signature Locals ctx)
open Source.Meaning (values Reads)
open Source.Meaning.Varying (atModel)
open Core (TypeModel TyEnv)
open Elaboration (World Namespace)
variable {s : Signature} {w : World} {notes : List Note} {ns : Namespace} {ds : List (Need s)}
  {ν : Assignment s.params.sizes.length} {T : TypeModel} (hd : w.types = Vector.types T)
  (ok : Satisfies s.scheme.ranges ν) {ls : Locals s} {a k : s.params.Ty} {e : Surface.ExprNode}
  {v : Expr w.frag s.scheme.ranges (ctx ls) a}

/-- A bound type dictionary occupies its declared position counting
from outside the user binders, even among length dictionaries. -/
theorem ordinary_binding {p : Classes.Requirement s.params.types.length} {u}
    (h : Adapter.Constrained.bindings (Need.slots ds) ls ν p = some u) :
    ∃ i : Fin ds.length, ds.get i = .ordinary p ∧ ds.length ≤ ls.length ∧
      u.val.val + i.val + 1 = ls.length ∧ ls.get u.val = (ds.get i).slot :=
  Proofs.ordinary_binding h

theorem arguments_installed {p : Surface.Path} (u : Head w notes ns p s) (ν : Assignment s.params.sizes.length)
    (args : Arguments [] ls u ν) (i : u.Index) : Use.InstalledInput u ν (u.need i) :=
  Proofs.arguments_installed u ν args i

/-- Instantiation preserves the order, class identity, argument and
dictionary type of every written predicate. The caller may rename or
permute binders via the type and size substitutions. -/
theorem Constraints.ordered {m l g src} (h : Constraints g s src ds)
    (τ : Fin s.params.types.length → Ty m l) (σ : Fin s.params.sizes.length → Core.NumExpr l) (ν : Assignment l)
    {A : String → Core.Ty m} {N : String → Nat}
    (types : ∀ i, A (s.params.types.get i) = (τ i).erase ν)
    (sizes : ∀ i, N (s.params.sizes.get i) = (σ i).eval ν) :
    src.map (g.input A N) = ds.map (fun r => some (inputType τ σ ν r)) :=
  Proofs.ordered h τ σ ν types sizes

/-- Erasing length predicates preserves exactly the ordinary source
class judgment, including the original order of type parameters. -/
theorem Constraints.types {g src} (h : Constraints g s src ds) :
    Classes.Source.Constraints g.types s.params.types (src.filter (fun z => z.2 matches .ty _))
      ((Need.slots ds).order.filterMap id) := by
  induction h with
  | nil => exact .nil
  | cons _ _ _ _ ih => exact ih
  | ordinary find _ param _ ih => exact .cons find param ih

theorem Constraints.hasTypes {g src} (h : Constraints g s src ds) :
    (Need.slots ds).order.any Option.isSome = src.any (fun z => z.2 matches .ty _) := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => exact ih
  | ordinary => rfl

/-- No projection assumption on any model for length-only signatures. -/
theorem Projects.of_lengths {g src w M} (h : Constraints g s src ds)
    (only : src.any (fun z => z.2 matches .ty _) = false) : Projects ds w M := by
  intro typed; rw [h.hasTypes, only] at typed; contradiction

/-- Reclose the ordered dictionary binders in any model. -/
theorem curry_eval (M : @Core.Model (Vector.types T) w.frag) (δ : TyEnv s.params.types.length)
    (ds : List (Need s)) (ls : Locals s) (u : Expr w.frag s.scheme.ranges (ctx (locals ls ds)) a)
    (ρ : @Core.Env _ _ (Vector.types T) δ (ctx ls ν)) :
    curry ν δ ls a ds (fun xs => u.eval M ν ok δ xs) ρ = (abstract ls a ds u).eval M ν ok δ ρ :=
  Proofs.curry_eval ok M δ ds ls u ρ

/-- Reclose the ordered dictionary binders at any admitted assignment. -/
theorem curry_eq (δ : TyEnv s.params.types.length) (ds : List (Need s)) (ls : Locals s)
    (u : Expr w.frag s.scheme.ranges (ctx (locals ls ds)) a) (ρ : @Core.Env _ _ (Vector.types T) δ (ctx ls ν)) :
    curry ν δ ls a ds (fun xs => u.eval (w.runtimeAt hd) ν ok δ xs) ρ =
      (abstract ls a ds u).eval (w.runtimeAt hd) ν ok δ ρ :=
  curry_eval ok (w.runtimeAt hd) δ ds ls u ρ

/-- One source tree for all incoming tables satisfying the projection
and numeral laws. Every admitted width has its own specialized scope. -/
theorem reads_varying (h : Source.LowersIn (resolution w notes ns ds) ls e v k) :
    Source.Meaning.Varying.Reads (w := w.frame) hd ns ok (Projects ds w)
      (fun M => Form.value (ns := ns) (notes := notes) (ds := ds) (ok := ok) (atModel (w := w.frame) hd M))
      ls e v :=
  Proofs.reads_varying hd ok h

/-- Open expressions, including the original tree below source binders. -/
theorem reads (h : Source.LowersIn (resolution w notes ns ds) ls e v k) :
    Reads w.lookup ns (w.runtimeAt hd) ok (values (w := w.frame) (ns := ns) hd ok
      (Form.value (ns := ns) (notes := notes) (ds := ds) (ok := ok) (w.runtimeAt hd))) ls e v :=
  Proofs.reads hd ok h

variable {scope : Elaboration.Scope} {x : String} {rhs : Surface.Expr}

/-- One written RHS, with intrinsic typing at all admissible assignments.
Equality includes every ordinary type environment and dictionary argument. -/
theorem source (b : Body w notes scope x rhs) :
    ∃ t : RHS w notes scope.visible b.sig, t.source = rhs ∧ ∀ ν ok δ,
      denote hd t ν ok δ = b.term.eval (w.runtimeAt hd) ν ok δ (fun i => i.elim0) :=
  Proofs.source hd b

noncomputable def shallow {q : Qualified} (u : RHS w notes ns q) : q.lower.scheme.Values (Vector.types T) :=
  letI := Vector.types T
  fun ν ok δ => cast (congrArg HOL.Pointed.carrier (q.lower.scheme.body.denote_erase ν δ)) (denote hd u ν ok δ)

theorem native (b : Body w notes scope x rhs) :
    ∃ u : RHS w notes scope.visible b.sig, u.source = rhs ∧
      b.sig.lower.scheme.denote (w.runtimeAt hd) b.term = shallow hd u := by
  obtain ⟨u, eq, law⟩ := source hd b
  let _ := Vector.types T; refine ⟨u, eq, ?_⟩; funext ν ok δ
  exact congrArg (cast (congrArg HOL.Pointed.carrier (b.sig.lower.scheme.body.denote_erase ν δ))) (law ν ok δ).symm

/-- The binding rule supplies this realization. Specialization and
subsequent model-preserving imports act on the entire function. -/
theorem installed {G} {M : @Core.Model (Vector.types T) G} (b : Body w notes scope x rhs)
    (i : Adapter.Realization (w.runtimeAt hd) b.sig.lower.scheme b.term M) :
    ∃ u : RHS w notes scope.visible b.sig, u.source = rhs ∧ i.family.denote M = shallow hd u := by
  obtain ⟨u, eq, law⟩ := native hd b
  exact ⟨u, eq, i.denote.trans law⟩

/-- Both induced target interpretations agree with the same original
source at all widths, type environments and dictionary values. -/
theorem targets (b : Body w notes scope x rhs)
    (D : @Pattern.Includes (Vector.types T) _ _ (w.runtimeAt hd) (@Core.Data.model (Vector.types T)))
    (V : @Pattern.Includes (Vector.types T) _ _ (w.runtimeAt hd) (Vector.model T)) :
    letI := Vector.types T
    let sc := b.sig.lower.scheme
    let batch := sc.definitions D.hom V.hom b.term
    ∃ u : RHS w notes scope.visible b.sig, u.source = rhs ∧
      (∀ v stem, sc.hol4Values v stem batch (w.runtimeAt hd) = shallow hd u) ∧
      sc.isabelleValues batch (w.runtimeAt hd) = shallow hd u := by
  obtain ⟨u, eq, law⟩ := native hd b
  exact ⟨u, eq, fun v k => (Scheme.hol4_compile _ D V _ v k).trans law,
    (Scheme.isabelle_compile _ D V _).trans law⟩

end Silmaril.Logic.Lem.Numeric.Class.Qualified
