module

public import Silmaril.Logic.Lem.Numeric.Class.Qualified.Meaning
public import Silmaril.Logic.Lem.Numeric.Shallow.Targets
import Silmaril.Proofs.Logic.Lem.Numeric.Class.Qualified

/-! # Checked length-class elaboration and the installed all-size meaning -/

public section
namespace Silmaril.Logic.Lem.Numeric.Class.Qualified
open Source (Signature Locals ctx)
open Source.Meaning (values Reads)
open Core (TypeModel TyEnv)
open Elaboration (World Namespace)
variable {s : Signature} {w : World} {notes : List Note} {ns : Namespace} {ds : List (Need s)}
  {ν : Assignment s.params.sizes.length} {T : TypeModel} (hd : w.types = Vector.types T)
  (ok : Satisfies s.scheme.ranges ν) {ls : Locals s} {a k : s.params.Ty} {e : Surface.ExprNode}
  {v : Expr w.frag s.scheme.ranges (ctx ls) a}

/-- Reclose the ordered dictionary binders at any admitted assignment. -/
theorem curry_eq (δ : TyEnv s.params.types.length) (ds : List (Need s)) (ls : Locals s)
    (u : Expr w.frag s.scheme.ranges (ctx (locals ls ds)) a) (ρ : @Core.Env _ _ (Vector.types T) δ (ctx ls ν)) :
    curry ν δ ls a ds (fun xs => u.eval (w.runtimeAt hd) ν ok δ xs) ρ =
      (abstract ls a ds u).eval (w.runtimeAt hd) ν ok δ ρ :=
  Proofs.curry_eq hd ok δ ds ls u ρ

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
