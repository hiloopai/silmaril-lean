module

public import Silmaril.Logic.Lem.Numeric.Class.Whole.Defs
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Bindings
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.Varying.Binding

public section
namespace Silmaril.Logic.Lem.Numeric.Class.Qualified.Proofs
open Source (Signature Locals ctx)
open Source.Meaning.Varying (Incoming atModel Reads payloads)
open Core (TypeModel TyEnv)
open Elaboration (World Namespace)
variable {s : Signature} {w : World} {notes : List Note} {ns : Namespace} {ds : List (Need s)}
  {ν : Assignment s.params.sizes.length} {T : TypeModel} (hd : w.types = Vector.types T)
  (ok : Satisfies s.scheme.ranges ν) {ls : Locals s} {a k : s.params.Ty} {e : Surface.ExprNode}
  {t : Expr w.frag s.scheme.ranges (ctx ls) a}

theorem reads_varying (h : Source.LowersIn (resolution w notes ns ds) ls e t k) :
    Reads (w := w.frame) hd ns ok (fun _ => True)
      (fun M => Form.value (ns := ns) (notes := notes) (ds := ds) (ok := ok) (atModel (w := w.frame) hd M))
      ls e t := by
  apply Source.Meaning.Varying.read_using (w := w.frame) (gs := resolution w notes ns ds)
    (fun _ _ _ valid => valid.1.reference) (fun _ _ _ _ _ valid => valid) _ h
  intro xs p a t free valid
  cases valid with
  | mk u args =>
    let tag := Form.ref (ds := ds) (ok := ok) u (args ν ok) free
    exact ⟨.form (.inr (.inr (.inr (.inr tag)))) (fun i => i.elim0),
      fun M _ _ δ ρ => (u.correct ν ok (args ν ok) (atModel (w := w.frame) hd M) δ ρ).symm⟩

private theorem curry_eval (M : @Core.Model (Vector.types T) w.frag) (δ : TyEnv s.params.types.length)
    (ds : List (Need s)) (ls : Locals s) (u : Expr w.frag s.scheme.ranges (ctx (locals ls ds)) a)
    (ρ : @Core.Env _ _ (Vector.types T) δ (ctx ls ν)) :
    curry ν δ ls a ds (fun xs => u.eval M ν ok δ xs) ρ = (abstract ls a ds u).eval M ν ok δ ρ := by
  let _ := Vector.types T
  induction ds generalizing ls with
  | nil => rfl
  | cons b ds ih => funext x; exact ih (b.slot :: ls) u (ρ.push x)

variable {scope : Elaboration.Scope} {x : String} {rhs : Surface.Expr} (b : Body w notes scope x rhs)
    {raw : Surface.ExprNode} (outer : Source.Whole.Outer raw rhs.val)

include outer in
theorem source_varying :
    ∃ (a : Class.Whole.Inside scope b.sig raw rhs.val)
      (ys : Source.Whole.Trees w.frame scope.visible raw (Class.Whole.family w notes b.inhabited a)),
      ∀ M : Incoming w.frame, (∀ ν ok, payloads w.frame M ν ok b.checked.term) →
        Class.Whole.value hd a ys M = b.sig.lower.scheme.denote (atModel (w := w.frame) hd M) b.term := by
  let _ := Vector.types T
  obtain ⟨u, _, hdr, src, exactTerm, close⟩ := Source.Whole.open_body_eq b.checked.lowers outer
  obtain ⟨a, ys, law⟩ := Source.Meaning.Varying.Proofs.operand (w := w.frame)
    (X := Form w notes scope.visible b.sig.needs) hd b.inhabited
    (fun M _ _ => Form.value (atModel (w := w.frame) hd M)) hdr exactTerm close
    (fun _ ok => reads_varying hd ok src)
  refine ⟨a, ys, fun M inputs => ?_⟩
  funext ν ok δ
  have eq := funext (law M trivial ν ok (inputs ν ok) δ)
  have h := (congrArg (fun f => curry (s := b.sig.plain) ν δ [] _ b.sig.needs f (fun i => i.elim0)) eq).trans
    (curry_eval (s := b.sig.plain) ok _ δ b.sig.needs [] b.checked.term (fun i => i.elim0))
  exact congrArg (cast (congrArg HOL.Pointed.carrier (b.sig.lower.scheme.body.denote_erase ν δ))) h

end Silmaril.Logic.Lem.Numeric.Class.Qualified.Proofs
