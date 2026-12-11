module

public import Silmaril.Logic.Lem.Numeric.Class.Whole.Defs
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Bindings
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.Varying.Binding

public section
namespace Silmaril.Logic.Lem.Numeric.Class.Qualified.Proofs
open Source.Meaning.Varying (Incoming atModel payloads)
open Elaboration (World)
variable {w : World} {notes : List Note} {T : Core.TypeModel} (hd : w.types = Vector.types T)
variable {scope : Elaboration.Scope} {x : String} {rhs : Surface.Expr} (b : Body w notes scope x rhs)
    {raw : Surface.ExprNode} (outer : Source.Whole.Outer raw rhs.val)

include outer in
theorem source_varying :
    ∃ (a : Class.Whole.Inside scope b.sig raw rhs.val)
      (ys : Source.Whole.Trees w.frame scope.visible raw (Class.Whole.family w notes b.inhabited a)),
      ∀ M : Incoming w.frame, Projects b.sig.needs w M → (∀ ν ok, payloads w.frame M ν ok b.checked.term) →
        Class.Whole.value hd a ys M = b.sig.lower.scheme.denote (atModel (w := w.frame) hd M) b.term := by
  let _ := Vector.types T
  obtain ⟨u, _, hdr, src, exactTerm, close⟩ := Source.Whole.open_body_eq b.checked.lowers outer
  obtain ⟨a, ys, law⟩ := Source.Meaning.Varying.Proofs.operand (w := w.frame)
    (X := Form w notes scope.visible b.sig.needs) hd b.inhabited
    (fun M _ _ => Form.value (atModel (w := w.frame) hd M)) hdr exactTerm close
    (fun _ ok => reads_varying hd ok src)
  refine ⟨a, ys, fun M ops inputs => ?_⟩
  funext ν ok δ
  have eq := funext (law M ops ν ok (inputs ν ok) δ)
  have h := (congrArg (fun f => curry (s := b.sig.plain) ν δ [] _ b.sig.needs f (fun i => i.elim0)) eq).trans
    (curry_eval (s := b.sig.plain) ok _ δ b.sig.needs [] b.checked.term (fun i => i.elim0))
  exact congrArg (cast (congrArg HOL.Pointed.carrier (b.sig.lower.scheme.body.denote_erase ν δ))) h

end Silmaril.Logic.Lem.Numeric.Class.Qualified.Proofs
