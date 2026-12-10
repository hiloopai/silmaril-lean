module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Targets
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Ordered.Terms

/-! # Equations of the selected source rows and their target realizations -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered
open Core

variable {I : TypeModel} {v : Elaboration.Frame} {s : Elaboration.Scope} {src : Source.Binding}
  {ps : List String} {a t : Ty ps.length} (k : Template v s src ps a t) (N : Model (v.frag.sum (decl t)))
  (hd : N.reduct (v.data.comp Hom.left) = Data.model) (hl : N.reduct (v.lists.comp Hom.left) = Lists.model)

include hd hl in
theorem Template.valid_iff : k.arms.Valid N ↔ k.Equations N :=
  Proofs.valid_iff k N hd hl

include hd hl in
theorem Template.targets_iff : k.arms.Targets v.lists N ↔ k.Equations N :=
  (k.arms.targets_iff _ _ hl).trans (k.valid_iff N hd hl)

variable {w z : Elaboration.World}

def RealizedAt (w : Elaboration.World) (s : Elaboration.Scope) (bs : List Source.Binding)
    (after : Elaboration.Frame) : Prop :=
  ∃ (src : Source.Binding) (o : Plan w.frame s src) (u : Elaboration.Body w.frag o.sig.scheme),
    bs = [src] ∧ after = o.output u ∧ (∀ c ∈ o.code.premises, c.Lowered (w := w)) ∧
    Nonempty (Compiled o.code.arms) ∧ o.code.arms.Implements w.data w.lists u ∧
    letI := w.types
    let N := (w.extend (s.key (Source.name src)) o.sig.scheme u).runtime
    o.code.Equations N ∧ o.code.arms.Targets w.lists N

/-- Use the implementation witness from the file theorem in any
admitted continuation, including at different type carriers. -/
theorem Plan.portable (o : Plan w.frame s src) (u : Elaboration.Body w.frag o.sig.scheme)
    (ok : o.code.arms.Implements w.data w.lists u) (P : Development.InstallPolicy)
    (C : Development.Contract w.frag)
    (tail : Elaboration.Extension (w.extend (s.key (Source.name src)) o.sig.scheme u) z)
    (A : (Development.Signature.mk z (Development.follow P tail (C.define (Elaboration.define u)))).Model)
    (data : @Model.reduct A.val.types _ _ z.data A.val.terms = @Data.model A.val.types)
    (lists : @Model.reduct A.val.types _ _ z.lists A.val.terms = @Lists.model A.val.types) :
    z.lookup (s.key (Source.name src)) = some ⟨o.sig.scheme, tail.hom _ (.inr .fresh)⟩ ∧
    letI := A.val.types
    o.code.Equations (A.val.terms.reduct tail.hom) ∧ o.code.arms.Targets w.lists (A.val.terms.reduct tail.hom) := by
  let _ := A.val.types
  obtain ⟨lookup, d, l, valid, targets⟩ := o.code.arms.portable u ok P C tail A data lists
  exact ⟨lookup, (o.code.valid_iff _ d l).mp valid, targets⟩

end Silmaril.Logic.Lem.Recursion.Spine.Ordered
