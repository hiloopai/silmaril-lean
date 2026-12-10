module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Targets
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Ordered.Terms

/-! # Equations of the selected source rows and their target realizations -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered
open Core

/-- The residual list test selects the original constructor and tail. -/
theorem inspect_eval {I : TypeModel} {F : Fragment} {n d} {Γ : Ctx n d} {a r : Ty n}
    (data : Hom Data.fragment F) (lists : Hom Lists.fragment F) (M : Model F)
    (hd : M.reduct data = Data.model) (hl : M.reduct lists = Lists.model)
    (δ : TyEnv n) (ρ : Env δ Γ) (xs : List (Val δ a)) (z : Val δ r) (c : Val δ (branch a r)) :
    (inspect data lists a r).eval M δ ρ xs z c = List.casesOn xs z c :=
  Proofs.inspect_eval data lists M hd hl δ ρ xs z c

variable {I : TypeModel} {v : Elaboration.Frame} {s : Elaboration.Scope} {src : Source.Binding}
  {ps : List String} {a t : Ty ps.length} (k : Template v s src ps a t) (N : Model (v.frag.sum (decl t)))
  (hd : N.reduct (v.data.comp Hom.left) = Data.model) (hl : N.reduct (v.lists.comp Hom.left) = Lists.model)

include hd hl in
theorem Template.valid_iff (law : k.Laws (N.reduct Hom.left)) : k.arms.Valid N ↔ k.Equations N :=
  Proofs.valid_iff k N hd hl law

include hd hl in
/-- Translation of the original rows does not require a law for the
scoped operator. Only the decrease proof uses that law. -/
theorem Template.targets_iff : k.original.Targets v.lists N ↔ k.Equations N :=
  (k.original.targets_iff _ _ hl).trans (Proofs.original_iff k N hd hl)

include hd hl in
theorem Template.realize (law : k.Laws (N.reduct Hom.left)) (ok : k.arms.Valid N) :
    k.Equations N ∧ k.original.Targets v.lists N :=
  let eq := (k.valid_iff N hd hl law).mp ok
  ⟨eq, (k.targets_iff N hd hl).mpr eq⟩

/-- The closed body is the unique expansion satisfying the original
rows, at all type instances simultaneously. -/
theorem Template.solution_iff (u : Term v.frag Fin.elim0 t) (ok : k.arms.Implements v.data v.lists u)
    (M : Model v.frag) (data : M.reduct v.data = Data.model) (lists : M.reduct v.lists = Lists.model)
    (law : k.Laws M) (f : Model (decl t)) :
    k.Equations (M.sum f) ↔ f = (Elaboration.define (s := ⟨ps.length, t⟩) u).model M :=
  (k.valid_iff (M.sum f) data lists law).symm.trans (ok I M data lists f)

variable {w z : Elaboration.World}

def RealizedAt (w : Elaboration.World) (s : Elaboration.Scope) (bs : List Source.Binding)
    (after : Elaboration.Frame) : Prop :=
  ∃ (src : Source.Binding) (o : Plan w.frame s src) (u : Elaboration.Body w.frag o.sig.scheme),
    bs = [src] ∧ after = o.output u ∧ (∀ c ∈ o.code.premises, c.Lowered (w := w)) ∧
    Nonempty (Compiled o.code.arms) ∧ o.code.arms.Implements w.data w.lists u ∧
    letI := w.types
    let N := (w.extend (s.key (Source.name src)) o.sig.scheme u).runtime
    o.code.Equations N ∧ o.code.original.Targets w.lists N

/-- Use the implementation witness from the file theorem in any
admitted continuation, including at different type carriers. -/
theorem Plan.portable (o : Plan w.frame s src) (u : Elaboration.Body w.frag o.sig.scheme)
    (ok : o.code.arms.Implements w.data w.lists u) (P : Development.InstallPolicy)
    (C : Development.Contract w.frag)
    (tail : Elaboration.Extension (w.extend (s.key (Source.name src)) o.sig.scheme u) z)
    (A : (Development.Signature.mk z (Development.follow P tail (C.define (Elaboration.define u)))).Model)
    (data : @Model.reduct A.val.types _ _ z.data A.val.terms = @Data.model A.val.types)
    (lists : @Model.reduct A.val.types _ _ z.lists A.val.terms = @Lists.model A.val.types)
    (law : letI := A.val.types; o.code.Laws ((A.val.terms.reduct tail.hom).reduct Hom.left)) :
    z.lookup (s.key (Source.name src)) = some ⟨o.sig.scheme, tail.hom _ (.inr .fresh)⟩ ∧
    letI := A.val.types
    o.code.Equations (A.val.terms.reduct tail.hom) ∧ o.code.original.Targets w.lists (A.val.terms.reduct tail.hom) := by
  let _ := A.val.types
  obtain ⟨lookup, d, l, valid, _⟩ := o.code.arms.portable u ok P C tail A data lists
  exact ⟨lookup, o.code.realize _ d l law valid⟩

end Silmaril.Logic.Lem.Recursion.Spine.Ordered
