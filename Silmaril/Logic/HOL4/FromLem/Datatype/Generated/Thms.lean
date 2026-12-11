module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Generated.Defs
public import Silmaril.Logic.HOL4.TypeDefinition.Old.Thms
import Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Generated

public section

/-! # Model expansion for fresh constructor declarations -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Generated

open Lem
open Lem.Datatype (Header Group Sizes)

variable {H : Header} {G : Group H} {ν : Sizes H.lengths} {O : TypeOps} {B : Library O}
  {S : Signature O} {thy us old p} (g : Introduction G ν B thy us old p S)
  {T : Core.TypeModel}

theorem region_eq_slots (noLengths : H.lengths = 0) :
    region H B = {q | q ∈ slots ν B} :=
  Proofs.Logic.HOL4.FromLem.Datatype.Generated.region_eq_slots noLengths

namespace Introduction

include g in
/-- An admitted constructor was either free of a fixed directive or
explicitly renamed to exactly this local identity. -/
theorem local_route {r : Mapping.Route} (listed : r ∈ p.val) :
    S.lookup r.target = none ∧ r.target.thy = thy ∧
      ((r.origin = .generated ∧ Mapping.Requested thy us r.source none) ∨
      (r.origin = .renamed ∧ Mapping.Requested thy us r.source (some r))) :=
  ⟨(g.permitted.2.2 r listed).2,
    Proofs.Logic.HOL4.FromLem.Datatype.Generated.localCtor_spec (g.permitted.2.2 r listed).1⟩

/-- If the carriers are already in place, preserve the entire parent model. -/
theorem expands (M : Model S) (std : Standard B M.families) (h : G.Realizes T) :
    ∃ X : Model g.target, X.reduct g.inclusion = M ∧
      Agrees g.bindings.link (h.model.reduct (includeCtors G ν)) X :=
  Proofs.Logic.HOL4.FromLem.Datatype.Generated.expands g M std h

/-- Install all the recursive members simultaneously. For a length-free
group only the finite slots in the checked inventory may change. -/
theorem simultaneous (M : Model S) (std : @Standard O T B M.families) (sep : B.Separated) :
    ∃ X : Model g.target, M.AgreeOff (region H B) (X.reduct g.inclusion) ∧
      @Standard O (g.checked.install T) B X.families ∧
      Agrees g.bindings.link
        (@Lem.Core.Model.reduct (g.checked.install T) _ _ (includeCtors G ν) (g.checked.realizes T).model) X :=
  Proofs.Logic.HOL4.FromLem.Datatype.Generated.simultaneous g M std sep

/-- For a single length-free type, possibly polymorphic and recursive,
install its carrier as well. Every old term avoiding the reserved operator
retains its meaning by Model.AgreeOutside.denote. -/
theorem single (i : H.Index) (one : ∀ j, j = i) (noLengths : H.lengths = 0)
    (M : Model S) (std : @Standard O T B M.families) (sep : B.Separated) :
    ∃ X : Model g.target, M.AgreeOutside (B.name ⟨H.head i, ν⟩) (X.reduct g.inclusion) ∧
      @Standard O (g.checked.install T) B X.families ∧
      Agrees g.bindings.link
        (@Core.Model.reduct (g.checked.install T) _ _ (includeCtors G ν) (g.checked.realizes T).model) X :=
  Proofs.Logic.HOL4.FromLem.Datatype.Generated.single g i one noLengths M std sep

end Introduction
end Silmaril.Logic.HOL4.FromLem.Datatype.Generated
