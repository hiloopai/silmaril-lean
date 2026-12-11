module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Thms
import Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Linked

public section

/-! # Agreement with the designated runtime of the Lem file linker -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype

open Lem
open Lem.Datatype (Group Header)
open Lem.Datatype.Adapter (anchor Exposes)

variable {H : Header} {G : Group H} {O : TypeOps} {B : Library O} {S : Signature O} {p : Mapping.Plan}
  {w v : Elaboration.World} {i : H.Index} {c : G.Tag i} {x : String}

/-- The linker's declaration certificate provides the curried primitive at
the ordinary numeric anchor. Preserve its canonical key and discharge a
named-translation obligation even after further files have been linked. -/
theorem linked (e : Elaboration.Extension w v) {h : G.Realizes w.types}
    (src : Exposes w.frame h i c x) (b : Bindings G anchor p B S) (name : (b i c).route.source = H.modulePath ++ [x])
    (N : Model S) {n : Nat} (σ : Fin n → Ty O 0) (args : Fin H.params → Core.Ty n)
    (ok : letI := w.types
      AgreesAt b.link (h.model.reduct (includeCtors G anchor)) N σ ⟨_, .mk i c, args⟩) :
    letI := w.types
    ∃ a : Mapping.Visible p v B S (ctorScheme G anchor i c), a.route = (b i c).route ∧
      AgreesAt (Mapping.link p v B S) ((v.runtimeAt e.types_eq).reduct (Mapping.forget p v B S)) N σ
        ⟨_, a, args⟩ :=
  Proofs.Logic.HOL4.FromLem.Datatype.linked e src b name N σ args ok

/-- Apply the result to an annotation produced by any successful lookup. -/
theorem linked_at (e : Elaboration.Extension w v) {h : G.Realizes w.types}
    (src : Exposes w.frame h i c x) (b : Bindings G anchor p B S) (name : (b i c).route.source = H.modulePath ++ [x])
    (N : Model S) {n : Nat} (σ : Fin n → Ty O 0) (args : Fin H.params → Core.Ty n)
    (ok : letI := w.types
      AgreesAt b.link (h.model.reduct (includeCtors G anchor)) N σ ⟨_, .mk i c, args⟩)
    (a : Mapping.Visible p v B S (ctorScheme G anchor i c)) (key : a.route.target = (b i c).route.target) :
    letI := w.types
    AgreesAt (Mapping.link p v B S) ((v.runtimeAt e.types_eq).reduct (Mapping.forget p v B S)) N σ ⟨_, a, args⟩ := by
  obtain ⟨t, eq, good⟩ := linked e src b name N σ args ok
  have same : (⟨_, a⟩ : Σ s, (Mapping.fragment p v B S).Const s) = ⟨_, t⟩ :=
    Mapping.link_injective p v B S (key.trans (congrArg Mapping.Route.target eq.symm))
  cases same; exact good

/-- Size-specialized uses live in the family's basis, even when they
have no separate ordinary-world lookup entry. -/
theorem family_after {T : Core.TypeModel} (e : Elaboration.Extension w v) (hd : w.types = T)
    {h : G.Realizes T} (inc : Pattern.Includes (w.runtimeAt hd) h.model)
    {ν : Lem.Datatype.Sizes H.lengths} (b : Bindings G ν p B S)
    (N : Model S) (σ : Fin H.params → Ty O 0) (ok : Implements b h N σ)
    (valid : Numeric.Satisfies (G.ctorScheme i c).ranges ν) :
    HEq (N.value (b i c).route.target _ (b i c).declared σ)
      ((v.runtimeAt (e.types_eq.trans hd)) _
        ((((G.ctorFamily i c).map inc.hom).map e.hom).symbol ν valid) (params N.families σ)) :=
  (ok i c).trans (Lem.Datatype.Adapter.family_after e hd h inc i c ν valid _).symm

end Silmaril.Logic.HOL4.FromLem.Datatype
