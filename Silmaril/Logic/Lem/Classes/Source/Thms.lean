module

public import Silmaril.Logic.Lem.Classes.Source.Defs
public import Silmaril.Logic.Lem.Classes.Passing.Thms
import Silmaril.Proofs.Logic.Lem.Classes.Source.Method

public section
namespace Silmaril.Logic.Lem.Classes.Source

/-- An available primary or ASCII name must select exactly one field. -/
theorem method?_eq_some_iff {ns : Elaboration.Namespace} {scope : Elaboration.Key} {d : Surface.DeclNode}
    (c : {c // ClassIn ns scope d c})
    (target : Surface.Target) (name : String) (i : c.val.Field) :
    method? c target name = some i ↔ ∀ j : c.val.Field, visible d target name j.val ↔ j = i :=
  Proofs.method_iff c target name i

/-- Transport any independently established source lowering relation through
checking of the entire instance. -/
theorem ParsedInstance.factory_sound {F : Core.Fragment} (v : ParsedInstance) (B : Backend F)
    (lower : List String → Surface.Expr → Option (Inference.Expr (source F) 0))
    (R : Surface.Expr → Inference.Expr (source F) 0 → Prop)
    (sound : ∀ t u, lower v.params t = some u → R t u)
    {out : Body F v.profile.builder.lower} (h : v.factory B lower = some out) :
    ∃ es, (∀ i, R (v.bodies i) (es i)) ∧ ImplementsInstance B v.profile es out := by
  obtain ⟨es, he, ht⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨es, fun i => sound _ _ ((collect_eq_some_iff _ _).mp he i), B.factory_sound ht⟩

end Silmaril.Logic.Lem.Classes.Source
