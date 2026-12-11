module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Coordinates
import Silmaril.Proofs.Logic.Lem.Library.Word.Schemas.Laws

/-! # Exact equation criteria for the linked institutions and independent proofs for the compiled bodies -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas
open Elaboration Core CrossTarget
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {w : World} {n m : Nat} {Γ : Ctx n m} (e : Exports w)

theorem coordinates_iff {base} (s : Representation.Shapes (Scalar.types base)) (f : At (Scalar.types base)) (a : Law) :
    (coordinates s f).law a ↔ f.law a :=
  Proofs.coordinates_iff s f a

theorem project_iff {D} (h : w.types = D) (e : Exports w) (a : Law) :
    (project e (w.runtimeAt h)).law a ↔ (functions e).law a := by cases h; rfl

theorem Match.native_iff {e a base} (q : Match d e a) (h : (world d).types = Scalar.types base)
    (s : Representation.Shapes (Scalar.types base)) :
    q.source.Holds ↔ (readback e h s).law a :=
  (q.iff d).trans ((project_iff h e a).symm.trans (coordinates_iff s _ a).symm)

theorem Match.hol4 {h : Standard.Linked .hol ss} {e a} (q : Match h e a)
    (s : Representation.Shapes (Observations.D h)) (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj h.signature).Entails ∅ (HOL4.FromLem.Family.sentence V q.source.claim.sentence) ↔
      (readback e (Observations.carriers h) s).law a :=
  (Development.obligation_target_iff q.source ((Development.toHOL4 V).ρ.app _) (Development.hol4_expansive V _)).symm.trans
    (q.native_iff h _ s)

theorem Match.isabelle {i : Standard.Linked .isabelle ss} {e a} (q : Match i e a)
    (s : Representation.Shapes (Observations.D i)) :
    (Development.isabelle.I.obj i.signature).Entails ∅ (ToIsabelle.translate q.source.claim.sentence) ↔
      (readback e (Observations.carriers i) s).law a :=
  (Development.obligation_target_iff q.source (Development.toIsabelle.ρ.app _) (Development.isabelle_expansive _)).symm.trans
    (q.native_iff i _ s)

variable {l r : World}

theorem readback_eq {base} (a : l.types = Scalar.types base) (b : r.types = Scalar.types base)
    (s : Representation.Shapes (Scalar.types base)) (u : Exports l) (v : Exports r)
    (ps : List (Compound.Pair l r)) (ok : (methods ps).toOption.isSome) :
    readback u a s = readback v b s :=
  congrArg (coordinates s) (project_eq a b ((methods ps).toOption.get ok).down u v)

theorem compiled_eq {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target) :
    compiled s t = native :=
  Proofs.compiled_eq s t

theorem native_law (a : Law) : native.law a :=
  Proofs.native_law a

theorem compiled_law {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target) (a : Law) :
    (compiled s t).law a := by rw [compiled_eq]; exact native_law a

theorem untrimmed_fails : ¬ ({native with skip := fun _ xs => xs} : Native).law .trim := by
  intro h
  have eq := (native_law .trim false [false]).symm.trans (h false [false])
  cases eq

end Silmaril.Logic.Lem.Library.Word.Schemas
