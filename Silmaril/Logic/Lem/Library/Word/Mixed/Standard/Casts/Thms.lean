module

public import Silmaril.Logic.Lem.Library.Word.Mixed.Standard.Casts.Defs
import Silmaril.Proofs.Logic.Lem.Library.Word.Mixed.Standard.Casts

/-! # The four mixed-width cast functions in the Standard development -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Mixed

/-- No success, symbol lookup or value premise. Each selection resolves
all four definitions in one development. -/
theorem standard_casts (b : Backend) :
    ∃ d : Standard.Linked b.target sources,
      Standard.linkSources b.target sources (profile := options b.target) = .ok d ∧
      ∀ wide sign, ∃ x : CastValue d wide sign,
        Shallow.value? d.development ["Client", name wide sign] (scheme wide) = some x ∧
        x.key = ["Client", name wide sign] ∧ CastMeaning d wide sign x :=
  Proofs.standard_casts b

/-- Narrowing agrees on every byte. Widening distinguishes the two
functions already at byte 130. -/
theorem standard_eq_iff {b : Backend} {d : Standard.Linked b.target sources}
    (ok : Standard.linkSources b.target sources (profile := options b.target) = .ok d) (wide : Bool) :
    ∃ (x : CastValue d wide true) (y : CastValue d wide false),
      Shallow.value? d.development ["Client", name wide true] (scheme wide) = some x ∧
      Shallow.value? d.development ["Client", name wide false] (scheme wide) = some y ∧
      (x.apply Fin.elim0 = y.apply Fin.elim0 ↔ wide = false) :=
  Proofs.standard_eq_iff ok wide

open Core CrossTarget

/-- The two links pass the shared policy and have equal witness layouts. -/
theorem joint : ∃ d : CrossTarget.Linked sources,
    CrossTarget.linkSources sources (profile := options) = .ok d ∧
      d.hol.prepared.layouts = d.isa.prepared.layouts :=
  Proofs.joint

variable {d : CrossTarget.Linked sources} (ok : CrossTarget.linkSources sources (profile := options) = .ok d)

include ok in
/-- Every indicated key has a genuine binding in the common fragment. -/
theorem cast_binding (wide sign : Bool) :
    ∃ x : (castFragment d).Const (scheme wide), x.key = ["Client", name wide sign] :=
  Proofs.cast_binding ok wide sign

include ok in
/-- Both polymorphic casts are present with their full Size prefix. -/
theorem primitive_binding (sign : Bool) :
    ∃ x : (castFragment d).Const (external sign).scheme, x.key = (external sign).key :=
  Proofs.primitive_binding ok sign

include ok in
/-- The two compiled interpretations agree on the entire cast fragment. -/
theorem reduct_casts :
    (Development.runtime (world d.hol)).reduct (toHOL : Hom (castFragment d) _) =
      (Development.runtime (world d.isa)).reduct toIsa :=
  Proofs.reduct_casts ok

include ok in
/-- Satisfaction in the two target models, for any common sentence. -/
theorem satisfaction_casts (q : Sentence (castFragment d)) (V : HOL4.FromLem.Family.Supply) :
    HOL4.FromLem.Family.family.holds (Development.runtime (world d.hol))
        (HOL4.FromLem.Family.sentence V (q.map toHOL)) ↔
      (ToIsabelle.translate (q.map toIsa)).holds (ToIsabelle.expand (Development.runtime (world d.isa))) := by
  rw [HOL4.FromLem.Family.sat_iff, ToIsabelle.satisfaction, ToIsabelle.restrict_expand,
    q.holds_map, q.holds_map, reduct_casts ok]

include ok in
/-- Two-way entailment over the four compiled functions and the
portable primitives in the same link. -/
theorem entails_casts (ps : Set (Sentence (castFragment d))) (q : Sentence (castFragment d))
    (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj d.hol.signature).Entails
      (HOL4.FromLem.Family.sentence V '' (Sentence.map toHOL '' ps)) (HOL4.FromLem.Family.sentence V (q.map toHOL)) ↔
    (Development.isabelle.I.obj d.isa.signature).Entails
      (ToIsabelle.translate '' (Sentence.map toIsa '' ps)) (ToIsabelle.translate (q.map toIsa)) :=
  Proofs.entails_casts ok ps q V

end Silmaril.Logic.Lem.Library.Word.Mixed
