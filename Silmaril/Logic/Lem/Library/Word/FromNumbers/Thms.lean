module

public import Silmaril.Logic.Lem.Library.Word.FromNumbers.Defs
public import Silmaril.Logic.Lem.Library.Word.Agreement.Joint.Thms
import Silmaril.Proofs.Logic.Lem.Library.Word.FromNumbers

/-! # The two qualified integer conversions in Machine_word -/

public section
namespace Silmaril.Logic.Lem.Library.Word.FromNumbers
open Core

/-- The two selections resolve both functions, with the indicated values
at every type assignment, Size dictionary and argument. -/
theorem standard (b : Backend) :
    ∃ d : Standard.Linked b.target sources,
      Standard.linkSources b.target sources (profile := Mixed.options b.target) = .ok d ∧
      Interprets d fromInt integer ofInt ∧ Interprets d fromNat natural ofNat :=
  Proofs.standard b

/-- Use these values in any result of the indicated link. -/
theorem meanings {b : Backend} {u : Standard.Linked b.target sources}
    (ok : Standard.linkSources b.target sources (profile := Mixed.options b.target) = .ok u) :
    Interprets u fromInt integer ofInt ∧ Interprets u fromNat natural ofNat :=
  Proofs.meanings ok

/-- The readback identifies the entire function. -/
theorem Interprets.unique {t} {d : Standard.Linked t sources} {k s} {A : TyEnv s.arity → Type}
    {u v : ∀ δ, A δ} (h : Interprets d k s u) (i : Interprets d k s v) : u = v :=
  Proofs.unique h i

/-- Converting the integer embedding of a
natural number agrees with converting it directly. -/
theorem natural_integer (δ : TyEnv 1) (dict : Nat × Bool) (n : Nat) :
    ofNat δ dict n = ofInt δ dict n := rfl

open CrossTarget

/-- The source audit accepts the HOL4 external and the Isabelle inline
body for the same qualified name. -/
theorem joint : ∃ d : CrossTarget.Linked sources,
    CrossTarget.linkSources sources (profile := Mixed.options) = .ok d ∧
      d.hol.prepared.layouts = d.isa.prepared.layouts :=
  Proofs.joint

variable {d : CrossTarget.Linked sources} (ok : CrossTarget.linkSources sources (profile := Mixed.options) = .ok d)

include ok in
/-- Each qualified name supplies a binding in the common fragment. -/
theorem bindings :
    (∃ i : (fragment d).Const integer, i.key = fromInt) ∧
    (∃ n : (fragment d).Const natural, n.key = fromNat) :=
  Proofs.bindings ok

include ok in
/-- The restricted interpretations of the functions and portable primitives coincide. -/
theorem reduct :
    (Development.runtime (world d.hol)).reduct (toHOL : Hom (fragment d) _) =
      (Development.runtime (world d.isa)).reduct toIsa :=
  Proofs.reduct ok

include ok in
/-- Transfer truth for any sentence over the two conversions and common primitives. -/
theorem satisfaction (q : Sentence (fragment d)) (V : HOL4.FromLem.Family.Supply) :
    HOL4.FromLem.Family.family.holds (Development.runtime (world d.hol))
        (HOL4.FromLem.Family.sentence V (q.map toHOL)) ↔
      (ToIsabelle.translate (q.map toIsa)).holds (ToIsabelle.expand (Development.runtime (world d.isa))) := by
  rw [HOL4.FromLem.Family.sat_iff, ToIsabelle.satisfaction, ToIsabelle.restrict_expand,
    q.holds_map, q.holds_map, reduct ok]

include ok in
/-- Both directions under arbitrary translated premises in the linked institutions. -/
theorem entails (ps : Set (Sentence (fragment d))) (q : Sentence (fragment d))
    (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj d.hol.signature).Entails
      (HOL4.FromLem.Family.sentence V '' (Sentence.map toHOL '' ps)) (HOL4.FromLem.Family.sentence V (q.map toHOL)) ↔
    (Development.isabelle.I.obj d.isa.signature).Entails
      (ToIsabelle.translate '' (Sentence.map toIsa '' ps)) (ToIsabelle.translate (q.map toIsa)) :=
  Proofs.entails ok ps q V

end Silmaril.Logic.Lem.Library.Word.FromNumbers
