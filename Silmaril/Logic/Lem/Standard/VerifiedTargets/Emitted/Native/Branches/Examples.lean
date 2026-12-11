module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Branches.HOL4
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Branches.HOL4
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Branches.Declarations

/-! # The declaration checks at the actual Boolean instances -/

namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open HOL4.FromLem

/-- Two proper sub-signatures, one for each library, with compatible
schemes in a single visible extension. Neither covers the other batch. -/
public theorem Joint.availableParts :
    ∃ (O : HOL4.TypeOps) (B : HOL4.FromLem.Library O) (U V S : HOL4.Signature O),
      B.Separated ∧ Order.declared B S ∧ Options.declared B S ∧
      U ≤ S ∧ V ≤ S ∧ Order.declared B U ∧ Options.declared B V ∧
      Options.declared B U = false ∧ Order.declared B V = false :=
  Joint.Proofs.availableParts

/-- Pin both nominal heads and declare the original polymorphic
schemes in a single separated library. -/
public theorem Joint.available :
    ∃ (O : HOL4.TypeOps) (B : HOL4.FromLem.Library O) (S : HOL4.Signature O),
      B.Separated ∧ Order.declared B S ∧ Options.declared B S := by
  obtain ⟨O, B, _, _, S, sep, ord, opt, _⟩ := Joint.availableParts
  exact ⟨O, B, S, sep, ord, opt⟩

variable {O : HOL4.TypeOps} (B : HOL4.FromLem.Library O)
variable {D : Core.TypeModel} (S : HOL4.Signature O)
  (l : Order.X D ≃ ToIsabelle.Basic.Order.carrier.{0}.val) (m : Options.X D ≃ Option Bool)

/-- Run the two declaration checks in their original rooms. -/
public theorem Joint.hol4Parts {U V : HOL4.Signature O} (h : U ≤ S) (k : V ≤ S)
    (sep : B.Separated) (ord : Order.declared B U) (opt : Options.declared B V) :
    ∃ K : HOL4.KernelModel O, @HOL4.FromLem.Standard _ D B K.families ∧
      (∀ r ∈ (Order.table false).instances,
        Globals.AgreesAt (Order.declaredGlobals B U) (Order.model l) (K.restrict U) Fin.elim0 r) ∧
      (∀ r ∈ (Options.table false).instances,
        Globals.AgreesAt (Options.declaredGlobals B V) (Options.model m) (K.restrict V) Fin.elim0 r) :=
  Joint.Proofs.hol4Parts B S l m h k sep ord opt

public theorem Joint.hol4 (sep : B.Separated) (ord : Order.declared B S) (opt : Options.declared B S) :
    ∃ K : HOL4.KernelModel O, @HOL4.FromLem.Standard _ D B K.families ∧
      (∀ r ∈ (Order.table false).instances,
        Globals.AgreesAt (Order.declaredGlobals B S) (Order.model l) (K.restrict S) Fin.elim0 r) ∧
      (∀ r ∈ (Options.table false).instances,
        Globals.AgreesAt (Options.declaredGlobals B S) (Options.model m) (K.restrict S) Fin.elim0 r) :=
  Joint.hol4Parts B S l m (le_refl S) (le_refl S) sep ord opt

namespace Options

public theorem available : ∃ (O : HOL4.TypeOps) (B : HOL4.FromLem.Library O) (S : HOL4.Signature O),
    B.Separated ∧ declared B S := by
  obtain ⟨O, B, S, h, _, ok⟩ := Joint.available; exact ⟨O, B, S, h, ok⟩

/-- Joint witness for the named operations and the branch equations. -/
public theorem exists_model {D : Core.TypeModel} (e : X D ≃ Option Bool) :
    ∃ (O : HOL4.TypeOps) (B : HOL4.FromLem.Library O) (S : HOL4.Signature O) (K : HOL4.KernelModel O),
      declared B S ∧ @HOL4.FromLem.Standard _ D B K.families ∧
      (∀ r ∈ (table false).instances, Globals.AgreesAt (declaredGlobals B S) (model e) (K.restrict S) Fin.elim0 r) ∧
      ∀ b ∈ equations false, (HOL4.kernelRoom O).Sat (.mk K) (b.hol4 (declaredGlobals B S)).lower := by
  obtain ⟨O, B, S, sep, ok⟩ := Options.available
  obtain ⟨K, std, same⟩ := consistent B S e ok sep
  exact ⟨O, B, S, K, ok, std, same, (specifies e false).hol4_of_agrees _ K std _ same⟩

end Options

namespace Order

public theorem available : ∃ (O : HOL4.TypeOps) (B : HOL4.FromLem.Library O) (S : HOL4.Signature O),
    B.Separated ∧ declared B S := by
  obtain ⟨O, B, S, h, ok, _⟩ := Joint.available; exact ⟨O, B, S, h, ok⟩

/-- Joint witness for the named operations and the branch equations. -/
public theorem exists_model {D : Core.TypeModel} (e : X D ≃ ToIsabelle.Basic.Order.carrier.{0}.val) :
    ∃ (O : HOL4.TypeOps) (B : HOL4.FromLem.Library O) (S : HOL4.Signature O) (K : HOL4.KernelModel O),
      declared B S ∧ @HOL4.FromLem.Standard _ D B K.families ∧
      (∀ r ∈ (table false).instances, Globals.AgreesAt (declaredGlobals B S) (model e) (K.restrict S) Fin.elim0 r) ∧
      ∀ b ∈ equations false, (HOL4.kernelRoom O).Sat (.mk K) (b.hol4 (declaredGlobals B S)).lower := by
  obtain ⟨O, B, S, sep, ok⟩ := Order.available
  obtain ⟨K, std, same⟩ := consistent B S e ok sep
  exact ⟨O, B, S, K, ok, std, same, (specifies e false).hol4_of_agrees _ K std _ same⟩

end Order

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
