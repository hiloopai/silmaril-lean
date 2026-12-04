module

public import Silmaril.Prelude.Freeze.Defs
public import Silmaril.Prelude.Definedness.Thms
public import Mathlib.Order.Monotone.Defs
import Silmaril.Proofs.Prelude.Freeze

/-! # Laws of heterogeneous freeze

* **Inclusion.** Through an injective safe inclusion, preservation of defined values makes
  freeze a left inverse of the inclusion.
* **Choice.** Under `UniqueUndefined`, the marker's chosen value is the choice for every
  undefined value, and preservation of defined values plus the marker's choice determine the
  operation.
* **Monotonicity, for supplied orders only.** If the marker is below the defined stratum, a
  monotone freeze must send it below every frozen defined value: that is a real constraint on
  the choice (see the `WithBot` counterexample in `Examples`). If every undefined value is
  isolated, monotonicity on the defined stratum is enough: there is no cross-stratum constraint,
  so any choice for the marker keeps freeze monotone.

Longer proofs are in `Silmaril.Proofs.Prelude.Freeze`.
-/

public section

namespace Silmaril.Freeze

universe u v

variable {Src : Type u} {Dst : Type v}

section Inclusion

variable [HasDefinedness Src] [Freeze Src Dst]

/-- Freeze undoes an injective safe inclusion that it preserves. -/
theorem freeze_inclusion {ι : Dst → Src} (hι : Function.Injective ι) (hS : SafeInclusion ι)
    (hP : FixesDefined (Dst := Dst) ι) (d : Dst) : freeze (ι d) = d :=
  hι (hP (ι d) (hS d))

/-- A preserved defined value is in the range of the inclusion. -/
theorem FixesDefined.mem_range {ι : Dst → Src} (hP : FixesDefined (Dst := Dst) ι)
    {s : Src} (hs : IsDefined s) : ∃ d, ι d = s :=
  ⟨freeze s, hP s hs⟩

end Inclusion

section Choice

variable [HasDefinedness Src] [HasUndef Src] [Freeze Src Dst]

/-- Under uniqueness, every undefined value freezes to the marker's choice. -/
theorem freeze_of_isUndefined (hU : UniqueUndefined Src) {c : Dst}
    (h : FreezesUndefTo (Src := Src) c)
    {s : Src} (hs : IsUndefined s) : freeze s = c :=
  (hU.isUndefined_iff.1 hs) ▸ h

/-- Under uniqueness, a choice for the marker is a constant choice for all undefined values. -/
theorem freezesUndefTo_iff (hU : UniqueUndefined Src) {c : Dst} :
    FreezesUndefTo (Src := Src) c ↔ FreezesUndefinedBy (Src := Src) (fun _ => c) :=
  ⟨fun h _ hs => freeze_of_isUndefined hU h hs, fun h => h undef undef_not_defined⟩

/-- If results are defined, the marker's choice is defined. -/
theorem isDefined_of_freezesUndefTo [HasDefinedness Dst]
    (hR : ResultDefined (Src := Src) (Dst := Dst))
    {c : Dst} (h : FreezesUndefTo (Src := Src) c) : IsDefined c :=
  h ▸ hR undef

end Choice

/-- Under uniqueness and an injective inclusion, preservation of defined values and the marker's
choice determine the freeze operation. -/
theorem ext_of_laws [HasDefinedness Src] [HasUndef Src] {F G : Freeze Src Dst} {ι : Dst → Src}
    (hι : Function.Injective ι) (hU : UniqueUndefined Src) {c : Dst}
    (hFP : FixesDefined (F := F) ι) (hGP : FixesDefined (F := G) ι)
    (hFc : FreezesUndefTo (F := F) c) (hGc : FreezesUndefTo (F := G) c) : F = G :=
  Proofs.Prelude.Freeze.ext_of_laws hι hU hFP hGP hFc hGc

/-! ## Freeze as a map between strata -/

section Strata

variable [HasDefinedness Src] [HasDefinedness Dst] [Freeze Src Dst]

omit [Freeze Src Dst] in
/-- A safe inclusion preserves definedness. -/
theorem SafeInclusion.preservesDefined {ι : Dst → Src} (h : SafeInclusion ι) :
    PreservesDefined ι := fun d _ => h d

/-- Defined results make freeze preserve definedness. -/
theorem ResultDefined.preservesDefined (h : ResultDefined (Src := Src) (Dst := Dst)) :
    PreservesDefined (freeze : Src → Dst) := fun s _ => h s

/-- With a marker and defined results, freeze does not preserve undefinedness. -/
theorem ResultDefined.not_preservesUndefined [HasUndef Src]
    (h : ResultDefined (Src := Src) (Dst := Dst)) :
    ¬ PreservesUndefined (freeze : Src → Dst) := fun hU => hU undef undef_not_defined (h undef)

end Strata

/-! ## Monotonicity for supplied orders -/

/-- If the marker is below the defined stratum, a monotone freeze sends it below every frozen
defined value: the marker's choice is constrained. -/
theorem le_freeze_of_belowDefined [HasDefinedness Src] [HasUndef Src] [Preorder Src] [Preorder Dst]
    [Freeze Src Dst] (hM : Monotone (freeze : Src → Dst)) (hB : BelowDefined (undef : Src))
    {c : Dst} (h : FreezesUndefTo (Src := Src) c) {s : Src} (hs : IsDefined s) :
    c ≤ freeze s :=
  h ▸ hM (hB s hs)

/-- If every undefined value is isolated, monotonicity on the defined stratum is monotonicity:
the choice for undefined values is unconstrained. -/
theorem monotone_of_undefined_isolated [HasDefinedness Src] [Preorder Src] [Preorder Dst]
    [Freeze Src Dst] (hi : ∀ u : Src, IsUndefined u → IsIsolated u)
    (hD : MonotoneOn (freeze : Src → Dst) {s | IsDefined s}) : Monotone (freeze : Src → Dst) :=
  Proofs.Prelude.Freeze.monotone_of_undefined_isolated hi hD

/-- With a unique, isolated marker, monotonicity on the defined stratum is monotonicity. -/
theorem monotone_of_undef_isolated [HasDefinedness Src] [HasUndef Src] [Preorder Src] [Preorder Dst]
    [Freeze Src Dst] (hU : UniqueUndefined Src) (hi : IsIsolated (undef : Src))
    (hD : MonotoneOn (freeze : Src → Dst) {s | IsDefined s}) : Monotone (freeze : Src → Dst) :=
  monotone_of_undefined_isolated (fun _ hu => hU.isUndefined_iff.1 hu ▸ hi) hD

end Silmaril.Freeze
