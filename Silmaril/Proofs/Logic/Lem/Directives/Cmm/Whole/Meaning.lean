module

public import Silmaril.Logic.Lem.Directives.Cmm.Whole.Defs
public import Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Defs

public section
namespace Silmaril.Logic.Lem.Directives.Cmm.Whole.Proofs
open Core

section
open Reconstruction.Whole.Supplement Standard.Denotation.Whole

theorem printerAllocations (q : Standard.Prepared .hol) :
    PreservesAllocations q.rules (Standard.Cmm.printers q) := by
  rintro _ _ ⟨_, d⟩ _ _ form ((⟨_, site, rfl, _⟩ | ⟨_, _, site, rfl, _⟩ | direct) | ⟨cs, no | no | std⟩)
  · cases site
    simp [allocation, Numeric.Source.Whole.site, Standard.Cmm.Printer.publication, Library.Lists.publication] at form
  · cases site
    simp [allocation, Numeric.Source.Whole.site, Directives.Cmm.Op.publication, Library.Lists.publication] at form
  · exact .inl direct
  · exact no.elim
  · exact no.elim
  · exact .inr ⟨cs, std⟩

theorem printerDescription (q : Standard.Prepared .hol) :
    PreservesDescription q.rules (Standard.Cmm.printers q) := by
  rintro _ _ _ _ _ _ _ _ _ ((⟨_, site, _⟩ | ⟨_, _, site, _⟩ | direct) | ⟨cs, no | no | std⟩)
  · cases site
  · cases site
  · exact .inl direct
  · exact no.elim
  · exact no.elim
  · exact .inr ⟨cs, std⟩

end

theorem unique {D : TypeModel} (h : Sugar.Sets.Realizes D) (δ : TyEnv 1) (o : Op)
    (x y : Val δ o.type) (hx : Law h δ o x) (hy : Law h δ o y) : x = y := by
  cases o with
  | countable => exact funext fun s => Bool.eq_iff_iff.mpr ((hx s).trans (hy s).symm)
  | minimal =>
    funext s r
    apply (members h δ elt).injective
    exact funext fun a => Bool.eq_iff_iff.mpr ((hx s r a).trans (hy s r a).symm)

end Silmaril.Logic.Lem.Directives.Cmm.Whole.Proofs
