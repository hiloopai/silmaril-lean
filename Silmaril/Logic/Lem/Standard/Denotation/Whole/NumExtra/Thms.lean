module

public import Silmaril.Logic.Lem.Standard.Denotation.Whole.NumExtra.Defs

/-! # Reading a non-callable numerical header in any containing policy -/

public section
namespace Silmaril.Logic.Lem.Standard.Denotation.Whole.NumExtra
open Core Elaboration Library.Numbers
variable {t : Surface.Target} {w v : World} {f : Extension w v} {s : Scope}
  {d : Surface.Decl} {pub : Publication}

theorem Header.isabelle (h : Header t f s d pub) : t = .isabelle := by
  have yes := h.missing
  cases t <;> simp_all [Sites.unavailable]

/-- Recover the numerical site's existing source rule. -/
theorem Header.recorded {D} (C : Catalogue D) (h : Header C.target f s d pub) :
    Sites.Records C w.frame s d.val pub := by
  obtain ⟨_, _, _, src, key, typed, rfl, free, vacant, _, _⟩ := h
  simp only [World.vacant, Bool.and_eq_true, Option.isNone_iff_eq_none] at vacant
  exact src.symm ▸ .missing key free typed vacant.1

theorem valid (i : Reconstruction.Whole.Installation (contract t) f s d pub) : law t i := by
  obtain ⟨h⟩ := i.authorized
  exact ⟨congrArg Publication.values h.published, congrArg Publication.families h.published, h.unchanged.preserves⟩

theorem Header.registered (h : Header t f s d pub) {reg u fs} (b : Build t reg u fs)
    (job : Job.install s d pub ∈ b.files.jobs) :
    (s.key h.name.val, ⟨[], h.result⟩) ∈ b.exports.unavailable := by
  obtain ⟨_, _, _, _, _, _, issued⟩ := b.unavailableSpec job (congrArg Publication.unavailable h.published)
  exact issued

/-- Successful source linking checks separation. Neither lookup
channel can supply a callable homonym anywhere in the link. -/
theorem Header.absent (h : Header t f s d pub) {reg u fs z} (b : Build t reg u fs)
    (job : Job.install s d pub ∈ b.files.jobs) (sep : b.separated) (prior : Extension z b.world) :
    z.lookup (s.key h.name.val) = none ∧ z.familyAt (s.key h.name.val) = none :=
  b.noImplementation sep (h.registered b job) prior

@[expose] def reader {r : Rules} {D : TypeModel} : Reconstruction.Whole.InstallReaderAt (law r.target) (some r) D :=
  fun {_ s d pub} _ _ i => (header? r.target i.extension s d pub).map fun h =>
    ⟨h.installation, valid h.installation⟩

end Silmaril.Logic.Lem.Standard.Denotation.Whole.NumExtra
