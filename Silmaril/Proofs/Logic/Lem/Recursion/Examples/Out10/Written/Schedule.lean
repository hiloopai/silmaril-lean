module

public import Silmaril.Logic.Lem.Recursion.Examples.Out10.Written.Read

public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Out10.Written.Proofs
open Core Elaboration
open CrossTarget.Scheduled (sites)
variable {t : Surface.Target} {p : Standard.Prepared t} {fs : List Surface.File}
  {b : DevelopmentWith (rules p) p.types fs} (a : Site p b)

private theorem absent {w v : World} {k} (f : Extension w v) (h : v.vacant k) : w.vacant k := by
  simp only [World.vacant, Bool.and_eq_true, Option.isNone_iff_eq_none] at *
  constructor
  · cases e : w.lookup k with
    | none => rfl
    | some c => cases h.1.symm.trans (f.lookup e)
  · cases e : w.familyAt k with
    | none => rfl
    | some c => cases h.2.symm.trans (f.family e)

theorem scheduled : Describes a (Development.runtime b.world) := by
  constructor
  · obtain ⟨z, mem, eq⟩ := (Standard.Denotation.installation b a.recursive.job).2.2
    obtain ⟨es, ed, ep⟩ := Job.install.inj eq
    have need : Nominal.Mutual.Whole.Requested (fun _ => true) z.scope z.decl z.pub := by
      rw [es, ed, ep]
      exact ⟨⟨_, _, rfl⟩, a.recursive.keys, List.any_eq_true.mpr ⟨_, a.recursive.member, rfl⟩⟩
    have hr := z.through.rules_eq.symm.trans b.files.extension.rules_eq
    obtain ⟨g⟩ := Nominal.Mutual.Whole.ready_iff.mp
      (Nominal.Mutual.Whole.authorized (f := z.install.extension) (owns p) hr z.install.justified need)
    refine ⟨z, mem, eq, g, ?_⟩
    rw [Development.runtime_reduct]
    exact Nominal.Mutual.Whole.Inputs.runtime_solves g
  · obtain ⟨z, mem, eq⟩ := (Standard.Denotation.installation b a.job).2.2
    obtain ⟨_, ed, ep⟩ := Job.install.inj eq
    have hr := z.through.rules_eq.symm.trans b.files.extension.rules_eq
    obtain ⟨x, _⟩ := ready p hr z.install (congrArg (·.val) ed)
      (ep ▸ a.metadata) (absent z.suffix a.vacant)
    obtain ⟨u, _⟩ := x.authorized
    refine ⟨z, mem, eq, u, ?_⟩
    rw [Development.runtime_reduct]
    exact u.designated z.install.extension

end Silmaril.Logic.Lem.Recursion.Examples.Out10.Written.Proofs
