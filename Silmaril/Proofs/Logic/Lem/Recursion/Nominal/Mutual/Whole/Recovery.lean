module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Recovery

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Proofs
open Core Elaboration
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope} {d : Surface.Decl}
  {w v : World} {p : Publication} {f : Extension w v}
  {r : Elaboration.Rules} {want : Elaboration.Key → Bool}
  {D : TypeModel} {fs : List Surface.File} {dev : DevelopmentWith r D fs} {k : Elaboration.Key}

theorem authorized (owner : Written.Owns P r want) (hr : w.rules = some r)
    (ok : Reconstruction.Authorized w v s d p) (need : Requested want s d p) :
    Ready P r.target f s d p := by
  obtain ⟨r', raw, rule⟩ := ok
  have same := Option.some.inj (raw.symm.trans hr)
  subst r'
  obtain ⟨⟨ts, bs, eq⟩, ne, any⟩ := need
  cases d with
  | mk loc body =>
    change body = _ at eq
    subst body
    obtain ⟨no, step⟩ := owner _ _ loc ts bs _ _ ne
    obtain ⟨cs, proof, lowered⟩ := rule.resolve_left no
    obtain ⟨x, b, h, pub, rfl, free, imp, lib, ⟨exports⟩, cap⟩ := step _ proof
    obtain ⟨u⟩ := cap any
    obtain ⟨z⟩ := heads (w := w) u.boundaries
    exact ready_iff.mpr ⟨⟨⟨r, hr, rfl⟩, x, pub, free, imp, lib, b,
      (x.all_iff b).mp lowered, h, exports, u, z⟩⟩

theorem linked (l : Mutual.Site dev k) (owner : Written.Owns P r want) (hit : want k) :
    Nonempty (Linked l P) := by
  obtain ⟨w, job, ext, _⟩ := dev.installed l.job
  have active : w.rules = some r := (job.extension.comp ext).rules_eq.symm.trans dev.files.extension.rules_eq
  obtain ⟨g⟩ := ready_iff.mp (authorized (f := job.extension) owner active job.justified
    ⟨⟨_, _, rfl⟩, l.keys, List.any_eq_true.mpr ⟨_, l.member, hit⟩⟩)
  have mem := l.member
  rw [g.publication] at mem
  obtain ⟨name, inNames, key⟩ := List.mem_map.mp mem
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp inNames
  exact ⟨⟨w, job, ext, g, i, key⟩⟩

theorem inhabited (g : Group P t f s d p) : 0 < (Reconstruction.Whole.operands d.val).length := by
  let a := g.layout.family
  let i := a.subject.root
  let _ := w.types
  let c := (g.realization.out Fin.elim0 Fin.elim0 i ((a.self i).denote Fin.elim0).point).1
  have all (rs : Rows a s g.layout.bs) : Nonempty (Slot rs) := by
    cases rs with
    | matched => exact ⟨i⟩
    | split => exact ⟨⟨i, c⟩⟩
  obtain ⟨k⟩ := all g.layout.rows
  exact Nat.zero_lt_of_lt (order g.layout k).isLt

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Proofs
