module

public import Silmaril.Logic.Lem.Directives.Refactoring.Validate

public section
namespace Silmaril.Logic.Lem.Directives.Refactoring.Relinked
open Elaboration Shallow Lem.Development

variable {t : Surface.Target} {ss ps : Sources} {b : Relinked t ss ps}
  {names : Linker.Output.History} {p : Key}

theorem Proofs.apply (h : b.Validated names) {s : Core.Scheme} (hp : p ∈ values b.before)
    (x : Value b.before p s) (y : Value b.after (valueName names p) s)
    (l : x.key = p) (r : y.key = valueName names p) : x.apply = y.apply := by
  obtain ⟨a, c, hc, hd⟩ := h.meanings p hp
  have eq := Option.some.inj (x.found.symm.trans ((congrArg b.before.world.lookup (l.trans hc.symm)).trans c.left.found))
  have sig : s = a := congrArg Sigma.fst eq
  subst a
  exact (funext (x.apply_eq c.left (l.trans hc.symm))).trans
    (c.same.trans (funext (c.right.apply_eq y (hd.trans r.symm))))

theorem Proofs.holds (h : b.Validated names)
    (x : NamedObligation b.before p) (y : NamedObligation b.after (claimName names p)) :
    x.Holds ↔ y.Holds := by
  have hp : p ∈ claims b.before := List.mem_map.mpr
    ⟨x.claim, List.mem_of_find?_eq_some x.found, x.key_eq⟩
  obtain ⟨c⟩ := h.assertions p hp
  have l := Option.some.inj (c.left.found.symm.trans x.found)
  have r := Option.some.inj (c.right.found.symm.trans y.found)
  simpa only [NamedObligation.Holds, ← l, ← r, runtime] using c.same.holds

theorem Proofs.link_eq (b : Relinked t ss ps) {profile : Standard.Profile t}
    (prepared : Standard.prepare t b.original.source.inputs (profile := profile) = .ok b.original.prepared)
    (left : linkFilesWith b.original.prepared.rules b.original.prepared.types b.original.prepared.hooks
      b.original.source.inputs = .ok b.before)
    (right : linkFilesWith b.original.prepared.rules b.original.prepared.types b.original.prepared.hooks
      b.processed.inputs = .ok b.after) :
    Refactoring.link t ss ps profile = .ok b := by
  obtain ⟨⟨p, fs, hf, a⟩, gs, hg, c⟩ := b
  have src : Standard.linkSources t ss (profile := profile) = .ok ⟨p, fs, hf, a⟩ := by
    unfold Standard.linkSources; split
    · rename_i err h; cases h.symm.trans hf
    · rename_i xs h; cases Except.ok.inj (h.symm.trans hf)
      unfold Standard.linkFiles
      change Standard.prepare t fs (profile := profile) = .ok p at prepared
      change linkFilesWith p.rules p.types p.hooks fs = .ok a at left
      simp [prepared, bind, Except.bind, left]
      rfl
  have dst : linkSourcesWith p.rules p.types p.hooks ps = .ok ⟨gs, hg, c⟩ := by
    unfold linkSourcesWith; split
    · rename_i err h; cases h.symm.trans hg
    · rename_i xs h; cases Except.ok.inj (h.symm.trans hg)
      change linkFilesWith p.rules p.types p.hooks gs = .ok c at right
      rw [right]; rfl
  simp [Refactoring.link, relink, src, Except.bind, dst, Except.map]

end Silmaril.Logic.Lem.Directives.Refactoring.Relinked
