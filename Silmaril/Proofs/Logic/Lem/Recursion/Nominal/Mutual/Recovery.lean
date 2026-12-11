module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Recovery
public import Silmaril.Logic.Lem.Standard.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Proofs
open Core Elaboration
variable {P : Datatype.Adapter.Prepared} {r q : Elaboration.Rules}

theorem owns_union (l : Owns P r) (h : Owns P q) (eq : r.target = q.target) : Owns P (r.union q eq) := by
  intro w s loc ts bs p v ne
  obtain ⟨dl, sl⟩ := l w s loc ts bs p v ne
  obtain ⟨dh, sh⟩ := h w s loc ts bs p v ne
  exact ⟨fun a => a.elim dl dh, fun cs a => a.elim (sl cs) (eq.symm ▸ sh cs)⟩

private theorem qualified (s : Scope) (src : Source.Binding) :
    (Spine.Ordered.Qualified.publication s src).schemeKeys = [] := by
  unfold Spine.Ordered.Qualified.publication
  split <;> rfl

theorem standard {t} (p : Lem.Standard.Prepared t) : Owns p.groups p.rules := by
  intro w s loc ts bs u v ne
  obtain ⟨direct, step⟩ := p.governsRecursion ts bs
  constructor
  · intro e
    rcases direct _ _ _ _ _ e with ⟨_, _, _, _, _, _, _, _, hp, _⟩ |
      ⟨_, _, _, _, _, _, bad, _⟩ | ⟨_, _, _, _, _, bad, _⟩
    · exact ne (congrArg Publication.schemeKeys hp)
    · cases bad
    · cases bad
  · intro cs e
    exfalso
    apply ne
    rcases step _ _ _ _ _ _ e with h | h | h | h | h | h | h
    · obtain ⟨_, _, _, _, _, hp, _⟩ := h
      exact congrArg Publication.schemeKeys hp
    · obtain ⟨_, _, a, _, _, _, hp, _⟩ := h
      rw [hp, Spine.Ordered.Plan.publication]
      split
      · exact qualified ..
      · rfl
    · obtain ⟨_, _, _, _, hp, _⟩ := h
      exact congrArg Publication.schemeKeys hp
    · obtain ⟨_, _, _, _, _, hp, _⟩ := h
      exact congrArg Publication.schemeKeys hp
    · obtain ⟨_, _, _, _, _, hp, _⟩ := h
      exact congrArg Publication.schemeKeys hp
    · obtain ⟨_, _, _, _, _, hp, _⟩ := h
      exact congrArg Publication.schemeKeys hp
    · obtain ⟨_, _, _, _, _, hp, _⟩ := h
      exact (congrArg Publication.schemeKeys hp).trans (qualified ..)

theorem linked {D fs k} {b : DevelopmentWith r D fs} (l : Site b k) (ok : Owns P r) : Nonempty (Linked l P) := by
  obtain ⟨w, job, ext, _⟩ := b.installed l.job
  obtain ⟨u, hu, rules⟩ := job.justified
  have same := Option.some.inj (hu.symm.trans ((job.extension.comp ext).rules_eq.symm.trans b.files.extension.rules_eq))
  subst u
  obtain ⟨no, step⟩ := ok w.frame l.scope l.loc l.ts l.bs l.pub job.world.frame l.keys
  obtain ⟨cs, proof, lowered⟩ := rules.resolve_left no
  obtain ⟨x, terms, h, pub, rfl, _, imp, lib, ⟨exports⟩⟩ := step _ proof
  have mem := l.member
  rw [pub] at mem
  obtain ⟨name, nameIn, key⟩ := List.mem_map.mp mem
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp nameIn
  exact ⟨⟨x, i, key, pub, w, job.extension.comp ext, terms, (x.all_iff terms).mp lowered, h, imp, lib, exports.after ext⟩⟩

theorem unsigned {a : Family} {s : Scope} {bs : List (Surface.Binding Surface.Expr)}
    (u : Rows a s bs) (k : Fin bs.length) (bare : (bs.get k).annotation = none) :
    ∃ post i c, ∃ e : Equation a i c s bs post,
      e.index = k ∧ u.env i c = e.env ∧ u.residual i c = e.residual := by
  have mem := List.mem_finRange k
  cases u with
  | matched m covers =>
    obtain ⟨i, key⟩ := List.mem_ofFn.mp (covers.mem_iff.mpr mem)
    obtain ⟨_, _, written, _⟩ := (m i).form.written
    rw [← key, written] at bare
    cases bare
  | split post rows distinct covers =>
    obtain ⟨i, _, atSort⟩ := List.mem_flatMap.mp (covers.mem_iff.mpr mem)
    obtain ⟨c, index⟩ := List.mem_ofFn.mp atSort
    exact ⟨post, i, c, rows i c, index, rfl, rfl⟩

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Proofs
