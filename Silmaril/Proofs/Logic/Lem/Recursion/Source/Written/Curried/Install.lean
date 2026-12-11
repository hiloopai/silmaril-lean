module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Whole

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Proofs
open Core Reconstruction
open Elaboration (World Scope Extension Publication)
variable {w v : World} {s : Scope} {b : Source.Binding} {pub : Publication}
  {span : Surface.Span} {ts : Surface.Targets} {t : Surface.Target}
  (f : Extension w v) (std : Standard w.frame) (ok : readable w.frame v.frame s b)

include std ok in
private theorem rows {ps pre : List String} {a : Ty ps.length} {d : Dispatch w ps a}
    {T : @Model w.types (Spine.decl a)} {after : Elaboration.Frame}
    (sel : Elaboration.selected t ts = true) (out : v.frame = after)
    (h : Rule w s b pub after pre d T) (checked : ∀ c ∈ d.premises s, c.Lowered (w := w)) :
    ∃ y : Whole.Installation (all t) f s (decl span ts [b]) pub, Matches t y := by
  subst after
  obtain ⟨q⟩ := h.parameters ok
  obtain ⟨r, sense⟩ := Curried.parts checked
  refine ⟨⟨_, .inr (.inr (.rows f sel h q r)), singletonTrees (r.tree q)⟩,
    .inr (.inr (.rows sel h q r rfl HEq.rfl ?_))⟩
  let _ := w.types
  choose m hm using sense w.runtime
  exact ⟨m, hm, (r.equation_iff q _ std.1 std.2 m hm T).mpr (h.valid std checked)⟩

include std ok in
private theorem step {cs}
    (st : Step t w.frame s (decl span ts [b]) pub v.frame cs)
    (checked : ∀ c ∈ cs, c.Lowered (w := w)) :
    ∃ y : Whole.Installation (all t) f s (decl span ts [b]) pub, Matches t y := by
  rcases st with a | a | a | a | a | a | a
  · obtain ⟨b', o, u, eq, sel, rfl, rfl, q, imp, out⟩ := a
    cases List.singleton_inj.mp eq
    let x : Spine.Origin w s b := ⟨o, checked o.nil (by simp), checked o.cons (by simp)⟩
    exact rows f std ok sel out (.list x u q imp) checked
  · obtain ⟨_, _, o, u, eq, sel, rfl, rfl, q, imp, out⟩ := a
    cases eq
    exact rows f std ok sel out (.ordered o u q imp) ((ordered_premises o.code).symm ▸ checked)
  · obtain ⟨_, o, eq, sel, rfl, rfl, permit⟩ := a
    cases List.singleton_inj.mp eq
    obtain ⟨r, sense⟩ := RankedBody.parts ⟨o, checked⟩
    have law : r.Realized v.frame := by
      let _ := w.types
      choose m hm using sense w.runtime
      obtain ⟨total, out⟩ := permit
      let N := o.arms.group.extend w.runtime total
      have valid := o.arms.group.extend_valid w.runtime total
      exact ⟨total, out, groupTargets_iff.mpr valid, m, hm,
        (r.equation_iff N m std.1 std.2 hm).mpr valid⟩
    obtain ⟨x, hx⟩ := r.aligned (C := all t) f sel permit law (fun _ h => .inr (.inl h))
    exact ⟨x, .inr (.inl hx)⟩
  · obtain ⟨_, _, o, eq, sel, rfl, rfl, q, law, out⟩ := a
    cases eq
    exact rows f std ok sel out (.natural o q law) ((natural_premises o).symm ▸ checked)
  · obtain ⟨_, _, o, eq, sel, rfl, rfl, h, q, law, out⟩ := a
    cases eq
    exact rows f std ok sel out (.signed o h q law) checked
  · obtain ⟨_, _, o, eq, sel, rfl, rfl, e, r, law, out⟩ := a
    cases eq
    exact rows f std ok sel out (.accumulator o e r law) checked
  · obtain ⟨_, _, o, eq, sel, rfl, rfl, k, q, law, out⟩ := a
    cases eq
    exact rows f std ok sel out (.iteration o k q law) ((iterate_premises o).symm ▸ checked)

include ok in
theorem job {r} (hr : w.rules = some r) (only : Governed r (.value (.recursive ts [b])))
    (auth : Authorized w v s (decl span ts [b]) pub) :
    ∃ x : Whole.Installation (all r.target) f s (decl span ts [b]) pub, Matches r.target x := by
  have on : w.rules.isSome := by simp [hr]
  have std : Standard w.frame := ⟨w.dataLaw on, w.listsLaw on⟩
  obtain ⟨r', he, a | ⟨cs, st, checked⟩⟩ := auth <;> cases Option.some.inj (he.symm.trans hr)
  · rcases only.1 _ _ _ _ _ a with h | ⟨_, _, _, _, _, _, bad, _⟩ | ⟨_, _, _, _, _, bad, _⟩
    · obtain ⟨x, hx⟩ := aligned (C := all r.target) f (fun _ g => .inl g) std h
      exact ⟨x, .inl hx⟩
    · cases bad
    · cases bad
  · exact step f std ok (only.2 _ _ _ _ _ _ st) checked

private theorem no_step {bs cs}
    (more : 1 < bs.length) (absent : ∀ name ∈ pub.values, (v.frame.bodyAt (s.key name)).isNone)
    (st : Step t w.frame s (decl span ts bs) pub v.frame cs) : False := by
  rcases st with a | a | a | a | a | a | a
  · obtain ⟨z, o, u, _, _, rfl, _, _, _, out⟩ := a
    have none := absent (Source.name z) (by simp)
    rw [out] at none
    simp [Spine.Plan.output, Spine.extendFrame, World.frame, World.extend, World.extendAt] at none
    cases none
  · obtain ⟨_, _, _, _, h, _⟩ := a; cases h; simp at more
  · obtain ⟨_, _, h, _⟩ := a; cases h; simp at more
  all_goals obtain ⟨_, _, _, h, _⟩ := a; cases h; simp at more

theorem several {r bs} (hr : w.rules = some r) (only : Governed r (.value (.recursive ts bs)))
    (more : 1 < bs.length) (absent : ∀ name ∈ pub.values, (v.frame.bodyAt (s.key name)).isNone)
    (auth : Authorized w v s (decl span ts bs) pub) :
    ∃ x : Whole.Installation (all r.target) f s (decl span ts bs) pub, Matches r.target x := by
  have on : w.rules.isSome := by simp [hr]
  obtain ⟨r', he, a | ⟨cs, st, _⟩⟩ := auth <;> cases Option.some.inj (he.symm.trans hr)
  · rcases only.1 _ _ _ _ _ a with h | ⟨_, _, _, _, _, _, bad, _⟩ | ⟨_, _, _, _, _, bad, _⟩
    · obtain ⟨x, hx⟩ := aligned (C := all r.target) f (fun _ g => .inl g) ⟨w.dataLaw on, w.listsLaw on⟩ h
      exact ⟨x, .inl hx⟩
    · cases bad
    · cases bad
  · exact (no_step more absent (only.2 _ _ _ _ _ _ st)).elim

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Proofs
