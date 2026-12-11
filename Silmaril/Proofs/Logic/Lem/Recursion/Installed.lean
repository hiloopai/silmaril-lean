module

public import Silmaril.Logic.Lem.Elaboration.Thms
public import Silmaril.Logic.Lem.Recursion.Source.Hooks

public section

namespace Silmaril.Logic.Lem.Recursion.Source.Proofs

open Elaboration (DevelopmentWith Extension World)

variable {inputs : List Surface.File} {r : Elaboration.Rules} {D : Core.TypeModel}
  (b : DevelopmentWith r D inputs)

private theorem installed {s d p} (h : Elaboration.Installed b.world s d p) (only : Governed r d.val) :
    ∃ (w v : World) (f : Extension v b.world), w.rules = some r ∧ Standard w.frame ∧
      (Declares r.target w s d p f.reductFrame ∨ Requested r.target w.frame s d p f.reductFrame ∨
        Spine.Cons.Imports w.frame s d p f.reductFrame) := by
  obtain ⟨w, i, f, _⟩ := h
  obtain ⟨r', hr, proof⟩ := i.justified
  have active := (f.rules_eq.trans i.extension.rules_eq).trans hr
  cases Option.some.inj (active.symm.trans b.files.extension.rules_eq)
  have on : w.rules.isSome := by simp [hr]
  refine ⟨w, i.world, f, hr, ⟨w.dataLaw on, w.listsLaw on⟩, ?_⟩
  rw [f.reductFrame_eq]
  rcases proof with direct | ⟨cs, step, children⟩
  · exact (only.1 _ _ _ _ _ direct).imp_left Or.inl
  · have h := only.2 _ _ _ _ _ _ step
    obtain ⟨ts, bs, eq⟩ := step_form h
    change d.val = _ at eq
    rcases (step_iff eq).mp h with h | h
    swap
    · rcases h with h | h | h | h
      · exact .inl (.inr (.inr (.inl ⟨cs, h, children⟩)))
      · simp only [Ranked.Step] at h
        erw [eq] at h
        obtain ⟨b, plan, rfl, sel, pub, pcs, admitted⟩ := h
        rw [pcs] at children
        exact .inl (.inr (.inr (.inr (.inl ⟨ts, b, ⟨plan, children⟩, eq, sel, pub, admitted⟩))))
      · obtain ⟨ts, b, plan, src, sel, pub, pcs, admitted⟩ := h
        rw [pcs] at children
        exact .inl (.inr (.inr (.inr (.inr (.inl ⟨ts, b, ⟨plan, children⟩, src, sel, pub, admitted⟩)))))
      · refine .inl (.inr (.inr (.inr (.inr (.inr ?_)))))
        rcases h with h | h | h
        · left
          obtain ⟨ts, b, plan, src, sel, pub, rfl, admitted⟩ := h
          exact ⟨ts, b, ⟨plan, children _ (.head _)⟩, src, sel, pub, admitted⟩
        · right; left
          obtain ⟨ts, b, plan, src, sel, pub, rfl, admitted⟩ := h
          exact ⟨ts, b, ⟨plan, children _ (.head _)⟩, src, sel, pub, admitted⟩
        · exact .inr (.inr ⟨cs, h, children⟩)
    simp only [Spine.Step] at h
    erw [eq] at h
    obtain ⟨b, plan, u, form, sel, pub, pcs, cert, impl, out⟩ := h
    rw [pcs] at children
    let o : Spine.Origin w s b := ⟨plan, children _ (.head _), children _ (.tail _ (.head _))⟩
    exact .inl (.inr (.inl ⟨ts, _, b, o, u, eq, form, sel, pub, cert, impl, out⟩))

theorem declaredAt {s span ts bs p}
    (only : Governed r (.value (.recursive ts bs)))
    (hj : Elaboration.Installed b.world s ⟨span, .value (.recursive ts bs)⟩ p) :
    ∃ (w v : World) (f : Extension v b.world), w.rules = some r ∧ Standard w.frame ∧
      Declares r.target w s ⟨span, .value (.recursive ts bs)⟩ p f.reductFrame := by
  obtain ⟨w, v, f, rules, st, hd | ⟨_, _, _, _, _, _, bad, _⟩ | ⟨_, _, _, _, _, bad, _⟩⟩ := installed b hj only
  · exact ⟨w, v, f, rules, st, hd⟩
  · cases bad
  · cases bad

theorem declaredIn {path ts bs}
    (only : Governed r (.value (.recursive ts bs)))
    (ho : Elaboration.InSources inputs path (.value (.recursive ts bs)))
    (ht : Elaboration.selected r.target ts = true) :
    ∃ (s : Elaboration.Scope) (span : Surface.Span) (p : Elaboration.Publication)
      (w v : World) (f : Extension v b.world), s.path = path ∧ w.rules = some r ∧ Standard w.frame ∧
      Declares r.target w s ⟨span, .value (.recursive ts bs)⟩ p
        f.reductFrame := by
  obtain ⟨s, span, p, hp, _, hj⟩ := b.adapted ho ht rfl
  obtain ⟨w, v, f, rules, st, hd⟩ := declaredAt b only hj
  exact ⟨s, span, p, w, v, f, hp, rules, st, hd⟩

theorem requestedIn {path ts name auto}
    (only : Governed r (.directive (.termination ts name auto)))
    (ho : Elaboration.InSources inputs path (.directive (.termination ts name auto)))
    (ht : Elaboration.selected r.target ts = true) :
    ∃ (s : Elaboration.Scope) (span : Surface.Span) (p : Elaboration.Publication)
      (w v : World) (f : Extension v b.world), s.path = path ∧
      Requested r.target w.frame s ⟨span, .directive (.termination ts name auto)⟩ p
        f.reductFrame := by
  obtain ⟨s, span, p, hp, _, hj⟩ := b.adapted ho ht rfl
  obtain ⟨w, v, f, _, _, (hg | hc | ho | hr | hn | hs | ha | it) | hd | hi⟩ := installed b hj only
  · obtain ⟨_, _, _, _, _, _, bad, _⟩ := hg
    cases bad
  · obtain ⟨_, _, _, _, _, bad, _⟩ := hc
    cases bad
  · obtain ⟨_, ⟨_, _, _, _, bad, _⟩, _⟩ := ho
    cases bad
  · obtain ⟨_, _, _, bad, _⟩ := hr
    cases bad
  · obtain ⟨_, _, _, bad, _⟩ := hn
    cases bad
  · obtain ⟨_, _, _, bad, _⟩ := hs
    cases bad
  · obtain ⟨_, _, _, bad, _⟩ := ha
    cases bad
  · obtain ⟨_, ⟨_, _, _, bad, _⟩, _⟩ := it
    cases bad
  · exact ⟨s, span, p, w, v, f, hp, hd⟩
  · obtain ⟨_, _, _, _, _, bad, _⟩ := hi
    cases bad

end Silmaril.Logic.Lem.Recursion.Source.Proofs
