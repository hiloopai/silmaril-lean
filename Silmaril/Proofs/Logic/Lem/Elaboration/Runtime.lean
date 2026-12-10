module

public import Silmaril.Logic.Lem.Elaboration.World.Defs
import Silmaril.Logic.Lem.Core.Thms

public section
namespace Silmaril.Logic.Lem.Elaboration.Proofs
open Core

variable {u v : World}

theorem runtimeAt {D : TypeModel} (f : Extension u v) (h : u.types = D) :
    @Model.reduct D _ _ f.hom (v.runtimeAt (f.types_eq.trans h)) = u.runtimeAt h := by
  induction f with
  | id | note => rfl
  | add | install => cases h; rfl
  | comp e f ih ig =>
    exact (congrArg (@Model.reduct D _ _ e.hom) (ig (e.types_eq.trans h))).trans (ih h)

theorem notes {r : Rules} (f : Extension u v) (hr : u.rules = some r) :
    ∃ ns, v.notesFor (f.rules_eq.trans hr) = ns ++ u.notesFor hr := by
  induction f with
  | id | add | install => exact ⟨[], rfl⟩
  | note w n => exact ⟨[cast (congrArg NoteType hr) n], rfl⟩
  | comp f g ih ig =>
    obtain ⟨as, ha⟩ := ih hr
    obtain ⟨bs, hb⟩ := ig (f.rules_eq.trans hr)
    exact ⟨bs ++ as, by rw [hb, ha, List.append_assoc]⟩

theorem saves (w : World) (k : Key) (s : Scheme) (t : Body w.frag s) :
    ∃ c, (w.extend k s t).bodyAt k = some c ∧
      c.expansion = ⟨s, t.map Hom.left⟩ := by
  simp only [World.extend]
  exact ⟨_, rfl, rfl⟩

theorem body {x : Key} (f : Extension u v) (b : SavedBody u.runtime u.lookup x)
    (h : u.bodyAt x = some b) :
    ∃ c, v.bodyAt x = some c ∧ c.expansion = b.expansion.map f.hom := by
  induction f with
  | id | note => exact ⟨b, h, congrArg (Sigma.mk b.scheme) (Term.map_id b.term).symm⟩
  | add w k _ _ fresh =>
    have ne : x ≠ k := by
      intro eq
      subst x
      have g := b.found
      rw [fresh] at g
      cases g
    simp only [World.extend, dite_eq_right ne, h, Option.map_some]
    exact ⟨_, rfl, rfl⟩
  | install w p _ =>
    have hn : p.names x = none := by
      cases hc : p.names x with
      | none => rfl
      | some c =>
        have g := b.found
        rw [p.fresh x c hc] at g
        cases g
    simp only [World.install, dite_eq_left hn, h, Option.map_some]
    exact ⟨_, rfl, rfl⟩
  | comp f g ih ig =>
    obtain ⟨c, hc, eq⟩ := ih b h
    obtain ⟨d, hd, deq⟩ := ig c hc
    refine ⟨d, hd, ?_⟩
    rw [deq, eq]
    simp only [Extension.hom, Expansion.map, Term.map_comp]

end Silmaril.Logic.Lem.Elaboration.Proofs
