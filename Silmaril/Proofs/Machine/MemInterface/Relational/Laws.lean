module

public import Silmaril.Machine.MemInterface.Relational.Defs

/-! # Composition and total graphs for relational interface adapters -/

public section

namespace Silmaril.Proofs.Machine.MemInterface.Relational

open Silmaril.Machine.MemInterface Interface Interface.RelHom CategoryTheory

universe uCmd uReply vCmd vReply wCmd wReply xCmd xReply

variable {A : Interface.{uCmd, uReply}} {B : Interface.{vCmd, vReply}}
variable {C : Interface.{wCmd, wReply}} {D : Interface.{xCmd, xReply}}

theorem id_comp (R : RelHom A B) : (Interface.RelHom.id A).comp R = R := by
  apply Interface.RelHom.ext
  · simp [comp, Interface.RelHom.id, ofHom]
  · intro c d b a
    constructor
    · rintro ⟨c', a', ⟨hc, ha⟩, h⟩
      subst c'
      change a' = a at ha
      exact ha ▸ h
    · exact fun h => ⟨c, a, ⟨rfl, rfl⟩, h⟩

theorem comp_id (R : RelHom A B) : R.comp (Interface.RelHom.id B) = R := by
  apply Interface.RelHom.ext
  · simp [comp, Interface.RelHom.id, ofHom]
  · intro c d b a
    constructor
    · rintro ⟨d', b', h, ⟨hd, hb⟩⟩
      subst d
      change b = b' at hb
      exact hb.symm ▸ h
    · exact fun h => ⟨d, b, h, ⟨rfl, rfl⟩⟩

theorem comp_assoc (R : RelHom A B) (S : RelHom B C) (T : RelHom C D) :
    (R.comp S).comp T = R.comp (S.comp T) := by
  apply Interface.RelHom.ext
  · intro c f
    exact ⟨fun ⟨e, ⟨d, hR, hS⟩, hT⟩ => ⟨d, hR, e, hS, hT⟩,
           fun ⟨d, hR, e, hS, hT⟩ => ⟨e, ⟨d, hR, hS⟩, hT⟩⟩
  · intro c f rD rA
    exact ⟨fun ⟨e, rC, ⟨d, rB, hR, hS⟩, hT⟩ => ⟨d, rB, hR, e, rC, hS, hT⟩,
           fun ⟨d, rB, hR, e, rC, hS, hT⟩ => ⟨e, rC, ⟨d, rB, hR, hS⟩, hT⟩⟩

theorem ofHom_homComp (f : Interface.Hom A B) (g : Interface.Hom B C) :
    ofHom (f.comp g) = (ofHom f).comp (ofHom g) := by
  apply Interface.RelHom.ext
  · simp [comp, ofHom, Interface.Hom.comp]
  · intro c e rC rA
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨f.cmdMap c, g.replyMap _ rC, ⟨rfl, h⟩, ⟨rfl, rfl⟩⟩
    · rintro ⟨d, rB, ⟨rfl, hf⟩, ⟨rfl, hg⟩⟩
      exact ⟨rfl, (congrArg (f.replyMap c) hg).trans hf⟩

theorem eq_of_ofHom_le {f g : Hom A B} (h : ofHom f ≤ ofHom g) : f = g := by
  apply Hom.ext_of_eq (fun c => h.1 c (f.cmdMap c) rfl)
  intro c r
  obtain ⟨_, hr⟩ := h.2 c (f.cmdMap c) r (f.replyMap c r) ⟨rfl, rfl⟩
  exact hr.symm

end Silmaril.Proofs.Machine.MemInterface.Relational
