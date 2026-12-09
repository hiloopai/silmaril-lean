module

public import Silmaril.Machine.MemInterface.Partial.Defs

/-! # Category laws for partial dependent adapters -/

public section

namespace Silmaril.Proofs.Machine.MemInterface.Partial

open CategoryTheory Silmaril.Machine.MemInterface
open Interface (PartialHom)
open Interface.PartialHom

universe uCmd uReply vCmd vReply wCmd wReply xCmd xReply

variable {A : Interface.{uCmd, uReply}} {B : Interface.{vCmd, vReply}}
variable {C : Interface.{wCmd, wReply}} {D : Interface.{xCmd, xReply}}

theorem id_comp (f : PartialHom A B) : (identity A).comp f = f := by
  apply PartialHom.ext
  · simp [comp, identity, ofHom]
  · intro c d b a
    constructor
    · rintro ⟨c', a', ⟨hc, ha⟩, hf⟩
      change c' = c at hc
      subst c'
      change a' = a at ha
      exact ha ▸ hf
    · exact fun hf => ⟨c, a, ⟨rfl, rfl⟩, hf⟩

theorem comp_id (f : PartialHom A B) : f.comp (identity B) = f := by
  apply PartialHom.ext
  · simp [comp, identity, ofHom]
  · intro c d b a
    constructor
    · rintro ⟨d', b', hf, ⟨hd, hb⟩⟩
      change d = d' at hd
      subst d'
      change b = b' at hb
      exact hb.symm ▸ hf
    · exact fun hf => ⟨d, b, hf, ⟨rfl, rfl⟩⟩

/-- Either bracketing uses the same two intermediate commands and
the same replies at those indices. -/
theorem comp_assoc (f : PartialHom A B) (g : PartialHom B C) (h : PartialHom C D) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  apply PartialHom.ext
  · intro _ _
    exact ⟨fun ⟨e, ⟨d, hf, hg⟩, hh⟩ => ⟨d, hf, e, hg, hh⟩,
           fun ⟨d, hf, e, hg, hh⟩ => ⟨e, ⟨d, hf, hg⟩, hh⟩⟩
  · intro _ _ _ _
    exact ⟨fun ⟨e, rC, ⟨d, rB, hf, hg⟩, hh⟩ => ⟨d, rB, hf, e, rC, hg, hh⟩,
           fun ⟨d, rB, hf, e, rC, hg, hh⟩ => ⟨e, rC, ⟨d, rB, hf, hg⟩, hh⟩⟩

theorem ofHom_homComp (f : Interface.Hom A B) (g : Interface.Hom B C) :
    ofHom (f.comp g) = (ofHom f).comp (ofHom g) := by
  apply PartialHom.ext
  · simp [ofHom, comp, Interface.Hom.comp]
  · intro c e rC rA
    constructor
    · rintro ⟨he, ha⟩
      subst e
      exact ⟨f.cmdMap c, g.replyMap (f.cmdMap c) rC, ⟨rfl, ha⟩, ⟨rfl, rfl⟩⟩
    · rintro ⟨d, rB, ⟨hd, ha⟩, ⟨he, hb⟩⟩
      subst d e rB
      exact ⟨rfl, ha⟩

end Silmaril.Proofs.Machine.MemInterface.Partial
