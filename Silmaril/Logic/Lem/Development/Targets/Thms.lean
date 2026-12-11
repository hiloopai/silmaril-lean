module

public import Silmaril.Logic.Lem.Development.Targets.Defs
import Silmaril.Proofs.Logic.Lem.Development.Targets

/-! # Consequence on the models admitted by a development -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development.Target

open Core
open Silmaril.Inst (Comorphism)

universe u v

variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} (c : Comorphism Core.institution B)
  (S : Signature)

/-- Only models of this presentation need target expansions. -/
theorem expansive_iff : ((lower c).ρ.app S).ModelExpansive ↔
    S.contract.admitted ⊆ Set.range (c.mod S.frag) :=
  ⟨fun h M hm => (h ⟨M, hm⟩).elim fun N he => ⟨N.val, congrArg Subtype.val he⟩,
   fun h M => (h M.property).elim fun N he => ⟨⟨N, he.symm ▸ M.property⟩, Subtype.ext he⟩⟩

theorem expansive (hc : c.ModelExpansive) : (lower c).ModelExpansive :=
  fun S => (expansive_iff c S).mpr fun M _ => hc S.frag M

variable (ps : Set (Sentence S.frag)) (q : Sentence S.frag)

theorem entails_iff (cover : S.contract.admitted ⊆ Set.range (c.mod S.frag)) :
    (Development.plain.room S).Entails ps q ↔
      ((plain c).room S).Entails (c.sen S.frag '' ps) (c.sen S.frag q) :=
  ((lower c).ρ.app S).entails_map_iff ((expansive_iff c S).mpr cover) ps q

/-- An ambient target proof may use extra facts, provided the source
premise models have simultaneous expansions validating those facts. -/
theorem borrow {A : Set (B.Sen (c.sig S.frag))}
    (cover : ∀ M : S.Model, (∀ p ∈ ps, p.holds M.val) →
      ∃ N ∈ (B.I.obj (c.sig S.frag)).modelsOf A, c.mod S.frag N = M.val)
    (h : (B.I.obj (c.sig S.frag)).Entails (A ∪ c.sen S.frag '' ps) (c.sen S.frag q)) :
    (Development.plain.room S).Entails ps q :=
  Proofs.borrow c S ps q cover h

end Silmaril.Logic.Lem.Development.Target
