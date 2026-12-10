module

public import Silmaril.Logic.Isabelle.HOL.Native.Thms

@[expose] public section

/-! # The HOL presentation and its sublanguage of native sequents -/

namespace Silmaril.Logic.Isabelle.Logics.HOL

open CategoryTheory Institution
open Institution.Metatheory (HolSig)
open Isabelle.HOL (translate)

universe u

abbrev axioms := Isabelle.HOL.Native.theory

abbrev inst := family.{u}.obj axioms

/-- The independent standard HOL sequent semantics. -/
abbrev native : CoIns.{0, 0, 0, u + 1, u + 1} := Metatheory.HOL.logic.{u}.toInst

/-- Extend the four-rule comparison by the extra supported HOL.thy schemas. -/
noncomputable def fromNative : native.{u} ⟶ inst.{u} :=
  (show native.{u} ⟶ Isabelle.HOL.inst.{u} from Isabelle.HOL.fromHOL) ≫
    family.{u}.map (homOfLE Isabelle.HOL.Native.includes)

/-- Keep the whole ambient model category. Only the sentences are restricted. -/
def room (S : HolSig) : Room.{0, u + 1, u + 1} where
  Sen := ↥(Set.range (@translate S))
  Mod := ((rooms.{u} axioms).obj S).Mod
  Sat M p := ((rooms.{u} axioms).obj S).Sat M p.val

def corridor {S T : HolSig} (f : S ⟶ T) : room.{u} S ⟶ room.{u} T where
  sen p := ⟨Pure.Sentence.map f.le p.val, by
    obtain ⟨s, hs⟩ := p.property
    exact ⟨s.map f.le, congrArg (Pure.Sentence.map f.le) hs⟩⟩
  mod := ((rooms axioms).map f).mod
  sat M p := ((rooms axioms).map f).sat M p.val

def sequentRooms : HolSig ⥤ Room.{0, u + 1, u + 1} where
  obj := room
  map := corridor
  map_id S := by
    have h := congrArg Corridor.mod ((rooms.{u} axioms).map_id S)
    exact Room.hom_ext rfl h
  map_comp f g := by
    have h := congrArg Corridor.mod ((rooms.{u} axioms).map_comp f g)
    exact Room.hom_ext rfl h

abbrev fragment : CoIns.{0, 0, 0, u + 1, u + 1} := { Sign := HolSig, I := sequentRooms }

def inclusion : fragment.{u} ⟶ inst.{u} where
  Φ := 𝟭 HolSig
  ρ :=
    { app _ := { sen := Subtype.val, mod := 𝟭 _, sat _ _ := Iff.rfl }
      naturality _ _ _ := Room.hom_ext rfl rfl }

def expand {S : HolSig} (M : HOLLight.Model.{u} S.sig) : (room.{u} S).Mod :=
  AxiomFamily.model Pure.inst.{u} axioms S (Discrete.mk (Isabelle.HOL.expand M))
    (Isabelle.HOL.Native.expand_models M)

end Silmaril.Logic.Isabelle.Logics.HOL
