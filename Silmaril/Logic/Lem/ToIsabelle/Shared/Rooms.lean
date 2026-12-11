module

public import Silmaril.Logic.Lem.ToIsabelle.Shared.Translation

/-! # A corridor from the checked jobs to a single native signature -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Shared
open Core CategoryTheory
open Elaboration (Build)
open Development (Contract)
open Institution (Room Corridor)

variable {t reg w fs} (b : Build t reg w fs) (C : Contract w.frag)

/-- Before imposing the defining equations, only the initial vocabulary is constrained. -/
abbrev Candidate := {M : Interpretation b.world.frag // M.reduct b.files.extension.hom ∈ C.admitted}

def room : Room.{0, 1, 1} where
  Sen := Site b
  Mod := Cat.of (Discrete (Candidate b C))
  Sat M i := Lem.ToHOL.family.holds M.as.val i.val.2.source

variable {b} (g : Ground b) [DecidableEq (Ref b.world.frag 0)]

/-- With the background carriers fixed, only the used input addresses may
change. No condition is imposed on the meaning of a definition or goal. -/
def FreeOn (base : Interpretation b.world.frag) : Prop :=
  ∀ K : @Model base.types w.frag,
    (∀ s c δ, (∀ r ∈ occurrences g, ⟨s, b.files.extension.hom s c, δ⟩ ≠ address base.types r) →
      K s c δ = base.terms s (b.files.extension.hom s c) δ) → ⟨base.types, K⟩ ∈ C.admitted

/-- Structural conditions for reading *every* model of the native signature.
With no opaque atoms, Boolean, natural and full function types have canonical bijections. -/
structure Readback where
  base : Interpretation b.world.frag
  free : FreeOn C g base
  separate : Separated base.types (occurrences g)
  types : (layout g).types = []

namespace Readback
variable {C g} (a : Readback C g) (N : HOLLight.Model.{0} (layout g).sig)

def atoms : Lem.ToHOL.AtomEquiv a.base.types (layout g) Fin.elim0 N :=
  fun _ h => False.elim (List.not_mem_nil (a.types ▸ h))

noncomputable def read : Candidate b C :=
  let M := decode (binding g) a.base.terms (a.atoms N)
  ⟨⟨_, M⟩, a.free _ (fun _ _ _ h =>
    decode_miss _ _ _ (fun r hr => h r (List.mem_dedup.mp hr)))⟩

noncomputable def represents : Lem.ToHOL.Representation (binding g) (a.read N).val.terms Fin.elim0 N :=
  representation _ _ (a.atoms N) (List.nodup_dedup _)
    (a.separate.mono (fun _ h => List.mem_dedup.mp h))

noncomputable def corridor : room b C ⟶ Institution.Metatheory.HOL.room.{0} (layout g).sign where
  sen := sequent g
  mod := Discrete.functor (fun M => Discrete.mk (a.read M))
  sat M i := sat_iff g (a.represents M.as) i

/-- Expansion preserves the entire observable fragment; unused assignments
in the reduct need not equal the original model. -/
theorem expansive : Corridor.ElemExpansive a.corridor := by
  intro M
  exact ⟨.mk ((binding g).model M.as.val.terms Fin.elim0), fun i =>
    (a.corridor.sat _ i).symm.trans (sat_iff g ((binding g).representation M.as.val.terms Fin.elim0) i)⟩

/-- Use the established HOL sequent comorphism into the HOL.thy fragment of Pure. -/
noncomputable def native : room b C ⟶ (Isabelle.rooms.{0} Isabelle.HOL.Native.theory).obj (layout g).sign :=
  a.corridor ≫ Isabelle.Logics.HOL.fromNative.ρ.app (layout g).sign

theorem native_expansive : Corridor.ElemExpansive a.native :=
  a.expansive.comp (Corridor.ModelExpansive.elemExpansive (Isabelle.Logics.HOL.modelExpansive (layout g).sign))

end Readback
end Silmaril.Logic.Lem.ToIsabelle.Shared
