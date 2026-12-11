module

public import Silmaril.Logic.Lem.Core.Institution.Defs
public import Silmaril.Logic.Inst.Thms

/-! # Specializing Lem into a family of existing rooms

A layout chooses a target room. Bindings link its vocabulary to a fragment.
One source model induces all the component models, at all pointed assignments.
The target can express any sentence of any component, including sentences
outside the compiler image. -/

@[expose] public section

namespace Silmaril.Logic.Lem.Targets

open CategoryTheory Core
open Silmaril.Logic.Institution (Room)

universe u v

/-- Renaming affects the linkage, leaving the component vocabulary fixed. -/
structure Family where
  Layout : Nat → Type
  room : ∀ {n}, Layout n → Room.{0, u, v}
  Bind : ∀ {n}, Fragment → Layout n → Type
  rename : ∀ {n F G} {l : Layout n}, Hom F G → Bind F l → Bind G l
  rename_id : ∀ {n F} {l : Layout n} (b : Bind F l), rename (Hom.id F) b = b
  rename_comp : ∀ {n F G H} {l : Layout n} (f : Hom F G) (g : Hom G H) (b : Bind F l),
    rename (Hom.comp f g) b = rename g (rename f b)
  induce : ∀ {n F} {l : Layout n}, Bind F l → Interpretation F → TyEnv n → (room l).Mod
  induce_rename : ∀ {n F G} {l : Layout n} (f : Hom F G) (b : Bind F l) (M : Interpretation G) δ,
    induce (rename f b) M δ = induce b (M.reduct f) δ

namespace Family

variable (T : Family.{u, v}) {F G : Fragment}

structure Assertion (F : Fragment) where
  params : Nat
  layout : T.Layout params
  binding : T.Bind F layout
  sentence : (T.room layout).Sen

def map (f : Hom F G) (p : T.Assertion F) : T.Assertion G :=
  ⟨p.params, p.layout, T.rename f p.binding, p.sentence⟩

/-- Satisfaction is computed solely by the component room. -/
def holds (M : Interpretation F) (p : T.Assertion F) : Prop :=
  ∀ δ, (T.room p.layout).Sat (T.induce p.binding M δ) p.sentence

def plain : Silmaril.Inst.Plain Fragment where
  Sen := T.Assertion
  map := T.map
  map_id F p := congrArg (Assertion.mk p.params p.layout · p.sentence) (T.rename_id p.binding)
  map_comp f g p :=
    congrArg (Assertion.mk p.params p.layout · p.sentence) (T.rename_comp f g p.binding)
  Mod := Interpretation
  reduct := Interpretation.reduct
  reduct_id _ _ := rfl
  reduct_comp _ _ _ := rfl
  Sat := T.holds
  sat_map f M p := by simp only [holds, map, T.induce_rename]

abbrev institution := T.plain.toInst

def atBinding {n : Nat} {l : T.Layout n} (b : T.Bind F l) (s : (T.room l).Sen) :
    T.Assertion F := ⟨n, l, b, s⟩

/-- Every component model has the same theory as a whole induced family.
One source interpretation must work for all sentences simultaneously. -/
def CoversTheories {n : Nat} {l : T.Layout n} (b : T.Bind F l) : Prop :=
  ∀ N : (T.room l).Mod, ∃ M : Interpretation F,
    (T.room l).theoryOf (Set.range (T.induce b M)) = (T.room l).theoryOf {N}

/-- Package a validated natural translation using the standard plain builder. -/
def lower (tr : ∀ {F}, Sentence F → T.Assertion F)
    (natural : ∀ {F G} (f : Hom F G) p, tr (p.map f) = T.map f (tr p))
    (exactSat : ∀ {F} (M : Interpretation F) p, T.holds M (tr p) ↔ p.holds M) :
    Silmaril.Inst.Comorphism Core.institution T.institution :=
  Silmaril.Inst.Comorphism.ofPlain (𝟭 Fragment) (fun _ => tr) (fun _ => id)
    (fun _ => exactSat) natural (fun _ _ => rfl)

theorem lower_modelExpansive (tr : ∀ {F}, Sentence F → T.Assertion F) natural exactSat :
    (T.lower tr natural exactSat).ModelExpansive := fun _ M => ⟨M, rfl⟩

end Family
end Silmaril.Logic.Lem.Targets
