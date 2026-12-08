module

public import Silmaril.Machine.RegisterFragment.Transport.Defs

/-!
# Proofs: relational transport and relators along effect embeddings

Restated in `Silmaril/Machine/RegisterFragment/Transport/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.RegisterFragment.Transport

open CategoryTheory
open Silmaril.Machine
open Silmaril.Machine.RegisterFragment

universe u

variable {M : Type u → Type u} [Functor M] [LawfulFunctor M]

theorem toSim_eq_toSim_iff (L : Relator M) {X Y : Frag M} (f g : X ⟶ Y) :
    f.toSim L = g.toSim L ↔ f.reindex = g.reindex ∧ f.frame.get = g.frame.get := by
  constructor
  · intro h
    have hi := congrArg SimHom.inst h
    have hs := congrArg SimHom.state h
    exact ⟨funext fun j => (congrFun (congrFun hi j) (g.reindex j)).mpr rfl,
      funext fun s => (congrFun (congrFun hs s) (g.frame.get s)).mpr rfl⟩
  · rintro ⟨hr, hg⟩
    refine SimHom.ext ?_ ?_
    · show (fun j i => f.reindex j = i) = fun j i => g.reindex j = i
      rw [hr]
    · show (fun s r => f.frame.get s = r) = fun s r => g.frame.get s = r
      rw [hg]

/-! ## A frame that `get` does not determine -/

/-- One register. -/
def one : Frag Id := ⟨Unit, Bool, fun _ b => b⟩

/-- Two registers; the step changes nothing. -/
def two : Frag Id := ⟨Unit, Bool × Bool, fun _ s => s⟩

/-- Reads the first register like `RegisterFrame.fst`, but writing it also flips the second
register whenever the first changes. -/
def twisted : RegisterFrame (Bool × Bool) Bool where
  get p := p.1
  put p r := (r, xor p.2 (xor p.1 r))
  get_put _ _ := rfl
  put_get := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
  put_put := by rintro ⟨a, b⟩ r r'; cases a <;> cases b <;> cases r <;> cases r' <;> rfl

/-- `one` framed in `two` by the first projection. -/
def homFst : one ⟶ two :=
  Frag.Hom.mk' (fun _ => ()) (RegisterFrame.fst Bool Bool) fun _ s =>
    ((RegisterFrame.fst Bool Bool).put_get s).symm

/-- `one` framed in `two` by `twisted`. -/
def homTwisted : one ⟶ two :=
  Frag.Hom.mk' (fun _ => ()) twisted fun _ s => (twisted.put_get s).symm

theorem transport_not_faithful : ¬ (SimCat.transport (M := Id.{0}) Relator.id).Faithful := by
  intro hf
  have key : (SimCat.transport Relator.id).map homFst.op =
      (SimCat.transport Relator.id).map homTwisted.op := rfl
  have h : homFst = homTwisted := Quiver.Hom.op_inj (hf.map_injective key)
  have := congrArg (fun f : one ⟶ two => f.frame.put (false, false) true) h
  have h2 : ((true, false) : Bool × Bool) = (true, true) := this
  exact absurd h2 (by decide)

/-! ## Relators along the edges -/

theorem idSet_preserves : EffectMap.idSet.Preserves Relator.id Relator.set := by
  intro _ _ R x y h a ha
  exact ⟨y, rfl, (Set.mem_singleton_iff.mp ha) ▸ h⟩

theorem idSet_reflects : EffectMap.idSet.Reflects Relator.id Relator.set := by
  intro _ _ R x y h
  obtain ⟨b, hb, hr⟩ := h x rfl
  exact (Set.mem_singleton_iff.mp hb) ▸ hr

theorem optionSet_preserves : EffectMap.optionSet.Preserves Relator.option Relator.set := by
  intro _ _ R x y h a ha
  cases x with
  | none => exact absurd (show (none : Option _) = some a from ha) nofun
  | some a' =>
    cases y with
    | none => exact (h : False).elim
    | some b => exact ⟨b, rfl, (Option.some.inj ha) ▸ h⟩

theorem optionSet_not_reflects :
    ¬ (EffectMap.optionSet.{u}).Reflects Relator.option Relator.set := by
  intro h
  exact h (fun _ _ => True) none (some PUnit.unit)
    (fun a ha => absurd (show (none : Option PUnit) = some a from ha) nofun)

theorem ubSetUB_preserves :
    EffectMap.ubSetUB.Preserves Relator.ub (Relator.comp Relator.set Relator.ub) := by
  intro _ _ R x y h a ha
  exact ⟨y, rfl, (Set.mem_singleton_iff.mp ha) ▸ h⟩

theorem ubSetUB_reflects :
    EffectMap.ubSetUB.Reflects Relator.ub (Relator.comp Relator.set Relator.ub) := by
  intro _ _ R x y h
  obtain ⟨b, hb, hr⟩ := h x rfl
  exact (Set.mem_singleton_iff.mp hb) ▸ hr

theorem setSetUB_preserves :
    EffectMap.setSetUB.Preserves Relator.set (Relator.comp Relator.set Relator.ub) := by
  rintro _ _ R X Y h _ ⟨a, ha, rfl⟩
  obtain ⟨b, hb, hr⟩ := h a ha
  exact ⟨UB.ok b, ⟨b, hb, rfl⟩, hr⟩

theorem setSetUB_reflects :
    EffectMap.setSetUB.Reflects Relator.set (Relator.comp Relator.set Relator.ub) := by
  intro _ _ R X Y h a ha
  obtain ⟨_, ⟨b, hb, rfl⟩, hr⟩ := h (UB.ok a) ⟨a, ha, rfl⟩
  exact ⟨b, hb, hr⟩

/-! ## The embedding diamond -/

omit [LawfulFunctor M] in
theorem effectMap_ext {N : Type u → Type u} [Functor N] {η θ : EffectMap M N}
    (h : ∀ {α : Type u} (x : M α), η.app x = θ.app x) : η = θ := by
  obtain ⟨a, _⟩ := η
  obtain ⟨b, _⟩ := θ
  have : @a = @b := by
    funext α x
    exact h x
  subst this
  rfl

theorem idUB_comp_ubSetUB :
    EffectMap.idUB.comp EffectMap.ubSetUB = EffectMap.idSet.comp EffectMap.setSetUB :=
  effectMap_ext fun x => congrArg Functor.Comp.mk (Set.image_singleton (f := UB.ok) (a := x)).symm

theorem idOption_comp_optionSet : EffectMap.idOption.comp EffectMap.optionSet = EffectMap.idSet :=
  effectMap_ext fun _ => Set.ext fun _ => ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩

theorem blocked_ne_ub {α : Type u} :
    (EffectMap.optionSet.comp EffectMap.setSetUB).app (none : Option α) ≠
      EffectMap.ubSetUB.app (UB.ub : UB α) := by
  intro h
  have hm : (UB.ub : UB α) ∈ (EffectMap.ubSetUB.app (UB.ub : UB α)).run := rfl
  rw [← h] at hm
  obtain ⟨a, ha, _⟩ := hm
  exact nomatch ha

end Silmaril.Proofs.Machine.RegisterFragment.Transport
