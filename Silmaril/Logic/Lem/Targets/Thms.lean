module

public import Silmaril.Logic.Lem.Targets.Defs
public import Silmaril.Logic.Consequence.Institution.Defs
import Silmaril.Proofs.Logic.Lem.Targets.Coverage

/-! # Validating a specialization and composing it with room translations -/

@[expose] public section

namespace Silmaril.Logic.Lem.Targets

open CategoryTheory Core
open Silmaril.Logic.Institution (Room)

universe u v w z

/-- At one induced model, check value agreement on target environments.
The environment pullback must cover every source environment. The target
value carrier and truth predicate need only agree on encoded Booleans. -/
theorem validateAt {tm : TypeModel} {F : Fragment} (M : Model F) {n d : Nat} (δ : TyEnv n)
    {Γ : Ctx n d} (p : Term F Γ .bool) {R : Room.{0, u, v}} (N : R.Mod) (s : R.Sen)
    {E : Type w} {B : Type z} (read : E → B) (truth : B → Prop)
    (sat : R.Sat N s ↔ ∀ e, truth (read e))
    (pull : E → Env δ Γ) (onto : Function.Surjective pull) (encode : Bool → B)
    (bool : ∀ b, truth (encode b) ↔ b = true)
    (agree : ∀ e, read e = encode (p.eval M δ (pull e))) :
    R.Sat N s ↔ ∀ ρ, p.eval M δ ρ = true := by
  refine sat.trans ((forall_congr' fun e =>
    (iff_of_eq (congrArg truth (agree e))).trans (bool _)).trans ?_)
  exact ⟨fun h ρ => (onto ρ).elim fun e he => he ▸ h e, fun h e => h (pull e)⟩

namespace Family

variable (T : Family.{u, v}) {F : Fragment} {n : Nat} {l : T.Layout n}

/-- A consequence valid in all component models works simultaneously in
every induced model, with the same binding for premises and conclusion. -/
theorem entails_at (b : T.Bind F l) {Γ : Set (T.room l).Sen} {s : (T.room l).Sen}
    (h : (T.room l).Entails Γ s) :
    (T.plain.room F).Entails (T.atBinding b '' Γ) (T.atBinding b s) :=
  fun M hM δ => h (T.induce b M δ) fun p hp => hM _ ⟨p, hp, rfl⟩ δ

/-- A consequence translation between the existing list systems, even when
the source and target model categories live in different universes. -/
def specialize (b : T.Bind F l) :
    Silmaril.Consequence.Translation (Silmaril.Consequence.roomSeq (T.room l))
      (Silmaril.Consequence.roomSeq (T.plain.room F)) :=
  ⟨List.map (T.atBinding b), T.atBinding b,
    fun _ _ h M hM δ => h (T.induce b M δ) fun _ hp => hM _ (List.mem_map_of_mem hp) δ⟩

/-- Realizing every constant family suffices for theory coverage. -/
theorem coversTheories_of_constant {b : T.Bind F l}
    (lift : ∀ N : (T.room l).Mod, ∃ M, ∀ δ, T.induce b M δ = N) : T.CoversTheories b := by
  have : Nonempty (TyEnv n) := ⟨fun _ => ⟨Unit, ()⟩⟩
  exact fun N => (lift N).imp fun _ h => congrArg (T.room l).theoryOf (Set.range_eq_singleton h)

theorem entails_at_iff {b : T.Bind F l} (cover : T.CoversTheories b)
    (Γ : Set (T.room l).Sen) (s : (T.room l).Sen) :
    (T.room l).Entails Γ s ↔ (T.plain.room F).Entails (T.atBinding b '' Γ) (T.atBinding b s) :=
  ⟨T.entails_at b, Proofs.reflects_at T cover Γ s⟩

variable (R : ∀ {n}, T.Layout n → Room.{0, u, v})
  (expand : ∀ {n} (l : T.Layout n), (T.room l).Mod → (R l).Mod)

/-- Postprocess each component with a chosen model expansion. -/
def expanded : Family.{u, v} where
  Layout := T.Layout
  room := R
  Bind := T.Bind
  rename := T.rename
  rename_id := T.rename_id
  rename_comp := T.rename_comp
  induce := fun {_ _ l} b M δ => expand l (T.induce b M δ)
  induce_rename := fun f b M δ => congrArg (expand _) (T.induce_rename f b M δ)

variable (c : ∀ {n} (l : T.Layout n), T.room l ⟶ R l)
  (sectionOnImage : ∀ {n F} {l : T.Layout n} (b : T.Bind F l) M δ,
    (c l).mod.obj (expand l (T.induce b M δ)) = T.induce b M δ)

/-- Only the induced models need to reduce back exactly. -/
def post : Silmaril.Inst.Comorphism T.institution (T.expanded R expand).institution :=
  Silmaril.Inst.Comorphism.ofPlain (𝟭 Fragment)
    (fun _ p => ⟨p.params, p.layout, p.binding, (c p.layout).sen p.sentence⟩) (fun _ => id)
    (fun _ M p => forall_congr' fun δ =>
      ((c p.layout).sat (expand p.layout (T.induce p.binding M δ)) p.sentence).trans
        (iff_of_eq (congrArg ((T.room p.layout).Sat · p.sentence) (sectionOnImage p.binding M δ))))
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem post_modelExpansive : (T.post R expand c sectionOnImage).ModelExpansive :=
  fun _ M => ⟨M, rfl⟩

end Family
end Silmaril.Logic.Lem.Targets
