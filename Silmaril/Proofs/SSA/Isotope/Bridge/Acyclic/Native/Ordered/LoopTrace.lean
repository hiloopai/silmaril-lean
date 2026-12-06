module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LoopTrace.Defs
public import Silmaril.Semantics.ElgotMonads.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Dispatcher.Singleton.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.FreeCodes.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Categorical.Thms
import Silmaril.Raw.SSA.Isotope.LetIter.ProofRelevant.Semantics.Agreement.Iteration

/-! # Proofs: contextual-loop adequacy in the canonical trace model -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Semantics.NondeterministicTrace
open LambdaSSA.Semantics.Categorical
open LambdaSSA.Semantics.Categorical.SingletonDispatcher (denoteSingleCfg caseWithContext_inr labelAppendSplit_zero
  labelInject_payload payload_labelInject)
open LetIter.Semantics.Categorical (TypeModel InstructionModel ofTypeModel)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)
open LetIter.ProofRelevant.Semantics.Categorical (contextualLoop_of bind_of)

set_option backward.isDefEq.respectTransparency false

theorem payload_inject_apply {τ : Type} [TypeFormers τ] (M : TypeModel τ Type) (A : τ) (y : labelObj M [A]) :
    labelInject M 0 (L := [A]) rfl (singletonLabelPayload M A y) = y := by
  have := congrArg (fun f : labelObj M [A] ⟶ labelObj M [A] => f y)
    (LambdaSSA.Semantics.Categorical.SingletonDispatcher.payload_labelInject M A)
  simpa using this

theorem inject_payload_apply {τ : Type} [TypeFormers τ] (M : TypeModel τ Type) (A : τ) (v : M.obj A) :
    singletonLabelPayload M A (labelInject M 0 (L := [A]) rfl v) = v := by
  have := congrArg (fun f : M.obj A ⟶ M.obj A => f v)
    (LambdaSSA.Semantics.Categorical.SingletonDispatcher.labelInject_payload M A)
  simpa using this

section Generic

universe u

variable {W T A B : Type u} [Monoid W]

theorem mem_body (step : A → Tagged W T (B ⊕ A)) (a : A) (s : Except T B ⊕ A) (w : W) :
    (s, w) ∈ Finite.outcomes (Silmaril.Elgot.ExceptT.body step a) ↔
      ∃ x, (x, w) ∈ Tagged.outcomes (step a) ∧ Silmaril.Elgot.ExceptT.distribute x = s := by
  unfold Silmaril.Elgot.ExceptT.body
  rw [Finite.outcomes_bind_pure]
  constructor
  · rintro ⟨⟨x, w'⟩, hx, he⟩
    simp only [Prod.map, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, w), hx, rfl⟩

/-- **Elgot iteration in `Tagged` is exactly finite step traces.** -/
theorem mem_iter_iff_proof (step : A → Tagged W T (B ⊕ A)) (a : A) (e : Except T B) (w : W) :
    (e, w) ∈ Tagged.outcomes (Silmaril.Elgot.iter step a) ↔ LoopRuns step a e w := by
  rw [Tagged.mem_iter]
  constructor
  · intro h
    induction h with
    | done hd =>
      obtain ⟨x, hx, hxe⟩ := (mem_body _ _ _ _).mp hd
      rcases x with t | (b | a') <;> simp [Silmaril.Elgot.ExceptT.distribute] at hxe
      · subst hxe; exact .pend hx
      · subst hxe; exact .exit hx
    | more hm _ ih =>
      obtain ⟨x, hx, hxe⟩ := (mem_body _ _ _ _).mp hm
      rcases x with t | (b | a') <;> simp [Silmaril.Elgot.ExceptT.distribute] at hxe
      subst hxe; exact .back hx ih
  · intro h
    induction h with
    | exit hx => exact .done ((mem_body _ _ _ _).mpr ⟨_, hx, rfl⟩)
    | pend hx => exact .done ((mem_body _ _ _ _).mpr ⟨_, hx, rfl⟩)
    | back hx _ ih => exact .more ((mem_body _ _ _ _).mpr ⟨_, hx, rfl⟩) ih

theorem mem_pure_iff (y : B) (r : Except T B) (v : W) :
    (r, v) ∈ Tagged.outcomes (pure y : Tagged W T B) ↔ r = .ok y ∧ v = 1 := by
  change (r, v) = (Except.ok y, 1) ↔ _
  exact Prod.mk.injEq _ _ _ _ ▸ Iff.rfl

theorem mem_bind_pure_iff {X Y : Type u} (f : X → Y) (p : Tagged W T X) (r : Except T Y) (w : W) :
    (r, w) ∈ Tagged.outcomes (p >>= fun x => pure (f x)) ↔
      (∃ t, r = .error t ∧ (.error t, w) ∈ p.outcomes) ∨ ∃ a, r = .ok (f a) ∧ (.ok a, w) ∈ p.outcomes := by
  rw [Tagged.mem_bind]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨a, u, v, ha, hv, huv⟩
    rw [mem_pure_iff] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact ⟨a, rfl, by rw [← huv, mul_one]; exact ha⟩
  · rintro ⟨a, rfl, ha⟩
    exact ⟨a, w, 1, ha, (mem_pure_iff _ _ _).mpr ⟨rfl, rfl⟩, mul_one w⟩

/-- Runs are invariant under a state encoding with a left inverse. -/
theorem loopRuns_map {X Y : Type u} (q : X → Tagged W T (B ⊕ X)) (p : Y → Tagged W T (B ⊕ Y))
    (g : X → Y) (h : Y → X) (hgh : ∀ y, g (h y) = y)
    (hq : ∀ x, q x = p (g x) >>= fun s => pure (s.map id h)) (x : X) (e : Except T B) (w : W) :
    LoopRuns q x e w ↔ LoopRuns p (g x) e w := by
  constructor
  · intro hr
    induction hr with
    | @exit x b w hx =>
      rw [hq, mem_bind_pure_iff] at hx
      rcases hx with ⟨t, he, _⟩ | ⟨s, he, hs⟩
      · cases he
      · rcases s with b' | y <;> simp [Sum.map] at he
        subst he; exact .exit hs
    | @pend x t w hx =>
      rw [hq, mem_bind_pure_iff] at hx
      rcases hx with ⟨t', he, hs⟩ | ⟨s, he, _⟩
      · cases he; exact .pend hs
      · cases he
    | @back x x' e u v hx _ ih =>
      rw [hq, mem_bind_pure_iff] at hx
      rcases hx with ⟨t, he, _⟩ | ⟨s, he, hs⟩
      · cases he
      · rcases s with b' | y <;> simp [Sum.map] at he
        subst he
        rw [hgh] at ih
        exact .back hs ih
  · intro hr
    generalize hy : g x = y at hr
    induction hr generalizing x with
    | @exit y b w hy' =>
      subst hy
      exact .exit (by rw [hq, mem_bind_pure_iff]; exact .inr ⟨.inl b, rfl, hy'⟩)
    | @pend y t w hy' =>
      subst hy
      exact .pend (by rw [hq, mem_bind_pure_iff]; exact .inl ⟨t, rfl, hy'⟩)
    | @back y y' e u v hy' _ ih =>
      subst hy
      exact .back (a' := h y') (by rw [hq, mem_bind_pure_iff]; exact .inr ⟨.inr y', rfl, hy'⟩)
        (ih (h y') (hgh y'))

end Generic

variable {α : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α (TSig G gsrc gtrg K P src trg a₀)))
local notation "MT" => ofTypeModel (CVal α (TSig G gsrc gtrg K P src trg a₀))


/-- **The one-header loop in the trace model**: run the entry operand, then
iterate the body at the unchanged ambient environment. -/
theorem loop_of_proof [InstructionModel JT MT (TSig G gsrc gtrg K P src trg a₀)] {Γ : VCtx (Ty α)} {A : Ty α}
    {L : LCtx (Ty α)} {a : LambdaSSA.Tm (TSig G gsrc gtrg K P src trg a₀)}
    {p : Region (TSig G gsrc gtrg K P src trg a₀)} (ha : Tm.HasType Γ a A) (hp : Region.HasType (A :: Γ) p (A :: L)) (ρ : ctxObj MT Γ) :
    kof (denoteRegion JT MT (.cfg (fun _ : Fin 1 => A) (.br (ℓ := 0) rfl ha) (fun _ => hp))) ρ =
      kof (denote JT MT ha) ρ >>= fun v => Silmaril.Elgot.iter (fun x =>
        kof (denoteRegion JT MT hp) (ρ, singletonLabelPayload MT A x) >>= fun t =>
          pure ((Types.binaryCoproductIso _ _).hom (labelAppendSplit MT [A] L t)))
        (labelInject MT 0 (L := [A]) rfl v) := by
  have := RegionTypingCoherent.freeCodes (Φ := Σ') JT MT
  rw [denoteSingleCfg MT JT (Region.HasType.br (ℓ := 0) rfl ha) hp]
  have hbr : denoteRegion JT MT (Region.HasType.br (ℓ := 0) (L := A :: L) rfl ha) =
      denote JT MT ha ≫ (JT).map (labelInject MT 0 rfl) :=
    (RegionDenotes.br (h := rfl) (denote_spec JT MT ha)).eq_denote.symm
  rw [hbr, Category.assoc, ← (JT).map_comp, labelAppendSplit_zero, (JT).map_comp, ← Category.assoc,
    caseWithContext_inr]
  change (LetIter.ProofRelevant.Semantics.Categorical.bind JT _ _).of ρ = _
  rw [bind_of (m := CObs α (TSig G gsrc gtrg K P src trg a₀))]
  simp only [Kleisli.Type.comp_of_eq_kleisliRight]
  simp only [Bind.kleisliRight, LawfulMonad.bind_assoc]
  refine congrArg (_ >>= ·) (funext fun v => ?_)
  have hm : ∀ {X Y : Type} (f : X ⟶ Y) (x : X),
      ((JT).map f).of x = (pure (f x) : CObs α (TSig G gsrc gtrg K P src trg a₀) Y) := fun _ _ => rfl
  rw [hm, LawfulMonad.pure_bind]
  refine (contextualLoop_of (m := CObs α (TSig G gsrc gtrg K P src trg a₀)) _ ρ _).trans ?_
  refine congrArg (Silmaril.Elgot.iter · _) (funext fun x => ?_)
  simp only [Bind.kleisliRight, Kleisli.Type.comp_of_eq_kleisliRight, LawfulMonad.bind_assoc]
  erw [hm, LawfulMonad.pure_bind]
  refine congrArg (_ >>= ·) (funext fun t => ?_)
  erw [hm, LawfulMonad.pure_bind]
  rfl

/-- The iterated body is the packet step under the singleton label encoding. -/
theorem iterBody_eq [InstructionModel JT MT (TSig G gsrc gtrg K P src trg a₀)] {Γ : VCtx (Ty α)} {A : Ty α}
    {L : LCtx (Ty α)} {p : Region (TSig G gsrc gtrg K P src trg a₀)} (hp : Region.HasType (A :: Γ) p (A :: L)) (ρ : ctxObj MT Γ)
    (x : labelObj MT [A]) :
    (kof (denoteRegion JT MT hp) (ρ, singletonLabelPayload MT A x) >>= fun t =>
        pure ((Types.binaryCoproductIso _ _).hom (labelAppendSplit MT [A] L t))) =
      packetStep hp ρ (singletonLabelPayload MT A x) >>= fun s =>
        pure (s.map id (labelInject MT 0 (L := [A]) rfl)) := by
  unfold packetStep
  rw [LawfulMonad.bind_assoc]
  refine congrArg (_ >>= ·) (funext fun t => ?_)
  rw [LawfulMonad.pure_bind]
  unfold loopClassify
  congr 1
  split
  · rename_i e he; rw [he]; rfl
  · rename_i y hy
    rw [hy]
    simp only [Sum.map_inr]
    exact congrArg Sum.inr (payload_inject_apply MT A y).symm

/-- **One-header region adequacy in the trace model.** -/
theorem loopRegion_mem_iff_proof [InstructionModel JT MT (TSig G gsrc gtrg K P src trg a₀)] {Γ : VCtx (Ty α)} {A : Ty α}
    {L : LCtx (Ty α)} {a : LambdaSSA.Tm (TSig G gsrc gtrg K P src trg a₀)}
    {p : Region (TSig G gsrc gtrg K P src trg a₀)} (ha : Tm.HasType Γ a A) (hp : Region.HasType (A :: Γ) p (A :: L))
    (ρ : ctxObj MT Γ) (e : Except (LetCase.Structural.Finite.Stop.PureAtom.CCall α Σ') (labelObj MT L))
    (w : FreeMonoid (LetCase.Structural.Finite.Stop.PureAtom.CEvent α Σ')) :
    (e, w) ∈ Tagged.outcomes
        (kof (denoteRegion JT MT (.cfg (fun _ : Fin 1 => A) (.br (ℓ := 0) rfl ha) (fun _ => hp))) ρ) ↔
      (∃ t, e = .error t ∧ (.error t, w) ∈ Tagged.outcomes (kof (denote JT MT ha) ρ)) ∨
        ∃ v u w', (.ok v, u) ∈ Tagged.outcomes (kof (denote JT MT ha) ρ) ∧
          LoopRuns (packetStep hp ρ) v e w' ∧ u * w' = w := by
  rw [loop_of_proof ha hp ρ, Tagged.mem_bind]
  refine or_congr Iff.rfl (exists_congr fun v => exists_congr fun u => exists_congr fun w' => ?_)
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  rw [mem_iter_iff_proof]
  rw [loopRuns_map _ (packetStep hp ρ) (singletonLabelPayload MT A) (labelInject MT 0 (L := [A]) rfl)
    (inject_payload_apply MT A) (iterBody_eq hp ρ), inject_payload_apply]

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
