module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentExit.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Valid.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Lifted.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Run.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.FreeCodes.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Categorical.Realization.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Categorical.Thms

/-! # Proofs: extracting the observation order from ordered compiled validity -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat

open CategoryTheory
open Silmaril.Semantics.NondeterministicTrace
open LetCase.Structural.Finite.Stop.PureAtom (CVal CCall CEvent CObs Choice ChoiceTotal choiceModel pending)
open LetIter.Semantics.Categorical.Ordered.Lifted (TraceOrder ResLe OutLe HLe liftedOrder)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open Silmaril.Isotope.Semantics (encodeValue BoundEnv)

section Order

theorem forall₂_trans {X : Type} {R : X → X → Prop} (ht : ∀ a b c, R a b → R b c → R a c) :
    ∀ {l₁ l₂ l₃ : List X}, List.Forall₂ R l₁ l₂ → List.Forall₂ R l₂ l₃ → List.Forall₂ R l₁ l₃
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h₁ t₁, .cons h₂ t₂ => .cons (ht _ _ _ h₁ h₂) (forall₂_trans ht t₁ t₂)

variable {α F : Type} [HasTy F (Ty α)] {le : F → F → Bool}

/-- **The observation order as a trace order**: logs related exchange by
exchange (`EventLe`), pending requests related by `CallLe`. -/
def obsOrder (le : F → F → Bool) (hrefl : ∀ f, le f f = true)
    (htrans : ∀ f g h, le f g = true → le g h = true → le f h = true) :
    TraceOrder (FreeMonoid (CEvent α F)) (CCall α F) where
  wle w w' := List.Forall₂ (EventLe le) (FreeMonoid.toList w) (FreeMonoid.toList w')
  tle := CallLe le
  wle_refl w := List.forall₂_same.mpr fun e _ => ⟨hrefl _, rfl, rfl⟩
  wle_trans h₁ h₂ := forall₂_trans (fun _ _ _ e₁ e₂ => ⟨htrans _ _ _ e₁.1 e₂.1, e₁.2.1.trans e₂.2.1,
    e₁.2.2.trans e₂.2.2⟩) h₁ h₂
  tle_refl c := ⟨hrefl _, rfl⟩
  tle_trans h₁ h₂ := ⟨htrans _ _ _ h₁.1 h₂.1, h₁.2.trans h₂.2⟩
  wle_mul h₁ h₂ := by
    simp only [FreeMonoid.toList_mul]
    exact List.rel_append h₁ h₂

/-- The lifted order is the observation order on outcome sets. -/
theorem hle_iff_obsLe (hrefl : ∀ f, le f f = true)
    (htrans : ∀ f g h, le f g = true → le g h = true → le f h = true) {A : Ty α}
    (p p' : CObs α F (CVal α F A)) :
    HLe (obsOrder (α := α) le hrefl htrans) p p' ↔ ObsLe le (Tagged.outcomes p) (Tagged.outcomes p') := by
  have e : ∀ (r r' : Except (CCall α F) (CVal α F A)),
      ResLe (obsOrder (α := α) le hrefl htrans) r r' ↔ ResultLe le r r' := by
    intro r r'
    cases r <;> cases r' <;> rfl
  constructor
  · intro h o ho
    obtain ⟨o', ho', hr, hw⟩ := h o ho
    exact ⟨o', ho', (e _ _).mp hr, hw⟩
  · intro h o ho
    obtain ⟨o', ho', hr, hw⟩ := h o ho
    exact ⟨o', ho', (e _ _).mpr hr, hw⟩

end Order

section Casts

variable {α F : Type} [HasTy F (Ty α)]

theorem cast_bind {X Y : Ty α} {Z : Type} (e : X = Y) (D : CObs α F (CVal α F X)) (k : CVal α F Y → CObs α F Z) :
    (e ▸ D : CObs α F (CVal α F Y)) >>= k = D >>= fun x => k (e ▸ x) := by
  subst e
  rfl

theorem cast_map {X Y : Ty α} (e : X = Y) (D : CObs α F (CVal α F X)) :
    (e ▸ D : CObs α F (CVal α F Y)) = (fun x => (e ▸ x : CVal α F Y)) <$> D := by
  subst e
  simp

omit [HasTy F (Ty α)] in
theorem encodeValue_cast {X Y : Ty α} (e : X = Y) (v : CVal α F X) :
    encodeValue _ Y (e ▸ v : CVal α F Y) = encodeValue _ X v := by
  subst e
  rfl

/-- **A lower request is below a higher one** at the same operand. -/
theorem pending_hle {le : F → F → Bool} (hrefl : ∀ f, le f f = true)
    (htrans : ∀ f g h, le f g = true → le g h = true → le f h = true) {f g : F} (hl : le f g = true)
    (e₀ : instrSrc (τ := Ty α) f = instrSrc g) (e₁ : instrTrg (τ := Ty α) f = instrTrg g)
    (x : CVal α F (instrSrc (τ := Ty α) f)) :
    HLe (obsOrder (α := α) le hrefl htrans) ((fun y => (e₁ ▸ y : CVal α F (instrTrg (τ := Ty α) g))) <$> pending f x)
      (pending g (e₀ ▸ x)) := by
  rintro ⟨r, w⟩ ho
  rw [map_eq_bind_pure_comp, Tagged.mem_bind] at ho
  rcases ho with ⟨t, rfl, ht⟩ | ⟨y, u, v, hy, hv, rfl⟩
  · change (Except.error t, w) ∈ insert _ _ at ht
    rcases ht with ht | ⟨y, hy⟩
    · simp only [Prod.mk.injEq, Except.error.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      refine ⟨(.error ⟨g, e₀ ▸ x⟩, 1), Set.mem_insert _ _, ⟨hl, (encodeValue_cast e₀ x).symm⟩, ?_⟩
      exact List.Forall₂.nil
    · simp at hy
  · change (Except.ok y, u) ∈ insert _ _ at hy
    rcases hy with hy | ⟨y', hy'⟩
    · simp at hy
    · simp only [Prod.mk.injEq, Except.ok.injEq] at hy'
      obtain ⟨rfl, rfl⟩ := hy'
      change (r, v) ∈ ({(.ok _, 1)} : Set _) at hv
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      refine ⟨(.ok (e₁ ▸ y'), FreeMonoid.of ⟨g, e₀ ▸ x, e₁ ▸ y'⟩),
        Set.mem_insert_of_mem _ ⟨_, rfl⟩, rfl, ?_⟩
      simp only [mul_one]
      exact List.Forall₂.cons ⟨hl, (encodeValue_cast e₀ x).symm, (encodeValue_cast e₁ y').symm⟩ List.Forall₂.nil

end Casts

section Sound

open LetIter.Semantics.Categorical
open Silmaril.Isotope.Semantics (FreeEnv)

variable {α F ε : Type} [HasTy F (Ty α)] [HasEff F ε] {pe : ε} {le : F → F → Bool}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))

theorem op_denote (M : Isotope.Semantics.InstructionModel (CVal α F) F (CObs α F)) {n : Nat} {γ : BoundCtx (Ty α) n}
    {f : F} {a : ITm Empty F n} {B : Ty α} (d : IDer F Γ₀ γ (.op f a) B) (fe : FreeEnv (CVal α F) Γ₀)
    (ρ : BoundEnv (CVal α F) γ) :
    ∃ (e : instrTrg (τ := Ty α) f = B) (da : IDer F Γ₀ γ a (instrSrc (τ := Ty α) f)),
      d.denote (CVal α F) M fe ρ = (e ▸ (da.denote (CVal α F) M fe ρ >>= M.eval f) : CObs α F (CVal α F B)) := by
  cases d with
  | op da => exact ⟨rfl, da, rfl⟩

theorem denote_castDer (M : Isotope.Semantics.InstructionModel (CVal α F) F (CObs α F)) {n : Nat}
    {γ : BoundCtx (Ty α) n} {t : ITm Empty F n} {X Y : Ty α} (e : X = Y) (d : IDer F Γ₀ γ t X)
    (fe : FreeEnv (CVal α F) Γ₀) (ρ : BoundEnv (CVal α F) γ) :
    (e ▸ d : IDer F Γ₀ γ t Y).denote (CVal α F) M fe ρ = (e ▸ d.denote (CVal α F) M fe ρ : CObs α F (CVal α F Y)) := by
  subst e
  rfl

theorem choice_visible (hvis : ∀ f : F, ¬ IsPure pe f) (ch : Choice α F) (f : F)
    (x : CVal α F (instrSrc (τ := Ty α) f)) : (choiceModel pe ch).eval f x = pending f x := by
  simp [choiceModel, hvis]

/-- **The label steps are sound in the lifted choice model.** -/
theorem labelRel_sound [DecidableEq α] (hvis : ∀ f : F, ¬ IsPure pe f) (hrefl : ∀ f, le f f = true)
    (htrans : ∀ f g h, le f g = true → le g h = true → le f h = true) (hsig : LabelSig (α := α) le)
    (ch : Choice α F) :
    letI := ofInstructionModel (CVal α F) (choiceModel pe ch)
    letI := liftedOrder (obsOrder (α := α) le hrefl htrans)
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {x y : ITm Empty F m} {B : Ty α}, labelRel le γ x y B →
      ∀ (dx : IDer F Γ₀ γ x B) (dy : IDer F Γ₀ γ y B),
        denote (Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α F))) (ofTypeModel (CVal α F)) dx ≤
          denote (Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α F))) (ofTypeModel (CVal α F)) dy := by
  intro m γ x y B hxy dx dy
  obtain ⟨f, g, a, hl, rfl, rfl⟩ := hxy
  rintro ⟨γ₀, ρp⟩
  change HLe _ ((denoteOfType (CVal α F) (choiceModel pe ch) dx).of (γ₀, ρp))
    ((denoteOfType (CVal α F) (choiceModel pe ch) dy).of (γ₀, ρp))
  rw [denoteOfType_eq, denoteOfType_eq]
  obtain ⟨e₁, da₁, h₁⟩ := op_denote (choiceModel pe ch) dx (freeEnv (CVal α F) γ₀) (boundEnv (CVal α F) ρp)
  obtain ⟨e₂, da₂, h₂⟩ := op_denote (choiceModel pe ch) dy (freeEnv (CVal α F) γ₀) (boundEnv (CVal α F) ρp)
  rw [h₁, h₂]
  subst e₂
  have hs := hsig f g hl
  have hcoh := typingCoherent_ofType (ν := Empty) (fun _ : α => LetCase.Structural.Finite.Stop.PureAtom.Code F)
    (choiceModel pe ch) da₂ (hs.1 ▸ da₁)
  have hD : da₂.denote (CVal α F) (choiceModel pe ch) (freeEnv (CVal α F) γ₀) (boundEnv (CVal α F) ρp) =
      (hs.1 ▸ da₁.denote (CVal α F) (choiceModel pe ch) (freeEnv (CVal α F) γ₀) (boundEnv (CVal α F) ρp) :
        CObs α F (CVal α F (instrSrc (τ := Ty α) g))) := by
    rw [← denote_castDer, ← denoteOfType_eq, ← denoteOfType_eq]
    exact congrArg (fun φ => φ.of (γ₀, ρp)) hcoh
  rw [hD, cast_bind, cast_map, map_bind]
  refine LetIter.Semantics.Categorical.Ordered.Lifted.bind_hmono' _ (fun o ho => ⟨o, ho, OutLe.refl _ o⟩)
    (fun z => ?_)
  rw [choice_visible hvis, choice_visible hvis]
  exact pending_hle hrefl htrans hl hs.1 e₁ z

end Sound

section Extract

open LetIter.Semantics.Categorical
open LambdaSSA.Acyclic.FlatLetCase (Witness irun)
open LambdaSSA.Semantics.Categorical (denoteRegion RegionTypingCoherent)
open Morphism.SSAIter (OrderedRegionValidity)

variable {α F ε : Type} [HasTy F (Ty α)] [HasEff F ε] {pe : ε} {le : F → F → Bool} [DecidableEq α]

omit [HasTy F (Ty α)] [HasEff F ε] [DecidableEq α] in
theorem boundEnv_surjective' {n : Nat} (β : BoundCtx (Ty α) n) :
    Function.Surjective (boundEnv (CVal α F) (β := β)) := by
  induction β with
  | nil =>
    intro ρ
    exact ⟨PUnit.unit, funext fun i => i.elim0⟩
  | snoc β A ih =>
    intro ρ
    obtain ⟨packed, equal⟩ := ih (fun i => ρ i.succ)
    refine ⟨(packed, ρ 0), ?_⟩
    rw [boundEnv_snoc, equal]
    exact funext (Fin.cases rfl (fun _ => rfl))

/-- **Extraction at the flat level.** Ordered compiled validity of two typed
graphs orders the choice-model runs of their compiled loops, in the lifted
observation order, at every valuation. -/
theorem Witness.hle_of_orderedRegionValidity (hvis : ∀ f : F, ¬ IsPure pe f) (hrefl : ∀ f, le f f = true)
    (htrans : ∀ f g h, le f g = true → le g h = true → le f h = true) (hsig : LabelSig (α := α) le)
    {blocks blocks' exits c : Nat} {g : LambdaSSA.FiniteCFG F blocks exits c}
    {g' : LambdaSSA.FiniteCFG F blocks' exits c} {β : BoundCtx (Ty α) c} {R : Fin blocks → Ty α}
    {R' : Fin blocks' → Ty α} {D : Fin exits → Ty α} (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : LambdaSSA.Region.HasType β.toList g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType β.toList g'.erase (List.ofFn D))
    (h : OrderedRegionValidity pe (labelRel le) hg hg') (ch : Choice α F) (ρ : BoundEnv (CVal α F) β) :
    HLe (obsOrder (α := α) le hrefl htrans) (irun (choiceModel pe ch) w.graphD ρ)
      (irun (choiceModel pe ch) w'.graphD ρ) := by
  classical
  let _ := ofInstructionModel (CVal α F) (choiceModel pe ch)
  let J := Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α F))
  let M := ofTypeModel (CVal α F)
  let O := obsOrder (α := α) le hrefl htrans
  have laws := LetIter.Semantics.Categorical.Ordered.Lifted.liftedLaws O
  let _ : ∀ X Y : LetIter.Semantics.Categorical.Ordered.TraceModel.KT (FreeMonoid (CEvent α F)) (CCall α F),
      Preorder (X ⟶ Y) := liftedOrder O
  have hreg := h J M (liftedOrder O) laws
    (typingCoherent_ofType (ν := Empty) (fun _ : α => LetCase.Structural.Finite.Stop.PureAtom.Code F)
      (choiceModel pe ch))
    (fun _ _ => ⟨rfl, rfl⟩) (fun f hf => (hvis f hf).elim) (labelRel_sound hvis hrefl htrans hsig ch)
  have central := LetIter.Semantics.Categorical.duplicate_central_of_tensor_eqToIso J
    (LambdaSSA.Semantics.Categorical.ctxObj M β.toList) rfl rfl
  have : RegionTypingCoherent (Φ := F) J M := LambdaSSA.Semantics.Categorical.RegionTypingCoherent.freeCodes J M
  rw [← (w.graphD_denotes_any J M central hg).eq_denote J M,
    ← (w'.graphD_denotes_any J M central hg').eq_denote J M] at hreg
  have := LambdaSSA.Acyclic.contextMap_isIso M β
  have back : ∀ z : J.obj (LetIter.Semantics.Categorical.envObj M (Ctx.nil : Ctx Empty (Ty α)) β) ⟶
      J.obj (M.obj (LambdaSSA.Region.packedExitType (List.ofFn D))),
      z = inv (J.map (LambdaSSA.Acyclic.contextMap M β)) ≫
        (J.map (LambdaSSA.Acyclic.contextMap M β) ≫ z ≫
          J.map (LambdaSSA.Semantics.Categorical.unpackLabel M (List.ofFn D))) ≫
        J.map (LambdaSSA.Semantics.Categorical.packLabel M (List.ofFn D)) := fun z => by
    simp only [Category.assoc, ← J.map_comp, LambdaSSA.Semantics.Categorical.unpackLabel_packLabel, J.map_id,
      Category.comp_id, IsIso.inv_hom_id_assoc]
  have hd : denote J M w.graphD ≤ denote J M w'.graphD := by
    rw [back (denote J M w.graphD), back (denote J M w'.graphD)]
    exact laws.comp_mono le_rfl (laws.comp_mono hreg le_rfl)
  obtain ⟨packed, rfl⟩ := boundEnv_surjective' (F := F) β ρ
  have hx := hd (PUnit.unit, packed)
  change HLe O ((denoteOfType (CVal α F) (choiceModel pe ch) w.graphD).of (PUnit.unit, packed))
    ((denoteOfType (CVal α F) (choiceModel pe ch) w'.graphD).of (PUnit.unit, packed)) at hx
  rw [denoteOfType_eq, denoteOfType_eq] at hx
  have hfree : freeEnv (CVal α F) (Γ := (Ctx.nil : Ctx Empty (Ty α))) PUnit.unit = fun x => x.elim := by
    funext x
    exact x.elim
  rw [hfree] at hx
  exact hx

end Extract

section Observe

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase (Witness irun irun_obs obs_runTm_graphTm)
open Morphism.SSAIter (OrderedRegionValidity)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom choicePrimitive encEnv)
open LambdaSSA.Semantics.Interaction (region Event)
open LambdaSSA.Region (packedExitType packedExitValue)

variable {α F ε : Type} [HasTy F (Ty α)] [HasEff F ε] {pe : ε} {le : F → F → Bool} [DecidableEq α]

/-- **Extraction for compiled regions**: ordered compiled validity orders the
weak observations of the two region runs, at every valuation. -/
theorem Witness.obsLe_of_orderedRegionValidity (hvis : ∀ f : F, ¬ IsPure pe f) (hrefl : ∀ f, le f f = true)
    (htrans : ∀ f g h, le f g = true → le g h = true → le f h = true) (hsig : LabelSig (α := α) le)
    {blocks blocks' exits c : Nat} {g : LambdaSSA.FiniteCFG F blocks exits c}
    {g' : LambdaSSA.FiniteCFG F blocks' exits c} {β : BoundCtx (Ty α) c} {R : Fin blocks → Ty α}
    {R' : Fin blocks' → Ty α} {D : Fin exits → Ty α} (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : LambdaSSA.Region.HasType β.toList g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType β.toList g'.erase (List.ofFn D))
    (h : OrderedRegionValidity pe (labelRel le) hg hg') (ch : Choice α F) (ρ : BoundEnv (CVal α F) β) :
    ObsLe le
      (LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs (packedExitType (List.ofFn D))
        ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out => pure (packedExitValue out.1 out.2) :
          Silmaril.Elgot.ITree.Tree (Event F (RAtom α F)) (Value (RAtom α F)))))
      (LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs (packedExitType (List.ofFn D))
        ((region (choicePrimitive pe ch) (encEnv ρ) g'.erase >>= fun out => pure (packedExitValue out.1 out.2) :
          Silmaril.Elgot.ITree.Tree (Event F (RAtom α F)) (Value (RAtom α F))))) := by
  have htot : ChoiceTotal pe ch := fun f hf => (hvis f hf).elim
  rw [← obs_runTm_graphTm, ← obs_runTm_graphTm, irun_obs htot w.graphD ρ, irun_obs htot w'.graphD ρ,
    ← hle_iff_obsLe hrefl htrans]
  exact Witness.hle_of_orderedRegionValidity hvis hrefl htrans hsig w w' hg hg' h ch ρ

variable {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs : List (V × Ty α)}

/-- **Extraction for mutable sources**: ordered compiled validity of two
typed sources orders the weak observations of their actual mutable runs, for
every choice, entry packet and matching stores. -/
theorem SilentExitSource.obsLe_of_orderedRegionValidity (hvis : ∀ f : F, ¬ IsPure pe f)
    (hrefl : ∀ f, le f f = true) (htrans : ∀ f g h, le f g = true → le g h = true → le f h = true)
    (hsig : LabelSig (α := α) le) {source source' : CFG V K F} {p : V} {rank rank' : K → Nat} {E E' : K → Bool}
    (S : SilentExitSource V K F source regs p rank E) (S' : SilentExitSource V K F source' regs p rank' E')
    {exits : List K} {ptys : K → Ty α} {D : Fin exits.length → Ty α} {ann ann' : V → Option (Ty α)}
    (P : Ty α) (he : ptys S.entryLabel = P) (he' : ptys S'.entryLabel = P)
    (hty : argsTypedD source exits regs ptys D ann = true) (hty' : argsTypedD source' exits regs ptys D ann' = true)
    {g : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source').blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile source exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g)
    (accepted' : compile source' exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ (entryIns p P regs)).toList g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType (regsβ (entryIns p P regs)).toList g'.erase (List.ofFn D))
    (h : OrderedRegionValidity pe (labelRel le) hg hg') (ch : Choice α F)
    (ρ : BoundEnv (CVal α F) (regsβ (entryIns p P regs)))
    (store store' : V → Value (ULift.{1} (RAtom α F)))
    (hs : ∀ i : Fin ((entryIns p P regs).map Prod.fst).length,
      (encEnv ρ i.val).map ULift.up = store ((entryIns p P regs).map Prod.fst)[i])
    (hs' : ∀ i : Fin ((entryIns p P regs).map Prod.fst).length,
      (encEnv ρ i.val).map ULift.up = store' ((entryIns p P regs).map Prod.fst)[i]) :
    ObsLe le (choiceObs pe ch source exits store (packedExitType (List.ofFn D)))
      (choiceObs pe ch source' exits store' (packedExitType (List.ofFn D))) := by
  unfold choiceObs
  rw [choiceRun_eq_versioned' ch source exits _ accepted store (encEnv ρ) hs,
    choiceRun_eq_versioned' ch source' exits _ accepted' store' (encEnv ρ) hs']
  exact Witness.obsLe_of_orderedRegionValidity hvis hrefl htrans hsig (S.witness' he hty accepted)
    (S'.witness' he' hty' accepted') hg hg' h ch ρ

end Observe

end Silmaril.Isotope.Bridge.NamedFlat
