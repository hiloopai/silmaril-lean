module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Loop.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExit.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LoopSquare
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.FreeCodes.Thms

/-! # Proofs: soundness of native ordered replay through loop headers -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open LambdaSSA.Semantics.Categorical (denoteRegion RegionTypingCoherent)
open LetIter.Semantics.Categorical (TypeModel InstructionModel TypingCoherent)
open LetIter.Semantics.Categorical.Ordered (Laws)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open Morphism.CaseSSA (erase erase_hasType)

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

omit [∀ k, Preorder (P k)] in
theorem loopRegion_hasType {n : Nat} {β : BoundCtx (Ty α) n} {L : LCtx (Ty α)} {A : Ty α}
    (a : Operand Σ' β A) {p : Region Σ'} (hp : Region.HasType (A :: β.toList) p (A :: L)) :
    Region.HasType β.toList (loopRegion (erase a.1) p) L :=
  .cfg (fun _ : Fin 1 => A) (.br rfl (erase_hasType a.2.toHasType)) (fun _ => hp)

section Model

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J] (M : TypeModel (Ty α) V)
  [InstructionModel J M (TSig G gsrc gtrg K P src trg a₀)]
  (ord : ∀ X Y : C, Preorder (X ⟶ Y))

/-- In one model of the class, native ordered replay through loop headers
orders the region arrows. -/
theorem loopLe_le (laws : (letI := ord; Laws C)) (coh : TypingCoherent (ν := Empty) J M Σ')
    (shared : ∀ X Y : V, ∃ e : J.obj X ⊗ J.obj Y = J.obj (X ⊗ Y),
      Functor.StrongPremonoidal.tensorIso (J := J) X Y = eqToIso e)
    (pure : ∀ f : Σ', IsPure TEff.pure f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    (sound : letI := ord
      ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {x y : ITm Empty Σ' m} {B : Ty α}, R γ x y B →
        ∀ (dx : IDer Σ' (Ctx.nil : Ctx Empty (Ty α)) γ x B) (dy : IDer Σ' (Ctx.nil : Ctx Empty (Ty α)) γ y B),
          LetIter.Semantics.Categorical.denote J M dx ≤ LetIter.Semantics.Categorical.denote J M dy)
    {n : Nat} {β : BoundCtx (Ty α) n} {L : LCtx (Ty α)} {r s : Region Σ'} (h : LoopLe β L r s)
    (hr : Region.HasType β.toList r L) (hs : Region.HasType β.toList s L) :
    letI := ord
    denoteRegion J M hr ≤ denoteRegion J M hs := by
  let _ := ord
  have := RegionTypingCoherent.freeCodes (Φ := Σ') J M
  induction h with
  | @exit n β L r s h =>
    obtain ⟨k, E, hE⟩ : ∃ k, ∃ E : Fin k → Ty α, List.ofFn E = L := ⟨_, L.get, List.ofFn_get L⟩
    subst hE
    exact h.sound hr hs J M ord laws coh shared pure sound
  | @loop n β L A a p q hp hq _ ih =>
    have he : Region.HasType β.toList (.br 0 (erase a.1)) (List.ofFn (fun _ : Fin 1 => A) ++ L) :=
      .br rfl (erase_hasType a.2.toHasType)
    exact loop_mono_proof J M laws he hp hq (ih hp hq)
  | trans hmid _ _ ih₁ ih₂ => exact le_trans (ih₁ hr hmid) (ih₂ hmid hs)

end Model

/-- **Soundness of native ordered replay through loop headers.** -/
theorem loopLe_sound_proof {n : Nat} {β : BoundCtx (Ty α) n} {k : Nat} {E : Fin k → Ty α}
    {r s : Region Σ'} (h : LoopLe β (List.ofFn E) r s) (hr : Region.HasType β.toList r (List.ofFn E))
    (hs : Region.HasType β.toList s (List.ofFn E)) :
    Morphism.SSAIter.OrderedRegionValidity TEff.pure R hr hs := by
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord laws coh shared pure sound
  exact loopLe_le J M ord laws coh shared pure sound h hr hs

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
