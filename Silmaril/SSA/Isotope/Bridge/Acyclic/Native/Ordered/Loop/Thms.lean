module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Loop.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExit.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Loop

/-! # Native ordered replay through one reachable loop header: soundness

**Model-wise square** (any signature, any coherent strong Elgot Freyd model):
`loopRegion_denote`. The native arrow of a one-header CFG is the existing
contextual strong Elgot iterator `contextualLoop` of its body arrow, behind
the structural isomorphisms of the dispatcher:

    ⟦cfg e 1 [b]⟧ = caseWithContext (⟦e⟧ ≫ split) snd
                      (contextualLoop ((1 ⊗ toFinite) ≫ loopCollective ⟦b⟧ ≫ split))

Here `loopCollective ⟦b⟧ = (1 ⊗ ι₀⁻¹) ≫ ⟦b⟧`: the one-label coproduct's
injection is an isomorphism, `finiteLabelInject_one_isIso`. This is the
existing `RegionDenotes.cfg` rule with its collective arrow made explicit.

**Monotonicity** (`loopRegion_mono`): in a model whose hom preorders satisfy
`Ordered.Laws`, the loop arrow is monotone in the body arrow. The law used
for the cycle is iteration monotonicity, `Laws.iterate_mono`, through
`contextualLoop_mono`. Composition, whiskering and copairing monotonicity
(`Laws.comp_mono`, `Laws.whiskerLeft_mono`, `Laws.desc_mono`, through
`caseWithContext_mono`) handle the dispatcher.

**Soundness through the cyclic CFG** (`TSig`, `TEff.pure`):
- `LoopLe.sound`: native ordered replay through loop headers (`LoopLe`, which
  closes `ExitLe` under the loop congruence) gives native ordered validity
  (`OrderedRegionValidity`) of the actual cyclic regions;
- `FiniteExit.loop_valid_of_exitLe`: the acyclic body refinement of #8569
  (`ExitLe` at `A :: L` between written finite-exit bodies, complete there)
  lifts to the loops with the same entry operand. The entry packet and the
  exit positions are unchanged.

Not claimed: the converse. A whole-loop comparison observes only the iterated
behaviour, which can agree even when the one-step bodies differ, so body-level
completeness is not lifted. Only one loop header is covered; nested or
multiple headers and reachable cycles through several rows are not.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open LambdaSSA.Semantics.Categorical
open LetIter.Semantics.Categorical (TypeModel InstructionModel)
open LetIter.Semantics.Categorical.Ordered (Laws)
open LetIter.ProofRelevant.Semantics.Categorical (caseWithContext contextualLoop)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)
open Morphism.CaseSSA (erase)

section Square

universe u v x y h k

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {V : Type x} {C : Type y} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ] [RegionTypingCoherent (Φ := Φ) J M]

/-- **The one-header loop square**: the native loop arrow is the contextual
strong Elgot iterate of the body arrow. -/
theorem loopRegion_denote {Γ : VCtx τ} {A : τ} {L : LCtx τ} {entry body : Region Φ}
    (he : Region.HasType Γ entry (List.ofFn (fun _ : Fin 1 => A) ++ L))
    (hb : Region.HasType (A :: Γ) body (A :: L)) :
    denoteRegion J M (.cfg (fun _ : Fin 1 => A) he (fun _ => hb)) =
      caseWithContext J (denoteRegion J M he ≫ J.map (labelAppendSplit M [A] L))
        (J.map (CartesianMonoidalCategory.snd _ _))
        (contextualLoop J (J.map ((𝟙 (ctxObj M Γ)) ⊗ₘ labelObjToFinite M (fun _ : Fin 1 => A)) ≫
          loopCollective J M (denoteRegion J M hb) ≫ J.map (labelAppendSplit M [A] L))) :=
  loop_denote_proof J M he hb

/-- **The loop arrow is monotone in the body arrow**, using `Laws.iterate_mono`
(via `contextualLoop_mono`). -/
theorem loopRegion_mono [∀ X Y : C, Preorder (X ⟶ Y)] (laws : Laws C) {Γ : VCtx τ} {A : τ} {L : LCtx τ}
    {entry body body' : Region Φ}
    (he : Region.HasType Γ entry (List.ofFn (fun _ : Fin 1 => A) ++ L))
    (hb : Region.HasType (A :: Γ) body (A :: L)) (hb' : Region.HasType (A :: Γ) body' (A :: L))
    (hle : denoteRegion J M hb ≤ denoteRegion J M hb') :
    denoteRegion J M (.cfg (fun _ : Fin 1 => A) he (fun _ => hb)) ≤
      denoteRegion J M (.cfg (fun _ : Fin 1 => A) he (fun _ => hb')) :=
  loop_mono_proof J M laws he hb hb' hle

end Square

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]
  {n : Nat} {β : BoundCtx (Ty α) n} {k : Nat} {E : Fin k → Ty α}

local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

omit [∀ k, Preorder (P k)] in
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.Native.loopRegion_hasType' {L : LCtx (Ty α)} {A : Ty α}
    (a : Operand (TSig G gsrc gtrg K P src trg a₀) β A) {p : Region (TSig G gsrc gtrg K P src trg a₀)}
    (hp : Region.HasType (A :: β.toList) p (A :: L)) :
    Region.HasType β.toList (loopRegion (erase a.1) p) L :=
  loopRegion_hasType a hp

/-- **Soundness of native ordered replay through loop headers.** -/
theorem LoopLe.sound {r s : Region (TSig G gsrc gtrg K P src trg a₀)} (h : LoopLe β (List.ofFn E) r s)
    (hr : Region.HasType β.toList r (List.ofFn E)) (hs : Region.HasType β.toList s (List.ofFn E)) :
    Morphism.SSAIter.OrderedRegionValidity TEff.pure R hr hs :=
  loopLe_sound_proof h hr hs

/-- **The acyclic body refinement lifts through the loop header**: native
ordered replay between two written finite-exit bodies (back edge at position
`0`, original exits after it) gives native ordered validity of the two loops
with the same entry operand. -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.FiniteExit.loop_valid_of_exitLe {A : Ty α}
    (a : Operand (TSig G gsrc gtrg K P src trg a₀) β A)
    {p q : FiniteExit (TSig G gsrc gtrg K P src trg a₀) (A :: List.ofFn E) (β.snoc A)}
    (h : ExitLe (β.snoc A) (A :: List.ofFn E) p.toSSA q.toSSA) :
    Morphism.SSAIter.OrderedRegionValidity TEff.pure R (loopRegion_hasType' a p.toSSA_hasType)
      (loopRegion_hasType' a q.toSSA_hasType) :=
  LoopLe.sound (.loop a p.toSSA_hasType q.toSSA_hasType (.exit h)) _ _

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
