module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Institution.Readback.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Dispatcher.Singleton.Thms

public section

namespace Silmaril.Isotope.Institution.Acyclic.Captured

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open LambdaSSA LambdaSSA.Acyclic LambdaSSA.Acyclic.Positional.Capture
open LambdaSSA.Acyclic.Positional.Capture.Reverse
open LambdaSSA.Semantics.Categorical
open LetIter.Semantics.Categorical (TypeModel InstructionModel)
open LetIter.ProofRelevant.Semantics.Categorical (extend duplicate)
open CategoryTheory.CartesianMonoidalCategory (snd)
open Region (packedExitType)
open Morphism.CaseSSA (erase_hasType)

universe u v x y h k

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {V : Type x} {C : Type y} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J] (M : TypeModel τ V) [InstructionModel J M Φ]
  [RegionTypingCoherent (Φ := Φ) J M]

set_option backward.isDefEq.respectTransparency false in
private theorem denote_jump {n : Nat} {β : BoundCtx τ n} {L : List τ}
    {A : τ} {i : Nat} (hi : At L i A) (a : Operand Φ β A) :
    denoteRegion J M (FiniteExit.join (.br a)
      (.br hi ⟨.bv 0, .bv⟩)).toSSA_hasType =
      denoteRegion J M (FiniteExit.br hi a).toSSA_hasType := by
  let entry := (Code.br a).toSSA_hasType (L := [A]) (exit := 0) rfl
  let body := (FiniteExit.br (Φ := Φ) (β := β.snoc A) hi ⟨.bv 0, .bv⟩).toSSA_hasType
  rw [FiniteExit.denote_linkSingleton J M entry body]
  let f := denoteRegion J M entry
  have project : extend J f ≫ J.map (snd (ctxObj M β.toList) (labelObj M [A])) = f := by
    simp only [extend, PremonoidalCategory.leftTensor, PremonoidalCategory.id_whiskerRight,
      Category.id_comp, Category.assoc]
    rw [FreydCategory.whiskerLeft_snd J, ← J.map_comp_assoc]
    simp [duplicate]
  rw [← (RegionDenotes.br (h := hi) (Denotes.var (J := J) (M := M) (Φ := Φ)
    (Γ := A :: β.toList) (i := 0) rfl)).eq_denote J M]
  change extend J f ≫ (J.map (ctxObj M β.toList ◁ singletonLabelPayload M A) ≫
    J.map (snd (ctxObj M β.toList) (M.obj A)) ≫ J.map (labelInject M i hi)) = _
  rw [← J.map_comp_assoc, CartesianMonoidalCategory.whiskerLeft_snd, J.map_comp]
  simp only [← Category.assoc, project]
  let da := denote_spec J M (erase_hasType a.2.toHasType)
  have de := (RegionDenotes.br (h := (rfl : At [A] 0 A)) da).eq_denote J M
  have payload : f ≫ J.map (singletonLabelPayload M A) =
      denote J M (erase_hasType a.2.toHasType) := by
    rw [show f = _ from de.symm, Category.assoc, ← J.map_comp,
      SingletonDispatcher.labelInject_payload, J.map_id, Category.comp_id]
  rw [payload]
  exact (RegionDenotes.br (h := hi) da).eq_denote J M

omit [TypeFormers τ] in
private theorem offset_tail {A : τ} {R : List τ} :
    {L : List τ} → (q : ExitSuffix L (A :: R)) → q.tail.offset = q.offset + 1
  | _, .here => rfl
  | _, .skip _ q => congrArg Nat.succ (offset_tail q)

set_option backward.isDefEq.respectTransparency false in
private theorem denote_decoder {d : Nat} {β : BoundCtx τ d} {L : List τ} {i : Nat}
    {D : τ} (fallback : At L i D) (R : List τ) (q : ExitSuffix L R)
    {ρ : Nat → Nat} (ren : Ren R L ρ) (hρ : ρ = fun j => q.offset + j)
    {m : Nat} {γ : BoundCtx τ m} (s : Scope β γ) :
    denoteRegion J M ((decoder (Φ := Φ) fallback R q).render s).toSSA_hasType =
      denoteRegion J M (FiniteExit.decodeBody (Φ := Φ) fallback R ren γ).toSSA_hasType := by
  induction R generalizing ρ m with
  | nil =>
    simpa only [decoder, Tree.render, Edge.render, FiniteExit.decodeBody] using
      denote_jump J M fallback (β := γ.snoc (packedExitType [])) ⟨.abort (.bv 0), .abort .bv⟩
  | cons A R ih =>
    subst ρ
    let e : Operand Φ (γ.snoc (packedExitType (A :: R))) (coprod A (packedExitType R)) :=
      ⟨.bv 0, .bv⟩
    let left : FiniteExit Φ L ((γ.snoc (packedExitType (A :: R))).snoc A) :=
      .br (Nat.add_zero q.offset ▸ q.at (i := 0) rfl) ⟨.bv 0, .bv⟩
    let r₁ := (decoder (Φ := Φ) fallback R q.tail).render (.skip s (packedExitType (A :: R)))
    let r₂ := FiniteExit.decodeBody (Φ := Φ) fallback R
      (ρ := fun j => q.offset + (j + 1)) (fun _ _ hj => ren hj) (γ.snoc (packedExitType (A :: R)))
    have h₁ : (decoder (Φ := Φ) fallback (A :: R) q).render s = .case e left r₁ := by
      rw [decoder, Tree.render, Edge.render, Edge.render]
      rfl
    have h₂ : FiniteExit.decodeBody (Φ := Φ) fallback (A :: R) ren γ = .case e left r₂ := by
      rw [FiniteExit.decodeBody]
    rw [h₁, h₂]
    let de := denote_spec J M (erase_hasType e.2.toHasType)
    let dl := denoteRegion_spec J M left.toSSA_hasType
    rw [← (RegionDenotes.case de dl (denoteRegion_spec J M r₁.toSSA_hasType)).eq_denote J M,
      ← (RegionDenotes.case de dl (denoteRegion_spec J M r₂.toSSA_hasType)).eq_denote J M]
    have hr : denoteRegion J M r₁.toSSA_hasType = denoteRegion J M r₂.toSSA_hasType := by
      apply ih q.tail _ _ (.skip s (packedExitType (A :: R)))
      funext j
      rw [offset_tail, Nat.add_comm j 1, ← Nat.add_assoc]
    rw [hr]

set_option backward.isDefEq.respectTransparency false in
theorem denote_finiteExitProgram_proof {n : Nat} {β : BoundCtx τ n} {L : List τ}
    (c : FiniteExit Φ L β) :
    denoteRegion J M (finiteExitProgram c).toFiniteExit.toSSA_hasType =
      denoteRegion J M c.toSSA_hasType := by
  cases L with
  | nil => exact (c.exits_ne_nil rfl).elim
  | cons A R =>
    let p := finiteExitProgram c
    let a := (Code.br p.entry).toSSA_hasType (L := [p.input]) (exit := 0) rfl
    let ca := c.encode.toSSA_hasType (L := [packedExitType (A :: R)]) (exit := 0) rfl
    let b := (p.body.render .base).toSSA_hasType
    let cb := (FiniteExit.decodeBody (Φ := Φ) (rfl : At (A :: R) 0 A) (A :: R)
      (SSA.Ren.id (A :: R)) β).toSSA_hasType
    rw [← FiniteExit.denote_decode_encode J M c,
      FiniteExit.denote_linkSingleton J M a b, FiniteExit.denote_linkSingleton J M ca cb]
    have ea : denoteRegion J M a = denoteRegion J M ca := by
      rw [Code.denote_toSSA J M _ (rfl : At [p.input] 0 p.input),
        Code.denote_toSSA J M _ (rfl : At [packedExitType (A :: R)] 0 (packedExitType (A :: R)))]
      rfl
    have eb : denoteRegion J M b = denoteRegion J M cb := by
      exact denote_decoder J M (rfl : At (A :: R) 0 A) (A :: R) .here
        (SSA.Ren.id (A :: R)) (funext (fun j => (Nat.zero_add j).symm)) .base
    rw [ea, eb]
    rfl

end Silmaril.Isotope.Institution.Acyclic.Captured
