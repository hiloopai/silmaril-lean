module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FiniteExit.Institution.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FiniteExitInstitution

/-! # A native finite-exit institution and its exact LetCase comparison -/

@[expose] public section

namespace Silmaril.Isotope.Institution.Acyclic

open CategoryTheory CategoryTheory.Limits
open Silmaril.Logic.Institution (Corridor Room Inst)
open Morphism (SignatureMap)
open LambdaSSA.Acyclic (FiniteExit)

section Native

universe u v w x y h k

variable {τ υ κ : Type u} {ε δ ξ : Type w} [TypeFormers τ] [TypeFormers υ] [TypeFormers κ]
  {P : InstrSig.WithUniverses.{u, v, w} τ ε} {Q : InstrSig.WithUniverses.{u, v, w} υ δ}
  {S : InstrSig.WithUniverses.{u, v, w} κ ξ}
  (g : SignatureMap P.Instr Q.Instr τ υ ε δ) [g.PreservesProducts] [g.PreservesSums]
  (h : SignatureMap Q.Instr S.Instr υ κ δ ξ) [h.PreservesProducts] [h.PreservesSums]

variable {V : Type x} {C : Type y} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]

@[simp] theorem mapFiniteExit_id (e : FiniteExitEquation P) :
    mapFiniteExit (P := P) (Q := P) SignatureMap.id e = e :=
  mapFiniteExit_id_proof e

theorem mapFiniteExit_comp (e : FiniteExitEquation P) :
    mapFiniteExit (h.comp g) e = mapFiniteExit h (mapFiniteExit g e) :=
  mapFiniteExit_comp_proof g h e

/-- Forward transport identifies the native arrows after mapping the
ordered exits and the positional context. -/
theorem denoteFiniteExit_pullback (K : CoherentRegionModel J Q)
    {n : Nat} {β : BoundCtx τ n} {L : List τ} (c : FiniteExit P.Instr L β) :
    HEq ((K.pullbackOfWitness g (regionWitnessPullback g K)).denoteFiniteExit J c)
      (K.denoteFiniteExit J (c.mapSignature g)) :=
  denoteFiniteExit_pullback_proof g K c

/-- The native room uses the same signature reduct as the exact SSA room. -/
noncomputable def finiteExitCorridor : finiteExitRoom J P ⟶ finiteExitRoom J Q where
  sen := mapFiniteExit g
  mod := pullbackModels g (regionWitnessPullback g)
  sat K e :=
    let l := denoteFiniteExit_pullback g K.fromShrinkHoms.as e.2.1
    let r := denoteFiniteExit_pullback g K.fromShrinkHoms.as e.2.2
    ⟨fun eq => eq_of_heq (l.trans ((heq_of_eq eq).trans r.symm)),
      fun eq => eq_of_heq (l.symm.trans ((heq_of_eq eq).trans r))⟩

/-- The native finite-exit institution over type-former-preserving signature maps. -/
noncomputable def finiteExitInst (J : V ⥤ C) [StrongElgotFreydCategory J] :
    TypeSignature.WithUniverses.{u, v, w} ⥤ Room.{max u v, 0, max u v x h k} where
  obj P := finiteExitRoom J P.prim
  map f := finiteExitCorridor f.signatureMap
  map_id _ := Room.hom_ext (funext mapFiniteExit_id) (pullbackModels_id _)
  map_comp f g := Room.hom_ext (funext (mapFiniteExit_comp f.signatureMap g.signatureMap))
    (pullbackModels_comp f.signatureMap g.signatureMap _ _ _)

-- The bundled result retains the maxima of the independent signature levels.
set_option linter.checkUnivs false in
/-- The native finite-exit institution with its signature category. -/
noncomputable abbrev finiteExitInstitution (J : V ⥤ C) [StrongElgotFreydCategory J] :
    Inst.{max (u + 1) (v + 1) (w + 1), max u v w, max u v, 0, max u v x h k} :=
  ⟨TypeSignature.WithUniverses.{u, v, w}, finiteExitInst J⟩

end Native

variable {τ υ κ ε δ ξ : Type} [TypeFormers τ] [TypeFormers υ] [TypeFormers κ]
  {P : InstrSig τ ε} {Q : InstrSig υ δ} {S : InstrSig κ ξ}
  (g : SignatureMap P.Instr Q.Instr τ υ ε δ) [g.PreservesProducts] [g.PreservesSums]
  (h : SignatureMap Q.Instr S.Instr υ κ δ ξ) [h.PreservesProducts] [h.PreservesSums]

/-- Packing is natural for the existing exact SSA equation map. -/
theorem encodeFiniteExit_map (e : FiniteExitEquation P) :
    encodeFiniteExit (mapFiniteExit g e) = mapSSASignature g (encodeFiniteExit e) :=
  encodeFiniteExit_map_proof g e

/-- Compilation is natural for the existing exact LetCase equation map. -/
theorem compileFiniteExit_map (e : FiniteExitEquation P) :
    compileFiniteExit (mapFiniteExit g e) = mapCaseSignature g (compileFiniteExit e) :=
  (congrArg compile (encodeFiniteExit_map g e)).trans (compile_mapSSASignature g (encodeFiniteExit e))

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]

variable [FreydCategory.CentralUnit J]

/-- Packing preserves and reflects equality of native arrows in the same model. -/
theorem sat_encodeFiniteExit (K : (ssaRoom J P).Mod) (e : FiniteExitEquation P) :
    (ssaRoom J P).Sat K (encodeFiniteExit e) ↔ (finiteExitRoom J P).Sat K e :=
  sat_encodeFiniteExit_proof K e

/-- Packing is a corridor with the identity model functor. -/
noncomputable def encodeFiniteExitCorridor (J : V ⥤ C) [StrongElgotFreydCategory J]
    [FreydCategory.CentralUnit J] (P : InstrSig τ ε) : finiteExitRoom J P ⟶ ssaRoom J P :=
  ⟨encodeFiniteExit, 𝟭 _, sat_encodeFiniteExit⟩

/-- Compilation to validated LetCase compares satisfaction in the actual
native room with satisfaction in the recovered model's algebra. -/
noncomputable def compileFiniteExitCorridor (J : V ⥤ C) [StrongElgotFreydCategory J]
    [FreydCategory.CentralUnit J] (P : InstrSig τ ε) : finiteExitRoom J P ⟶ validatedRoom J P :=
  encodeFiniteExitCorridor J P ≫ validatedCompileCorridor J P

/-- At a validated algebra, the compiled sentence holds exactly when the
expanded model satisfies the original positional equation. -/
theorem sat_compileFiniteExit (A : (validatedRoom J P).Mod) (e : FiniteExitEquation P) :
    (validatedRoom J P).Sat A (compileFiniteExit e) ↔
      (finiteExitRoom J P).Sat ((validatedCompileCorridor J P).mod.obj A) e :=
  (compileFiniteExitCorridor J P).sat A e

/-- Packing is natural as a square of full corridors. -/
noncomputable def encodeFiniteExitNatural (J : V ⥤ C) [StrongElgotFreydCategory J]
    [FreydCategory.CentralUnit J] : finiteExitInst J ⟶ ssaTypeInst J where
  app P := encodeFiniteExitCorridor J P.prim
  naturality {_ _} f := Room.hom_ext (funext (encodeFiniteExit_map f.signatureMap)) rfl

/-- The finite-exit comparison to exact LetCase is natural over type-changing signatures. -/
noncomputable def compileFiniteExitNatural (J : V ⥤ C) [StrongElgotFreydCategory J]
    [FreydCategory.CentralUnit J] : finiteExitInst J ⟶ validatedTypeInst J :=
  encodeFiniteExitNatural J ≫ validatedCompileNatural J

/-- The exact LetCase comparison as an institution comorphism. -/
noncomputable def compileFiniteExitComorphism (J : V ⥤ C) [StrongElgotFreydCategory J]
    [FreydCategory.CentralUnit J] :
    Inst.CoHom (finiteExitInstitution J) (validatedCaseInstitution J) where
  Φ := 𝟭 TypeSignature
  ρ := compileFiniteExitNatural J ≫ (Functor.leftUnitor (validatedTypeInst J)).inv

end Silmaril.Isotope.Institution.Acyclic
