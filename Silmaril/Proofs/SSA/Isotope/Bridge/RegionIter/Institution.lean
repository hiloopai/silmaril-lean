module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Institution.Functor.Thms
public import Silmaril.SSA.Isotope.Bridge.CaseSSA.Thms

/-! # Proofs: native region and compiled LetIter rooms -/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open Silmaril.Logic.Institution (Room)
open Silmaril.Isotope.Theory (TypingIndex)
open LambdaSSA.Semantics.Categorical (denoteRegion RegionTypingCoherent)
open LetIter.Semantics.Categorical (TypeModel InstructionModel denote)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer, HasType → IHasType

variable {τ ε : Type} [TypeFormers τ] {P Q S : InstrSig τ ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

namespace NativeProofs

section Denote

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]
  {M : TypeModel τ V}

omit [SymmetricCategory V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  [StrongElgotFreydCategory J] in
theorem transportArrow_eq {A A' B B' : τ} (hs : A = A') (ht : B = B') (f : J.obj (M.obj A) ⟶ J.obj (M.obj B)) :
    transportArrow (J := J) (M := M) hs ht f =
      J.map (eqToHom (congrArg M.obj hs.symm)) ≫ f ≫ J.map (eqToHom (congrArg M.obj ht)) := by
  subst hs
  subst ht
  simp [transportArrow]

theorem denote_castResult {Φ : Type} [HasTy Φ τ] [InstructionModel J M Φ] {Γ : Ctx Empty τ} {n : Nat}
    {β : BoundCtx τ n} {a : ITm Empty Φ n} {A B : τ} (e : A = B) (d : IDer Φ Γ β a A) :
    denote J M (castResult e d) = denote J M d ≫ J.map (eqToHom (congrArg M.obj e)) := by
  subst e
  simp [castResult]

/-- Relabelled derivations denote, under the original interpretation, what the
original derivations denote under the restricted interpretation. -/
theorem denote_relabel (g : P ⟶ Q) (I : InstructionModel J M Q.Instr) {Γ : Ctx Empty τ} {n : Nat}
    {β : BoundCtx τ n} {a : ITm Empty P.Instr n} {A : τ} (d : IDer P.Instr Γ β a A) :
    (letI := I; denote J M (relabel g d)) = (letI := restrictInstructions g I; denote J M d) := by
  let _ := I
  induction d with
  | fv h => rfl
  | bv => rfl
  | @op _ _ f _ ha ih =>
      change denote J M (castResult (g.target f) (.op (castResult (g.source f).symm (relabel g ha)))) = _
      rw [denote_castResult]
      change (denote J M (castResult (g.source f).symm (relabel g ha)) ≫ I.denote (g.instr f)) ≫ _ = _
      rw [denote_castResult, ih]
      change _ = (letI := restrictInstructions g I; denote J M ha) ≫
        transportArrow (g.source f) (g.target f) (I.denote (g.instr f))
      rw [transportArrow_eq]
      simp only [Category.assoc]
  | let₁ ha hb iha ihb =>
      change LetIter.ProofRelevant.Semantics.Categorical.bind J (denote J M (relabel g ha))
        (J.map _ ≫ denote J M (relabel g hb)) = _
      rw [iha, ihb]
      rfl
  | unit => rfl
  | pair ha hb iha ihb =>
      change LetIter.ProofRelevant.Semantics.Categorical.pair J (denote J M (relabel g ha))
        (denote J M (relabel g hb)) ≫ _ = _
      rw [iha, ihb]
      rfl
  | let₂ ha hc iha ihc =>
      change LetIter.ProofRelevant.Semantics.Categorical.bind J (denote J M (relabel g ha))
        (J.map _ ≫ J.map _ ≫ denote J M (relabel g hc)) = _
      rw [iha, ihc]
      rfl
  | inl ha ih =>
      change denote J M (relabel g ha) ≫ _ = _
      rw [ih]
      rfl
  | inr hb ih =>
      change denote J M (relabel g hb) ≫ _ = _
      rw [ih]
      rfl
  | case he hl hr ihe ihl ihr =>
      change LetIter.ProofRelevant.Semantics.Categorical.caseWithContext J (denote J M (relabel g he) ≫ _)
        (J.map _ ≫ denote J M (relabel g hl)) (J.map _ ≫ denote J M (relabel g hr)) = _
      rw [ihe, ihl, ihr]
      rfl
  | abort ha ih =>
      change denote J M (relabel g ha) ≫ _ = _
      rw [ih]
      rfl
  | iter ha hb iha ihb =>
      change LetIter.ProofRelevant.Semantics.Categorical.bind J (denote J M (relabel g ha))
        (LetIter.ProofRelevant.Semantics.Categorical.contextualLoop J
          (J.map _ ≫ denote J M (relabel g hb) ≫ _)) = _
      rw [iha, ihb]
      rfl

end Denote

section Syntax

open Morphism.SSAIter

variable {Φ Ψ : Type} (f : Φ → Ψ)

theorem embed_mapInstr : ∀ {n : Nat} (t : LetCase.LocallyNameless.Tm Empty Φ n),
    (Morphism.CaseIter.embed t).mapInstr f = Morphism.CaseIter.embed (t.mapInstr f)
  | _, .fv x => x.elim
  | _, .bv _ => rfl
  | _, .op _ a => by simp [Morphism.CaseIter.embed, LetCase.LocallyNameless.Tm.mapInstr, embed_mapInstr a]
  | _, .let₁ a b => by
      simp [Morphism.CaseIter.embed, LetCase.LocallyNameless.Tm.mapInstr, embed_mapInstr a, embed_mapInstr b]
  | _, .unit => rfl
  | _, .pair a b => by
      simp [Morphism.CaseIter.embed, LetCase.LocallyNameless.Tm.mapInstr, embed_mapInstr a, embed_mapInstr b]
  | _, .let₂ a b => by
      simp [Morphism.CaseIter.embed, LetCase.LocallyNameless.Tm.mapInstr, embed_mapInstr a, embed_mapInstr b]
  | _, .inl a => by simp [Morphism.CaseIter.embed, LetCase.LocallyNameless.Tm.mapInstr, embed_mapInstr a]
  | _, .inr a => by simp [Morphism.CaseIter.embed, LetCase.LocallyNameless.Tm.mapInstr, embed_mapInstr a]
  | _, .case e l r => by
      simp [Morphism.CaseIter.embed, LetCase.LocallyNameless.Tm.mapInstr, embed_mapInstr e, embed_mapInstr l,
        embed_mapInstr r]
  | _, .abort a => by simp [Morphism.CaseIter.embed, LetCase.LocallyNameless.Tm.mapInstr, embed_mapInstr a]

theorem encodeExpr_mapInstr {n : Nat} (a : LambdaSSA.Tm Φ) (h : a.Scoped n) (h' : (a.mapInstr f).Scoped n) :
    (encodeExpr a h).mapInstr f = encodeExpr (a.mapInstr f) h' := by
  have e : Morphism.CaseSSA.ofScoped (a.mapInstr f) h' = (Morphism.CaseSSA.ofScoped a h).mapInstr f :=
    Morphism.CaseSSA.erase_injective (by rw [Morphism.CaseSSA.erase_ofScoped, Morphism.CaseSSA.erase_mapInstr, Morphism.CaseSSA.erase_ofScoped])
  simp only [encodeExpr, embed_mapInstr, e]

theorem inject_mapInstr {n : Nat} (a : ITm Empty Φ n) : ∀ {k : Nat} (i : Fin k),
    (inject i a).mapInstr f = inject i (a.mapInstr f)
  | 0, i => i.elim0
  | k + 1, i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · change (ITm.inr (inject j a)).mapInstr f = ITm.inr (inject j (a.mapInstr f))
        rw [LetIter.LocallyNameless.Tm.mapInstr_inr, inject_mapInstr a j]

theorem emitCFG_mapInstr {blocks exits n : Nat} (i : Fin (blocks + exits)) (a : ITm Empty Φ n) :
    (emitCFG (blocks := blocks) (exits := exits) i a).mapInstr f = emitCFG i (a.mapInstr f) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [emitCFG, inject_mapInstr]
  · simp [emitCFG, inject_mapInstr]

theorem dispatch_mapInstr : ∀ {k n : Nat} (a : ITm Empty Φ n) (bs : Fin k → ITm Empty Φ (n + 1)),
    (dispatch a bs).mapInstr f = dispatch (a.mapInstr f) (fun i => (bs i).mapInstr f)
  | 0, _, a, _ => rfl
  | k + 1, _, a, bs => by
      change ITm.case (a.mapInstr f) ((bs 0).mapInstr f)
        ((dispatch (.bv 0) (fun i => (bs i.succ).underBinder)).mapInstr f) = _
      rw [dispatch_mapInstr]
      simp only [LetIter.LocallyNameless.Tm.mapInstr_bv, LetIter.LocallyNameless.Tm.mapInstr_underBinder]
      rfl

theorem encodeDispatch_mapInstr {blocks n : Nat} (e : ITm Empty Φ n) (b : Fin blocks → ITm Empty Φ (n + 1)) :
    (encodeDispatch e b).mapInstr f = encodeDispatch (e.mapInstr f) (fun i => (b i).mapInstr f) := by
  simp only [encodeDispatch, LetIter.LocallyNameless.Tm.mapInstr_case, LetIter.LocallyNameless.Tm.mapInstr_bv,
    LetIter.LocallyNameless.Tm.mapInstr_iter, LetIter.LocallyNameless.Tm.mapInstr_underBinder, dispatch_mapInstr]

theorem encodeRegionWith_mapInstr (r : LambdaSSA.Region Φ) : ∀ {labels n : Nat} (hs : r.Scoped labels n)
    (hs' : (r.mapInstr f).Scoped labels n)
    (emit : {n : Nat} → Fin labels → ITm Empty Φ n → ITm Empty Φ n)
    (emit' : {n : Nat} → Fin labels → ITm Empty Ψ n → ITm Empty Ψ n),
    (∀ {n : Nat} (i : Fin labels) (a : ITm Empty Φ n), (emit i a).mapInstr f = emit' i (a.mapInstr f)) →
    (encodeRegionWith emit r hs).mapInstr f = encodeRegionWith emit' (r.mapInstr f) hs' := by
  induction r with
  | br label arg =>
    intro labels n hs hs' emit emit' hnat
    exact (hnat _ _).trans (congrArg _ (encodeExpr_mapInstr f arg _ _))
  | let₁ value body ih =>
    intro labels n hs hs' emit emit' hnat
    exact congrArg₂ ITm.let₁ (encodeExpr_mapInstr f value _ _) (ih hs.2 hs'.2 emit emit' hnat)
  | let₂ value body ih =>
    intro labels n hs hs' emit emit' hnat
    exact congrArg₂ ITm.let₂ (encodeExpr_mapInstr f value _ _) (ih hs.2 hs'.2 emit emit' hnat)
  | case discr left right ihl ihr =>
    intro labels n hs hs' emit emit' hnat
    change ITm.case _ _ _ = ITm.case _ _ _
    rw [encodeExpr_mapInstr f discr _ hs'.1, ihl hs.2.1 hs'.2.1 emit emit' hnat,
      ihr hs.2.2 hs'.2.2 emit emit' hnat]
  | cfg entry count blocks ihe ihb =>
    intro labels n hs hs' emit emit' hnat
    change (dispatch (encodeDispatch _ _) (fun i => emit i (.bv 0))).mapInstr f =
      dispatch (encodeDispatch _ _) (fun i => emit' i (.bv 0))
    rw [dispatch_mapInstr, encodeDispatch_mapInstr,
      ihe hs.1 hs'.1 _ _ (fun i a => emitCFG_mapInstr f i a)]
    congr 1
    · congr 1
      funext i
      exact ihb i (hs.2 i) (hs'.2 i) _ _ (fun i a => emitCFG_mapInstr f i a)
    · funext i
      exact hnat i (.bv 0)

theorem encodeRegion_mapInstr {r : LambdaSSA.Region Φ} {labels n : Nat} (hs : r.Scoped labels n)
    (hs' : (r.mapInstr f).Scoped labels n) :
    (encodeRegion r hs).mapInstr f = encodeRegion (r.mapInstr f) hs' :=
  encodeRegionWith_mapInstr f r hs hs' _ _ (fun i a => inject_mapInstr f a i)

end Syntax

section Rooms

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]

theorem functor_ext_from_discrete {M D : Type*} [Category* M] [IsDiscrete M]
    [Category* D] {F G : M ⥤ D} (h : ∀ K, F.obj K = G.obj K) : F = G := by
  refine Functor.ext_of_iso (NatIso.ofComponents (fun K => eqToIso (h K)) ?_) h (fun _ => rfl)
  intro K L f
  obtain rfl := obj_ext_of_isDiscrete f
  have hf : f = 𝟙 K := Subsingleton.elim _ _
  subst f
  simp

instance regionDiscrete (P : InstrSig τ ε) : IsDiscrete (regionRoom J P).Mod where
  subsingleton _ _ :=
    (ShrinkHoms.inverse.{0} (Discrete (CoherentRegionModel J P))).map_injective.subsingleton
  eq_of_hom f :=
    congrArg (ShrinkHoms.toShrinkHoms ∘ Discrete.mk)
      (Discrete.eq_of_hom ((ShrinkHoms.inverse.{0} (Discrete (CoherentRegionModel J P))).map f))

instance iterDiscrete (P : InstrSig τ ε) : IsDiscrete (iterRoom J P).Mod where
  subsingleton _ _ :=
    (ShrinkHoms.inverse.{0} (Discrete (IterModel J P))).map_injective.subsingleton
  eq_of_hom f :=
    congrArg (ShrinkHoms.toShrinkHoms ∘ Discrete.mk)
      (Discrete.eq_of_hom ((ShrinkHoms.inverse.{0} (Discrete (IterModel J P))).map f))

theorem regionSat_map_iff (g : P ⟶ Q) (K : CoherentRegionModel J Q) (e : RegionEquation P) :
    (letI := K.instructions; denoteRegion J K.types (mapRegionSide g e.2.1).2) =
        (letI := K.instructions; denoteRegion J K.types (mapRegionSide g e.2.2).2) ↔
      (letI := (K.reduct g).instructions; denoteRegion J (K.reduct g).types e.2.1.2) =
        (letI := (K.reduct g).instructions; denoteRegion J (K.reduct g).types e.2.2.2) := by
  change _ ↔ (letI := restrictInstructions g K.instructions; denoteRegion J K.types e.2.1.2) =
    (letI := restrictInstructions g K.instructions; denoteRegion J K.types e.2.2.2)
  rw [K.denoteRegion_reduct g e.2.1.2, K.denoteRegion_reduct g e.2.2.2]
  rfl

theorem mapRegionEquation_id (e : RegionEquation P) : mapRegionEquation (𝟙 P) e = e := by
  obtain ⟨i, ⟨r, hr⟩, ⟨r', hr'⟩⟩ := e
  change (⟨i, ⟨r.mapInstr id, _⟩, ⟨r'.mapInstr id, _⟩⟩ : RegionEquation P) = _
  simp only [LambdaSSA.Region.mapInstr_id]

theorem mapRegionEquation_comp (f : P ⟶ Q) (g : Q ⟶ S) (e : RegionEquation P) :
    mapRegionEquation (f ≫ g) e = mapRegionEquation g (mapRegionEquation f e) := by
  obtain ⟨i, ⟨r, hr⟩, ⟨r', hr'⟩⟩ := e
  change (⟨i, ⟨r.mapInstr (g.instr ∘ f.instr), _⟩, ⟨r'.mapInstr (g.instr ∘ f.instr), _⟩⟩ : RegionEquation S) =
    ⟨i, ⟨(r.mapInstr f.instr).mapInstr g.instr, _⟩, ⟨(r'.mapInstr f.instr).mapInstr g.instr, _⟩⟩
  simp only [LambdaSSA.Region.mapInstr_comp]

/-- Restricting a LetIter-coherent model keeps LetIter coherence. -/
theorem iter_reduct_coherent (g : P ⟶ Q) (K : IterModel J Q) :
    letI := (K.val.reduct g).instructions
    LetIter.Semantics.Categorical.TypingCoherent (ν := Empty) J (K.val.reduct g).types P.Instr := by
  intro Γ n β t A d d'
  change (letI := restrictInstructions g K.val.instructions; denote J K.val.types d) =
    (letI := restrictInstructions g K.val.instructions; denote J K.val.types d')
  rw [← denote_relabel g K.val.instructions d, ← denote_relabel g K.val.instructions d']
  exact K.2 _ _

theorem iterSat_map_iff (g : P ⟶ Q) (K : IterModel J Q) (e : IterEquation P) :
    (∀ (da : IDer Q.Instr Γ₀ e.1.bound (mapIterSide g e.2.1).1 e.1.result)
        (db : IDer Q.Instr Γ₀ e.1.bound (mapIterSide g e.2.2).1 e.1.result),
        (letI := K.val.instructions; denote J K.val.types da) = (letI := K.val.instructions; denote J K.val.types db)) ↔
      (∀ (da : IDer P.Instr Γ₀ e.1.bound e.2.1.1 e.1.result) (db : IDer P.Instr Γ₀ e.1.bound e.2.2.1 e.1.result),
        (letI := (K.val.reduct g).instructions; denote J (K.val.reduct g).types da) =
          (letI := (K.val.reduct g).instructions; denote J (K.val.reduct g).types db)) := by
  constructor
  · intro h da db
    change (letI := restrictInstructions g K.val.instructions; denote J K.val.types da) =
      (letI := restrictInstructions g K.val.instructions; denote J K.val.types db)
    rw [← denote_relabel g K.val.instructions da, ← denote_relabel g K.val.instructions db]
    exact h _ _
  · intro h da' db'
    obtain ⟨da⟩ := LetIter.LocallyNameless.Derivation.ofHasType e.2.1.2
    obtain ⟨db⟩ := LetIter.LocallyNameless.Derivation.ofHasType e.2.2.2
    have hab := h da db
    change (letI := restrictInstructions g K.val.instructions; denote J K.val.types da) =
      (letI := restrictInstructions g K.val.instructions; denote J K.val.types db) at hab
    rw [← denote_relabel g K.val.instructions da, ← denote_relabel g K.val.instructions db] at hab
    rw [K.2 da' (relabel g da), K.2 db' (relabel g db)]
    exact hab

theorem mapIterEquation_id (e : IterEquation P) : mapIterEquation (𝟙 P) e = e := by
  refine Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
  · exact LetIter.LocallyNameless.Tm.mapInstr_id _
  · exact LetIter.LocallyNameless.Tm.mapInstr_id _

theorem mapIterEquation_comp (f : P ⟶ Q) (g : Q ⟶ S) (e : IterEquation P) :
    mapIterEquation (f ≫ g) e = mapIterEquation g (mapIterEquation f e) := by
  refine Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
  · exact (LetIter.LocallyNameless.Tm.mapInstr_comp f.instr g.instr _).symm
  · exact (LetIter.LocallyNameless.Tm.mapInstr_comp f.instr g.instr _).symm

theorem encodeEquation_map (g : P ⟶ Q) (e : RegionEquation P) :
    encodeEquation (mapRegionEquation g e) = mapIterEquation g (encodeEquation e) := by
  refine Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
  · exact (encodeRegion_mapInstr g.instr e.2.1.scoped _).symm
  · exact (encodeRegion_mapInstr g.instr e.2.2.scoped _).symm

/-- **Satisfaction of compiled equations.** In a LetIter-coherent model with
central context diagonals, a native region equation holds exactly when its
compiled LetIter equation holds. -/
theorem encodeSat_iff [FreydCategory.CentralUnit J]
    (central : ∀ X : V, PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv))
    (K : IterModel J P) (e : RegionEquation P) :
    (∀ (da : IDer P.Instr Γ₀ (encodeEquation e).1.bound (encodeEquation e).2.1.1 (encodeEquation e).1.result)
        (db : IDer P.Instr Γ₀ (encodeEquation e).1.bound (encodeEquation e).2.2.1 (encodeEquation e).1.result),
        (letI := K.val.instructions; denote J K.val.types da) = (letI := K.val.instructions; denote J K.val.types db)) ↔
      (letI := K.val.instructions; denoteRegion J K.val.types e.2.1.2) =
        (letI := K.val.instructions; denoteRegion J K.val.types e.2.2.2) := by
  let _ := K.val.instructions
  let _ := K.val.coherent
  have hreg : ∀ (s : RegionSide P e.1)
      (d : IDer P.Instr Γ₀ e.1.ctx (Morphism.SSAIter.encodeRegion s.1 s.scoped) (SSA.FiniteSum.sumTy e.1.exits)),
      denoteRegion J K.val.types s.2 = J.map (LambdaSSA.Acyclic.contextMap K.val.types e.1.ctx) ≫
        denote J K.val.types d ≫ J.map (Morphism.SSAIter.decSum K.val.types e.1.exits) :=
    fun s d => Morphism.SSAIter.denoteRegion_encodeRegion J K.val.types central K.2 s.scoped s.2 d
  constructor
  · intro h
    obtain ⟨da⟩ := LetIter.LocallyNameless.Derivation.ofHasType (encodeEquation e).2.1.2
    obtain ⟨db⟩ := LetIter.LocallyNameless.Derivation.ofHasType (encodeEquation e).2.2.2
    rw [hreg e.2.1 da, hreg e.2.2 db]
    exact congrArg (fun x => J.map (LambdaSSA.Acyclic.contextMap K.val.types e.1.ctx) ≫ x ≫
      J.map (Morphism.SSAIter.decSum K.val.types e.1.exits)) (h da db)
  · intro h da db
    rw [hreg e.2.1 da, hreg e.2.2 db] at h
    exact (Morphism.SSAIter.transport_cancel_sum J K.val.types).1 h

end Rooms

end NativeProofs

end Silmaril.Isotope.Institution.Acyclic.Native
