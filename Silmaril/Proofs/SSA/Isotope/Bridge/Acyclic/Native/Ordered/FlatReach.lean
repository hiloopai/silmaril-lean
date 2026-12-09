module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Exit.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FixedJ.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExit.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Native.Comparison.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Roundtrip.CfgEta.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Syntactic.Join.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Syntactic.Thms

/-! # Proofs: ordered validity of reachable-ranked flat tables at their original exits -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open Region (packedExitType unpackExits)
open LambdaSSA.Semantics.Categorical (denoteRegion)
open LetIter.Semantics.Categorical (TypeModel InstructionModel ofTypeModel)
open LetIter.Semantics.Categorical.Ordered.TraceModel (traceHomPreorder)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)
open FlatLetCase (Witness entryCheck compileReachable exitReachable)

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

variable {n : Nat} {β : BoundCtx (Ty α) n} {blocks blocks' exits : Nat} {Rr : Fin blocks → Ty α}
  {Rr' : Fin blocks' → Ty α} {D : Fin exits → Ty α}
  {g : FiniteCFG (TSig G gsrc gtrg K P src trg a₀) blocks exits n}
  {g' : FiniteCFG (TSig G gsrc gtrg K P src trg a₀) blocks' exits n}

omit [∀ k, Preorder (P k)] in
/-- A native single-exit replay of guarded packed code survives the decoder. -/
theorem unpackLink_congr {L : LCtx (Ty α)} (c d : Code Σ' β (packedExitType L))
    (h : PureReplayEqv TEff.pure β.toList (c.guardedSSA 0) (d.guardedSSA 0) [packedExitType L]) :
    PureReplayEqv TEff.pure β.toList (unpackLink L (c.guardedSSA 0)) (unpackLink L (d.guardedSSA 0)) L := by
  have hgc := c.guardedSSA_valueBranches (rfl : At [packedExitType L] 0 _)
  have hgd := d.guardedSSA_valueBranches (rfl : At [packedExitType L] 0 _)
  have hσ : Region.LSubst.HasType β.toList [packedExitType L] L (fun _ => (unpackExits L : Region Σ')) :=
    fun _ _ hi => (Region.unpackExits_valueFamily (Φ := Σ') β.toList L hi).hasType
  have hu : Region.ValueBranches (packedExitType L :: β.toList) (unpackExits L : Region Σ') L :=
    Region.unpackExits_valueFamily (Φ := Σ') β.toList L (rfl : At [packedExitType L] 0 _)
  have shift : (fun j => [packedExitType L].length + j) = Nat.succ := by
    funext j; simp only [List.length_singleton]; omega
  have link (e : Code Σ' β (packedExitType L))
      (he : Region.ValueBranches β.toList (e.guardedSSA 0) [packedExitType L]) :
      PureReplayEqv TEff.pure β.toList (unpackLink L (e.guardedSSA 0))
        ((e.guardedSSA 0).lsubst (fun _ => unpackExits L)) L := by
    have := Region.Paper.Extension.Eqv.paper (Seed := PureReplaySeed (α := α) (Φ := Σ') TEff.pure)
      (Region.Paper.linkedJoin he hu)
    unfold unpackLink Region.linkExits
    rw [shift]
    exact this
  exact (link c hgc).trans ((h.lsubstPost hgc hgd hσ).trans (link d hgd).symm)

omit [∀ k, Preorder (P k)] in
theorem reify_eq {m : Nat} {γ : BoundCtx (Ty α) m} {t t' : LetCase.LocallyNameless.Tm Empty Σ' m}
    {A : Ty α} (h : t = t') (d : LetCase.LocallyNameless.Derivation Σ' (.nil : Ctx Empty (Ty α)) γ t A)
    (d' : LetCase.LocallyNameless.Derivation Σ' (.nil : Ctx Empty (Ty α)) γ t' A) (i : Nat) :
    (Code.ofLetCase d).guardedSSA i = (Code.ofLetCase d').guardedSSA i := by
  subst h
  unfold Code.guardedSSA
  rw [Code.ofLetCase_toSSA_eq d d' i]

omit [∀ k, Preorder (P k)] in
theorem pure_roundTrip {A : Ty α} (c : Code Σ' β A) :
    PureReplayEqv TEff.pure β.toList (c.guardedSSA 0) ((Code.ofLetCase c.toLetCase.2).guardedSSA 0) [A] :=
  Positional.Capture.Code.roundTrip_in (RS := PureReplaySeed (α := α) (Φ := Σ') TEff.pure)
    (pe := TEff.pure) c (rfl : At [A] 0 A)


omit [∀ k, Preorder (P k)] in
/-- **The original flat CFG and the decoded compiled code agree natively.** -/
theorem compileReachable_unpack_proof (w : Witness g β Rr D) (ranked : entryCheck g = true) :
    PureReplayEqv TEff.pure β.toList g.erase
      (unpackLink (List.ofFn D) ((compileReachable w ranked).guardedSSA 0)) (List.ofFn D) := by
  have e1 : PureReplayEqv TEff.pure β.toList g.erase (exitReachable w ranked).toSSA (List.ofFn D) :=
    (FlatLetCase.exitReachable_replay w ranked).mapSeed (fun h => Or.inl (Or.inl h))
  have e2 := (exitReachable w ranked).unpack_roundTrip
  have a := pure_roundTrip (exitReachable w ranked).encode
  have b := pure_roundTrip (compileReachable w ranked)
  have mid := reify_eq (FlatLetCase.exitReachable_term w ranked)
    (exitReachable w ranked).encode.toLetCase.2 (compileReachable w ranked).toLetCase.2 0
  rw [mid] at a
  exact e1.trans (e2.trans (unpackLink_congr _ _ (a.trans b.symm)))

theorem valid_trans {L : Fin exits → Ty α} {r s t : Region Σ'}
    {hr : Region.HasType β.toList r (List.ofFn L)} {hs : Region.HasType β.toList s (List.ofFn L)}
    {ht : Region.HasType β.toList t (List.ofFn L)}
    (h1 : Morphism.SSAIter.OrderedRegionValidity TEff.pure R hr hs)
    (h2 : Morphism.SSAIter.OrderedRegionValidity TEff.pure R hs ht) :
    Morphism.SSAIter.OrderedRegionValidity TEff.pure R hr ht := by
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord laws coh shared pure sound
  let _ := ord
  exact le_trans (h1 J M ord laws coh shared pure sound) (h2 J M ord laws coh shared pure sound)

theorem fixed_trans {L : Fin exits → Ty α} {r s t : Region Σ'}
    {hr : Region.HasType β.toList r (List.ofFn L)} {hs : Region.HasType β.toList s (List.ofFn L)}
    {ht : Region.HasType β.toList t (List.ofFn L)}
    {V C : Type 1} [Category.{0} V] [Category.{0} C]
    [CartesianMonoidalCategory V] [SymmetricCategory V]
    [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
    [HasFiniteCoproducts V] [HasFiniteCoproducts C]
    [DistributiveTensor V] [DistributivePremonoidalCategory C]
    [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]
    [FreydCategory.CentralUnit J] {M : TypeModel (Ty α) V} {ord : ∀ X Y : C, Preorder (X ⟶ Y)}
    (h1 : FixedInterpretationValidity TEff.pure R J M ord hr hs)
    (h2 : FixedInterpretationValidity TEff.pure R J M ord hs ht) :
    FixedInterpretationValidity TEff.pure R J M ord hr ht := by
  intro inst laws coh shared pure sound
  let _ := ord
  exact le_trans (h1 laws coh shared pure sound) (h2 laws coh shared pure sound)


/-- **Completeness at the original flat interface** for reachable-ranked tables. -/
theorem flat_exitLe_iff_valid_proof (w : Witness g β Rr D) (r : entryCheck g = true) (w' : Witness g' β Rr' D) (r' : entryCheck g' = true) :
    ExitLe β (List.ofFn D) g.erase g'.erase ↔
      Morphism.SSAIter.OrderedRegionValidity TEff.pure R w.flatTyped.erase w'.flatTyped.erase := by
  have e := (FlatLetCase.exitReachable_replay w r).mapSeed
    (Target := PureReplaySeed (α := α) (Φ := Σ') TEff.pure) (fun h => Or.inl (Or.inl h))
  have e' := (FlatLetCase.exitReachable_replay w' r').mapSeed
    (Target := PureReplaySeed (α := α) (Φ := Σ') TEff.pure) (fun h => Or.inl (Or.inl h))
  refine ⟨fun h => h.sound w.flatTyped.erase w'.flatTyped.erase, fun hv => ?_⟩
  have back : Morphism.SSAIter.OrderedRegionValidity TEff.pure R
      (exitReachable w r).toSSA_hasType w.flatTyped.erase :=
    (ExitLe.eqv (β := β) e.symm).sound _ _
  have fwd : Morphism.SSAIter.OrderedRegionValidity TEff.pure R
      w'.flatTyped.erase (exitReachable w' r').toSSA_hasType :=
    (ExitLe.eqv (β := β) e').sound _ _
  have hfe := ((exitReachable w r).exitLe_iff_valid (exitReachable w' r')).mpr
    (valid_trans (valid_trans back hv) fwd)
  exact (ExitLe.eqv e).trans (hfe.trans (ExitLe.eqv e'.symm))

/-- Completeness at one fixed functor, type model and order, for the flat
tables, from the same statement for their structured expansions. -/
theorem flat_exitLe_iff_traceValid_proof (w : Witness g β Rr D) (r : entryCheck g = true) (w' : Witness g' β Rr' D) (r' : entryCheck g' = true) :
    ExitLe β (List.ofFn D) g.erase g'.erase ↔
      FixedInterpretationValidity TEff.pure R
        (Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α (TSig G gsrc gtrg K P src trg a₀))))
        (ofTypeModel (CVal α (TSig G gsrc gtrg K P src trg a₀))) (fun X Y => traceHomPreorder X Y)
        w.flatTyped.erase w'.flatTyped.erase := by
  have e := (FlatLetCase.exitReachable_replay w r).mapSeed
    (Target := PureReplaySeed (α := α) (Φ := Σ') TEff.pure) (fun h => Or.inl (Or.inl h))
  have e' := (FlatLetCase.exitReachable_replay w' r').mapSeed
    (Target := PureReplaySeed (α := α) (Φ := Σ') TEff.pure) (fun h => Or.inl (Or.inl h))
  refine ⟨fun h => FixedRegionValidity.interp
    (Morphism.SSAIter.OrderedRegionValidity.fixed (h.sound w.flatTyped.erase w'.flatTyped.erase) _) _ _,
    fun hv => ?_⟩
  have back : FixedInterpretationValidity TEff.pure R
      (Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α (TSig G gsrc gtrg K P src trg a₀))))
      (ofTypeModel (CVal α (TSig G gsrc gtrg K P src trg a₀))) (fun X Y => traceHomPreorder X Y)
      (exitReachable w r).toSSA_hasType w.flatTyped.erase :=
    FixedRegionValidity.interp (Morphism.SSAIter.OrderedRegionValidity.fixed
      ((ExitLe.eqv (β := β) e.symm).sound _ _) _) _ _
  have fwd : FixedInterpretationValidity TEff.pure R
      (Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α (TSig G gsrc gtrg K P src trg a₀))))
      (ofTypeModel (CVal α (TSig G gsrc gtrg K P src trg a₀))) (fun X Y => traceHomPreorder X Y)
      w'.flatTyped.erase (exitReachable w' r').toSSA_hasType :=
    FixedRegionValidity.interp (Morphism.SSAIter.OrderedRegionValidity.fixed
      ((ExitLe.eqv (β := β) e').sound _ _) _) _ _
  have hfe := ((exitReachable w r).exitLe_iff_traceValid (exitReachable w' r')).mpr
    (fixed_trans (fixed_trans back hv) fwd)
  exact (ExitLe.eqv e).trans (hfe.trans (ExitLe.eqv e'.symm))


open LetCase.LocallyNameless (Refinement) in
open LetCase.Structural.Reply (Γ₀) in
/-- `ExitLe` between flat tables is compiled refinement of the terms emitted by
`compileReachable`. -/
theorem flat_exitLe_iff_refine_proof (w : Witness g β Rr D) (r : entryCheck g = true) (w' : Witness g' β Rr' D) (r' : entryCheck g' = true) :
    ExitLe β (List.ofFn D) g.erase g'.erase ↔
      Refinement TEff.pure Γ₀ (LetCase.Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
        (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))) β (compileReachable w r).toLetCase.1
        (compileReachable w' r').toLetCase.1 (packedExitType (List.ofFn D)) := by
  have e := (FlatLetCase.exitReachable_replay w r).mapSeed
    (Target := PureReplaySeed (α := α) (Φ := Σ') TEff.pure) (fun h => Or.inl (Or.inl h))
  have e' := (FlatLetCase.exitReachable_replay w' r').mapSeed
    (Target := PureReplaySeed (α := α) (Φ := Σ') TEff.pure) (fun h => Or.inl (Or.inl h))
  rw [← FlatLetCase.exitReachable_term w r, ← FlatLetCase.exitReachable_term w' r',
    ← (exitReachable w r).exitLe_iff_refine (exitReachable w' r')]
  exact ⟨fun h => (ExitLe.eqv e.symm).trans (h.trans (ExitLe.eqv e')),
    fun h => (ExitLe.eqv e).trans (h.trans (ExitLe.eqv e'.symm))⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
