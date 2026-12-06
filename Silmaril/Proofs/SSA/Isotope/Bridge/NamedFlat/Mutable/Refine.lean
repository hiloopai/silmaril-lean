module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.InstructionMap.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Version.InstructionMap.Thms
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Thms
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.Soundness.Thms
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Thms
public import Silmaril.Semantics.ITree.Signature.Map.Thms
public import Silmaril.Semantics.ITree.Signature.Thms

/-! # Proofs: native label-lowering refinement -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL

universe w

section Zip

variable {V K : Type w} {F : Type} [DecidableEq V] [DecidableEq K] {le : F → F → Bool}

theorem opLe_zip : ∀ {o o' : Op V F}, opLe le o o' = true →
    ∃ c : Op V (LePair le), c.mapOp LePair.lo = o ∧ c.mapOp LePair.hi = o'
  | .val a, .val b, h => by
    simp only [opLe, decide_eq_true_eq] at h
    subst h
    exact ⟨.val a, rfl, rfl⟩
  | .app f a, .app g b, h => by
    simp only [opLe, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hl, rfl⟩ := h
    exact ⟨.app ⟨(f, g), hl⟩ a, rfl, rfl⟩
  | .inl a, .inl b, h => by
    simp only [opLe, decide_eq_true_eq] at h
    subst h
    exact ⟨.inl a, rfl, rfl⟩
  | .inr a, .inr b, h => by
    simp only [opLe, decide_eq_true_eq] at h
    subst h
    exact ⟨.inr a, rfl, rfl⟩
  | .abort a, .abort b, h => by
    simp only [opLe, decide_eq_true_eq] at h
    subst h
    exact ⟨.abort a, rfl, rfl⟩
  | .val _, .app _ _, h | .val _, .inl _, h | .val _, .inr _, h | .val _, .abort _, h
  | .app _ _, .val _, h | .app _ _, .inl _, h | .app _ _, .inr _, h | .app _ _, .abort _, h
  | .inl _, .val _, h | .inl _, .app _ _, h | .inl _, .inr _, h | .inl _, .abort _, h
  | .inr _, .val _, h | .inr _, .app _ _, h | .inr _, .inl _, h | .inr _, .abort _, h
  | .abort _, .val _, h | .abort _, .app _ _, h | .abort _, .inl _, h | .abort _, .inr _, h => by
    simp [opLe] at h

theorem termLe_zip : ∀ {t t' : CFG.Term V K F}, termLe le t t' = true →
    ∃ c : CFG.Term V K (LePair le), c.mapOp LePair.lo = t ∧ c.mapOp LePair.hi = t'
  | .br k a, .br k' a', h => by
    simp only [termLe, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.br k a, rfl, rfl⟩
  | .case o x t y u, .case o' x' t' y' u', h => by
    simp only [termLe, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨ho, rfl⟩, ht⟩, rfl⟩, hu⟩ := h
    obtain ⟨co, hco, hco'⟩ := opLe_zip ho
    obtain ⟨ct, hct, hct'⟩ := termLe_zip ht
    obtain ⟨cu, hcu, hcu'⟩ := termLe_zip hu
    exact ⟨.case co x ct y cu, by simp [CFG.Term.mapOp, hco, hct, hcu], by simp [CFG.Term.mapOp, hco', hct', hcu']⟩
  | .br _ _, .case _ _ _ _ _, h | .case _ _ _ _ _, .br _ _, h => by simp [termLe] at h

theorem bodyLe_zip : ∀ {b b' : CFG.Body V K F}, bodyLe le b b' = true →
    ∃ c : CFG.Body V K (LePair le), c.mapOp LePair.lo = b ∧ c.mapOp LePair.hi = b'
  | .let1 x o b, .let1 x' o' b', h => by
    simp only [bodyLe, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, ho⟩, hb⟩ := h
    obtain ⟨co, hco, hco'⟩ := opLe_zip ho
    obtain ⟨cb, hcb, hcb'⟩ := bodyLe_zip hb
    exact ⟨.let1 x co cb, by simp [CFG.Body.mapOp, hco, hcb], by simp [CFG.Body.mapOp, hco', hcb']⟩
  | .let2 x y o b, .let2 x' y' o' b', h => by
    simp only [bodyLe, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, ho⟩, hb⟩ := h
    obtain ⟨co, hco, hco'⟩ := opLe_zip ho
    obtain ⟨cb, hcb, hcb'⟩ := bodyLe_zip hb
    exact ⟨.let2 x y co cb, by simp [CFG.Body.mapOp, hco, hcb], by simp [CFG.Body.mapOp, hco', hcb']⟩
  | .term t, .term t', h => by
    simp only [bodyLe] at h
    obtain ⟨ct, hct, hct'⟩ := termLe_zip h
    exact ⟨.term ct, by simp [CFG.Body.mapOp, hct], by simp [CFG.Body.mapOp, hct']⟩
  | .let1 _ _ _, .let2 _ _ _ _, h | .let1 _ _ _, .term _, h | .let2 _ _ _ _, .let1 _ _ _, h
  | .let2 _ _ _ _, .term _, h | .term _, .let1 _ _ _, h | .term _, .let2 _ _ _ _, h => by simp [bodyLe] at h

theorem blocksLe_zip : ∀ {bs bs' : List (K × CFG.Block V K F)}, blocksLe le bs bs' = true →
    ∃ cs : List (K × CFG.Block V K (LePair le)),
      cs.map (fun kb => (kb.1, kb.2.mapOp LePair.lo)) = bs ∧ cs.map (fun kb => (kb.1, kb.2.mapOp LePair.hi)) = bs'
  | [], [], _ => ⟨[], rfl, rfl⟩
  | (k, b) :: bs, (k', b') :: bs', h => by
    simp only [blocksLe, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, hp⟩, hb⟩, hbs⟩ := h
    obtain ⟨cb, hcb, hcb'⟩ := bodyLe_zip hb
    obtain ⟨cs, hcs, hcs'⟩ := blocksLe_zip hbs
    refine ⟨(k, ⟨b.param, cb⟩) :: cs, ?_, ?_⟩
    · rw [List.map_cons, hcs]
      simp [CFG.Block.mapOp, hcb]
    · rw [List.map_cons, hcs']
      obtain ⟨p', body'⟩ := b'
      simp only at hp hcb'
      simp [CFG.Block.mapOp, hcb', hp]
  | [], _ :: _, h | _ :: _, [], h => by simp [blocksLe] at h

/-- **The bridge**: a native refinement is a single table over related label
pairs, read once at the lower and once at the upper labels. -/
theorem RTLRefines.zip {P Q : CFG V K F} (h : RTLRefines le P Q = true) :
    ∃ PQ : CFG V K (LePair le), PQ.mapOp LePair.lo = P ∧ PQ.mapOp LePair.hi = Q := by
  simp only [RTLRefines, Bool.and_eq_true] at h
  obtain ⟨ce, hce, hce'⟩ := bodyLe_zip h.1
  obtain ⟨cs, hcs, hcs'⟩ := blocksLe_zip h.2
  exact ⟨⟨ce, cs⟩, by simp [CFG.mapOp, hce, hcs], by simp [CFG.mapOp, hce', hcs']⟩

end Zip

section Compile

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {F G : Type} {n : Nat}

theorem elaborateAt_erase_count (g : CFG V K F) (exits : List K) (captures : Fin n → V) {c₁ c₂ : Nat}
    (h₁ : g.blocks.length = c₁) (h₂ : g.blocks.length = c₂) :
    (elaborateAt g exits captures c₁ h₁).map LambdaSSA.FiniteCFG.erase =
      (elaborateAt g exits captures c₂ h₂).map LambdaSSA.FiniteCFG.erase := by
  subst h₁
  subst h₂
  rfl

/-- **Compilation commutes with primitive relabelling**, after erasing the
block counts. -/
theorem compile_mapOp_erase (f : F → G) (g : CFG V K F) (exits : List K) (captures : Fin n → V) :
    (compile (g.mapOp f) exits captures).map LambdaSSA.FiniteCFG.erase =
      (compile g exits captures).map fun c => c.erase.mapInstr f := by
  unfold compile
  rw [CFG.Cyclic.Versioning.compile_mapOp, ← elaborateAt_eq, ← elaborateAt_eq]
  have hlen : ((CFG.Cyclic.Versioning.compile g).mapOp f).blocks.length =
      (CFG.Cyclic.Versioning.compile g).blocks.length := by simp [CFG.mapOp]
  rw [elaborateAt_erase_count _ _ _ rfl hlen, elaborateAt_mapOp f _ _ _ _ rfl hlen, Option.map_map]
  congr 1
  funext c
  simp

end Compile

section Scope

variable {Φ Ψ : Type} (f : Φ → Ψ)

theorem tm_scoped_mapInstr : ∀ (t : LambdaSSA.Tm Φ) (n : Nat), (t.mapInstr f).Scoped n ↔ t.Scoped n
  | .var _, _ => Iff.rfl
  | .op _ a, n => tm_scoped_mapInstr a n
  | .let₁ a b, n => and_congr (tm_scoped_mapInstr a n) (tm_scoped_mapInstr b (n + 1))
  | .pair a b, n => and_congr (tm_scoped_mapInstr a n) (tm_scoped_mapInstr b n)
  | .unit, _ => Iff.rfl
  | .let₂ a b, n => and_congr (tm_scoped_mapInstr a n) (tm_scoped_mapInstr b (n + 2))
  | .inl a, n => tm_scoped_mapInstr a n
  | .inr a, n => tm_scoped_mapInstr a n
  | .case e l r, n => and_congr (tm_scoped_mapInstr e n)
      (and_congr (tm_scoped_mapInstr l (n + 1)) (tm_scoped_mapInstr r (n + 1)))
  | .abort a, n => tm_scoped_mapInstr a n

/-- Relabelling keeps scoping. -/
theorem region_scoped_mapInstr : ∀ (r : LambdaSSA.Region Φ) (labels vars : Nat),
    (r.mapInstr f).Scoped labels vars ↔ r.Scoped labels vars
  | .br _ arg, _, vars => and_congr Iff.rfl (tm_scoped_mapInstr f arg vars)
  | .case d l r, labels, vars => and_congr (tm_scoped_mapInstr f d vars)
      (and_congr (region_scoped_mapInstr l labels (vars + 1)) (region_scoped_mapInstr r labels (vars + 1)))
  | .let₁ v b, labels, vars => and_congr (tm_scoped_mapInstr f v vars) (region_scoped_mapInstr b labels (vars + 1))
  | .let₂ v b, labels, vars => and_congr (tm_scoped_mapInstr f v vars) (region_scoped_mapInstr b labels (vars + 2))
  | .cfg entry count blocks, labels, vars =>
      and_congr (region_scoped_mapInstr entry (count + labels) vars)
        (forall_congr' fun i => region_scoped_mapInstr (blocks i) (count + labels) (vars + 1))

end Scope

section Refine

open LetIter.LocallyNameless (Refinement)
open LetIter.LocallyNameless renaming Tm → ITm

variable {α F ε : Type} [HasTy F (Ty α)] [HasEff F ε] {pe : ε} {le : F → F → Bool}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))

/-- **The paired term refines along the label order**: reading a term over
related label pairs at the lower labels refines reading it at the upper
labels, by the primitive steps `labelRel le` and congruence. -/
theorem refine_lo_hi (hsig : LabelSig (α := α) le) :
    ∀ {n : Nat} {β : BoundCtx (Ty α) n} (t : ITm Empty (LePair le) n) {A : Ty α},
      LetIter.LocallyNameless.HasType F Γ₀ β (t.mapInstr LePair.lo) A →
      Refinement pe Γ₀ (labelRel le) β (t.mapInstr LePair.lo) (t.mapInstr LePair.hi) A
  | _, _, .fv x, _, h => .refl h
  | _, _, .bv i, _, h => .refl h
  | _, _, .unit, _, h => .refl h
  | _, _, .op x a, _, h => by
    simp only [ITm.mapInstr_op] at h ⊢
    cases h with
    | op ha =>
      have ih := refine_lo_hi hsig a ha
      have hb := ih.hasType.2
      have hs := hsig x.1.1 x.1.2 x.2
      refine .trans (.op ih) (.primitive ⟨x.1.1, x.1.2, _, x.2, rfl, rfl⟩ (.op hb) ?_)
      rw [hs.2]
      exact .op (hs.1 ▸ hb)
  | _, _, .let₁ a b, _, h => by
    simp only [ITm.mapInstr_let₁] at h ⊢
    cases h with
    | let₁ ha hb => exact .let₁ (refine_lo_hi hsig a ha) (refine_lo_hi hsig b hb)
  | _, _, .pair a b, _, h => by
    simp only [ITm.mapInstr_pair] at h ⊢
    cases h with
    | pair ha hb => exact .pair (refine_lo_hi hsig a ha) (refine_lo_hi hsig b hb)
  | _, _, .let₂ a b, _, h => by
    simp only [ITm.mapInstr_let₂] at h ⊢
    cases h with
    | let₂ ha hb => exact .let₂ (refine_lo_hi hsig a ha) (refine_lo_hi hsig b hb)
  | _, _, .inl a, _, h => by
    simp only [ITm.mapInstr_inl] at h ⊢
    cases h with
    | inl ha => exact .inl (refine_lo_hi hsig a ha)
  | _, _, .inr a, _, h => by
    simp only [ITm.mapInstr_inr] at h ⊢
    cases h with
    | inr ha => exact .inr (refine_lo_hi hsig a ha)
  | _, _, .case e l r, _, h => by
    simp only [ITm.mapInstr_case] at h ⊢
    cases h with
    | case he hl hr => exact .case (refine_lo_hi hsig e he) (refine_lo_hi hsig l hl) (refine_lo_hi hsig r hr)
  | _, _, .abort a, _, h => by
    simp only [ITm.mapInstr_abort] at h ⊢
    cases h with
    | abort ha => exact .abort (refine_lo_hi hsig a ha)
  | _, _, .iter a b, _, h => by
    simp only [ITm.mapInstr_iter] at h ⊢
    cases h with
    | iter ha hb => exact .iter (refine_lo_hi hsig a ha) (refine_lo_hi hsig b hb)

end Refine

section Ordered

open Morphism.SSAIter (encodeRegion OrderedRegionValidity denoteRegion_le_of_refinement)
open LetIter.LocallyNameless (Refinement)

variable {α F ε : Type} [HasTy F (Ty α)] [HasEff F ε] {pe : ε} {le : F → F → Bool}
  {V K : Type w} [DecidableEq V] [DecidableEq K]

theorem encodeRegion_congr {Φ : Type} {r r' : LambdaSSA.Region Φ} {labels n : Nat} (e : r = r')
    (hs : r.Scoped labels n) (hs' : r'.Scoped labels n) : encodeRegion r hs = encodeRegion r' hs' := by
  subst e
  rfl

/-- **Soundness for ordered compiled categorical validity.** If `P` natively
refines `Q`, their accepted, typed compilations are ordered in every ordered
model in which the primitive label steps are ordered. -/
theorem RTLRefines.orderedRegionValidity_proof (hsig : LabelSig (α := α) le) {P Q : CFG V K F}
    (hPQ : RTLRefines le P Q = true) {exits : List K} {n : Nat} {captures : Fin n → V}
    {gP : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile P).blocks.length exits.length n}
    {gQ : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile Q).blocks.length exits.length n}
    (accP : compile P exits captures = some gP) (accQ : compile Q exits captures = some gQ)
    {L : Fin exits.length → Ty α} {β : BoundCtx (Ty α) n}
    (hP : LambdaSSA.Region.HasType β.toList gP.erase (List.ofFn L))
    (hQ : LambdaSSA.Region.HasType β.toList gQ.erase (List.ofFn L)) :
    OrderedRegionValidity pe (labelRel le) hP hQ := by
  obtain ⟨PQ, rfl, rfl⟩ := RTLRefines.zip hPQ
  have eP := compile_mapOp_erase LePair.lo PQ exits captures
  have eQ := compile_mapOp_erase LePair.hi PQ exits captures
  rw [accP] at eP
  rw [accQ] at eQ
  cases hc : compile PQ exits captures with
  | none =>
    rw [hc] at eP
    simp at eP
  | some G =>
    rw [hc] at eP eQ
    simp only [Option.map_some, Option.some.injEq] at eP eQ
    have hsP : gP.erase.Scoped exits.length n := by simpa using hP.scoped
    have hsQ : gQ.erase.Scoped exits.length n := by simpa using hQ.scoped
    have hsG : G.erase.Scoped exits.length n := (region_scoped_mapInstr LePair.lo _ _ _).mp (eP ▸ hsP)
    have e₁ : encodeRegion gP.erase hsP = (encodeRegion G.erase hsG).mapInstr LePair.lo :=
      (encodeRegion_congr eP _ ((region_scoped_mapInstr LePair.lo _ _ _).mpr hsG)).trans
        (Institution.Acyclic.Native.encodeRegion_mapInstr LePair.lo hsG _).symm
    have e₂ : encodeRegion gQ.erase hsQ = (encodeRegion G.erase hsG).mapInstr LePair.hi :=
      (encodeRegion_congr eQ _ ((region_scoped_mapInstr LePair.hi _ _ _).mpr hsG)).trans
        (Institution.Acyclic.Native.encodeRegion_mapInstr LePair.hi hsG _).symm
    have href : Refinement pe (Ctx.nil : Ctx Empty (Ty α)) (labelRel le) β (encodeRegion gP.erase hsP)
        (encodeRegion gQ.erase hsQ) (SSA.FiniteSum.sumTy L) := by
      rw [e₁, e₂]
      exact refine_lo_hi hsig _ (e₁ ▸ Morphism.SSAIter.encodeRegion_hasType hsP hP)
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord laws coh shared pureI sound
    exact denoteRegion_le_of_refinement J laws M coh shared pureI sound hsP hsQ hP hQ href

end Ordered

section Sim

open LetCase.Structural.Finite.Stop.PureAtom (CVal CCall CEvent)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RTree TObs obs RAtom)
open LambdaSSA.Semantics.Interaction (Event)
open Silmaril.Elgot.ITree (Tree vis)
open Silmaril.Isotope.Semantics (encodeValue)

variable {α F : Type} [HasTy F (Ty α)] {le : F → F → Bool}

omit [HasTy F (Ty α)] in
theorem encodeValue_cast' {A B : Ty α} (e : A = B) (v : CVal α F A) :
    encodeValue _ B (cast (congrArg (CVal α F) e) v) = encodeValue _ A v := by
  subst e
  rfl

/-- **A label-lowering simulation orders the weak observations.** -/
theorem obsLe_of_sim (hsig : LabelSig (α := α) le) {S : RTree α F → RTree α F → Prop} (hS : LowerSim le S)
    {A : Ty α} {t t' : RTree α F} (h : S t t') : ObsLe le (obs A t) (obs A t') := by
  intro o ho
  change TObs A t o at ho
  induction ho generalizing t' with
  | ret v ht =>
    exact ⟨(.ok v, 1), TObs.ret v (hS.1 _ _ _ h ht), rfl, by simp⟩
  | pend f a k ht =>
    obtain ⟨g, k', hl, ht', -⟩ := hS.2 _ _ _ _ _ h ht
    have hs := hsig f g hl
    have ea : encodeValue _ _ (cast (congrArg (CVal α F) hs.1) a) = encodeValue _ _ a := encodeValue_cast' hs.1 a
    refine ⟨(.error ⟨g, cast (congrArg (CVal α F) hs.1) a⟩, 1), TObs.pend g _ k' (by rw [ea]; exact ht'),
      ⟨hl, ea.symm⟩, by simp⟩
  | step f a k y hk _ ih =>
    obtain ⟨g, k', hl, ht', hkk⟩ := hS.2 _ _ _ _ _ h hk
    obtain ⟨⟨r', w'⟩, ho', hr, hw⟩ := ih (hkk _)
    have hs := hsig f g hl
    have ea : encodeValue _ _ (cast (congrArg (CVal α F) hs.1) a) = encodeValue _ _ a := encodeValue_cast' hs.1 a
    have ey : encodeValue _ _ (cast (congrArg (CVal α F) hs.2) y) = encodeValue _ _ y := encodeValue_cast' hs.2 y
    have hstep : TObs A t' (r', FreeMonoid.of ⟨g, cast (congrArg (CVal α F) hs.1) a,
        cast (congrArg (CVal α F) hs.2) y⟩ * w') :=
      TObs.step g _ k' _ (by rw [ea]; exact ht') (by rw [ey]; exact ho')
    refine ⟨_, hstep, hr, ?_⟩
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]
    exact List.Forall₂.cons ⟨hl, ea.symm, ey.symm⟩ hw

end Sim

section Runs

open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RTree obs RAtom choicePrimitive)
open LambdaSSA.Semantics.Interaction (Event liftPrim mapTree mapTransfer request)
open LambdaSSA.Region (packedExitValue)
open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (Tree vis diverge vis_bind diverge_bind iterate_fixpoint)

variable {α F ε : Type} [HasTy F (Ty α)] [HasEff F ε] {pe : ε} {le : F → F → Bool}
  {V K : Type 1} [DecidableEq V] [DecidableEq K]

/-- A silent tree: it returns at once or diverges. -/
def Silent.{u, v} {E : Type u → Type u} {A : Type v} (X : Tree E A) : Prop := X = diverge ∨ ∃ r, X = pure r

theorem silent_bind.{u, v} {E : Type u → Type u} {A B : Type v} {X : Tree E A} {f : A → Tree E B} (hX : Silent X)
    (hf : ∀ r, Silent (f r)) : Silent (X >>= f) := by
  rcases hX with rfl | ⟨r, rfl⟩
  · left
    exact diverge_bind f
  · rw [pure_bind]
    exact hf r

noncomputable abbrev chModel (pe : ε) (ch : Choice α F) :=
  treeModel (liftPrim ULift.up ULift.down (choicePrimitive pe ch))

omit [DecidableEq V] in
theorem opEval_silent (ch : Choice α F) (σ : V → Value (ULift.{1} (RAtom α F))) :
    ∀ o : Op V F, o.callFree = true → Silent (o.eval (chModel pe ch) σ)
  | .val _, _ => .inr ⟨_, rfl⟩
  | .inl _, _ => .inr ⟨_, rfl⟩
  | .inr _, _ => .inr ⟨_, rfl⟩
  | .abort _, _ => .inl rfl
  | .app _ _, h => by simp [Op.callFree] at h

theorem split_silent (ch : Choice α F) (v : Value (ULift.{1} (RAtom α F))) :
    Silent ((chModel pe ch).split v) := by
  simp only [chModel, treeModel]
  split
  · exact .inr ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩
  · exact .inl rfl

theorem unpair_silent (ch : Choice α F) (v : Value (ULift.{1} (RAtom α F))) :
    Silent ((chModel pe ch).unpair v) := by
  simp only [chModel, treeModel]
  split
  · exact .inr ⟨_, rfl⟩
  · exact .inl rfl

omit [DecidableEq K] in
/-- **Call-free code is silent.** -/
theorem termExec_silent (ch : Choice α F) {R : Type 1} (j : K → Value (ULift.{1} (RAtom α F)) →
    (V → Value (ULift.{1} (RAtom α F))) → Tree (Event F (RAtom α F)) R) (hj : ∀ ℓ v σ, Silent (j ℓ v σ)) :
    ∀ (t : CFG.Term V K F) (σ : V → Value (ULift.{1} (RAtom α F))), t.callFree = true →
      Silent (t.exec (chModel pe ch) j σ)
  | .br k a, σ, _ => hj _ _ _
  | .case o x t y u, σ, h => by
    simp only [CFG.Term.callFree, Bool.and_eq_true] at h
    simp only [CFG.Term.exec]
    refine silent_bind (silent_bind (opEval_silent ch σ o h.1.1) fun v => split_silent ch v) fun r => ?_
    cases r with
    | inl a => exact termExec_silent ch j hj t _ h.1.2
    | inr b => exact termExec_silent ch j hj u _ h.2

omit [DecidableEq K] in
theorem bodyExec_silent (ch : Choice α F) {R : Type 1} (j : K → Value (ULift.{1} (RAtom α F)) →
    (V → Value (ULift.{1} (RAtom α F))) → Tree (Event F (RAtom α F)) R) (hj : ∀ ℓ v σ, Silent (j ℓ v σ)) :
    ∀ (b : CFG.Body V K F) (σ : V → Value (ULift.{1} (RAtom α F))), b.callFree = true →
      Silent (b.exec (chModel pe ch) j σ)
  | .term t, σ, h => termExec_silent ch j hj t σ h
  | .let1 x o b, σ, h => by
    simp only [CFG.Body.callFree, Bool.and_eq_true] at h
    simp only [CFG.Body.exec]
    exact silent_bind (opEval_silent ch σ o h.1) fun v => bodyExec_silent ch j hj b _ h.2
  | .let2 x y o b, σ, h => by
    simp only [CFG.Body.callFree, Bool.and_eq_true] at h
    simp only [CFG.Body.exec]
    exact silent_bind (silent_bind (opEval_silent ch σ o h.1) fun v => unpair_silent ch v)
      fun q => bodyExec_silent ch j hj b _ h.2

/-- Native refinement leaves call-free code unchanged. -/
theorem opLe_callFree : ∀ {o o' : Op V F}, o.callFree = true → opLe le o o' = true → o' = o
  | .val a, .val b, _, h | .inl a, .inl b, _, h | .inr a, .inr b, _, h | .abort a, .abort b, _, h => by
    simp only [opLe, decide_eq_true_eq] at h
    rw [h]
  | .app _ _, _, hc, _ => by simp [Op.callFree] at hc
  | .val _, .app _ _, _, h | .val _, .inl _, _, h | .val _, .inr _, _, h | .val _, .abort _, _, h
  | .inl _, .val _, _, h | .inl _, .app _ _, _, h | .inl _, .inr _, _, h | .inl _, .abort _, _, h
  | .inr _, .val _, _, h | .inr _, .app _ _, _, h | .inr _, .inl _, _, h | .inr _, .abort _, _, h
  | .abort _, .val _, _, h | .abort _, .app _ _, _, h | .abort _, .inl _, _, h | .abort _, .inr _, _, h => by
    simp [opLe] at h

theorem termLe_callFree : ∀ {t t' : CFG.Term V K F}, t.callFree = true → termLe le t t' = true → t' = t
  | .br k a, .br k' a', _, h => by
    simp only [termLe, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, h.2]
  | .case o x t y u, .case o' x' t' y' u', hc, h => by
    simp only [CFG.Term.callFree, Bool.and_eq_true] at hc
    simp only [termLe, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨ho, rfl⟩, ht⟩, rfl⟩, hu⟩ := h
    rw [opLe_callFree hc.1.1 ho, termLe_callFree hc.1.2 ht, termLe_callFree hc.2 hu]
  | .br _ _, .case _ _ _ _ _, _, h | .case _ _ _ _ _, .br _ _, _, h => by simp [termLe] at h

theorem bodyLe_callFree : ∀ {b b' : CFG.Body V K F}, b.callFree = true → bodyLe le b b' = true → b' = b
  | .let1 x o b, .let1 x' o' b', hc, h => by
    simp only [CFG.Body.callFree, Bool.and_eq_true] at hc
    simp only [bodyLe, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, ho⟩, hb⟩ := h
    rw [opLe_callFree hc.1 ho, bodyLe_callFree hc.2 hb]
  | .let2 x y o b, .let2 x' y' o' b', hc, h => by
    simp only [CFG.Body.callFree, Bool.and_eq_true] at hc
    simp only [bodyLe, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, ho⟩, hb⟩ := h
    rw [opLe_callFree hc.1 ho, bodyLe_callFree hc.2 hb]
  | .term t, .term t', hc, h => by
    simp only [bodyLe] at h
    rw [termLe_callFree hc h]
  | .let1 _ _ _, .let2 _ _ _ _, _, h | .let1 _ _ _, .term _, _, h | .let2 _ _ _ _, .let1 _ _ _, _, h
  | .let2 _ _ _ _, .term _, _, h | .term _, .let1 _ _ _, _, h | .term _, .let2 _ _ _ _, _, h => by simp [bodyLe] at h

/-- Lockstep tables have the same lookups, up to the refinement. -/
theorem blocksLe_lookup : ∀ {bs bs' : List (K × CFG.Block V K F)}, blocksLe le bs bs' = true → ∀ ℓ,
    (bs.lookup ℓ = none ∧ bs'.lookup ℓ = none) ∨
      ∃ b b', bs.lookup ℓ = some b ∧ bs'.lookup ℓ = some b' ∧ b.param = b'.param ∧ bodyLe le b.body b'.body = true
  | [], [], _, ℓ => .inl ⟨rfl, rfl⟩
  | (k, b) :: bs, (k', b') :: bs', h, ℓ => by
    simp only [blocksLe, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, hp⟩, hb⟩, hbs⟩ := h
    by_cases hℓ : ℓ = k
    · subst hℓ
      exact .inr ⟨b, b', by simp [List.lookup], by simp [List.lookup], hp, hb⟩
    · have e : (ℓ == k) = false := beq_false_of_ne hℓ
      simp only [List.lookup, e]
      exact blocksLe_lookup hbs ℓ
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [blocksLe] at h


theorem vis_eq_vis.{u, v} {E : Type u → Type u} {A : Type v} {R : Type u} {e e' : E R} {k k' : R → Tree E A}
    (h : vis e k = vis e' k') : e = e' ∧ k = k' := by
  have := congrArg Silmaril.Elgot.ITree.out h
  simp only [Silmaril.Elgot.ITree.out_vis, Part.some_inj, Silmaril.Elgot.ITree.Visible.vis.injEq, heq_eq_eq,
    true_and] at this
  exact this

theorem lookup_mem_of {B : Type 1} {l : List (K × B)} {k : K} {b : B} (h : l.lookup k = some b) : (k, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  simp

theorem call_eq (hvis : ∀ f : F, ¬ IsPure pe f) (ch : Choice α F) (f : F) (x : Value (ULift.{1} (RAtom α F))) :
    liftPrim ULift.up ULift.down (choicePrimitive pe ch) f x =
      vis (Event.call f (x.map ULift.down)) (fun y => pure (y.map ULift.up)) := by
  simp only [liftPrim, choicePrimitive, hvis, ↓reduceIte, request, mapTree,
    Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  congr 1
  funext r
  exact Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

/-- **The observed tree after a silent prefix `X`**: continue the actual
mutable iteration of table `G`, number the exit, and pack it. -/
noncomputable def obsTree (pe : ε) (ch : Choice α F) (G : CFG V K F) (exits : List K)
    (X : Tree (Event F (RAtom α F)) (CFG.Cyclic.Transfer V K (Value (ULift.{1} (RAtom α F))) ⊕
      CFG.Cyclic.Transfer V K (Value (ULift.{1} (RAtom α F))))) :
    Tree (Event F (RAtom α F)) (Value (RAtom α F)) :=
  mapTree (mapTransfer ULift.down) (X >>= Sum.elim pure (iter (CFG.Cyclic.step (chModel pe ch) G.blocks)) >>=
    fun t => pure (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs t))) >>= fun out => pure (packedExitValue out.1 out.2)

theorem obsTree_diverge (ch : Choice α F) (G : CFG V K F) (exits : List K) :
    obsTree pe ch G exits diverge = diverge := by
  simp only [obsTree, diverge_bind, mapTree, Silmaril.Elgot.ITree.Signature.Hom.tree_diverge_map]

theorem obsTree_vis (ch : Choice α F) (G : CFG V K F) (exits : List K) (f : F) (x : Value (RAtom α F))
    (k : Value (RAtom α F) → Tree (Event F (RAtom α F)) _) :
    obsTree pe ch G exits (vis (Event.call f x) k) = vis (Event.call f x) fun y => obsTree pe ch G exits (k y) := by
  simp only [obsTree, vis_bind, mapTree, Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  rfl

theorem obsTree_inl (ch : Choice α F) (G : CFG V K F) (exits : List K)
    (τ : CFG.Cyclic.Transfer V K (Value (ULift.{1} (RAtom α F)))) :
    obsTree pe ch G exits (pure (.inl τ)) =
      pure (packedExitValue (mapTransfer ULift.down (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs τ))).1
        (mapTransfer ULift.down (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs τ))).2) := by
  have hm : mapTree (mapTransfer ULift.down)
      (pure (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs τ)) : Tree (Event F (RAtom α F)) _) =
        pure (mapTransfer ULift.down (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs τ))) :=
    Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _
  simp only [obsTree, pure_bind, Sum.elim_inl]
  rw [hm, pure_bind]

theorem obsTree_inr (ch : Choice α F) (G : CFG V K F) (exits : List K)
    (τ : CFG.Cyclic.Transfer V K (Value (ULift.{1} (RAtom α F)))) :
    obsTree pe ch G exits (pure (.inr τ)) = obsTree pe ch G exits (CFG.Cyclic.step (chModel pe ch) G.blocks τ) := by
  simp only [obsTree, pure_bind, Sum.elim_inr]
  rw [congrFun (iterate_fixpoint _) τ]

/-- One step into a visible one-request row: the request, then the
call-free rest. -/
theorem step_oneRequest (hvis : ∀ f : F, ¬ IsPure pe f) (ch : Choice α F) (blocks : List (K × CFG.Block V K F))
    (τ : CFG.Cyclic.Transfer V K (Value (ULift.{1} (RAtom α F)))) {b : CFG.Block V K F}
    (hb : blocks.lookup τ.1 = some b) {z : V} {f : F} {a : Val V} {rest : CFG.Body V K F}
    (hbody : b.body = .let1 z (.app f a) rest) :
    CFG.Cyclic.step (chModel pe ch) blocks τ =
      vis (Event.call f ((a.eval (chModel pe ch) (upd τ.2.2 b.param τ.2.1)).map ULift.down)) fun y =>
        rest.exec (chModel pe ch) (fun ℓ v σ => pure (.inr (ℓ, v, σ))) (upd (upd τ.2.2 b.param τ.2.1) z (y.map ULift.up)) := by
  simp only [CFG.Cyclic.step, hb, hbody, CFG.Body.exec, Op.eval, chModel, treeModel, call_eq hvis, vis_bind, pure_bind]

/-- **The simulation**: both tables continue from the same silent prefix. -/
def SimRel (pe : ε) (ch : Choice α F) (P Q : CFG V K F) (exits : List K)
    (t t' : Tree (Event F (RAtom α F)) (Value (RAtom α F))) : Prop :=
  ∃ X, Silent X ∧ t = obsTree pe ch P exits X ∧ t' = obsTree pe ch Q exits X

theorem sim_lower (hvis : ∀ f : F, ¬ IsPure pe f) (ch : Choice α F) {P Q : CFG V K F} (exits : List K)
    (hPQ : RTLRefines le P Q = true) (hone : P.oneRequestBlocks = true) :
    LowerSim le (SimRel pe ch P Q exits) := by
  have hbl : blocksLe le P.blocks Q.blocks = true := by
    simp only [RTLRefines, Bool.and_eq_true] at hPQ
    exact hPQ.2
  -- the shape of a hit
  have hit : ∀ (τ : CFG.Cyclic.Transfer V K (Value (ULift.{1} (RAtom α F)))) (b b' : CFG.Block V K F),
      P.blocks.lookup τ.1 = some b → Q.blocks.lookup τ.1 = some b' → b.param = b'.param →
      bodyLe le b.body b'.body = true →
      ∃ (f g : F) (x : Value (RAtom α F)) (K₀ : Value (RAtom α F) → Tree (Event F (RAtom α F)) _),
        le f g = true ∧ (∀ y, Silent (K₀ y)) ∧
        obsTree pe ch P exits (pure (.inr τ)) = vis (Event.call f x) (fun y => obsTree pe ch P exits (K₀ y)) ∧
        obsTree pe ch Q exits (pure (.inr τ)) = vis (Event.call g x) (fun y => obsTree pe ch Q exits (K₀ y)) := by
    intro τ b b' hb hb' hp hle
    have h1 : b.body.oneRequest = true := by
      simp only [CFG.oneRequestBlocks, List.all_eq_true] at hone
      exact hone _ (lookup_mem_of hb)
    obtain ⟨bp, body⟩ := b
    obtain ⟨bp', body'⟩ := b'
    simp only at hp hle h1
    subst hp
    match body, h1 with
    | .let1 z (.app f a) rest, h1 =>
      simp only [CFG.Body.oneRequest] at h1
      match body', hle with
      | .let1 z' (.app g a') rest', hle =>
        simp only [bodyLe, opLe, Bool.and_eq_true, decide_eq_true_eq] at hle
        obtain ⟨⟨rfl, hl, rfl⟩, hr⟩ := hle
        have hrest := bodyLe_callFree h1 hr
        subst hrest
        refine ⟨f, g, ?x, ?K, hl, ?hs, ?hP, ?hQ⟩
        case hP => rw [obsTree_inr, step_oneRequest hvis ch _ τ hb rfl, obsTree_vis]
        case hQ => rw [obsTree_inr, step_oneRequest hvis ch _ τ hb' rfl, obsTree_vis]
        case hs => exact fun y => bodyExec_silent (pe := pe) ch _ (fun _ _ _ => .inr ⟨_, rfl⟩) rest' _ h1
      | .let1 _ (.val _) _, hle | .let1 _ (.inl _) _, hle | .let1 _ (.inr _) _, hle
      | .let1 _ (.abort _) _, hle | .let2 _ _ _ _, hle | .term _, hle => simp [bodyLe, opLe] at hle
  refine ⟨?_, ?_⟩
  · rintro t t' x ⟨X, hX, rfl, rfl⟩ h
    rcases hX with rfl | ⟨r, rfl⟩
    · rw [obsTree_diverge] at h
      exact absurd h.symm (Silmaril.Elgot.ITree.ret_ne_diverge _)
    · cases r with
      | inl τ => rw [obsTree_inl] at h ⊢; exact h
      | inr τ =>
        rcases blocksLe_lookup hbl τ.1 with ⟨hn, hn'⟩ | ⟨b, b', hb, hb', hp, hle⟩
        · rw [obsTree_inr, show CFG.Cyclic.step (chModel pe ch) P.blocks τ = pure (.inl τ) by
            simp [CFG.Cyclic.step, hn], obsTree_inl] at h
          rw [obsTree_inr, show CFG.Cyclic.step (chModel pe ch) Q.blocks τ = pure (.inl τ) by
            simp [CFG.Cyclic.step, hn'], obsTree_inl]
          exact h
        · obtain ⟨f, g, x', K₀, -, -, hP, -⟩ := hit τ b b' hb hb' hp hle
          rw [hP] at h
          exact absurd h.symm (Silmaril.Elgot.ITree.ret_ne_vis _ _ _)
  · rintro t t' f x k ⟨X, hX, rfl, rfl⟩ h
    rcases hX with rfl | ⟨r, rfl⟩
    · rw [obsTree_diverge] at h
      exact absurd h.symm (Silmaril.Elgot.ITree.vis_ne_diverge _ _)
    · cases r with
      | inl τ =>
        rw [obsTree_inl] at h
        exact absurd h (Silmaril.Elgot.ITree.ret_ne_vis _ _ _)
      | inr τ =>
        rcases blocksLe_lookup hbl τ.1 with ⟨hn, -⟩ | ⟨b, b', hb, hb', hp, hle⟩
        · rw [obsTree_inr, show CFG.Cyclic.step (chModel pe ch) P.blocks τ = pure (.inl τ) by
            simp [CFG.Cyclic.step, hn], obsTree_inl] at h
          exact absurd h (Silmaril.Elgot.ITree.ret_ne_vis _ _ _)
        · obtain ⟨f₀, g, x₀, K₀, hl, hs, hP, hQ⟩ := hit τ b b' hb hb' hp hle
          rw [hP] at h
          obtain ⟨he, rfl⟩ := vis_eq_vis h
          simp only [Event.call.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨g, _, hl, hQ, fun y => ⟨K₀ y, hs y, rfl, rfl⟩⟩


/-- The actual run of a table entered by one jump is the observed tree
from that jump. -/
theorem choiceObs_eq_obsTree (ch : Choice α F) (G : CFG V K F) (exits : List K) {L : K} {a : Val V}
    (hentry : G.entry = .term (.br L a)) (store : V → Value (ULift.{1} (RAtom α F))) (D : Ty α) :
    choiceObs pe ch G exits store D =
      obs D (obsTree pe ch G exits (pure (.inr (L, a.eval (chModel pe ch) store, store)))) := by
  unfold choiceObs choiceRun obsTree
  rw [show CFG.Cyclic.run (chModel pe ch) G store =
      iter (CFG.Cyclic.step (chModel pe ch) G.blocks) (L, a.eval (chModel pe ch) store, store) by
    simp [CFG.Cyclic.run, hentry, CFG.Body.exec, CFG.Term.exec]]
  simp only [pure_bind, Sum.elim_inr]

/-- **Soundness for actual mutable observations.** -/
theorem RTLRefines.choiceObs_le_proof (hvis : ∀ f : F, ¬ IsPure pe f) (hsig : LabelSig (α := α) le) {P Q : CFG V K F}
    (hPQ : RTLRefines le P Q = true) (hone : P.oneRequestBlocks = true) {L : K} {a : Val V}
    (hentry : P.entry = .term (.br L a)) (ch : Choice α F) (exits : List K)
    (store : V → Value (ULift.{1} (RAtom α F))) (D : Ty α) :
    ObsLe le (choiceObs pe ch P exits store D) (choiceObs pe ch Q exits store D) := by
  have hentry' : Q.entry = .term (.br L a) := by
    simp only [RTLRefines, Bool.and_eq_true] at hPQ
    have := hPQ.1
    rw [hentry] at this
    exact bodyLe_callFree (b := .term (.br L a)) rfl this
  rw [choiceObs_eq_obsTree ch P exits hentry, choiceObs_eq_obsTree ch Q exits hentry']
  exact obsLe_of_sim hsig (sim_lower hvis ch exits hPQ hone) ⟨_, .inr ⟨_, rfl⟩, rfl, rfl⟩

end Runs

end Silmaril.Isotope.Bridge.NamedFlat
