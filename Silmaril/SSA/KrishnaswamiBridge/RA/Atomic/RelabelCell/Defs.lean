module

public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.Relabel.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Old.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/RelabelCell.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

/-!
# A tree of step 1 in the stage (notes/concurrent/ra/cas.md 5.3, (TR2) (ii) and (iii))

A thread tree over the actions of step 1, relabelled along the inclusion of the signatures
(`Tree.relabel`, `RA/Atomic/Relabel.lean`), is a tree of the stage with no atomic node.  It is
RA-safe in the stage, with a part that has no cell and for the meaning of the formulas read with
no cell, exactly if the tree is RA-safe in step 1.

The first section is for any machine with views and any second component of the state that no step
reads (`Machine.passive`, `RA/Atomic/Passive.lean`); it is not about atomic locations.

* `liftPart C p`, `dropPart p`: a part with the unit in the second component; a part without its
  second component.  `liftSem C semR`, `liftPostQ C Q`, `liftPostS C Sp`: the meaning of a formula
  and the postconditions, read with the unit in the second component.
* `join_liftPart`, `join_lift_left`, `join_lift_right`, `join_lift_lift`, `supp_liftPart`,
  `rPrecise_liftSem`, `stopPost_liftSem`.
* `RSafeD.of_passive`, `RSafeD.passive`, `rSafeD_passive_iff`: **RA-safety beside a component that
  no step reads**.  From the machine beside the component to the machine, nothing is asked.  From
  the machine to the machine beside the component, the postconditions are monotone in the names
  known: a frame of the memory may have names in the second component.
* `Atomic.inclA`, `Atomic.inStage c`: the inclusion of the actions of step 1, and the tree `c` of
  step 1 as a tree of the stage.  `noAt_inStage`.
* `Atomic.restrict_machC`: the machine of the stage beside the cells, restricted to the actions of
  step 1, is the machine of step 1 beside the cells.
* `Atomic.stagePart`, `Atomic.stageSem`, `Atomic.stageQ`, `Atomic.stageS`: the liftings at the cells.
* `Atomic.rSafeD_of_aSafe_inStage`, `Atomic.aSafe_inStage`, `Atomic.aSafe_inStage_iff`:
  **(TR2) for a whole tree.**
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

/-! ## A part with the unit in a second component -/

section Lift

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {W C : Type} [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 C]
  {Fml : Type} [Nominal 𝔸 Fml] {X : Type}

variable (C) in
/-- A part, with the unit in the second component of the state. -/
def liftPart (p : Part 𝔸 W Fml) : Part 𝔸 (W × C) Fml := ((p.1, emp), p.2)

/-- A part, without the second component of the state. -/
def dropPart (p : Part 𝔸 (W × C) Fml) : Part 𝔸 W Fml := (p.1.1, p.2)

variable (C) in
/-- The meaning of a formula, read with the unit in the second component. -/
def liftSem (semR : RSem 𝔸 W Fml) : RSem 𝔸 (W × C) Fml :=
  fun φ V => {p | p.1.2 = emp ∧ dropPart p ∈ semR φ V}

variable (C) in
/-- A postcondition at `ret`, read with the unit in the second component. -/
def liftPostQ (Q : RPostQ 𝔸 W Fml X) : RPostQ 𝔸 (W × C) Fml X :=
  fun D => {y | y.2.2.1.2 = emp ∧ (y.1, y.2.1, dropPart y.2.2) ∈ Q D}

variable (C) in
/-- A postcondition at `stop`, read with the unit in the second component. -/
def liftPostS (Sp : RPostS 𝔸 W Fml) : RPostS 𝔸 (W × C) Fml :=
  fun D => {y | y.2.1.2 = emp ∧ (y.1, dropPart y.2) ∈ Sp D}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem dropPart_liftPart (p : Part 𝔸 W Fml) : dropPart (liftPart C p) = p := rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A part with the unit in the second component is a lifted part. -/
theorem exists_liftPart {p : Part 𝔸 (W × C) Fml} (h : p.1.2 = emp) :
    ∃ p₀ : Part 𝔸 W Fml, p = liftPart C p₀ := by
  obtain ⟨⟨w, c⟩, τ⟩ := p
  obtain rfl : c = emp := h
  exact ⟨(w, τ), rfl⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem mem_liftSem {semR : RSem 𝔸 W Fml} {φ : Fml} {V : RA.View 𝔸} {p : Part 𝔸 (W × C) Fml}
    (h : p ∈ liftSem C semR φ V) : ∃ p₀ : Part 𝔸 W Fml, p = liftPart C p₀ ∧ p₀ ∈ semR φ V := by
  obtain ⟨p₀, rfl⟩ := exists_liftPart h.1
  exact ⟨p₀, rfl, h.2⟩

theorem join_liftPart {a b c : Part 𝔸 W Fml} :
    Join (liftPart C a) (liftPart C b) (liftPart C c) ↔ Join a b c :=
  ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, join_emp emp⟩, h.2⟩⟩

/-- A part beside a lifted part in a lifted part is lifted. -/
theorem join_lift_left {b c : Part 𝔸 W Fml} {a : Part 𝔸 (W × C) Fml}
    (h : Join (liftPart C b) a (liftPart C c)) :
    ∃ a₀ : Part 𝔸 W Fml, a = liftPart C a₀ ∧ Join b a₀ c := by
  obtain ⟨a₀, rfl⟩ := exists_liftPart (join_func (join_comm (join_emp a.1.2)) h.1.2)
  exact ⟨a₀, rfl, join_liftPart.1 h⟩

theorem join_lift_right {b c : Part 𝔸 W Fml} {a : Part 𝔸 (W × C) Fml}
    (h : Join a (liftPart C b) (liftPart C c)) :
    ∃ a₀ : Part 𝔸 W Fml, a = liftPart C a₀ ∧ Join a₀ b c := by
  obtain ⟨a₀, rfl, h'⟩ := join_lift_left (join_comm h)
  exact ⟨a₀, rfl, join_comm h'⟩

/-- The product of two lifted parts is lifted. -/
theorem join_lift_lift {a b : Part 𝔸 W Fml} {c : Part 𝔸 (W × C) Fml}
    (h : Join (liftPart C a) (liftPart C b) c) :
    ∃ c₀ : Part 𝔸 W Fml, c = liftPart C c₀ ∧ Join a b c₀ := by
  obtain ⟨c₀, rfl⟩ := exists_liftPart (join_func h.1.2 (join_emp emp))
  exact ⟨c₀, rfl, join_liftPart.1 h⟩

/-- A state with the unit beside it has the names of the state. -/
theorem supp_pad (w : W) : supp (𝔸 := 𝔸) ((w, emp) : W × C) = supp w := by
  rw [supp_prod, supp_emp, Finset.union_empty]

end Lift

/-! ## A tree of step 1 in the stage -/

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {X : Type}

variable (𝔸) in
/-- The inclusion of the actions of step 1 in those of the stage.  At views it is `incl 𝔸`. -/
abbrev inclA : ActSig.Hom 𝔸 (Std.asigD16 𝔸) (asig 𝔸) :=
  Ref.actSigOf.inl Std.sigD16 Op src trg (Std.base 𝔸)

omit [Infinite 𝔸] in
theorem inclA_retBij : (inclA 𝔸).RetBij := fun _ => Function.bijective_id

/-- **A thread tree of step 1, as a tree of the stage**: its relabelling along the inclusion of the
actions.  An action `k(v)` of step 1 is the action `inl k (v)`; the thread nodes and their
formulas are as they were. -/
noncomputable abbrev inStage (c : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X) :
    Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X :=
  Tree.relabel (inclA 𝔸) inclA_retBij c

variable (Fam) in
/-- A part of step 1, as a part of the stage: the part `(m, τ)` is `((m, ∅), τ)`, with no cell. -/
abbrev stagePart (p : Part 𝔸 (Mem 𝔸) Fml) : APart 𝔸 Fam Fml := liftPart (FMap 𝔸 (ACell Fam)) p

variable (Fam) in
/-- The meaning of a formula of step 1, read in the stage: the parts with no cell that are in it
without their cells. -/
abbrev stageSem (semR₀ : RSem 𝔸 (Mem 𝔸) Fml) : RSem 𝔸 (CMem 𝔸 Fam) Fml :=
  liftSem (FMap 𝔸 (ACell Fam)) semR₀

variable (Fam) in
/-- A postcondition of step 1 at `ret`, read in the stage: the part has no cell. -/
abbrev stageQ (Q₀ : RPostQ 𝔸 (Mem 𝔸) Fml X) : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X :=
  liftPostQ (FMap 𝔸 (ACell Fam)) Q₀

variable (Fam) in
/-- A postcondition of step 1 at `stop`, read in the stage: the part has no cell. -/
abbrev stageS (Sp₀ : RPostS 𝔸 (Mem 𝔸) Fml) : RPostS 𝔸 (CMem 𝔸 Fam) Fml :=
  liftPostS (FMap 𝔸 (ACell Fam)) Sp₀

end Atomic

end RAV

end SSA
