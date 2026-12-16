module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Cur.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Over.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# An RA machine over an SC machine: the interface (notes/concurrent/ra/plan.md R3½)

What the scheduler with views, its invariant and the simulation use of the memories, of the RA
machine and of the SC machine, so that they do not depend on how the memories are represented.

* `Res.map f hf`: an equivariant map on the elements `νB. x`: `νB. x ↦ νB. f x`.  `Res.map_smul`: it is
  equivariant.
* `RAV.Over M Mem`: the memories `Mem` and an RA machine `MR` over the SC machine `M`.
  - (RA-W): (W1); `erase`, equivariant, a morphism of the joins both ways, with the unique split; its
    names are names of the memory; `lift` and `vlift`, a memory and a current view over each state.
  - (RA-M), (RA-L): `MR` is equivariant, invents no name, and every action is local.
  - `Cur`: monotone, equivariant, `Cur V emp`, and `Cur V (p · q) ↔ Cur V p ∧ Cur V q`.
  - (RA-A′), with no hypothesis: `act_fault`, `act_erase`, `act_lift`.
  - (RA-A), at a current view: `act_safe`, `act_cur`.
* `Over.eraseOut`: the erasure of an outcome: `νB. ((b, V'), m') ↦ νB. (b, erase m')`.
* `Over.step_erase`, `Over.step_fault_or`: (RA-A′) as an equation of sets of classes.  The action at a
  view faults, or its outcomes erased are the outcomes of the SC action from the erased memory.
* What an `Over` makes true of its SC machine, with no hypothesis: `Over.sc_w1` (W1),
  `Over.step_erase_cur`, `Over.sc_step`, `Over.sc_equivariant` and `Over.sc_noInvent` (I8),
  `Over.sc_localAct` (I9).  So nothing is asked of the SC machine beside an `Over`.
* `RAV.over`: the standard instance: the machine of `RA/Act.lean` over `Std.mach`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Nom.Res

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {X Y : Type*} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- An equivariant map, on the elements `νB. x`: the private names stay. -/
def map (f : X → Y) (hf : ∀ (π : FinPerm 𝔸) (x : X), f (π • x) = π • f x) : Res 𝔸 X → Res 𝔸 Y :=
  Quotient.map (sa := resSetoid 𝔸 X) (sb := resSetoid 𝔸 Y) (fun p => (p.1, f p.2)) (by
    rintro ⟨B, x⟩ ⟨B', x'⟩ ⟨π, h1, h2⟩
    have h1' : π • x = x' := h1
    exact ⟨π, by rw [← h1']; exact (hf π x).symm, fun a ha => h2 a (supp_map_subset f hf x ha)⟩)

@[simp] theorem map_mk (f : X → Y) (hf : ∀ (π : FinPerm 𝔸) (x : X), f (π • x) = π • f x)
    (B : Finset 𝔸) (x : X) : map f hf (mk B x) = mk B (f x) :=
  rfl

/-- `Res.map` of an equivariant map is equivariant. -/
theorem map_smul (f : X → Y) (hf : ∀ (π : FinPerm 𝔸) (x : X), f (π • x) = π • f x)
    (π : FinPerm 𝔸) (o : Res 𝔸 X) : map f hf (π • o) = π • map f hf o := by
  induction o using Res.ind with
  | h B x => rw [smul_mk, map_mk, map_mk, smul_mk, hf]

end Nom.Res

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- An RA machine over the SC machine `M`: memories `Mem` with an erasure to the states of `M`, a
machine `MR` on them over the signature with views, currency, and the action lemmas. -/
structure Over {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [NomSepAlg 𝔸 W] (M : Machine 𝔸 S W) (Mem : Type) [NomSepAlg 𝔸 Mem] where
  /-- (W1) for the memories -/
  w1 : NomSepAlg.W1 𝔸 Mem
  /-- the erasure of a memory: a state of the SC machine -/
  erase : Mem → W
  /-- the erasure is equivariant -/
  erase_smul : ∀ (π : FinPerm 𝔸) (m : Mem), erase (π • m) = π • erase m
  /-- the erasure of a product is the product of the erasures -/
  erase_join : ∀ {m₁ m₂ m : Mem}, Join m₁ m₂ m → Join (erase m₁) (erase m₂) (erase m)
  /-- two memories have a product if their erasures have -/
  join_of_erase : ∀ {m₁ m₂ : Mem} {h : W}, Join (erase m₁) (erase m₂) h →
    ∃ m, Join m₁ m₂ m ∧ erase m = h
  /-- a memory over a product is a product of memories over the factors -/
  erase_split : ∀ {m : Mem} {h₁ h₂ : W}, Join h₁ h₂ (erase m) →
    ∃ m₁ m₂, Join m₁ m₂ m ∧ erase m₁ = h₁ ∧ erase m₂ = h₂
  /-- in one way only -/
  erase_split_unique : ∀ {m m₁ m₂ m₁' m₂' : Mem}, Join m₁ m₂ m → Join m₁' m₂' m →
    erase m₁ = erase m₁' → m₁ = m₁'
  /-- the erasure has no name that the memory has not -/
  supp_erase : ∀ m : Mem, supp (𝔸 := 𝔸) (erase m) ⊆ supp m
  /-- a memory over each state -/
  lift : W → Mem
  /-- a view that is current for it -/
  vlift : W → RA.View 𝔸
  erase_lift : ∀ h : W, erase (lift h) = h
  supp_lift : ∀ h : W, supp (𝔸 := 𝔸) (lift h) = supp h
  supp_vlift : ∀ h : W, supp (𝔸 := 𝔸) (vlift h) ⊆ supp h
  /-- the RA machine: the actions of `S` at a view, on the memories -/
  MR : Machine 𝔸 (S.withView 𝔸) Mem
  /-- (RA-M) -/
  equivariant : MR.Equivariant
  /-- (RA-M) -/
  noInvent : MR.NoInvent
  /-- (RA-L) -/
  localAct : ∀ a : (S.withView 𝔸).Act, MR.LocalAct a
  /-- the view is current for the memory -/
  Cur : RA.View 𝔸 → Mem → Prop
  cur_mono : ∀ {V V' : RA.View 𝔸} {p : Mem}, Cur V p → V ≤ V' → Cur V' p
  cur_smul : ∀ {V : RA.View 𝔸} {p : Mem}, Cur V p → ∀ π : FinPerm 𝔸, Cur (π • V) (π • p)
  cur_emp : ∀ V : RA.View 𝔸, Cur V emp
  cur_join : ∀ {V : RA.View 𝔸} {p q m : Mem}, Join p q m → (Cur V m ↔ Cur V p ∧ Cur V q)
  cur_lift : ∀ h : W, Cur (vlift h) (lift h)
  /-- (RA-A) (0): where the SC action faults from the erasure, the action at a view faults -/
  act_fault : ∀ (k : S.Kind) (a : S.Arg k) (V : RA.View 𝔸) (m : Mem),
    M.step ⟨k, a⟩ (erase m) = none → MR.step (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m = none
  /-- (RA-A′): a step at a view erases to a step of the SC action, with the same result and the
  same new names, and the view does not go back -/
  act_erase : ∀ (k : S.Kind) (a : S.Arg k) (V : RA.View 𝔸) (m : Mem) (B : Finset 𝔸) (b : S.Ret k)
    (V' : RA.View 𝔸) (m' : Mem),
    MR.ActStep (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m B (b, V') m' →
      M.ActStep ⟨k, a⟩ (erase m) B b (erase m') ∧ V ≤ V'
  /-- (RA-A′): if the action at a view does not fault, a step of the SC action from the erasure
  whose new names are new to the argument, the view and the memory is the erasure of a step at
  the view -/
  act_lift : ∀ (k : S.Kind) (a : S.Arg k) (V : RA.View 𝔸) (m : Mem),
    MR.step (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m ≠ none →
      ∀ (B : Finset 𝔸) (b : S.Ret k) (h' : W), M.ActStep ⟨k, a⟩ (erase m) B b h' →
        Disjoint B (supp a) → Disjoint B (supp V) → Disjoint B (supp m) →
          ∃ V' m', MR.ActStep (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m B (b, V') m' ∧ erase m' = h'
  /-- (RA-A) (1): at a current view, where the SC action does not fault from the erasure of the
  part, the action does not fault beside any frame -/
  act_safe : ∀ (k : S.Kind) (a : S.Arg k) {V : RA.View 𝔸} {p g m : Mem}, Cur V p → Join p g m →
    M.step ⟨k, a⟩ (erase p) ≠ none → MR.step (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m ≠ none
  /-- (RA-A) (2): then a step leaves the frame, and the new view is current for the new part.  The
  names of the new view are names of the argument, the view or the result; those of the new part
  may also be names of the part -/
  act_cur : ∀ (k : S.Kind) (a : S.Arg k) {V : RA.View 𝔸} {p g m : Mem}, Cur V p → Join p g m →
    M.step ⟨k, a⟩ (erase p) ≠ none →
      ∀ (B : Finset 𝔸) (b : S.Ret k) (V' : RA.View 𝔸) (m' : Mem),
        MR.ActStep (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m B (b, V') m' →
          ∃ p', Join p' g m' ∧ Cur V' p' ∧
            supp (𝔸 := 𝔸) V' ⊆ supp a ∪ supp V ∪ supp b ∧
            supp (𝔸 := 𝔸) p' ⊆ supp a ∪ supp V ∪ supp p ∪ supp b

/-- The names of an action at a view: those of the argument and of the view. -/
theorem supp_actV {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] (k : S.Kind) (a : S.Arg k)
    (V : RA.View 𝔸) :
    supp (𝔸 := 𝔸) (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) = supp a ∪ supp V :=
  (ActSig.supp_act _).trans (supp_prod a V)

namespace Over

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M Mem)

/-- The erasure of the empty memory is the empty state. -/
theorem erase_emp : R.erase (emp : Mem) = emp :=
  join_cancel (R.erase_join (join_emp (emp : Mem))) (join_comm (join_emp _))

/-- The second memory of a split is unique too. -/
theorem erase_split_unique_right {m m₁ m₂ m₁' m₂' : Mem} (hj : Join m₁ m₂ m)
    (hj' : Join m₁' m₂' m) (e : R.erase m₂ = R.erase m₂') : m₂ = m₂' :=
  R.erase_split_unique (join_comm hj) (join_comm hj') e

/-- The erasure of an outcome: `νB. ((b, V'), m') ↦ νB. (b, erase m')`.  The view is dropped, and the
binder is kept. -/
def eraseOut (k : S.Kind) : Res 𝔸 ((S.Ret k × RA.View 𝔸) × Mem) → Res 𝔸 (S.Ret k × W) :=
  Res.map (fun x => (x.1.1, R.erase x.2)) fun π x =>
    Prod.ext rfl (R.erase_smul π x.2)

@[simp] theorem eraseOut_mk (k : S.Kind) (B : Finset 𝔸) (b : S.Ret k) (V' : RA.View 𝔸) (m' : Mem) :
    R.eraseOut k (Res.mk B ((b, V'), m')) = Res.mk B (b, R.erase m') :=
  rfl

end Over

/-! ## The standard instance -/

variable (𝔸) in
/-- The RA machine of `RA/Act.lean` over the standard machine. -/
noncomputable def over : Over (Std.machD16 𝔸) (Mem 𝔸) where
  w1 := mem_w1
  erase := erase
  erase_smul := erase_smul
  erase_join := erase_join
  join_of_erase := join_of_erase_join
  erase_split := erase_split
  erase_split_unique := erase_split_unique
  supp_erase := supp_erase_subset
  lift := ofHeap
  vlift := vofHeap
  erase_lift := erase_ofHeap
  supp_lift := supp_ofHeap
  supp_vlift := supp_vofHeap_subset
  MR := mach 𝔸
  equivariant := equivariant
  noInvent := noInvent
  localAct := localAct
  Cur := Cur
  cur_mono := Cur.mono
  cur_smul := Cur.smul
  cur_emp := cur_emp
  cur_join := cur_join
  cur_lift := cur_ofHeap
  act_fault := act_fault
  act_erase := act_erase
  act_lift := act_lift
  act_safe := fun k a _ _ _ _ hc hj => act_safe k a hc hj
  act_cur := fun k a _ _ _ _ hc hj => act_cur k a hc hj

end RAV

end SSA
