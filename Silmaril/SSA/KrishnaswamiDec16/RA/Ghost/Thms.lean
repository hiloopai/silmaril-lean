module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Ghost.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.Ghost

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Ghost.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{0}} {Srt : Type}
  {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
/-- **A ghost step of the machine of threads that does not fault leaves the state as it was and
makes no name**: every outcome is `ν∅. (b, w)`.  The ghost step is `observe` of a functional
family. -/
theorem withGhostT_ghost_mem (hW1 : NomSepAlg.W1 𝔸 W) {γ : GKind Srt}
    {𝓟 : GKind.Arg 𝔸 El W γ} {w : W}
    {O : Set (Res 𝔸 (GKind.Ret 𝔸 El γ × W))}
    (h : (M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) w = some O)
    {o : Res 𝔸 (GKind.Ret 𝔸 El γ × W)} (ho : o ∈ O) :
    ∃ b : GKind.Ret 𝔸 El γ, o = Res.mk ∅ (b, w) :=
  proof_withGhostT_ghost_mem hW1 h ho

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
/-- The same, of a step: the state after is the state before, and no name is private. -/
theorem withGhostT_actStep_ghost (hW1 : NomSepAlg.W1 𝔸 W) {γ : GKind Srt}
    {𝓟 : GKind.Arg 𝔸 El W γ} {w w' : W} {B : Finset 𝔸}
    {b : GKind.Ret 𝔸 El γ}
    (h : (M₀.withGhostTD16 El).ActStep (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) w B b w') :
    w' = w ∧ B = ∅ :=
  proof_withGhostT_actStep_ghost hW1 h

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
/-- What the ghost step is: `observe(𝓟)` from `w` has the outcome `ν∅. (b, w)` exactly if `𝓟` is
functional and a part of `w` is in `𝓟(b)`. -/
theorem withGhostT_observe_mem (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W} {w : W}
    {b : El s} :
    (∃ O, (M₀.withGhostTD16 El).step (⟨.inr (.observe s), 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) w = some O ∧
        Res.mk ∅ (b, w) ∈ O) ↔
      𝓟.Functional ∧ ∃ w₀ p, Join w₀ p w ∧ p ∈ 𝓟.sat b :=
  proof_withGhostT_observe_mem hW1

end Machine

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section GhostOut

variable {W Mem Y : Type} [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 Mem] [Nominal 𝔸 Y]

theorem ghostOut_smul_mem (π : FinPerm 𝔸) {V : RA.View 𝔸} {m : Mem} {O : Set (Res 𝔸 (Y × W))}
    {o : Res 𝔸 ((Y × RA.View 𝔸) × Mem)} (h : o ∈ ghostOut V m O) :
    π • o ∈ ghostOut (π • V) (π • m) ((π • ·) '' O) :=
  proof_ghostOut_smul_mem π h

/-- `ghostOut` is equivariant. -/
theorem ghostOut_smul (π : FinPerm 𝔸) (V : RA.View 𝔸) (m : Mem) (O : Set (Res 𝔸 (Y × W))) :
    (π • ·) '' ghostOut V m O = ghostOut (π • V) (π • m) ((π • ·) '' O) :=
  proof_ghostOut_smul π V m O

end GhostOut

namespace Over

variable {S₀ : ActSig.{0}} {Srt : Type} {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)]
  [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M₀ Mem)

theorem machT_step_inl (k : S₀.Kind) (x : S₀.Arg k × RA.View 𝔸) (m : Mem) :
    (R.machT El).step (⟨.inl k, x⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m =
      R.MR.step (⟨k, x⟩ : (S₀.withView 𝔸).Act) m :=
  rfl

theorem machT_step_inr (γ : GKind Srt) (𝓟 : GKind.Arg 𝔸 El W γ) (V : RA.View 𝔸)
    (m : Mem) :
    (R.machT El).step (⟨.inr γ, (𝓟, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m =
      ((M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (R.erase m)).map
        (ghostOut V m) :=
  proof_machT_step_inr R γ 𝓟 V m

/-- A ghost step at a view faults exactly where the ghost step of the SC machine faults from the
erasure. -/
theorem machT_ghost_ne_none {γ : GKind Srt} {𝓟 : GKind.Arg 𝔸 El W γ}
    {V : RA.View 𝔸} {m : Mem} :
    (R.machT El).step (⟨.inr γ, (𝓟, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m ≠ none ↔
      (M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (R.erase m) ≠ none :=
  proof_machT_ghost_ne_none R

/-- The outcomes of a ghost step at a view from `m`: `ν∅. ((b, V), m)` for each outcome
`ν∅. (b, erase m)` of the ghost step of the SC machine. -/
theorem mem_ghostOut_iff {γ : GKind Srt} {𝓟 : GKind.Arg 𝔸 El W γ} {m : Mem}
    {O : Set (Res 𝔸 (GKind.Ret 𝔸 El γ × W))} (V : RA.View 𝔸)
    (hO : (M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (R.erase m) = some O)
    {o : Res 𝔸 ((GKind.Ret 𝔸 El γ × RA.View 𝔸) × Mem)} :
    o ∈ ghostOut V m O ↔
      ∃ b, Res.mk ∅ (b, R.erase m) ∈ O ∧ o = Res.mk ∅ ((b, V), m) :=
  proof_mem_ghostOut_iff R V hO

/-- **A ghost step at a view**: it makes no name, the view and the memory are as they were, and the
result is that of a ghost step of the SC machine from the erased memory. -/
theorem machT_actStep_ghost {γ : GKind Srt} {𝓟 : GKind.Arg 𝔸 El W γ}
    {V V' : RA.View 𝔸} {m m' : Mem} {B : Finset 𝔸} {b : GKind.Ret 𝔸 El γ} :
    (R.machT El).ActStep (⟨.inr γ, (𝓟, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m B (b, V') m' ↔
      B = ∅ ∧ V' = V ∧ m' = m ∧
        ∃ O, (M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (R.erase m) = some O ∧
          Res.mk ∅ (b, R.erase m) ∈ O :=
  proof_machT_actStep_ghost R

/-- **`observe` at a view** (logic.md L1): `observe(𝓟)@V` from `m` has the one outcome
`ν∅. ((b, V), m)`, where `𝓟` is functional and a part of `erase m` is in `𝓟(b)`. -/
theorem machT_actStep_observe {s : Srt} {𝓟 : Fam 𝔸 (El s) W} {V V' : RA.View 𝔸} {m m' : Mem}
    {B : Finset 𝔸} {b : El s} :
    (R.machT El).ActStep (⟨.inr (.observe s), (𝓟, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m B
        (b, V') m' ↔
      B = ∅ ∧ V' = V ∧ m' = m ∧ 𝓟.Functional ∧ ∃ w₀ p, Join w₀ p (R.erase m) ∧ p ∈ 𝓟.sat b :=
  (R.machT_actStep_ghost (γ := .observe s) (𝓟 := 𝓟) (b := b)).trans
    (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      Machine.withGhostT_observe_mem R.sc_w1)

/-! ### (RA-M), (RA-L) -/

/-- (RA-M): the machine is equivariant. -/
theorem machT_equivariant : (R.machT El).Equivariant :=
  proof_machT_equivariant R

/-- (RA-M): the machine invents no name. -/
theorem machT_noInvent : (R.machT El).NoInvent :=
  proof_machT_noInvent R

/-- (RA-L): every action at every view is local. -/
theorem machT_localAct (a : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) : (R.machT El).LocalAct a :=
  proof_machT_localAct R a

/-! ### (RA-A′), (RA-A) -/

/-- (RA-A) (0) -/
theorem machT_act_fault (k : (ghostSig 𝔸 S₀ El W).Kind) (a : (ghostSig 𝔸 S₀ El W).Arg k)
    (V : RA.View 𝔸) (m : Mem)
    (h : (M₀.withGhostTD16 El).step ⟨k, a⟩ (R.erase m) = none) :
    (R.machT El).step (⟨k, (a, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m = none :=
  proof_machT_act_fault R k a V m h

/-- (RA-A′): a step at a view erases to a step of the machine of threads. -/
theorem machT_act_erase (k : (ghostSig 𝔸 S₀ El W).Kind) (a : (ghostSig 𝔸 S₀ El W).Arg k)
    (V : RA.View 𝔸) (m : Mem) (B : Finset 𝔸) (b : (ghostSig 𝔸 S₀ El W).Ret k) (V' : RA.View 𝔸)
    (m' : Mem)
    (h : (R.machT El).ActStep (⟨k, (a, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m B (b, V')
      m') :
    (M₀.withGhostTD16 El).ActStep ⟨k, a⟩ (R.erase m) B b (R.erase m') ∧ V ≤ V' :=
  proof_machT_act_erase R k a V m B b V' m' h

/-- (RA-A′): a step of the machine of threads from the erasure is the erasure of a step at the
view, if the action at the view does not fault. -/
theorem machT_act_lift (k : (ghostSig 𝔸 S₀ El W).Kind) (a : (ghostSig 𝔸 S₀ El W).Arg k)
    (V : RA.View 𝔸) (m : Mem)
    (hne : (R.machT El).step (⟨k, (a, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m ≠ none)
    (B : Finset 𝔸) (b : (ghostSig 𝔸 S₀ El W).Ret k) (h' : W)
    (hs : (M₀.withGhostTD16 El).ActStep ⟨k, a⟩ (R.erase m) B b h') (hda : Disjoint B (supp a))
    (hdV : Disjoint B (supp V)) (hdm : Disjoint B (supp m)) :
    ∃ V' m', (R.machT El).ActStep (⟨k, (a, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m B
      (b, V') m' ∧ R.erase m' = h' :=
  proof_machT_act_lift R k a V m hne B b h' hs hda hdV hdm

/-- (RA-A) (1): at a current view, where the action of the machine of threads does not fault from
the erasure of the part, the action at the view does not fault beside any frame. -/
theorem machT_act_safe (k : (ghostSig 𝔸 S₀ El W).Kind) (a : (ghostSig 𝔸 S₀ El W).Arg k)
    {V : RA.View 𝔸} {p g m : Mem} (hc : R.Cur V p) (hj : Join p g m)
    (h0 : (M₀.withGhostTD16 El).step ⟨k, a⟩ (R.erase p) ≠ none) :
    (R.machT El).step (⟨k, (a, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m ≠ none :=
  proof_machT_act_safe R k a hc hj h0

/-- (RA-A) (2): then a step leaves the frame, and the new view is current for the new part.  After
a ghost step the part and the view are as they were. -/
theorem machT_act_cur (k : (ghostSig 𝔸 S₀ El W).Kind) (a : (ghostSig 𝔸 S₀ El W).Arg k)
    {V : RA.View 𝔸} {p g m : Mem} (hc : R.Cur V p) (hj : Join p g m)
    (h0 : (M₀.withGhostTD16 El).step ⟨k, a⟩ (R.erase p) ≠ none) (B : Finset 𝔸)
    (b : (ghostSig 𝔸 S₀ El W).Ret k) (V' : RA.View 𝔸) (m' : Mem)
    (hs : (R.machT El).ActStep (⟨k, (a, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m B (b, V')
      m') :
    ∃ p', Join p' g m' ∧ R.Cur V' p' ∧
      supp (𝔸 := 𝔸) V' ⊆ supp a ∪ supp V ∪ supp b ∧
      supp (𝔸 := 𝔸) p' ⊆ supp a ∪ supp V ∪ supp p ∪ supp b :=
  proof_machT_act_cur R k a hc hj h0 B b V' m' hs

/-! ## The construction -/

variable (El) in
/-- **The RA machine over the machine of threads**: the same memories, erasure, lifts and currency;
an action of the model is run by `R.MR`, and a ghost step is run on the erased memory, changes
neither the memory nor the view, and faults where the ghost step of the SC machine faults. -/
noncomputable def withGhostT : Over (M₀.withGhostTD16 El) Mem where
  w1 := R.w1
  erase := R.erase
  erase_smul := R.erase_smul
  erase_join := R.erase_join
  join_of_erase := R.join_of_erase
  erase_split := R.erase_split
  erase_split_unique := R.erase_split_unique
  supp_erase := R.supp_erase
  lift := R.lift
  vlift := R.vlift
  erase_lift := R.erase_lift
  supp_lift := R.supp_lift
  supp_vlift := R.supp_vlift
  MR := R.machT El
  equivariant := R.machT_equivariant
  noInvent := R.machT_noInvent
  localAct := R.machT_localAct
  Cur := R.Cur
  cur_mono := R.cur_mono
  cur_smul := R.cur_smul
  cur_emp := R.cur_emp
  cur_join := R.cur_join
  cur_lift := R.cur_lift
  act_fault := R.machT_act_fault
  act_erase := R.machT_act_erase
  act_lift := R.machT_act_lift
  act_safe := fun k a _ _ _ _ hc hj => R.machT_act_safe k a hc hj
  act_cur := fun k a _ _ _ _ hc hj => R.machT_act_cur k a hc hj

@[simp] theorem withGhostT_MR : (R.withGhostT El).MR = R.machT El := rfl

@[simp] theorem withGhostT_erase : (R.withGhostT El).erase = R.erase := rfl

@[simp] theorem withGhostT_lift : (R.withGhostT El).lift = R.lift := rfl

@[simp] theorem withGhostT_vlift : (R.withGhostT El).vlift = R.vlift := rfl

@[simp] theorem withGhostT_Cur : (R.withGhostT El).Cur = R.Cur := rfl

end Over

/-! ## The standard instance -/

variable (𝔸) in
/-- The RA machine over the machine of threads of the standard model: the machine of `RA/Act.lean`,
with the ghost step. -/
noncomputable def overT : Over (Std.modelD16 𝔸).Mt (Mem 𝔸) :=
  (over 𝔸).withGhostT (Ref.TyDen (Std.base 𝔸))

end RAV

end SSA
