module

public import Silmaril.Proofs.SSA.LoopConversion.TotalRound.CompareWords

/-! A fixed external event has a finite set of relevant successors.
Independent lemmas for Neel Krishnaswami's SSA-v2 pool semantics. -/

@[expose] public section
namespace SSA.LoopConversion.TotalRound.Proofs.RoundHistory.Residual
open Nom SepAlg Pool PoolTraces.History Sys.MarkRank
open scoped ProdAlg
noncomputable section
universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)] [∀ k, Nominal A (S.Arg k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {s t v : Pos S E} {e : Event E} {w : List (Event E)} {K : Finset A}

def tableAfter (U : Tbl A W F) : Pool.Lbl A W F → Tbl A W F
  | .fork t f => U.thIns t (f, .running)
  | .stop t r => ((U.th.val t).map fun z => U.thIns t (z.1, .stopped r)).getD U
  | .join t _ => U.thDel t
  | .detach t => U.thDel t
  | .newlock t f r => U.lkIns t (f, .free r)
  | .acquire t _ => ((U.lk.val t).map fun z => U.lkIns t (z.1, .held)).getD U
  | .release t r => ((U.lk.val t).map fun z => U.lkIns t (z.1, .free r)).getD U
  | .destroy t _ => U.lkDel t

theorem act_table {U V : Tbl A W F} {a b : Part A W F} {l : Pool.Lbl A W F}
    (act : TAct sem U a l V b) : V = tableAfter U l := by
  cases act <;> simp [tableAfter, *]

theorem eact_table {U V : Tbl A W F} {a b : Part A W F} {l : Pool.Lbl A W F}
    (act : EAct sem U a l V b) : V = tableAfter U l := by
  cases act with
  | fork _ _ h _ => exact act_table h
  | stop _ _ _ _ _ h => exact act_table h
  | gone _ _ _ _ h _ => simp [tableAfter, h]
  | node _ h => exact act_table h

def cfgAfter (σ : Cfg A S W F X) : MvLbl A W F X → Cfg A S W F X
  | .quiet => σ
  | .node l => σ.withTbl (tableAfter σ.toTbl l)
  | .cont i _ _ _ => (σ.dropOut i).dropTok i

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
theorem move_cfg {σ τ : Cfg A S W F X} {a b : Part A W F} {l : MvLbl A W F X}
    (move : Move sem σ a l τ b) : τ = cfgAfter σ l := by
  cases move with
  | quiet => rfl
  | cont => rfl
  | node act _ => rw [cfgAfter, eact_table act]

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
theorem event_cfg (h : Take sem e s t) : t.2 = (cfgAfter s.2.1 e.label, e.dst) := by
  cases h with
  | mk _ offer act _ _ => rw [offer.2]; exact Prod.ext (move_cfg act) rfl

/-- Keep witnesses in the original system, even if a classification
uses a representative outside it. -/
theorem finite_reps {I J : Type u} (C : Finset I) (P : J → Prop) (R : J → I → Prop)
    (maps : ∀ y, P y → ∃ i ∈ C, R y i) :
    ∃ F : Finset J, (∀ z ∈ F, P z) ∧ ∀ y, P y → ∃ z ∈ F, ∃ i, R y i ∧ R z i := by
  classical
  let B := C.filter (fun i => ∃ j, P j ∧ R j i)
  have choose (i : B) : ∃ j, P j ∧ R j i.val := (Finset.mem_filter.mp i.property).2
  let rep (i : B) := (choose i).choose
  refine ⟨B.attach.image rep, ?_, ?_⟩
  · rintro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact (choose i).choose_spec.1
  intro y hy
  obtain ⟨i, ci, yi⟩ := maps y hy
  let j : B := ⟨i, Finset.mem_filter.mpr ⟨ci, y, hy, yi⟩⟩
  exact ⟨rep j, Finset.mem_image.mpr ⟨j, Finset.mem_attach _ _, rfl⟩, i, yi, (choose j).choose_spec.2⟩

variable (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) φ, ∀ p ∈ sem φ, π • p ∈ sem (π • φ))

include hw he hs in
theorem move_reps (kn : Known E s.1 s.2.1 s.2.2) (pins : Anchors K w) (e : Event E) :
    ∃ f : Finset (Pos S E), (∀ z ∈ f, Take sem e s z) ∧
      ∀ y, Take sem e s y → ∃ z ∈ f, Includes M sem E y w z w := by
  obtain ⟨f, hit, reps⟩ := finite_reps K.powerset (Take sem e s) (fun y c => y.1 ∩ K = c)
    (fun _ _ => ⟨_, Finset.mem_powerset.mpr Finset.inter_subset_right, rfl⟩)
  refine ⟨f, hit, fun y h => ?_⟩
  obtain ⟨z, hz, i, h₁, h₂⟩ := reps y h
  have same := (event_cfg (hit z hz)).trans (event_cfg h).symm
  exact ⟨z, hz, includes_reservation hw he hs pins (kn.move (h.real (M := M))) same
    ((h₂.trans h₁.symm).le.trans Finset.inter_subset_left)⟩
end
end SSA.LoopConversion.TotalRound.Proofs.RoundHistory.Residual
