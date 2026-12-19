module

public import Silmaril.Proofs.SSA.LoopConversion.TotalRound.Residuals
public import Silmaril.SSA.Refinement.UniformSwap.ExactHistory.Thms

/-! Exact words under permutation and extension of reservations.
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

abbrev Take (sem : F → Set (Part A W F)) (e : Event E) (s t : Pos S E) :=
  EMove sem E.part (fun q B N l q' => E.move q B N l e.mark q' ∧ e = ⟨q, B, l, e.mark, q'⟩) s t

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
theorem Take.real (p : Take sem e s t) : (sys M sem E).move s e.mark t := by
  cases p with | mk a b c d f => exact .mk a b.1 c d f

def Anchors (K : Finset A) (w : List (Event E)) : Prop :=
  ∀ e ∈ w, Supports (↑K : Set A) e.src ∧ e.made ⊆ K ∧
    Supports (↑K : Set A) e.label ∧ Supports (↑K : Set A) e.dst

omit [DecidableEq A] [Infinite A] in
theorem Anchors.mono {L : Finset A} (h : Anchors K w) (sub : K ⊆ L) : Anchors L w := by
  intro e he
  obtain ⟨a, b, c, d⟩ := h e he
  have le := Finset.coe_subset.mpr sub
  exact ⟨a.mono le, b.trans sub, c.mono le, d.mono le⟩

variable (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) φ, ∀ p ∈ sem φ, π • p ∈ sem (π • φ))

include hw in
theorem anchors_of_path (path : Along M sem E w s t) (kn : Known E s.1 s.2.1 s.2.2) :
    ∃ K, Anchors K w := by
  induction path with
  | refl => exact ⟨∅, by simp [Anchors]⟩
  | step _ _ ih => exact ih kn
  | @move l x y z f p mv ih =>
    obtain ⟨G, hG⟩ := ih kn
    have a := Known.reach hw (forgetting p) kn
    have b := Known.reach hw (forgetting (p.move f mv)) kn
    let K := G ∪ y.1 ∪ z.1 ∪ f.made ∪ f.label.names
    have subs : G ⊆ K ∧ y.1 ⊆ K ∧ z.1 ⊆ K ∧ f.made ⊆ K ∧ f.label.names ⊆ K := by
      have h₃ : G ∪ y.1 ∪ z.1 ∪ f.made ⊆ K := Finset.subset_union_left
      have h₂ : G ∪ y.1 ∪ z.1 ⊆ K := Finset.subset_union_left.trans h₃
      have h₁ : G ∪ y.1 ⊆ K := Finset.subset_union_left.trans h₂
      exact ⟨Finset.subset_union_left.trans h₁, Finset.subset_union_right.trans h₁,
        Finset.subset_union_right.trans h₂, Finset.subset_union_right.trans h₃, Finset.subset_union_right⟩
    refine ⟨K, fun e hit => ?_⟩
    rcases List.mem_append.mp hit with old | now
    · exact hG.mono subs.1 e old
    obtain rfl := List.mem_singleton.mp now
    have eq : e.src = y.2.2 ∧ e.dst = z.2.2 := by
      cases mv with | mk _ offer _ _ _ => exact ⟨congrArg Event.src offer.2, congrArg Event.dst offer.2⟩
    rw [eq.1, eq.2]
    exact ⟨a.state.mono (Finset.coe_subset.mpr subs.2.1), subs.2.2.2.1,
      MvLbl.supports_iff.mpr subs.2.2.2.2, b.state.mono (Finset.coe_subset.mpr subs.2.2.1)⟩

include he hs in
theorem rename_path {π : FinPerm A} (named : E.Named K) (fix : ∀ a ∈ K, π a = a)
    (path : Along M sem E w s t) (pins : Anchors K w) :
    Along M sem E w (stSmul π s) (stSmul π t) := by
  induction path with
  | refl => exact .refl _
  | step _ h ih => exact (ih pins).step (EStep.smul he hs π (named.part π fix) h)
  | @move l x y z f p mv ih =>
    refine (ih (fun e m => pins e (List.mem_append_left _ m))).move f (EMove.smul hs π (named.part π fix) ?_ mv)
    rintro q B N u q' ⟨offer, eq⟩
    obtain ⟨a, b, c, d⟩ := pins f (List.mem_append_right _ (List.mem_singleton_self _))
    refine ⟨named.move π fix _ _ _ _ _ _ offer, ?_⟩
    rw [eq] at a b c d
    change Supports _ q at a
    change B ⊆ K at b
    change Supports _ u at c
    change Supports _ q' at d
    rwa [a π fix, FinPerm.map_eq_of_fixes fun i hi => fix i (b hi), c π fix, d π fix]

abbrev addNames (s : Pos S E) (G : Finset A) : Pos S E := (s.1 ∪ G, s.2)

omit [∀ k, Nominal A (S.Arg k)] in
theorem extend_path (named : E.Named K) (p : Along M sem E w s t) {G : Finset A} (off : Disjoint G t.1) :
    Along M sem E w (addNames s G) (addNames t G) := by
  induction p with
  | refl => exact .refl _
  | step _ edge ih =>
    cases edge with
    | @mk D σ τ q a B N z fit st fresh =>
      have free := off.symm.mono_left
        (st.made_subset.trans (Finset.subset_union_right.trans Finset.subset_union_left))
      have next := ih (off.mono_right (Finset.subset_union_left.trans Finset.subset_union_left))
      have dis : Disjoint B (D ∪ G ∪ supp z.1) := by
        rw [Finset.union_right_comm]; exact Finset.disjoint_union_right.mpr ⟨fresh, free⟩
      have H := next.step (.mk fit st dis)
      simpa only [addNames, Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using H
  | move e _ edge ih =>
    cases edge with
    | @mk D σ τ q r B N l z fit offer act ok fresh =>
      have sub := named.known _ _ _ _ _ _ offer.1
      have free := off.symm.mono_left (sub.trans (Finset.subset_union_right.trans Finset.subset_union_left))
      have next := ih (off.mono_right (Finset.subset_union_left.trans Finset.subset_union_left))
      have dis : Disjoint B (D ∪ G ∪ supp z.1) := by
        rw [Finset.union_right_comm]; exact Finset.disjoint_union_right.mpr ⟨fresh, free⟩
      have H := next.move e (.mk fit offer act ok dis)
      simpa only [addNames, Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using H

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
theorem shrink_path (p : Along M sem E w s t) {D : Finset A} (sub : D ⊆ s.1) :
    ∃ V ⊆ t.1, Along M sem E w (D, s.2) (V, t.2) := by
  induction p with
  | refl => exact ⟨D, sub, .refl _⟩
  | step _ edge ih =>
    obtain ⟨H, h, run⟩ := ih sub
    cases edge with
    | mk f st fr =>
      exact ⟨_, Finset.union_subset_union_left (Finset.union_subset_union_left h),
        run.step (.mk f st (fr.mono_right (Finset.union_subset_union_left h)))⟩
  | move e _ edge ih =>
    obtain ⟨H, h, run⟩ := ih sub
    cases edge with
    | mk f off st p' fr =>
      exact ⟨_, Finset.union_subset_union_left (Finset.union_subset_union_left h),
        run.move e (.mk f off st p' (fr.mono_right (Finset.union_subset_union_left h)))⟩
end
end SSA.LoopConversion.TotalRound.Proofs.RoundHistory.Residual
