module

public import Silmaril.SSA.GradedIteration.Relation
public import Silmaril.SSA.GradedIteration.Sound
public import Silmaril.SSA.Krishnaswami.Model.Consistent.Thms

/-! # Same payload and ambient label, different effects -/

@[expose] public section

namespace SSA.GradedIteration.Outcomes

open TypeModel
universe u
variable {X A B : Type u} {S : Sig}

/-- The right component feeds its argument straight back. -/
def backEdge {Γ : Ctx S} {L : S.LTy} : Lbl S Γ L L := .fix .stoup (.snd .stoup)

theorem no_run_back {x : X} {a : A} {b : B} :
    ¬ Rel.Run (Rel.pure (fun p : X × A => Sum.inr p.2)) x a b := by
  intro h
  induction h with
  | done h => cases h
  | step _ _ ih => exact ih

theorem backEdge_empty (I : Interp S rel.{u}) {Γ : Ctx S} {L : S.LTy}
    (p : I.ctx Γ × I.ty L.erase) :
    I.interpL (backEdge (Γ := Γ) (L := L)) p = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨_, h, _⟩
  exact no_run_back h

theorem backEdge_not_total (I : Interp S rel.{u}) {q : Flags} (h : q.1 = false) :
    ¬ filtration.allowed q (I.interpL (backEdge (Γ := []) (L := .arr .unit))) := by
  intro hf
  have hn := (hf (⟨⟩, ⟨⟩)).1 h
  exact Set.not_nonempty_empty (backEdge_empty I (Γ := []) (L := .arr .unit) _ ▸ hn)

/-- No predicate of just the two interfaces can recognize totality:
one equally typed handler is total and another has no exits. -/
theorem stoup_vs_backEdge (S : Sig) [IsEmpty S.POp] :
    filtration.allowed ⊥ ((trivInterp S).interpL (.stoup : Lbl S [] (.arr .unit) (.arr .unit))) ∧
    ¬ filtration.allowed ⊥ ((trivInterp S).interpL (backEdge (Γ := []) (L := .arr .unit))) :=
  ⟨filtration.pure _ _, backEdge_not_total _ rfl⟩

/-- With a ranking on the state, the relational direct loop only needs
the join of the two operand grades. -/
theorem iter_ranked (I : Interp S rel.{u}) {Γ : Ctx S} {C D : S.Ty} {q r : Flags}
    (s : Tm S .imp Γ C) (t : Tm S .imp (C :: Γ) (.sum D C))
    (hs : filtration.allowed q (I.interp s)) (ht : filtration.allowed r (I.interp t))
    (R : I.ty C → I.ty C → Prop) (wf : WellFounded R)
    (dec : ∀ x a a', Sum.inr a' ∈ I.interp t (x, a) → R a' a) :
    filtration.allowed (q ⊔ r) (I.interp (.iter s t)) :=
  filtration.sequence hs (iter_of_wellFounded R wf dec ht)

/-- For label feedback the ranking is on the accepted payload of N. -/
theorem fix_ranked (I : Interp S rel.{u}) {Γ : Ctx S} {L M N : S.LTy} {q r : Flags}
    (s : Lbl S Γ L M) (t : Lbl S Γ (.prod M N) N)
    (hs : filtration.allowed q (I.interpL s)) (ht : filtration.allowed r (I.interpL t))
    (R : I.lty N → I.lty N → Prop) (wf : WellFounded R)
    (dec : ∀ x a a', Sum.inr a' ∈ I.interpL t (x, a) → R a' a) :
    filtration.allowed (r ⊔ q) (I.interpL (.fix s t)) :=
  filtration.sequence (iter_of_wellFounded R wf dec ht) (filtration.reidx _ hs)

end SSA.GradedIteration.Outcomes
