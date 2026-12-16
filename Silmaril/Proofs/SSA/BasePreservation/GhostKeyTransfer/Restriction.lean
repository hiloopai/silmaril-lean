module

public import Silmaril.SSA.BasePreservation.GhostKeyTransfer.Defs

/-! Intersect entries and exits with a reservation. Only the frame
laws use the separation algebra. The grade of every label is unchanged. -/

public section
namespace SSA.BasePreservation.GhostKeyTransfer.Proofs
open Nom Ref SSA.Std Escape BaseStructure SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy} {A : sig.Ty}
  {G : Assn (model N) Δ} {H : Assn (model N) Γ}

theorem reservation (σ : Subst Γ Δ) : Reservation (vacant (N := N) σ) :=
  fun δ => ⟨AddressTest.extra σ δ, Finset.sdiff_subset, fun _ => Iff.rfl⟩

theorem lift (g : Reservation G) (h : Lift G H) : Reservation H := by
  induction h with
  | here => exact g
  | next _ ih =>
    rintro ⟨γ, a⟩
    obtain ⟨D, sub, ok⟩ := ih γ
    exact ⟨D, sub.trans (by rw [supp_cons]; exact Finset.subset_union_left), ok⟩

theorem split (h : Reservation H) {γ : (model N).env Γ} {p q w : Heap N} (j : Join p q w) :
    w ∈ H.sat γ ↔ p ∈ H.sat γ ∧ q ∈ H.sat γ := by
  obtain ⟨D, _, ok⟩ := h γ
  rw [ok, ok, ok, Heap.join_dom j, Finset.disjoint_union_left]

variable (H) (L M : LTyR (model N) Γ l) (X : LTyR (model N) (A :: Γ) l) (P F : Assn (model N) Γ)

theorem under : (L.wk (A := A)).and H.wk = (L.and H).wk := by
  induction L with
  | top | arr => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b

theorem restrict : SubD L (L.and H) := by
  induction L with
  | top => exact .top
  | arr => exact .arr (fun _ _ h => h.1) (Fx.le_refl _)
  | prod _ _ a b => exact .prod a b

theorem mono {L M : LTyR (model N) Γ l} (d : SubD L M) : SubD (L.and H) (M.and H) := by
  induction d with
  | top => exact .top
  | arr e f => exact .arr (fun _ _ h => ⟨e _ h.1, h.2⟩) f
  | prod _ _ a b => exact .prod a b

theorem ex : SubD (X.and H.wk).ex (X.ex.and H) := by
  induction X with
  | top => exact .top
  | prod _ _ a b => exact .prod a b
  | arr => exact .arr (fun _ _ ⟨⟨v, h⟩, k⟩ => ⟨v, h, k⟩) (Fx.le_refl _)

theorem lower (ρ : (model N).ty A → (model N).ty A → Prop)
    (e : ∀ (π : FinPerm N) x y, ρ x y → ρ (π • x) (π • y)) :
    SubD ((X.and H.wk).lower ρ e) ((X.lower ρ e).and H.wk) := by
  induction X with
  | top => exact .top
  | prod _ _ a b => exact .prod a b
  | arr => exact .arr (fun _ _ ⟨⟨v, hv, h⟩, k⟩ => ⟨v, hv, h, k⟩) (Fx.le_refl _)

theorem seq (φ : Fx) : (L.seq φ).and H = (L.and H).seq φ := by
  induction L <;> simp_all [LTyR.seq, LTyR.and]

theorem set (φ : Fx) : (L.set φ).and H = (L.and H).set φ := by
  induction L <;> simp_all [LTyR.set, LTyR.and]

theorem either : (P.or F).and H = (P.and H).or (F.and H) :=
  Assn.ext fun _ => Set.ext fun _ => or_and_right

theorem meet : (L.meet M).and H = (L.and H).meet (M.and H) := by
  induction L <;> cases M
  case top.top => rfl
  case prod.prod => simp_all [LTyR.meet, LTyR.and]
  case arr.arr => exact congrArg (fun Q => LTyR.arr _ Q _) (either H.wk _ _)

variable {H}
theorem separate (h : Reservation H) : (P.star F).and H = (P.and H).star (F.and H) := by
  refine Assn.ext fun _ => Set.ext fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨p, q, hp, hq, j⟩, s⟩
    obtain ⟨a, b⟩ := (split h j).mp s
    exact ⟨p, q, ⟨hp, a⟩, ⟨hq, b⟩, j⟩
  · rintro ⟨p, q, ⟨hp, a⟩, ⟨hq, b⟩, j⟩
    exact ⟨⟨p, q, hp, hq, j⟩, (split h j).mpr ⟨a, b⟩⟩

theorem frame (h : Reservation H) : (L.star F).and H = (L.and H).star (F.and H) := by
  induction L with
  | top => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b
  | arr A Q φ => exact congrArg (fun X => LTyR.arr A X φ) (separate Q F.wk (lift h (.next .here)))

private theorem removeUnit : SubD L ((L.star .emp).seq .one) := by
  induction L with
  | top => exact .top
  | prod _ _ a b => exact .prod a b
  | arr =>
    refine .arr ?_ ⟨And.left, And.left, And.left⟩
    rintro _ w ⟨p, _, hp, rfl, j⟩
    rwa [join_func j (join_emp p)]

variable {L P} {m : Mode} {r s : RTm (model N) Γ l .reg} {ε δ : Fx}

theorem readOnly (d : Proven (.reg m L r P ε)) (ro : ε.ro) :
    Proven (.reg m (L.and H) r (P.and H) ε) := by
  have a := Der.roInv d ro H .emp Fx.one
  refine .subEffectReg (.conseq (.narrowReg a (removeUnit _)) (fun _ w t => ⟨w, emp, t, rfl, join_emp w⟩)) ?_
  exact ⟨fun t => ⟨t, trivial⟩, fun t => ⟨t, trivial⟩, fun t => ⟨t, trivial⟩⟩

theorem regionTransfer (d : Proven (.reg m (L.and H) r (P.and H) ε)) (e : Proven (.eqReg L r s P))
    (a : Proven (.reg .part (L.and H) s (P.and H) δ)) : Proven (.reg m (L.and H) r (P.and H) δ) :=
  .eqEffectReg d (ChangeExits.region d a (.conseqEq e (fun _ _ h => h.1))) a

theorem labelTransfer {K Y : LTyR (model N) Γ k} {t u : RTm (model N) Γ l (.lab k)}
    (d : Proven (.lab m (L.and H) t (K.and H))) (same : K.set .none = Y.set .none)
    (e : Proven (.eqLab L t u Y)) (a : Proven (.lab .part (L.and H) u (Y.and H))) :
    Proven (.lab m (L.and H) t (Y.and H)) := by
  have k : (K.and H).set .none = (Y.and H).set .none := by rw [← set, ← set, same]
  have x := Der.subLab (toMode_lab d (Mode.Below.part _)) (SubD.set_none _)
  rw [k] at x
  exact .eqEffectLab d k (RecordSaturation.change_exits x (.subLab a (SubD.set_none _))
    (.subEq e (restrict H Y))) a

end SSA.BasePreservation.GhostKeyTransfer.Proofs
