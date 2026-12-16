module

public import Silmaril.SSA.TypedCompleteness.Existing.Defs
public import Silmaril.Proofs.SSA.TypedCompleteness.Existing.Cover
public import Silmaril.SSA.FootprintCompleteness.Thms

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Existing.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality FootprintCompleteness
open Silmaril.SSA.AssertionCompleteness (realize fragment heapStraight)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
variable {r s : Reg sig Γ l} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}

theorem existing_iff {p : sig.CTy} (t : LTm sig Γ l p) :
    existing t ↔ fragment False (fun f => f ≠ SEOp.ch) t ∧ fragment True (fun f => f ≠ SEOp.alloc) t := by
  unfold existing
  have weave {A B C D E F : Prop} (h : A ↔ B ∧ C) (g : D ↔ E ∧ F) :
      A ∧ D ↔ (B ∧ E) ∧ (C ∧ F) := by
    rw [h, g]
    exact ⟨fun ⟨⟨b, c⟩, ⟨e, f⟩⟩ => ⟨⟨b, e⟩, c, f⟩, fun ⟨⟨b, e⟩, ⟨c, f⟩⟩ => ⟨⟨b, c⟩, e, f⟩⟩
  induction t with
  | stoup | top | abort => exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
  | fix => exact ⟨fun h => h.1.elim, fun h => h.1.1.elim⟩
  | fst _ ih | snd _ ih | app _ _ ih | lam _ ih | let_ _ _ ih | letpair _ _ ih => exact ih
  | case _ _ _ ih jh | slet _ _ ih jh | pair _ _ ih jh => exact weave ih jh
  | op _ _ _ ih => exact weave Iff.rfl ih

private theorem of_pure {p : sig.CTy} {t : LTm sig Γ l p} (h : t.Pure) : existing t := by
  unfold existing
  induction h <;> simp only [fragment, *, and_self]

private theorem encoded (h : existing r) : existing (encode r) :=
  ⟨of_pure (LTm.Pure.unpack _ .stoup), h⟩

private theorem common_single {A : sig.Ty} {r s : Reg sig Γ (.arr A)}
    {U : Assn (model N) (A :: Γ)}
    (hr : existing r) (hs : existing s)
    (h : EqReg (.arr A U .one) (realize (model N) r) (realize (model N) s) P) :
    Common (.arr A U .one) r s P := by
  intro γ w hw
  have ht := h.1.typ
  have safe := (ht γ w hw _ _ (join_emp w)).1
  obtain ⟨D, a, u, _, ha⟩ := footprint hr γ w safe
  obtain ⟨E, b, v, _, hb⟩ := footprint hs γ w (h.2.1.typ γ w hw _ _ (join_emp w)).1
  have he := (Machine.out_eq_iff.mp (h.2.2 γ w hw _ _ (join_emp w))).2 safe
  have eq := unique hr (whole ha) ((he.1 (Res.mk ∅ (b, v))).mpr ⟨_, _, _, whole hb, rfl⟩)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact ⟨_, _, whole ha, whole hb, post_of_typ ht hw (whole ha)⟩

theorem common_of_valid (hr : existing r) (hs : existing s)
    (h : EqReg L (realize (model N) r) (realize (model N) s) P) : Common L r s P := by
  have hc := common_single (encoded hr) (encoded hs) ((encode_valid L r s P).mpr h)
  intro γ w hw
  have he := hc γ w hw
  rw [encode_den, encode_den] at he
  exact he

theorem derive (hr : existing r) (hs : existing s) (h : Common L r s P) :
    Der (specs N) (effects N) (.eqReg L (realize (model N) r) (realize (model N) s) P) := by
  have both : ∀ γ w, w ∈ P.sat γ →
      Returns L γ ((realize (model N) r).den γ) w ∧ Returns L γ ((realize (model N) s).den γ) w := by
    intro γ w hw
    obtain ⟨a, u, hx, hy, hu⟩ := h γ w hw
    exact ⟨⟨a, u, hx, hu⟩, ⟨a, u, hy, hu⟩⟩
  have dr := (total_of_returns hr (fun γ w hw => (both γ w hw).1)).forgetReg
  have ds := (total_of_returns hs (fun γ w hw => (both γ w hw).2)).forgetReg
  refine .effEq ((encode_iff dr ds).mp (single (encoded hr) (encoded hs) ?_)) (LTyR.set_set _ _ _)
  intro γ w hw
  rw [encode_den, encode_den]
  obtain ⟨a, u, hx, hy, hu⟩ := h γ w hw
  refine ⟨a, u, hx, hy, ?_⟩
  change u ∈ (L.set Fx.one).at γ a
  rwa [LTyR.at_set]

theorem failure_iff : ¬ TypedC2 N ↔
    ∃ (Γ : Ctx sig) (A : sig.Ty) (U : Assn (model N) (A :: Γ)) (P : Assn (model N) Γ)
      (r s : Reg sig Γ (.arr A)),
      heapStraight r ∧ heapStraight s ∧ ¬ existing r ∧
      Der (specs N) (effects N) (.reg .part (.arr A U .one) (realize (model N) r) P Fx.none) ∧
      Der (specs N) (effects N) (.reg .part (.arr A U .one) (realize (model N) s) P Fx.none) ∧
      (∀ γ w, w ∈ P.sat γ →
        (model N).M.out ((realize (model N) r).den γ) w = (model N).M.out ((realize (model N) s).den γ) w) ∧
      ¬ Der (specs N) (effects N) (.eqReg (.arr A U .one) (realize (model N) r) (realize (model N) s) P) := by
  constructor
  · intro hf
    by_contra hn
    refine hf (typedC2_iff_singleExit.mpr ?_)
    intro Γ A U P r s ε δ hr hs dt ds he
    by_contra hne
    have tr := dt.subEffectReg (𝓔 := effects N) (ε' := Fx.none) (Fx.le_none _)
    have ts := ds.subEffectReg (𝓔 := effects N) (ε' := Fx.none) (Fx.le_none _)
    by_cases er : existing r
    · by_cases es : existing s
      · exact hne (derive er es (common_of_valid er es he))
      · exact hn ⟨Γ, A, U, P, s, r, hs, hr, es, ts, tr, fun γ w hw =>
          (he.2.2 γ w hw _ _ (join_emp w)).symm, fun h => hne h.symmReg⟩
    · exact hn ⟨Γ, A, U, P, r, s, hr, hs, er, tr, ts, fun γ w hw => he.2.2 γ w hw _ _ (join_emp w), hne⟩
  · rintro ⟨Γ, A, U, P, r, s, hr, hs, _, tr, ts, eq, hne⟩ h
    refine hne (h (.arr A U .one) P r s _ _ hr hs tr ts ((bare_iff hr hs).mpr ?_))
    have self := (bare_iff hr hr).mp (sound tr.reflReg)
    exact fun γ w hw => ⟨(self γ w hw).1, (self γ w hw).2.1, eq γ w hw⟩

end SSA.TypedCompleteness.Existing.Proofs
