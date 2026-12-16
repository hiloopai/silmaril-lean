module

public import Silmaril.SSA.AssertionPowerset.Completeness.Defs

public section

namespace Silmaril.SSA.AssertionPowerset.Proofs

open _root_.SSA SSA.SepAlg Silmaril.Relational.UB

universe u
variable {H X Y : Type u}

theorem raw_ret (x : X) (Q : Post H X) : raw (ret x) Q = Q x :=
  Set.ext (fun _ => Catastrophic.wp_pure _)

theorem raw_seq (c : Beh H X) (k : X → Beh H Y) (Q : Post H Y) :
    raw (seq c k) Q = raw c (fun x => raw (k x) Q) :=
  Set.ext (fun _ => Catastrophic.wp_bind ..)

theorem wp_subset_raw [SepAlg H] (c : Beh H X) (Q : Post H X) : wp c Q ⊆ raw c Q := by
  intro h hh
  apply Catastrophic.wp_mono _ (hh emp h (join_emp h))
  rintro ⟨x, a⟩ ⟨v, hv, j⟩
  exact join_func (join_emp v) j ▸ hv

private theorem seq_complete {c : Beh H X} {k : X → Beh H Y} {r : Req H X} {s : X → Req H Y}
    (h : ∀ P, raw c P ⊆ r P) (g : ∀ x Q, raw (k x) Q ⊆ s x Q) (Q : Post H Y) :
    raw (seq c k) Q ⊆ Req.bind r s Q := by
  rw [raw_seq]
  exact (h _).trans (r.mono fun x => g x Q)

private theorem loop_complete {c : X → Beh H (Y ⊕ X)} {r : X → Req H (Y ⊕ X)}
    (h : ∀ x P, raw (c x) P ⊆ r x P) (x : X) (Q : Post H Y) :
    raw (dagger c x) Q ⊆ Req.loop r x Q := by
  let I := fun a => raw (dagger c a) Q
  apply Req.loop_greatest (I := I) _ x
  intro a
  change raw (dagger c a) Q ⊆ r a (Sum.elim Q I)
  rw [dagger_fix, raw_seq]
  apply (h a _).trans
  apply (r a).mono
  rintro (y | z)
  · exact (raw_ret y Q).le
  · rfl

variable [SepAlg H] {S : Sig} {C : Spec H S} {Γ : Ctx S} {L : S.LTy} {P : S.CTy}

theorem raw_subset_need (hc : C.Precise) (t : LTm S Γ L P) (γ : C.Env Γ)
    (x : C.Arg P) (Q : Post H (C.Exit L)) : raw (C.run t γ x) Q ⊆ C.need t γ x Q := by
  induction t with
  | stoup => exact (raw_ret x Q).le
  | fst _ i => exact i γ (.inl x) Q
  | snd _ i => exact i γ (.inr x) Q
  | pair _ _ i j =>
    cases x with
    | inl a => exact i γ a Q
    | inr a => exact j γ a Q
  | top => exact x.elim
  | lam _ i => exact i (γ, x) .unit Q
  | app _ v i => exact i γ (C.interp.interpP v γ) Q
  | let_ v _ i => exact i (γ, C.interp.interpP v γ) .unit Q
  | letpair v _ i => exact i ((γ, (C.interp.interpP v γ).1), (C.interp.interpP v γ).2) .unit Q
  | abort v => exact (C.interp.interpP v γ).elim
  | case v l r il ir =>
    cases x
    unfold Spec.need Spec.run
    rw [Spec.eval_case]
    cases C.interp.interpP v γ with
    | inl a => exact il (γ, a) .unit Q
    | inr b => exact ir (γ, b) .unit Q
  | op f v _ i => exact seq_complete (hc f (C.interp.interpP v γ)) (fun a => i (γ, a) .unit) Q
  | fix _ _ is it =>
    unfold Spec.need Spec.run
    rw [Spec.eval_fix]
    exact seq_complete (loop_complete (it γ) x) (is γ) Q
  | slet _ _ is it =>
    unfold Spec.need Spec.run
    rw [Spec.eval_slet]
    exact seq_complete (it γ x) (is γ) Q

theorem need_eq_wp (v : C.Valid) (h : C.Precise) (t : LTm S Γ L P) (γ : C.Env Γ)
    (x : C.Arg P) (Q : Post H (C.Exit L)) :
    C.need t γ x Q = wp (C.run t γ x) Q := by
  exact le_antisymm (Spec.der_sound v (Spec.need_der (b := false) t γ x Q))
    ((wp_subset_raw _ _).trans (raw_subset_need h t γ x Q))

theorem typing_complete (h : C.Precise) {t : LTm S Γ L P}
    {U : C.Refine Γ P} {Q : C.Refine Γ (.lab L)} (v : C.Correct t U Q) : C.Typed t U Q := by
  intro γ x
  exact Spec.der_iff.mpr ((v γ x).trans ((wp_subset_raw _ _).trans (raw_subset_need h t γ x (Q γ))))

theorem relative_complete (h : C.Precise) (v : C.Valid) {G : C.Schemas} (g : C.Models G)
    {t s : LTm S Γ L P} {U : C.Refine Γ P} {Q : C.Refine Γ (.lab L)} :
    C.Proves G true t s U Q ↔ C.Equivalent t s U Q :=
  ⟨Spec.proves_sound v g, (Spec.complete_iff_typing v g).mpr (fun _ => typing_complete h) t s⟩

end Silmaril.SSA.AssertionPowerset.Proofs
