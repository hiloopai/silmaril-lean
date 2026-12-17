module

public import Silmaril.Proofs.SSA.RecordEntailment.Grade.Exits
public import Silmaril.SSA.BasePreservation.Endpoints.Thms

/-! Intersect the test with each domain, retaining the test grade.
Only *typings* need to be combined or existentially hidden. -/

public section

namespace SSA.RecordEntailment.Grade.Proofs

open SSA.Std BaseStructure BasePreservation.Escape RecordSaturation Ref

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {X : Site.J N → Prop} {L K J : LTyR (model N) Γ l} {M U V : LTyR (model N) Γ k}
  {t u : RTm (model N) Γ l (.lab k)} {m : Mode}

private noncomputable def slice : {k : sig.LTy} → LTyR (model N) Γ k → LTyR (model N) Γ k → LTyR (model N) Γ k
  | _, .top, .top => .top
  | _, .prod M U, .prod R S => .prod (slice M R) (slice U S)
  | _, .arr A P φ, .arr _ Q _ => .arr A (P.and Q) φ

private theorem restrict (M U : LTyR (model N) Γ k) :
    SubD M (slice M U) ∧ SubD U ((slice M U).set .none) ∧ SubD (M.set .none) ((slice M U).set .none) := by
  induction M with
  | top => cases U; exact ⟨.top, .top, .top⟩
  | arr =>
    cases U
    exact ⟨.arr (fun _ _ p => p.1) (Fx.le_refl _), .arr (fun _ _ p => p.2) (Fx.le_none _),
      .arr (fun _ _ p => p.1) (Fx.le_refl _)⟩
  | prod _ _ a b =>
    cases U with
    | prod R S =>
      obtain ⟨x, y, z⟩ := a R
      obtain ⟨i, j, k⟩ := b S
      exact ⟨.prod x i, .prod y j, .prod z k⟩

private theorem forget (M : LTyR (model N) Γ k) : SubD M (M.set .none) := by
  induction M with
  | top => exact .top
  | arr => exact .arr (fun _ _ p => p) (Fx.le_none _)
  | prod _ _ a b => exact .prod a b

private theorem transfer (h : Closed X) (dt : X (.lab .part L t (M.set .none)))
    (du : X (.lab .part L u M)) (e : X (.eqLab K t u U)) : X (.lab .part L t (slice M U)) := by
  obtain ⟨left, right, erase⟩ := restrict M U
  have a := h (.subLab dt erase)
  have b := h (.subLab du left)
  have eq : X (.eqLab K t u (slice M U)) := h (.effEqLab (h (.subEq e right)) rfl (LTyR.set_set ..))
  exact h (.eqEffectLab a (LTyR.set_set ..) (change_exits h a (h (.subLab b (forget _))) eq) b)

private theorem recombine (M U V : LTyR (model N) Γ k)
    (inc : ∀ γ x, M.at γ x ⊆ U.at γ x ∪ V.at γ x) : SubD ((slice M U).meet (slice M V)) M := by
  induction M with
  | top => cases U; cases V; exact .top
  | arr =>
    cases U; cases V
    apply SubD.arr _ (Fx.le_both (Fx.le_refl _) (Fx.le_refl _))
    rintro ⟨γ, x⟩ w p
    rcases inc γ x p with q | q
    · exact .inl ⟨p, q⟩
    · exact .inr ⟨p, q⟩
  | prod _ _ a b =>
    cases U; cases V
    exact .prod (a _ _ (fun γ x => inc γ (.inl x))) (b _ _ (fun γ x => inc γ (.inr x)))

private theorem partialTy (h : Closed X) (dt : X (.lab m L t M)) : X (.lab .part L t M) := by
  cases m with
  | part => exact dt
  | tot => exact h (.forgetLab dt)

theorem meet_grades (h : Closed X) (d : X (.eqLab K t u U)) (e : X (.eqLab J t u V))
    (inc : ∀ γ x, M.at γ x ⊆ (close U).at γ x ∪ (close V).at γ x)
    (dt : X (.lab m L t (M.set .none))) (du : X (.lab .part L u M)) : X (.lab m L t M) := by
  have t₀ := partialTy h dt
  have a := transfer h t₀ du (h (.frameEqLab d .top))
  have b := transfer h t₀ du (h (.frameEqLab e .top))
  have test := h (.subLab (h (.meet a b)) (recombine M _ _ inc))
  exact h (.eqEffectLab dt (LTyR.set_set ..) (h (.reflLab test)) test)

-- No additional typing of the receiver is needed on a subdomain of the
-- original union. Its partial typing follows from both syntactic equations.
theorem meet_partial (h : Closed X) (d : Proven (.eqLab L t u U)) (e : Proven (.eqLab L t u V))
    (inc : ∀ γ x, M.at γ x ⊆ U.at γ x ∪ V.at γ x) (b : X (.lab .part L u M)) : X (.lab .part L t M) := by
  have prep {R : LTyR (model N) Γ k} (f : Proven (.eqLab L t u R)) :
      X (.lab .part L t (slice M R)) := by
    obtain ⟨left, right, _⟩ := restrict M R
    have eq : Proven (.eqLab L t u (slice M R)) := (f.subEq right).effEqLab rfl (LTyR.set_set ..)
    have a := (BasePreservation.Endpoints.label (fun _ _ _ _ bad => bad) eq).1
    exact h (.eqEffectLab (sound h a) (LTyR.set_set ..) (sound h eq) (h (.subLab b left)))
  exact h (.subLab (h (.meet (prep d) (prep e))) (recombine M U V inc))

variable {Y : sig.Ty} {R : LTyR (model N) (Y :: Γ) k} {D : LTyR (model N) (Y :: Γ) l}

private theorem hide (M : LTyR (model N) Γ k) (R : LTyR (model N) (Y :: Γ) k)
    (inc : ∀ γ x, M.at γ x ⊆ R.ex.at γ x) : SubD (slice M.wk R).ex M := by
  induction M with
  | top => cases R; exact .top
  | arr =>
    cases R
    apply SubD.arr _ (Fx.le_refl _)
    rintro ⟨γ, x⟩ w p
    obtain ⟨a, q⟩ := inc γ x p
    exact ⟨a, p, q⟩
  | prod _ _ a b =>
    cases R
    exact .prod (a _ (fun γ x => inc γ (.inl x))) (b _ (fun γ x => inc γ (.inr x)))

theorem ex_grades (h : Closed X) (d : X (.eqLab D t.wk u.wk R))
    (inc : ∀ γ x, M.at γ x ⊆ (close R).ex.at γ x)
    (dt : X (.lab m L t (M.set .none)))
    (a : X (.lab .part L.wk t.wk ((M.wk (A := Y)).set .none)))
    (b : X (.lab .part L.wk u.wk (M.wk (A := Y)))) : X (.lab m L t M) := by
  have c := transfer h a b (h (.frameEqLab d .top))
  have test := h (.subLab (h (.exLab c)) (hide M _ inc))
  exact h (.eqEffectLab dt (LTyR.set_set ..) (h (.reflLab test)) test)

private theorem set_eq (M : LTyR (model N) Γ k) : (M.set .none).wk (A := Y) = M.wk.set .none := by
  induction M with
  | top | arr => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b

theorem ex_nameFree (free : ∀ a : (model N).ty Y, Nom.supp (𝔸 := N) a = ∅)
    (d : Proven (.eqLab D t.wk u.wk R)) (inc : ∀ γ x, M.at γ x ⊆ (close R).ex.at γ x)
    (dt : Proven (.lab m L t (M.set .none))) (du : Proven (.lab .part L u M)) : Proven (.lab m L t M) := by
  have a := weaken_nameFree (heapSubst N) (partialTy proven_closed dt) Y free
  have b := weaken_nameFree (heapSubst N) du Y free
  rw [wk, set_eq] at a
  exact ex_grades proven_closed d inc dt a b

end SSA.RecordEntailment.Grade.Proofs
