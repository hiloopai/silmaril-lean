module

public import Silmaril.SSA.RecordDerivations.Defs

@[expose] public section
namespace SSA.RecordDerivations.Proofs
open SSA.Std Ref BasePreservation.Escape BaseStructure RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)}

abbrev Holds (L : LTyR (model N) Γ l) (t u : RTm (model N) Γ l (.lab k)) (M : LTyR (model N) Γ k) :=
  Proven (.eqLab L t u M)

abbrev Typed (L : LTyR (model N) Γ l) (t : RTm (model N) Γ l (.lab k)) (M : LTyR (model N) Γ k) :=
  Proven (.lab .part L t (M.set .none))

theorem presuppose (d : Holds L t u M) : Typed L t M ∧ Typed L u M :=
  BasePreservation.Endpoints.label (fun _ _ _ _ h => h) d

theorem derive {R : Rule → Prop} {a : Site.J N} (d : Outer R a) : Proven a := by
  induction d with
  | reg h | lab h | eqReg h => exact h
  | eqLab _ h _ ih =>
    have g := step_mono ih h
    cases g <;> rule_by_tag SSA.Ref.Der <;> assumption

theorem from_on {R : Rule → Prop} {a : Site.J N} (d : On (specs N) (HeapTypicality.effects N) R a) :
    Outer R a := by
  refine induction_step (motive := Outer R) ?_ d
  intro c i hc h
  have g := toDer (stepOn hc (step_mono (fun _ b => b.1) h))
  cases i with
  | reg => exact .reg g
  | lab => exact .lab g
  | eqReg => exact .eqReg g
  | eqLab => exact .eqLab hc h (fun _ b => b.2)

def Includes (M V : LTyR (model N) Γ k) := ∀ γ x, V.at γ x ⊆ M.at γ x

theorem sub (h : Includes M V) : SubD (M.set .one) V := by
  induction M with
  | top => cases V; exact .top
  | arr => cases V; exact .arr (fun δ => h δ.1 δ.2) (Fx.one_le _)
  | prod _ _ a b =>
    cases V
    exact .prod (a (fun γ x => h γ (.inl x))) (b (fun γ x => h γ (.inr x)))

theorem wider (h : Includes K L) (d : Holds L t u M) : Holds K t u M :=
  (d.narrowEqLab (sub h)).effEqLab (LTyR.set_set ..) rfl

theorem left (M V : LTyR (model N) Γ k) : Includes (M.meet V) M :=
  fun γ x => by rw [LTyR.at_meet]; exact Set.subset_union_left

theorem right (M V : LTyR (model N) Γ k) : Includes (M.meet V) V :=
  fun γ x => by rw [LTyR.at_meet]; exact Set.subset_union_right

theorem meet_typed (a : Typed L t M) (b : Typed L t V) : Typed L t (M.meet V) := by
  unfold Typed
  exact BaseRecordEquality.set_none_meet M V ▸ a.meet b

theorem both (d : Holds L t u M) (e : Holds K t u V) :
    Typed (L.meet K) t (M.meet V) ∧ Typed (L.meet K) u (M.meet V) := by
  obtain ⟨a, b⟩ := presuppose (wider (left L K) d)
  obtain ⟨c, f⟩ := presuppose (wider (right L K) e)
  exact ⟨meet_typed a c, meet_typed b f⟩

abbrev Below (M V : LTyR (model N) Γ k) := Includes (close V) M

theorem below (h : Includes V M) : Below M V := by
  intro γ x w a
  rw [close, LTyR.at_star]
  exact ⟨w, SepAlg.emp, h γ x a, trivial, SepAlg.join_emp w⟩

theorem below_trans (a : Below M V) (b : Below V W) : Below M W := by
  intro γ x w hw
  have h := a γ x hw
  rw [close, LTyR.at_star] at h
  obtain ⟨p, f, hp, _, j⟩ := h
  exact upward W γ x p f w (b γ x hp) j

theorem below_meet {U : LTyR (model N) Γ k} (a : Below M V) (b : Below W U) :
    Below (M.meet W) (V.meet U) := by
  intro γ x
  rw [LTyR.at_meet]
  exact Set.union_subset (below_trans a (below (left V U)) γ x)
    (below_trans b (below (right V U)) γ x)

end SSA.RecordDerivations.Proofs
