module

public import Silmaril.Proofs.SSA.EntryExchange.Restore
public import Silmaril.SSA.RecordBasis.Thms
public import Silmaril.SSA.BasePreservation.Endpoints.Thms

/-! Transport arbitrary equations without opening the clients at an argument. -/

public section

namespace SSA.EntryExchange.Proofs

open Ref SSA.Std RecordBasis RecordSaturation BaseRuleRepair BaseRecordEquality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
    {A B Y : sig.Ty} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
    {v w : RTm (model N) Γ l (.lab k)} {t u : RTm (model N) Γ l (.lab (.arr A))}
    {P Q : Assn (model N) (A :: Γ)} {R : Assn (model N) (A :: Y :: Γ)}

local notation "D" => Der (specs N) (HeapTypicality.effects N)
local notation "TE" => TypedEquation (specs N) (HeapTypicality.effects N)

theorem endpoints (d : D (.eqLab L v w M)) : TE L v w M := by
  obtain ⟨a, b⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) d
  exact ⟨a, b, d⟩

theorem known_meet (d : EqAt L t u P) (g : EqAt L t u Q)
    (h : (P.or Q).Entails (known N Γ A)) : EqAt L t u (P.or Q) := by
  apply (meet_core_iff d g).2
  apply d.subEq (.arr ?_ (Fx.le_none _))
  intro δ _ a
  exact (a.1.1.2 (h δ a.1.1.1.1)).elim

theorem known_ex (d : EqAt L.wk t.wk u.wk R) (h : (hidden R).Entails (known N Γ A)) :
    EqAt L t u (hidden R) := by
  refine (ex_of_visible (endpoints d) ?_).equation
  rintro ⟨γ, x⟩ w ⟨y, hw⟩
  refine ⟨w, SepAlg.emp, ⟨y, hw, ?_⟩, trivial, SepAlg.join_emp w⟩
  change Nom.supp (𝔸 := N) x ⊆ Nom.supp (γ, y)
  rw [Nom.supp_prod]
  exact Finset.Subset.trans (h (γ, x) ⟨y, hw⟩) Finset.subset_union_left

variable (e : Exchange N Γ A B)

theorem image_or : e.image (P.or Q) = (e.image P).or (e.image Q) := by
  apply Assn.ext
  intro δ
  ext w
  constructor
  · rintro ⟨x, u, h | h, m⟩
    · exact .inl ⟨x, u, h, m⟩
    · exact .inr ⟨x, u, h, m⟩
  · rintro (⟨x, u, h, m⟩ | ⟨x, u, h, m⟩)
    · exact ⟨x, u, .inl h, m⟩
    · exact ⟨x, u, .inr h, m⟩

theorem image_hidden : e.image (hidden R) = hidden ((e.lift Y).image R) := by
  apply Assn.ext
  rintro ⟨γ, b⟩
  ext w
  constructor
  · rintro ⟨x, u, ⟨y, h⟩, m⟩
    exact ⟨y, x, u, h, (lift_moves e).2 m⟩
  · rintro ⟨y, x, u, h, m⟩
    exact ⟨x, u, ⟨y, h⟩, (lift_moves e).1 m⟩

theorem wrap (d : EqAt L t u P) :
    EqAt L (.slet t (run e.inverse)) (.slet u (run e.inverse)) (e.image P) :=
  .congSletLab d (forget (receive e P)).reflLab

theorem wrap_wk (d : EqAt L.wk t.wk u.wk R) :
    EqAt L.wk (RTm.slet t (run e.inverse)).wk (RTm.slet u (run e.inverse)).wk ((e.lift Y).image R) := by
  change EqAt L.wk (.slet t.wk (run e.inverse).wk) (.slet u.wk (run e.inverse).wk) _
  rw [run_wk]
  exact wrap (e.lift Y) d

theorem cancel (h : e.Enabled P)
    (dt : D (.lab .part L t (.arr A P .none))) (du : D (.lab .part L u (.arr A P .none)))
    (d : EqAt L (.slet t (run e.inverse)) (.slet u (run e.inverse)) (e.image P)) :
    EqAt L t u P := by
  have rd := forget (receive e P)
  exact cancel_encoding dt du (.sletLab .stoup rd) (forget (send e h)) (restore e h)
    (.sletLab dt rd) (.sletLab du rd) d

end SSA.EntryExchange.Proofs
