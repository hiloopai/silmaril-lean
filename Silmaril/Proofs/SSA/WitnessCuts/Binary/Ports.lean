module

public import Silmaril.Proofs.SSA.WitnessCuts.Domains
public import Silmaril.SSA.WitnessCuts.Thms

/-! Input domains and partial typings for the binary record equation in
Neel Krishnaswami’s refined SSA. New Silmaril proofs. -/

@[expose] public noncomputable section
namespace SSA.WitnessCuts.Proofs
open Ref SSA.Std BaseStructure BasePreservation.Escape RecordDerivations RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)}

theorem Inc.set (h : Inc M V) (φ : Fx) : SubD (V.set φ) (M.set φ) := by
  induction M with
  | top => cases V; exact .top
  | arr => cases V; exact .arr (fun γ => h γ.1 γ.2) (Fx.le_refl _)
  | prod _ _ a b =>
    cases V
    exact .prod (a (fun γ x => h γ (.inl x))) (b (fun γ x => h γ (.inr x)))

theorem Inc.prod (h : Inc L K) (g : Inc M V) : Inc (.prod L M) (.prod K V) :=
  fun γ x => by cases x <;> first | exact h γ _ | exact g γ _

theorem Inc.union {Z : LTyR (model N) Γ k} (a : Inc M V) (b : Inc W Z) : Inc (M.meet W) (V.meet Z) :=
  fun γ x => by rw [LTyR.at_meet, LTyR.at_meet]; exact Set.union_subset_union (a γ x) (b γ x)

theorem Inc.cap (a : Inc M V) (b : Inc M W) : Inc M (cap V W) :=
  fun γ x => by rw [cap_at]; exact Set.subset_inter (a γ x) (b γ x)

theorem bound_left (M V : LTyR (model N) Γ k) : Inc M (M.meet V) :=
  fun γ x => by rw [LTyR.at_meet]; exact Set.subset_union_left

theorem bound_right (M V : LTyR (model N) Γ k) : Inc V (M.meet V) :=
  fun γ x => by rw [LTyR.at_meet]; exact Set.subset_union_right

theorem limit_eq (d : Proven (.eqLab L t u M)) (h : Inc V M) : Proven (.eqLab L t u V) :=
  (d.effEqLab rfl (LTyR.set_set ..).symm).subEq h.sub

abbrev Checks (L : LTyR (model N) Γ l) (t : RTm (model N) Γ l (.lab k)) (M : LTyR (model N) Γ k) :=
  Types (L.set .none) t M

theorem Checks.of_der {m : Mode} (d : Proven (.lab m L t M)) : Checks L t M := by
  simpa only [Checks, Types, Proven, Standard.seq_none] using (toMode_lab d (.part _)).thenLab .none

theorem Checks.of_types (d : Types L t M) : Checks L t M := by
  simpa only [Checks, Types, LTyR.set_set] using of_der d

private theorem drop_grade (X : LTyR (model N) Γ l) : SubD X (X.set .none) := by
  induction X with
  | top => exact .top
  | arr => exact .arr (fun _ _ h => h) (Fx.le_none _)
  | prod _ _ a b => exact .prod a b

theorem Checks.at_exit (d : Checks L t M) : Types L t M :=
  d.narrowLab (drop_grade L)


theorem Checks.output (d : Checks L t M) (h : Inc L K) : Checks K t M :=
  d.narrowLab (h.set .none)

theorem Checks.input (d : Checks L t M) (h : Inc V M) : Checks L t V :=
  d.subLab (h.set .none)

theorem Checks.union (a : Checks L t M) (b : Checks L t V) : Checks L t (M.meet V) :=
  by simpa only [Checks, Types, Proven, BaseRecordEquality.set_none_meet] using Der.meet a b

theorem Checks.combine (a : Checks L t M) (b : Checks K t V) : Checks (L.meet K) t (M.meet V) :=
  (a.output (bound_left L K)).union (b.output (bound_right L K))

theorem Checks.allow (a : Checks L t M) : Checks (anyExit N Γ l) t M :=
  a.output (permit L).sound.1

theorem Checks.fits (a : Checks L t M) : Fits L t M :=
  .of_typ (validLab_none_iff.mp (Der.sound equivariant noInvent Heap.w1 w2 specs_valid
    (fun _ _ _ _ d => d.elim) a.at_exit))

theorem together_fits (a : Fits L t M) (b : Fits K t V) : Fits (cap L K) t (cap M V) :=
  ((Demand.mk (fun _ _ _ _ _ _ _ => rfl) a a).cut ⟨fun _ _ _ _ _ _ _ => rfl, b, b⟩).first

theorem Demand.union (a : Demand L t u M) (b : Demand K t u V) :
    Demand (L.meet K) t u (M.meet V) := by
  have f {v : RTm (model N) Γ l (.lab k)} (d : Fits L v M) (e : Fits K v V) :
      Fits (L.meet K) v (M.meet V) := by
    intro γ x w h
    rw [LTyR.at_meet] at h
    rcases h with h | h
    · exact ⟨(d γ x w h).1, fun y f r => bound_left L K γ y ((d γ x w h).2 y f r)⟩
    · exact ⟨(e γ x w h).1, fun y f r => bound_right L K γ y ((e γ x w h).2 y f r)⟩
  refine ⟨?_, f a.first b.first, f a.last b.last⟩
  intro γ x w h
  rw [LTyR.at_meet] at h
  exact h.elim (a.agree γ x w) (b.agree γ x w)

end SSA.WitnessCuts.Proofs
