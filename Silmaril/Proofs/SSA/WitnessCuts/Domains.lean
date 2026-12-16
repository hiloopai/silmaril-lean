module

public import Silmaril.SSA.WitnessCuts.Defs

@[expose] public noncomputable section
namespace SSA.WitnessCuts.Proofs
open Ref SSA.Std BaseStructure BasePreservation.Escape RecordDerivations RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u v : RTm (model N) Γ l (.lab k)} {p q : Spine}

abbrev anyExit (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) (l : sig.LTy) := exits (model N) Γ l

abbrev Types (L : LTyR (model N) Γ l) (t : RTm (model N) Γ l (.lab k)) (M : LTyR (model N) Γ k) :=
  Proven (.lab .part L t (M.set .none))

def Inc (M V : LTyR (model N) Γ k) := ∀ γ x, M.at γ x ⊆ V.at γ x

theorem Inc.id (M : LTyR (model N) Γ k) : Inc M M := fun _ _ => le_rfl

theorem Inc.comp (a : Inc M V) (b : Inc V W) : Inc M W := fun γ x => (a γ x).trans (b γ x)

theorem Inc.closed (a : Inc M V) : Inc (close M) (close V) := by
  intro γ x
  simp only [close, LTyR.at_star]
  rintro w ⟨h, f, hw, hf, j⟩
  exact ⟨h, f, a γ x hw, hf, j⟩

theorem into (M : LTyR (model N) Γ k) : Inc M (close M) := by
  intro γ x w hw
  rw [close, LTyR.at_star]
  exact ⟨w, SepAlg.emp, hw, trivial, SepAlg.join_emp _⟩

theorem framed (M : LTyR (model N) Γ k) (F : Assn (model N) Γ) : Inc (close (M.star F)) (close M) := by
  intro γ x w hw
  rw [close, LTyR.at_star, LTyR.at_star] at hw
  obtain ⟨a, b, ⟨h, f, hp, _, j⟩, _, i⟩ := hw
  exact upward M γ x a b w (upward M γ x h f a (into M γ x hp) j) i

theorem Inc.sub (h : Inc M V) : SubD (V.set .one) M := by
  induction V with
  | top => cases M; exact .top
  | arr => cases M; exact .arr (fun γ => h γ.1 γ.2) (Fx.one_le _)
  | prod _ _ a b =>
    cases M
    exact .prod (a (fun γ x => h γ (.inl x))) (b (fun γ x => h γ (.inr x)))

theorem permit (L : LTyR (model N) Γ l) : SubD (anyExit N Γ l) L := by
  induction L with
  | top => exact .top
  | arr => exact .arr (fun _ _ _ => trivial) (Fx.one_le _)
  | prod _ _ a b => exact .prod a b

/-- Intersect the *sets of inputs*, unlike the contravariant record meet. -/
def cap : {k : sig.LTy} → LTyR (model N) Γ k → LTyR (model N) Γ k → LTyR (model N) Γ k
  | _, .top, .top => .top
  | _, .arr A P _, .arr _ Q _ => .arr A (P.and Q) .none
  | _, .prod A B, .prod C D => .prod (cap A C) (cap B D)

theorem cap_at (M V : LTyR (model N) Γ k) (γ : (model N).env Γ) (x : (model N).lab k) :
    (cap M V).at γ x = M.at γ x ∩ V.at γ x := by
  induction M with
  | top => exact x.elim
  | arr => cases V; rfl
  | prod _ _ a b => cases V; cases x <;> first | exact a _ _ | exact b _ _

theorem left (M V : LTyR (model N) Γ k) : Inc (cap M V) M :=
  fun γ x => by rw [cap_at]; exact Set.inter_subset_left

theorem right (M V : LTyR (model N) Γ k) : Inc (cap M V) V :=
  fun γ x => by rw [cap_at]; exact Set.inter_subset_right

theorem Inc.both {Z : LTyR (model N) Γ k} (a : Inc M V) (b : Inc W Z) : Inc (cap M W) (cap V Z) := by
  intro γ x
  rw [cap_at, cap_at]
  exact Set.inter_subset_inter (a γ x) (b γ x)

/-- Keep the agreement and the needs of both receivers. Intermediate
programs need not themselves be retypable at the intersection. -/
structure Demand (L : LTyR (model N) Γ l) (t u : RTm (model N) Γ l (.lab k)) (M : LTyR (model N) Γ k) : Prop where
  agree : AgreeLab t u M
  first : Fits L t M
  last : Fits L u M

theorem demand (e : Proven (.eqLab L t u M)) : Demand (close L) t u (close M) := by
  have d := Der.sound equivariant noInvent Heap.w1 w2 specs_valid (fun _ _ _ _ a => a.elim) (e.frameEqLab .top)
  exact ⟨d.2.2, .of_typ (validLab_none_iff.mp d.1), .of_typ (validLab_none_iff.mp d.2.1)⟩

theorem Demand.flip (d : Demand L t u M) : Demand L u t M :=
  ⟨fun γ x => (d.agree γ x).symm, d.last, d.first⟩

theorem Demand.restrict (d : Demand L t u V) (i : Inc M V) : Demand L t u M :=
  ⟨fun γ x w h => d.agree γ x w (i γ x h), fun γ x w h => d.first γ x w (i γ x h),
    fun γ x w h => d.last γ x w (i γ x h)⟩

private theorem together (d : Fits L t M) (e : Fits K t M) : Fits (cap L K) t M := by
  intro γ x w h
  refine ⟨(d γ x w h).1, fun y f r => ?_⟩
  rw [cap_at]
  exact ⟨(d γ x w h).2 y f r, (e γ x w h).2 y f r⟩

theorem Demand.cut (a : Demand L t u M) (b : Demand K u v V) :
    Demand (cap L K) t v (cap M V) := by
  have d := a.restrict (left M V)
  have e := b.restrict (right M V)
  exact ⟨fun γ x w h f g j => (d.agree γ x w h f g j).trans (e.agree γ x w h f g j),
    together d.first (e.first.transfer d.flip.agree), together (d.last.transfer e.agree) e.last⟩

end SSA.WitnessCuts.Proofs
