module

public import Silmaril.SSA.BasePreservation.AddressTest.Defs

/-! A restriction commutes with read-only invariance and can be copied to both threads. -/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.AddressTest.Proofs

open Ref Nom SSA.Std SepAlg BaseStructure Escape
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty} {l : sig.LTy}
  {σ : Subst Γ Δ} {U : Assn (model N) Δ} {k : ℕ}

theorem lift (h : Within k σ U) : Within k (σ.lift (A := A)) U.wk := by
  refine ⟨fun δ => h.1 δ.1, ?_⟩
  rintro ⟨δ, x⟩ hw
  refine le_trans (Finset.card_le_card ?_) (h.2 δ hw)
  intro a ha
  unfold extra at ha ⊢
  rw [Model.substEnv_lift] at ha
  simp only [supp_prod, Finset.mem_sdiff, Finset.mem_union] at ha ⊢
  exact ⟨ha.1.resolve_right (fun e => ha.2 (.inr e)), fun e => ha.2 (.inl e)⟩

theorem mem (h : U.Entails .emp) (P : Assn (model N) Δ) (δ : (model N).env Δ) (w : Heap N) :
    w ∈ (P.star U).sat δ ↔ w ∈ P.sat δ ∧ emp ∈ U.sat δ := by
  constructor
  · rintro ⟨p, q, hp, hq, j⟩
    obtain rfl : q = emp := h δ hq
    exact ⟨(join_func (join_emp p) j) ▸ hp, hq⟩
  · exact fun ⟨hp, hq⟩ => ⟨w, emp, hp, hq, join_emp w⟩

theorem remove (h : U.Entails .emp) (L : LTyR (model N) Δ l) : SubD L (L.star U) := by
  induction L with
  | top => exact .top
  | arr A P φ => exact .arr (fun δ w hw => ((mem (U := U.wk) (fun δ => h δ.1) P δ w).mp hw).1) (Fx.le_refl _)
  | prod _ _ ih ih' => exact .prod ih ih'

theorem push (h : U.Entails .emp) (P Q : Assn (model N) Δ) :
    (P.and Q).star U = (P.star U).and Q := by
  apply Assn.ext
  intro δ
  apply Set.ext
  intro w
  change _ ↔ w ∈ (P.star U).sat δ ∧ _
  rw [mem h, mem h]
  exact and_right_comm

theorem swap (L : LTyR (model N) Δ l) (F U : Assn (model N) Δ) :
    (L.star F).star U = (L.star U).star F := by
  rw [LTyR.star_assoc, LTyR.star_assoc, star_comm F U]

theorem pushLabel (h : U.Entails .emp) (L : LTyR (model N) Δ l) (F : Assn (model N) Δ) :
    (L.and F).star U = (L.star U).and F := by
  induction L with
  | top => rfl
  | prod _ _ ih ih' => exact congrArg₂ LTyR.prod ih ih'
  | arr A P φ =>
    exact congrArg (fun R => LTyR.arr A R φ) (push (U := U.wk) (fun δ => h δ.1) P F.wk)

theorem both (h : U.Entails .emp) (P Q : Assn (model N) Δ) :
    (P.star Q).star U = (P.star U).star (Q.star U) := by
  have e : U.star U = U := by
    apply Assn.ext
    intro δ
    apply Set.ext
    intro w
    rw [mem h]
    exact ⟨And.left, fun a => ⟨a, (show w = emp from h δ a) ▸ a⟩⟩
  rw [star_assoc, star_assoc, star_left_comm U, e]

def Works (k : ℕ) (j : Site.J N) : Prop :=
  ∀ {Δ} (σ : Subst (ctx j) Δ) (U : Assn (model N) Δ), Within k σ U → Proven (restrict j σ U)

def Comparisons (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) : Prop :=
  ∀ s : Site N, Works k s.produce → Works k s.left → Works k s.right → Works k s.equation

end SSA.BasePreservation.AddressTest.Proofs
