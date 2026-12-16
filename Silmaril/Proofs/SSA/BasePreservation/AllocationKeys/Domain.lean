module

public import Silmaril.SSA.BasePreservation.AllocationKeys.Defs

/-! Restrict heaps without restricting stored values or arguments. The
restriction distributes over separating conjunction and commutes with
all binders (including hidden loop variants). -/

@[expose] public section
namespace SSA.BasePreservation.AllocationKeys.Proofs
open Ref Nom SSA.Std Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy} {A : sig.Ty}

structure Keys (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) where
  names : (model N).env Γ → Finset N
  sub : ∀ γ, names γ ⊆ supp γ
  perm : ∀ (π : FinPerm N) γ x, x ∈ names (π • γ) ↔ π⁻¹ x ∈ names γ

def grade (reading : Bool) : Fx := ⟨reading = true, reading = true, True⟩

namespace Keys
variable (g : Keys N Γ) (b : Bool)

def empty : Keys N Γ := ⟨fun _ => ∅, fun _ => Finset.empty_subset _, by simp⟩

noncomputable def extra (σ : Subst Γ Δ) : Keys N Δ where
  names := AddressTest.extra σ
  sub _ := Finset.sdiff_subset
  perm _ _ _ := by simp only [AddressTest.extra, Model.substEnv_smul, Finset.mem_sdiff, mem_supp_smul]

def wk : Keys N (A :: Γ) where
  names δ := g.names δ.1
  sub δ := (g.sub _).trans (by rw [show supp (𝔸 := N) δ = _ from supp_cons δ.1 δ.2]; exact Finset.subset_union_left)
  perm π δ x := g.perm π δ.1 x

def free : Assn (model N) Γ where
  sat γ := {w | Disjoint w.dom (g.names γ)}
  smul_mem π γ _ h := Finset.disjoint_left.mpr fun _ k j =>
    Finset.disjoint_left.mp h (FinPerm.mem_map.mp k) ((g.perm π γ _).mp j)

noncomputable def cut (P : Assn (model N) Γ) := P.and g.free

noncomputable def lab (L : LTyR (model N) Γ l) := (L.and g.free).set (grade b)

omit [Infinite N] in
theorem split {p q w : Heap N} (D : Finset N) (h : Join p q w) :
    Disjoint w.dom D ↔ Disjoint p.dom D ∧ Disjoint q.dom D := by
  rw [Heap.join_dom h, Finset.disjoint_union_left]

theorem mono {X Y : LTyR (model N) Γ l} (h : SubD X Y) : SubD (g.lab b X) (g.lab b Y) := by
  induction h with
  | top => exact .top
  | arr h _ => exact .arr (fun _ _ k => ⟨h _ k.1, k.2⟩) (Fx.le_refl _)
  | prod _ _ x y => exact .prod x y

variable (L M : LTyR (model N) Γ l) (X : LTyR (model N) (A :: Γ) l) (P F : Assn (model N) Γ)

theorem under : g.wk.lab b (L.wk (A := A)) = (g.lab b L).wk := by
  induction L with
  | top | arr => rfl
  | prod _ _ a c => exact congrArg₂ LTyR.prod a c

theorem ex : SubD (g.wk.lab b X).ex (g.lab b X.ex) := by
  induction X with
  | top => exact .top
  | prod _ _ a c => exact .prod a c
  | arr => exact .arr (fun _ _ ⟨⟨v, h⟩, k⟩ => ⟨v, h, k⟩) (Fx.le_refl _)

theorem lower (ρ : (model N).ty A → (model N).ty A → Prop)
    (he : ∀ (π : FinPerm N) x y, ρ x y → ρ (π • x) (π • y)) :
    SubD ((g.wk.lab b X).lower ρ he) (g.wk.lab b (X.lower ρ he)) := by
  induction X with
  | top => exact .top
  | prod _ _ a c => exact .prod a c
  | arr => exact .arr (fun _ _ ⟨⟨v, e, h⟩, k⟩ => ⟨v, e, h, k⟩) (Fx.le_refl _)

theorem seq (φ : Fx) : g.lab b (L.seq φ) = g.lab b L := by
  induction L <;> simp_all [lab, LTyR.seq, LTyR.and, LTyR.set]

theorem set (φ : Fx) : g.lab b (L.set φ) = g.lab b L := by
  induction L <;> simp_all [lab, LTyR.set, LTyR.and]

theorem either : g.cut (P.or F) = (g.cut P).or (g.cut F) :=
  Assn.ext fun _ => Set.ext fun _ => or_and_right

theorem meet : g.lab b (L.meet M) = (g.lab b L).meet (g.lab b M) := by
  induction L <;> cases M
  case top.top => rfl
  case prod.prod => simp_all [lab, LTyR.meet, LTyR.set, LTyR.and]
  case arr.arr =>
    exact congrArg₂ (LTyR.arr _) (g.wk.either _ _)
      (show grade b = (grade b).both (grade b) by simp [grade, Fx.both])

theorem star : g.cut (P.star F) = (g.cut P).star (g.cut F) := by
  refine Assn.ext fun _ => Set.ext fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨p, q, hp, hq, j⟩, h⟩
    obtain ⟨s, t⟩ := (split _ j).mp h
    exact ⟨p, q, ⟨hp, s⟩, ⟨hq, t⟩, j⟩
  · rintro ⟨p, q, ⟨hp, s⟩, ⟨hq, t⟩, j⟩
    exact ⟨⟨p, q, hp, hq, j⟩, (split _ j).mpr ⟨s, t⟩⟩

theorem frame : g.lab b (L.star F) = (g.lab b L).star (g.cut F) := by
  induction L with
  | top => rfl
  | prod _ _ a c => exact congrArg₂ LTyR.prod a c
  | arr A P _ => exact congrArg (fun Q => LTyR.arr A Q (grade b)) (g.wk.star P F.wk)

end Keys
end SSA.BasePreservation.AllocationKeys.Proofs
