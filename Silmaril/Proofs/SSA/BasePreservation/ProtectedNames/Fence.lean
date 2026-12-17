module

public import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.Code

/-! Restrict arguments and footprints in an existing context. Unlike an
induction on the original producer, the proof may mention the extra names.
An unused existential or variant binder is skipped, not renamed. -/

@[expose] public section

namespace SSA.BasePreservation.ProtectedNames.Proofs
open Ref Nom SSA.Std SepAlg Escape
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy} {A : sig.Ty}

structure Fence (G : Guard N) (Γ : Ctx sig) where
  names : (model N).env Γ → Finset N
  allow : (model N).env Γ → Prop
  sub : ∀ γ, names γ ⊆ supp γ
  perm : ∀ (π : FinPerm N) γ x, x ∈ names (π • γ) ↔ π⁻¹ x ∈ names γ
  closed : ∀ (π : FinPerm N) γ, allow γ → allow (π • γ)

def grade (nb : Bool) : Fx := ⟨False, False, nb = true⟩

namespace Fence
variable {G : Guard N} (g : Fence G Γ) (nb : Bool)

noncomputable def extra (G : Guard N) (σ : Subst Γ Δ) : Fence G Δ where
  names := AddressTest.extra σ
  allow _ := True
  sub _ := Finset.sdiff_subset
  perm _ _ _ := by simp only [AddressTest.extra, Model.substEnv_smul, Finset.mem_sdiff, mem_supp_smul]
  closed _ _ _ := trivial

theorem safe_perm {X : Type} [Nominal N X] {x : X} {γ : (model N).env Γ}
    (π : FinPerm N) (h : Safe (g.names γ) x) : Safe (g.names (π • γ)) (π • x) :=
  Finset.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp h (mem_supp_smul.mp hx) ((g.perm _ _ _).mp hy)

def skip : Fence G (A :: Γ) where
  names δ := g.names δ.1
  allow δ := g.allow δ.1
  sub δ := (g.sub _).trans (by rw [show supp (𝔸 := N) δ = _ from supp_cons δ.1 δ.2]; exact Finset.subset_union_left)
  perm π δ x := g.perm π δ.1 x
  closed π δ h := g.closed π δ.1 h

def lift : Fence G (A :: Γ) :=
  { g.skip with
    allow := fun δ => g.allow δ.1 ∧ Safe (g.names δ.1) δ.2
    closed := fun π _ h => ⟨g.closed π _ h.1, g.safe_perm π h.2⟩ }

/-- Keep just the fact that the inhale can offer this witness. Its
continuation can ignore any protected names in the witness. -/
def offered (P : Assn (model N) (A :: Γ)) : Fence G (A :: Γ) :=
  { g.skip with
    allow := fun δ => g.allow δ.1 ∧ (P.sat δ).Nonempty
    closed := fun π δ ⟨h, w, hw⟩ => ⟨g.closed π _ h, π • w, P.smul_mem π δ w hw⟩ }

def Good {i : sig.CTy} (t : RTm (model N) Γ l i) :=
  ∀ γ, g.allow γ → SafeAt G nb (g.names γ) t γ

theorem good_wk {i : sig.CTy} {t : RTm (model N) Γ l i} (h : g.Good nb t) :
    (g.skip (A := A)).Good nb t.wk := by
  rintro ⟨γ, a⟩ he
  rw [BaseStructure.wk_eq_subst, safe_subst, Model.substEnv_ofRen, Model.renEnv_wk]
  exact h γ he

def cut (P : Assn (model N) Γ) : Assn (model N) Γ where
  sat γ := {w | w ∈ P.sat γ ∧ g.allow γ ∧ G.heap (g.names γ) w}
  smul_mem π γ w h := by
    have e : g.names (π • γ) = (g.names γ).map π.toEmbedding :=
      Finset.ext fun x => (g.perm π γ x).trans FinPerm.mem_map.symm
    exact ⟨P.smul_mem π γ w h.1, g.closed π γ h.2.1, e.symm ▸ G.smul π h.2.2⟩

def lab : {k : sig.LTy} → LTyR (model N) Γ k → LTyR (model N) Γ k
  | _, .top => .top
  | _, .prod X Y => .prod (lab X) (lab Y)
  | _, .arr B P _ => .arr B (g.lift.cut P) (grade nb)

theorem mono {X Y : LTyR (model N) Γ l} (h : SubD X Y) : SubD (g.lab nb X) (g.lab nb Y) := by
  induction h with
  | top => exact .top
  | arr h _ => exact .arr (fun _ _ k => ⟨h _ k.1, k.2⟩) (Fx.le_refl _)
  | prod _ _ x y => exact .prod x y

variable (L M : LTyR (model N) Γ l) (X : LTyR (model N) (A :: Γ) l) (P F : Assn (model N) Γ)

theorem under : SubD ((g.lab nb L).wk (A := A)) (g.lift.lab nb L.wk) := by
  induction L with
  | top => exact .top
  | prod _ _ a b => exact .prod a b
  | arr => exact .arr (fun _ _ h => ⟨h.1, ⟨h.2.1.1.1, h.2.1.2⟩, h.2.2⟩) (Fx.le_refl _)

theorem enter (H : Assn (model N) (A :: Γ)) : SubD ((g.lab nb L).wk (A := A)) ((g.offered H).lab nb L.wk) := by
  induction L with
  | top => exact .top
  | prod _ _ a b => exact .prod a b
  | arr => exact .arr (fun _ _ h => ⟨h.1, ⟨h.2.1.1.1, h.2.1.2⟩, h.2.2⟩) (Fx.le_refl _)

theorem unused : g.skip.lab nb (L.wk (A := A)) = (g.lab nb L).wk := by
  induction L with
  | top | arr => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b

theorem ex : SubD (g.skip.lab nb X).ex (g.lab nb X.ex) := by
  induction X with
  | top => exact .top
  | prod _ _ a b => exact .prod a b
  | arr =>
    refine .arr ?_ (Fx.le_refl _)
    rintro _ _ ⟨⟨v, hv⟩, h⟩
    exact ⟨v, hv, h⟩

theorem lower (ρ : (model N).ty A → (model N).ty A → Prop)
    (he : ∀ (π : FinPerm N) a b, ρ a b → ρ (π • a) (π • b)) :
    SubD ((g.skip.lab nb X).lower ρ he) (g.skip.lab nb (X.lower ρ he)) := by
  induction X with
  | top => exact .top
  | prod _ _ a b => exact .prod a b
  | arr =>
    refine .arr ?_ (Fx.le_refl _)
    rintro _ _ ⟨⟨v, e, hv⟩, h⟩
    exact ⟨v, e, hv, h⟩

theorem seq (φ : Fx) : g.lab nb (L.seq φ) = g.lab nb L := by
  induction L <;> simp_all [lab, LTyR.seq]

theorem set (φ : Fx) : g.lab nb (L.set φ) = g.lab nb L := by
  induction L <;> simp_all [lab, LTyR.set]

theorem either : g.cut (P.or F) = (g.cut P).or (g.cut F) :=
  Assn.ext fun _ => Set.ext fun _ => or_and_right

theorem meet : g.lab nb (L.meet M) = (g.lab nb L).meet (g.lab nb M) := by
  induction L <;> cases M <;> simp_all [lab, LTyR.meet, grade, Fx.both, either]

theorem star : g.cut (P.star F) = (g.cut P).star (g.cut F) := by
  refine Assn.ext fun γ => Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨⟨p, q, hp, hq, j⟩, e, hs⟩
    obtain ⟨a, b⟩ := (G.join _ j).mp hs
    exact ⟨p, q, ⟨hp, e, a⟩, ⟨hq, e, b⟩, j⟩
  · rintro ⟨p, q, ⟨hp, e, a⟩, ⟨hq, _, b⟩, j⟩
    exact ⟨⟨p, q, hp, hq, j⟩, e, (G.join _ j).mpr ⟨a, b⟩⟩

theorem frame : g.lab nb (L.star F) = (g.lab nb L).star (g.cut F) := by
  induction L with
  | top => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b
  | arr B U φ =>
    refine congrArg (fun R => LTyR.arr B R (grade nb)) (Assn.ext fun γ => Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨⟨p, q, hp, hq, j⟩, e, hs⟩
      obtain ⟨a, b⟩ := (G.join _ j).mp hs
      exact ⟨p, q, ⟨hp, e, a⟩, ⟨hq, e.1, b⟩, j⟩
    · rintro ⟨p, q, ⟨hp, e, a⟩, ⟨hq, _, b⟩, j⟩
      exact ⟨⟨p, q, hp, hq, j⟩, e, (G.join _ j).mpr ⟨a, b⟩⟩

end Fence
end SSA.BasePreservation.ProtectedNames.Proofs
