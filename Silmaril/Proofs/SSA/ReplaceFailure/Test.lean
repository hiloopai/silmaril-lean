module

public import Silmaril.SSA.ReplaceFailure.Defs

/-! A typing test for the statement. It follows fresh binders down to
a coarse observation. Redirection tests the read-only rule only where
the context already contains a location. -/

@[expose] public noncomputable section
namespace SSA.ReplaceFailure.Proofs
open Ref Nom SepAlg BaseStructure
variable {Γ Δ : Ctx S} {l k : S.LTy} {X : S.CTy}

abbrev Arg : S.CTy → Type | .reg => Unit | .lab k => I.lab k
abbrev Code (l : S.LTy) := I.T (I.lab l)
/-- Some exit admits a nonempty heap. This property ignores all grades. -/
def More (L : LTyR I Γ l) (γ : I.env Γ) : Prop :=
  ∃ x u, u ∈ L.at γ x ∧ u ≠ emp

def Drains (t : Code l) (w : W) : Prop :=
  w ≠ emp ∧ ∃ B x, I.M.Exits t w B x emp

def Guard (r : RTm I Γ l .reg) (γ : I.env Γ) : Prop :=
  ¬ I.M.Ro (r.den γ) {emp} ∨ ∃ x, ¬ I.M.Ro ((Weakening.redirect x r).den γ) {emp}

/-- A path to an unrestricted observation whose suffix consumes the heap.
At a stoup let, either an actual empty exit reaches the label, or the producer
has such a path and the label propagates nonempty heaps. At observation, a
larger framed input also allows an exit. The typing induction uses it to force
a nonempty heap into the postcondition. -/
def Hit : {Γ : Ctx S} → {l : S.LTy} → {X : S.CTy} →
    RTm I Γ l X → I.env Γ → Arg X → W → Prop
  | _, _, _, .lam r, γ, x, w => w = emp ∧ Hit r (γ, x) () w
  | _, _, .reg, .slet t r, γ, _, w => w = emp ∧ Guard (.slet t r) γ ∧
    ((∀ D : Finset ℕ, ∃ B x, I.M.Exits (r.den γ) emp B x emp ∧ Disjoint B D ∧ Hit t γ x emp) ∨
     (Hit r γ () emp ∧ ∀ y u, u ≠ emp → ∃ B x v, I.M.Exits (t.den γ y) u B x v ∧ v ≠ emp))
  | _, _, _, .observe _ Q r, γ, _, w => Drains ((RTm.observe _ Q r).den γ) w ∧
    ∃ f v, Join w f v ∧ f ≠ emp ∧ (∀ a p, p ∈ Q.sat (γ, a)) ∧
      ∀ a, ∃ B x u, I.M.Exits (r.den (γ, a)) v B x u
  | _, _, _, .exhale A Q r, γ, _, w => w = emp ∧ Guard (.exhale A Q r) γ ∧
    ∀ a, Hit r (γ, a) () emp
  | _, _, _, .new r, γ, _, w => w = emp ∧ Guard (.new r) γ ∧ ∀ a, Hit r (γ, a) () emp
  | _, _, _, .inhale A Q r, γ, _, w => w = emp ∧ Guard (.inhale A Q r) γ ∧
    ∃ a u, u ∈ Q.sat (γ, a) ∧ Hit r (γ, a) () u
  | _, _, _, _, _, _, _ => False

def RegTest (L : LTyR I Γ l) (r : RTm I Γ l .reg) (P : Assn I Γ) :=
  ∀ γ w, w ∈ P.sat γ → Hit r γ () w → More L γ

def LabTest (L : LTyR I Γ l) (t : RTm I Γ l (.lab k)) (M : LTyR I Γ k) :=
  ∀ γ a w, w ∈ M.at γ a → Hit t γ a w → More L γ

def Test : Judg I E → Prop
  | .reg _ L r P _ => RegTest L r P
  | .lab _ L t M => LabTest L t M
  | _ => True

theorem guard_ren (r : RTm I Γ l .reg) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    Guard r (I.renEnv ρ δ) → Guard (r.ren ρ) δ := by
  rintro (h|⟨x, h⟩)
  · left; rwa [RTm.den_ren]
  · right; refine ⟨ρ x, ?_⟩
    rwa [Weakening.redirect_ren, RTm.den_ren]

theorem hit_ren (t : RTm I Γ l X) (ρ : Ren Γ Δ) (δ : I.env Δ) (x : Arg X) (w : W) :
    Hit t (I.renEnv ρ δ) x w → Hit (t.ren ρ) δ x w := by
  induction t generalizing Δ w <;> try exact False.elim
  case lam ih =>
    rintro ⟨rfl, h⟩
    refine ⟨rfl, ih ρ.lift (δ, x) () emp ?_⟩
    rwa [Model.renEnv_lift]
  case slet _ X t r it ir =>
    cases X
    · exact False.elim
    · rintro ⟨rfl, h, g⟩
      refine ⟨rfl, guard_ren _ ρ δ h, ?_⟩
      rcases g with p|⟨a, b⟩
      · left; intro D
        obtain ⟨B, y, e, d, j⟩ := p D
        exact ⟨B, y, by rwa [RTm.den_ren], d, it ρ δ y emp j⟩
      · exact .inr ⟨ir ρ δ () emp a, by rwa [RTm.den_ren]⟩
  case observe A Q r _ =>
    rintro ⟨d, f, v, j, k, h, e⟩
    have d' := (RTm.den_ren (RTm.observe A Q r) ρ δ).symm ▸ d
    refine ⟨d', f, v, j, k, ?_, ?_⟩
    · intro a p
      change p ∈ Q.sat (I.renEnv ρ.lift (δ, a))
      rw [Model.renEnv_lift]
      exact h a p
    · intro a
      rw [RTm.den_ren, Model.renEnv_lift]
      exact e a
  case exhale ih | new ih =>
    rintro ⟨rfl, h, k⟩
    refine ⟨rfl, guard_ren _ ρ δ h, fun a => ih ρ.lift (δ, a) () emp ?_⟩
    rw [Model.renEnv_lift]
    exact k a
  case inhale A Q r ih =>
    rintro ⟨rfl, h, a, u, hu, k⟩
    refine ⟨rfl, guard_ren _ ρ δ h, a, u, ?_, ih ρ.lift (δ, a) () u ?_⟩
    · change u ∈ Q.sat (I.renEnv ρ.lift (δ, a))
      rwa [Model.renEnv_lift]
    · rwa [Model.renEnv_lift]

theorem hit_wk (t : RTm I Γ l X) {A : S.Ty} (γ : I.env Γ) (a : I.ty A) (x : Arg X) (w : W)
    (h : Hit t γ x w) : Hit (t.wk (A := A)) (γ, a) x w :=
  hit_ren t Ren.wk (γ, a) x w (by rwa [Model.renEnv_wk])

end SSA.ReplaceFailure.Proofs
