module

public import Silmaril.Proofs.SSA.RestrictiveExits.Terminating.Compact

/-! # Increasing unions with a common finite support commute with the calculation -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Terminating.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

open _root_.SSA.Std
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m n : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

open RestrictiveExits.Proofs (Carries sum_le)

variable {X Y : Type} {B : sig.Ty} {S : Finset 𝔸}

structure Chain [SMul (FinPerm 𝔸) X] (S : Finset 𝔸) (C : ℕ → Family T X) : Prop where
  inc : Monotone C
  sym : ∀ π : FinPerm 𝔸, (∀ a ∈ S, π a = a) → ∀ i, Carries π (C i) (C i)

theorem Chain.pair [Nominal 𝔸 X] [Nominal 𝔸 Y] {F : ℕ → Family T X} {G : ℕ → Family T Y}
    (a : Chain S F) (b : Chain S G) : Chain S (fun i => Sum.elim (F i) (G i)) := by
  refine ⟨fun _ _ h => sum_le (a.inc h) (b.inc h), ?_⟩
  rintro π e i (x | x)
  · exact a.sym π e i x
  · exact b.sym π e i x

theorem collect_pair (F : ℕ → Family T X) (G : ℕ → Family T Y) :
    Sum.elim (collect F) (collect G) = collect (fun i => Sum.elim (F i) (G i)) := by
  funext x; cases x <;> rfl

theorem Chain.eval {Q : ℕ → Family T ((I).lab l)} (a : Chain S Q) (t : CTm T Γ l p) (γ : (I).env Γ) :
    Chain (S ∪ supp γ) (fun i => twp (specs 𝔸) B t γ (Q i)) := by
  refine ⟨fun _ _ h => mono t γ (a.inc h), fun π fix i => ?_⟩
  have he : π • γ = γ := smul_eq_of_fixes_supp fun x hx => fix x (Finset.mem_union_right _ hx)
  have h := perm (Sg := specs 𝔸) (B := B) π t γ (a.sym π (fun x hx => fix x (Finset.mem_union_left _ hx)) i)
  rwa [he] at h

theorem compact (t : CTm T Γ l p) (γ : (I).env Γ) {Q : ℕ → Family T ((I).lab l)} (a : Chain S Q) :
    twp (specs 𝔸) B t γ (collect Q) ≤ collect (fun i => twp (specs 𝔸) B t γ (Q i)) := by
  induction t generalizing S
  case stoup => exact le_rfl
  case fst t ih => exact fun x => ih γ a (.inl x)
  case snd t ih => exact fun x => ih γ a (.inr x)
  case pair t u it iu =>
    rintro (x | x)
    · exact it γ a x
    · exact iu γ a x
  case lam r ih => exact fun x => ih (γ, x) a ()
  case app t v ih => exact fun _ => ih γ a ((I).val v γ)
  case let_ v r ih => exact ih _ a
  case letpair v r ih => exact ih _ a
  case case v r s ir is =>
    simp only [twp]
    cases (I).val v γ
    · exact ir _ a
    · exact is _ a
  case abort v => exact ((I).val v γ).elim
  case top => exact fun x => x.elim
  case slet t u it iu => exact (mono u γ (it γ a)).trans (iu γ (a.eval t γ))
  case fix s t is it =>
    let F := fun i => twp (specs 𝔸) B s γ (Q i)
    let G := fun i => twp (specs 𝔸) B (.fix s t) γ (Q i)
    apply induction_le
    refine (mono t γ (sum_le (is γ a) le_rfl)).trans ?_
    change twp (specs 𝔸) B t γ (Sum.elim (collect F) (collect G)) ≤ collect G
    rw [collect_pair]
    refine (it γ ((a.eval s γ).pair (a.eval (.fix s t) γ))).trans ?_
    rintro x w ⟨i, h⟩
    exact ⟨i, (unroll (fun _ _ e => mono t γ (sum_le le_rfl e))).ge x h⟩
  case op f v r ih =>
    rintro _ w ⟨g, z, p, d, hp, post, j⟩
    let C := fun i x => twp (specs 𝔸) B r (γ, x) (Q i) ()
    have hc : Chain (S ∪ supp γ) C := a.eval (.lam r) γ
    apply action_compact f ((I).val v γ) _ C hc.inc hc.sym
    exact ⟨g, z, p, d, hp, fun x hx p' hp' u ju => ih (γ, x) a () (post x hx p' hp' u ju), j⟩
  all_goals exact fun _ _ _ => ⟨0, trivial⟩

end Silmaril.SSA.RestrictiveExits.Terminating.Arguments
