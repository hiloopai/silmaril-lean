module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.Nested.Syntax
public import Silmaril.Proofs.SSA.AssertionFlowcharts.Partial.Guard

public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested.Proofs

open _root_.SSA Ref Nom
open AssertionCompleteness (realize ControlEq)
open PureLoop (Control)
open Partial (Leaf)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ Δ : Ctx S} {l k j : S.LTy} {p : S.CTy} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I}

open Partial.Proofs (Good)

@[expose] def One : {l : S.LTy} → LTyR I Γ l → Prop
  | _, .arr _ _ φ => φ = Fx.one
  | _, .top => True
  | _, .prod L M => One L ∧ One M

theorem one_set (L : LTyR I Γ l) : One (L.set .one) := by
  induction L <;> simp_all only [One, LTyR.set, and_self]

theorem One.set {L : LTyR I Γ l} (h : One L) : L.set .one = L := by
  induction L <;> simp_all only [One, LTyR.set]

theorem One.wk {L : LTyR I Γ l} (h : One L) : One (L.wk (A := A)) := by
  induction L <;> simp_all only [One, LTyR.wk, LTyR.map, and_self]

theorem One.sub {L M : LTyR I Γ l} (h : One L) (g : ∀ γ x, M.at γ x ⊆ L.at γ x) : SubD L M := by
  induction L with
  | top => cases M; exact .top
  | arr =>
    cases M
    exact .arr (fun δ => g δ.1 δ.2) (h ▸ Fx.one_le _)
  | prod _ _ ih jh =>
    cases M
    exact .prod (ih h.1 (fun γ x => g γ (.inl x))) (jh h.2 (fun γ x => g γ (.inr x)))

theorem guards (L : LTyR I Γ l) (t : RTm I Γ l (.lab k)) :
    ∃ M : LTyR I Γ k, One M ∧ ∀ γ x w, w ∈ M.at γ x ↔ Good L γ w (t.den γ x) := by
  obtain ⟨M, h⟩ := Partial.Proofs.guards L t
  exact ⟨M.set .one, one_set M, by simpa only [LTyR.at_set] using h⟩

/-- Realize an equivariant family of assertions at an arbitrary record. -/
theorem record (H : I.env Γ → I.lab k → W → Prop)
    (inv : ∀ (π : FinPerm N) γ x w, H γ x w → H (π • γ) (π • x) (π • w)) :
    ∃ M : LTyR I Γ k, One M ∧ ∀ γ x w, w ∈ M.at γ x ↔ H γ x w := by
  induction k with
  | top => exact ⟨.top, trivial, fun _ x => x.elim⟩
  | arr A =>
    let P : Assn I (A :: Γ) := ⟨fun δ => {w | H δ.1 δ.2 w}, fun π δ w => inv π δ.1 δ.2 w⟩
    exact ⟨.arr A P .one, rfl, fun _ _ _ => Iff.rfl⟩
  | prod l k ih jh =>
    obtain ⟨M, hm, h⟩ := ih (fun γ x w => H γ (.inl x) w) (fun π γ x w => inv π γ (.inl x) w)
    obtain ⟨K, hk, g⟩ := jh (fun γ x w => H γ (.inr x) w) (fun π γ x w => inv π γ (.inr x) w)
    exact ⟨.prod M K, ⟨hm, hk⟩, fun γ x => by cases x <;> [exact h γ _; exact g γ _]⟩

abbrev free (I : Model N S W) (Γ : Ctx S) (l : S.LTy) :=
  (AssertionCompleteness.Pointers.unrestricted I Γ l).set .one

theorem any (γ : I.env Γ) (y : I.lab l) (w : W) : w ∈ (free I Γ l).at γ y := by
  induction l with
  | top => exact y.elim
  | arr => trivial
  | prod l k ih jh =>
    cases y with
    | inl a => exact ih a
    | inr b => exact jh b

theorem free_wk : (free I Γ l).wk (A := A) = free I (A :: Γ) l := by
  induction l with
  | top | arr => rfl
  | prod l k ih jh => exact congrArg₂ LTyR.prod ih jh

end Silmaril.SSA.AssertionFlowcharts.Nested.Proofs
