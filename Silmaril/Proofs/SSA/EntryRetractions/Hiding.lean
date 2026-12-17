module

public import Silmaril.Proofs.SSA.EntryRetractions.Conflict

/-! An inhabited input with a missing name and no ambient key excludes reversible
encoding into any hidden record with staged minimal heaps. -/

public noncomputable section
namespace SSA.EntryRetractions.Proofs
open Nom Ref SSA.Std SepAlg RecordBasis EntryExchange RecordSaturation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
    {γ : (model N).env Γ} {l k : sig.LTy} {Y : sig.Ty}
    {L : LTyR (model N) Γ l} {U : LTyR (model N) Γ k} {V : LTyR (model N) (Y :: Γ) k}
    {send : RTm (model N) Γ k (.lab l)} {recv : RTm (model N) Γ l (.lab k)}

/-- The sender's typing suffices, even without a separate receiver typing. -/
theorem missing_preserved (h : MissingName L γ)
    (pack : TypLab (U.star .top) send L)
    (fold : AgreeLab (.slet recv send) .stoup L) : MissingName U γ := by
  obtain ⟨x, hx, p, hp, off⟩ := h
  obtain ⟨y, v, hy, d, g⟩ := factor_frames hx off ⟨p, emp, hp, trivial, join_emp p⟩ pack fold
  obtain ⟨q, hq, j, _⟩ := g p emp hp (join_emp p)
  rw [LTyR.at_star] at hq
  obtain ⟨a, _, ha, _, k⟩ := hq
  exact ⟨y, hy, a, ha, below k (below j d)⟩

theorem no_ex_entries (h : MissingName V.ex γ) : ¬ ExEntries V := by
  induction V with
  | top => obtain ⟨x, _⟩ := h; cases x
  | arr _ P _ =>
    obtain ⟨x, hx, p, hp, off⟩ := h
    obtain ⟨q, _, m, _, j⟩ := basis_covers (hidden P) (γ, x) hp
    exact not_staged (below j off) hx m
  | prod M U i j =>
    obtain ⟨x, hx, h⟩ := h
    cases x with
    | inl y => exact fun t => i ⟨y, fun e => hx ((Res.supp_inl y).subset.trans e), h⟩ t.1
    | inr y => exact fun t => j ⟨y, fun e => hx ((Res.supp_inr y).subset.trans e), h⟩ t.2

end SSA.EntryRetractions.Proofs
