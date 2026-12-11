module

public import Silmaril.Logic.Lem.Standard.Cmm.Defs

public section
namespace Silmaril.Logic.Lem.Standard.Cmm.Proofs
variable {α : Type} (s : α → Bool) (r : α × α → Bool)

theorem linear : SourceOrder s r ↔ Linear r s := by
  constructor
  · rintro ⟨over, ⟨_, trans, anti⟩, total⟩
    refine ⟨over, ?_, ?_, fun x y hx hy => total x hx y hy⟩
    · exact fun x y z xy yz => trans x (over x y xy).1 y (over x y xy).2 z (over y z yz).2 xy yz
    · exact fun x y xy yx => anti x (over x y xy).1 y (over x y xy).2 xy yx
  · rintro ⟨over, trans, anti, total⟩
    exact ⟨over, ⟨fun x hx => (total x x hx hx).elim id id, fun x _ y _ z _ => trans x y z,
      fun x _ y _ => anti x y⟩, fun x hx y hy => total x y hx hy⟩

theorem strict_part (h : SourceOrder s r) : StrictLinear (offDiagonal r) s := by
  classical
  obtain ⟨over, trans, anti, total⟩ := (linear s r).mp h
  simp only [StrictLinear, Over, offDiagonal, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun x y h => over x y h.2, ?_, (by simp), ?_⟩
  · rintro x y z ⟨ne, xy⟩ ⟨_, yz⟩
    exact ⟨fun e => ne (anti x y xy (e ▸ yz)), trans x y z xy yz⟩
  · intro x y hx hy ne
    exact (total x y hx hy).imp (fun h => ⟨ne, h⟩) (fun h => ⟨ne.symm, h⟩)

theorem both_iff_empty :
    SourceOrder s r ∧ StrictLinear r s ↔ (∀ x, s x = false) ∧ (∀ p, r p = false) := by
  constructor
  · rintro ⟨src, hol⟩
    have empty : ∀ x, s x = false :=
      fun x => Bool.eq_false_iff.mpr fun hx => hol.2.2.1 x (src.2.1.1 x hx)
    exact ⟨empty, fun (x,y) => Bool.eq_false_iff.mpr fun xy => by simpa [empty] using (src.1 x y xy).1⟩
  · rintro ⟨se, re⟩
    simp [SourceOrder, Over, TotalOn, StrictLinear, se, re]

end Silmaril.Logic.Lem.Standard.Cmm.Proofs
