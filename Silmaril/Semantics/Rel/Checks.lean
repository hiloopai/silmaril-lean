module
public import Silmaril.Semantics.Rel.Thms
@[expose] public section
namespace Silmaril.RelChecks
example : Rel.LeftTotal (Rel.id : Rel Nat Nat) := Rel.leftTotal_id
example : Rel.LeftTotal (Rel.comp (Rel.id : Rel Nat Nat) Rel.id) :=
  Rel.leftTotal_comp Rel.leftTotal_id Rel.leftTotal_id
example : Rel.toSetRel (Rel.id : Rel Nat Nat) = SetRel.id := Rel.toSetRel_id
example : UndefRel.comp (α := Nat) (β := Nat) (γ := Nat) UndefRel.undef
    (UndefRel.embed (Rel.id : Rel Nat Nat)) = (UndefRel.undef : UndefRel Nat Nat) := rfl
example : TotalUndefRel.toUndef (TotalUndefRel.comp (α := Nat) (β := Nat) (γ := Nat)
    TotalUndefRel.undef (TotalUndefRel.embed (LeftTotalRel.id : LeftTotalRel Nat Nat))) =
    (UndefRel.undef : UndefRel Nat Nat) := rfl
end Silmaril.RelChecks

@[expose] public section
namespace Silmaril.RelChecks
example : ¬ Rel.LeftTotal (Rel.empty : Rel PUnit Bool) := Rel.empty_not_leftTotal
example : ¬ Rel.GloballyNonempty (Rel.id : Rel Empty Empty) := Rel.empty_id_not_globallyNonempty
example : ¬ ∃ R : Rel Nat Nat, UndefRel.embed R = (UndefRel.undef : UndefRel Nat Nat) :=
  UndefRel.undef_not_embed
end Silmaril.RelChecks
