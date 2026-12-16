module

public import Silmaril.Proofs.SSA.WitnessCuts.Exits

@[expose] public section
namespace SSA.WitnessCuts.Proofs
open Ref SSA.Std BaseStructure BasePreservation.Escape RecordDerivations RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

/-- The remaining witness-dependent label cuts are confined to record leaves. The price
is to postpone typing the second operands of lets and loops. -/
inductive Core : Spine → {l k : sig.LTy} → RTm (model N) Γ l (.lab k) →
    RTm (model N) Γ l (.lab k) → LTyR (model N) Γ k → Prop
  | id {p l t M} : Types (anyExit N Γ l) t M → Core p t t M
  | record {l t u M} : Outer RecordRule (.eqLab (anyExit N Γ l) t u M) → Core .leaf t u M
  | independent {l t u M} : Omits t → Omits u → Scoped (.eqLab (anyExit N Γ l) t u M) → Core .independent t u M
  | fst {p t u B C M} : Core p t u (.prod B C) → Inc M B → Core (.fst p) (.fst t) (.fst u) M
  | snd {p t u B C M} : Core p t u (.prod B C) → Inc M C → Core (.snd p) (.snd t) (.snd u) M
  | pair {p q t u r s B C M} : Core p t u B → Core q r s C → Inc M (.prod B C) →
      Core (.pair p q) (.pair t r) (.pair u s) M
  | slet {p q t u r s B C M} : Core p t u B → Core q r s C → Demand B r s C → Inc M C →
      Core (.slet p q) (.slet t r) (.slet u s) M
  | fix {p q t u r s B C M} : Core p t u B → Core q r s C → Demand (.prod B C) r s C → Inc M C →
      Core (.fix p q) (.fix t r) (.fix u s) M

variable {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u v : RTm (model N) Γ l (.lab k)} {p q : Spine}

private theorem restrictRecord (d : Outer RecordRule (.eqLab L t u V)) (h : Inc M V) :
    Outer RecordRule (.eqLab L t u M) :=
  Outer.step (.subEq (Outer.step (.effEqLab d rfl (LTyR.set_set ..).symm) trivial) h.sub) trivial

theorem Core.restrict (a : Core p t u V) (h : Inc M V) : Core p t u M := by
  cases a with
  | id d =>
    have e := restrictRecord (Outer.step (.reflLab (.lab d)) trivial)
      (show Inc M (V.set .none) from fun γ x => by rw [LTyR.at_set]; exact h γ x)
    exact .id (BasePreservation.Endpoints.label (fun _ _ _ _ b => b) e.derive).1
  | record a => exact .record (restrictRecord a h)
  | independent a b e => exact .independent a b (limit e h)
  | fst a i => exact .fst a (h.comp i)
  | snd a i => exact .snd a (h.comp i)
  | pair a b i => exact .pair a b (h.comp i)
  | slet a b d i => exact .slet a b d (h.comp i)
  | fix a b d i => exact .fix a b d (h.comp i)

theorem Core.flip (a : Core p t u M) : Core p u t M := by
  induction a with
  | id d => exact .id d
  | record a => exact .record (Outer.step (.symmLab a) trivial)
  | independent a b e => exact .independent b a (build (.symmLab e))
  | fst _ i a => exact .fst a i
  | snd _ i a => exact .snd a i
  | pair _ _ i a b => exact .pair a b i
  | slet _ _ d i a b => exact .slet a b d.flip i
  | fix _ _ d i a b => exact .fix a b d.flip i

/-- Normalize even cuts at different entry contracts. The intersection
of the two loop invariants is itself an invariant of the two end bodies. -/
theorem Core.cut (a : Core p t u M) (b : Core p u v V) : Core p t v (cap M V) := by
  induction a with
  | id => exact b.restrict (right _ _)
  | record e =>
    cases b with
    | id => exact (Core.record e).restrict (left _ _)
    | record f =>
      exact .record (Outer.step (.transLab (restrictRecord e (left _ _)) (restrictRecord f (right _ _))) trivial)
  | independent s t e =>
    cases b with
    | id => exact (Core.independent s t e).restrict (left _ _)
    | independent _ u f => exact .independent s u (.cut t (limit e (left _ _)) (limit f (right _ _)))
  | fst c i a =>
    cases b with
    | id => exact (Core.fst c i).restrict (left _ _)
    | fst d j => exact .fst (a d) (i.both j)
  | snd c i a =>
    cases b with
    | id => exact (Core.snd c i).restrict (left _ _)
    | snd d j => exact .snd (a d) (i.both j)
  | pair c d i a g =>
    cases b with
    | id => exact (Core.pair c d i).restrict (left _ _)
    | pair f h j => exact .pair (a f) (g h) (i.both j)
  | slet c d e i a g =>
    cases b with
    | id => exact (Core.slet c d e i).restrict (left _ _)
    | slet f h m j => exact .slet (a f) (g h) (e.cut m) (i.both j)
  | fix c d e i a g =>
    cases b with
    | id => exact (Core.fix c d e i).restrict (left _ _)
    | fix f h m j => exact .fix (a f) (g h) (e.cut m) (i.both j)

end SSA.WitnessCuts.Proofs
