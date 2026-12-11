module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Defs
public import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Thms
import Silmaril.Proofs.Logic.Lem.Library.Word.Schemas.Printed.Matrices
import Silmaril.Proofs.Logic.Lem.Library.Word.Schemas.Printed.Absence

/-! # Comparison with the linked claims and satisfaction at each target type assignment -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed
open Core Elaboration CrossTarget
variable {w : World} (e : Exports w) {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)

theorem decode_iff (isa : Bool) (a : Law) (xs) (p) :
    decode isa a xs = some p ↔ xs = row isa a ∧ matrix isa a = p := by
  by_cases h : xs = row isa a <;> simp [decode, h]

/-- The only type variable is bound by a vacuous quantifier. Every
assignment is inhabited, so one instance already reflects the whole law. -/
theorem instance_iff (isa : Bool) (a : Law) (δ : TyEnv (matrix isa a).params) :
    HoldsAt e (matrix isa a) δ ↔ (matrix isa a).holds (M e) :=
  Proofs.instance_iff e isa a δ

/-- This is the exact proposition in Isabelle even before the auxiliary
list and option operations have been checked. -/
theorem nothing_iff : (matrix true .nothing).holds (M e) ↔ NoneLaw e w.runtime :=
  Proofs.isa_iff e

/-- The source context lists the sign first. The innermost printed binder
is the unused value. Carry every local across, including that value. -/
def sourceEnv {D : TypeModel} {δ : TyEnv 1} (ρ : @Env _ _ D δ ctx) : @Env _ _ D δ γ :=
  Fin.cases (ρ 2) (Fin.cases (ρ 1) (Fin.cases (ρ 0) (fun i => i.elim0)))

theorem trimmed {x} (q : Match d x .trim) (isa : Bool) :
    letI := (world d).types
    ∃ u : Term (world d).frag γ .bool, q.source.claim.sentence = u.close ∧ ∀ (δ : TyEnv 1) (ρ : Env δ ctx),
      ev x δ ρ (trim isa) = u.eval (world d).runtime δ (sourceEnv ρ) := by
  obtain ⟨u, eq, h⟩ := q.trimmed d
  exact ⟨u, eq, fun δ ρ => Bool.eq_iff_iff.mpr ((Proofs.trim_at x isa δ ρ).trans (h δ (sourceEnv ρ)).symm)⟩

/-- Compare the two tests on arbitrary operands. No restriction on
the function used to produce the optional sequence is needed here. -/
theorem emptyTests (s : Representation.Shapes (Observations.D d)) (x : Exports (world d))
    (ok : (Linked.methods? d s x).isSome) (z : Observations.val d (opt seq)) (xs : List Bool) :
    (z = noneVal x (Observations.M d) ↔ xs = []) ↔
      (Linked.fns d x).empty z = (Linked.fns d x).null xs :=
  Proofs.emptyTests d s x ok z xs

variable {a : Law}

theorem hol_iff_source {h : Standard.Linked .hol ss} {x} (m : Match h x a) :
    (matrix false a).holds (M x) ↔ m.source.Holds :=
  (Proofs.hol_matrix x a).trans (m.iff h).symm

theorem isa_iff_source {i : Standard.Linked .isabelle ss} {x} (m : Match i x a)
    (s : Representation.Shapes (Observations.D i)) (ok : a = .nothing → (Linked.methods? i s x).isSome) :
    (matrix true a).holds (M x) ↔ m.source.Holds :=
  (Proofs.isa_matrix i s x a ok).trans (m.iff i).symm

theorem hol_read {h : Standard.Linked .hol ss} (c : Linked.Certificate h) {xs p}
    (read : decode false a xs = some p) : p.holds (M c.exports) := by
  rw [← ((decode_iff ..).mp read).2]
  exact (hol_iff_source (c.matched h a)).mpr (c.holds h a)

theorem isa_read {i : Standard.Linked .isabelle ss} (c : Linked.Certificate i) {xs p}
    (read : decode true a xs = some p) : p.holds (M c.exports) := by
  rw [← ((decode_iff ..).mp read).2]
  exact (isa_iff_source (c.matched i a) c.shapes (fun _ => c.valid)).mpr (c.holds i a)

/-- The two different printed formulas agree in the induced models when
the twelve methods compare. Only the Isabelle expansion of the absence
test needs the additional body check. -/
theorem cross_target {h : Standard.Linked .hol ss} {i : Standard.Linked .isabelle ss}
    (x : Exports (world h)) (y : Exports (world i)) (a : Law) (V : HOL4.FromLem.Family.Supply)
    (types : (world h).types = (world i).types) (ps : List (Compound.Pair (world h) (world i)))
    (same : (methods ps).toOption.isSome) (s : Representation.Shapes (Observations.D i))
    (ok : a = .nothing → (Linked.methods? i s y).isSome) :
    HOL4.FromLem.Family.family.holds (M x) (HOL4.FromLem.Family.sentence V (matrix false a)) ↔
      (ToIsabelle.translate (matrix true a)).holds (ToIsabelle.expand (M y)) := by
  rw [HOL4.FromLem.Family.sat_iff, ToIsabelle.satisfaction, ToIsabelle.restrict_expand,
    Proofs.hol_matrix, Proofs.isa_matrix i s y a ok, ← project_iff types]
  rw [project_eq types rfl ((methods ps).toOption.get same).down x y]; rfl

open HOL4.FromLem in
/-- The deep target can be an independent standard model with the
indicated interpretations at the primitive instances in this one row. -/
theorem hol4 {h : Standard.Linked .hol ss} {x} (m : Match h x a)
    {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : HOL4.FromLem.Library O}
    (L : Link B F S) (N : HOL4.Model S) (σ : Fin (matrix false a).params → HOL4.Ty O 0)
    (std : @HOL4.FromLem.Standard _ (world h).types B N.families)
    (ok : OnUses (AgreesAt L (run x) N σ) (matrix false a).body) :
    (HOL4.room S).Sat (.mk N) (assertion L (matrix false a) σ) ↔ m.source.Holds :=
  (assertion_uses std _ σ ok).trans ((instance_iff x false a _).trans (hol_iff_source m))

universe u
theorem isabelle {i : Standard.Linked .isabelle ss} {x} (m : Match i x a)
    (s : Representation.Shapes (Observations.D i)) (ok : a = .nothing → (Linked.methods? i s x).isSome)
    (δ : TyEnv (matrix true a).params)
    (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (ToIsabelle.frame (matrix true a).body).sig).Mod)
    (R : Lem.ToHOL.Representation (ToIsabelle.frame (matrix true a).body).binding (run x) δ N.obj.as.object) :
    Isabelle.Pure.Valid N.obj.as (ToIsabelle.fits (matrix true a).body).sentence ↔ m.source.Holds :=
  (ToIsabelle.represented_valid _ _ δ N R).trans ((instance_iff x true a δ).trans (isa_iff_source m s ok))

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed
