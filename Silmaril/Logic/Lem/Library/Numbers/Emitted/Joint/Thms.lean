module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Power
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Joint.Power
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Joint.Installed
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Joint.Equations
public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.HOL4
public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Isabelle
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Joint.Eval
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Joint.Model

/-! # Agreement with linked claims and joint refutation of the two open HOL4 goals -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Hol
open Core Standard.VerifiedTargets.Emitted
variable {m : Meaning} {a : Ty 0} {s : Shape a} {p : Row}

def Supports (m : Meaning) : Prop :=
  ∀ r, (value? false (name r) r.type).isSome → ∀ s (x : Declaration r s), x.Law m

theorem models : ∃ m, Supports m := by
  obtain ⟨m,h⟩ := Proofs.models
  exact ⟨m,fun r _ => h [r] r (List.mem_singleton_self _)⟩

theorem Supports.aligned (h : Supports m) (x : Resolved p s) : Aligned m (Lem.ToHOL.refs x.term) :=
  fun r hr => h r ((Row.exact x.decoded).2 r hr)

theorem Resolved.value (x : Resolved p s) (ok : Aligned m (Lem.ToHOL.refs x.term)) :
    x.lower.closed ((kernel m).restrict signature) =
      s.encode (letI := Native.D; x.term.value (model false) Fin.elim0) :=
  Proofs.value m x ok

theorem Resolved.iff (x : Resolved p .bool) (ok : Aligned m (Lem.ToHOL.refs x.term)) :
    (HOL4.kernelRoom O).Sat (.mk (kernel m)) x.lower.lower ↔ p.value? false .bool = some true := by
  erw [HOL4.sat_lower,Row.value?,x.decoded,Option.map_some,Option.some.injEq]
  exact iff_of_eq (congrArg (· = true) (x.value ok))

theorem Resolved.source_iff {ss k} {d : Standard.Linked .hol ss}
    (x : Resolved p .bool) (o : Compared d k p) (q : Shallow.NamedClaim d.development k)
    (ok : Aligned m (Lem.ToHOL.refs x.term)) :
    (HOL4.kernelRoom O).Sat (.mk (kernel m)) x.lower.lower ↔
      @Term.value _ q.claim.origin.types _ _ q.claim.origin.runtime q.claim.checked.term Fin.elim0 = true := by
  rw [x.iff ok]; erw [o.origin q, Option.some.injEq]

/-- One interpretation reflects every selected comparison in its own
source world. Only name, type and operand checks are required. -/
theorem shared_sources {ss rows} {d : Standard.Linked .hol ss} {b}
    (ok : check d b rows) (lowered : ∀ p ∈ rows, (resolve? p .bool).isSome) :
    ∃ m, Supports m ∧ ∀ q ∈ d.development.claims, Batch.numerical q.key →
      ∃ p ∈ rows, ∃ x : Resolved p .bool, Compared d q.key p ∧
        ((HOL4.kernelRoom O).Sat (.mk (kernel m)) x.lower.lower ↔ original q = true) := by
  obtain ⟨m,hm⟩ := models
  refine ⟨m,hm,fun q hq k => ?_⟩
  obtain ⟨e,p,h,o⟩ := covers ok hq k
  let x := (resolve? p .bool).get (lowered p h)
  exact ⟨p,h,x,o,x.source_iff o ⟨q,e⟩ (hm.aligned x)⟩

/-- Extensional universal closure in the full function space. -/
def universal (x : Resolved p parameters) : HOL4.Sentence signature :=
  let P := (Shape.arr .rat .int).ty
  .eq x.lower (.lam P (.lam P (.bool true)))

structure Raw (c : Claim) where
  fields : Fields
  read : Native.readOpen c fields = some (Native.raw c)
  resolved : (resolve? ⟨.projection,fields⟩ parameters).isSome

variable {c : Claim}

def Raw.term (u : Raw c) := (resolve? ⟨.projection,u.fields⟩ parameters).get u.resolved

theorem Raw.function_eq (u : Raw c) (ok : Aligned m (Lem.ToHOL.refs u.term.term)) :
    u.term.lower.closed ((kernel m).restrict signature) = c.test 0 := by
  have h := open_eq c u.read
  erw [Row.value?,u.term.decoded,Option.map_some,Option.some.injEq] at h
  rw [u.term.value ok,h]; rfl

theorem Raw.iff (u : Raw c) (ok : Aligned m (Lem.ToHOL.refs u.term.term)) :
    (HOL4.kernelRoom O).Sat (.mk (kernel m)) (universal u.term).lower ↔ ∀ a b, c.test 0 a b = true := by
  classical erw [HOL4.sat_lower,universal,HOL4.Term.closed,HOL4.Term.denote,decide_eq_true_eq]
  change u.term.lower.closed _ = (fun _ _ => true) ↔ _
  rw [u.function_eq ok]; exact ⟨fun e a b => congrFun (congrFun e a) b, fun h => funext fun a => funext (h a)⟩

def Raw.Distinguished (u : Raw c) (m : Meaning) : Prop :=
  u.term.lower.closed ((kernel m).restrict signature) Rat.num denominator = true ∧
    ¬ (HOL4.kernelRoom O).Sat (.mk (kernel m)) (universal u.term).lower

theorem Raw.distinguished (u : Raw c) (ok : Aligned m (Lem.ToHOL.refs u.term.term)) :
    u.Distinguished m := by
  rw [Raw.Distinguished,u.function_eq ok,u.iff ok]
  exact ⟨Native.intended c 0,fun h => Bool.noConfusion ((Native.counterexample c 0).symm.trans (h _ _))⟩

/-- Instantiate the actual open reading in the same model as the
closed row and the named source comparison. -/
theorem Raw.instantiated {ss xs} {d : Standard.Linked .hol ss} (u : Raw c)
    (o : Paired d c xs) (x : Resolved ⟨.projection,xs⟩ .bool) (h : Supports m) :
    u.term.lower.closed ((kernel m).restrict signature) Rat.num denominator = original o.named.claim ∧
      x.lower.closed ((kernel m).restrict signature) = original o.named.claim := by
  have e := (x.source_iff (.projection o) o.named (h.aligned x))
  exact ⟨(u.distinguished (h.aligned _)).1.trans (o.named.holds_iff.mp o.source.holds).symm,
    Bool.eq_iff_iff.mpr ((HOL4.sat_lower _ _).symm.trans e)⟩

structure Certified where
  row : Row
  resolved : (resolve? row .bool).isSome
  observed : row.value? false .bool = some true

def Certified.read (c : Certified) := (resolve? c.row .bool).get c.resolved

def Satisfied (cs : List Certified) (x : Raw .negative) (y : Raw .reduced) (m : Meaning) : Prop :=
  Supports m ∧ x.Distinguished m ∧ y.Distinguished m ∧
    ∀ z ∈ cs, (HOL4.kernelRoom O).Sat (.mk (kernel m)) z.read.lower.lower

theorem joint (cs : List Certified) (x : Raw .negative) (y : Raw .reduced) :
    ∃ m, Satisfied cs x y m := by
  obtain ⟨m,h⟩ := models
  exact ⟨m,h,x.distinguished (h.aligned _),y.distinguished (h.aligned _),
    fun z _ => (z.read.iff (h.aligned _)).mpr z.observed⟩

theorem complete {ss} {d : Standard.Linked .hol ss} {b} (cs : List Certified) (x : Raw .negative) (y : Raw .reduced)
    (ok : check d b (cs.map Certified.row)) :
    Verified d (cs.map Certified.row) ∧ ∃ m, Satisfied cs x y m := by
  refine ⟨verified ok ?_,joint cs x y⟩
  intro p hp; obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
  exact c.observed

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Hol

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint
open Core Standard.VerifiedTargets.Emitted

theorem Operation.law_iff (isa : Bool) (o : Operation) (f : V (o.ref isa).type) :
    o.Law isa f ↔ f = run isa (o.ref isa) := Proofs.law_iff isa o f

theorem equations_iff (isa : Bool) (r : Ref F 0) (v : V r.type) :
    Equations isa r v ↔ v = run isa r := Proofs.equations_iff isa r v

/-- Full agreement of the HOL4 printer with the ordinary fraction body
forces the choice at the excluded pair (0,0). -/
theorem hol_fraction_all (q r : Int → Int) (z : Rat) :
    (∀ n b, Rational.divide (.hol q r) z (Rat.ofInt n) (Rat.ofInt b) = Rational.holCons z n b) ↔ z = 0 := by
  simp only [Rational.hol_fraction_iff]
  exact ⟨fun h => by simpa using h 0 0, fun e _ _ => Or.inr (.inl e)⟩

variable {t ss} {d : Standard.Linked t ss}

theorem realFraction_eq (p : Compositions d) (f : Int → Int → ℝ)
    (h : Operation.realFraction.Law (t == .isabelle) f) :
    f = Reals.source d (Indreln.Binders.global p.frac.sym) :=
  Proofs.realFraction p f h

theorem integerRoot_eq (p : Compositions d) (f : Int → Int)
    (h : Operation.integerRoot.Law (t == .isabelle) f) :
    f = Reals.source d (Indreln.Binders.global p.root.sym) :=
  Proofs.integerRoot p f h

/-- The native recursion equations identify the actual installed
function on every input, including zero and negative exponents. -/
theorem rationalPower_eq (p : RationalPower d) (f : Rat → Int → Rat)
    (law : Operation.rationalPower.Law (t == .isabelle) f) :
    f = Reals.source d p.pos.site.term :=
  Proofs.rationalPower p f law

theorem realPower_eq (p : Reals.Power d) (f : ℝ → Int → ℝ)
    (law : Operation.realPower.Law (t == .isabelle) f) :
    f = Reals.source d p.pos.site.term :=
  ((Powers.real_iff f).mp law).trans p.eq.symm

theorem rationalFraction_eq {c q} (p : Source.Reconstruction d c q) (f : Int → Int → Rat)
    (law : Operation.rationalFraction.Law (t == .isabelle) f) :
    f = Source.eval d p.args.op := by
  rw [p.constructor_eq]
  rcases p.supported with rfl | rfl <;> exact funext fun n => funext (law n)

namespace Hol

noncomputable def Declaration.pull {r s} (x : Declaration r s) (m : Meaning) : V r.type :=
  s.encode.symm ((x.term []).closed ((kernel m).restrict signature))

theorem Declaration.equations_iff {r s} (x : Declaration r s) (m : Meaning) :
    Equations false r (x.pull m) ↔ x.Law m :=
  (Joint.equations_iff false r _).trans s.encode.symm_apply_eq

theorem aligned_iff (m : Meaning) (rs : List (Ref F 0)) :
    Aligned m rs ↔ ∀ r ∈ rs, ∀ s (x : Declaration r s), Equations false r (x.pull m) :=
  ⟨fun h r hr s x => (x.equations_iff m).mpr (h r hr s x),
   fun h r hr s x => (x.equations_iff m).mp (h r hr s x)⟩

end Hol
namespace Slots
universe u
variable {rows : List Row} (N : (room.{u} rows).Mod)
  (E : Lem.ToHOL.AtomEquiv Native.D ((used rows).layout (locals rows)) Fin.elim0 N.obj.as.object)

noncomputable def pull := Instances.ofSlots ((used rows).binding (locals rows)) E

/-- Primitive interpretations and the six sets of equations on the
actual slots suffice for all the claims in this room. -/
noncomputable def ofEquations (ok : ∀ r ∈ (used rows).instances, Equations true r (pull N E r)) : Aligned N := by
  classical
  exact transferSlots (Ground.repIsabelle (used rows) (locals rows) N E) (fun r h =>
    (Ground.eval_ofRead _ r).trans ((equations_iff true r _).mp (ok r (List.mem_dedup.mp h))))

theorem consistent (rows : List Row) :
    ∃ E, ∀ r ∈ (used rows).instances, Equations true r (pull (witness rows) E r) := by
  obtain ⟨E,h⟩ := (used rows).canonical_alignment (locals rows) (model true)
  exact ⟨E,fun r hr => (equations_iff true r _).mpr (h r hr)⟩

end Slots
end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint
