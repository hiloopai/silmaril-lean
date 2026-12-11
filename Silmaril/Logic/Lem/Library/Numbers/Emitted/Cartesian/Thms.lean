module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian.Signature
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Cartesian.Eval
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Cartesian.Coherence

/-! # Transport of fixed-width observations at the qualified HOL4 declarations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian
open Arithmetic
open HOL4.FromLem.Word (ops families)
open Standard.VerifiedTargets.Emitted (ImportsTable Fields)
variable {O : HOL4.TypeOps} {B : Scalars O} {H : HOL4.Families O}
  {S : HOL4.Signature (ops O)} {xs : Fields}

def Resolved.sentence (x : Resolved B S xs) : HOL4.Sentence S := x.code.lower x.imports

theorem Code.value {a} {s : Shape a} {u : Closed F a}
    (c : Code u s) (i : Imports B S c.inputs) (A : Carriers B H) (m : Meaning H)
    (ok : ∀ r h, (i r h).Law A m) :
    (c.lower i).closed ((kernel m).restrict S) = s.encode A (eval u) :=
  Proofs.value A m c i ok

variable (x : Resolved B S xs) {A : Carriers B H} {m : Meaning H}

theorem Resolved.iff (ok : x.agrees A m) :
    (HOL4.kernelRoom _).Sat (.mk (kernel m)) x.sentence.lower ↔
      (table false).truth? model xs = some true := by
  erw [HOL4.sat_lower, ImportsTable.truth?, x.decoded, Option.map_some, Option.some.injEq]
  exact iff_of_eq (congrArg (· = true) (x.code.value x.imports A m ok))

theorem Resolved.source_iff {ss k} {d : Standard.Linked .hol ss}
    (o : Observation d k xs) (ok : x.agrees A m) :
    (HOL4.kernelRoom _).Sat (.mk (kernel m)) x.sentence.lower ↔ o.named.Holds := by
  have obs : (table false).truth? model xs = some o.named.claim.run := o.observed
  rw [x.iff ok, obs, Option.some.injEq]; rfl

/-- There is a single model of the signature for all the resolved
claims. This asserts no further laws for unobserved constants. -/
theorem models (A : Carriers B H) : ∃ m : Meaning H, ∀ {xs} (x : Resolved B S xs), x.agrees A m :=
  Proofs.models A

theorem value_parent {n : Meaning H} {P : HOL4.Signature (ops O)}
    (e : (kernel m).restrict P = (kernel n).restrict P) {c : HOL4.Instance (ops O) 0} (vis : c.visible P) :
    valueOf m c = valueOf n c := Proofs.value_parent e vis

theorem restrict_keep (P : HOL4.Signature (ops O)) (m n : Meaning H) :
    (kernel (keep P m n)).restrict P = (kernel m).restrict P := Proofs.restrict_keep P m n

theorem value_other (P : HOL4.Signature (ops O)) (m n : Meaning H)
    {c : HOL4.Instance (ops O) 0} (vis : ¬ c.visible P) :
    valueOf (keep P m n) c = valueOf n c := Proofs.value_other P m n vis

/-- Extend a given interpretation without changing its reduct to P.
Agreement on the used declarations already visible in P is necessary
and sufficient. No condition is needed on unrelated declarations. -/
theorem extend_iff (A : Carriers B H) (m : Meaning H) (P : HOL4.Signature (ops O))
    {ι : Type} {fs : ι → Fields} (rows : (j : ι) → Resolved B S (fs j)) :
    (∃ n, (kernel n).restrict P = (kernel m).restrict P ∧ ∀ j, (rows j).agrees A n) ↔
      ∀ j, (rows j).compatible A m P :=
  Proofs.extend_iff A m P rows

/-- The same model preserves and reflects the original source value
for every compared proposition, including false ones. -/
theorem shared_sources (A : Carriers B H) :
    ∃ m : Meaning H, ∀ {ss k xs} {d : Standard.Linked .hol ss}
      (o : Observation d k xs) (x : Resolved B S xs),
      let q := o.named.claim
      x.agrees A m ∧ ((HOL4.kernelRoom _).Sat (.mk (kernel m)) x.sentence.lower ↔
        @Core.Term.value _ q.origin.types _ _ q.origin.runtime q.checked.term Fin.elim0 = true) := by
  obtain ⟨m,h⟩ := models (S := S) A
  exact ⟨m,fun o x => ⟨h x,(x.source_iff o (h x)).trans o.named.holds_iff⟩⟩

/-- Evidence checked on literal rows, independently of the source link. -/
structure Certified where
  fields : Fields
  resolved : (resolve? scalar (signature scalar) fields).isSome
  observed : (table false).truth? model fields = some true

def Certified.read (c : Certified) := (resolve? scalar (signature scalar) c.fields).get c.resolved

def Satisfied (rows : List Certified) (m : Meaning standard) : Prop :=
  ∀ c ∈ rows, c.read.agrees carriers m ∧ (HOL4.kernelRoom _).Sat (.mk (kernel m)) c.read.sentence.lower

theorem satisfied_iff {rows m} :
    Satisfied rows m ↔ ∀ c ∈ rows, c.read.agrees carriers m :=
  ⟨fun h c hc => (h c hc).1, fun h c hc => ⟨h c hc,(c.read.iff (h c hc)).mpr c.observed⟩⟩

/-- One interpretation, including both widths and both casts simultaneously. -/
theorem joint (rows : List Certified) : ∃ m, Satisfied rows m := by
  obtain ⟨m,h⟩ := models (S := signature scalar) carriers
  exact ⟨m,satisfied_iff.mpr (fun c _ => h c.read)⟩

/-- In particular, the aligned model for the certified assertions
can preserve a parent interpretation exactly under the overlap laws. -/
theorem extend_joint_iff (rows : List Certified) (m : Meaning standard) (P : HOL4.Signature (ops scalarHeads)) :
    (∃ n, (kernel n).restrict P = (kernel m).restrict P ∧ Satisfied rows n) ↔
      ∀ c ∈ rows, c.read.compatible carriers m P := by
  simpa only [satisfied_iff, Subtype.forall] using
    extend_iff carriers m P (fun c : {c // c ∈ rows} => c.val.read)

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian
