module

public import Silmaril.SSA.CSLAudit.Process.Defs
import Silmaril.Proofs.SSA.CSLAudit.Process.Sound

/-! # Total process triples and their operational guarantees -/

public section

namespace Silmaril.SSA.SeparationInstitution.Process

open Silmaril.SSA.SeparationInstitution
open Silmaril.Logic.Separation (Resource)

variable {R : Resource} {S X : Type} {m : Process R S X}
  {I : S → Set R.carrier} {P : Set R.carrier} {Q : X → Set R.carrier}
  {c : m.Control} {a : R.carrier}

/-- Exact unfolding at a single owned resource. -/
theorem must_iff :
    m.Must I Q c a ↔ m.Advances I Q (fun d => {u | m.Must I Q d u}) c a :=
  Silmaril.Proofs.SSA.CSLAudit.Process.must_iff

theorem must_stable (m : Process R S X) (I : S → Set R.carrier) (Q : X → Set R.carrier) :
    m.Stable I Q (fun d => {u | m.Must I Q d u}) :=
  Silmaril.Proofs.SSA.CSLAudit.Process.must_stable m I Q

theorem Total.forget (h : m.Total I P Q) : m.Triple I P Q :=
  Silmaril.Proofs.SSA.CSLAudit.Process.Total.forget h

/-- At every prefix all further steps are well-founded and some finite
continuation returns. For safety and the framed post use `forget.sound`. -/
theorem Total.completion (h : m.Total I P Q) {s : S} {w : R.carrier} {F : Set R.carrier}
    (hw : w ∈ R.sep (R.sep P F) (I s)) {z : m.Config}
    (run : m.Reaches (m.start, s, w) z) :
    Acc (fun v u => m.transition u v) z ∧
      ∃ y x, m.Reaches z y ∧ m.exits y.1 x :=
  Silmaril.Proofs.SSA.CSLAudit.Process.Total.completion h hw run

theorem Total.consequence (h : m.Total I P Q) {U : Set R.carrier} {V : X → Set R.carrier}
    (hp : U ⊆ P) (hq : ∀ x, Q x ⊆ V x) : m.Total I U V :=
  Silmaril.Proofs.SSA.CSLAudit.Process.Total.consequence h hp hq

theorem Total.frame (h : m.Total I P Q) (B : Set R.carrier) :
    m.Total I (R.sep P B) (fun x => R.sep (Q x) B) :=
  Silmaril.Proofs.SSA.CSLAudit.Process.Total.frame h B

/-- Interleaving needs no common bound on the lengths of the two branches. -/
theorem Total.forkJoin {child : Process R S Unit} {U V : Set R.carrier}
    (hc : child.Total I U (fun _ => V)) (hp : m.Total I P Q) :
    (child.forkJoin m).Total I (R.sep U P) (fun x => R.sep V (Q x)) :=
  Silmaril.Proofs.SSA.CSLAudit.Process.Total.forkJoin hc hp

theorem Total.seq {first : Process R S Unit} {U : Set R.carrier}
    (hf : first.Total I U (fun _ => P)) (hp : m.Total I P Q) :
    (first.seq m).Total I U Q :=
  Silmaril.Proofs.SSA.CSLAudit.Process.Total.seq hf hp

/-- Atomic total correctness adds exactly the existence of an enabled update. -/
theorem total_atomic_iff {bad : S → R.carrier → Prop}
    {update : S → R.carrier → S → R.carrier → Prop} {T : Set R.carrier} :
    (Process.atomic bad update).Total I P (fun _ => T) ↔
      (Process.atomic bad update).Triple I P (fun _ => T) ∧
        ∀ s F w, w ∈ R.sep (R.sep P F) (I s) → ∃ t v, update s w t v :=
  Silmaril.Proofs.SSA.CSLAudit.Process.total_atomic_iff

/-- A locked mutex with an empty frame is a compatible, blocked start. -/
theorem acquire_not_total (L : Set R.carrier) :
    ¬ (Mutex.acquire R).Total (Mutex.bank R L) {R.unit} (fun _ => L) :=
  Silmaril.Proofs.SSA.CSLAudit.Process.acquire_not_total L

/-- One common decomposition at each prefix, for arbitrary stable annotations.
The sibling is part of the frame during an individual step. -/
theorem Stable.forkJoin_prefix {child : Process R S Unit}
    {A : child.Control → Set R.carrier} {B : m.Control → Set R.carrier}
    {V : Unit → Set R.carrier} (hc : child.Stable I V A) (hp : m.Stable I Q B)
    {s : S} {f w : R.carrier} {z : (child.forkJoin m).Config}
    (hw : w ∈ R.sep (R.sep (R.sep (A child.start) (B m.start)) {f}) (I s))
    (run : (child.forkJoin m).Reaches ((child.forkJoin m).start, s, w) z) :
    z.2.2 ∈ R.sep (R.sep (R.sep (A z.1.1) (B z.1.2)) {f}) (I z.2.1) :=
  Silmaril.Proofs.SSA.CSLAudit.Process.Stable.forkJoin_prefix hc hp hw run

/-- Both threads remain totally correct on compatible parts of the *same*
whole, which also contains the original frame and the current bank. -/
theorem Total.forkJoin_prefix {child : Process R S Unit} {U V : Set R.carrier}
    (hc : child.Total I U (fun _ => V)) (hp : m.Total I P Q)
    {s : S} {f w : R.carrier} {z : (child.forkJoin m).Config}
    (hw : w ∈ R.sep (R.sep (R.sep U P) {f}) (I s))
    (run : (child.forkJoin m).Reaches ((child.forkJoin m).start, s, w) z) :
    z.2.2 ∈ R.sep (R.sep (R.sep {a | child.Must I (fun _ => V) z.1.1 a}
      {b | m.Must I Q z.1.2 b}) {f}) (I z.2.1) :=
  Silmaril.Proofs.SSA.CSLAudit.Process.Total.forkJoin_prefix hc hp hw run

end Silmaril.SSA.SeparationInstitution.Process

namespace Silmaril.SSA.SeparationInstitution

variable {V : Vocabulary} {A : Signature V} {k : ∀ R, V.Constant → V.Proc R}
  {b : ∀ R, V.Binary → V.Proc R → V.Proc R → V.Proc R}

theorem satisfies_iff_must (M : Model (totalProcessSemantics V k b) A)
    (i : V.Shared → Formula A) (p : Formula A) (t : Term A) (q : V.Exit → Formula A) :
    (Sentence.triple i p t q).Satisfies M ↔
      ∀ a ∈ p.denote M.base, Process.Must (t.eval M) (fun s => (i s).denote M.base)
        (fun x => (q x).denote M.base) (t.eval M).start a :=
  Iff.rfl

theorem entails_total_frame {H : Set (Sentence A)} {i : V.Shared → Formula A} {p : Formula A}
    {t : Term A} {q : V.Exit → Formula A} (f : Formula A)
    (h : ((institution (totalProcessSemantics V k b)).obj A).Entails H (.triple i p t q)) :
    ((institution (totalProcessSemantics V k b)).obj A).Entails H
      (.triple i (.sep p f) t (fun x => .sep (q x) f)) :=
  fun M hM => Process.Total.frame (h M hM) (f.denote (Model.base M))

end Silmaril.SSA.SeparationInstitution
