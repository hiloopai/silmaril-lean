module

public import Silmaril.Logic.Lem.Standard.Denotation.Whole.NumTypes.Defs
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Read
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Whole.NumTypes

/-! # Denotations of protected Num types at their original publications -/

public section
namespace Silmaril.Logic.Lem.Standard.Denotation.Whole.NumTypes
open Core Elaboration Library

variable {w v : World} {f : Extension w v} {s : Scope} {d : Surface.Decl} {pub : Publication}
  {x : String} {T : HOL.Pointed} {t : Surface.Target}

theorem Represents.known (h : Represents x T) : head x ∈ Standard.fixed :=
  Proofs.known h

theorem Represents.interpret (h : Represents x T) (p : Prepared t) :
    p.types.interpret (head x) = fun _ _ => T :=
  Proofs.interpret h p

theorem represents_of_fixed (h : head x ∈ Standard.fixed) : ∃ A, Represents x A :=
  Proofs.represents_of_fixed h

theorem Represents.unique {A B : HOL.Pointed} (h : Represents x A) (k : Represents x B) :
    A = B :=
  Proofs.unique h k

theorem Represents.denotes_iff (h : Represents x T) (D : TypeModel) :
    Denotes D x ↔ D.interpret (head x) = fun _ _ => T :=
  Proofs.denotes_iff h D

theorem prepared (p : Prepared t) (hd : w.types = p.types)
    (i : Reconstruction.Whole.Installation contract f s d pub) : law i :=
  Proofs.prepared p hd i

theorem Header.installs_iff (h : Header f s d pub) :
    Development.installs f = true ↔ head h.name.val ∉ Scalar.heads := by
  have step := h.effect
  cases f <;> simp_all [transition, Development.installs]

theorem Header.typed (h : Header f s d pub) (ps : List String) :
    TypeIn (s.install pub d.val).visible ps (.app ⟨h.name, []⟩ []) (Scalar.atom ["Num"] h.name.val) :=
  .named h.visible.1 rfl rfl (fun i => i.elim0)

/-- No term interpretation enters this condition. Correctness at all
assignments is equivalent to the single preceding nullary operator. -/
theorem Header.meaning_iff (h : Header f s d pub) (ref : Represents h.name.val T)
    (i : Reconstruction.Whole.Installation contract f s d pub) (N : Interpretation v.frag) :
    meaning i N ↔ (N.reduct f.hom).types.interpret (head h.name.val) = fun _ _ => T :=
  Proofs.meaning_iff h ref i N

open Development.Target VerifiedTargets in
theorem Header.inputs_iff (h : Header f s d pub) (ref : Represents h.name.val T)
    (i : Reconstruction.Whole.Installation contract f s d pub) (P : Development.InstallPolicy) :
    inputLaw P meaning i ↔ ∀ I : Interpretation (Imports f), installations P f (restore f I) →
      I.types.interpret (head h.name.val) = fun _ _ => T :=
  forall_congr' fun I => imp_congr_right fun _ => h.meaning_iff ref i (restore f I)

open CrossTarget.Scheduled in
theorem Header.linked_iff {target reg fs} (b : Build target reg w fs)
    (a : Site b.world) (h : Header a.install.extension a.scope a.decl a.pub)
    (ref : Represents h.name.val T) (N : Interpretation b.world.frag) :
    meaning h.installation (N.reduct a.suffix.hom) ↔
      (N.reduct b.files.extension.hom).types.interpret (head h.name.val) = fun _ _ => T :=
  h.meaning_iff ref h.installation (N.reduct a.suffix.hom)

open Development VerifiedTargets in
/-- On a nominal batch both default policies force the prepared
carriers. With an identity transition alone they leave them open. -/
theorem fresh_input (i : Reconstruction.Whole.Installation contract f s d pub)
    (h : law i) (batch : installs f = true) : inputLaw freshReference meaning i := by
  intro I ok x
  rw [← fresh_types f batch (restore f I) ok]
  exact h x

theorem pinned_input (i : Reconstruction.Whole.Installation contract f s d pub)
    (h : law i) (batch : Development.installs f = true) : inputLaw Development.pinned meaning i :=
  (pinned_input_iff i batch).mpr h

open CrossTarget.Scheduled Development in
/-- One primitive batch in the link suffices for every matching type
header, including earlier identity transitions. -/
theorem fresh_linked {target reg fs} (b : Build target reg w fs) (a : Site b.world)
    (i : Reconstruction.Whole.Installation contract a.install.extension a.scope a.decl a.pub)
    (h : law i) (batch : installs b.files.extension = true) C (N : (linked b freshReference C).Model) :
    meaning i (N.val.reduct a.suffix.hom) := fun x =>
  show Denotes N.val.types x.name.val from
    (a.suffix.types_eq.symm.trans (fresh_admitted_types b.files.extension batch C N.val N.property)) ▸ h x

open CrossTarget.Scheduled Development in
theorem pinned_linked {target reg fs} (b : Build target reg w fs) (a : Site b.world)
    (i : Reconstruction.Whole.Installation contract a.install.extension a.scope a.decl a.pub)
    (h : law i) (batch : installs b.files.extension = true) C (N : (linked b pinned C).Model) :
    meaning i (N.val.reduct a.suffix.hom) := by
  rw [((installed_models b.files.extension C batch N.val).mp N.property).2, runtime_reduct]
  exact h

/-- Check the actual header and transition under the containing policy.
The prepared type equality suffices even if other rules own declarations. -/
@[expose] def reader (p : Prepared t) {r : Rules} : Reconstruction.Whole.InstallReaderAt law (some r) p.types :=
  fun {_ s d pub} _ hd i => (header? i.extension s d pub).map fun h =>
    ⟨h.installation, prepared p hd h.installation⟩

end Silmaril.Logic.Lem.Standard.Denotation.Whole.NumTypes
