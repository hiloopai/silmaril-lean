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

theorem Represents.unique (p : Prepared t) {A B : HOL.Pointed} (h : Represents x A) (k : Represents x B) :
    A = B :=
  Proofs.unique p h k

theorem Represents.denotes_iff (h : Represents x T) (p : Prepared t) (D : TypeModel) :
    Denotes D x ↔ D.interpret (head x) = fun _ _ => T :=
  Proofs.denotes_iff h p D

theorem prepared (p : Prepared t) (hd : w.types = p.types)
    (i : Reconstruction.Whole.Installation contract f s d pub) : law i :=
  Proofs.prepared p hd i

theorem Header.typed (h : Header f s d pub) (ps : List String) :
    TypeIn (s.install pub d.val).visible ps (.app ⟨h.name, []⟩ []) (Scalar.atom ["Num"] h.name.val) :=
  .named h.visible.1 rfl rfl (fun i => i.elim0)

/-- Check the actual header and transition under the containing policy.
The prepared type equality suffices even if other rules own declarations. -/
@[expose] def reader (p : Prepared t) {r : Rules} : Reconstruction.Whole.InstallReaderAt law (some r) p.types :=
  fun {_ s d pub} _ hd i => (header? i.extension s d pub).map fun h =>
    ⟨h.installation, prepared p hd h.installation⟩

end Silmaril.Logic.Lem.Standard.Denotation.Whole.NumTypes
