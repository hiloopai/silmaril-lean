module

public import Silmaril.Logic.Lem.Library.Numbers.Sites.Thms
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Inactive.Whole

/-! # Type-only Num_extra specifications in the selected target -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Denotation.Whole.NumExtra
open Core Elaboration Library.Numbers
open Elaboration.Unavailable.Inactive (competing)
open Elaboration.Unavailable.Inactive.Whole (Unchanged unchanged?)
open Reconstruction.Whole (Contract InstallReaderAt operands)

/-- Authorize only a missing entry of the existing numerical catalogue.
A later selected implementation or printer must not be skipped. -/
structure Header (t : Surface.Target) {w v : World} (f : Extension w v) (s : Scope)
    (d : Surface.Decl) (pub : Publication) where
  name : Surface.Name
  ty : Surface.Scheme
  result : Ty 0
  written : d.val = .spec name none ty
  missing : Sites.unavailable t (s.key name.val) = some result
  typed : SpecifiesIn s.visible ty ⟨[], result⟩
  published : pub = Sites.missingSite name.val result
  free : s.available name.val
  vacant : w.vacant (s.key name.val)
  rest : ∀ decl ∈ s.remaining.tail, ¬ competing t [name.val] decl
  unchanged : Unchanged f

variable {t : Surface.Target} {w v : World} {f : Extension w v} {s : Scope}
  {d : Surface.Decl} {pub : Publication}

def header? (t : Surface.Target) (f : Extension w v) (s : Scope) (d : Surface.Decl)
    (pub : Publication) : Option (Header t f s d pub) :=
  match src : d.val with
  | .spec x none ty =>
    match missing : Sites.unavailable t (s.key x.val) with
    | none => none
    | some a => do
      let ⟨same⟩ ← unchanged? f
      if ok : pub = Sites.missingSite x.val a ∧ s.available x.val ∧ w.vacant (s.key x.val) ∧
          s.remaining.tail.any (competing t [x.val]) = false then
        let ⟨valid⟩ ← (Unavailable.validate t s d pub).toOption
        have effect := valid (by rw [ok.1]; rfl)
        have typed := Unavailable.Inactive.Whole.typed (n := x) (a := none) (t := t) (by rwa [src, ok.1] at effect)
        return ⟨x, ty, a, src, missing, typed, ok.1, ok.2.1, ok.2.2.1, List.any_eq_false.mp ok.2.2.2, same⟩
      else none
  | _ => none

def contract (t : Surface.Target) : Contract :=
  fun f s d pub _ => Nonempty (Header t f s d pub)

def Header.installation (h : Header t f s d pub) : Reconstruction.Whole.Installation (contract t) f s d pub :=
  have no : (operands d.val).length = 0 := by rw [h.written]; rfl
  ⟨fun j => (j.cast no).elim0, ⟨h⟩, fun j => (j.cast no).elim0⟩

/-- No callable publications, new primitive assignments or change of
interpretation. This holds even for models with different carriers. -/
def law (t : Surface.Target) : Contract.Law (contract t) :=
  fun {w v f _ _ pub} _ => pub.values = [] ∧ pub.families = [] ∧ v = w ∧
    Development.installs f = false ∧ ∀ N : Interpretation v.frag, HEq (N.reduct f.hom) N

end Silmaril.Logic.Lem.Standard.Denotation.Whole.NumExtra
