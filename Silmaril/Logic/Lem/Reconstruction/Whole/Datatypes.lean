module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Read
public import Silmaril.Logic.Lem.Standard.Thms
import Silmaril.Proofs.Logic.Lem.Reconstruction.Whole.Datatypes

/-! # Whole-source evidence from Standard's scoped datatype allocations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole.Datatypes
open Elaboration Datatype.Adapter

/-- A type group has no expression operands. Its complete original
headers and exact constructor publication still require an allocation. -/
def contract (g : Prepared) : Contract :=
  fun _ s d p _ => ∃ ds, d.val = .types ds ∧ ∃ a : Assigned g s ds, p = a.pub

/-- The constructor laws hold in the designated runtime after *every*
continuation. This does not constrain arbitrary primitive interpretations. -/
def law (g : Prepared) : Contract.Law (contract g) :=
  fun {w v _ s d p} _ => ∀ {z}, Extension v z → Declaration g w.frame s d p z.frame

def profile (g : Prepared) : Profile := { Profile.ordinary with install := contract g }

def alignment (g : Prepared) : Alignment (profile g) :=
  ⟨Alignment.ordinary.code, Alignment.ordinary.ok, law g⟩

theorem certificate {w v : World} {s l ds p g} (f : Extension w v)
    (h : Declaration g w.frame s ⟨l, .types ds⟩ p v.frame) :
    ∃ x : Installation (contract g) f s ⟨l, .types ds⟩ p, law g x := by
  obtain ⟨ds', e, a, pub, _⟩ := h.2.2
  exact ⟨⟨fun i => i.elim0, ⟨ds', e, a, pub⟩, fun i => i.elim0⟩, fun tail => h.after tail⟩

theorem standard_certificate {t w s l ds p} (a : Standard.Prepared t) (hr : w.rules = some a.rules)
    (i : CheckedInstallation w s ⟨l, .types ds⟩ p)
    (localPath : s.path ≠ ["Num"] ∧ s.path ≠ ["Machine_word"]) :
    ∃ x : Installation (contract a.groups) i.extension s ⟨l, .types ds⟩ p, law a.groups x :=
  certificate i.extension (Proofs.datatype a hr i localPath)

/-- Restrict automatic inversion to paths outside the two special
opaque-type modules. Other readers may use `certificate` directly. -/
def reader {t} (a : Standard.Prepared t) : Reader (alignment a.groups) (some a.rules) where
  expression := (Reader.ordinary (some a.rules)).expression
  install {_ s d _} hr i :=
    match d, i with
    | ⟨_, .types _⟩, i =>
      if ok : s.path ≠ ["Num"] ∧ s.path ≠ ["Machine_word"] then
        some ⟨standard_certificate a hr i ok⟩
      else none
    | _, _ => none

end Silmaril.Logic.Lem.Reconstruction.Whole.Datatypes
