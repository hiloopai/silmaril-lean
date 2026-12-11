module

public import Silmaril.Logic.Lem.Numeric.Class.Whole.Models
public import Silmaril.Logic.Lem.Reconstruction.Whole.Bundle
public import Silmaril.Logic.Lem.Numeric.Class.Whole.Factory
import Silmaril.Proofs.Logic.Lem.Numeric.Class.Whole.Factory

/-! # Whole installations with concrete numeric instance methods -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class.Whole
open Elaboration (World Extension Scope Publication)
open Reconstruction.Whole (Contract InstallReader InstallReaderAt)
variable {t : Surface.Target}

namespace Factory
variable {a : Standard.Prepared t} {w v : World} {f : Extension w v}
  {s : Scope} {d : Surface.Decl} {pub : Publication} {hr : w.rules = some (policy a)} {hd : w.types = a.types}

theorem Table.once (g : Table a hr hd f s d pub) (j : g.original.cls.Index) :
    ∃! i, (g.rows i).slot = j := by
  obtain ⟨i, hi⟩ := g.covers j
  exact ⟨i, hi, fun k hk => g.unique k i (hk.trans hi.symm)⟩

theorem Row.lowers {c xs i} (x : Row a hr hd s d c xs i) :
    Elaboration.Lowers w s.visible [] x.method.operand.locals x.method.operand.ctx x.bind.body.val x.method.operand.type
      (x.method.operand.tree.emit (Expressions.Local.code a w s.visible [] hr hd)).erase :=
  x.method.operand.tree.lowers (Expressions.Local.licensed a w s.visible [] hr hd) x.method.meets

theorem Table.agrees (g : Table a hr hd f s d pub) : g.Agrees :=
  Proofs.agrees g

theorem Table.matches (g : Table a hr hd f s d pub) : law a g.installation :=
  ⟨f.runtime_reduct, hr, hd, g, rfl, g.agrees⟩

def install (a : Standard.Prepared t) (fuel := 512) : InstallReaderAt (law a) (some (policy a)) a.types :=
  fun {_ s d pub} hr hd i => (table? a hr hd s d pub fuel i.extension).map fun g =>
    ⟨g.installation, g.matches⟩

variable (g : Table a hr hd f s d pub)
  (P : Development.InstallPolicy) (C : Development.Contract w.frag)
  {z : World} (tail : Extension v z) (N : Core.Interpretation z.frag)
  (ok : N ∈ (Development.follow P (f.comp tail) C).admitted)

include g in
theorem Table.bijective : Function.Bijective (Development.inclusion P f C).reduct := by
  have pure {k q b} (h : Classes.Reconstruction.Declarations.Added w k q b f) :
      Development.installs f = false := by cases h; rfl
  exact Development.no_install_bijective P f C (pure g.added)

include ok in
theorem Table.equation : g.Equation tail N :=
  Proofs.equation g P C tail N ok

include ok in
theorem Table.denotes (basis : (language a hr hd).Basis s.visible (N.reduct (f.comp tail).hom))
    (ops : Classes.Reconstruction.Declarations.Builtins w (N.reduct (f.comp tail).hom)) :
    g.Denotes tail N basis :=
  Proofs.denotes g P C tail N ok basis ops

end Factory

/-- Compose with further install readers without changing the expression
profile. An instance is covered only after all its fields have readings. -/
def withInstances (a : Standard.Prepared t) (fuel := 512) :
    InstallReaderAt (Contract.Law.union (law a) (Factory.law a)) (some (policy a)) a.types :=
  InstallReaderAt.union (InstallReader.atTypes (install a) _) (Factory.install a fuel)

def bundle (a : Standard.Prepared t) (fuel := 512) : Reconstruction.Whole.Bundle (some (policy a)) a.types :=
  .ofInstall (withInstances a fuel)

def reader (a : Standard.Prepared t) (fuel := 512) :=
  Expressions.reader a (bundle a fuel).install fuel

end Silmaril.Logic.Lem.Numeric.Class.Whole
