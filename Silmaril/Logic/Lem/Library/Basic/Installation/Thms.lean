module

public import Silmaril.Logic.Lem.Library.Basic.Installation.Defs
public import Silmaril.Logic.Lem.Development.Targets.Equations.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Read
import Silmaril.Proofs.Logic.Lem.Library.Basic.Installation.Value

/-! # Primitive inputs for structural equality and the type-only pair comparison -/

public section
namespace Silmaril.Logic.Lem.Library.Basic.Installation
open Core Elaboration Development CrossTarget.Scheduled Standard.Denotation
variable {w v : World} {f : Extension w v} {s : Scope} {d : Surface.Decl} {p : Publication}

/-- Recover the original policy without inverting the containing one. -/
theorem Pair.declaration {t} (x : Reconstruction.Whole.Installation (Pair.contract t) f s d p)
    (h : Pair.law t x) : (rules t).declaration w.frame s d p v.frame :=
  Proofs.pairRule x h

theorem Binding.reference (a : Binding f s d p) (δ : TyEnv 1) (x y : (δ 0).carrier) :
    a.probe (runtime w) δ x y = true ↔ x = y :=
  Proofs.reference a δ x y

theorem Binding.agrees_of_full (a : Binding f s d p) (N : Interpretation w.frag)
    (h : (N.reduct a.quantifier).terms = @Indreln.Compile.quantifierModel N.types) : a.agrees N :=
  Proofs.full a N h

theorem valid (P : InstallPolicy) : Whole.Meaning.Valid meaning P := Proofs.valid P

@[expose] def reader {t r} (p : Standard.Prepared t) (inc : Component p.rules r p.types) (P : InstallPolicy) :
    Reconstruction.Whole.InstallReaderAt (Whole.inputLaw P meaning) (some r) p.types :=
  fun hr hd i => (atInstallation? p inc hr hd i).map fun a => ⟨a.installation, valid P _⟩

variable {t : Surface.Target} {reg : Registry} {fs : List Surface.File}
    (b : Build t reg w fs) {z : Site b.world} (mem : z ∈ sites b.files)
    (a : Binding z.install.extension z.scope z.decl z.pub)

include mem in
/-- The checked signature remains in the registry even after shadowing. -/
theorem Pair.recorded (x : Reconstruction.Whole.Installation (Pair.contract t)
    z.install.extension z.scope z.decl z.pub) :
    ∃ sig, sig.scheme = Op.pairBy.scheme ∧ (Op.pairBy.key, sig) ∈ b.exports.unavailable :=
  Proofs.recorded b mem x

include mem in
/-- No ordinary or numeric implementation in any prefix of a separated build. -/
theorem Pair.absent (x : Reconstruction.Whole.Installation (Pair.contract t)
    z.install.extension z.scope z.decl z.pub) (sep : b.separated) (prior : Extension v b.world) :
    v.lookup Op.pairBy.key = none ∧ v.familyAt Op.pairBy.key = none := by
  obtain ⟨_, _, issued⟩ := Pair.recorded b mem x
  exact b.noImplementation sep issued prior

include mem a in
/-- The designated model realizes equality, even on function spaces. -/
theorem designated : Op.structural.Realized b.world.frame :=
  Proofs.designated b mem a

include mem in
theorem linked_iff (P : InstallPolicy) (C : Contract w.frag) {N : Interpretation b.world.frag}
    (h : N ∈ (follow P b.files.extension C).admitted) (data : HasData b.world N) :
    Correct b.world N ↔ a.agrees (N.reduct z.through.hom) :=
  Proofs.linked b mem a P C h data

universe u v
open Development.Target in
include mem in
/-- At an actual occurrence, defining equations and standard data
suffice for the equivalence. Other uses of quantification may vary. -/
theorem target_iff {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}}
    {k : Silmaril.Inst.Comorphism Core.institution B} (E : EquationCompiler k)
    (X : B.Mod (k.sig b.world.frag)) (eqs : E.Solves b.files.extension X)
    (data : HasData b.world (k.mod _ X)) :
    Correct b.world (k.mod _ X) ↔ a.agrees ((k.mod _ X).reduct z.through.hom) :=
  Proofs.target b mem a E X eqs data

end Silmaril.Logic.Lem.Library.Basic.Installation
