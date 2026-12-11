module

public import Silmaril.Logic.Lem.Library.Word.Installation.Read
public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Defs
public import Silmaril.Logic.Lem.Library.Word.Correspondence
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Thms
import Silmaril.Proofs.Logic.Lem.Library.Word.Installation.Value

/-! # Meaning of word type and value headers in Whole source reconstruction -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Installation
open Core Elaboration Development CrossTarget.Scheduled
open Standard.Denotation
variable {t : Surface.Target} {p : Standard.Prepared t} {r : Rules} {inc : Component p.rules r p.types}
    {w v : World} {f : Extension w v} {s : Scope} {d : Surface.Decl} {pub : Publication}

theorem Carrier.realized (a : Carrier p f s d pub) : a.Agrees w.types := Proofs.carrier a

theorem Binding.saved (b : Binding p inc f s d pub) :
    w.lookup b.op.key = none ∧ installs f = false ∧
    Stored v b.op.key (s := b.op.scheme) (b.op.body.map ((inclusion p inc b.on b.types).comp f.hom)) ∧
    b.op.Realized p.backend (Standard.wordProfile p.size) p.types v.frame := Proofs.saved b

theorem Binding.recorded (b : Binding p inc f s d pub) {o : SizeOp} (op : b.op = .sized o) :
    SizeHeader s (Classes.Reconstruction.Declarations.prior (p.classes.trans inc) b.on s) o d.val ∧
    Classes.Reconstruction.Declarations.Recorded (p.classes.trans inc) b.on f (.definition o.key o.qualified) :=
  Proofs.recorded b op

/-- Neither kind of header introduces any new independent primitive inputs. -/
theorem noBatch (x : Reconstruction.Whole.Installation (contract p inc) f s d pub) : installs f = false := by
  rcases x.authorized.2 with ⟨⟨a⟩⟩ | ⟨⟨b⟩⟩
  · exact a.identity.preserves.2.1
  · exact b.saved.2.1

open Standard.VerifiedTargets Development.Target in
/-- Every preceding model extends under any primitive policy, even on
different carriers. The input table of this job is uniquely determined. -/
theorem assignment (x : Reconstruction.Whole.Installation (contract p inc) f s d pub)
    (P : InstallPolicy) (C : Development.Contract w.frag) (M : (Development.Signature.mk w C).Model) :
    ∃! I : Interpretation (Imports f), permitted P f C I ∧ (restore f I).reduct f.hom = M.val :=
  Whole.assignment P f C (no_install_bijective P f C (noBatch x)) M

theorem valid (P : InstallPolicy) : Whole.Meaning.Valid (meaning p inc) P := by
  intro w v f s d pub x
  exact (Whole.input_iff x).mpr fun C N h =>
    ⟨fun a => ⟨a.identity.preserves.1, a.realized, a.identity.preserves.2.2 N⟩,
     fun b => ⟨b.saved.2.2.2, Proofs.agrees b P C h⟩⟩

variable (p inc)

@[expose] def law : Reconstruction.Whole.Contract.Law (contract p inc) :=
  fun x => ∀ P, Whole.inputLaw P (meaning p inc) x

/-- Compose using `Reconstruction.Whole.Bundle.ofInstall`. The actual
transition is checked even when another component handled this job. -/
@[expose] def reader : Reconstruction.Whole.InstallReaderAt (law p inc) (some r) p.types :=
  fun {_ s d pub} on hd i =>
    (carrier? p hd s d pub i.extension).map (fun a => ⟨a.installation inc on, fun P => valid P _⟩) <|>
    (binding? p inc on hd s d pub i.extension).map (fun b => ⟨b.installation, fun P => valid P _⟩)

variable {p inc}

/-- The designated value survives the entire suffix. In any admitted
final model, lookup denotes the precise incoming slot at all type and
term arguments, without fixing the rest of the table. -/
theorem linked {reg fs} (b : Build t reg w fs) (z : Site b.world) (occurs : z ∈ sites b.files)
    (a : Binding p inc z.install.extension z.scope z.decl z.pub)
    (P : InstallPolicy) (C : Development.Contract w.frag) (N : (Development.linked b P C).Model) :
    a.op.Realized p.backend (Standard.wordProfile p.size) p.types b.world.frame ∧
    ∃ c, b.world.lookup a.op.key = some ⟨a.op.scheme, c⟩ ∧
      N.val.terms _ c = (N.val.reduct z.through.hom).terms _ a.slot := by
  obtain ⟨ref, c, hit, eq⟩ := (Whole.site_admitted z occurs a.installation (valid P _) C N).2 a
  exact ⟨ref.map z.suffix, z.suffix.hom _ c, z.suffix.lookup hit, eq⟩

end Silmaril.Logic.Lem.Library.Word.Installation
