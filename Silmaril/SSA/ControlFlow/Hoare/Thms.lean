module

public import Silmaril.SSA.ControlFlow.Hoare.Defs
public import Silmaril.SSA.ControlFlow.Thms
import Silmaril.Proofs.SSA.ControlFlow.Hoare

public section
namespace Silmaril.SSA.ControlFlow.Window
open Silmaril.Logic.Hoare.Fragment
open Silmaril.Semantics.Region

variable {S L E H Y : Type*}

theorem liberal_iff (w : Window S L E H Y) (s : w.Start) (q : Y → Prop) :
    (w.behavior s).liberal q ↔ w.pre q s.val :=
  Proofs.SSA.ControlFlow.Hoare.liberal_iff w s q

theorem progress_iff (w : Window S L E H Y) (s : w.Start) :
    (w.behavior s).progress ↔ Finishes w.system w.support s.val :=
  Proofs.SSA.ControlFlow.Hoare.progress_iff w s

theorem total_iff (w : Window S L E H Y) (s : w.Start) (q : Y → Prop) :
    (w.behavior s).total q ↔ w.pre q s.val ∧ Finishes w.system w.support s.val :=
  Proofs.SSA.ControlFlow.Hoare.total_iff w s q

end Silmaril.SSA.ControlFlow.Window
