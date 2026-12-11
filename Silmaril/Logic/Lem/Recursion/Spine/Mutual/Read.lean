module

public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Written
public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Portable
public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Selection
public import Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written.Read
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Mutual.Recovery

/-! # Recover a curried batch and all its operands under a containing policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Mutual.Written
open Core Elaboration Reconstruction
open Standard.Denotation.Whole (inputLaw pinned_input_iff)
open Unfold.Written.Local (Selector Owns)
variable {w v : World} {t : Surface.Target} {s : Scope} {bs : List Source.Binding}
  {span : Surface.Span} {ts : Surface.Targets} {pub : Publication}

theorem covered (o : Origin w s t bs) {b} (h : b ∈ bs) : Nonempty (At o b) :=
  Proofs.covered o h

theorem Reading.operand (g : Reading t w v s bs) (i) (ν : (g.plan (span := span) (ts := ts) i).Index) :
    HEq (g.trees i ν) (g.job (Source.Written.position i)).operand.body.tree := by
  unfold Reading.trees
  exact (cast_heq _ _).trans (cast_heq _ _)

theorem Reading.describes (g : Reading t w v s bs) : g.Describes (Development.runtime v) :=
  Proofs.describes g

theorem Reading.pinned (g : Reading t w v s bs) (f : Extension w v) (sel : selected t ts)
    (batch : Development.installs f) :
    inputLaw Development.pinned (meaning t) (g.installation (span := span) f sel) :=
  (pinned_input_iff _ batch).mpr (.group g sel (Development.runtime_reduct f) g.describes)

theorem recovery (law : (rules t).declaration w.frame s (Source.Written.decl span ts bs) pub v.frame) :
    selected t ts ∧ pub = {values := names bs} ∧ Nonempty (Reading t w v s bs) :=
  Proofs.recovery law

variable {r : Elaboration.Rules} {e : t = r.target}

theorem authorized (on : w.rules = some ((rules t).union r e)) (many : multiple bs)
    (other : Owns r w.frame s (Source.Written.decl span ts bs) pub v.frame)
    (absent : ∀ n ∈ pub.values, (v.frame.bodyAt (s.key n)).isNone)
    (auth : Authorized w v s (Source.Written.decl span ts bs) pub) :
    (rules t).declaration w.frame s (Source.Written.decl span ts bs) pub v.frame :=
  Proofs.authorized on many other absent auth

theorem ready (f : Extension w v) (batch : Development.installs f)
    (law : (rules t).declaration w.frame s (Source.Written.decl span ts bs) pub v.frame) :
    ∃ x : Whole.Installation (Contract t) f s (Source.Written.decl span ts bs) pub,
      inputLaw Development.pinned (meaning t) x := by
  obtain ⟨sel, rfl, ⟨g⟩⟩ := recovery law
  exact ⟨g.installation f sel, g.pinned f sel batch⟩

def reader (other : Selector r) (eq : t = r.target) :
    Whole.InstallReader (inputLaw Development.pinned (meaning t)) (some ((rules t).union r eq)) :=
  fun {w s d p} hr i => match d, i with
    | ⟨loc, .value (.recursive ts bs)⟩, i => do
      if h : multiple bs ∧ Development.installs i.extension ∧ ∀ n ∈ p.values, (i.world.frame.bodyAt (s.key n)).isNone then
        let ⟨owner⟩ ← other w.frame s loc ts bs p i.world.frame
        return ⟨ready i.extension h.2.1 (authorized hr h.1 owner h.2.2 i.justified)⟩
      else none
    | _, _ => none

/-- A containing reader may still recover imported unary and singleton jobs. -/
def selector (t : Surface.Target) : Selector (rules t) := fun _ _ _ _ bs _ _ =>
  if h : multiple bs then none
  else some ⟨fun ⟨_, _, _, o, _⟩ => (h o.many).elim, fun _ a => a.elim⟩

def bundle (p : Standard.Prepared t) : Whole.Bundle (some ((rules t).union p.rules rfl)) p.types :=
  let std := Selector.global (.standard p)
  let mine := Whole.Bundle.ofInstall (Whole.InstallReader.atTypes (reader (t := t) std rfl) p.types)
  let ordinary := Unfold.Written.Local.bundle ((selector t).union std rfl) p.types
  let saved := Spine.Clauses.Written.bundle p (Component.right (a := rules t) (b := p.rules) rfl) (adapter p).hooks
  (mine.union ordinary).union saved

end Silmaril.Logic.Lem.Recursion.Spine.Mutual.Written
