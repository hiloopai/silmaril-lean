module

public import Silmaril.Logic.Lem.Reconstruction.Language.Scopes
public import Silmaril.Logic.Lem.Reconstruction.Language.Datatypes
public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Checkers
public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Defs
public import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Defs

/-! # Closed declaration rules for Lem's atomic installations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration

/-- A parameter supplied by the environment. It can only originate
at a written signature. The ASCII spelling denotes the same identity. -/
def inputPub (s : Scope) (x : String) (ascii : Option String) : Publication :=
  {values := [x], aliases := ascii.toList.map (·, s.key x)}

/-- The conclusion fixes both the layout publication and the
successor signature store. No client-supplied rule is available. -/
inductive Header (t : Surface.Target) (g : Store) (s : Scope) :
    (d : Surface.Decl) → Publication → Store → Plan d → Type 1 where
  | input {l x ascii ty} (sig : Signature) :
      SpecifiesIn s.visible ty sig → g.Vacant (s.key x.val) →
      s.available x.val → s.validAlias x.val ascii →
      Header t g s ⟨l, .spec x ascii ty⟩ (inputPub s x.val ascii)
        (g.add [(s.key x.val, sig.scheme)]) (Plan.empty _ rfl)
  | types {l ds} (a : Datatypes.Group g s ds) :
      Header t g s ⟨l, .types ds⟩ a.pub a.publish (Plan.empty _ rfl)
  | groups {d p u plan} : Groups.Rule t g s d p u plan → Header t g s d p u plan
  | rigidModes {l ts ms rs} (h : Groups.Relations g s ms rs) (m : Groups.Relations.Rigid.Modes h) :
      selected t ts = true → Header t g s ⟨l, .relations ts ms rs⟩ m.publication m.publish h.plan
  | rigidCheckers {l ts ms rs} (h : Groups.Relations g s ms rs) (m : Groups.Relations.Rigid.Checkers h) :
      selected t ts = true → Header t g s ⟨l, .relations ts ms rs⟩ m.publication m.publish h.plan
  | qualified {d p u plan} : Qualified.Rule t g s d p u plan → Header t g s d p u plan
  | settings {d p u plan} : Settings.Rule t g s d p u plan → Header t g s d p u plan

def Installs (t : Surface.Target) (g : Store) (s : Scope) (d : Surface.Decl)
    (p : Publication) (u : Store) : Prop :=
  ∃ plan, Nonempty (Header t g s d p u plan) ∧ plan.Judges g s

structure Installed (t : Surface.Target) (g : Store) (s : Scope) (d : Surface.Decl)
    (p : Publication) (u : Store) where
  plan : Plan d
  header : Header t g s d p u plan
  terms : plan.Terms g s

variable {t : Surface.Target} {g u : Store} {s : Scope} {d : Surface.Decl} {p : Publication}

theorem installs_iff : Installs t g s d p u ↔ Nonempty (Installed t g s d p u) := by
  constructor
  · rintro ⟨q, ⟨h⟩, ok⟩; obtain ⟨ts⟩ := Plan.judges_iff.mp ok; exact ⟨⟨q, h, ts⟩⟩
  · rintro ⟨a⟩; exact ⟨a.plan, ⟨a.header⟩, Plan.judges_iff.mpr ⟨a.terms⟩⟩

end Silmaril.Logic.Lem.Reconstruction.Language
