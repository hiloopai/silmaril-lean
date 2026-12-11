module

public import tests.lem.standard.Logical
public import tests.lem.library.words.Logical
public import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
public import Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Ordered

/-! # Shared link-only supplements for original Lem source closures -/

@[expose] public section
namespace Silmaril.Logic.Lem.Tests.Supplements
open Elaboration Library Library.Lists Indreln.Source.Comparison

def outside : Unfoldr.Outside := fun _ _ _ _ => []

-- Never call the interpreter-only foreign or mathematical operations.
@[extern "lem_test_no_unfoldr_evaluator"]
def unfoldSeed (prior : List Core.TypeCtor) (D : Core.TypeModel)
    (δ : Core.TyEnv 2) (f : Recursion.Unfold.State δ → @Core.Val 2 D δ Recursion.Unfold.output)
    (x : Recursion.Unfold.State δ) : List (Recursion.Unfold.Item δ) :=
  Unfoldr.table outside prior D δ f x

def guarded : Unfoldr.Supply outside := ⟨unfoldSeed, rfl⟩

def extras (t : Surface.Target) (paths : List String) : List String :=
  (if paths.contains "library/list_extra.lem" then ["unfoldr"] else []) ++
  (if paths.contains "library/machine_word.lem" then ["widths"] else []) ++
  (if t == .hol && paths.contains "library/set_extra.lem" then ["orderedARB"] else [])

def options (add : List String) {t} (base : Lem.Standard.Profile t) (words : Word.Configuration) :=
  if add.contains "widths" then {base with words? := some words} else base

def profile (t : Surface.Target) (paths : List String) :=
  options (extras t paths) (Tests.Standard.mathematical t) Tests.Words.release

theorem profile_eq (t : Surface.Target) (paths : List String) :
    profile t paths = options (extras t paths) (Lem.Standard.mathematical t) Word.Configuration.release := by
  unfold profile
  rw [Tests.Standard.mathematical_eq, Tests.Words.release_eq]

def arb : Collections.Ordered.Arbitrary := fun _ _ _ => []

def ordered (p : Lem.Standard.Prepared .hol) : Setup .hol :=
  let i := Component.refl (Collections.Ordered.policy p arb) (D := p.types)
  ⟨p, _, Setup.orderedBase p arb i, none, (Collections.Ordered.adapter p arb).hooks,
    Setup.ordered_onRelations p arb i⟩

/-- The original priority order for every combination of supplements.
Retain the actual inclusion of Standard to project its class logs. -/
def setup (add : List String) (u : Unfoldr.Supply outside) :
    (t : Surface.Target) → Lem.Standard.Prepared t → Setup t
  | .hol, p =>
    if add.contains "orderedARB" then
      if add.contains "unfoldr" then .overOrdered p arb (Unfoldr.adapterWith u .hol p.groups) rfl
      else ordered p
    else if add.contains "unfoldr" then .combined p (Unfoldr.adapterWith u .hol p.groups) rfl
    else .standard p
  | t, p =>
    if add.contains "unfoldr" then .combined p (Unfoldr.adapterWith u t p.groups) rfl
    else .standard p

theorem setup_prepared (add : List String) (u : Library.Lists.Unfoldr.Supply outside)
    (t : Surface.Target) (p : Lem.Standard.Prepared t) : (setup add u t p).prepared = p := by
  cases t <;> simp only [setup] <;> split <;> first | rfl | (split <;> rfl)

theorem words_eq (paths : List String) : (profile .hol paths).words? = (profile .isabelle paths).words? := by
  simp only [profile_eq, options, extras]
  split <;> split <;> split <;> rfl

/-- Keep an adapter usable under larger policies, tied to the exact
hooks of the original setup. -/
structure Composable {t} (cfg : Setup t) where
  adapter : Elaboration.Adapter cfg.rules cfg.prepared.types
  exactHooks : adapter.hooks = cfg.hooks

/-- Recover the adapters from the existing dispatch. No choice of
supplement, priority, carrier, or arbitrary value is made here. -/
def composable (add : List String) (u : Unfoldr.Supply outside)
    (t : Surface.Target) (p : Lem.Standard.Prepared t) :
    Composable (setup add u t p) := by
  unfold setup
  split
  · split <;> split
    · exact ⟨(Unfoldr.adapterWith u .hol _).combine (Collections.Ordered.adapter _ arb) rfl, rfl⟩
    · exact ⟨Collections.Ordered.adapter _ arb, rfl⟩
    · exact ⟨(Unfoldr.adapterWith u .hol _).combine (Lem.Standard.Prepared.adapter _) rfl, rfl⟩
    · exact ⟨Lem.Standard.Prepared.adapter _, rfl⟩
  · split
    · exact ⟨(Unfoldr.adapterWith u t _).combine (Lem.Standard.Prepared.adapter _) rfl, rfl⟩
    · exact ⟨Lem.Standard.Prepared.adapter _, rfl⟩

end Silmaril.Logic.Lem.Tests.Supplements
