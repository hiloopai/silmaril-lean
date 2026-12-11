module

public import Silmaril.Logic.Lem.Datatype.Nested.Source
public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Scope

/-! # Installing an iterated unary variant at its source declaration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Link
open Core Elaboration

def dimensions (L : Layout) := List.ofFn fun c => List.ofFn (L.depth c)

variable {path : Key} {E : Source.Env} {d : Surface.TypeDef}

def publication (b : Declaration path E d) : Publication :=
  Adapter.typePublication path b.scope [d] (Adapter.constructorNames [d]) []

/-- No constructor casts in lookup. Distinct tags remain distinct
even when two curried schemes happen to be equal. -/
def named (S : Family) : Fragment := ⟨fun t => {c : S.Tag // S.scheme c = t}⟩

def resolve (b : Declaration path E d) (k : Key) : Option b.family.Tag :=
  (List.finRange b.family.layout.count).find? fun c => b.key c == k

def names (b : Declaration path E d) (k : Key) : Option (Entry (named b.family)) :=
  (resolve b k).map fun c => ⟨b.family.scheme c, ⟨c, rfl⟩⟩

def reference {S : Family} {D : TypeModel} (h : S.Realizes D) : @Model D (named S) :=
  fun _ c => c.property ▸ (fun δ => h.ctor δ c.val)

def Exposes (v : Frame) (b : Declaration path E d) : Prop :=
  ∃ h : b.family.Realizes v.types, ∀ c, ∃ z : v.frag.Const (b.family.scheme c),
    v.lookup (b.key c) = some ⟨_, z⟩ ∧ ∀ δ, v.runtime _ z δ = h.ctor δ c

def Formed (S : Family) (ledger : Source.Env) (s : Scope) (d : Surface.TypeDef) :=
  {b : Checked s.path (Adapter.environment ledger s.visible [d]) d //
    b.val.family = S ∧ Adapter.availableTypes s [d] ∧ ∀ c, resolve b.val (b.val.key c) = some c}

def Installed (S : Family) (ledger : Source.Env) (s : Scope) (decl : Surface.Decl)
    (p : Publication) (v : Frame) : Prop :=
  ∃ d, decl.val = .types [d] ∧ ∃ b : Formed S ledger s d,
    p = publication b.val.val ∧ Exposes v b.val.val

def rules (S : Family) (ledger : Source.Env) (t : Surface.Target) : Rules :=
  { target := t, declaration := fun _ => Installed S ledger }

theorem installed (S : Family) (ledger : Source.Env) {t w s decl p}
    (i : CheckedInstallation w s decl p) (hr : w.rules = some (rules S ledger t)) :
    Installed S ledger s decl p i.world.frame := by
  obtain ⟨r, eq, h⟩ := i.justified
  cases Option.some.inj (eq.symm.trans hr)
  exact h.elim id fun ⟨_, impossible, _⟩ => impossible.elim

theorem key_of_names {b : Declaration path E d} {k z} (e : names b k = some z) :
    b.key z.2.val = k := by
  obtain ⟨c, ok, rfl⟩ := Option.map_eq_some_iff.mp e
  have selected := List.find?_some (show (List.finRange _).find? (fun i => b.key i == k) = some c from ok)
  exact beq_iff_eq.mp selected

def primitives (b : Declaration path E d) (w : World) (h : b.family.Realizes w.types)
    (fresh : ∀ c, (w.lookup (b.key c)).isNone) : Primitives w where
  frag := named b.family
  symbolEq := .ofDecidable (fun t => (inferInstance : DecidableEq {c // b.family.scheme c = t}))
  names := names b
  fresh k z e := (key_of_names e) ▸ Option.isNone_iff_eq_none.mp (fresh z.2.val)
  unique _ _ _ a b := (key_of_names a).symm.trans (key_of_names b)
  reference := reference h
  implementation := reference h
  correct := rfl
  abstractModel := fun [_] s _ δ => (s.body.denote δ).point

end Silmaril.Logic.Lem.Datatype.Nested.Link
