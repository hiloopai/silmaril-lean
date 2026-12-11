module

public import Silmaril.Logic.Lem.Indreln.Source.Separate.Model
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Separate.Symbols

/-! # Install one Lem witness group at its original declaration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate

open Core
open Elaboration (World Scope Entry Rules Component Check reject)
variable {f : Family} {w : World} {s : Scope} {rs : List Surface.Relation} {cs : List Surface.Rule}

namespace Group
variable (g : Group f w s rs cs) (C : f.Codec w.types) (Q : Adapter.Full w.types) (ha : g.Advertised)

theorem lookup (ha : g.Advertised) (c : Entry g.fragment) :
    g.table.lookup (g.key c) = some c := Proofs.lookup g ha c

theorem key_eq {k c} (h : g.table.lookup k = some c) : g.key c = k := Proofs.key g h

theorem name_injective (ha : g.Advertised) : Function.Injective g.name := Proofs.injective g ha

theorem member (c : Entry g.fragment) : c ∈ g.symbols := Proofs.all_symbols g c

def package : Elaboration.Primitives w where
  frag := g.fragment
  symbolEq := .ofDecidable fun ty x y =>
    if h : g.name ⟨ty, x⟩ = g.name ⟨ty, y⟩ then
      isTrue (eq_of_heq (Sigma.mk.inj (g.name_injective ha h)).2)
    else isFalse fun e => h (by rw [e])
  names := let tbl := g.table; fun k => tbl.lookup k
  fresh _ c h := (g.key_eq h) ▸
    Option.isNone_iff_eq_none.mp (ha.2.2.2 _ (List.mem_map_of_mem (g.member c)))
  unique _ _ _ h e := (g.key_eq h).symm.trans (g.key_eq e)
  reference := g.model C Q
  implementation := g.model C Q
  correct := rfl
  abstractModel := fun [_] ty _ δ => (ty.body.denote δ).point

theorem installed (c : Entry g.fragment) :
    (w.install (g.package C Q ha)).lookup (g.key c) = some (c.map Hom.right) := by
  simp only [World.install, World.batch, package, lookup g ha]

theorem represents_install : g.Represents C Q (w.install (g.package C Q ha)).frame :=
  ⟨rfl, Hom.id _, rfl, g.installed C Q ha⟩

end Group

variable {T : TypeModel} {t : Surface.Target} {r : Rules}

/-- Fix the codec for *all* sites in this family. Bodies and identities
are checked in the current frame, never in the allocation environment. -/
def policy (t : Surface.Target) (C : f.Codec T) : Rules where
  target := t
  declaration before s d pub v :=
    ∃ (ts : Surface.Targets) (rs : List Surface.Relation) (cs : List Surface.Rule)
      (w : World) (ht : w.types = T) (g : Group f w s rs cs) (Q : Adapter.Full w.types),
      d.val = .relations ts rs cs ∧ Elaboration.selected t ts ∧ before = w.frame ∧
      pub = Adapter.publication s rs cs ∧ g.Advertised ∧ g.Represents (ht.symm ▸ C) Q v

def install (C : f.Codec T) (hp : (policy t C).Included r) (hr : w.rules = some r) (hd : w.types = T)
    (s : Scope) (d : Surface.Decl) (pub : Elaboration.Publication) (hook : Elaboration.GroupExpressionHook w)
    (Q : Adapter.Full w.types) (hints : Surface.Rule → Option Surface.Ty) :
    Check (Elaboration.Installation w s d pub) :=
  match eq : d.val with
  | .relations ts ms cs =>
    (check f w s ms cs d.span hook hints).bind fun g =>
    if h : Elaboration.selected t ts ∧ pub = Adapter.publication s ms cs ∧ g.Advertised ∧
        w.compatibleNames (fun k => g.table.lookup k) then
      let localC := hd.symm ▸ C
      let p := g.package localC Q h.2.2.1
      have rep : g.Represents localC Q (w.install p).frame :=
        g.represents_install localC Q h.2.2.1
      .ok ⟨w.install p, .install w p (by simp [hr]), r, hr, hp.2.2.1 _ _ _ _ _
        ⟨ts, ms, cs, w, hd, g, Q, eq, h.1, rfl, h.2.1, h.2.2.1, rep⟩⟩
    else reject d.span "inactive or conflicting separate witness group"
  | _ => reject d.span "expected inductive declaration"

/-- Predicate-only declarations and other modules retain their existing
policies. A failure at a selected witnessed site is final. -/
def extend (C : f.Codec T) (Q : Adapter.Full T) (hints : Surface.Rule → Option Surface.Ty)
    (base : Elaboration.Adapter r T) : Elaboration.Adapter ((policy r.target C).union r rfl) T :=
  fun _ inc =>
    let hp := ((Component.left (a := policy r.target C) (b := r) rfl).trans inc).rules
    let old := base _ ((Component.right (a := policy r.target C) (b := r) rfl).trans inc)
    let new : Elaboration.Hooks _ T := {
      install := fun w hr hd s d pub _ =>
        match d.val with
        | .relations _ ms _ =>
          if s.path == f.path && generates ms then
            some (install C hp hr hd s d pub (old.runGroup w hr hd) (hd.symm ▸ Q) hints)
          else none
        | _ => none }
    new.orElse old

end Silmaril.Logic.Lem.Indreln.Source.Separate
