module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Defs

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView
open Iris Iris.Algebra Iris.Std Iris.Std.PartialMap Iris.BI ProofMode

variable {GF : BundledGFunctors} [Resource GF]
variable {name : GName} {kinds : Table} {tag : Sparse.NumericTag} {kind next : Kind}

local bi (IProp GF)

theorem lookup :
    ⊢ Authority (GF := GF) name kinds ∗ Fragment name tag kind -∗
      ⌜get? kinds tag = some kind⌝ ∗ Authority name kinds ∗ Fragment name tag kind := by
  unfold Authority Fragment
  iintro ⟨auth, frag⟩
  icombine auth frag gives %found
  iframe auth frag %found

private theorem private_fraction {kind : Kind} (h : kind ≠ .publicTag) :
    kind.fraction = .own 1 := by
  cases kind <;> simp_all [Kind.fraction]

theorem compatible_same_tag {other : Kind} :
    ⊢ Fragment (GF := GF) name tag kind -∗ Fragment name tag other -∗
      ⌜kind = .publicTag ∧ other = .publicTag⌝ := by
  by_cases first : kind = .publicTag
  · by_cases second : other = .publicTag
    · iintro _ _
      ipureintro
      exact ⟨first, second⟩
    · unfold Fragment
      rw [private_fraction second]
      iintro first second
      ihave %ne := ghost_map_elem_ne name tag tag kind.fraction other kind $$ second first
      ipureintro
      exact (ne rfl).elim
  · unfold Fragment
    rw [private_fraction first]
    iintro first second
    ihave %ne := ghost_map_elem_ne name tag tag other.fraction kind other $$ first second
    ipureintro
    exact (ne rfl).elim

theorem insert (missing : get? kinds tag = none) (frame : IProp GF) :
    ⊢ Authority name kinds ∗ frame ==∗
      Authority name (Iris.Std.insert kinds tag next) ∗ Fragment name tag next ∗ frame := by
  unfold Authority Fragment
  iintro ⟨auth, frame⟩
  imod ghost_map_insert tag next missing $$ auth with ⟨auth, frag⟩
  cases next with
  | publicTag =>
    imod ghost_map_elem_persist $$ frag with frag
    imodintro
    dsimp only [Kind.fraction]
    iframe auth frag frame
  | localTag | reserved | active =>
    imodintro
    dsimp only [Kind.fraction]
    iframe auth frag frame

theorem update (privateKind : kind ≠ .publicTag) (frame : IProp GF) :
    ⊢ Authority name kinds ∗ Fragment name tag kind ∗ frame ==∗
      Authority name (Iris.Std.insert kinds tag next) ∗ Fragment name tag next ∗ frame := by
  unfold Authority Fragment
  rw [private_fraction privateKind]
  iintro ⟨auth, frag, frame⟩
  imod ghost_map_update next $$ auth frag with ⟨auth, frag⟩
  cases next with
  | publicTag =>
    imod ghost_map_elem_persist $$ frag with frag
    imodintro
    dsimp only [Kind.fraction]
    iframe auth frag frame
  | localTag | reserved | active =>
    imodintro
    dsimp only [Kind.fraction]
    iframe auth frag frame

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView
