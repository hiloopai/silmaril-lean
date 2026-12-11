module

public import Silmaril.Logic.Lem.Reconstruction.Language.Meaning

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Proofs
open Core Elaboration
variable {D : TypeModel} {t : Surface.Target} {a : Selection} {g m u : Store} (I : Basis D)
    {A : Valuation D g} {B : Valuation D u} {ls : Statements}

theorem trace_append {xs ys} (x : Language.Trace t g xs m) (y : Language.Trace t m ys u) :
    (x.append y).Models I A B ls ↔
      ∃ C l r, x.Models I A C l ∧ y.Models I C B r ∧ ls = l ++ r := by
  induction x generalizing ls with
  | nil => simp [Trace.append, Trace.Models]
  | cons h xs ih =>
    constructor
    · rintro ⟨J, more, hh, hm, rfl⟩
      obtain ⟨C, l, r, hl, hr, rfl⟩ := (ih y).mp hm
      exact ⟨C, _, r, ⟨J, l, hh, hl, rfl⟩, hr, (List.append_assoc ..).symm⟩
    · rintro ⟨C, _, r, ⟨J, l, hh, hl, rfl⟩, hr, rfl⟩
      exact ⟨J, l ++ r, hh, (ih y).mpr ⟨C, l, r, hl, hr, rfl⟩, List.append_assoc ..⟩

theorem chain_append {reg mid out xs ys} (x : ChainTree a reg g xs mid m) (y : ChainTree a mid m ys out u) :
    (x.append y).Models I A B ls ↔
      ∃ C l r, x.Models I A C l ∧ y.Models I C B r ∧ ls = l ++ r := by
  induction x generalizing ls with
  | nil => simp [ChainTree.append, ChainTree.Models]
  | cons h xs ih =>
    constructor
    · rintro ⟨J, first, more, hh, hm, rfl⟩
      obtain ⟨C, l, r, hl, hr, rfl⟩ := (ih y).mp hm
      exact ⟨C, _, r, ⟨J, first, l, hh, hl, rfl⟩, hr, (List.append_assoc ..).symm⟩
    · rintro ⟨C, _, r, ⟨J, first, l, hh, hl, rfl⟩, hr, rfl⟩
      exact ⟨J, first, l ++ r, hh, (ih y).mpr ⟨C, l, r, hl, hr, rfl⟩, List.append_assoc ..⟩

end Silmaril.Logic.Lem.Reconstruction.Language.Proofs
