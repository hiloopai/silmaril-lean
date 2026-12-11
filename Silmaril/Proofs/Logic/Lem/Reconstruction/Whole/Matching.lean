module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Matching
import Silmaril.Proofs.Logic.Lem.Reconstruction.Whole.Syntax

public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole.Proofs
open Elaboration
variable {P : Profile} {A : Alignment P} {w v : World} {js : List Job}
  {t : Surface.Target} {reg out : Registry} {f : Surface.File} {fs : List Surface.File}

theorem file_ready (a : File w v) :
    a.Typed t reg f ∧ Ready A a.script ↔ ∃ x : FileTree P t reg f a, x.Matches A := by
  constructor
  · rintro ⟨h, ready⟩
    obtain ⟨b⟩ := block h.layout rfl
    exact ⟨⟨h, b, fun i => (ready i).choose⟩, fun i => (ready i).choose_spec⟩
  · rintro ⟨x, h⟩
    exact ⟨x.checked, fun i => ⟨x.trees i, h i⟩⟩

theorem chain_ready (a : Chain reg w fs out v) :
    a.Typed t ∧ ChainReady A a ↔ ∃ x : ChainTree P t a, ChainTree.Matches A a x := by
  induction a with
  | nil => exact ⟨fun _ => ⟨.unit, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩
  | cons a _ ih =>
    constructor
    · rintro ⟨⟨h, k⟩, ⟨r, s⟩⟩
      obtain ⟨x, hx⟩ := (file_ready a).mp ⟨h, r⟩
      obtain ⟨y, hy⟩ := ih.mp ⟨k, s⟩
      exact ⟨(x, y), hx, hy⟩
    · rintro ⟨⟨x, y⟩, hx, hy⟩
      obtain ⟨h, r⟩ := (file_ready a).mpr ⟨x, hx⟩
      obtain ⟨k, s⟩ := ih.mpr ⟨y, hy⟩
      exact ⟨⟨h, k⟩, r, s⟩

theorem batch_ready (b : Batch reg w) :
    b.Typed t fs ∧ ChainReady A b.chain ↔ ∃ x : BatchTree P t fs b, x.Matches A := by
  rw [Batch.Typed, and_assoc, chain_ready b.chain]
  exact ⟨fun ⟨hp, x, h⟩ => ⟨⟨hp, x⟩, h⟩, fun ⟨x, h⟩ => ⟨x.perm, x.files, h⟩⟩

theorem match_append {mid u xs ys} (a : Chain reg w xs mid u) (b : Chain mid u ys out v)
    (x : ChainTree P t a) (y : ChainTree P t b) :
    ChainTree.Matches A (a.append b) (ChainTree.append a b x y) ↔
      ChainTree.Matches A a x ∧ ChainTree.Matches A b y := by
  induction a with
  | nil => simp only [ChainTree.append, Chain.append, ChainTree.Matches, true_and]
  | cons _ _ ih => simp only [ChainTree.append, Chain.append, ChainTree.Matches, ih, and_assoc]

theorem row_checked (a : Script w js v) (h : a.Typed) (i : Fin js.length) :
    (row a i).Checked := by
  induction a with
  | done => exact i.elim0
  | install _ _ ih => exact Fin.cases ⟨h.1, h.2.1⟩ (ih h.2.2) i
  | defn _ _ _ ih => exact Fin.cases ⟨_, h.1⟩ (ih h.2) i
  | claim _ _ ih => exact Fin.cases h.1 (ih h.2) i

theorem match_get (a : Chain reg w fs out v) (x : ChainTree P t a) :
    ChainTree.Matches A a x ↔ ∀ i, (ChainTree.get a x i).syntaxTree.Matches A := by
  induction a with
  | nil => exact ⟨fun _ i => i.elim0, fun _ => trivial⟩
  | cons _ _ ih =>
    exact ⟨fun h => Fin.cases h.1 ((ih x.2).mp h.2),
      fun h => ⟨h 0, (ih x.2).mpr fun i => h i.succ⟩⟩

end Silmaril.Logic.Lem.Reconstruction.Whole.Proofs
