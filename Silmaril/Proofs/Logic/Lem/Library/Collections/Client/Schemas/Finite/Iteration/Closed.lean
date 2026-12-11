module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Closed.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Sound

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Proofs
open Core Elaboration Literals Equations Comprehension Sets.Iteration

theorem grow_spec {α} [DecidableEq α] (f : α → α) (n : Nat) (xs : List α) :
    bounded (f '' ·) n {x | x ∈ xs} = {x | x ∈ grow f n xs} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [succ, ih]
    ext x
    simp only [step, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, grow, List.mem_dedup, List.mem_append, List.mem_map]

variable {w : World} {a : Ty 0} (h : Carriers w.types)
  {L : LogicLib w} {k : Codec w} {Q : Full w} (d : Closed w .bool) {F : Ground w a → Ground w a}

theorem map_law (m : Image L k Q) (v : Closed w .bool) (f : Closed w (a.arr a))
    (e : value f = F) : Maps h (mapped m d v f) F := by
  funext s
  have r := image_spec h (atType w a) (value d) (value v) (h.encode (atType w a) left s) m (value f)
  erw [h.elts_encode] at r
  exact r.trans (congrArg (fun t => t '' s) e)

variable {x y : Closed w (set a)} {xs ys : List (Ground w a)} (X : Members h x xs)
include X

theorem subset_iff {D} (g : Carriers D) {s : Symbol w .subset} (i : Subset s)
    (ok : Realized .subset g.subset w.frame) (Y : Members h y ys) :
    value (incl i d x y) = true ↔ xs ⊆ ys := by
  change w.runtime _ i.sym (atType w a) (value d) (value x) (value y) = true ↔ _
  erw [subset h g i _ _ _ _ ok, h.subset_iff, X, Y]; rfl

variable [DecidableEq (Ground w a)] {f : Closed w ((set a).arr (set a))} (law : Maps h f F)
include law

theorem run_spec (c : Checked .bounded h) (b : Closed w .nat) (n : Nat) (ok : value b = n) :
    Members h (run c d b f x) (grow F n xs) := by
  have eq := c.bounded_eq (atType w a) (value d) (value f) (value x) (value b)
  erw [law, X, grow_spec F (value b) xs] at eq
  rw [← ok]
  exact eq

theorem saturate_spec (c : Checked .unbounded h) (n : Nat)
    (ok : (grow F n xs).map F ⊆ grow F n xs) :
    Members h (saturate c d f x) (grow F n xs) := by
  apply c.on_domain (atType w a) (value d) (value f) (value x)
  erw [law, X, returns]
  refine ⟨⟨n, grow_spec F n xs⟩, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ok (List.mem_map.mpr ⟨x,hx,rfl⟩)

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Proofs
