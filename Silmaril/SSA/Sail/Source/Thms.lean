module

public import Silmaril.SSA.Sail.Source.Defs
import Silmaril.Proofs.SSA.Sail.Source.Correctness

/-! # Checked source typing and intrinsic erasure for the Sail vector fragment -/

public section

namespace Silmaril.Sail.Source

open Silmaril.Sail.BitVec (Width)

variable {k : Nat} {ρ : Valuation k} {Γ : List Ty} {Δ : List (TyExpr k)}
variable {e : Expr k} {a : TyExpr k} {t u : Ty}

theorem resolve_iff : resolve ρ a = some t ↔ Resolves ρ a t :=
  ⟨Proofs.SSA.Sail.Source.resolve_sound, Proofs.SSA.Sail.Source.resolve_complete⟩

theorem resolveCtx_iff : Δ.mapM (resolve ρ) = some Γ ↔ ResolvesCtx ρ Δ Γ :=
  ⟨Proofs.SSA.Sail.Source.ctx_sound, Proofs.SSA.Sail.Source.ctx_complete⟩

theorem Resolves.bits {n : NExp k} {w : Width} (d : Dir) (hn : n.eval ρ = (w.val : Int)) :
    Resolves ρ (TyExpr.bits d n) (Ty.bits d w) := by
  apply resolve_iff.mp
  cases d <;> simp [TyExpr.bits, Ty.bits, Shape.canonical, resolve, NExp.eval, hn, w.property]

/-- Sound and complete for exact typing of `Expr k` at one supplied assignment. -/
theorem infer_iff : infer ρ Γ e = some t ↔ HasType ρ Γ e t :=
  ⟨Proofs.SSA.Sail.Source.infer_sound, Proofs.SSA.Sail.Source.infer_complete⟩

theorem HasType.unique (ht : HasType ρ Γ e t) (hu : HasType ρ Γ e u) : t = u :=
  Option.some.inj ((infer_iff.mpr ht).symm.trans (infer_iff.mpr hu))

/-- Includes well-formedness of the source context and expected annotation. -/
theorem check_iff : check ρ Δ e a = true ↔ ChecksAt ρ Δ e a :=
  Proofs.SSA.Sail.Source.check_iff

/-- The universal quantifier remains a proof obligation. -/
theorem hasTypeUnder_iff {cs : List (Constraint k)} :
    HasTypeUnder cs Δ e a ↔ Entails cs (fun ρ => check ρ Δ e a = true) :=
  ⟨fun h ρ hs => check_iff.mpr (h ρ hs), fun h ρ hs => check_iff.mp (h ρ hs)⟩

/-- Complete universal checking for one parameter with exactly a membership assumption. -/
theorem checkMembers_iff (values : List Int) (Δ : List (TyExpr 1)) (e : Expr 1) (a : TyExpr 1) :
    checkMembers values Δ e a = true ↔ HasTypeUnder [.member 0 values] Δ e a :=
  Proofs.SSA.Sail.Source.checkMembers_iff values Δ e a

theorem Typed.erase_hasType (x : Typed ρ Γ t) : HasType ρ Γ x.erase t :=
  Proofs.SSA.Sail.Source.erase_hasType x

@[simp] theorem Typed.erase_cast (x : Typed ρ Γ t) (h : t = u) :
    (x.cast h).erase = x.erase := by cases h; rfl

/-- Every declarative derivation is represented by intrinsic syntax. -/
theorem HasType.exists_typed (h : HasType ρ Γ e t) : ∃ x : Typed ρ Γ t, x.erase = e :=
  Proofs.SSA.Sail.Source.exists_typed h

/-- Canonically indexed vectors have the same label set in either direction. -/
theorem Shape.canonical_contains_iff (d : Dir) (w : Width) (i : Int) :
    (Shape.canonical d w).Contains i ↔ 0 ≤ i ∧ i < (w.val : Int) := by
  cases d <;> simp [Shape.Contains, Shape.offset, Shape.canonical] <;> omega

/-- Under the ordering obligation the conversion to natural width loses nothing. -/
theorem Shape.slice_width {s : Shape} {i j : Int} (h : s.SliceOK i j) :
    ((s.slice i j).width.val : Int) = s.offset j - s.offset i + 1 := by
  have := h.2.1
  simp only [Shape.slice]
  omega

/-- A slice retains exactly the labels between its endpoints in traversal order. -/
theorem Shape.slice_contains_iff {s : Shape} {i j : Int} (h : s.SliceOK i j) (a : Int) :
    (s.slice i j).Contains a ↔ s.offset i ≤ s.offset a ∧ s.offset a ≤ s.offset j :=
  Proofs.SSA.Sail.Source.slice_contains_iff h a

theorem Shape.slice_subset {s : Shape} {i j a : Int} (h : s.SliceOK i j)
    (ha : (s.slice i j).Contains a) : s.Contains a := by
  obtain ⟨lo, hi⟩ := (Shape.slice_contains_iff h a).mp ha
  exact ⟨Int.le_trans h.1.1 lo, Int.lt_of_le_of_lt hi h.2.2.2⟩

/-- For canonical decreasing vectors, the slice obligations are exactly those
of the pure dialect's `Silmaril.Sail.BitVec.Rhs.extractLsb`. -/
theorem Shape.dec_slice_iff (w : Width) (hi lo : Nat) :
    (Shape.canonical .dec w).SliceOK hi lo ↔ lo ≤ hi ∧ hi < w.val := by
  simp [Shape.SliceOK, Shape.Contains, Shape.offset, Shape.canonical]
  omega

/-- The output width agrees with `extractLsb`. The source keeps the label `hi`. -/
theorem Shape.dec_slice_width (w : Width) (hi lo : Nat) (h : lo ≤ hi ∧ hi < w.val) :
    ((Shape.canonical .dec w).slice hi lo).width.val = hi - lo + 1 := by
  have hw := Shape.slice_width ((Shape.dec_slice_iff w hi lo).mpr h)
  simp only [Shape.offset, Shape.canonical] at hw ⊢
  omega

end Silmaril.Sail.Source
