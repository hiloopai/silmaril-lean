module

public import Silmaril.SSA.RestrictiveExits.Precise
import Silmaril.Proofs.SSA.RestrictiveExits.Allocating

/-!
# S8 without uniformity on the entire pinned standard heap signature

New lifting proofs for Neel Krishnaswami's threaded calculus. Both endpoints
and all intermediates may allocate. See `docs/projects/compilers/ssa-allocating-exits.md`.
-/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Allocating

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg
open ConcurrentSyntax (BasicEq)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {R : CRule → Prop} {μ : Mode} {b : Bool}

open _root_.SSA.Std

variable {Γ : Ctx sig} {l k : sig.LTy} {p : sig.CTy} {u v : LTm sig Γ l p}
  {L : LTyR (thr 𝔸).parts Γ l} {M : Refinement (thr 𝔸) Γ p} {P : CAssn (thr 𝔸) Γ}

/-- At a typed read-only entry, the backwards calculation can insist on
returning the exact owned resource without increasing the ghost sort. -/
theorem wp_read_only {r : Reg sig Γ l}
    {ε : (eff 𝔸).E Γ} {B : sig.Ty} {γ : (model 𝔸).env Γ} {g : Owned (thr 𝔸)}
    {Q : Family (thr 𝔸) ((model 𝔸).lab l)}
    (h : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (r.emb (thr 𝔸)) P ε))
    (ro : (eff 𝔸).pred .ro ε) (hp : g ∈ P.sat γ)
    (hw : g ∈ wp (specs 𝔸) B (r.emb (thr 𝔸)) γ Q ()) :
    g ∈ wp (specs 𝔸) B (r.emb (thr 𝔸)) γ (fun x => Q x ∩ {g}) () :=
  Proofs.Allocation.wp_read_only h ro hp hw

/-- Both modes and arbitrary rule sets, including simultaneous use of roInv and eqEffect. -/
theorem heap_on (d : TypedOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R μ L u M) :
    ∃ B, Admits (specs 𝔸) B L (u.emb (thr 𝔸)) M :=
  Proofs.Allocation.heap_on d

/-- A single ghost sort suffices for all inputs of the typed endpoint. -/
theorem heap_admits (d : Typed (specs 𝔸) (eff 𝔸) (ax 𝔸) L u M) :
    ∃ B, Admits (specs 𝔸) B L (u.emb (thr 𝔸)) M :=
  heap_on (Proofs.to_full d)

/-- Characterize partial region typability with existential grade. -/
theorem heap_reg_iff {r : Reg sig Γ l} :
    Typed (specs 𝔸) (eff 𝔸) (ax 𝔸) L r P ↔ ∃ B, Admits (specs 𝔸) B L (r.emb (thr 𝔸)) P :=
  ⟨heap_admits, fun h => type_reg h.choose_spec⟩

/-- One full typing suffices at arbitrary exits. Both terms may allocate. -/
theorem lift_heap (eq : BasicEq u v)
    (d : Typed (specs 𝔸) (eff 𝔸) (ax 𝔸) L u M) :
    CEq (specs 𝔸) (eff 𝔸) (ax 𝔸) b (equation L u v M) :=
  lift eq (heap_admits d).choose_spec

/-- S8 with both partial typings at the same refinements, as asked in the notes. -/
theorem heap_two_sided (eq : BasicEq u v) (hu : Typed (specs 𝔸) (eff 𝔸) (ax 𝔸) L u M)
    (_hv : Typed (specs 𝔸) (eff 𝔸) (ax 𝔸) L v M) :
    CEq (specs 𝔸) (eff 𝔸) (ax 𝔸) b (equation L u v M) :=
  lift_heap eq hu

/-- Rewrite at a region's exact original partial grade and return the equation. -/
theorem rewrite_heap {r s : Reg sig Γ l} {ε : (eff 𝔸).E Γ}
    (eq : BasicEq r s)
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L (r.emb (thr 𝔸)) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg b L (r.emb (thr 𝔸)) (s.emb (thr 𝔸)) P) ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L (s.emb (thr 𝔸)) P ε) := by
  obtain ⟨B, h⟩ := heap_admits (u := r) (L := L) (M := P) ⟨ε, d⟩
  exact ⟨lift eq h, same_reg eq h d⟩

/-- Rewrite a label with all of its original partial effect promises. -/
theorem rewrite_heap_lab {s t : Lbl sig Γ l k} {N : LTyR (thr 𝔸).parts Γ k}
    (eq : BasicEq s t)
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab .part L (s.emb (thr 𝔸)) N)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqLab b L (s.emb (thr 𝔸)) (t.emb (thr 𝔸)) N) ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab .part L (t.emb (thr 𝔸)) N) := by
  obtain ⟨B, h⟩ := heap_admits (u := s) (L := L) (M := N) d
  exact ⟨lift eq h, same_lab eq h d⟩

/-- Inline a continuation block immediately after a heap action. No typing of
the body at an inferred postcondition or of the inlined program is required. -/
theorem inline_after {f : SEOp} {a : Tm sig .pure Γ (sig.esrc f)}
    {t : Lbl sig (sig.etrg f :: Γ) l k} {r : Reg sig (sig.etrg f :: Γ) k} {ε : (eff 𝔸).E Γ}
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L ((LTm.op f a (.slet t r)).emb (thr 𝔸)) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg b L ((LTm.op f a (.slet t r)).emb (thr 𝔸))
      ((LTm.op f a (r.ssubst t)).emb (thr 𝔸)) P) ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L ((LTm.op f a (r.ssubst t)).emb (thr 𝔸)) P ε) :=
  rewrite_heap (.op_congr (by decide) _ (.refl _) (.slet_beta (by decide) _ _)) d

end Silmaril.SSA.RestrictiveExits.Allocating
