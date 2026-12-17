module

public import Silmaril.SSA.NamedRunScripts.Defs
public import Silmaril.SSA.PoolScripts.Runs.Thms
import Silmaril.SSA.KrishnaswamiPermRuns.Thread.EffRSmul.Thms

/-! Exact cursor supports and equivariance for Krishnaswami's (T1) script. -/

public section

namespace SSA.NamedRunScripts.Proofs

open Nom Pool PoolScripts
open scoped ProdAlg
universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]

variable {w : Script A W F X} {D H : Finset A} {i : ℕ} {π ρ : FinPerm A}

/-- The frame at a reached position uses only names exposed so far. -/
theorem frame_support (h : Visible w D) (live : ∀ k < i, w.active k) :
    Supports (↑(w.seen D i) : Set A) (w.frame i) := by
  cases i with
  | zero => exact h.initial
  | succ k => exact h.part k (live k (Nat.lt_succ_self k))

/-- A renamed cursor forces the images of all earlier names into any
finite support, even when the frame has forgotten some of them. -/
theorem cursor_names (h : Supports (↑H : Set A) (π • w.atPos D i)) :
    (w.seen D i).map π.toEmbedding ⊆ H := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
  have hs : Supports (↑H : Set A) (π a) :=
    fun τ fix => agrees ((mul_smul τ π _).trans (h τ fix)) a ha
  have sub := supp_subset hs
  rw [supp_name] at sub
  exact sub (Finset.mem_singleton_self _)

/-- Exact least finite support at every position of a visible prefix. -/
theorem cursor_support_iff (h : Visible w D) (live : ∀ k < i, w.active k) :
    Supports (↑H : Set A) (π • w.atPos D i) ↔ (w.seen D i).map π.toEmbedding ⊆ H := by
  exact ⟨cursor_names, fun sub =>
    supports_mono sub (supports_map_smul π (supports_at (frame_support h live)))⟩

/-- A new spelling can be used at the next read exactly when it agrees
with the current spelling on all names exposed up to this cursor. -/
theorem cursor_eq_iff (h : Visible w D) (live : ∀ k < i, w.active k) :
    π • w.atPos D i = ρ • w.atPos D i ↔ ∀ a ∈ w.seen D i, π a = ρ a := by
  refine ⟨agrees, fun eq => ?_⟩
  have fix : ∀ a ∈ w.seen D i, (ρ⁻¹ * π) a = a := by
    intro a ha
    rw [FinPerm.mul_apply, eq a ha, FinPerm.inv_apply_self]
  have e := supports_at (frame_support h live) (ρ⁻¹ * π) fix
  simpa only [mul_smul, smul_inv_smul] using congrArg (ρ • ·) e

/-- The move relation and part projection are equivariant under every
finite permutation. No bound on the union of the names of the script is needed. -/
theorem named (h : Visible w D) : (observer w D).Named ∅ := by
  constructor
  · exact fun _ _ _ => rfl
  · intro τ _ x B N l b y r
    cases r with
    | mk i π live _ =>
      have m := Read.mk (D := D) (allow := fun _ => True) i (τ * π) live trivial
      simp only [mul_smul, map_mul_perm] at m
      exact m
  · intro _ _ _ _ _ _ r
    cases r with
    | mk i π live _ => exact Finset.map_subset_map.mpr (h.known i live)
  · intro s _ _ _ _ _ _ _ hx r
    cases r with
    | mk i π live _ =>
      have sub : (w.seen D (i+1)).map π.toEmbedding ⊆
          s ∪ (w.line i).made.map π.toEmbedding ∪ (π • (w.line i).label).given := by
        rw [Script.seen, Finset.map_union, Finset.map_union, MvLbl.given_smul]
        exact Finset.union_subset_union_left (Finset.union_subset_union_left (cursor_names hx))
      exact ⟨supports_mono sub (supports_map_smul π (supports_at (h.part i live))),
        supports_mono sub (supports_map_smul π (h.label i live))⟩
  · intro _ _ _ _ _ _ r
    cases r with
    | mk i π live _ =>
      rw [MvLbl.made_smul]
      exact Finset.map_subset_map.mpr (h.fresh i live)

/-- Exactly one move template up to renaming at each live cursor. All
earlier images must agree. Unseen names use one common permutation across
the new cursor, both sets and the label. A disabled position has no move. -/
theorem move_iff (h : Visible w D) (live : ∀ k < i, w.active k)
    {B N : Finset A} {l : MvLbl A W F X} {b : Bool} {y : Cursor A W F} :
    (observer w D).move (π • w.atPos D i) B N l b y ↔
      w.active i ∧ b = true ∧ ∃ ρ : FinPerm A,
        (∀ a ∈ w.seen D i, π a = ρ a) ∧ B = (w.line i).made.map ρ.toEmbedding ∧
        N = (w.line i).learnt.map ρ.toEmbedding ∧ l = ρ • (w.line i).label ∧
        y = ρ • w.atPos D (i+1) := by
  constructor
  · intro m
    generalize hx : (π • w.atPos D i) = x at m
    cases m with
    | mk j ρ hi _ =>
      have ij : i = j := congrArg Cursor.pos hx
      subst j
      exact ⟨hi, rfl, ρ, agrees hx, rfl, rfl, rfl, rfl⟩
  · rintro ⟨hi, rfl, ρ, same, rfl, rfl, rfl, rfl⟩
    rw [(cursor_eq_iff h live).mpr same]
    exact Read.mk i ρ hi trivial

/-- In any named environment, a move making a name outside a finite
support containing the permanent names has another spelling from the
same state. Literal uniqueness of the made set would rule this out. -/
theorem alternative {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
    {x y : E.Q} {B N : Finset A} {l : MvLbl A W F X} {b : Bool}
    (h : E.Named D) (sub : D ⊆ H) (hx : Supports (↑H : Set A) x)
    (m : E.move x B N l b y) (newName : ¬ B ⊆ H) :
    ∃ τ : FinPerm A, (∀ a ∈ H, τ a = a) ∧ B.map τ.toEmbedding ≠ B ∧
      E.move x (B.map τ.toEmbedding) (N.map τ.toEmbedding) (τ • l) b (τ • y) := by
  obtain ⟨a, ha, na⟩ := Finset.not_subset.mp newName
  obtain ⟨c, nc⟩ := Infinite.exists_notMem_finset (B ∪ H)
  let τ := FinPerm.swap a c
  have fix : ∀ d ∈ H, τ d = d := fun d hd =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => na (e ▸ hd))
      (fun e => nc (Finset.mem_union_right _ (e ▸ hd)))
  have alt := h.move τ (fun d hd => fix d (sub hd)) _ _ _ _ _ _ m
  rw [hx τ fix] at alt
  refine ⟨τ, fix, ?_, alt⟩
  intro eq
  have hc : c ∈ B.map τ.toEmbedding :=
    Finset.mem_map.mpr ⟨a, ha, FinPerm.swap_apply_left a c⟩
  exact nc (Finset.mem_union_left _ (eq ▸ hc))

end SSA.NamedRunScripts.Proofs
