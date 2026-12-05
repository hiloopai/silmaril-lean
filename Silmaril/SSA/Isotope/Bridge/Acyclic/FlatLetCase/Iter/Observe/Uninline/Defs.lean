module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Permute.Defs

/-! # Reifying a split row as a flat graph

For a graph whose row `0` inlines a continuation `K` after a first segment
`s` (`g.block 0 = Flat.inlineAt K s`), `FiniteCFG.uninline0 g s K` is the
graph with one fresh row:
- row `0` is `s`, continuing to the fresh last row `n + 1`;
- rows `1, …, n` are the old rows;
- row `n + 1` is `K`.

Labels are carried by `reindexLabel`. Old block `i` stays block `i`, so
every old jump to row `0` now reaches the first phase. Exit `j` stays
exit `j`, so ordered exits are preserved. The rows `R'` are any family
with `R' i = R i` on old rows and `R' (n + 1) = M`; `uninlineRows R M` is
the canonical one.

**Row certificates** (`uninlineChain`). Given a certificate family for the
old rows, with row `0` = `cons M ws rest`, the reified graph's rows carry:
- row `0`: the first segment alone (`last ws`);
- the fresh row: the tail `rest`;
- every other row: its old certificate, reindexed.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA

universe u

variable {Φ : Type u} {b₁ b₂ exits : Nat}

/-- Reindex block labels along `σ`; exit `j` stays exit `j`. -/
def reindexLabel (σ : Fin b₁ → Fin b₂) (i : Fin (b₁ + exits)) : Fin (b₂ + exits) :=
  if h : i.val < b₁ then Fin.castAdd exits (σ ⟨i.val, h⟩) else Fin.natAdd b₂ ⟨i.val - b₁, by omega⟩

/-- Reindex every jump of flat code. -/
def Flat.reindex (σ : Fin b₁ → Fin b₂) : {m : Nat} → Flat Φ (b₁ + exits) m → Flat Φ (b₂ + exits) m
  | _, .br i a => .br (reindexLabel σ i) a
  | _, .let₁ a b => .let₁ a (Flat.reindex σ b)
  | _, .let₂ a b => .let₂ a (Flat.reindex σ b)
  | _, .case e l r => .case e (Flat.reindex σ l) (Flat.reindex σ r)

/-- **The reified split row**: row `0` is the first segment, continuing to the
fresh last row, which holds the continuation. -/
def FiniteCFG.uninline0 {n : Nat} (g : FiniteCFG Φ (n + 1) exits 0) (s : Flat Φ (1 + exits) 1)
    (K : Flat Φ ((n + 1) + exits) 1) : FiniteCFG Φ (n + 1 + 1) exits 0 :=
  ⟨g.entry.reindex Fin.castSucc, fun j =>
    if h₁ : j.val = n + 1 then K.reindex Fin.castSucc
    else if j.val = 0 then s.reindex (fun _ => Fin.last (n + 1))
    else (g.block ⟨j.val, by omega⟩).reindex Fin.castSucc⟩

end Silmaril.Isotope.LambdaSSA

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)

variable {α Φ : Type} [HasTy Φ (Ty α)] {b₁ b₂ exits : Nat}

omit [HasTy Φ (Ty α)] in
theorem append_reindex (σ : Fin b₁ → Fin b₂) {R₁ : Fin b₁ → Ty α} {R₂ : Fin b₂ → Ty α} (D : Fin exits → Ty α)
    (hσ : ∀ i, R₂ (σ i) = R₁ i) (i : Fin (b₁ + exits)) : append R₂ D (reindexLabel σ i) = append R₁ D i := by
  by_cases h : i.val < b₁
  · obtain ⟨j, rfl⟩ : ∃ j : Fin b₁, i = Fin.castAdd exits j := ⟨⟨i.val, h⟩, rfl⟩
    simp [reindexLabel, SSA.FiniteSum.append_left, hσ]
  · obtain ⟨j, rfl⟩ : ∃ j : Fin exits, i = Fin.natAdd b₁ j :=
      ⟨⟨i.val - b₁, by omega⟩, Fin.ext (by simp; omega)⟩
    have h' : ¬ (Fin.natAdd b₁ j).val < b₁ := by simp
    simp only [reindexLabel, h', ↓reduceDIte, SSA.FiniteSum.append_right]
    congr 1
    exact Fin.ext (by simp)

/-- Typing survives reindexing along a type-preserving map of rows. -/
def Body.reindex (σ : Fin b₁ → Fin b₂) {R₁ : Fin b₁ → Ty α} {R₂ : Fin b₂ → Ty α} {D : Fin exits → Ty α}
    (hσ : ∀ i, R₂ (σ i) = R₁ i) :
    {m : Nat} → {γ : BoundCtx (Ty α) m} → {f : Flat Φ (b₁ + exits) m} →
      Body Φ (append R₁ D) γ f → Body Φ (append R₂ D) γ (f.reindex σ)
  | _, _, _, .br i a => .br _ ⟨a.1, castLD (append_reindex σ D hσ i).symm a.2⟩
  | _, _, _, .let₁ a tail => .let₁ a (Body.reindex σ hσ tail)
  | _, _, _, .let₂ a tail => .let₂ a (Body.reindex σ hσ tail)
  | _, _, _, .case e left right => .case e (Body.reindex σ hσ left) (Body.reindex σ hσ right)

/-- **The reified graph's witness.** -/
def Witness.uninline0 {n : Nat} {g : FiniteCFG Φ (n + 1) exits 0} {R : Fin (n + 1) → Ty α} {D : Fin exits → Ty α}
    {M : Ty α} {s : Flat Φ (1 + exits) 1} {K : Flat Φ ((n + 1) + exits) 1} (w : Witness g BoundCtx.nil R D)
    (ws : Body Φ (append ![M] D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R 0)) s)
    (wK : Body Φ (append R D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc M) K)
    (R' : Fin (n + 1 + 1) → Ty α) (hR : ∀ i : Fin (n + 1), R' i.castSucc = R i) (hM : R' (Fin.last (n + 1)) = M) :
    Witness (g.uninline0 s K) BoundCtx.nil R' D where
  entry := w.entry.reindex Fin.castSucc hR
  block j := by
    by_cases h₁ : j.val = n + 1
    · have e : j = Fin.last (n + 1) := Fin.ext h₁
      subst e
      rw [hM]
      simp only [FiniteCFG.uninline0, Fin.val_last, ↓reduceDIte]
      exact wK.reindex Fin.castSucc hR
    · by_cases h₀ : j.val = 0
      · have e : j = 0 := Fin.ext h₀
        subst e
        rw [show R' 0 = R 0 from hR 0]
        simp only [FiniteCFG.uninline0, Fin.val_zero, show ¬ (0 = n + 1) by omega, ↓reduceDIte, ↓reduceIte]
        exact ws.reindex (fun _ => Fin.last (n + 1)) (fun i => by rw [hM]; fin_cases i; rfl)
      · have e : R' j = R ⟨j.val, by omega⟩ := by
          rw [← hR]
          rfl
        rw [e]
        simp only [FiniteCFG.uninline0, h₁, h₀, ↓reduceDIte, ↓reduceIte]
        exact (w.block _).reindex Fin.castSucc hR

/-- An inlined row carried along a row reindexing: the intermediate segments
are unchanged and the last segment is reindexed. -/
def RowChain.reindex (σ : Fin b₁ → Fin b₂) {R₁ : Fin b₁ → Ty α} {R₂ : Fin b₂ → Ty α} {D : Fin exits → Ty α}
    (hσ : ∀ i, R₂ (σ i) = R₁ i) : {A : Ty α} → RowChain Φ R₁ D A → RowChain Φ R₂ D A
  | _, .last w => .last (w.reindex σ hσ)
  | _, .cons M w rest => .cons M w (RowChain.reindex σ hσ rest)

namespace RowChain

variable {b : Nat} {R : Fin b → Ty α} {D : Fin exits → Ty α}

theorem cast_code {A : Ty α} : ∀ {A' : Ty α} (h : A = A') (c : RowChain Φ R D A), (c.cast h).code = c.code
  | _, rfl, _ => rfl

theorem cast_mids {A : Ty α} : ∀ {A' : Ty α} (h : A = A') (c : RowChain Φ R D A), (c.cast h).mids = c.mids
  | _, rfl, _ => rfl

theorem cast_oneRequest {A : Ty α} : ∀ {A' : Ty α} (h : A = A') (c : RowChain Φ R D A),
    c.OneRequest → (c.cast h).OneRequest
  | _, rfl, _, hc => hc

theorem cast_enum {A : Ty α} : ∀ {A' : Ty α} (h : A = A') (c : RowChain Φ R D A), c.Enum → (c.cast h).Enum
  | _, rfl, _, hc => hc

end RowChain

section Rows

variable {n : Nat} {D : Fin exits → Ty α}

/-- The reified rows: old rows, then the continuation's type. -/
def uninlineRows (R : Fin (n + 1) → Ty α) (M : Ty α) : Fin (n + 1 + 1) → Ty α :=
  fun j => if h : j.val < n + 1 then R ⟨j.val, h⟩ else M

theorem uninlineRows_castSucc (R : Fin (n + 1) → Ty α) (M : Ty α) (i : Fin (n + 1)) :
    uninlineRows R M i.castSucc = R i := by
  simp [uninlineRows]

theorem uninlineRows_last (R : Fin (n + 1) → Ty α) (M : Ty α) : uninlineRows R M (Fin.last (n + 1)) = M := by
  simp [uninlineRows]

/-- The reified rows' certificates: the first phase has depth `0`, the fresh
row carries the tail, and every other certificate is reindexed. -/
def uninlineChain {R : Fin (n + 1) → Ty α} (chain : ∀ j, RowChain Φ R D (R j)) {M : Ty α}
    {s : Flat Φ (1 + exits) 1} (ws : Body Φ (append ![M] D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R 0)) s)
    (rest : RowChain Φ R D M) (j : Fin (n + 1 + 1)) : RowChain Φ (uninlineRows R M) D (uninlineRows R M j) :=
  if h₁ : j.val = n + 1 then
    (rest.reindex Fin.castSucc (uninlineRows_castSucc R M)).cast (by simp [uninlineRows, h₁])
  else if h₀ : j.val = 0 then
    (RowChain.last (ws.reindex (fun _ => Fin.last (n + 1))
      (fun i => by fin_cases i; exact uninlineRows_last R M))).cast (by simp [uninlineRows, h₀])
  else
    ((chain ⟨j.val, by omega⟩).reindex Fin.castSucc (uninlineRows_castSucc R M)).cast (by
      simp [uninlineRows, show j.val < n + 1 by omega])

end Rows

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
