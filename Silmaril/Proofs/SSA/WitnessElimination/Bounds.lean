module

public import Silmaril.SSA.WitnessElimination.Reduction.Defs
import Silmaril.Proofs.SSA.WitnessElimination.Names
import Silmaril.Proofs.SSA.WitnessElimination.Fibers
import Silmaril.SSA.Krishnaswami.Std.Fml.Defs

/-! Size and symmetry of the two tests. Independent results for
Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public noncomputable section
namespace SSA.WitnessElimination.Proofs
open Ref SSA.Std Nom BaseRuleRepair RecordBasis RecordSaturation SepAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty} {l : sig.LTy}
  {L : LTyR (model N) Γ l} {t u : RTm (model N) Γ l (.lab (.arr A))}
  {P : Assn (model N) (A :: Y :: Γ)}

theorem active (d : EqAt L.wk t.wk u.wk P) {es : List (Tm sig .pure Γ Y)}
    (bad : ¬ EqAt L t u (uncovered P es)) :
    ∃ γ x w, w ∈ (uncovered P es).sat (γ, x) := by
  by_contra no
  have empty : (uncovered P es).Entails .bot := by
    rintro ⟨γ, x⟩ w h
    exact no ⟨γ, x, w, h⟩
  have sub : SubD (.arr A (hidden P) .none) (.arr A (uncovered P es) .none) :=
    .arr (fun _ _ z => z.1) (Fx.le_refl _)
  exact bad (arrow_ext ((typed d).left.exLab.subLab sub) ((typed d).right.exLab.subLab sub)
    (Der.bot.conseq empty) (Der.bot.conseq empty) ((Der.botEq _ _).conseqEq empty))

variable {Q : Assn (model N) (A :: .base .val :: Γ)}
  {γ : (model N).env Γ} {x : (model N).ty A} {w : Heap N}

theorem unique_number (h : OneOrbit Q) {n k : ℕ}
    (a : w ∈ Q.sat ((γ, Val.num n), x)) (b : w ∈ Q.sat ((γ, Val.num k), x)) : n = k := by
  obtain ⟨π, _, _, _, eq⟩ := h _ _ _ _ _ a b
  exact Val.num.inj eq

theorem unbounded (d : EqAt L.wk t.wk u.wk Q)
    (num : ∀ γ x w y, w ∈ Q.sat ((γ, y), x) → ∃ n, y = Val.num n)
    (bad : ∀ es, ¬ EqAt L t u (uncovered Q es)) (bound : ℕ) :
    ∃ γ x w n, w ∈ Q.sat ((γ, Val.num n), x) ∧ bound < n := by
  obtain ⟨γ, x, w, ⟨y, p⟩, no⟩ := active d (bad ((List.range (bound + 1)).map numT))
  obtain ⟨n, rfl⟩ := num γ x w y p
  refine ⟨γ, x, w, n, p, ?_⟩
  by_contra hn
  have mem : n ∈ List.range (bound + 1) := List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_gt hn))
  apply no (numT n) (List.mem_map.mpr ⟨n, mem, rfl⟩)
  refine ⟨w, emp, ?_, trivial, join_emp w⟩
  rw [fiber_at, val_numT]
  exact p

variable {T : Assn (model N) (A :: Aliases :: Γ)}

private theorem supp_triple (a : N) : supp (𝔸 := N) (triple a) = {a} :=
  (supports .loc a).trans (supp_name a)

private theorem exchange {a b : N} (p : w ∈ T.sat ((γ, triple a), x))
    (ha : a ∉ supp ((γ, x), w)) (hb : b ∉ supp ((γ, x), w)) : w ∈ T.sat ((γ, triple b), x) := by
  let π := FinPerm.swap a b
  have fixed : π • ((γ, x), w) = ((γ, x), w) :=
    smul_eq_of_fixes_supp (fun c k => FinPerm.swap_apply_of_ne_of_ne (fun e => ha (e ▸ k)) (fun e => hb (e ▸ k)))
  change ((π • γ, π • x), π • w) = ((γ, x), w) at fixed
  obtain ⟨gx, fw⟩ := Prod.mk.inj fixed
  obtain ⟨fg, fx⟩ := Prod.mk.inj gx
  have q := T.smul_mem π _ _ p
  change π • w ∈ T.sat ((π • γ, triple (π a)), π • x) at q
  rwa [fg, fx, fw, show π a = b from FinPerm.swap_apply_left ..] at q

theorem atom_domains (h : Uniform T) (shape : ∀ γ x w y, w ∈ T.sat ((γ, y), x) → ∃ a, y = triple a) :
    (∀ γ x w a, w ∈ T.sat ((γ, triple a), x) → a ∈ supp ((γ, x), w)) ∨
    (∀ γ x w, w ∈ (hidden T).sat (γ, x) → ∀ a, w ∈ T.sat ((γ, triple a), x) ↔ a ∉ supp ((γ, x), w)) := by
  rcases h with h | h
  · left
    intro γ x w a p
    have s := h γ x w _ p
    rwa [supp_triple, Finset.singleton_subset_iff] at s
  · right
    rintro γ x w ⟨y, hy⟩ a
    have outside (b : N) (p : w ∈ T.sat ((γ, triple b), x)) : b ∉ supp ((γ, x), w) := by
      have s := h γ x w _ p
      rwa [supp_triple, Finset.singleton_subset_iff] at s
    obtain ⟨b, rfl⟩ := shape γ x w y hy
    exact ⟨outside a, exchange hy (outside b hy)⟩

end SSA.WitnessElimination.Proofs
