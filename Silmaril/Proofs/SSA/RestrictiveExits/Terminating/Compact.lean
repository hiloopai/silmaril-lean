module

public import Silmaril.Proofs.SSA.RestrictiveExits.Terminating.Naturality
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms

/-! # The standard postconditions are finitely branching up to fresh renaming -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Terminating.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

open _root_.SSA.Std
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m n : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

open RestrictiveExits.Proofs (Carries residual_perm)

variable {X : Type} {B : sig.Ty}

/-- Pointwise union. The index can depend on the input resource and exit. -/
def collect (C : ℕ → Family T X) : Family T X := fun x => {w | ∃ i, w ∈ C i x}

theorem into (C : ℕ → Family T X) (i : ℕ) : C i ≤ collect C := fun _ _ h => ⟨i, h⟩

private theorem unique_post (f : SEOp) (a : (I).ty (sig.esrc f)) (g : (I).ty ((specs 𝔸).sp f).G)
    (x : (I).ty (sig.etrg f)) {w v : Owned T}
    (h : w ∈ liftS (((specs 𝔸).sp f).post a g x)) (j : v ∈ liftS (((specs 𝔸).sp f).post a g x)) :
    w = v := by
  refine Prod.ext (Prod.ext ?_ (h.2.1.trans j.2.1.symm)) (h.2.2.trans j.2.2.symm)
  cases f
  case read => exact h.1.2.trans j.1.2.symm
  all_goals exact Eq.trans h.1 (Eq.symm j.1)

-- Fix any finite parameter support. Allocation needs one representative
-- outside it. A read returns its specification ghost, even for pointers.
private theorem representatives (f : SEOp) (a : (I).ty (sig.esrc f)) (g : (I).ty ((specs 𝔸).sp f).G)
    (S : Finset 𝔸) :
    ∃ D : Finset ((I).ty (sig.etrg f)), ∀ x, (((specs 𝔸).sp f).post a g x).Nonempty →
      ∃ y ∈ D, ∃ π : FinPerm 𝔸, (∀ u ∈ S, π u = u) ∧ π • y = x := by
  cases f with
  | read =>
    refine ⟨{g}, fun x ⟨_, e, _⟩ => ⟨g, Finset.mem_singleton_self _, 1, fun _ _ => rfl, ?_⟩⟩
    exact (one_smul _ _).trans e.symm
  | write | free =>
    exact ⟨{()}, fun x _ => ⟨(), Finset.mem_singleton_self _, 1, fun _ _ => rfl, rfl⟩⟩
  | ch =>
    exact ⟨(Finset.univ : Finset (Unit ⊕ Unit)), fun x _ =>
      ⟨x, Finset.mem_univ (α := Unit ⊕ Unit) x, 1, fun _ _ => rfl, one_smul _ _⟩⟩
  | alloc =>
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset S
    refine ⟨insert y S, fun (x : 𝔸) _ => ?_⟩
    by_cases h : x ∈ S
    · exact ⟨x, Finset.mem_insert_of_mem h, 1, fun _ _ => rfl, rfl⟩
    · refine ⟨y, Finset.mem_insert_self .., FinPerm.swap y x, ?_, FinPerm.swap_apply_left ..⟩
      exact fun u hu => FinPerm.swap_apply_of_ne_of_ne (fun e => hy (e ▸ hu)) (fun e => h (e ▸ hu))

private def focus (C : Family T X) (x : X) : Family T X := fun y => {w | x = y → w ∈ C y}

theorem action_compact (f : SEOp) (a : (I).ty (sig.esrc f)) (S : Finset 𝔸)
    (C : ℕ → Family T ((I).ty (sig.etrg f))) (inc : Monotone C)
    (sym : ∀ π : FinPerm 𝔸, (∀ u ∈ S, π u = u) → ∀ i, Carries π (C i) (C i))
    {w : Owned T} (h : w ∈ action (specs 𝔸) B f a (collect C)) :
    ∃ i, w ∈ action (specs 𝔸) B f a (C i) := by
  classical
  obtain ⟨g, z, p, d, hp, post, j⟩ := h
  have one (x) : ∃ i, d ∈ residual (specs 𝔸) B f a g z (focus (C i) x) := by
    by_cases ht : ∃ v u, ((specs 𝔸).fresh f → Disjoint (supp (𝔸 := 𝔸) x) (supp z)) ∧
        v ∈ liftS (((specs 𝔸).sp f).post a g x) ∧ Join v d u
    · obtain ⟨v, u, fr, hv, ju⟩ := ht
      obtain ⟨i, hi⟩ := post x fr v hv u ju
      refine ⟨i, ?_⟩
      rintro y _ v' hv' u' ju' rfl
      have eq := unique_post f a g x hv hv'
      subst v'
      exact join_func ju ju' ▸ hi
    · refine ⟨0, ?_⟩
      rintro y fr v hv u ju rfl
      exact (ht ⟨v, u, fr, hv, ju⟩).elim
  choose ix hit using one
  let params := (a, g, z, d)
  obtain ⟨D, rep⟩ := representatives f a g (S ∪ supp (𝔸 := 𝔸) params)
  refine ⟨D.sup ix, g, z, p, d, hp, ?_, j⟩
  intro x fr v hv u ju
  obtain ⟨y, hy, π, hπ, ex⟩ := rep x ⟨_, hv.1⟩
  have same : π • params = params :=
    smul_eq_of_fixes_supp fun t ht => hπ t (Finset.mem_union_right _ ht)
  have keep := sym π (fun t ht => hπ t (Finset.mem_union_left _ ht)) (ix y)
  have push : Carries π (focus (C (ix y)) y) (focus (C (ix y)) x) := by
    intro b q h e
    exact keep b q (h (smul_left_cancel π (ex.trans e)))
  have moved := residual_perm π push (hit y)
  change (π • a, π • g, π • z, π • d) = (a, g, z, d) at same
  simp only [Prod.mk.injEq] at same
  rw [same.1, same.2.1, same.2.2.1, same.2.2.2] at moved
  exact inc (Finset.le_sup hy) x (moved x fr v hv u ju rfl)

end Silmaril.SSA.RestrictiveExits.Terminating.Arguments
