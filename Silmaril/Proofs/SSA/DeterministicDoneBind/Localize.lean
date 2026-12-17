module

public import Silmaril.SSA.DeterministicDoneBind.Iter.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Bisim.Thms

/-! Independent proof for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.14 (H7)
at `eeb02c8ddbaf9f1044e4d16e05d08fde39321044`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.DoneBind.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F Y Z : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A Y] [Nominal A Z]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F Y} [MulAction (FinPerm A) E.Q]
  {d : Z → Tree (thrSigF A F S).R Y} {G D K : Finset A}

variable {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q}
  {p r : Part A W F} {c : Tree (thrSigF A F S).R Z} {z : Z}
  {Mid : Finset A → Set (Z × Part A W F)} {Post : Finset A → Set (Y × Part A W F)}

-- Replace the continuation by bottom on orbits where it fails to commute with
-- renaming. Such an orbit cannot contain a leaf of the supported prefix.
omit [Infinite A] in
theorem localize (hc : Supports (↑D : Set A) c) (hb : Supports (↑D : Set A) (Tree.bind c d)) :
    ∃ k, FunSupports (↑D : Set A) k ∧ Tree.bind c k = Tree.bind c d ∧
      ∀ z, k z = d z ∨ k z = ⊥ := by
  classical
  let ok (z : Z) := ∀ π : FinPerm A, (∀ a ∈ D, π a = a) → π • d z = d (π • z)
  have transfer (π : FinPerm A) (hp : ∀ a ∈ D, π a = a) (z : Z) (h : ok z) : ok (π • z) := by
    intro ρ hr
    rw [← h π hp, ← mul_smul, ← mul_smul]
    exact h (ρ * π) fun a ha => by rw [FinPerm.mul_apply, hp a ha, hr a ha]
  let k := fun z => if ok z then d z else ⊥
  have sup : FunSupports (↑D : Set A) k := by
    intro π hp z
    by_cases good : ok z
    · simpa only [k, ite_eq_left good, ite_eq_left (transfer π hp z good)] using good π hp
    · have bad : ¬ ok (π • z) := by
        intro h
        have back := transfer π⁻¹ (fun a ha => FinPerm.inv_apply_of_fixes (hp a ha)) _ h
        exact good (by simpa using back)
      simp only [k, ite_eq_right good, ite_eq_right bad, Tree.smul_bot]
  refine ⟨k, sup, ?_, fun z => by by_cases h : ok z <;> simp [k, h]⟩
  let Inv (a : Tree (thrSigF A F S).R Z) := ∀ π : FinPerm A, (∀ x ∈ D, π x = x) →
    Tree.bind a (fun z => π⁻¹ • d (π • z)) = Tree.bind a d
  have init : Inv c := by
    intro π hp
    have hp' : ∀ x ∈ D, π⁻¹ x = x := fun a ha => FinPerm.inv_apply_of_fixes (hp a ha)
    simpa only [Tree.smul_bind, hc π⁻¹ hp', inv_inv] using hb π⁻¹ hp'
  refine Tree.eq_of_bisim (fun t u => ∃ a, Inv a ∧ t = Tree.bind a k ∧ u = Tree.bind a d)
    ?_ ⟨c, init, rfl, rfl⟩
  rintro _ _ ⟨a, h, rfl, rfl⟩
  rcases Tree.cases a with rfl | ⟨z, rfl⟩ | ⟨m, f, rfl⟩
  · exact .inl (by rw [Tree.bot_bind, Tree.bot_bind])
  · have good : ok z := by
      intro π hp
      have eq := h π hp
      rw [Tree.ret_bind, Tree.ret_bind] at eq
      rw [← eq, smul_inv_smul]
    exact .inl (by rw [Tree.ret_bind, Tree.ret_bind]; exact ite_eq_left good)
  · refine .inr (.inr (.inr ⟨m, _, _, Tree.bind_node _ _ _, Tree.bind_node _ _ _, ?_⟩))
    intro v
    refine ⟨f v, ?_, rfl, rfl⟩
    intro π hp
    have eq := h π hp
    rw [Tree.bind_node, Tree.bind_node] at eq
    exact congrFun (Tree.node_inj eq) v

theorem bottom : DetThruDone M sem D (⊥ : Tree (thrSigF A F S).R Y) p := by
  intro E _ G q t T o _ _ _
  exact ⟨fun he => (no_bottom_end he).elim, fun K x r h =>
    (no_bottom_end ⟨_, _, FMap.dom_empty, K, h.reach⟩).elim⟩

variable (hW : NomSepAlg.W1 A W) (hP : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))

include hW hP hE hI hsem

theorem seq
    (valid : ValidRuns M sem Mid (fun _ => ∅) D c p)
    (through : DetThruDone M sem D c p)
    (next : ∀ K z r, D ⊆ K → Supports (↑K : Set A) z → supp r ⊆ K →
      (z, r) ∈ Mid K → DetThruDone M sem K (d z) r)
    (bound : ValidRuns M sem Post (fun _ => ∅) D (Tree.bind c d) p) :
    DetThruDone M sem D (Tree.bind c d) p := by
  obtain ⟨k, sup, eq, agree⟩ := localize valid.sup bound.sup
  rw [← eq] at bound ⊢
  refine bind hW hP hE hI hsem sup valid through ?_ bound
  intro K z r sub hz hr hm
  rcases agree z with same | bot
  · rw [same]
    exact next K z r sub hz hr hm
  · rw [bot]
    exact bottom

end SSA.Pool.DoneBind.Proofs
