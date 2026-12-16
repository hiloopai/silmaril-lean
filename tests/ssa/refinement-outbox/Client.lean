module

import Silmaril.SSA.Refinement.Outbox.N5

/-! Clients for H3 and H4 of Neel Krishnaswami's *ssa-v2*.
Only the public header is imported. -/

open SSA SSA.Nom SSA.SepAlg SSA.Pool SSA.Refinement.Outbox
open scoped SSA.ProdAlg

section Indexed

variable {A W F X : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {s : Finset A} {p : Part A W F}
  {c c' : Tree (thrSigF A F S).R X}

/-- The post can mention the known names to require support of the exit. -/
example (hw : NomSepAlg.W1 A W) (hle : LeSRev M sem Sp s c c' p) (hm : Monotone Sp)
    (P : Set (X × Part A W F))
    (hv : Valid M sem (fun D => {z | supp z ⊆ D ∧ z ∈ P}) Sp s c' p) :
    Valid M sem (fun D => {z | supp z ⊆ D ∧ z ∈ P}) Sp s c p := by
  apply valid_down hw hle hm _ hv
  exact fun _ _ _ _ h h' => ⟨Finset.subset_union_right.trans h, h'.2⟩

/-- A stop is checked at the live node, then transported along an actual
suffix. Even removing the table entry in the suffix cannot invalidate it. -/
example {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {D K L : Finset A}
    {q q' q'' : E.Q} {t : A} {T : Tbl A W F} {o : Option F}
    {σ τ : Pool.Cfg A S W F X} {Post κ r}
    (h : Valid M sem Post Sp s c p) (hd : s ⊆ D) (he : Start E D T t p o q)
    (ho : StopOk sem Sp o) (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t c p o, q) (K, σ, q'))
    (ht : σ.pool.val t = some (SSA.Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, r))
    (hf' : Fits sem σ (E.part q')) (tail : (sys M sem E).Reach (K, σ, q') (L, τ, q'')) :
    r ∈ Sp L :=
  stop_after (h.prefixes E _ _ _ _ _ hd he ho hf _ _ _ hr).2.2 hf' ht tail

end Indexed

open N5

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 ℕ)
local notation "Obs" => Pool.Env.still PUnit (Std.statePart (emp : Heap ℕ))
local notation "p₀" => part (7 : ℕ) (Val.num 0)
local notation "σ₀" => Cfg.one Tbl.nil 3 (wide 7) p₀ none

example :
    Valid M Std.Fml.sem (fun _ => {z | z.2 ∈ (zero 7).sem}) (fun _ => ∅)
      {3, 7} (wide 7) p₀ ∧
    ¬ (M).SafeDRev Std.Fml.sem (fun _ => {z | z.2 ∈ (zero 7).sem}) (fun _ => ∅)
      {3, 7} (wide 7) p₀ :=
  separation (by simp)

/-- Exercise the actual collection branch on the returned zero cell. -/
example : ∃ g, Covers M Std.Fml.sem (recorder Obs) {3, 7} σ₀ (.inl .unit)
    (.inr (.unit, .cont 3 .unit p₀ none, g)) := by
  have hl : 7 ∈ ({3, 7} : Finset ℕ) := by simp
  have ht : 3 ∈ ({3, 7} : Finset ℕ) := by simp
  obtain ⟨_, hf⟩ := starts hl ht
  obtain ⟨_, K, hr⟩ := ends hl ht
  exact (seen_iff (E := Obs) (q := PUnit.unit) hf).mp ⟨K, _, hr, FMap.val_single_self .., rfl⟩
