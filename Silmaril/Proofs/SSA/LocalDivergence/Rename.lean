module

public import Silmaril.SSA.LocalDivergence.Orbits.Defs

/-! Renaming a family of increasingly late cuts of a supported loop. -/

public section
namespace SSA.LocalDivergence.Proofs
universe u
open Nom Pool SepAlg
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D B N : Finset A} {σ σ' : Cfg A S W F X} {g g' : Part A W F} {t : A}
variable {E : Env A W F X} [MulAction (FinPerm A) E.Q] {q q' : E.Q} {p : Part A W F}
  {Y Z : Type u} [Nominal A Y] [Nominal A Z]
  {J : Finset A → Set (Y × Part A W F)} {J' : Finset A → Set (Z × Part A W F)}
  {sd : Finset A} {c : Y → Tree (thrSigF A F S).R (X ⊕ Y)}
  {c' : Z → Tree (thrSigF A F S).R (X ⊕ Z)} {τ : Y → Z} {a : Y}

omit [DecidableEq A] [Infinite A] in
private theorem mrel_perm {U V : Type u} [MulAction (FinPerm A) U] [MulAction (FinPerm A) V]
    {r : U → V → Prop} {a : FMap A U} {b : FMap A V} (h : MRel r a b) (π : FinPerm A)
    (hr : ∀ x y, r x y → r (π • x) (π • y)) : MRel r (π • a) (π • b) := by
  intro i
  rw [FMap.smul_val, FMap.smul_val]
  rcases h (π⁻¹.toPerm i) with ⟨ha, hb⟩ | ⟨x, y, ha, hb, hh⟩ <;> rw [ha, hb]
  · exact .inl ⟨rfl, rfl⟩
  exact .inr ⟨_, _, rfl, rfl, hr _ _ hh⟩

omit [DecidableEq A] [Infinite A] in
private theorem map_support {U V : Type u} [MulAction (FinPerm A) U] [MulAction (FinPerm A) V]
    {f : U → V} {m : FMap A U} (h : Supports (↑D : Set A) m)
    (hf : ∀ (π : FinPerm A) x, π • f x = f (π • x)) : Supports (↑D : Set A) (m.mapVal f) := by
  intro π hπ
  have hm : π • m.mapVal f = (π • m).mapVal f := by
    refine FMap.ext_val (funext fun i => ?_)
    rw [FMap.smul_val, FMap.val_mapVal, FMap.val_mapVal, FMap.smul_val]
    cases m.val (π⁻¹.toPerm i) with
    | none => rfl
    | some x => exact congrArg some (hf π x)
  rw [hm, h π hπ]

omit [Infinite A] in
theorem inl_support (h : Supports (↑D : Set A) σ) :
    Supports (↑D : Set A) (Cfg.inl (A := Z) σ) := by
  obtain ⟨hT, hp, ho, hr, ht⟩ := Cfg.supports_iff.mp h
  refine Cfg.supports_iff.mpr ⟨hT, map_support hp ?_, map_support ho (fun _ _ => rfl), hr, ht⟩
  intro π x
  refine Prod.ext ?_ rfl
  change π • (Tree.bind x.1 fun y => Tree.ret (Sum.inl y)) = _
  rw [Tree.smul_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [Tree.smul_ret]
  exact congrArg (fun y => Tree.ret (Sum.inl y)) (smul_inv_smul π y)

omit [Infinite A] in
theorem perm_cuts {n : ℕ} {ρ : Cfg A S W F (X ⊕ Z)}
    (hc : FunSupports (↑sd : Set A) c') (π : FinPerm A) (hπ : ∀ a ∈ sd, π a = a)
    (h : PRel (CutGE c' (fun _ => ⊥) n) InlRel ρ σ) :
    PRel (CutGE c' (fun _ => ⊥) n) InlRel (π • ρ) (π • σ) := by
  have hs (m : ℕ) : FunSupports (↑sd : Set A) (Tree.cutOff c' (fun _ => ⊥) m) := by
    have hr : FunSupports (↑sd : Set A)
        (Sum.elim Tree.ret fun _ : Z => (⊥ : Tree (thrSigF A F S).R X)) := by
      intro π _ x
      cases x with
      | inl x => exact Tree.smul_ret π x
      | inr z => exact Tree.smul_bot π
    have hf := (funSupports_rounds hc m).bind hr
    rw [Set.union_self] at hf
    exact hf
  refine ⟨by simp only [Cfg.smul_toTbl, h.tbl], by simp only [Cfg.smul_rest, h.rest],
    ?_, ?_, by simp only [Cfg.smul_tok, h.tok]⟩
  · rw [Cfg.smul_pool, Cfg.smul_pool]
    refine mrel_perm h.pool π ?_
    rintro ⟨u, p⟩ ⟨v, q⟩ ⟨⟨m, hm, he⟩, eq⟩
    refine ⟨⟨m, hm, ?_⟩, congrArg (π • ·) eq⟩
    change v = _ at he
    change π • v = _
    rw [he, Tree.smul_bind]
    refine congrArg _ (funext fun y => ?_)
    cases y with
    | inl x => exact (Tree.smul_ret π _).trans (congrArg Tree.ret (smul_inv_smul π x))
    | inr z => exact (hs m π hπ _).trans (congrArg _ (smul_inv_smul π z))
  rw [Cfg.smul_out, Cfg.smul_out]
  exact mrel_perm h.out π (fun _ _ he => ⟨congrArg (π • ·) he.1, congrArg (π • ·) he.2⟩)

end SSA.LocalDivergence.Proofs
