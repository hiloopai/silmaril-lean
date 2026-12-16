module

public import Silmaril.SSA.ExecutionComparison.Defs

public section

namespace SSA.ExecutionComparison.Proofs

universe u

open Nom Machine SepAlg
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {c : X → Tree S.R (Y ⊕ X)} {D : Finset 𝔸}

theorem resume (c : X → Tree S.R (Y ⊕ X)) (n : ℕ) (x : X) :
    (rounds c n x).bind (Sum.elim Tree.ret (Tree.dagger c)) = Tree.dagger c x := by
  induction n generalizing x with
  | zero => rw [rounds, Tree.ret_bind]; rfl
  | succ n ih =>
    rw [rounds, Tree.bind_assoc]
    conv_rhs => rw [Tree.dagger_fix]
    congr 1
    funext z
    cases z <;> simp only [Sum.elim_inl, Sum.elim_inr, Tree.ret_bind, ih]

private noncomputable abbrev next (c : X → Tree S.R (Y ⊕ X)) (n : ℕ) :=
  Sum.elim (fun y => Tree.ret (.inl y)) (rounds c n)

omit [Infinite 𝔸] in
private theorem next_support {n : ℕ} (hs : FunSupports (↑D : Set 𝔸) (rounds c n)) :
    FunSupports (↑D : Set 𝔸) (next c n) := by
  rintro π hπ (y|x)
  · exact Tree.smul_ret π _
  · exact hs π hπ x

omit [Infinite 𝔸] in
theorem rounds_support (hs : FunSupports (↑D : Set 𝔸) c) (n : ℕ) :
    FunSupports (↑D : Set 𝔸) (rounds c n) := by
  induction n with
  | zero => exact fun π _ x => Tree.smul_ret (S := S) π (Sum.inr x : Y ⊕ X)
  | succ n ih =>
    intro π h x
    change π • ((c x).bind (next c n)) = (c (π • x)).bind (next c n)
    rw [Tree.smul_bind, hs π h]
    congr 1
    funext z
    rw [next_support ih π h, smul_inv_smul]

theorem rounds_triple (he : M.Equivariant) (hs : FunSupports (↑D : Set 𝔸) c)
    {I : Set (X × W)} {Q : Set (Y × W)} {F : Finset 𝔸}
    (hp : Supports (↑F : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I)) (n : ℕ) (x : X) :
    M.Triple (rounds c n x) {h | (x,h) ∈ I} (sumPost Q I) := by
  induction n generalizing x with
  | zero => exact Triple.ret hp (fun _ h => h)
  | succ n ih =>
    refine Triple.bind he (hs.apply x) hp hp (hc x) ?_
    rintro (y|z)
    · exact Triple.ret hp (fun _ h => h)
    · exact ih z

theorem exits_rounds (he : M.Equivariant) (hs : FunSupports (↑D : Set 𝔸) c)
    (x : X) (w : W) (o : Res 𝔸 (Y × W)) :
    M.ExitsTo (Tree.dagger c x) w o ↔ ∃ n B y v, M.Exits (rounds c n x) w B (.inl y) v ∧
      Disjoint B D ∧ o = Res.mk B (y,v) := by
  constructor
  · rintro ⟨_,_,_,e,rfl⟩
    obtain ⟨B,y,v,h,j⟩ := e.rounds he hs (Finset.Subset.refl (D ∪ supp x))
    have aux {t b u a z} (h : M.RExits c (D ∪ supp x) t u b a z) :
        ∃ n, M.Exits (t.bind (next c n)) u b (.inl a) z ∧ Disjoint b D := by
      induction h with
      | done e b =>
        have k := b.mono_right Finset.subset_union_left
        refine ⟨0, ?_, k⟩
        simpa using e.bind (next_support (rounds_support hs 0)) k (Exits.ret _ _)
      | next e b _ ih =>
        obtain ⟨n,j,k⟩ := ih
        have l := b.mono_right Finset.subset_union_left
        exact ⟨n+1, e.bind (next_support (rounds_support hs (n+1))) l j,
          Finset.disjoint_union_left.mpr ⟨l,k⟩⟩
    obtain ⟨n,a,b⟩ := aux h
    exact ⟨n+1,B,y,v,a,b,j⟩
  · rintro ⟨n,B,y,v,e,b,rfl⟩
    rw [← resume c n x]
    exact ⟨B, y, v, by simpa using e.bind hs.resume b (Exits.ret y v), rfl⟩

theorem halts_rounds (he : M.Equivariant) (hs : FunSupports (↑D : Set 𝔸) c)
    {P : S.Act → W → Prop} (hp : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w)) (x : X) (w : W) :
    M.Halts P (Tree.dagger c x) w ↔ ∃ n, M.Halts P (rounds c n x) w := by
  constructor
  · intro h
    have aux {t v} (a : M.RHalts P c (D ∪ supp x) t v) :
        ∃ n, M.Halts P (t.bind (next c n)) v := by
      induction a with
      | here h => exact ⟨0,h.bind_left he hp (next_support (rounds_support hs 0))⟩
      | next e b _ ih =>
        obtain ⟨n,j⟩ := ih
        exact ⟨n+1, Halts.bind_right (next_support (rounds_support hs (n+1))) e
          (b.mono_right Finset.subset_union_left) j⟩
    obtain ⟨n,j⟩ := aux (h.rounds he hp hs (Finset.Subset.refl _))
    exact ⟨n+1,j⟩
  · rintro ⟨n,h⟩
    rw [← resume c n x]
    exact h.bind_left he hp hs.resume

end SSA.ExecutionComparison.Proofs
