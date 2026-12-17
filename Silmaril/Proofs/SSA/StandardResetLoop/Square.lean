module

public import Silmaril.Proofs.SSA.StandardResetLoop.Quiet

/-! Finite parts of Neel Krishnaswami’s simulation square for the new test. -/

@[expose] public noncomputable section

namespace SSA.StandardResetLoop.Proofs

open StandardReset Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

open Machine
variable {X Y Z : Type} [Nominal ℕ X] [Nominal ℕ Y] [Nominal ℕ Z]
  {c : X → I.T (Y ⊕ X)} {d : Z → I.T (Y ⊕ Z)} {m : X → I.T Z}
  {J : Set (X × W)} {K : Set (Y × W)} {D : Finset ℕ}
  {x : X} {w : W} {i : Bool}

def Visible (J : Set (X × W)) (x : X) (w : W) : Prop :=
  ∃ a g, (x,a) ∈ J ∧ Join a g w

theorem stable_visible (h : Supports (↑D : Set ℕ) J) : Stable D (fun _ => Visible J) := by
  rintro π e _ x w ⟨a,g,p,j⟩
  exact ⟨π • a,π • g,Supports.smul_mem h e p,NomSepAlg.join_smul π j⟩

def pull (m : X → I.T Z) (P : Post Z) : Post X := fun i x w => May true (m x) w i P

theorem stable_pull {P} (hm : FunSupports (↑D : Set ℕ) m) (h : Stable D P) :
    Stable D (pull m P) := by
  have k := stable_may (z := true) hm h
  rwa [Finset.union_self] at k

/-- No assumption of a loop law. The square concerns only one round.
The simulator must not itself contribute an infinite marked path. -/
structure Square (D : Finset ℕ) (c : X → I.T (Y ⊕ X)) (d : Z → I.T (Y ⊕ Z))
    (m : X → I.T Z) (K : Set (Y × W)) (J : Set (X × W)) : Prop where
  cs : FunSupports (↑D : Set ℕ) c
  ds : FunSupports (↑D : Set ℕ) d
  ms : FunSupports (↑D : Set ℕ) m
  js : Supports (↑D : Set ℕ) J
  qs : Supports (↑D : Set ℕ) (sumPost K J)
  typed : ∀ x, I.M.Triple (c x) {w | (x,w) ∈ J} (sumPost K J)
  eqn : ∀ x, Same ((c x).bind (hat m)) ((m x).bind d) {w | (x,w) ∈ J}
  no : ∀ x w, Visible J x w → ¬ Productive (m x) w

namespace Square
variable (H : Square D c d m K J)
include H

theorem widen {S : Finset ℕ} (sub : D ⊆ S) : Square S c d m K J :=
  ⟨H.cs.mono (Finset.coe_subset.mpr sub),H.ds.mono (Finset.coe_subset.mpr sub),
    H.ms.mono (Finset.coe_subset.mpr sub),fun π e => H.js π fun n k => e n (sub k),
    fun π e => H.qs π fun n k => e n (sub k),H.typed,H.eqn,H.no⟩

theorem step {P Q} (p : Stable D P) (q : Stable D Q) (h : Visible J x w) :
    May true (c x) w i (arms P (pull m Q)) ↔
    pull m (fun j z v => May true (d z) v j (arms P Q)) i x w := by
  obtain ⟨a,g,k,l⟩ := h
  have e := (H.eqn x a k g w l).2 i D _ (stable_arms p q)
  rw [may_bind,may_bind] at e
  have b : (fun j y v => May true (hat m y) v j (arms P Q)) = arms P (pull m Q) := by
    funext j y v
    cases y with
    | inl => exact propext may_ret
    | inr x =>
      change May true ((m x).bind _) v j _ = _
      simp only [may_bind,may_ret]
      rfl
  rwa [b] at e

theorem active (h : Visible J x w) :
    Productive (c x) w ↔ pull m (fun _ z v => Productive (d z) v) false x w := by
  obtain ⟨a,g,k,l⟩ := h
  have e := (H.eqn x a k g w l).1
  rw [productive_bind,productive_bind,or_iff_right (H.no x w ⟨a,g,k,l⟩)] at e
  refine (or_iff_left ?_).symm.trans e
  intro m'
  obtain ⟨_,y|b,v,_,t,u,h,_⟩ := select m' (H.cs.apply x) (supp g ∪ D)
  · exact not_ret (.inl y : Y ⊕ Z) h
  obtain ⟨r,j,p⟩ := (H.typed x).exits H.qs k l t u
  obtain q := (productive_bind.mp h).resolve_left (H.no b v ⟨r,g,p,j⟩)
  obtain ⟨_,_,_,z,_,f⟩ := scan_exists q
  exact not_ret (.inr z : Y ⊕ Z) f

theorem finite {P} (p : Stable D P) (h : Visible J x w) :
    May true (Tree.dagger c x) w i P ↔ May true ((m x).bind (Tree.dagger d)) w i P := by
  have run (n) {x w i} (h : Visible J x w) :
      returns true c P n i x w ↔ pull m (returns true d P n) i x w := by
    induction n generalizing x w i with
    | zero =>
      refine ⟨False.elim,fun k => ?_⟩
      obtain ⟨_,_,_,_,_,f⟩ := scan_exists k
      exact f
    | succ n ih =>
      have a := stable_returns (z := true) H.cs p n
      have b := stable_returns (z := true) H.ds p n
      refine Iff.trans ?_ (H.step p b h)
      obtain ⟨r,g,k,l⟩ := h
      refine retest_iff (H.typed x) (H.cs.apply x) H.qs k l
        (stable_arms p a) (stable_arms p (stable_pull H.ms b)) ?_
      rintro j (y|x') u v t f
      · rfl
      · exact ih ⟨u,g,t,f⟩
  rw [may_loop H.cs p,may_bind]
  constructor
  · rintro ⟨n,k⟩
    exact may_mono ((run n h).mp k) fun _ _ _ q => (may_loop H.ds p).mpr ⟨n,q⟩
  · intro k
    obtain ⟨_,_,_,_,_,_,q,l⟩ := select k (H.ms.apply x) D
    obtain ⟨n,r⟩ := (may_loop H.ds p).mp q
    exact ⟨n,(run n h).mpr (l _ (stable_returns H.ds p n) r)⟩

end Square
end SSA.StandardResetLoop.Proofs
