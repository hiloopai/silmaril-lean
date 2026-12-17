module

public import Silmaril.Proofs.SSA.StandardResetLoop.Link

/-! Both effect disjuncts of Neel Krishnaswami’s fix-sim on every visible frame. -/

@[expose] public noncomputable section

namespace SSA.StandardResetLoop.Proofs

open StandardReset Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

open Machine
variable {X Y Z : Type} [Nominal ℕ X] [Nominal ℕ Y] [Nominal ℕ Z]
  {c : X → I.T (Y ⊕ X)} {d : Z → I.T (Y ⊕ Z)} {m : X → I.T Z}
  {J : Set (X × W)} {K : Set (Y × W)} {D : Finset ℕ}
  {x : X} {w : W} {i : Bool}

theorem Square.close (H : Square D c d m K J)
    (e : ∀ x w, Visible J x w → (Live c x w ↔ Productive ((m x).bind (Tree.dagger d)) w)) (x) :
    Same (Tree.dagger c x) ((m x).bind (Tree.dagger d)) {w | (x,w) ∈ J} := by
  intro a p g w j
  have h : Visible J x w := ⟨a,g,p,j⟩
  refine ⟨e x w h,fun i S P k => ?_⟩
  exact (H.widen (S := D ∪ S) Finset.subset_union_left).finite (k.mono Finset.subset_union_right) h

theorem Square.inactive (H : Square D c d m K J) {N : Set (Z × W)}
    (qs : Supports (↑D : Set ℕ) (sumPost K N)) (ns : Supports (↑D : Set ℕ) N)
    (hd : ∀ z, I.M.Triple (d z) {w | (z,w) ∈ N} (sumPost K N))
    (hm : ∀ x, I.M.Triple (m x) {w | (x,w) ∈ J} N)
    (pc : ∀ x, Good (c x) {w | (x,w) ∈ J}) (pd : ∀ z, Good (d z) {w | (z,w) ∈ N})
    (h : Visible J x w) : Live c x w ↔ Productive ((m x).bind (Tree.dagger d)) w := by
  obtain ⟨a,g,p,j⟩ := h
  refine iff_of_false (Good.dagger H.cs H.qs H.typed pc x a p g w j).1 ?_
  intro k
  obtain q := (productive_bind.mp k).resolve_left (H.no x w ⟨a,g,p,j⟩)
  obtain ⟨_,z,v,_,e,f,r,_⟩ := select q (H.ms.apply x) (supp g ∪ D)
  obtain ⟨u,l,b⟩ := (hm x).exits ns p j e f
  exact (Good.dagger H.ds qs hd pd z u b g v l).1 r

variable {Γ : Ctx sig} {l k k' k'' : sig.LTy}

theorem one_round {m} {φ : Fx} {K : LTyR I Γ k} {J : LTyR I Γ k'}
    {u : RTm I Γ k (.lab k')} (h : Der sg E (.lab m (K.set Fx.one) u (J.set φ)))
    (γ : I.env Γ) (x : I.lab k') :
    I.M.Holds m φ (supp γ ∪ supp x) (u.den γ x) (J.at γ x) (K.post γ) := by
  have d := (nominal_sound h γ x).holds
  simpa only [LTyR.fx_set_apply,LTyR.at_set,LTyR.post_set] using d

theorem good_round {m} {φ : Fx} {K : LTyR I Γ k} {J : LTyR I Γ k'}
    {u : RTm I Γ k (.lab k')} (h : Test (.lab m (K.set Fx.one) u (J.set φ)))
    (γ : I.env Γ) {π} (p : φ.has π) (x : I.lab k') : Good (u.den γ x) (J.at γ x) := by
  have d := h γ x π
  rw [LTyR.fx_set_apply,LTyR.at_set] at d
  exact d p

theorem simulation {m₁ m₂ : Mode} {φ φ' φh : Fx}
    {K : LTyR I Γ k} {M : LTyR I Γ k'} {N : LTyR I Γ k''} {J : LTyR I Γ l}
    {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k k') (.lab k')}
    {u : RTm I Γ (.prod k k'') (.lab k'')} {h : RTm I Γ k'' (.lab k')}
    (dt : Der sg E (.lab m₁ ((K.prod M).set Fx.one) t (M.set φ)))
    (du : Der sg E (.lab m₂ ((K.prod N).set Fx.one) u (N.set φ')))
    (dh : Der sg E (.lab .tot (N.set Fx.one) h (M.set φh)))
    (ht : Test (.lab m₁ ((K.prod M).set Fx.one) t (M.set φ)))
    (hu : Test (.lab m₂ ((K.prod N).set Fx.one) u (N.set φ')))
    (hh : Test (.lab .tot (N.set Fx.one) h (M.set φh)))
    (side : φh.det ∨ (φ.det ∧ φ'.nb))
    (square : Test (.eqLab (.prod K N) (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst u) M)) :
    Test (.eqLab J (.fix s t) (h.ssubst (.fix s u)) M) := by
  intro γ e
  have dt := one_round dt γ
  have du := one_round du γ
  have dh := one_round dh γ
  rw [LTyR.post_prod] at dt du
  have F : Square (supp γ) (t.den γ) (u.den γ) (h.den γ) (K.post γ) (M.post γ) :=
    { cs := t.funSupports_den γ
      ds := u.funSupports_den γ
      ms := h.funSupports_den γ
      js := M.supports_post γ
      qs := LTyR.post_prod K M γ ▸ (K.prod M).supports_post γ
      typed := fun x => (dt x).triple
      eqn := fun x => by
        have d := square γ x
        rw [RTm.den_sim_left,RTm.den_ssubst] at d
        exact d
      no := fun x w ⟨a,g,p,j⟩ q =>
        ((dh x).1.2 a p g w j).1 (diverges ((h.funSupports_den γ).apply x) q) }
  have e0 : (h.ssubst (.fix s u)).den γ e =
      Tree.bind (Tree.bind (h.den γ e) (Tree.dagger (u.den γ))) (s.den γ) := by
    rw [RTm.den_ssubst]
    exact (Tree.bind_assoc ..).symm
  rw [e0]
  refine (F.close ?_ e).prefix (s.funSupports_den γ)
  rcases side with hd|⟨hd,hn⟩
  · refine fun _ _ p => F.infinite ?_ p
    rintro x w ⟨a,g,k,j⟩
    exact linked F.ms (good_round hh γ (π := .det) hd x a k g w j)
      ((dh x).2.2.1 hd a k g w j) ((dh x).1.2 a k g w j).1
  · exact fun _ _ p => F.inactive (LTyR.post_prod K N γ ▸ (K.prod N).supports_post γ)
      (N.supports_post γ) (fun x => (du x).triple) (fun x => (dh x).triple)
      (good_round ht γ (π := .det) hd) (good_round hu γ (π := .nb) hn) p

end SSA.StandardResetLoop.Proofs
