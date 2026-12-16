module

public import Silmaril.Proofs.SSA.StandardReset.Projection

/-! Transport Neel Krishnaswami's general machine simulation to the test.
See the public source notice and the port's Ref/Sim and Run/Sim.
-/

@[expose] public noncomputable section

namespace SSA.StandardReset.Proofs
open Ref Nom SepAlg
open scoped Pointwise

variable {Γ : Ctx sig} {l k k' k'' : sig.LTy}

theorem support_post (J : LTyR I Γ k) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := ℕ) γ) : Set ℕ) (post (J.post γ)) :=
  post_support (J.supports_post γ)

theorem post_prod (K : LTyR I Γ k) (J : LTyR I Γ k') (γ : I.env Γ) :
    post ((K.prod J).post γ) = sumPost (post (K.post γ)) (post (J.post γ)) := by
  ext ⟨z,w⟩
  cases z <;> rfl

theorem one_round {m} {φ : Fx} {K : LTyR I Γ k} {J : LTyR I Γ k'}
    {u : RTm I Γ k (.lab k')} (h : Test (.lab m (K.set Fx.one) u (J.set φ)))
    (γ : I.env Γ) (x : I.lab k') :
    aux.Holds m φ (supp γ ∪ supp x) (u.den γ x) (pre (J.at γ x)) (post (K.post γ)) := by
  have d := (h γ x).1.holds
  simpa only [LTyR.fx_set_apply,LTyR.at_set,LTyR.post_set] using d

/-- Both cases of the original simulation rule preserve the test, for
arbitrary simulators, label products, name-bearing parameters and handlers.
This adapts Krishnaswami's Ref.AgreeLab.fixSim to explicit visible frames. -/
theorem simulation {m₁ m₂ : Mode} {φ φ' φh : Fx}
    {K : LTyR I Γ k} {M : LTyR I Γ k'} {N : LTyR I Γ k''} {J : LTyR I Γ l}
    {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k k') (.lab k')}
    {u : RTm I Γ (.prod k k'') (.lab k'')} {h : RTm I Γ k'' (.lab k')}
    (ht : Test (.lab m₁ ((K.prod M).set Fx.one) t (M.set φ)))
    (hu : Test (.lab m₂ ((K.prod N).set Fx.one) u (N.set φ')))
    (hh : Test (.lab .tot (N.set Fx.one) h (M.set φh)))
    (side : φh.det ∨ (φ.det ∧ φ'.nb))
    (square : Test (.eqLab (.prod K N) (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst u) M)) :
    Test (.eqLab J (.fix s t) (h.ssubst (.fix s u)) M) := by
  intro γ e
  have ht := one_round ht γ
  have hu := one_round hu γ
  have hh := one_round hh γ
  rw [post_prod] at ht hu
  have hmd := FunSupports.bind (h.funSupports_den γ) (FunSupports.dagger (u.funSupports_den γ))
  rw [Set.union_self] at hmd
  have e0 : (h.ssubst (.fix s u)).den γ e =
      Tree.bind (Tree.bind (h.den γ e) (Tree.dagger (u.den γ))) (s.den γ) := by
    rw [RTm.den_ssubst]
    exact (Tree.bind_assoc ..).symm
  change aux.Agree (Tree.bind (Tree.dagger (t.den γ) e) (s.den γ)) _ _
  rw [e0]
  refine Machine.Agree.prefix aux_equivariant aux_noInvent
    ((FunSupports.dagger (t.funSupports_den γ)).apply e) (hmd.apply e) (s.funSupports_den γ) ?_
  intro v hv f w hj
  let D : Finset ℕ := supp γ ∪ supp f ∪ supp e
  have sub : (↑(supp (𝔸 := ℕ) γ) : Set ℕ) ⊆ ↑D := Finset.coe_subset.mpr
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have supports {a : sig.LTy} (T : LTyR I Γ a) : Supports (↑D : Set ℕ) (post (T.post γ)) :=
    fun π hp => support_post T γ π fun b hb => hp b (sub hb)
  have F : aux.SimHyp (t.den γ) (u.den γ) (h.den γ) (post (K.post γ)) (post (M.post γ))
      (post (N.post γ)) f D :=
    { hE := aux_equivariant
      hI := aux_noInvent
      cs := (t.funSupports_den γ).mono sub
      ds := (u.funSupports_den γ).mono sub
      ms := (h.funSupports_den γ).mono sub
      gs := Finset.subset_union_right.trans Finset.subset_union_left
      QI := post_prod .. ▸ supports (.prod K M)
      QJ := post_prod .. ▸ supports (.prod K N)
      Is := supports M
      Js := supports N
      hc := fun x => (ht x).triple
      hd := fun z => (hu z).triple
      hm := fun x => (hh x).1
      sim := fun x => by
        have d := square γ x
        rw [RTm.den_sim_left,RTm.den_ssubst] at d
        exact d }
  refine F.out_eq (supports K) ?_ Finset.subset_union_right hv hj
  rcases side with hd | ⟨hd,hn⟩
  · exact F.stepT_fun fun x r ⟨a,j,p⟩ => (hh x).2.2.1 hd a p f r j
  · exact F.stepT_det (fun x r ⟨a,j,p⟩ => (ht x).2.2.1 hd a p f r j)
      fun x r ⟨a,j,p⟩ => ((hu x).2.2.2 hn a p f r j).2.1

end SSA.StandardReset.Proofs
