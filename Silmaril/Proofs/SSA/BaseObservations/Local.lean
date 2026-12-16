module

public import Silmaril.SSA.BaseObservations.Local.Defs
import Silmaril.SSA.Krishnaswami.Std.Model.Thms

public section

namespace SSA.BaseObservations.Local.Proofs

open Nom SepAlg Ref LocalOutcomes Silmaril.SSA.HeapLocal
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X] {h : Heap A}
  {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {c : Tree S.R X}

theorem outcome_iff (o : Res A (X × Heap A)) :
    Outcome false (result A X) h (.inl o) ↔
      ∀ g w, Join h g w → Fits {some o} g := by
  constructor
  · intro H g w j B x u he hd
    have e : Res.mk B (x, u) = o := Option.some.inj he
    rw [← e] at H
    have hh : u.dom \ B ⊆ h.dom := success_iff.mp H
    refine ⟨_, Heap.join_iff.mpr ⟨Finset.disjoint_left.mpr ?_, rfl⟩⟩
    intro l hl hg
    have hn : l ∉ B := fun hb => Finset.disjoint_left.mp hd hb (Heap.dom_subset_supp g hg)
    exact Finset.disjoint_left.mp (Heap.join_iff.mp j).1 (hh (Finset.mem_sdiff.mpr ⟨hl, hn⟩)) hg
  · intro H
    obtain ⟨B, ⟨x, u⟩, rfl, _⟩ := o.exists_rep_disjoint ∅
    refine Outcome.success (X := result A X) B (x, u) ?_
    change u.dom \ B ⊆ h.dom
    intro l hl
    obtain ⟨hu, hb⟩ := Finset.mem_sdiff.mp hl
    by_contra hn
    have hd : Disjoint B (supp (𝔸 := A) (Heap.single l (.num 0))) := by
      simpa [Heap.supp_single, Val.supp_eq, Val.names] using hb
    obtain ⟨_, j⟩ := H _ _ (Heap.join_single hn (.num 0)) B x u rfl hd
    exact Finset.disjoint_left.mp (Heap.join_iff.mp j).1 hu (by simp)

private theorem tensor_one {B : Finset A} {x : X} {u g v : Heap A}
    (hd : Disjoint B (supp g)) (j : Join u g v) :
    tensor {some (Res.mk B (x, u))} g = {some (Res.mk B (x, v))} := by
  ext t
  constructor
  · cases t with
    | none => simp [LocalOutcomes.tensor]
    | some o =>
      rintro ⟨D, y, r, z, he, hf, k, rfl⟩
      obtain ⟨q, w, hq, hw, e⟩ := changeFrame Heap.w1 (Option.some.inj he)
        (by simpa [NomSepAlg.supp_emp] using hf) (by simpa [NomSepAlg.supp_emp] using hd)
        (join_emp r) k
      rw [join_func (join_emp q) hq] at hw
      rw [join_func hw j] at e
      exact congrArg some e
  · rintro rfl
    exact ⟨B, x, u, v, rfl, hd, j, rfl⟩

private theorem represented {a : T false (result A X)} (hr : Represents M c h a) :
    ∃ o : Res A (X × Heap A), a.run = .inl o ∧ M.out c h = some {some o} := by
  obtain ⟨B, x, u, v, _, e, j, _, ho⟩ := hr.2 _ _ (join_emp h)
  rw [join_func j (join_emp u)] at ho
  exact ⟨_, e, ho⟩

theorem represents_iff :
    (∃! a : T false (result A X), Represents M c h a) ↔
      Framed M c h ∧ ∃ o, M.out c h = some {some o} := by
  constructor
  · rintro ⟨a, ha, _⟩
    obtain ⟨o, he, ho⟩ := represented ha
    have hv := a.valid
    rw [ha.1, he] at hv
    refine ⟨⟨_, ho, fun g w j => ⟨(outcome_iff o).mp hv g w j, ?_⟩⟩, o, ho⟩
    obtain ⟨B, x, u, v, hd, eq, ju, _, out⟩ := ha.2 _ _ j
    have e : o = Res.mk B (x, u) := Sum.inl.inj (he.symm.trans eq)
    rw [e, tensor_one hd ju, out]
  · rintro ⟨⟨O, ho, hj⟩, o, e⟩
    rw [Option.some.inj (ho.symm.trans e)] at hj
    let a : T false (result A X) :=
      ⟨h, .inl o, (outcome_iff o).mpr fun g w j => (hj g w j).1⟩
    refine ⟨a, ⟨rfl, ?_⟩, ?_⟩
    · intro g w j
      obtain ⟨B, ⟨x, u⟩, hu, hd⟩ := o.exists_rep_disjoint (supp g)
      obtain ⟨fits, out⟩ := hj g w j
      rw [hu] at fits out
      obtain ⟨v, ju⟩ := fits B x u rfl hd
      rw [tensor_one hd ju] at out
      have he : a.run = Out.ok B (x, u) := congrArg Sum.inl hu
      refine ⟨B, x, u, v, hd, he, ju, ?_, out⟩
      change onExtensions a w = _
      rw [onExtensions_join a j, he, frame_ok (X := result A X) (x, u) g hd]
      change Out.ok B (u.union g, (x, u)) = _
      rw [← (Heap.join_iff.mp ju).2]
    · intro d hd
      obtain ⟨o', he, ho'⟩ := represented hd
      have eq : o' = o := Option.some.inj (Set.singleton_injective (Option.some.inj (ho'.symm.trans e)))
      exact Silmaril.SSA.HeapLocal.Local.ext hd.1 (he.trans (congrArg Sum.inl eq))

theorem typed {G : Sig} {I : Model A G (Heap A)} {Sg : Specs I} {𝓔 : EffAlg I}
    (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (ha : ∀ {Δ : Ctx G} {z : G.LTy} (L : LTyR I Δ z) (r s : RTm I Δ z .reg) (P : Assn I Δ),
      Sg.ax L r s P → EqReg L r s P)
    (h9 : I9 Sg) {Γ : Ctx G} {l : G.LTy} {L : LTyR I Γ l}
    {r : RTm I Γ l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (hr : Der Sg 𝓔 (.reg .tot L r P ε)) (hn : 𝓔.pred .nb ε) (hd : 𝓔.pred .det ε)
    (γ : I.env Γ) (hh : h ∈ P.sat γ) :
    ∃! a : T false (result A (I.lab l)), Represents I.M (r.den γ) h a := by
  obtain ⟨O, ho, hj, _, det, tot⟩ := m12 he hi Heap.w1 Std.w2 hs ha h9 hr hn γ h hh
  apply represents_iff.mpr
  refine ⟨⟨O, ho, hj⟩, ?_⟩
  obtain ⟨o, rfl⟩ := det hd
  cases o with
  | none => exact (tot rfl rfl).elim
  | some x => exact ⟨x, ho⟩

end SSA.BaseObservations.Local.Proofs
