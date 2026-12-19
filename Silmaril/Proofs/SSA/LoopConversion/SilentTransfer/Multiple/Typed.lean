module

public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Multiple.Lift

/-! Specialize the mark transfer to Neel Krishnaswami's typed case (c).
Compose the common exit only after comparing the two bare loops. -/

public section
namespace SSA.LoopConversion.SilentTransfer.Proofs.Multiple

open Nom SepAlg Machine Pool Designated.SC Designated.Ref Labels
open Designated.SC.Std
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {J : LTyR (thr A).parts Γ m} {J' : LTyR (thr A).parts Γ m'}
  {e : CTm (thr A) Γ ξ l (.lab k)} {h : CTm (thr A) Γ ξ m' (.lab m)}
  {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)} {u : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

noncomputable section

section Prefix

variable {Y : Type} [Nominal A Y] {γ : (model A).env Γ} {x : (model A).lab m}
  {p : LPart A (Heap A) (thr A).Fml} {E : Pool.Env A (Heap A) (thr A).Fml Y}
  [MulAction (FinPerm A) E.Q] {D : Finset A} {σ : Cfg A (model A).sig (Heap A) (thr A).Fml Y}
  {q : E.Q} {i : A} {f : (model A).lab m' → (thr A).Tr Y}
  (vh : CValidLab J' h J) (ph : Private h) (ends : Terminates J h)
  (adm : p ∈ J.at γ x) (kn : Known E D σ q) (good : GoodRev (model A).Mt (thr A).sem D σ (E.part q))
  (root : σ.pool.val i = some (Tree.bind (h.den γ x) f, p.1))

include vh ph ends adm kn good root

/-- Replay any conversion exit by internal steps with the same reservation
and peer. Siblings can be present. No drain test or square is used. -/
theorem replay_private {y : (model A).lab m'} {v : Heap A}
    (ex : (model A).Mt.Exits (base h γ x) p.1.1 ∅ y v) :
    (sys (model A).Mt (thr A).sem E).SReach (D, σ, q) (D, σ.setThr i (f y) (v, p.1.2), q) := by
  let a := convert (γ := γ) (o := p.2) ph vh ends subset_rfl subset_rfl
  rw [local_den ph.1] at root
  exact replay_exit (a.all (entry adm)) ⟨_, a.sup.apply x, Finset.disjoint_empty_left _⟩ kn good root ex

/-- A whole well-founded test passes before conversion exactly when
it passes at some concrete converted entry. The outcome can depend
on the test. The continuation and surrounding pool can use threads. -/
theorem private_test_iff_exit (k : Sys.MarkRank.Test) :
    Sys.MarkRank.Pass (sys (model A).Mt (thr A).sem E) k (D, σ, q) ↔
      ∃ y v, (model A).Mt.Exits (base h γ x) p.1.1 ∅ y v ∧
        Sys.MarkRank.Pass (sys (model A).Mt (thr A).sem E) k (D, σ.setThr i (f y) (v, p.1.2), q) := by
  constructor
  · intro pass
    let a := convert (γ := γ) (o := p.2) ph vh ends subset_rfl subset_rfl
    rw [local_den ph.1] at root
    obtain ⟨y, v, ex, done⟩ := choose_exit (a.all (entry adm))
      ⟨_, a.sup.apply x, Finset.disjoint_empty_left _⟩ kn good root pass
    exact ⟨y, v, ex, done D⟩
  rintro ⟨y, v, ex, done⟩
  exact Sys.MarkRank.pass_of_reach k (replay_private vh ph ends adm kn good root ex).reach done

end Prefix

theorem of_joined {X Y : Type} [Nominal A X] [Nominal A Y] {s : Finset A}
    {P : Set (X × State A)} {c : X → (thr A).Tr (Y ⊕ X)}
    (ok : UniformSwap.JoinedBatches P c) : DrainedBatches s P c := by
  intro E _ D T i x p o q _ mem _ fit n
  obtain ⟨b, large, joined⟩ := ok x p mem n
  exact ⟨b, large, fun _ _ _ _ _ hr out =>
    UniformSwap.joined_out joined (fits_one_iff.mp fit) hr (FMap.mem_dom_of_eq_some out)⟩

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
  (vh : CValidLab J' h J) (ph : Private h) (ends : Terminates J h)
  (finishes : ∀ γ o, Finishes (supp γ) (postD J γ o) (t.den γ))

include vt vu vh ph ends finishes in
private theorem bare (sq : Ordered J (t.ssubst (Labels.edge h)) (h.ssubst u)) :
    Ordered J (.fix .stoup t) (h.ssubst (.fix .stoup u)) := by
  let idk : CTm (thr A) Γ ξ k (.lab k) := .stoup
  have vk : CValidLab K idk K := SafeRel.ValidLab.stoup (R := scPart (thr A)) scPart_ret K
  let R := PoolOrders.SC.Std.poolEq A
  have ident := CEqLab.refl (E := R) equivariantD16 Heap.w1 vk
  intro γ x p adm D hx hp
  have v₁ := (ident.fix (CEqLab.refl equivariantD16 Heap.w1 vt) γ x p adm D hx hp).2.2.1.valid
  have v₂ := ((ident.fix (CEqLab.refl equivariantD16 Heap.w1 vu)).slet
    (CEqLab.refl equivariantD16 Heap.w1 vh) γ x p adm D hx hp).2.2.1.valid
  have finite := finite_backward equivariantD16 noInventD16 Heap.w1 localActD16 vk vt vu vh sq γ x p adm D hx hp
  refine ⟨v₁, ?_, finite.1.shows ⟨?_, ?_⟩, finite.2⟩
  · rw [CTm.den_ssubst_lab]
    exact v₂
  · intro E _ U q i T o inc st _ fit r
    exact Divergence.backward_divAt equivariantD16 noInventD16 Heap.w1 localActD16 vk vt vu vh
      (finiteBranching _) sq (silent vh ph ends) adm (hx.trans inc) st fit
  intro E _ U q i T o inc st _ fit yes
  let c := round (γ := γ) (o := p.2) subset_rfl vt
  let d := round (γ := γ) (o := p.2) subset_rfl vu
  let a := convert (γ := γ) (o := p.2) ph vh ends subset_rfl subset_rfl
  have ha : h.den γ = a.lift.run := local_den ph.1
  have cmp : Arrow.Below (c.seq a.lift.edge) (a.lift.seq d) := by
    rintro V z r sub sz ⟨⟨O, hz⟩, hr⟩
    have le := sq γ z (r, p.2.set O) hz V (Finset.union_subset sub (SSA.Ref.supp_of_supports_ret sz)) hr
    rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, edge_den, ha] at le
    exact le
  have un {m} (b : CTm (thr A) Γ ξ (.prod k m) (.lab m)) :
      (CTm.fix idk b).den γ = Tree.dagger (b.den γ) := funext fun _ => Tree.bind_ret _
  rw [un t] at fit yes
  rw [CTm.den_ssubst_lab, un u, ha]
  have sub := Finset.subset_union_left.trans (hx.trans inc)
  have sx : Supports (↑U : Set A) (Tree.ret x : (thr A).Tr ((model A).lab m)) :=
    SSA.Ref.supports_ret_of (Finset.subset_union_right.trans (hx.trans inc))
  have mem : (x, p.1) ∈ known (postD J γ p.2) U := ⟨entry adm, st.part⟩
  have safe := c.loop.safe U x p.1 sub sx mem
  have kn := st.known safe.supports
  have gd := good_one_of_safeDRev safe subset_rfl (stopOk_empty o) fit
  apply Sys.MarkRank.inf_iff.mpr
  intro k
  have step := lift_finished c d a cmp (finishes γ p.2) k sub sx mem (FMap.val_single_self ..) kn gd
  rw [Cfg.setThr_oneD16, Cfg.setThr_oneD16] at step
  exact step yes

include ve vt vu vh ph ends finishes

theorem backward_finished (sq : Ordered J (t.ssubst (Labels.edge h)) (h.ssubst u)) :
    Ordered J (.fix e t) (h.ssubst (.fix e u)) := by
  intro γ x p adm D hx hp
  have pre := bare vt vu vh ph ends finishes sq γ x p adm D hx hp
  have un {m} (b : CTm (thr A) Γ ξ (.prod k m) (.lab m)) :
      (CTm.fix .stoup b).den γ = Tree.dagger (b.den γ) := funext fun _ => Tree.bind_ret _
  rw [CTm.den_ssubst_lab, un t, un u] at pre
  have exit := CEqLab.refl (E := PoolOrders.SC.Std.poolEq A) equivariantD16 Heap.w1 ve
  have v₁ := (exit.fix (CEqLab.refl equivariantD16 Heap.w1 vt) γ x p adm D hx hp).2.2.1.valid
  have v₂ := ((exit.fix (CEqLab.refl equivariantD16 Heap.w1 vu)).slet
    (CEqLab.refl equivariantD16 Heap.w1 vh) γ x p adm D hx hp).2.2.1.valid
  have assoc : Tree.bind (h.den γ x) ((e.fix u).den γ) =
      Tree.bind (Tree.bind (h.den γ x) (Tree.dagger (u.den γ))) (e.den γ) :=
    (Tree.bind_assoc _ _ _).symm
  change ValidRuns _ _ _ _ _ (Tree.bind (h.den γ x) ((e.fix u).den γ)) _ at v₂
  rw [CTm.den_ssubst_lab, assoc]
  rw [assoc] at v₂
  exact pre.bind_left Heap.w1 pers mt_equivariant mt_noInvent (thr A).sem_smul (e.funSupports_den γ)
    (Finset.subset_union_left.trans hx) v₁ v₂

omit finishes
variable (guard : ∀ γ o, DrainedBatches (supp γ) (postD J γ o) (t.den γ))
include guard

theorem backward (sq : Ordered J (t.ssubst (Labels.edge h)) (h.ssubst u)) :
    Ordered J (.fix e t) (h.ssubst (.fix e u)) :=
  backward_finished ve vt vu vh ph ends (fun γ o => Finishes.drained (guard γ o)) sq

theorem simulation (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K J J' t u h) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J := by
  have f := forward ve vt vu vh ph ends (fun γ x p m D g r => (sq γ x p m D g r).2.2.2)
  have b := backward ve vt vu vh ph ends guard (fun γ x p m D g r => (sq γ x p m D g r).2.2.1)
  apply (feedback_iff_infinite equivariantD16 noInventD16 Heap.w1 localActD16 ve vt vu vh sq (silent vh ph ends)).mpr
  exact ⟨fun γ x p m D g r => (b γ x p m D g r).shows.inf, fun γ x p m D g r => (f γ x p m D g r).shows.inf⟩

end
end SSA.LoopConversion.SilentTransfer.Proofs.Multiple
