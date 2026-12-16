module

public import Silmaril.SSA.ResetSimulation.Spin.Defs

public section

namespace SSA.ResetSimulation.Proofs

open Nom Ref SSA.Std BaseStructure Silmaril.SSA.FixIgnores HeapExample Spin

variable {N : Type} [DecidableEq N] [Infinite N]

theorem premise (sg : Specs (model N)) :
    Der sg (HeapTypicality.effects N) (.eqLab (.prod invariant invariant)
      (onBack owns repeatRound) (hv owns (onBack owns repeatRound)) invariant) := by
  have st := Der.stoup (Sg := sg) (𝓔 := HeapTypicality.effects N) (m := .part)
    (L := .prod invariant invariant)
  have h := ResourceLaws.hv_of_typed (heapSubst N) precise supp_choice st.snd
  have cut := (Der.pair st.fst h).snd
  have e := Der.andBeta2 cut h
  have b := ResourceLaws.hv_cong (heapSubst N) precise cut h
    (ResourceLaws.hv_of_typed (heapSubst N) precise supp_choice cut)
    (ResourceLaws.hv_of_typed (heapSubst N) precise supp_choice h) e
  exact e.transLab ((ResourceLaws.hv_idempotent (heapSubst N) precise supp_choice st.snd).symmLab.transLab b.symmLab)

theorem equation :
    Der (Cell.signature N) (HeapTypicality.effects N)
      (.eqLab invariant (.fix .stoup repeatRound) (hv owns (.fix .stoup repeatRound)) invariant) := by
  let v : Tm sig .pure (flag :: ctx) (.base .loc) := .var (.s .z)
  have eq : ptAny (𝔸 := N) v = owns := by
    apply Assn.ext
    rintro ⟨γ,x⟩
    simp only [v, ptAny, owns, Assn.wk, Assn.map, Model.val, Model.var]
  have q := Cell.cell_cancel v supp_choice (Assn.emp (I := model N))
  rw [eq] at q
  obtain ⟨a⟩ := heap_structural N
  exact fix_scoped precise supp_choice q a ⟨trivial, trivial⟩ Der.stoup (.snd .stoup) (premise _)

theorem diverges (γ : (model N).env ctx) (x : (model N).ty flag) (w : Heap N) :
    (model N).M.Diverges ((RTm.fix .stoup repeatRound).den γ x) w := by
  have eq : Tree.dagger (repeatRound.den γ) x = ⊥ := by
    apply le_antisymm _ bot_le
    refine Tree.dagger_le _ (φ := fun _ => ⊥) ?_ x
    intro y
    simp only [Tree.dagF, repeatRound, RTm.den, Tree.ret_bind, Sum.elim_inr, le_refl]
  change (model N).M.Diverges (Tree.bind (Tree.dagger (repeatRound.den γ) x) Tree.ret) w
  rw [Tree.bind_ret, eq]
  exact Machine.diverges_bot _

theorem nondeterministic (γ : (model N).env ctx) (n : ℕ) :
    ¬ (model N).M.OneOut ((onBack owns repeatRound).den γ (.inl .unit)) (HeapExample.cell (addr γ) n) := by
  have eq : (onBack owns repeatRound).den γ (.inl .unit) = body.den γ (.inr .unit) := by
    change (hv owns repeatRound).den γ (.inl .unit) = (hv owns dispatch).den γ (.inr .unit)
    unfold hv
    simp only [RTm.den, RTm.den_havoc, Model.val, Model.var]
    rw [RTm.den_wk, RTm.den_wk]
    simp only [dispatch, repeatRound, RTm.den, Model.val, Model.var]
    rfl
  rw [eq]
  exact HeapExample.nondeterministic γ _ n

theorem no_det_entry {m : Mode} {φ : Fx}
    (h : ValidLab m ((invariant (𝔸 := N)).set Fx.one) (entry owns) (invariant.set φ)) :
    ¬ φ.det := by
  intro det
  let γ : (model N).env ctx := (.unit, Classical.arbitrary N)
  let x : (model N).ty flag := .inl .unit
  let L := invariant (𝔸 := N)
  have p : ValidLab .part ((LTyR.prod L L).set Fx.one) repeatRound (L.set Fx.one) :=
    (ValidLab.stoup .part ((LTyR.prod L L).set Fx.one)).snd
  have e := Machine.withGhost_equivariant (El := TyDen (model N).base) (equivariant (𝔸 := N))
  have i := Machine.withGhost_noInvent (El := TyDen (model N).base) (noInvent (𝔸 := N)) Heap.w1
  have k := Machine.Det.bind e i (((entry owns).funSupports_den γ).apply x)
    (repeatRound.funSupports_den γ) ((L.set Fx.one).supports_post γ) (h.typ γ x)
    ((validLab_one_iff.mp h γ x).2.2.1 det) (fun y => (validLab_one_iff.mp p γ y).2.2.1 trivial)
  apply nondeterministic γ 0
  change (model N).M.OneOut ((hv owns repeatRound).den γ x) _
  rw [den_hv]
  exact k _ (start γ x 0) _ _ (SepAlg.join_emp _)

end SSA.ResetSimulation.Proofs
