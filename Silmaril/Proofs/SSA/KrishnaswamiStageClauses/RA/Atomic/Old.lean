module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Old.Thms
public import Silmaril.SSA.KrishnaswamiMessage.RA.Atomic.Triple.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Run.Support.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Old.lean
   Revision ba3d87698082dbf9c06f1f019977db8371870361. See docs/ssa/ssa-v2/krishnaswami-stage-clauses.md. -/

public section

namespace SSA


open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic.Protocols

open _root_.SSA.Std (SEOpD16)

section Old

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {X : Type} [Nominal 𝔸 X]
  {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Sp : RPostS 𝔸 (CMem 𝔸 Fam) Fml} {D : Finset 𝔸}
  {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml}

/-- A clause of `RSafeDF` for another kind of node holds of a node. -/
local macro "other_node" : tactic =>
  `(tactic| (intros; first
      | (have h := Tree.node_kind_eq ‹Tree.node _ _ = Tree.node _ _›; cases h; done)
      | exact (Tree.ret_ne_node _ _ _ (Eq.symm ‹Tree.node _ _ = Tree.ret _›)).elim))

theorem proof_aSafe_old_opQ {k : SEOpD16} {v : Ref.TyDen (Std.base 𝔸) (Std.sigD16.esrc k)}
    {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml (Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k))}
    (hv : supp (𝔸 := 𝔸) v ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (hb : ∀ gm mm : Mem 𝔸, Join p.1.1 gm mm →
      (RAV.mach 𝔸).step ⟨k, (v, V)⟩ mm ≠ none ∧
        ∀ (B₀ : Finset 𝔸) (b : Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k)) (V' : RA.View 𝔸) (mm' : Mem 𝔸),
          (RAV.mach 𝔸).ActStep ⟨k, (v, V)⟩ mm B₀ (b, V') mm' → Disjoint B₀ D →
          ∃ pm' : Mem 𝔸, Join pm' gm mm' ∧ ∀ D₂, (b, V', ((pm', p.1.2), p.2)) ∈ Q D₂) :
    ASafe semR app Q Sp D V
      (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret) p := by
  have hsup : Supports (↑D : Set 𝔸)
      (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret) :=
    Tree.supports_op (a := (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act)) fun π hπ =>
      ActSig.Act.ext rfl (heq_of_eq (smul_eq_of_fixes_supp fun a ha => hπ a (hv ha)))
  refine aSafe_old_base hsup hV fun gm mm hj => ?_
  obtain ⟨hnf, hst⟩ := hb gm mm hj
  refine ⟨hnf, fun B₀ b V' mm' hs hd => ?_⟩
  obtain ⟨pm', hj', hm⟩ := hst B₀ b V' mm' hs hd
  refine ⟨pm', hj', fun D₂ hD₂ => ?_⟩
  have hs2 : supp (𝔸 := 𝔸) (((b, V'), mm') : (Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k) × RA.View 𝔸) × Mem 𝔸) ⊆ D₂ :=
    Finset.subset_union_right.trans hD₂
  rw [supp_prod, supp_prod] at hs2
  exact rSafeX_ret_iff.2
    ⟨Machine.ret_supported ((Finset.subset_union_left.trans Finset.subset_union_left).trans hs2),
      (Finset.subset_union_right.trans Finset.subset_union_left).trans hs2, hm D₂⟩

theorem proof_aSafe_old_op_of_opQ {k : SEOpD16} {v : Ref.TyDen (Std.base 𝔸) (Std.sigD16.esrc k)}
    {B : Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k) → VAssn 𝔸 Fam Fml} (hv : supp (𝔸 := 𝔸) v ⊆ D)
    (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (hb : ∀ gm mm : Mem 𝔸, Join p.1.1 gm mm →
      (RAV.mach 𝔸).step ⟨k, (v, V)⟩ mm ≠ none ∧
        ∀ (B₀ : Finset 𝔸) (b : Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k)) (V' : RA.View 𝔸) (mm' : Mem 𝔸),
          (RAV.mach 𝔸).ActStep ⟨k, (v, V)⟩ mm B₀ (b, V') mm' → Disjoint B₀ D →
          ∃ pm' : Mem 𝔸, Join pm' gm mm' ∧ ((pm', p.1.2), p.2) ∈ B b V') :
    ASafe semR app (retPost B) Sp D V
      (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret) p :=
  proof_aSafe_old_opQ hv hV fun gm mm hj =>
    ⟨(hb gm mm hj).1, fun B₀ b V' mm' hs hd => by
      obtain ⟨pm', hj', hm⟩ := (hb gm mm hj).2 B₀ b V' mm' hs hd
      exact ⟨pm', hj', fun _ => hm⟩⟩

section Heap

variable {s : Finset 𝔸}

theorem proof_aSafe_alloc {v : Val 𝔸} (hv : supp (𝔸 := 𝔸) v ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) :
    ASafe semR app (fun _ => {y | y.2.2 ∈ ptsTo Fam Fml y.1 v y.2.1 ∧ y.1 ∉ D}) Sp D V
      (Tree.node (⟨.inl (.inl SEOpD16.alloc), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret) emp := by
  refine proof_aSafe_old_opQ (k := SEOpD16.alloc) (v := v) hv hV fun gm mm hj => ?_
  obtain rfl : mm = gm := join_func (join_comm hj) (join_emp gm)
  refine ⟨by rw [RAV.step_alloc]; exact Option.some_ne_none _, ?_⟩
  rintro B₀ b V' mm' ⟨O, hstep, hmem, hsub, -⟩ hd
  obtain ⟨rfl, hbm, -, -, t, ht, rfl, rfl⟩ := RAV.alloc_mem hstep hmem hsub
  have hbd : b ∉ mm.dom := fun h => hbm (FMap.dom_subset_supp mm h)
  exact ⟨_, join_comm (FMap.join_single_of_not_mem hbd), fun _ =>
    ⟨⟨Hist.one t ht (v, V.set b t), Hist.lastVal_one t ht v _, (Hist.lastVw_one t ht v _).le,
      by rw [Hist.lastTs_one, RA.View.set_ts_self], rfl⟩, Finset.disjoint_singleton_left.1 hd⟩⟩

theorem ATriple.proof_flip {u : PUnit} :
    ATriple semR app s (vpure 𝔸 Fam Fml True)
      (Tree.node (⟨.inl (.inl SEOpD16.flip), u⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret)
      fun _ => vpure 𝔸 Fam Fml True := by
  rintro D V p hs hV ⟨-, rfl⟩
  refine proof_aSafe_old_op_of_opQ (k := SEOpD16.flip) (v := u)
    ((supp_subset fun _ _ => rfl).trans (Finset.empty_subset D)) hV fun gm mm hj => ?_
  obtain rfl : mm = gm := join_func (join_comm hj) (join_emp gm)
  refine ⟨by rw [RAV.step_flip]; exact Option.some_ne_none _, ?_⟩
  rintro B₀ b V' mm' ⟨O, hstep, hmem, hsub, -⟩ -
  obtain ⟨-, rfl, rfl⟩ := RAV.flip_mem hstep hmem hsub
  exact ⟨emp, join_comm (join_emp _), trivial, rfl⟩

end Heap

end Old

end Atomic.Protocols

end RAV

end SSA
