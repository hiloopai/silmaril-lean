module

public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.Old.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Triple.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Old.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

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

/-- The names of the memory with cells have those of the memory. -/
private theorem names_sub {B : Type} [Nominal 𝔸 B] (m m' : CMem 𝔸 Fam) (b : B) (V' : RA.View 𝔸) :
    D ∪ supp (𝔸 := 𝔸) m.1 ∪ supp (𝔸 := 𝔸) (((b, V'), m'.1) : (B × RA.View 𝔸) × Mem 𝔸) ⊆
      D ∪ supp (𝔸 := 𝔸) m ∪ supp (𝔸 := 𝔸) (((b, V'), m') : (B × RA.View 𝔸) × CMem 𝔸 Fam) := by
  have e1 : supp (𝔸 := 𝔸) m = supp m.1 ∪ supp m.2 := supp_prod m.1 m.2
  have e2 : supp (𝔸 := 𝔸) m' = supp m'.1 ∪ supp m'.2 := supp_prod m'.1 m'.2
  rw [supp_prod (b, V') m', supp_prod (b, V') m'.1, e1, e2]
  intro a ha
  simp only [Finset.mem_union] at ha ⊢
  tauto

theorem Protocols.proof_aSafe_old_base {k : SEOpD16} {v : Ref.TyDen (Std.base 𝔸) (Std.sigD16.esrc k)}
    {κ : Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k) → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X}
    (hsup : Supports (↑D : Set 𝔸)
      (Tree.node ⟨.inl (.inl k), v⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X))
    (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (hb : ∀ gm mm : Mem 𝔸, Join p.1.1 gm mm →
      (RAV.mach 𝔸).step ⟨k, (v, V)⟩ mm ≠ none ∧
        ∀ (B : Finset 𝔸) (b : Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k)) (V' : RA.View 𝔸) (mm' : Mem 𝔸),
          (RAV.mach 𝔸).ActStep ⟨k, (v, V)⟩ mm B (b, V') mm' → Disjoint B D →
          ∃ pm' : Mem 𝔸, Join pm' gm mm' ∧ ∀ D₂ : Finset 𝔸,
            D ∪ supp (𝔸 := 𝔸) mm ∪
                supp (𝔸 := 𝔸) (((b, V'), mm') : (Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k) × RA.View 𝔸) × Mem 𝔸) ⊆ D₂ →
              Protocols.ASafe semR app Q Sp D₂ V' (κ b) ((pm', p.1.2), p.2)) :
    Protocols.ASafe semR app Q Sp D V
      (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) κ) p := by
  refine RSafeX.fold (RSafeXF.of_old ?_ fun k' v' κ' e => ?_)
  · constructor <;> try other_node
    · exact hsup
    · exact hV
    · intro k' v' κ' e g m hj
      have ha := Tree.node_act_inj e
      cases ha
      obtain rfl := Tree.node_inj e
      obtain ⟨hnf, hst⟩ := hb g.1 m.1 hj.1
      refine ⟨(machC_step_ne_none _ m).2 hnf, fun B b V' m' hs hd => ?_⟩
      obtain ⟨hc, hs'⟩ := ActStep.ofC hs
      obtain ⟨pm', hj', hK⟩ := hst B b V' m'.1 hs' hd
      refine ⟨(pm', p.1.2), ⟨hj', ?_⟩, hK _
        (names_sub (B := Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k)) m m' b V')⟩
      show Join p.1.2 g.2 m'.2
      rw [hc]
      exact hj.2
  · have ha := Tree.node_act_inj e
    cases ha
    rfl

theorem Protocols.proof_aSafe_old_of_rSafeD {Fml₀ : Type} [Nominal 𝔸 Fml₀] {semR₀ : RSem 𝔸 (Mem 𝔸) Fml₀}
    {k : SEOpD16} {v : Ref.TyDen (Std.base 𝔸) (Std.sigD16.esrc k)}
    {κ : Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k) → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X}
    {Q₀ : RPostQ 𝔸 (Mem 𝔸) Fml₀ (Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k))} {Sp₀ : RPostS 𝔸 (Mem 𝔸) Fml₀}
    {tok₀ : Tok 𝔸 Fml₀}
    (h1 : RSafeD (RAV.mach 𝔸) semR₀ Q₀ Sp₀ D V
      (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml₀ (Std.asigD16 𝔸)).Act) Tree.ret) (p.1.1, tok₀))
    (hsup : Supports (↑D : Set 𝔸)
      (Tree.node ⟨.inl (.inl k), v⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X))
    (hκ : ∀ (D₁ D₂ : Finset 𝔸) (b : Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k)) (V' : RA.View 𝔸) (pm' : Mem 𝔸),
      D ⊆ D₁ → D₁ ⊆ D₂ → (b, V', (pm', tok₀)) ∈ Q₀ D₁ →
        Protocols.ASafe semR app Q Sp D₂ V' (κ b) ((pm', p.1.2), p.2)) :
    Protocols.ASafe semR app Q Sp D V
      (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) κ) p := by
  refine Protocols.proof_aSafe_old_base hsup h1.supp_view fun gm mm hj => ?_
  obtain ⟨hnf, hst⟩ := h1.unfold.base k v Tree.ret rfl gm mm hj
  refine ⟨hnf, fun B b V' mm' hs hd => ?_⟩
  obtain ⟨pm', hj', hr⟩ := hst B b V' mm' hs hd
  exact ⟨pm', hj', fun D₂ hD₂ => hκ _ D₂ b V' pm'
    (Finset.subset_union_left.trans Finset.subset_union_left) hD₂ (rSafeD_ret_iff.1 hr).2.2⟩

theorem Protocols.proof_aSafe_old_op {k : SEOpD16} {v : Ref.TyDen (Std.base 𝔸) (Std.sigD16.esrc k)}
    {B : Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k) → VAssn 𝔸 Fam Fml} (hv : supp (𝔸 := 𝔸) v ⊆ D)
    (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (hb : ∀ gm mm : Mem 𝔸, Join p.1.1 gm mm →
      (RAV.mach 𝔸).step ⟨k, (v, V)⟩ mm ≠ none ∧
        ∀ (B₀ : Finset 𝔸) (b : Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k)) (V' : RA.View 𝔸) (mm' : Mem 𝔸),
          (RAV.mach 𝔸).ActStep ⟨k, (v, V)⟩ mm B₀ (b, V') mm' → Disjoint B₀ D →
          ∃ pm' : Mem 𝔸, Join pm' gm mm' ∧ ((pm', p.1.2), p.2) ∈ B b V') :
    Protocols.ASafe semR app (retPost B) Sp D V
      (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret) p := by
  have hsup : Supports (↑D : Set 𝔸)
      (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret) :=
    Tree.supports_op (a := (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act)) fun π hπ =>
      ActSig.Act.ext rfl (heq_of_eq (smul_eq_of_fixes_supp fun a ha => hπ a (hv ha)))
  refine Protocols.proof_aSafe_old_base hsup hV fun gm mm hj => ?_
  obtain ⟨hnf, hst⟩ := hb gm mm hj
  refine ⟨hnf, fun B₀ b V' mm' hs hd => ?_⟩
  obtain ⟨pm', hj', hm⟩ := hst B₀ b V' mm' hs hd
  refine ⟨pm', hj', fun D₂ hD₂ => ?_⟩
  have hs2 : supp (𝔸 := 𝔸) (((b, V'), mm') : (Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k) × RA.View 𝔸) × Mem 𝔸) ⊆ D₂ :=
    Finset.subset_union_right.trans hD₂
  rw [supp_prod, supp_prod] at hs2
  exact rSafeX_ret_iff.2
    ⟨supports_ret_of ((Finset.subset_union_left.trans Finset.subset_union_left).trans hs2),
      (Finset.subset_union_right.trans Finset.subset_union_left).trans hs2, hm⟩

section Heap

variable {s : Finset 𝔸}

omit [Infinite 𝔸] in
private theorem insert_single (l : 𝔸) (x y : Excl (Hist 𝔸)) :
    (FMap.single l x).insert l y = FMap.single l y := by
  refine FMap.ext_val (funext fun a => ?_)
  by_cases h : a = l
  · rw [h, FMap.val_insert_self, FMap.val_single_self]
  · rw [FMap.val_insert_of_ne _ h, FMap.val_single_of_ne h, FMap.val_single_of_ne h]

theorem Protocols.ATriple.proof_read {l : 𝔸} {v : Val 𝔸} (hl : l ∈ s) :
    Protocols.ATriple semR app s (ptsTo Fam Fml l v)
      (Tree.node (⟨.inl (.inl SEOpD16.read), l⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret)
      fun x => vstar (vpure 𝔸 Fam Fml (x = v)) (ptsTo Fam Fml l v) := by
  rintro D V p hs hV ⟨h, rfl, hVw, hTs, rfl⟩
  refine Protocols.proof_aSafe_old_op (k := SEOpD16.read) (v := l) ?_ hV fun gm mm hj => ?_
  · rw [supp_name]
    exact Finset.singleton_subset_iff.2 (hs hl)
  have e : mm.val l = some ⟨h⟩ := FMap.excl_join_val_left hj (FMap.val_single_self l _)
  refine ⟨by rw [RAV.step_read e hTs]; exact Option.some_ne_none _, ?_⟩
  rintro B₀ b V' mm' ⟨O, hstep, hmem, hsub, -⟩ -
  obtain ⟨-, rfl, rfl, rfl, rfl⟩ := RAV.read_mem e hstep hmem hsub
  refine ⟨_, hj, ?_⟩
  rw [RA.View.sup_eq_left hVw]
  exact ⟨emp, hpt Fam Fml l h, join_comm (join_emp _), ⟨rfl, rfl⟩, h, rfl, hVw, hTs, rfl⟩

theorem Protocols.ATriple.proof_write {l : 𝔸} {v w : Val 𝔸} (hl : l ∈ s) (hw : supp (𝔸 := 𝔸) w ⊆ s) :
    Protocols.ATriple semR app s (ptsTo Fam Fml l v)
      (Tree.node (⟨.inl (.inl SEOpD16.write), (l, w)⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret)
      fun _ => ptsTo Fam Fml l w := by
  rintro D V p hs hV ⟨h, rfl, -, hTs, rfl⟩
  refine Protocols.proof_aSafe_old_op (k := SEOpD16.write) (v := (l, w)) ?_ hV fun gm mm hj => ?_
  · rw [supp_prod, supp_name]
    exact Finset.union_subset (Finset.singleton_subset_iff.2 (hs hl)) (hw.trans hs)
  replace hj : Join (FMap.single l (⟨h⟩ : Excl (Hist 𝔸))) gm mm := hj
  have e : mm.val l = some ⟨h⟩ := FMap.excl_join_val_left hj (FMap.val_single_self l _)
  have hfirst : h.firstTs ≤ V.ts l := (Hist.firstTs_le (Hist.msg_lastTs_ne h)).trans hTs
  refine ⟨by rw [RAV.step_write e hfirst]; exact Option.some_ne_none _, ?_⟩
  rintro B₀ b V' mm' ⟨O, hstep, hmem, hsub, -⟩ -
  obtain ⟨-, rfl, t, ht, -, -, rfl, rfl⟩ := RAV.write_mem e hstep hmem hsub
  have hlg : l ∉ gm.dom :=
    FMap.excl_not_mem_right hj (FMap.mem_dom_of_eq_some (FMap.val_single_self l _))
  have hj' := RAV.join_wr hj hlg t ht w V
  unfold RAV.wr at hj'
  rw [insert_single] at hj'
  exact ⟨_, hj', Hist.one t ht (w, V.set l t), Hist.lastVal_one t ht w _,
    (Hist.lastVw_one t ht w _).le, by rw [Hist.lastTs_one, RA.View.set_ts_self], rfl⟩

theorem Protocols.ATriple.proof_alloc {v : Val 𝔸} (hv : supp (𝔸 := 𝔸) v ⊆ s) :
    Protocols.ATriple semR app s (vpure 𝔸 Fam Fml True)
      (Tree.node (⟨.inl (.inl SEOpD16.alloc), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret)
      fun l => ptsTo Fam Fml l v := by
  rintro D V p hs hV ⟨-, rfl⟩
  refine Protocols.proof_aSafe_old_op (k := SEOpD16.alloc) (v := v) (hv.trans hs) hV fun gm mm hj => ?_
  obtain rfl : mm = gm := join_func (join_comm hj) (join_emp gm)
  refine ⟨by rw [RAV.step_alloc]; exact Option.some_ne_none _, ?_⟩
  rintro B₀ b V' mm' ⟨O, hstep, hmem, hsub, -⟩ -
  obtain ⟨-, hbm, -, -, t, ht, rfl, rfl⟩ := RAV.alloc_mem hstep hmem hsub
  have hbd : b ∉ mm.dom := fun h => hbm (FMap.dom_subset_supp mm h)
  exact ⟨_, join_comm (FMap.join_single_of_not_mem hbd), Hist.one t ht (v, V.set b t),
    Hist.lastVal_one t ht v _, (Hist.lastVw_one t ht v _).le,
    by rw [Hist.lastTs_one, RA.View.set_ts_self], rfl⟩

theorem Protocols.ATriple.proof_free {l : 𝔸} {v : Val 𝔸} (hl : l ∈ s) :
    Protocols.ATriple semR app s (ptsTo Fam Fml l v)
      (Tree.node (⟨.inl (.inl SEOpD16.free), l⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret)
      fun _ => vpure 𝔸 Fam Fml True := by
  rintro D V p hs hV ⟨h, rfl, -, hTs, rfl⟩
  refine Protocols.proof_aSafe_old_op (k := SEOpD16.free) (v := l) ?_ hV fun gm mm hj => ?_
  · rw [supp_name]
    exact Finset.singleton_subset_iff.2 (hs hl)
  have e : mm.val l = some ⟨h⟩ := FMap.excl_join_val_left hj (FMap.val_single_self l _)
  have hfirst : h.firstTs ≤ V.ts l := (Hist.firstTs_le (Hist.msg_lastTs_ne h)).trans hTs
  refine ⟨by rw [RAV.step_free e hfirst]; exact Option.some_ne_none _, ?_⟩
  rintro B₀ b V' mm' ⟨O, hstep, hmem, hsub, -⟩ -
  obtain ⟨-, rfl, rfl, rfl⟩ := RAV.free_mem e hstep hmem hsub
  obtain rfl : FMap.erase mm l = gm := join_cancel (FMap.join_erase_single e) (join_comm hj)
  exact ⟨emp, join_comm (join_emp _), trivial, rfl⟩

end Heap

end Old

section TR2

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {X : Type} [Nominal 𝔸 X]
  {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Sp : RPostS 𝔸 (CMem 𝔸 Fam) Fml} {D : Finset 𝔸}
  {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml}

omit [Nominal 𝔸 X] in
theorem NoAt.proof_xOld_protocol {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} (h : NoAt c) :
    XOld (Protocols.atFam semR app) c := fun k v κ e => by
  cases k with
  | inl k => rfl
  | inr k => exact (h.root ⟨k, v, κ, e⟩).elim

theorem Protocols.proof_aSafe_iff_of_noAt {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} (hc : NoAt c) :
    Protocols.ASafe semR app Q Sp D V c p ↔ RSafeD (machC 𝔸 Fam) semR Q Sp D V c p := by
  constructor
  · intro hs
    refine RSafeD.coind (R := fun Q Sp D V c p => NoAt c ∧ Protocols.ASafe semR app Q Sp D V c p) ?_
      ⟨hc, hs⟩
    rintro Q Sp D V c p ⟨hc, hs⟩
    exact (hs.unfold.old hc.proof_xOld_protocol).sub_map fun a κ e r _ _ _ _ _ hr => ⟨(e ▸ hc).sub r, hr⟩
  · intro hs
    refine RSafeX.coind (R := fun Q Sp D V c p => NoAt c ∧ RSafeD (machC 𝔸 Fam) semR Q Sp D V c p)
      ?_ ⟨hc, hs⟩
    rintro Q Sp D V c p ⟨hc, hs⟩
    exact RSafeXF.of_old
      (hs.unfold.sub_map fun a κ e r _ _ _ _ _ hr => ⟨(e ▸ hc).sub r, hr⟩) hc.proof_xOld_protocol

end TR2

end Atomic

end RAV

end SSA
