module

public import Silmaril.SSA.Refinement.NaturalOrder.TransferDefs
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Transfer

/-! Standard-model calculations for Neel Krishnaswami's *ssa-v2* §§N6–N8.
The singleton and handle arguments adapt Silmaril's `Refinement.Outbox.N5`. -/

public section

namespace SSA.Refinement.NaturalOrder

open Nom SepAlg Machine Outbox.N5
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {D : Finset A} {l : A} {P : Finset A → Set (X × Resources A)}
  {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "Tsig" => thrSigF A (Std.Fml A) (Ref.ModelD16.sig (Std.modelD16 A))

namespace N6.Proofs

open Pool

/-- Specialize Krishnaswami's two fork–join simulations, retaining the
actual split and the child safety premise instead of parent join safety. -/
theorem transfer_shows {F : Std.Fml A} {r : Program A X} {p : Resources A}
    (hF : Supports (↑D : Set A) F) (hp : p ∈ sem F)
    (hs : (M).SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D r p) :
    ShowsLeS M sem (fun _ => ∅) D (transfer F r) r p ∧
      ShowsLeS M sem (fun _ => ∅) D r (transfer F r) p := by
  let c : Program A PUnit := Tree.ret .unit
  let κs : (Tsig).R ⟨.inr .stop, .unit⟩ → Program A X := fun _ => ⊥
  have eq : transfer F r = Tree.node ⟨.inr .fork, (F, F)⟩ (fjK κs c r) := by
    simp only [transfer, fjK, c, κs, Tree.ret_bind]
  have hsup := supports_transfer hF hs.supports
  rw [eq] at hsup ⊢
  have ec : c.bind (fun _ => r) = r := Tree.ret_bind ..
  have hc : Tree.ChildStops c := Tree.childStops_ret PUnit.unit
  constructor
  · refine showsLeS_iff.mpr fun E _ K q t T o hd _ _ _ => ?_
    have hs' := hs.weaken hd (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)
    rw [← ec] at hs'
    have h := PoolLe.of_isim (fj_isim hc) (fun _ _ _ h => h.same)
      (FJRel.start («M» := M) («sem» := sem) (E := E) (t := t) (P := F) (Q := F) (κs := κs)
        (T := T) (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q)
        (Finset.Subset.refl K) hs')
    rw [ec] at h
    exact h
  · refine showsLeS_iff.mpr fun E _ K q t T o hd he _ hf => ?_
    obtain ⟨z, fit⟩ := (fits_one_iff (c' := Tree.node ⟨.inr .fork, (F, F)⟩ (fjK κs c r))).mp hf
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (K ∪ supp z.1 ∪ T.th.dom ∪ z.2.2.2.dom ∪ {t})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at ha
    obtain ⟨⟨⟨⟨haK, haz⟩, haT⟩, har⟩, hat⟩ := ha
    have hTa := FMap.not_mem_dom_iff.mp haT
    have ht : (Cfg.one T t (Tree.node ⟨.inr .fork, (F, F)⟩ (fjK κs c r)) p o).pool.val t =
        some (Tree.node ⟨.inr .fork, (F, F)⟩ (fjK κs c r), p) := FMap.val_single_self ..
    have hj := join_comm (join_emp (hdl (Heap A) a F))
    have st := Step.fork («M» := M) («sem» := sem) (g := E.part q) ht (Std.precise F) hp (join_emp p)
      (show a ∉ (FMap.single t _).dom from FMap.not_mem_dom_iff.mpr (by simp [hat]))
      (show a ∉ (FMap.empty : FMap A (X × Resources A)).dom by simp)
      (TAct.fork a F hTa hj) fit.prod har
    have e := EStep.mk (D := K) fit st
      (Finset.disjoint_singleton_left.mpr fun h => (Finset.mem_union.mp h).elim haK haz)
    let K' := K ∪ {a} ∪ supp z.1
    have hK' : K ⊆ K' := Finset.subset_union_left.trans Finset.subset_union_left
    have ha' : a ∈ K' := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self a))
    have known := he.known (hs.supports.mono (Finset.coe_subset.mpr hd))
    refine PoolLe.of_sreach_le Heap.w1 Std.mt_equivariantD16 (Std.thr A).sem_smul known
      (he.known (hsup.mono (Finset.coe_subset.mpr hd))) hK' (Relation.ReflTransGen.single e) ?_
    have child : (M).SafeDRev sem (fun _ => ∅) (fun _ => sem F) K' (c.bind fun _ => stopN κs) p := by
      rw [show c = Tree.ret .unit from rfl, Tree.ret_bind]
      exact safeD_stopRev (Tree.supports_node_const (fun _ _ => rfl) (fun π _ => Tree.smul_bot π)) hp
    have hserial := hs.weaken (hd.trans hK') (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)
    rw [← ec] at hserial known
    have h := PoolLe.of_isim (jf_isim Heap.w1) (fun _ _ _ h => h.same)
      (JFRel.mid (Finset.Subset.refl _) ha'
        (FJMid.start hat hTa (tokOne_val_of_ne hat o) rfl (join_emp p) hj) hc
        hserial child (known.mono hK') (st.fits ⟨z, fit⟩))
    rw [ec] at h
    exact h

theorem test_eq (hl : l ∈ D) :
    EquivSRev M sem (fun _ => ∅) D (test l) (Tree.ret .unit) (part l (.num 0)) := by
  have hs : (M).SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (test l) (part l (.num 0)) :=
    (safe_test hl).weaken (Finset.Subset.refl _) (fun _ _ _ => Set.subset_univ _) (fun _ _ _ => Set.Subset.rfl)
  have hr : (M).SafeDRev sem (fun _ => Set.univ) (fun _ => ∅)
      D (Tree.ret .unit : Code A) (part l (.num 0)) :=
    safeD_retRev (fun π _ => Tree.smul_ret π _) trivial
  refine EquivSRev.of_cut Heap.w1 Std.mt_equivariantD16 Std.mt_noInventD16
    (Std.thr A).sem_smul hs.supports hr.supports hs hr ?_
  have hmem := Std.agreeNom_readD16 (Std.single_val_self l (.num 0)) D
  rw [Std.act_readD16] at hmem
  have hc : Supports (↑D : Set A) (Tree.op (Std.readAD16 l) : Tree (Std.modelD16 A).sig.R (Val A)) :=
    Tree.supports_op (fun _ hπ => congrArg Std.readAD16 (hπ l hl))
  have hh : supp (Heap.single l (.num 0)) ⊆ D := by simpa [Heap.supp_single, Val.supp_num] using hl
  let k : Val A → Code A := fun v => if v = .num 0 then Tree.ret .unit else bad l
  have hk : FunSupports (↑D : Set A) (fun v => Tree.cut (k v)) := by
    intro π hπ v
    have hv : π • k v = k (π • v) := Tree.smul_sub_of_supports (S := Tsig) hs.supports hπ v
    exact (Tree.smul_cut π (k v)).trans (congrArg Tree.cut hv)
  have h := AgreeNom.bind_ret_left Std.mt_equivariantD16 Std.mt_noInventD16 Heap.w1 hc hh hk hmem
  erw [Tree.op, Tree.bind_node (R := (Std.modelD16 A).sig.R)] at h
  have ek : (fun b : Val A => (Tree.ret b).bind (fun v => Tree.cut (k v))) = fun b => Tree.cut (k b) :=
    funext fun b => Tree.ret_bind ..
  erw [ek] at h
  erw [test, read, Tree.cut_node (S := (Std.modelD16 A).sig) (.inl Std.SEOpD16.read)]
  exact h

theorem observations (hl : l ∈ D) :
    ShowsLeS M sem (fun _ => ∅) D (N6.program l) (Tree.ret .unit) (part l (.num 0)) ∧
      ShowsLeS M sem (fun _ => ∅) D (Tree.ret .unit) (N6.program l) (part l (.num 0)) := by
  have he := test_eq hl
  obtain ⟨h₁, h₂⟩ := transfer_shows (F := occupied l) (fun _ hπ => congrArg occupied (hπ l hl))
    ⟨_, rfl⟩ he.1.safe
  exact ⟨h₁.trans he.1.shows, he.2.shows.trans h₂⟩

end N6.Proofs
end SSA.Refinement.NaturalOrder
