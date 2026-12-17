module

public import Silmaril.SSA.RoundNames.Nested.Defs
import Silmaril.SSA.RoundNames.Observation.Thms
import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawNewlockR.Thms
import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRCut.Thms
import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRCong.Thms
import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms
import Silmaril.SSA.Krishnaswami.Std.Specs.Thms
import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms

namespace SSA.Pool.RoundNames.Nested.Proofs
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open Designated.SC.Std

variable {x w a : 𝔸} {D : Finset 𝔸}

public theorem precise (R : Formula 𝔸) : Precise meaning R := by
  rintro z p q hp hq ⟨f, hf⟩ ⟨g, hg⟩
  rcases R with x | ⟨a, x⟩
  · obtain ⟨v, rfl⟩ := hp
    obtain ⟨v', rfl⟩ := hq
    have eq := (Std.of_join_single hf.1).1.symm.trans (Std.of_join_single hg.1).1
    rw [Option.some.inj eq]
  · exact hp.trans hq.symm

public theorem equivariant (π : FinPerm 𝔸) (R : Formula 𝔸) (p : Resource 𝔸) (ok : p ∈ meaning R) :
    π • p ∈ meaning (π • R) := by
  rcases R with x | ⟨a, x⟩
  · obtain ⟨v, rfl⟩ := ok
    exact ⟨π • v, Prod.ext (Heap.smul_single π x v).symm (NomSepAlg.smul_emp π).symm⟩
  · subst p
    exact smul_cell π a _

public theorem point_names (x : 𝔸) (v : Val 𝔸) : supp (point x v) = insert x v.names := by
  simp [point, supp_prod, Heap.supp_single, NomSepAlg.supp_emp, Val.supp_eq]

private noncomputable abbrev TS (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :=
  thrSigF 𝔸 (Formula 𝔸) (model 𝔸).sig

private abbrev wa (x : 𝔸) (v : Val 𝔸) : (TS 𝔸).Act :=
  ⟨.inl (.inl Std.SEOpD16.write), (x, v)⟩

private theorem clear_eq (x : 𝔸) : clear x =
    Tree.node (wa x (.num 0)) (fun _ => Tree.ret PUnit.unit) := by
  erw [clear, writeT, Tree.op, Tree.thrF_node]
  congr 1
  funext b
  exact Tree.thrF_ret b

private theorem smul_clear (π : FinPerm 𝔸) (x : 𝔸) : π • clear x = clear (π x) := by
  erw [clear_eq, Tree.smul_node, clear_eq]
  simp only [Tree.smul_ret]
  rfl

private theorem smul_destroy (π : FinPerm 𝔸) (a : 𝔸) (c : Code 𝔸) :
    π • destroyN a c = destroyN (π a) (π • c) := by
  rw [Tree.smul_node]
  rfl

private theorem smul_outer (π : FinPerm 𝔸) (x a : 𝔸) : π • outer x a = outer (π x) (π a) := by
  erw [outer, newlockN, Tree.smul_node]
  change newlockN (.inr (π a, π x)) (fun b => π • destroyN (π⁻¹ b) (destroyN a (clear x))) = _
  unfold outer
  apply congrArg (newlockN _)
  funext b
  erw [smul_destroy, smul_destroy, smul_clear]
  simp

private theorem supports_wrap (hx : x ∈ D) : Supports (↑D : Set 𝔸) (wrap x) := by
  apply supports_node_fun (sd := D) _ _ (Finset.Subset.refl _)
  · intro π fix
    change (⟨.inr .newlock, Sum.inl (π x)⟩ : (thrSigF 𝔸 (Formula 𝔸) (model 𝔸).sig).Act) = _
    rw [fix x hx]
  · intro π fix z
    exact (smul_outer π x z).trans (congrArg (fun y => outer y (π z)) (fix x hx))

private theorem supports_clear (hx : x ∈ D) : Supports (↑D : Set 𝔸) (clear x) :=
  fun π fix => (smul_clear π x).trans (congrArg clear (fix x hx))

private theorem supports_destroy (ha : a ∈ D) {c : Code 𝔸} (hc : Supports (↑D : Set 𝔸) c) :
    Supports (↑D : Set 𝔸) (destroyN a c) := by
  intro π fix
  erw [smul_destroy, fix a ha, hc π fix]

private theorem supports_wa (hx : x ∈ D) {v : Val 𝔸} (hv : supp v ⊆ D) :
    Supports (↑D : Set 𝔸) (wa x v) := by
  intro π fix
  change wa (π x) (π • v) = _
  rw [fix x hx, supports_iff_supp.mpr hv π fix]

private abbrev Safe (D : Finset 𝔸) (c : Code 𝔸) (p : Resource 𝔸) :=
  SafeRetRev (machine 𝔸) meaning D c p

private theorem write_safe {v v₀ : Val 𝔸} {κ : PUnit → Code 𝔸}
    {Q : Finset 𝔸 → Set (PUnit × Resource 𝔸)} (hx : x ∈ D) (hv : supp v ⊆ D)
    (hk : FunSupports (↑D : Set 𝔸) κ)
    (next : ∀ D', D ⊆ D' → (machine 𝔸).SafeDRev meaning Q (fun _ => ∅) D'
      (κ PUnit.unit) (point x v)) :
    (machine 𝔸).SafeDRev meaning Q (fun _ => ∅) D (Tree.node (wa x v) κ) (point x v₀) := by
  refine Machine.safeD_baseRev (supports_node_fun (supports_wa hx hv) hk (Finset.Subset.refl _)) ?_
  intro g z j
  have owned : x ∈ (point x v₀).1.dom := Std.mem_dom_single x v₀
  have here := mem_dom_left j owned
  constructor
  · erw [mt_step, Std.step_writeD16, ite_eq_left here]
    exact Option.some_ne_none _
  · rintro B b z' ⟨O, step, h, sub, _⟩ _
    erw [mt_step] at step
    obtain ⟨_, rfl⟩ := Std.write_memD16 here step h sub
    have write := Heap.join_set j (Heap.not_mem_right j owned) v
    erw [Std.set_single] at write
    exact ⟨_, write, next _ (Finset.subset_union_left.trans Finset.subset_union_left)⟩

private theorem clear_safe (hx : x ∈ D) (v : Val 𝔸) : Safe D (clear x) (point x v) := by
  rw [clear_eq]
  refine write_safe hx (by simp [Val.supp_eq]) (fun π _ _ => Tree.smul_ret π _) ?_
  exact fun _ _ => Machine.safeD_retRev (fun π _ => Tree.smul_ret π _) (Set.mem_univ _)

private theorem destroy_safe (hx : x ∈ D) (ha : a ∈ D) :
    Safe D (destroyN a (clear x)) (key a (.inl x)) := by
  refine Machine.safeD_destroyRev (supports_destroy ha (supports_clear hx))
    (join_comm (join_emp _)) ?_
  rintro _ ⟨v, rfl⟩ _ j
  have eq := join_func j (join_comm (join_emp _))
  rw [eq]
  exact clear_safe (Finset.mem_union_left _ hx) v

private theorem outer_safe (hx : x ∈ D) (ha : a ∈ D) : Safe D (outer x a) (key a (.inl x)) := by
  have code : Supports (↑D : Set 𝔸) (outer x a) := by
    intro π h
    rw [smul_outer, h x hx, h a ha]
  refine Machine.safeD_newlockRev code (precise _) rfl (join_emp _) ?_
  intro b _ p j
  have hx' := Finset.mem_insert_of_mem (b := b) hx
  have ha' := Finset.mem_insert_of_mem (b := b) ha
  refine Machine.safeD_destroyRev (supports_destroy (Finset.mem_insert_self _ _)
    (supports_destroy ha' (supports_clear hx'))) j ?_
  rintro _ rfl _ h
  rw [join_func h (join_comm (join_emp _))]
  exact destroy_safe (Finset.mem_union_left _ hx') (Finset.mem_union_left _ ha')


private theorem node_congr {a : (TS 𝔸).Act} {κ κ' : (TS 𝔸).R a → Code 𝔸} {p : Resource 𝔸}
    {Q : Set ((TS 𝔸).R a × Resource 𝔸)}
    (hk : FunSupports (↑D : Set 𝔸) κ) (hk' : FunSupports (↑D : Set 𝔸) κ')
    (hop : (machine 𝔸).SafeDRev meaning (fun _ => Q) (fun _ => ∅) D (Tree.op a) p)
    (next : ∀ D' b p', D ⊆ D' → Supports (↑D' : Set 𝔸) b → (b, p') ∈ Q →
      EquivRet (machine 𝔸) meaning D' (κ b) (κ' b) p') :
    EquivRet (machine 𝔸) meaning D (Tree.node a κ) (Tree.node a κ') p := by
  have pers := Designated.Ref.Model.mt_persAct (I := model 𝔸) Std.localActD16 Heap.w1
  constructor
  · exact LeR.node Heap.w1 pers mt_equivariant mt_noInvent equivariant
      (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl) hk hk' (Finset.Subset.refl _) hop
      (fun d b r more known mem => (next d b r more (Tree.supports_of_ret known) mem).1)
  · exact LeR.node Heap.w1 pers mt_equivariant mt_noInvent equivariant
      (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl) hk' hk (Finset.Subset.refl _) hop
      (fun d b r more known mem => (next d b r more (Tree.supports_of_ret known) mem).2)

private theorem unwrap (hx : x ∈ D) (v : Val 𝔸) :
    EquivRet (machine 𝔸) meaning D (wrap x) (clear x) (point x v) := by
  let d := fun a => destroyN a (clear x)
  have hk : FunSupports (↑D : Set 𝔸) d := by
    intro π h b
    erw [smul_destroy, supports_clear hx π h]
    rfl
  have ho : FunSupports (↑D : Set 𝔸) (outer x) := by
    intro π h b
    rw [smul_outer, h x hx]
    rfl
  let a : (TS 𝔸).Act := ⟨.inr .newlock, Sum.inl x⟩
  have ha : Supports (↑D : Set 𝔸) a := Tree.supports_node_act (supports_wrap hx)
  let Q : Set (𝔸 × Resource 𝔸) := {z | z.2 = key z.1 (.inl x)}
  have hop : (machine 𝔸).SafeDRev meaning (fun _ => Q) (fun _ => ∅) D (Tree.op a) (point x v) := by
    refine Machine.safeD_newlockRev (Tree.supports_op ha) (precise _) ⟨v, rfl⟩ (join_emp _) ?_
    intro ℓ _ _ j
    refine Machine.safeD_retRev ?_ (join_func j (join_comm (join_emp _)))
    intro π fix
    exact (Tree.smul_ret π _).trans (congrArg Tree.ret (fix ℓ (Finset.mem_insert_self _ _)))
  have eq : EquivRet (machine 𝔸) meaning D (wrap x) (newlockN (.inl x) d) (point x v) := by
    refine node_congr (a := a) ho hk hop ?_
    intro D' ℓ p more known mem
    change p = key (𝔸 := 𝔸) ℓ (.inl x) at mem
    subst p
    have hl := mem_of_supports_name (𝔸 := 𝔸) known
    exact EquivR.newlock_destroy Heap.w1 mt_equivariant equivariant (fun _ _ _ => Set.Subset.rfl)
      (outer_safe (more hx) hl) (destroy_safe (more hx) hl)
  have safe : Safe D (newlockN (.inl x) d) (point x v) := by
    refine Machine.safeD_newlockRev (supports_node_fun ha hk (Finset.Subset.refl _)) (precise _)
      ⟨v, rfl⟩ (join_emp _) ?_
    intro ℓ _ _ j
    rw [join_func j (join_comm (join_emp _))]
    exact destroy_safe (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self _ _)
  exact eq.trans (EquivR.newlock_destroy Heap.w1 mt_equivariant equivariant
    (fun _ _ _ => Set.Subset.rfl) safe (clear_safe hx v))

private theorem transient_eq (x w : 𝔸) :
    Tree.thrF (Tree.bind (writeT x (.name w)) fun _ => writeT x (.num 0)) =
      writeThen x w (clear x) := by
  erw [writeT, Tree.op, Tree.bind_node, Tree.thrF_node]
  unfold writeThen
  congr 1
  funext b
  erw [Tree.ret_bind]
  rfl

/-- The intervening hidden states do not even change the five-clause
pool order. This is equality beside every admissible named observer. -/
public theorem equivalent (hx : x ∈ D) (hw : w ∈ D) :
    EquivRet (machine 𝔸) meaning D (hide x w) (clear x) (point x (.num 0)) := by
  have hv : supp (Val.name w) ⊆ D := by simpa [Val.supp_eq] using hw
  have hn : supp (Val.num 0 : Val 𝔸) ⊆ D := by simp [Val.supp_eq]
  let Q : Set (PUnit × Resource 𝔸) := {z | z.2 = point x (.name w)}
  have hop : (machine 𝔸).SafeDRev meaning (fun _ => Q) (fun _ => ∅) D
      (Tree.op (wa x (.name w))) (point x (.num 0)) :=
    write_safe hx hv (fun π _ _ => Tree.smul_ret π _) (fun _ _ =>
      Machine.safeD_retRev (fun π _ => Tree.smul_ret π _) rfl)
  have hk : FunSupports (↑D : Set 𝔸) (fun _ : PUnit => clear x) := fun π h _ => supports_clear hx π h
  have cancel : EquivRet (machine 𝔸) meaning D (hide x w) (writeThen x w (clear x))
      (point x (.num 0)) := by
    refine node_congr (a := wa x (.name w)) (fun π h _ => supports_wrap hx π h) hk hop ?_
    intro D' _ p more _ mem
    change p = point x (.name w) at mem
    rw [mem]
    exact unwrap (more hx) _
  have safe : Safe D (writeThen x w (clear x)) (point x (.num 0)) :=
    write_safe hx hv hk (fun _ more => clear_safe (more hx) _)
  have start : supp (point x (.num 0)) ⊆ D := by simpa [point_names] using hx
  have heap : supp (Heap.single x (.num 0)) ⊆ D := by simpa [Heap.supp_single, Val.supp_eq] using hx
  have second := supports_writeT hx hn
  have both : Supports (↑D : Set 𝔸) (Tree.bind (writeT x (.name w)) fun _ => writeT x (.num 0)) := by
    have f : FunSupports (↑D : Set 𝔸) (fun _ : PUnit => writeT x (.num 0)) := fun π h _ => second π h
    simpa only [Set.union_self] using Tree.supports_bind (supports_writeT hx hv) f
  apply cancel.trans
  rw [← transient_eq] at safe ⊢
  exact EquivRet.of_agreeNom Heap.w1 mt_equivariant mt_noInvent equivariant mt_not_blocked
    start both second safe (clear_safe hx _) (agreeNom_write_write (Std.mem_dom_single _ _) heap hn)

public theorem target_apart {t : 𝔸} (addr : w ≠ x) (id : w ≠ t) :
    Apart w (Cfg.one Tbl.nil t (clear x) (point x (.num 0)) none) := by
  refine apart_one (s := {t, x}) (by simp [addr, id]) (by simp) (supports_clear (by simp)) ?_ (by simp)
  simp [point_names]

end SSA.Pool.RoundNames.Nested.Proofs
