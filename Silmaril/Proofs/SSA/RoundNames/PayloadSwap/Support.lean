module

public import Silmaril.SSA.RoundNames.PayloadSwap.Defs
import Silmaril.SSA.KrishnaswamiTokNamed.Thms
import Silmaril.SSA.RoundNames.Repair.Thms

namespace SSA.Pool.RoundNames.PayloadSwap.Proofs
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {w v : A} {Q : Std.Fml A} {p r : Payload A}

/-- Equal heap domains for all parts satisfying a given standard body.
This uses the body grammar, an extra fact beyond (F) or (V). -/
public theorem domain_eq (φ : Std.Body A) (h : p ∈ φ.sem) (k : r ∈ φ.sem) :
    p.1.dom = r.1.dom := by
  induction φ generalizing p r with
  | emp | pt | lock | hdl => rw [show p = r from h.trans k.symm]
  | ptAny =>
    obtain ⟨_, rfl⟩ := h
    obtain ⟨_, rfl⟩ := k
    rfl
  | star _ _ ih ij =>
    obtain ⟨_, _, a, b, j⟩ := h
    obtain ⟨_, _, a', b', j'⟩ := k
    rw [Heap.join_dom j.1, Heap.join_dom j'.1, ih a a', ij b b']

omit [Infinite A] in
private theorem fixes_swap {w v : A} {D : Finset A} (hw : w ∉ D) (hv : v ∉ D) :
    ∀ a ∈ D, FinPerm.swap w v a = a :=
  fun _ h => FinPerm.swap_apply_of_ne_of_ne (fun e => hw (e ▸ h)) (fun e => hv (e ▸ h))

omit [Infinite A] in
private theorem names_perm (π : FinPerm A) (φ : Std.Body A) :
    (π • φ).names = φ.names.map π.toEmbedding := by
  induction φ with
  | pt a v => cases v <;> simp [Std.Body.names]
  | emp | ptAny => simp [Std.Body.names]
  | star _ _ left right => simp [Std.Body.names, left, right, Finset.map_union]
  | lock _ _ _ _ _ _ ih | hdl _ _ _ ih => simp [Std.Body.names, ih]

public theorem formula_names (Q : Std.Fml A) : supp Q = Q.body.names := by
  have sub : supp Q ⊆ Q.body.names :=
    supp_subset fun _ fix => Std.Fml.ext (Std.Body.smul_eq_self _ fix) rfl
  refine Finset.Subset.antisymm sub ?_
  intro a ha
  by_contra off
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset Q.body.names
  let π := FinPerm.swap a v
  have same : π • Q.body = Q.body :=
    congrArg Std.Fml.body (supp_supports Q π (fixes_swap off (fun h => hv (sub h))))
  apply hv
  rw [← same, names_perm]
  exact Finset.mem_map.mpr ⟨a, ha, FinPerm.swap_apply_left _ _⟩

/-- On the standard formula grammar, owned heap addresses are named by Q. -/
public theorem domain_support (h : r ∈ Q.sem) : r.1.dom ⊆ supp Q := by
  intro a ha
  by_contra off
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (supp Q ∪ r.1.dom)
  rw [Finset.mem_union, not_or] at hv
  let π := FinPerm.swap a v
  have sat := (Designated.SC.Std.thr A).sem_smul π Q r h
  rw [supp_supports Q π (fixes_swap off hv.1)] at sat
  have domains := domain_eq Q.body sat h
  change (π • r.1).dom = _ at domains
  rw [Heap.smul_dom] at domains
  apply hv.2
  rw [← domains]
  exact Finset.mem_map.mpr ⟨a, ha, FinPerm.swap_apply_left _ _⟩

private theorem fixes_body (π : FinPerm A) (φ : Std.Body A)
    (sat : r ∈ φ.sem) (fix : ∀ a ∈ supp r, π a = a) : π • φ = φ := by
  induction φ generalizing r with
  | emp => rfl
  | pt a x =>
    change r = _ at sat
    subst r
    rw [Std.statePart, supp_prod, Heap.supp_single] at fix
    have key := fix a (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    have val := supp_supports x π (fun b hb => fix b (Finset.mem_union_left _ (Finset.mem_insert_of_mem hb)))
    rw [Std.Body.smul_pt, key, val]
  | ptAny a =>
    obtain ⟨_, rfl⟩ := sat
    rw [Std.statePart, supp_prod, Heap.supp_single] at fix
    rw [Std.Body.smul_ptAny, fix a (Finset.mem_union_left _ (Finset.mem_insert_self _ _))]
  | star _ _ ih ij =>
    obtain ⟨_, _, left, right, join⟩ := sat
    rw [part_W1 Heap.w1 _ _ _ join] at fix
    rw [Std.Body.smul_star, ih left (fun a ha => fix a (Finset.mem_union_left _ ha)),
      ij right (fun a ha => fix a (Finset.mem_union_right _ ha))]
  | lock _ _ _ a R n _ =>
    change r = _ at sat
    subst r
    rw [supp_cell] at fix
    have formula := supp_supports (Std.Fml.mk R n) π (fun b hb => fix b (Finset.mem_insert_of_mem hb))
    have body : π • R = R := congrArg Std.Fml.body formula
    rw [Std.Body.smul_lock, fix a (Finset.mem_insert_self _ _), body]
  | hdl a R n _ =>
    change r = _ at sat
    subst r
    rw [supp_hdl] at fix
    have formula := supp_supports (Std.Fml.mk R n) π (fun b hb => fix b (Finset.mem_insert_of_mem hb))
    have body : π • R = R := congrArg Std.Fml.body formula
    rw [Std.Body.smul_hdl, fix a (Finset.mem_insert_self _ _), body]

public theorem formula_support (sat : r ∈ Q.sem) : supp (𝔸 := A) Q ⊆ supp r :=
  supp_subset fun π fix => Std.Fml.ext (fixes_body π Q.body sat fix) rfl

public theorem payload_support (sat : r ∈ Q.sem) : supp r = supp Q ∪ r.1.rng := by
  apply Finset.Subset.antisymm
  · rw [supp_prod, Heap.supp_eq]
    exact Finset.union_subset (Finset.union_subset_union_left (domain_support sat))
      ((Std.tokNamed A Q r sat).trans Finset.subset_union_left)
  · refine Finset.union_subset (formula_support sat) ?_
    rw [supp_prod, Heap.supp_eq]
    exact Finset.subset_union_right.trans Finset.subset_union_left

public theorem value_iff (sat : r ∈ Q.sem) (off : w ∉ supp Q) :
    w ∈ supp r ↔ ∃ a, r.1.val a = some (.name w) := by
  rw [payload_support sat, Finset.mem_union, or_iff_right off, Heap.mem_rng]

public theorem permute (sat : r ∈ Q.sem) (π : FinPerm A) (fix : ∀ a ∈ supp Q, π a = a) :
    SameLayout r (π • r) ∧ π • r ∈ Q.sem ∧
      ∀ h z : Heap A, Join h r.1 z → ∃ z', Join h (π • r.1) z' := by
  have dom : ∀ a ∈ r.1.dom, π a = a := fun a ha => fix a (domain_support sat ha)
  have good := (Designated.SC.Std.thr A).sem_smul π Q r sat
  rw [supp_supports Q π fix] at good
  have token := Std.tokNamed A Q r sat
  have layout : SameLayout r (π • r) :=
    ⟨domain_eq Q.body good sat, supp_supports r.2 π (fun a ha => fix a (token ha))⟩
  exact ⟨layout, good, fun h z j => Std.heap_valSwap h r.1 z π j dom⟩

public theorem replace_spec (sat : r ∈ Q.sem) (ok : Admissible w v Q r) :
    SameLayout r (replace w v r) ∧ replace w v r ∈ Q.sem ∧ w ∉ supp (replace w v r) := by
  by_cases h : w ∈ supp r
  · obtain ⟨off, fresh⟩ := ok h
    have fix := fixes_swap off (fun hv => fresh (formula_support sat hv))
    obtain ⟨shape, good, _⟩ := permute sat _ fix
    rw [replace, ite_eq_left h]
    refine ⟨shape, good, ?_⟩
    rw [supp_smul]
    intro mem
    obtain ⟨a, ha, eq⟩ := Finset.mem_map.mp mem
    have : a = v := (FinPerm.swap w v).toEmbedding.injective (eq.trans (FinPerm.swap_apply_right _ _).symm)
    exact fresh (this ▸ ha)
  · rw [replace, ite_eq_right h]
    exact ⟨⟨rfl, rfl⟩, sat, h⟩

public theorem replace_bound (w v : A) (r : Payload A) :
    supp (𝔸 := A) (replace w v r) ⊆ insert v (supp r) := by
  by_cases h : w ∈ supp r
  · rw [replace, ite_eq_left h, supp_smul]
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
    change FinPerm.swap w v b ∈ insert v (supp r)
    by_cases hw : b = w
    · simp [hw]
    by_cases hv : b = v
    · simp [hv, h]
    rw [FinPerm.swap_apply_of_ne_of_ne hw hv]
    exact Finset.mem_insert_of_mem hb
  · rw [replace, ite_eq_right h]; exact Finset.subset_insert _ _

public theorem replace_val (sat : r ∈ Q.sem) (ok : Admissible w v Q r) (a : A) :
    (replace w v r).1.val a = (r.1.val a).map (fun x => if x = .name w then .name v else x) := by
  have contained {b : A} (e : r.1.val a = some (.name b)) : b ∈ supp r := by
    rw [payload_support sat]
    exact Finset.mem_union_right _ (Heap.mem_rng.mpr ⟨a, e⟩)
  by_cases dom : a ∈ r.1.dom
  swap
  · have no : a ∉ (replace w v r).1.dom := (replace_spec sat ok).1.1.symm ▸ dom
    rw [Heap.val_eq_none no, Heap.val_eq_none dom]; rfl
  by_cases hit : w ∈ supp r
  · obtain ⟨off, fresh⟩ := ok hit
    let π := FinPerm.swap w v
    have fix : π a = a := fixes_swap off (fun hv => fresh (formula_support sat hv)) a (domain_support sat dom)
    have inv : π⁻¹ a = a := (congrArg π⁻¹.toPerm fix).symm.trans (FinPerm.inv_apply_self _ _)
    rw [replace, ite_eq_left hit]
    change (π • r.1).val a = _
    rw [Heap.smul_val, inv]
    cases h : r.1.val a with
    | none => rfl
    | some x =>
      cases x with
      | num _ => simp
      | name b =>
        have ne : b ≠ v := fun eq => fresh (eq ▸ contained h)
        by_cases hw : b = w
        · simp [π, hw]
        · simp [π, hw, FinPerm.swap_apply_of_ne_of_ne hw ne]
  · rw [replace, ite_eq_right hit]
    cases h : r.1.val a with
    | none => rfl
    | some x =>
      have ne : x ≠ .name w := fun eq => hit (contained (eq ▸ h))
      simp [ne]

public theorem removable_iff (sat : r ∈ Q.sem) :
    (∃ p : Payload A, SameLayout r p ∧ p ∈ Q.sem ∧ w ∉ supp p) ↔ w ∉ supp Q := by
  constructor
  · rintro ⟨_, _, good, clear⟩ hw
    exact clear (formula_support good hw)
  · intro off
    obtain ⟨v, fresh⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) r)
    exact ⟨replace w v r, replace_spec sat (fun _ => ⟨off, fresh⟩)⟩

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {parts : ι → Payload A} {z : Payload A}

omit [DecidableEq ι] in
public theorem fresh_family {qs : ι → Std.Fml A} (off : ∀ i ∈ s, w ∉ supp (qs i)) (avoid : Finset A) :
    ∃ v ∉ avoid, ∀ i ∈ s, Admissible w v (qs i) (parts i) := by
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (avoid ∪ s.biUnion (fun i => supp (parts i)))
  rw [Finset.mem_union, not_or] at hv
  exact ⟨v, hv.1, fun i hi _ => ⟨off i hi, fun mem => hv.2 (Finset.mem_biUnion.mpr ⟨i, hi, mem⟩)⟩⟩

private theorem product_clear (j : BigJoin parts s z) (off : ∀ i ∈ s, w ∉ supp (parts i)) : w ∉ supp z := by
  induction j with
  | empty => simp [NomSepAlg.supp_emp]
  | insert _ _ add ih =>
    rw [part_W1 Heap.w1 _ _ _ add, Finset.mem_union, not_or]
    exact ⟨off _ (Finset.mem_insert_self _ _), ih (fun i hi => off i (Finset.mem_insert_of_mem hi))⟩

public theorem family {qs : ι → Std.Fml A} (j : BigJoin parts s z)
    (sat : ∀ i ∈ s, parts i ∈ (qs i).sem) (ok : ∀ i ∈ s, Admissible w v (qs i) (parts i)) :
    ∃ z', BigJoin (fun i => replace w v (parts i)) s z' ∧ SameLayout z z' ∧ w ∉ supp z' ∧
      ∀ f u, Join z f u → ∃ u', Join z' f u' ∧ SameLayout u u' := by
  have each := fun i hi => replace_spec (sat i hi) (ok i hi)
  obtain ⟨_, prod, same⟩ := product_layout (fun i hi => (each i hi).1) j
  exact ⟨_, prod, same, product_clear prod (fun i hi => (each i hi).2.2),
    fun _ _ split => join_layout same ⟨rfl, rfl⟩ split⟩

end SSA.Pool.RoundNames.PayloadSwap.Proofs
