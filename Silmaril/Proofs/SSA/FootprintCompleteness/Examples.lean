module

public import Silmaril.SSA.FootprintCompleteness.Thms
public import Silmaril.SSA.FootprintCompleteness.Examples.Defs
import Silmaril.SSA.AssertionCompleteness.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.FootprintCompleteness

open Nom SepAlg Ref SSA.Std HeapTypicality VectorTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
open Silmaril.SSA.AssertionCompleteness (realize)
open Example

private theorem exists_heap (k : ℕ) : ∃ w : Heap N, w.dom.card = k := by
  induction k with
  | zero => exact ⟨emp, rfl⟩
  | succ k ih =>
    obtain ⟨h, he⟩ := ih
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset h.dom
    exact ⟨h.set x (.num 0), by rw [Heap.set_dom, Finset.card_insert_of_notMem hx, he]⟩

/-- Every environment admits an input, and no environment admits the empty heap. -/
theorem Proofs.sized_inputs (γ : (model N).env inputs) :
    ((sized (N := N)).sat γ).Nonempty ∧ emp ∉ sized.sat γ := by
  refine ⟨exists_heap _, fun h => ?_⟩
  change 0 = size γ.1.2 at h
  cases he : γ.1.2 <;> simp [he, size] at h

/-- An exact cardinality precondition has no bounded admissible basis. -/
theorem Proofs.no_basis (k : ℕ) : ¬ Based k (sized (N := N)) := by
  let γ : (model N).env inputs := ((.unit, .num k), .inl .unit)
  obtain ⟨w, hw⟩ := (Proofs.sized_inputs γ).1
  intro h
  obtain ⟨p, _, ⟨hp, hk⟩, _, _⟩ := h γ hw
  change p.dom.card = k + 1 at hp
  omega

/-- No single ghost of any pinned data type can name these inputs. -/
theorem Proofs.not_named : ¬ Named (sized (N := N)) := by
  intro h
  obtain ⟨k, hk⟩ := named_iff_bounded.mp h
  exact Proofs.no_basis k (fun γ w hw => ⟨w, emp, ⟨hw, hk γ w hw⟩, trivial, join_emp w⟩)

private theorem block_before : Block exits.erase 2 1 (realize (model N) before) :=
  .op (n := 0) .alloc _ nofun (.case _ (.jump _) (.jump _))

private theorem block_after : Block exits.erase 2 1 (realize (model N) after) :=
  .case _ (.op (n := 0) .alloc _ nofun (.jump _)) (.op (n := 0) .alloc _ nofun (.jump _))

private theorem same_tree (γ : (model N).env inputs) :
    (realize (model N) before).den γ = (realize (model N) after).den γ := by
  obtain ⟨δ, a | b⟩ := γ <;> simp only [before, after, realize, RTm.den, Model.val, Model.var]

private theorem emp_named : Named (Assn.emp (I := model N) (Γ := inputs)) :=
  Exact.named (fun _ => Set.subsingleton_singleton)

private theorem before_local : LocalPost 1 (realize (model N) before) .emp (packed boundary) := by
  let v : Tm sig .pure inputs (.base .val) := .pop (S := sig) (.num 0) .unit
  have h : Der (specs N) (effects N)
      (.reg .part (.arr exits.erase (packed boundary) .one) (realize (model N) before) .emp
        (Fx.detNb.both (Fx.one.both Fx.one))) := by
    refine .conseq (.op (𝓔 := effects N) (f := SEOp.alloc) (F := .emp) (ε := Fx.one.both Fx.one)
      v .unit ?_) (fun _ _ hw => ⟨emp, _, rfl, hw, join_comm (join_emp _)⟩)
    change Der _ _ (.reg _ _ _ ((((specs N).sp SEOp.alloc).postAt v .unit).star .emp) _)
    rw [star_emp]
    refine .case (𝓔 := effects N) (ε := Fx.one) (ε' := Fx.one) ?_ ?_
    · refine .conseq (.app .stoup _ (Fx.one_le _)) ?_
      rintro ⟨⟨γ, x⟩, a⟩ w ⟨hw, he⟩
      change w = Heap.single x ((model N).val v γ) at hw
      change (model N).val (Γ := .base .loc :: inputs) (.var (.s .z)) (γ, x) = Sum.inl a at he
      change w ∈ (packed boundary).sat (γ, (model N).val (Γ := .unit :: .base .loc :: inputs)
        (.inl (.var (.s .z))) ((γ, x), a))
      simp only [v, Model.val, Model.var] at he hw ⊢
      exact ⟨he, hw⟩
    · refine .conseq (.app .stoup _ (Fx.one_le _)) ?_
      rintro ⟨⟨γ, x⟩, a⟩ w ⟨hw, he⟩
      change w = Heap.single x ((model N).val v γ) at hw
      change (model N).val (Γ := .base .loc :: inputs) (.var (.s .z)) (γ, x) = Sum.inr a at he
      change w ∈ (packed boundary).sat (γ, (model N).val (Γ := .unit :: .base .loc :: inputs)
        (.inr (.var (.s .z))) ((γ, x), a))
      simp only [v, Model.val, Model.var] at he hw ⊢
      exact ⟨he, hw⟩
  exact (local_iff_typ block_before emp_named).mpr (sound (embed h)).typ

/-- Move a heap action across a two-way branch on unbounded inputs.
The post records the selected tag, the returned cell and the exact
size of the remaining heap. This uses the pinned equation table. -/
theorem Proofs.allocate_case :
    Der (specs N) (effects N) (.eqReg (boundary.star sized)
      (route exits (realize (model N) before)) (route exits (realize (model N) after)) sized) := by
  have post : ((packed (boundary (N := N))).star sized.wk).Entails (packed (boundary.star sized)) := by
    rintro ⟨γ, a | b⟩ w h <;> exact h
  refine route_der (φ := .one) (pinned_complete block_before block_after emp_named
    (fun _ w h => ⟨emp, w, rfl, h, join_comm (join_emp w)⟩) post before_local ?_ (oneLive_of_le le_rfl) ?_)
  · intro γ w hw
    rw [← same_tree]
    exact (before_local γ w hw).1
  · intro γ w _
    rw [same_tree]

/-- Both programs have an exit at every input. Membership in the boundary
forces the indicated tag and the singleton at the returned address. -/
theorem Proofs.allocate_runs (γ : (model N).env inputs) (w : Heap N) :
    ∃ B a v u, (model N).M.Exits ((route exits (realize (model N) before)).den γ) w B a v ∧
      (model N).M.Exits ((route exits (realize (model N) after)).den γ) w B a v ∧
      Disjoint B (supp w ∪ supp γ) ∧ Join u w v ∧ u ∈ boundary.at γ a := by
  have h := sound (embed (block_total (N := N) block_before emp_named before_local))
  have hj := join_comm (join_emp w)
  have ht := (h γ).1
  have hn := (ht.2 emp rfl w w hj).1
  have hx := ((h γ).holds.2.2.2 trivial emp rfl w w hj).2.1
  obtain ⟨_, _, _, _, he, _⟩ := hx.resolve_left hn
  obtain ⟨B, a, v, hv, _, hd⟩ := he.exists_rep_disjoint (Machine.withGhost_equivariant equivariant)
    (supp w ∪ supp γ)
  obtain ⟨u, ju, hu⟩ := ht.1.exits ((LTyR.arr exits.erase (packed boundary) .one).supports_post γ)
    rfl hj hv hd
  rw [route_den, route_den, ← same_tree]
  exact ⟨B, a, v, u, hv, hv, hd, ju, hu⟩

/-- Dropping the tag would identify these two jumps. Their payloads
and heaps are identical, but even the empty frame separates them. -/
theorem Proofs.tag_observable {A : sig.Ty} (v : Tm sig .pure Γ A) {P : Assn (model N) Γ}
    {γ : (model N).env Γ} {w : Heap N} (hw : w ∈ P.sat γ) :
    ¬ AgreeReg (l := .prod (.arr A) (.arr A)) (.app (.fst .stoup) v) (.app (.snd .stoup) v) P := by
  intro h
  have he := h γ w hw _ _ (join_emp w)
  let a := (model N).val v γ
  change (model N).M.out (Tree.ret (Sum.inl a : (model N).ty A ⊕ (model N).ty A)) w =
    (model N).M.out (Tree.ret (Sum.inr a : (model N).ty A ⊕ (model N).ty A)) w at he
  rw [Machine.out_ret, Machine.out_ret] at he
  obtain ⟨π, e, _⟩ := Res.mk_eq_mk.mp (Option.some.inj (Set.singleton_injective (Option.some.inj he)))
  have impossible : Sum.inl (π • a) = Sum.inr a := congrArg Prod.fst e
  cases impossible

/-- Every environment admits a heap, and the left flag admits even
the empty heap. Adding a disjoint frame preserves this precondition. -/
theorem Proofs.threshold_inputs (k : ℕ) :
    Upward (threshold (N := N) k) ∧ (∀ γ, ((threshold (N := N) k).sat γ).Nonempty) ∧
      emp ∈ (threshold (N := N) k).sat ((.unit, .num 0), .inl .unit) := by
  refine ⟨?_, ?_, .inl rfl⟩
  · rintro γ w ⟨h, g, hl | hr, _, hj⟩
    · exact .inl hl
    · obtain ⟨hd, rfl⟩ := Heap.join_iff.mp hj
      refine .inr (hr.trans_le ?_)
      exact Finset.card_le_card Finset.subset_union_left
  · obtain ⟨w, hw⟩ := exists_heap (N := N) (k + 1)
    exact fun _ => ⟨w, .inr (by omega)⟩

open Silmaril.SSA.AssertionCompleteness (jumps_complete jumps_iff)

private theorem flag_iff (P : Assn (model N) inputs) :
    EqReg units (route unitExits (realize (model N) alwaysLeft)) (route unitExits (realize (model N) byFlag)) P ↔
      ∀ γ w, w ∈ P.sat γ → γ.2 = .inl .unit := by
  rw [route_eq_iff _ _ _ _ .none]
  simp only [alwaysLeft, byFlag, realize, jumps_iff, Model.val, Model.var]
  refine ⟨fun h γ w hw => (h.2 γ ⟨w, hw⟩).symm, fun h =>
    ⟨?_, fun γ ⟨w, hw⟩ => (h γ w hw).symm⟩⟩
  intro γ w _
  change w ∈ units.at γ ((model N).val (.inl .unit) γ)
  simp only [Model.val]
  exact trivial

/-- No heap-size cutoff determined by the programs and exit interface
alone suffices. The first failing size for this fixed pair is exactly
`k + 1`, however large `k` is. -/
theorem Proofs.cutoff_iff (k j : ℕ) :
    Der (specs N) (effects N) (.eqReg units
      (route unitExits (realize (model N) alwaysLeft)) (route unitExits (realize (model N) byFlag))
      (small j (threshold k))) ↔ j ≤ k := by
  refine ⟨fun he => ?_, fun hj => ?_⟩
  · by_contra! hn
    obtain ⟨w, hw⟩ := exists_heap (N := N) (k + 1)
    have := (flag_iff _).mp (sound (embed he)) ((.unit, .num 0), .inr .unit) w
      ⟨.inr (by omega), by omega⟩
    cases this
  · have h := (flag_iff (small j (threshold (N := N) k))).mpr
      (fun _ _ hw => hw.1.resolve_right (Nat.not_lt.mpr (hw.2.trans hj)))
    exact route_der (jumps_complete ((route_eq_iff _ _ _ _ .none).mp h))

/-- The full equation fails already in the standard model, so no
sound equation table can derive it. -/
theorem Proofs.cutoff_invalid (k : ℕ) :
    ¬ EqReg units (route unitExits (realize (model N) alwaysLeft))
      (route unitExits (realize (model N) byFlag)) (threshold k) := by
  intro he
  let γ : (model N).env inputs := ((.unit, .num 0), .inr .unit)
  obtain ⟨w, hw⟩ := (Proofs.threshold_inputs k).2.1 γ
  cases (flag_iff _).mp he γ w hw

end SSA.FootprintCompleteness
