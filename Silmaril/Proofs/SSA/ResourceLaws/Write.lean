module

public import Silmaril.SSA.ResourceLaws.Rules.Thms
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms
public import Silmaril.SSA.ResourceLaws.Derivation.Thms
import Silmaril.Proofs.SSA.ResourceLaws.Refill

/-! Neel Krishnaswami's λ_lab with assertions, base §§3.8 and 4.8.
Standard cells, including pointer payloads. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ResourceLaws.Proofs

open Nom SepAlg Machine Ref SSA.Std BaseStructure
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}
  (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))

/-- Removing any cell at the given key makes room for its new contents. -/
theorem cell_room : (ptAny (𝔸 := 𝔸) l).Room ((pt l v).wk (A := .unit)) := by
  rintro γ p ⟨a, rfl⟩ g w j
  exact ⟨.unit, _, rfl, _, Heap.join_single (of_join_single j).2.1 _⟩

/-- A fresh key always admits a new cell, even with a name-valued payload. -/
theorem fresh_room : ((pt (𝔸 := 𝔸) (.var .z) v.wk).wk (A := .unit)).AvailNu := by
  intro γ w a _ ha
  have h : a ∉ w.dom := fun h => ha (Heap.dom_subset_supp w h)
  refine ⟨.unit, _, rfl, _, Heap.join_single ?_ _⟩
  change (model 𝔸).val (Γ := .base .loc :: Γ) (.var .z) (γ, a) ∉ w.dom
  simpa only [Model.val, Model.var] using h

/-- The unconstrained cell family permits this heap as a predicate, but the
step cannot produce the pointer as a free name if the family does not name it. -/
theorem private_pointer (a b : 𝔸) (hne : a ≠ b) :
    Heap.single a (.name b) ∈ (ptAnyF a).sat PUnit.unit ∧
    Res.mk ∅ (PUnit.unit, Heap.single a (.name b)) ∉ inhaleSet (ptAnyF a) emp := by
  refine ⟨⟨_, rfl⟩, fun h => ?_⟩
  have sub := inhaleSet_supp h
  rw [Res.supp_mk, supp_prod, Heap.supp_single, Val.supp_name, Finset.sdiff_empty,
    (show supp (𝔸 := 𝔸) (emp : Heap 𝔸) = ∅ from NomSepAlg.supp_emp), Finset.union_empty] at sub
  exact hne (Finset.mem_singleton.mp (supp_ptAnyF a (sub (by simp)))).symm

private theorem restore (a : 𝔸) (b : Val 𝔸) {g : Heap 𝔸} (h : a ∉ g.dom) :
    inhaleSet (ptF a b) g = {Res.mk ∅ (PUnit.unit, g.set a b)} := by
  have priv : supp (𝔸 := 𝔸) (PUnit.unit, Heap.single a b) \ supp (ptF a b) = ∅ := by
    rw [supp_prod, supp_punit, Finset.empty_union]
    exact Finset.sdiff_eq_empty_iff_subset.mpr (supp_single_subset a b)
  ext o
  constructor
  · rintro ⟨⟨⟩, _, u, rfl, j, _, rfl⟩
    rw [priv, (of_join_single j).2.2.1]
    rfl
  · rintro rfl
    exact ⟨.unit, _, _, rfl, Heap.join_single h b, by rw [priv]; simp, by rw [priv]⟩

variable (γ : (model 𝔸).env Γ) {X : Type} [Nominal 𝔸 X] {t : Finset 𝔸} {r : (model 𝔸).T X}

/-- Fixed-frame write is exhale followed by exact refill before any supported tail. -/
theorem write_refill (hr : Supports (↑t : Set 𝔸) r) :
    (model 𝔸).M.Agree
      (((model 𝔸).act SEOp.write ((model 𝔸).val l γ, (model 𝔸).val v γ)).bind fun _ => r)
      (((model 𝔸).exhale .unit ((ptAny l).wk.fam γ)).bind fun _ =>
        ((model 𝔸).inhale .unit ((pt l v).wk.fam γ)).bind fun _ => r) ((ptAny l).sat γ) := by
  let I := model 𝔸
  let a : 𝔸 := I.val l γ
  let b : Val 𝔸 := I.val v γ
  have e := withGhost_equivariant (El := TyDen I.base) (equivariant (𝔸 := 𝔸))
  have n := withGhost_noInvent (El := TyDen I.base) (noInvent (𝔸 := 𝔸)) Heap.w1
  have sr := supports_then (supports_inhale ((pt l v).wk (A := .unit)) γ) (fun π hf _ => hr π hf)
  intro p hp g w j
  rw [remove equivariant noInvent Heap.w1 γ (Q := ptAny l) (fun δ => ptAnyF_determinate ((model 𝔸).val l δ)) hp (join_comm j) sr]
  obtain ⟨old, rfl⟩ := hp
  obtain ⟨hw, hg, eq, _⟩ := of_join_single (join_comm j)
  have st : I.M.step ⟨.inl SEOp.write, (a, b)⟩ w = some {Res.mk ∅ (PUnit.unit, w.set a b)} := by
    change (mach 𝔸).step ⟨SEOp.write, (a, b)⟩ w = _
    rw [Std.step_write, ite_eq_left (Heap.mem_dom_of_eq_some hw)]
    rfl
  have st' : I.M.step (inhA (actSigOf sig I.base) (.unit : sig.Ty) (ptF a b)) g =
      some {Res.mk ∅ (PUnit.unit, w.set a b)} := by
    change some (inhaleSet (ptF a b) g) = _
    rw [restore a b hg, eq, set_set]
    rfl
  exact (out_op_bind_uniq e n (fun π hf _ => hr π hf) st).trans
    (out_op_bind_uniq e n (fun π hf _ => hr π hf) st').symm

/-- Overwriting the very cell havocked erases all possible refill choices. -/
theorem havoc_write (hr : Supports (↑t : Set 𝔸) r) :
    let c := ((model 𝔸).act SEOp.write ((model 𝔸).val l γ, (model 𝔸).val v γ)).bind fun _ => r
    (model 𝔸).M.Agree (((model 𝔸).havocT ((ptAny l).wk.fam γ)).bind fun _ => c) c
      ((ptAny l).sat γ) := by
  have hq : Silmaril.SSA.FixIgnores.Precise (ptAny (𝔸 := 𝔸) l) := fun δ => ptAnyF_determinate ((model 𝔸).val l δ)
  have sc := supports_then (supports_act (f := SEOp.write) (.pair l v) γ) (fun π hf _ => hr π hf)
  simp only [Model.val] at sc
  have si := supports_then (supports_inhale ((pt l v).wk (A := .unit)) γ) (fun π hf _ => hr π hf)
  have se := supports_then (supports_exhale ((ptAny l).wk (A := .unit)) γ) (fun π hf _ => si π hf)
  have sp := supports_then (supports_inhale ((ptAny l).wk (A := .unit)) γ) (fun π hf _ => sc π hf)
  have eq := write_refill l v γ hr
  have k := after_inhale equivariant noInvent Heap.w1 γ (Q := ptAny l) sc se
    (D := Set.univ) (t := ∅) (fun _ _ => Set.smul_set_univ) (by
      rintro _ ⟨p, _, hp, _, j⟩ f w h
      obtain ⟨_, _, j'⟩ := join_assoc j h
      exact eq p hp _ _ j')
  simp only [Model.havocT, Tree.bind_assoc]
  intro p hp g w j
  exact (remove equivariant noInvent Heap.w1 γ hq hp (join_comm j) sp).trans
    ((k _ (Set.mem_univ g) _ _ (join_emp g)).trans
      ((cancel_at equivariant noInvent Heap.w1 w2 γ hq ⟨p, hp, w, join_comm j⟩ si).trans
        ((remove equivariant noInvent Heap.w1 γ hq hp (join_comm j) si).symm.trans (eq p hp g w j).symm)))

variable (sg : Specs (model 𝔸))

/-- The total refill rule types a cell update and its continuation.
Global availability of the new cell is not required. -/
theorem derive_refill {k : sig.LTy} {L : LTyR (model 𝔸) Γ k} {F : Assn (model 𝔸) Γ}
    {u : RTm (model 𝔸) Γ k .reg} {ε : Fx}
    (d : Der sg (HeapTypicality.effects 𝔸) (.reg .tot L u ((pt l v).star F) ε)) :
    Der sg (HeapTypicality.effects 𝔸)
      (.reg .tot L (.exhale .unit (ptAny l).wk (.inhale .unit (pt l v).wk.wk u.wk.wk))
        ((ptAny l).star F) (Fx.detNb.both (Fx.none.both ε))) := by
  have h := weaken_nameFree (heapSubst 𝔸)
    (weaken_nameFree (heapSubst 𝔸) d .unit supp_punit) .unit supp_punit
  refine Der.refillTotal (𝓔 := HeapTypicality.effects 𝔸) (P := (ptAny l).wk)
    (Q := (pt l v).wk.wk) (F := F) (ε := ε) .unit (fun δ => ptAnyF_determinate ((model 𝔸).val l δ))
    (fun δ => cell_room l v δ.1) ?_
  exact h.conseq (fun _ _ h => h.1)

/-- A total new/inhale program returns the chosen address and owns the specified cell. -/
theorem derive_fresh :
    Der sg (HeapTypicality.effects 𝔸)
      (.reg .tot (.arr (.base SBase.loc) (pt (.var .z) v.wk) Fx.one)
        (.new (.inhale .unit (pt (.var .z) v.wk).wk (RTm.exit (.var (.s .z))))) .emp
        (Fx.detNb.both (Fx.none.both Fx.one))) := by
  refine Der.newInhaleTotal (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.one) (fresh_room v) ?_
  refine Der.conseq (Der.app Der.stoup (.var (.s .z)) (Fx.one_le _)) ?_
  rintro ⟨⟨δ, a⟩, x⟩ w ⟨⟨p, q, hp, rfl, j⟩, _⟩
  rw [join_func j (join_emp p)]
  change p ∈ (pt (.var .z) v.wk).sat (δ, (model 𝔸).val (Γ := .unit :: .base .loc :: Γ)
    (.var (.s .z)) ((δ, a), x))
  change p ∈ (pt (.var .z) v.wk).sat (δ, a) at hp
  simpa only [Model.val, Model.var] using hp

end SSA.ResourceLaws.Proofs
