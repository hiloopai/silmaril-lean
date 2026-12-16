module

public import Silmaril.SSA.BaseStructure.Weakening.Defs
import Silmaril.Proofs.SSA.BaseStructure.Weakening.Terms

/-!
# Allocation followed by a read and deallocation

New proof for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions-theory.md` §1.3.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-base-structure.md`.
-/

@[expose] public section

namespace SSA.BaseStructure.Weakening.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx Std.sig}

private abbrev V : Std.sig.Ty := .base .val
private abbrev N : Std.sig.Ty := .base .loc

private noncomputable def extend {A : Std.sig.Ty} (Q : Assn (Std.model 𝔸) (V :: Γ)) :
    Assn (Std.model 𝔸) (V :: A :: Γ) :=
  Q.map (fun γ => (γ.1.1, γ.2)) (fun _ _ => rfl)

private theorem free_type (sp : Spec (Std.model 𝔸) .alloc) (x : Var Γ N)
    (Q : Assn (Std.model 𝔸) (V :: Γ)) :
    Der (withAlloc sp) (HeapTypicality.effects 𝔸) (.reg .tot (.arr V (extend Q) Fx.one)
      (.op Std.SEOp.free (.var (.s x)) (.app .stoup (.var (.s .z))))
      ((Std.ptAny (.var (.s x))).star Q) (Fx.detNb.both Fx.one)) := by
  refine .op (Sg := withAlloc sp) (𝓔 := HeapTypicality.effects 𝔸) (f := .free) (ε := Fx.one)
    (.var (.s x)) .unit ?_
  refine .conseq (.app .stoup (.var (.s .z)) (Fx.one_le _)) ?_
  rintro γ w ⟨p, q, hp, hq, j⟩
  change p = emp at hp
  subst p
  obtain rfl := join_func j (join_comm (join_emp q))
  change w ∈ Q.sat (γ.1.1, (Std.model 𝔸).val (.var (.s .z)) γ)
  simp only [Model.val, Model.var]
  exact hq

private theorem load_type (sp : Spec (Std.model 𝔸) .alloc) (x : Var Γ N)
    (Q : Assn (Std.model 𝔸) (V :: Γ)) :
    Der (withAlloc sp) (HeapTypicality.effects 𝔸) (.reg .tot (.arr V Q Fx.one)
      (load x) ((Std.pt (.var (.s x)) (.var .z)).star Q).ex
      (Fx.one.both (Fx.detNb.both Fx.one))) := by
  refine .exReg (A := V) ?_
  refine .op (Sg := withAlloc sp) (𝓔 := HeapTypicality.effects 𝔸) (f := .read)
    (ε := Fx.detNb.both Fx.one) (.var (.s x)) (.var .z) ?_
  refine .conseq (free_type sp (.s x) (extend Q)) ?_
  rintro γ w ⟨p, q, ⟨hr, hp⟩, hq, j⟩
  change γ.2 = (Std.model 𝔸).val (.var .z) γ.1 at hr
  simp only [Model.val, Model.var] at hr
  refine ⟨p, q, ⟨γ.1.2, ?_⟩, ?_, j⟩
  · change p = Heap.single ((Std.model 𝔸).val (.var (.s x)) γ.1)
      ((Std.model 𝔸).val (.var .z) γ.1) at hp
    simp only [Model.val, Model.var] at hp ⊢
    exact hp
  · change q ∈ Q.sat (γ.1.1, γ.2)
    rw [hr]
    exact hq

private abbrev storeFx := Fx.detNb.both (Fx.one.both (Fx.detNb.both Fx.one))
private abbrev codeFx := Fx.detNb.both storeFx

private theorem store_type (sp : Spec (Std.model 𝔸) .alloc) (x : Var Γ N)
    (e : Tm Std.sig .pure Γ sp.G) (Q : Assn (Std.model 𝔸) (V :: Γ))
    (pre : ∀ γ, emp ∈ (sp.preAt (ptr x) e).sat γ)
    (post : ∀ γ l w, w ∈ (sp.postAt (ptr x) e).sat (γ, l) →
      ∃ v, w = Heap.single l v ∧ emp ∈ Q.sat (γ, v)) :
    Der (withAlloc sp) (HeapTypicality.effects 𝔸) (.reg .tot (.arr V Q Fx.one)
      (storeLoad x) .emp storeFx) := by
  refine .conseq (.op (Sg := withAlloc sp) (𝓔 := HeapTypicality.effects 𝔸)
    (f := .alloc) (ε := Fx.one.both (Fx.detNb.both Fx.one)) (F := .emp) (ptr x) e ?_) ?_
  · refine .conseq (load_type sp .z (extend Q)) ?_
    rintro ⟨γ, l⟩ w ⟨p, q, hp, hq, j⟩
    change q = emp at hq
    subst q
    obtain ⟨v, he, hv⟩ := post γ l p hp
    refine ⟨v, p, emp, ?_, hv, j⟩
    change p = Heap.single ((Std.model 𝔸).val (Γ := V :: N :: Γ) (.var (.s .z)) ((γ, l), v))
      ((Std.model 𝔸).val (Γ := V :: N :: Γ) (.var .z) ((γ, l), v))
    simpa only [Model.val, Model.var] using he
  · intro γ w hw
    exact ⟨emp, w, pre γ, hw, join_comm (join_emp w)⟩

theorem result_iff (a : 𝔸) (v : Val 𝔸) (w : Heap 𝔸) :
    w ∈ (result 𝔸).sat ((PUnit.unit, a), v) ↔ v = .name a ∧ w = emp := by
  change v = (Std.model 𝔸).val (Γ := [N]) (ptr .z) (PUnit.unit, a) ∧ w = emp ↔ _
  rw [val_ptr]
  simp only [Model.var]

private theorem noChoice : NoChoice (result 𝔸) :=
  ⟨fun _ _ _ _ _ h k => h.2.trans k.2.symm, fun _ _ _ _ _ _ _ _ _ _ h k => h.1.trans k.1.symm⟩

theorem empty_support (γ : (Std.model 𝔸).env []) : supp (𝔸 := 𝔸) γ = ∅ :=
  Finset.subset_empty.mp (supp_subset (fun _ _ => Subsingleton.elim _ _))

private noncomputable abbrev freshResult :=
  Assn.ex (((result 𝔸).ren Ren.swap).and Assn.fresh₂)

private theorem code_type :
    Der (specs 𝔸) (HeapTypicality.effects 𝔸) (.reg .tot (.arr V freshResult Fx.one)
      (code 𝔸) .emp codeFx) := by
  refine .new (Sg := specs 𝔸) (𝓔 := HeapTypicality.effects 𝔸) (ε := storeFx) ?_
  refine .conseq (store_type (𝔸 := 𝔸) alloc .z .unit (extend freshResult)
    (fun _ => rfl) ?_) (fun _ _ h => h.1)
  rintro ⟨γ, a⟩ l w hw
  have h : ∃ y, w = Heap.single l (Val.name y) := by
    rcases hw with h | h
    · change w = Heap.single l ((Std.model 𝔸).val (Γ := [N]) (ptr .z) (γ, a)) at h
      exact ⟨_, by rwa [val_ptr] at h⟩
    · exact h
  obtain ⟨y, hy⟩ := h
  refine ⟨.name y, hy, y, ?_, ?_⟩
  · exact (result_iff y (.name y) emp).mpr ⟨rfl, rfl⟩
  · change Disjoint _ (supp (𝔸 := 𝔸) γ)
    rw [empty_support]
    exact Finset.disjoint_empty_right _

private theorem relay (Sg : Specs (Std.model 𝔸)) (Q : Assn (Std.model 𝔸) (V :: Γ)) :
    Der Sg (HeapTypicality.effects 𝔸) (.lab .tot (.arr V Q Fx.one)
      (.lam (.app .stoup (.var .z))) (.arr V Q Fx.one)) := by
  refine .lam (Sg := Sg) (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.one) ?_
  refine .conseq (.app .stoup (.var .z) (Fx.one_le _)) ?_
  intro γ w hw
  change w ∈ Q.sat (γ.1, (Std.model 𝔸).val (.var .z) γ)
  simpa only [Model.val, Model.var] using hw

private theorem forward_type {r : RTm (Std.model 𝔸) [] (.arr V) .reg} {ε : Fx}
    (d : Der (specs 𝔸) (HeapTypicality.effects 𝔸) (.reg .tot (.arr V freshResult Fx.one) r .emp ε)) :
    Der (specs 𝔸) (HeapTypicality.effects 𝔸) (.reg .tot (.arr V .top Fx.one) (forward r) .emp ε) :=
  .sletReg (.narrowLab (relay (specs 𝔸) freshResult)
    (.arr (fun _ _ _ => trivial) (Fx.le_refl _))) d

private theorem right_type :
    Der (specs 𝔸) (HeapTypicality.effects 𝔸) (.reg .part (.arr V .top Fx.one)
      (RTm.specTm .emp (result 𝔸)) .emp
      (Fx.detNb.both (Fx.detNb.both (Fx.none.both Fx.one)))) := by
  refine .conseq (.exhale (Sg := specs 𝔸) (𝓔 := HeapTypicality.effects 𝔸)
    (ε := Fx.detNb.both (Fx.none.both Fx.one)) (F := .emp) .unit ?_ ?_) ?_
  · rintro γ w w₁ p₁ w₂ p₂ a b h₁ h₂ rfl rfl
    exact ⟨Subsingleton.elim a b, (join_func (join_emp _) h₁).trans (join_func h₂ (join_emp _))⟩
  · refine .new (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.none.both Fx.one) ?_
    refine .inhale (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.one) ?_
    exact .conseq (.app .stoup (.var .z) (Fx.one_le _)) (fun _ _ _ => trivial)
  · exact fun _ w hw => ⟨w, emp, hw, rfl, join_emp w⟩

private theorem replace_closed {r : RTm (Std.model 𝔸) [] (.arr V) .reg} {ε : Fx}
    (d : Der (specs 𝔸) (HeapTypicality.effects 𝔸) (.reg .tot (.arr V freshResult Fx.one) r .emp ε))
    (hn : ε.nb) :
    Der (specs 𝔸) (HeapTypicality.effects 𝔸)
      (.eqReg (.arr V .top Fx.one) (forward r) (RTm.specTm .emp (result 𝔸)) .emp) := by
  have he := Std.star_emp (Assn.emp (I := Std.model 𝔸) (Γ := []))
  have h := Der.replace (F := .emp) (L := .arr V .top Fx.one) (Sg := specs 𝔸)
    (𝓔 := HeapTypicality.effects 𝔸) (Q := result 𝔸) (RTm.exit (.var .z)) d hn
    (fun _ _ ha _ hb => ha.trans hb.symm)
    noChoice (fun a => ⟨a, rfl⟩) (.conseq (.forgetReg (forward_type d)) (fun γ _ h => by rwa [he] at h))
    (.conseq right_type (fun γ _ h => by rwa [he] at h))
  rw [he] at h
  exact h

/-- The closed equation is derivable by one use of replacement. -/
theorem closed_equation (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    Der (specs 𝔸) (HeapTypicality.effects 𝔸) (equation 𝔸) :=
  replace_closed code_type ⟨trivial, trivial, trivial, trivial, trivial⟩

private theorem exact_code :
    Der (withAlloc Std.allocSpec) (HeapTypicality.effects 𝔸)
      (.reg .tot (.arr V (result 𝔸) Fx.one)
        (.new (storeLoad (.s .z))) .emp codeFx) := by
  refine .new (Sg := withAlloc Std.allocSpec) (𝓔 := HeapTypicality.effects 𝔸) (ε := storeFx) ?_
  refine .conseq (store_type Std.allocSpec (.s .z) .unit (extend (result 𝔸))
    (fun _ => rfl) ?_) (fun _ _ h => h.1)
  rintro ⟨⟨γ, a⟩, b⟩ l w hw
  refine ⟨.name a, ?_, (result_iff a (.name a) emp).mpr ⟨rfl, rfl⟩⟩
  change w = Heap.single l ((Std.model 𝔸).val (Γ := [N, N]) (ptr (.s .z)) ((γ, a), b)) at hw
  simpa only [val_ptr, Model.var] using hw

/-- With the standard allocation contract the redirected code returns the context pointer. -/
theorem exact_left (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    ∃ ε : Fx, ValidReg (I := Std.model 𝔸) .tot (.arr (.base Std.SBase.val) (result 𝔸) Fx.one)
      (aimed 𝔸) .emp ε := by
  have d := Der.sletReg (relay (withAlloc Std.allocSpec) (result 𝔸)) exact_code
  refine ⟨_, Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 ?_ ?_ d⟩
  · intro f
    cases f <;> exact Std.specs_valid _
  · exact fun _ _ _ _ h => h.elim

private abbrev U : Std.sig.Ty := .unit
private abbrev T : Std.sig.Ty := .sum U U

private theorem unit_support (u : (Std.model 𝔸).ty U) : supp (𝔸 := 𝔸) u = ∅ :=
  Finset.subset_empty.mp (supp_subset (fun _ _ => Subsingleton.elim _ _))

private theorem bit_support (b : (Std.model 𝔸).ty T) : supp (𝔸 := 𝔸) b = ∅ :=
  Finset.subset_empty.mp (supp_subset (by intro π _; cases b <;> rfl))

private theorem direct_type :
    Der (specs 𝔸) (HeapTypicality.effects 𝔸) (.reg .tot (.arr V freshResult Fx.one)
      (direct 𝔸) .emp (Fx.detNb.both Fx.one)) := by
  refine .new (Sg := specs 𝔸) (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.one) ?_
  refine .conseq (.app .stoup (ptr .z) (Fx.one_le _)) ?_
  rintro ⟨γ, a⟩ w ⟨he, hf⟩
  exact ⟨a, ⟨rfl, he⟩, hf⟩

private abbrev branchFx := (Std.actFx .ch).both (codeFx.both (Fx.detNb.both Fx.one))

private theorem branch_type :
    Der (specs 𝔸) (HeapTypicality.effects 𝔸) (.reg .tot (.arr V freshResult Fx.one)
      (branch (code 𝔸) (direct 𝔸)) .emp branchFx) := by
  have d := weaken_nameFree (heapSubst 𝔸)
    (weaken_nameFree (heapSubst 𝔸) (code_type (𝔸 := 𝔸)) T bit_support) U unit_support
  have d' := weaken_nameFree (heapSubst 𝔸)
    (weaken_nameFree (heapSubst 𝔸) (direct_type (𝔸 := 𝔸)) T bit_support) U unit_support
  refine .conseq (.op (Sg := specs 𝔸) (𝓔 := HeapTypicality.effects 𝔸)
    (f := .ch) (F := .emp) (ε := codeFx.both (Fx.detNb.both Fx.one)) .unit .unit ?_) ?_
  · refine .conseq (.case (𝓔 := HeapTypicality.effects 𝔸) (ε := codeFx)
      (ε' := Fx.detNb.both Fx.one) (P := .emp) ?_ ?_) ?_
    · exact .conseq d (fun _ _ h => h.1)
    · exact .conseq d' (fun _ _ h => h.1)
    · rintro γ w ⟨p, q, rfl, rfl, j⟩
      exact join_func j (join_emp _)
  · exact fun _ w hw => ⟨w, emp, hw, rfl, join_emp w⟩

theorem direct_total (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    ∃ ε : Fx, ValidReg (I := Std.model 𝔸) .tot (.arr (.base Std.SBase.val) .top Fx.one)
      (forward (direct 𝔸)) .emp ε := by
  exact ⟨_, sound (forward_type direct_type)⟩

/-- Replacement identifies both closed implementations with the same specification. -/
theorem region_total (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    Der (specs 𝔸) (HeapTypicality.effects 𝔸) (regionTyping 𝔸 .tot Fx.detNb) := by
  have h := replace_closed (branch_type (𝔸 := 𝔸))
    ⟨trivial, ⟨trivial, trivial, trivial, trivial, trivial⟩, trivial, trivial⟩
  have eq := Der.transReg h (.symmReg (closed_equation 𝔸))
  have d := Der.eqEffectReg (forward_type branch_type) eq (.forgetReg (forward_type code_type))
  exact .subEffectReg d ⟨False.elim, fun _ => ⟨trivial, trivial, trivial, trivial, trivial⟩,
    fun _ => ⟨trivial, trivial, trivial, trivial, trivial⟩⟩

theorem label_total (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    Der (specs 𝔸) (HeapTypicality.effects 𝔸) (labelTyping 𝔸 .tot Fx.detNb) := by
  refine .lam (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.detNb) ?_
  exact weaken_nameFree (heapSubst 𝔸) (region_total 𝔸) U unit_support

theorem closed_label_equation (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    Der (specs 𝔸) (HeapTypicality.effects 𝔸) (labelEquation 𝔸) := by
  exact .congLam (weaken_nameFree (heapSubst 𝔸) (closed_equation 𝔸) U unit_support)

end SSA.BaseStructure.Weakening.Proofs
