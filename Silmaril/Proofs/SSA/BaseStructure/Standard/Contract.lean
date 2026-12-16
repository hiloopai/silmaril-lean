module

public import Silmaril.Proofs.SSA.BaseStructure.Standard.Allocation
public import Silmaril.SSA.BaseStructure.Weakening.Thms

/-!
# The original allocation contract preserves the four examples

Extends Neel Krishnaswami's *ssa-v2*, §§1.3–1.8 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Standard.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Sg : Specs (Std.model 𝔸)} {Γ : Ctx Std.sig}

private abbrev V : Std.sig.Ty := .base .val
private abbrev N : Std.sig.Ty := .base .loc

private abbrev R (c : Rule) : Prop := HeapRule c ∧ NoReplace c
local macro "ok" : term => `(by exact ⟨trivial, by unfold NoReplace; decide⟩)

private noncomputable abbrev U (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :=
  freshExit (Weakening.result 𝔸)
private abbrev storeFx := Fx.detNb.both (Fx.one.both (Fx.detNb.both Fx.one))
private abbrev codeFx := Fx.detNb.both storeFx

/-- Use the original allocation argument itself as the read ghost. -/
private theorem code_type :
    On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) R
      (.reg .tot (.arr V (U 𝔸) .one) (Weakening.code 𝔸) .emp codeFx) := by
  refine .new (Sg := Std.specs 𝔸) (𝓔 := HeapTypicality.effects 𝔸) (ε := storeFx) ok ?_
  refine .conseq ok (.op (Sg := Std.specs 𝔸) (𝓔 := HeapTypicality.effects 𝔸)
    (f := .alloc) (F := .emp) (ε := Fx.one.both (Fx.detNb.both Fx.one)) ok (Weakening.ptr .z) .unit ?_) ?_
  swap
  · exact fun _ w h => ⟨w, emp, h.1, rfl, join_emp w⟩
  refine .conseq ok (.op (Sg := Std.specs 𝔸) (𝓔 := HeapTypicality.effects 𝔸)
    (f := .read) (F := .emp) (ε := Fx.detNb.both Fx.one) ok (.var .z) (Weakening.ptr (.s .z)) ?_) ?_
  swap
  · rintro ⟨⟨γ, y⟩, a⟩ w ⟨p, q, hp, hq, hj⟩
    refine ⟨p, q, ?_, hq, hj⟩
    change p = Heap.single a ((Std.model 𝔸).val (Γ := [N]) (Weakening.ptr .z) (γ, y)) at hp
    change p = Heap.single ((Std.model 𝔸).val (Γ := [N, N]) (.var .z) ((γ, y), a))
      ((Std.model 𝔸).val (Γ := [N, N]) (Weakening.ptr (.s .z)) ((γ, y), a))
    simpa only [Weakening.val_ptr, Model.val, Model.var] using hp
  let F : Assn (Std.model 𝔸) [V, N, N] := (U 𝔸).map (fun δ => (δ.1.1.1, δ.2)) (fun _ _ => rfl)
  refine .conseq ok (.op (Sg := Std.specs 𝔸) (𝓔 := HeapTypicality.effects 𝔸)
    (f := .free) (F := F) (ε := Fx.one) ok (.var (.s .z)) .unit ?_) ?_
  · refine .conseq ok (.app ok (.stoup ok) (.var (.s .z)) (Fx.one_le _)) ?_
    rintro δ w ⟨p, q, rfl, hq, hj⟩
    obtain rfl := join_func hj (join_comm (join_emp q))
    change w ∈ (U 𝔸).sat (δ.1.1.1.1, (Std.model 𝔸).val (.var (.s .z)) δ)
    simp only [Model.val, Model.var]
    exact hq
  · rintro ⟨⟨⟨γ, y⟩, a⟩, b⟩ w ⟨p, q, ⟨hb, hp⟩, rfl, hj⟩
    refine ⟨p, emp, ?_, ?_, hj⟩
    · change ∃ v, p = Heap.single ((Std.model 𝔸).val (Γ := [V, N, N]) (.var (.s .z)) (((γ, y), a), b)) v
      simp only [Model.val, Model.var] at hp ⊢
      exact ⟨_, hp⟩
    · change b = (Std.model 𝔸).val (Γ := [N, N]) (Weakening.ptr (.s .z)) ((γ, y), a) at hb
      simp only [Weakening.val_ptr, Model.var] at hb
      refine (freshExit_iff γ b emp).mpr ⟨y, ?_, (Weakening.result_iff _ _ _).mpr ⟨hb, rfl⟩⟩
      rw [Weakening.empty_support]
      exact Finset.notMem_empty _

private theorem direct_type :
    On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) R
      (.reg .tot (.arr V (U 𝔸) .one) (Weakening.direct 𝔸) .emp (Fx.detNb.both Fx.one)) := by
  refine .new (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.one) ok ?_
  refine .conseq ok (.app ok (.stoup ok) (Weakening.ptr .z) (Fx.one_le _)) ?_
  rintro ⟨γ, a⟩ w ⟨he, hf⟩
  exact ⟨a, ⟨rfl, he⟩, hf⟩

private abbrev branchFx := (Std.actFx .ch).both (codeFx.both (Fx.detNb.both Fx.one))

private theorem branch_type :
    On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) R
      (.reg .tot (.arr V (U 𝔸) .one) (Weakening.branch (Weakening.code 𝔸) (Weakening.direct 𝔸))
        .emp branchFx) := by
  have wk' {j} (h : On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) R j) (A : Std.sig.Ty) :=
    weaken (heapSubst 𝔸) (R := R) ok (fun _ => ok) (fun e => e.2 rfl) h A
  have d := wk' (wk' code_type (.sum .unit .unit)) .unit
  have d' := wk' (wk' direct_type (.sum .unit .unit)) .unit
  refine .conseq ok (.op (Sg := Std.specs 𝔸) (𝓔 := HeapTypicality.effects 𝔸)
    (f := .ch) (F := .emp) (ε := codeFx.both (Fx.detNb.both Fx.one)) ok .unit .unit ?_) ?_
  · refine .conseq ok (.case (𝓔 := HeapTypicality.effects 𝔸) (ε := codeFx)
      (ε' := Fx.detNb.both Fx.one) (P := .emp) ok ?_ ?_) ?_
    · exact .conseq ok d (fun _ _ h => h.1)
    · exact .conseq ok d' (fun _ _ h => h.1)
    · rintro γ w ⟨p, q, rfl, rfl, j⟩
      exact join_func j (join_emp _)
  · exact fun _ w hw => ⟨emp, w, rfl, hw, join_comm (join_emp w)⟩

private theorem replace_return {r : RTm (Std.model 𝔸) [] (.arr V) .reg} {ε : Fx}
    (h : On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) R (.reg .tot (.arr V (U 𝔸) .one) r .emp ε))
    (hn : ε.nb) :
    WithProducers (𝔸 := 𝔸) (.eqReg (.arr V .top .one) (Weakening.forward r)
      (RTm.specTm .emp (Weakening.result 𝔸)) .emp) :=
  forward_eq (.heap (mono h (fun _ ht => ht.1)) hn)
    ⟨fun _ _ _ _ _ h k => h.2.trans k.2.symm, fun _ _ _ _ _ _ _ _ _ _ h k => h.1.trans k.1.symm⟩
    (mono h (fun _ ht => ht.2))

/-- With the original allocation contract the earlier region equation admits weakening. -/
theorem stored_equation (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    WithProducers (Weakening.equation 𝔸) :=
  replace_return code_type ⟨trivial, trivial, trivial, trivial, trivial⟩

local macro "nr" : term => `(by unfold NoReplace; decide)

/-- With the original contract the scheduler choice still promises determinism after weakening. -/
theorem stored_typing (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    WithProducers (Weakening.regionTyping 𝔸 .tot Fx.detNb) := by
  have a := replace_return (branch_type (𝔸 := 𝔸))
    ⟨trivial, ⟨trivial, trivial, trivial, trivial, trivial⟩, trivial, trivial⟩
  have b := step (by decide) (.symmReg (stored_equation 𝔸))
  have eq := step (by decide) (.transReg a b)
  have lhs := of_noReplace (forward_type (mono (branch_type (𝔸 := 𝔸)) (fun _ ht => ht.2)))
  have rhs := of_noReplace (On.forgetReg (rules := NoReplace) nr
    (forward_type (mono (code_type (𝔸 := 𝔸)) (fun _ ht => ht.2))))
  have h := step (by decide) (.eqEffectReg lhs eq rhs)
  exact step (by decide) (.subEffectReg h ⟨False.elim, fun _ => ⟨trivial, trivial, trivial, trivial, trivial⟩,
    fun _ => ⟨trivial, trivial, trivial, trivial, trivial⟩⟩)

private theorem unit_support (u : (Std.model 𝔸).ty .unit) : supp (𝔸 := 𝔸) u = ∅ :=
  Finset.subset_empty.mp (supp_subset (fun _ _ => Subsingleton.elim _ _))

private theorem lambda_wk {l : Std.sig.LTy} {A B : Std.sig.Ty} (r : RTm (Std.model 𝔸) Γ l .reg) :
    (RTm.lam (r.wk (A := A))).wk (A := B) = .lam ((r.wk (A := B)).wk (A := A)) := by
  rw [wk_eq_subst, RTm.subst, subst_wk, ← wk_eq_subst]

/-- All four counterexample judgments weaken by arbitrary sorts under the standard contract. -/
theorem stored_weakened (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (B : Std.sig.Ty) :
    Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (wk B (Weakening.equation 𝔸)) ∧
    Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (wk B (Weakening.labelEquation 𝔸)) ∧
    Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (wk B (Weakening.regionTyping 𝔸 .tot Fx.detNb)) ∧
    Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (wk B (Weakening.labelTyping 𝔸 .tot Fx.detNb)) := by
  have he := producer_wk (stored_equation 𝔸) B
  have ht := producer_wk (stored_typing 𝔸) B
  refine ⟨he, ?_, ht, ?_⟩
  · have h := weaken_nameFree (heapSubst 𝔸) he .unit unit_support
    simp only [wk, Weakening.labelEquation, lambda_wk]
    exact .congLam h
  · have h := weaken_nameFree (heapSubst 𝔸) ht .unit unit_support
    simp only [wk, Weakening.labelTyping, lambda_wk]
    exact .lam (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.detNb) h

end SSA.BaseStructure.Standard.Proofs
