module

public import Silmaril.SSA.HavocAllocation.Binder.Thms
public import Silmaril.SSA.HavocDerivations.Boundary.Thms
import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Rules
import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Separate

/-! # From the test to the original private response equation -/

public section

namespace SSA.HavocDepth.Proofs

open Ref SSA.Std Nom SepAlg HavocDerivations
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

local notation "T" => thr 𝔸
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
local notation "Loc" => Ty.base SBase.loc

variable {Q P : Assn (model 𝔸) Γ} {w : Tm sig .pure Γ (.base .val)}
  {L : LTyR (thr 𝔸).parts Γ (.arr Loc)} {R : CAssn (thr 𝔸) Γ}
  {p : Placement} {γ : (model 𝔸).env Γ} {u g : Heap 𝔸} {c : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml}

open HeapTest.Depth in
private theorem evaluate (p : Placement) :
    test (p.region Q SEOp.alloc w (response Loc)) γ =
      (match p with
       | .before => first ((Q.wk (A := .unit)).fam γ) ((model 𝔸).val w γ) false
       | .after => last ((Q.wk (A := .unit)).fam γ) ((model 𝔸).val w γ)
       | .both => first ((Q.wk (A := .unit)).fam γ) ((model 𝔸).val w γ) true) := by
  cases p <;> simp only [Placement.region, test_havoc, test, response, Std.val_var_z] <;> rfl

theorem response_bound (ne : p ≠ .after)
    (d : ((Q.wk (A := .unit)).fam γ).Determinate) (hc : c ∈ R.sat γ)
    (hu : u ∈ Q.sat γ) (j : Join u g c.1.1)
    (h : D (.eqReg false L (p.region Q SEOp.alloc w (response Loc))
      (Placement.after.region Q SEOp.alloc w (response Loc)) R)) :
    u.dom.card ≤ 1 := by
  by_contra! big
  obtain ⟨U⟩ := HeapTest.World.initial (𝔸 := 𝔸)
  let S := supp (𝔸 := 𝔸) (γ, c)
  let E : HeapTest.World 𝔸 := ⟨U.names ∪ ↑S, U.within.mono Set.subset_union_left,
    (U.outside.sdiff S.finite_toSet).mono (by intro _ t m; exact m.elim t.1 t.2)⟩
  have known : E.Knows (γ, c) := Set.subset_union_right
  obtain ⟨he, hk⟩ := (HeapTest.knows_pair ..).mp known
  let z : HeapTest.Box 𝔸 := ⟨c.1.2, c.2, emp⟩
  let s : HeapTest.State 𝔸 := (E, c.1.1)
  have entry : HeapTest.Here γ z (R.sat γ) s := ⟨he, hk, c, hc, join_emp c⟩
  have eq := (HeapTest.Depth.rules h rfl γ z 0 s entry).2
  rw [evaluate, evaluate] at eq
  have hp : E.Knows ((Q.wk (A := .unit)).fam γ) := fun _ a => he (Q.wk.supp_fam γ a)
  have diff (b) := HeapTest.Depth.first_ne_last b entry.heap hp (HeapTest.knows_val w he) hu j d big
  cases p with
  | before => exact diff false eq
  | after => exact ne rfl
  | both => exact diff true eq

theorem response_iff (ne : p ≠ .after) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (sub : P.Entails Q) :
    D (.eqReg false (resultType Q SEOp.alloc w .unit)
      (p.region Q SEOp.alloc w (response Loc)) (Placement.after.region Q SEOp.alloc w (response Loc))
      (liftA T P)) ↔ ∀ γ u, u ∈ P.sat γ → u.dom.card ≤ 1 := by
  constructor
  · intro h γ u hu
    exact response_bound (R := liftA T P) (c := stPart T u) ne (hd γ) ⟨hu, rfl, rfl⟩ (sub γ hu) (join_emp u) h
  · intro size
    have a := alloc_small (b := false) p hd sub size (HavocAllocation.response_typed (w := w))
    rwa [star_emp] at a

variable {F : CAssn (thr 𝔸) Γ}
local notation "post" => Spec.postAt (Specs.sp (specs 𝔸) SEOp.alloc)

private theorem framed_return :
    D (.reg .part ((resultType Q SEOp.alloc w .unit).star F).wk (response Loc)
      (input Q.wk (post w .unit) F.wk) Fx.none) := by
  have t := HavocAllocation.response_typed (Q := Q) (w := w)
  rw [input_eq, wk_emp, star_emp] at t
  rw [input_eq]
  exact .frameReg .part t F.wk

theorem suffix_iff (ne : p ≠ .after) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (guard : R.Entails ((liftA T Q).star F)) :
    (∀ (k : sig.LTy) (K : LTyR (thr 𝔸).parts Γ k) (r : CTm T (Loc :: Γ) k .reg) (ε : Fx),
      D (.reg .part K.wk r (input Q.wk (post w .unit) F.wk) ε) →
      D (.eqReg false K (p.region Q SEOp.alloc w r) (Placement.after.region Q SEOp.alloc w r) R)) ↔
    R.Entails ((liftA T (upToSize Q 1)).star F) := by
  constructor
  · intro all γ c hc
    have e := all _ _ _ _ framed_return
    obtain ⟨x, y, ⟨hx, ht, ho⟩, hy, j⟩ := guard γ hc
    exact ⟨x, y, ⟨⟨hx, response_bound ne (hd γ) hc hx j.1.1 e⟩, ht, ho⟩, hy, j⟩
  · intro small _ _ _ _ h
    exact (alloc_small p hd (upToSize_le Q 1) (fun _ _ hu => hu.2) h).eqConseq small

theorem private_iff (ne : p ≠ .after) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) :
    D (.eqReg false (resultType Q SEOp.alloc w .unit) (.new (HavocAllocation.body p Q w (response Loc)))
      (.new (HavocAllocation.body .after Q w (response Loc))) (liftA T Q)) ↔
    ∀ γ u, u ∈ Q.sat γ → u.dom.card ≤ 1 := by
  have h := HavocAllocation.placements_iff (b := false) hd (HavocAllocation.response_typed (w := w)) p
  rw [star_emp] at h
  exact h.symm.trans (response_iff ne hd (entails_refl _))

end SSA.HavocDepth.Proofs
