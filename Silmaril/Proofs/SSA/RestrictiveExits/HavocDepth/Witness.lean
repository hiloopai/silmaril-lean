module

public import Silmaril.SSA.HavocDerivations.Response.Thms
public import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Separate

/-! # From the test to the original private response equation -/

public section

namespace SSA.HeapTest.Depth

open Ref SSA.Std Nom SepAlg HavocDerivations
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

local notation "T" => thr 𝔸
local notation "Loc" => Ty.base SBase.loc

variable {Q P : Assn (model 𝔸) Γ} {w : Tm sig .pure Γ (.base .val)}
  {L : LTyR (thr 𝔸).parts Γ (.arr Loc)} {R : CAssn (thr 𝔸) Γ}
  {p : Placement} {γ : (model 𝔸).env Γ} {u g : Heap 𝔸} {c : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml}

variable {σ : Schedule}

private theorem evaluate (p : Placement) :
    test σ (p.region Q SEOp.alloc w (response Loc)) γ =
      (match p with
       | .before => first ((Q.wk (A := .unit)).fam γ) ((model 𝔸).val w γ) false
       | .after => last ((Q.wk (A := .unit)).fam γ) ((model 𝔸).val w γ)
       | .both => first ((Q.wk (A := .unit)).fam γ) ((model 𝔸).val w γ) true) := by
  cases p <;> simp only [Placement.region, test_havoc, test, response, Std.val_var_z] <;> rfl

theorem bound (ne : p ≠ .after)
    (d : ((Q.wk (A := .unit)).fam γ).Determinate) (hc : c ∈ R.sat γ)
    (hu : u ∈ Q.sat γ) (j : Join u g c.1.1)
    (token : σ ≠ .stopped → c.1.2 = emp)
    (h : Holds σ (.eqReg false L (p.region Q SEOp.alloc w (response Loc))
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
  have ready : ∃ v : Frame 𝔸 σ, Start γ v (R.sat γ) s := by
    cases σ with
    | stopped => exact ⟨z, entry⟩
    | live b =>
      have empty : z.tok = emp := token (by intro e; cases e)
      exact ⟨emp, z, ⟨emp, empty.symm ▸ Locks.Reserve.nil, join_emp _⟩, entry⟩
  obtain ⟨v, hv⟩ := ready
  have eq := (h rfl γ v 0 s hv).2
  rw [evaluate, evaluate] at eq
  have hp : E.Knows ((Q.wk (A := .unit)).fam γ) := fun _ a => he (Q.wk.supp_fam γ a)
  have diff (b) := first_ne_last b entry.heap hp (HeapTest.knows_val w he) hu j d big
  cases p with
  | before => exact diff false eq
  | after => exact ne rfl
  | both => exact diff true eq

end SSA.HeapTest.Depth
