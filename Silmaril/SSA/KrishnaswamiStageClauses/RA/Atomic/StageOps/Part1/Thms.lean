module

public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageOps.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStageClauses.RA.Atomic.StageOps.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageOps.lean
   Revision ba3d87698082dbf9c06f1f019977db8371870361. See docs/ssa/ssa-v2/krishnaswami-stage-clauses.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} {T : Ref.ThrModel (interp 𝔸 Fam) 𝒩} {app : Fam → Val 𝔸 → T.Fml}

/-! ## The steps between the interface and the machine -/

/-- **A part with a token.**  A known part whose erasure is `at_q(l, Q)` and a rest `f` in `A` is a
cell at `l` with a part over `f`; the view has seen the start of the cell. -/
theorem at_split {V : RA.View 𝔸} {D : Finset 𝔸} {q : LPart 𝔸 (CMem 𝔸 Fam) T.Fml} {qa : ℚ}
    {l : 𝔸} {Q : Fam} {A : Set (LPart 𝔸 (StW 𝔸 Fam) T.Fml)}
    (hcur : CurC V q.1.1) (hqD : supp (𝔸 := 𝔸) q.1 ⊆ D)
    (hq : ∃ q₁ f, q₁ ∈ atE T qa l Q ∧ f ∈ A ∧
      Join q₁ f (((erasure 𝔸 Fam).eraseP q.1, q.2) : LPart 𝔸 (StW 𝔸 Fam) T.Fml)) :
    ∃ (c : ACell Fam) (f : LPart 𝔸 (StW 𝔸 Fam) T.Fml) (r₂ : APart 𝔸 Fam T.Fml),
      c.q = qa ∧ c.fam = Q ∧ f ∈ A ∧ Join (cellE T l c).1 f.1 ((erasure 𝔸 Fam).eraseP q.1) ∧
        q.2 = f.2 ∧ Join r₂ (acell T.Fml l c) q.1 ∧ c.t0 ≤ V.ts l ∧
        (erasure 𝔸 Fam).eraseP r₂ = f.1 ∧ CurC V r₂.1 ∧ supp (𝔸 := 𝔸) r₂ ⊆ D :=
  proof_at_split hcur hqD hq

/-- **From the exchange of the interface to the clause of the machine.**  The part `q` with the
part `pQ` of the message read has the erasure `x ∗ fx`, and the exchange gave `fx = u ∗ f'`.
Then the whole splits into a part over `u`, and a part whose erasure is `x ∗ f'`.  Both are
current at a view above the view of the thread and the view of the message. -/
theorem exch_split {V Vm Vn : RA.View 𝔸} {D' : Finset 𝔸} {q pQ p₁ : APart 𝔸 Fam T.Fml}
    {x fx u f' : Part 𝔸 (StW 𝔸 Fam) T.Fml}
    (hcur : CurC V q.1) (hpQ : CurC Vm pQ.1) (hV : V ≤ Vn) (hVm : Vm ≤ Vn)
    (hp₁ : Join q pQ p₁) (hqD : supp (𝔸 := 𝔸) q ⊆ D') (hpQD : supp (𝔸 := 𝔸) pQ ⊆ D')
    (h2 : Join x fx ((erasure 𝔸 Fam).eraseP p₁)) (hju : Join u f' fx) :
    ∃ pQ' p' : APart 𝔸 Fam T.Fml, Join pQ' p' p₁ ∧ (erasure 𝔸 Fam).eraseP pQ' = u ∧
      CurC Vn pQ'.1 ∧ CurC Vn p'.1 ∧ supp (𝔸 := 𝔸) p' ⊆ D' ∧
      Join x f' ((erasure 𝔸 Fam).eraseP p') :=
  proof_exch_split hcur hpQ hV hVm hp₁ hqD hpQD h2 hju

/-- The names of the view of a new message at `l` are those of the view of the thread, of the
view of the message read, and `l`. -/
theorem supp_newView {V Vm : RA.View 𝔸} {l : 𝔸} {t : ℕ} {D' : Finset 𝔸}
    (hV : supp (𝔸 := 𝔸) V ⊆ D') (hVm : supp (𝔸 := 𝔸) Vm ⊆ D') (hl : l ∈ D') :
    supp (𝔸 := 𝔸) (V ⊔ Vm ⊔ RA.View.pt l t) ⊆ D' :=
  proof_supp_newView hV hVm hl

/-- A name is a name of itself. -/
theorem mem_supp_self (l : 𝔸) : l ∈ supp (𝔸 := 𝔸) l := by
  rw [supp_name]
  exact Finset.mem_singleton_self l

/-- The location of an argument `(l, w)` is a name of the environment. -/
theorem loc_mem {Γ : Ctx sig} {B : sig.Ty} (v : Tm sig .pure Γ (.prod (.base .loc) B))
    (γ : (interp 𝔸 Fam).env Γ) : ((interp 𝔸 Fam).val v γ).1 ∈ supp (𝔸 := 𝔸) γ :=
  proof_loc_mem v γ

/-- **The clause of `xchg`.**  The frame with `Q(x)` gives `Q(w')` and the rest: so the part with
the part of the message read splits into a part of `Q(w')`, current at the view of the new
message, and a part that has the cell and the rest. -/
theorem aPart_xchg_via_split
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    (aPart T app).OpXAt (xchgSpec T app happ) False :=
  proof_aPart_xchg_via_split happ

theorem casEx_smul {S S' : Set (LPart 𝔸 (StW 𝔸 Fam) T.Fml)} (π : FinPerm 𝔸)
    (hS : ∀ p ∈ S, π • p ∈ S') {x : Val 𝔸 ⊕ PUnit} {p : LPart 𝔸 (StW 𝔸 Fam) T.Fml}
    (hp : p ∈ casEx S x) : π • p ∈ casEx S' (π • x) :=
  proof_casEx_smul π hS hp

variable (T app) in
/-- **The specification of `cas(l, w, w')`**: the token `at_q(l, Q)` is kept.  At the success the
step takes `Q(w)` and puts `Q(w')`.  At a failure there is no exchange, and the value seen is
not `w` and is one at which the family is satisfiable.  There is no side condition: a pure fact
that `Q(y)` entails follows by consequence. -/
noncomputable def casSpec
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    Ref.OpSpec T (.inr Op.cas : sig.EOp) where
  G := .unit
  Ann := TokAnn Fam
  side _ := True
  pre a v _ := atE T a.q v.1 a.fam
  post a v _ x := {p | p ∈ atE T a.q v.1 a.fam ∧
    (x = Sum.inr PUnit.unit ∨
      ∃ y : Val 𝔸, x = Sum.inl y ∧ y ≠ v.2.1 ∧ (T.sem (app a.fam y)).Nonempty)}
  take a v _ x := casEx (famE T app a.fam v.2.1) x
  put a v _ x := casEx (famE T app a.fam v.2.2) x
  side_smul _ _ _ := trivial
  pre_smul π _ _ _ _ hp := atE_smul π hp
  post_smul π a v _ x p hp := by
    refine ⟨atE_smul π hp.1, ?_⟩
    rcases hp.2 with rfl | ⟨y, rfl, hy, ⟨r, hr⟩⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨π • y, rfl, fun h => hy (smul_left_cancel π h), π • r, ?_⟩
      show π • r ∈ T.sem (app (π • a.fam) (π • y))
      rw [happ]
      exact T.sem_smul π _ _ hr
  take_smul π _ _ _ _ _ hp := casEx_smul π (fun _ h => famE_smul happ π h) hp
  put_smul π _ _ _ _ _ hp := casEx_smul π (fun _ h => famE_smul happ π h) hp

end RAV.Atomic

end SSA.Designated
