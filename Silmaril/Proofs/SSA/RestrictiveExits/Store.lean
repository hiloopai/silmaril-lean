module

public import Silmaril.SSA.RestrictiveExits.Store

/-! A heap axiom and equality-based effect transfer before roInv. -/

public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Std
open scoped ProdAlg
open Cell

local instance storeParts : SepAlg (LPart ℕ (Heap ℕ) (thr ℕ).Fml) :=
  (inferInstance : NomSepAlg ℕ (LPart ℕ (Heap ℕ) (thr ℕ).Fml)).toSepAlg

private abbrev D := CDer (specs ℕ) (eff ℕ) (ax ℕ)
private def wide (Γ : Ctx sig) : LTyR (thr ℕ).parts Γ ret := .arr _ .top .one

private theorem body {Γ : Ctx sig} (P : CAssn (thr ℕ) Γ) :
    D (.reg .part (wide Γ) (block.emb (thr ℕ)) P Fx.one) := by
  have s : D (.lab .part (wide Γ) .stoup (wide Γ)) := .stoup _
  exact .sletReg _ (.fst _ (.pair _ s s))
    (.conseq _ (.app _ s .unit ⟨id, id, id⟩) (fun _ _ _ => trivial))

private theorem store_ro : D (.reg .part (wide ctx) (store.emb (thr ℕ)) cell Fx.one) := by
  let a : Tm sig .pure ctx (sig.esrc .write) := .pair loc zero
  have step : D (.reg .part (wide ctx) (store.emb (thr ℕ))
      ((liftA (thr ℕ) (((specs ℕ).sp .write).preAt a .unit)).star .emp)
      ((eff ℕ).seq ((eff ℕ).act .write a) (eff ℕ).one)) :=
    CDer.op (Sg := specs ℕ) (𝓔 := eff ℕ) (f := SEOp.write) (L := wide ctx)
      (F := .emp) (ε := (eff ℕ).one) .part a .unit (body _)
  have start := CDer.conseq (P' := cell) .part step
    (fun γ w hw => ⟨w, emp, ⟨⟨(model ℕ).val zero γ, by
      change w.1.1 = Heap.single ((model ℕ).val a γ).1 _
      have e : w.1.1 = Heap.single ((model ℕ).val loc γ) ((model ℕ).val zero γ) := hw.1
      simpa only [a, Model.val] using e⟩, hw.2⟩, rfl, join_emp w⟩)
  have law : ax ℕ (wide ctx) (store.emb (thr ℕ)) (block.emb (thr ℕ)) cell :=
    .writeSame loc zero (block.emb (thr ℕ)) (fun _ w hw => ⟨w, emp, hw, trivial, join_emp w⟩)
  have e : D (.eqReg false (wide ctx) (store.emb (thr ℕ)) (block.emb (thr ℕ)) cell) :=
    .law (Ty := D) (.ax law) (fun _ => id) start (body cell)
  exact .eqEffectReg _ start e (body cell)

theorem store_typed : CDer (specs ℕ) (eff ℕ) (ax ℕ) (.reg .part keep (store.emb (thr ℕ)) cell Fx.one) := by
  have h := CDer.roInv .part store_ro trivial cell .emp (eff ℕ).one
  refine .subEffectReg _ (.narrowReg .part (.conseq .part h
    (fun _ w hw => ⟨w, emp, ⟨hw, hw⟩, rfl, join_emp w⟩)) ?_) (Fx.le_both (Fx.le_refl _) (Fx.le_refl _))
  refine .arr ?_ ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
  rintro γ w ⟨u, e, ⟨_, hu⟩, rfl, hj⟩
  rwa [join_func hj (join_emp u)]

private def firstWrite : {Γ : Ctx sig} → {l : sig.LTy} → {p : sig.CTy} →
    CTm (thr ℕ) Γ l p → Prop
  | _, _, _, .op f _ _ => f = SEOp.write
  | _, _, _, _ => False

private theorem firstWrite_ren {Γ Δ : Ctx sig} {l : sig.LTy} {p : sig.CTy}
    (r : CTm (thr ℕ) Γ l p) (ρ : Ren Γ Δ) : firstWrite (r.ren ρ) = firstWrite r := by
  cases r <;> rfl

private def gradeOk : CJudg (thr ℕ) (eff ℕ) → Prop
  | .reg _ _ r P ε => firstWrite r → ε.ro → ∀ γ w, w ∈ P.sat γ → False
  | _ => True

private theorem grade_rule {R : CRule → Prop} (no : ¬ R .eqEffectReg)
    {j : CJudg (thr ℕ) (eff ℕ)} (h : CDerOn (specs ℕ) (eff ℕ) (ax ℕ) R j) : gradeOk j := by
  induction h with
  | eqEffectReg rule => exact (no rule).elim
  | @op _ _ _ _ _ f | @opFresh _ _ _ _ _ f =>
    intro eq ro
    have hh : (actFx f).ro := ro.1
    change f = SEOp.write at eq
    rw [eq] at hh
    exact hh.elim
  | forgetReg _ _ ih | narrowReg _ _ _ _ ih => exact ih
  | frameReg _ _ _ _ ih =>
    rintro a ro γ w ⟨u, v, hu, _, _⟩
    exact ih a ro γ u hu
  | roInv _ _ _ _ _ _ _ ih =>
    rintro a ro γ w ⟨u, v, ⟨hu, _⟩, _, _⟩
    exact ih a ro.1 γ u hu
  | exReg _ _ _ ih =>
    rintro a ro γ w ⟨x, h⟩
    exact ih (by rwa [CTm.wk, firstWrite_ren]) ro (γ,x) w h
  | conseq _ _ _ h ih => exact fun a ro γ w q => ih a ro γ w (h γ q)
  | or _ _ _ _ ih ik => exact fun a ro γ w q => q.elim (ih a ro γ w) (ik a ro γ w)
  | subEffectReg _ _ _ h ih => exact fun a ro => ih a (h.1 ro)
  | thenReg _ _ _ _ ih => exact fun a ro => ih a ro.1
  | bot => exact fun _ _ _ _ h => h
  | _ => first | exact trivial | exact fun a => a.elim

theorem needs_transfer {R : CRule → Prop} {μ : Mode}
    (d : CDerOn (specs ℕ) (eff ℕ) (ax ℕ) R (.reg μ keep (store.emb (thr ℕ)) cell Fx.one)) :
    R .eqEffectReg := by
  by_contra no
  obtain ⟨w, hw⟩ := Cell.live ((),0)
  exact grade_rule no d rfl trivial _ w hw

end Silmaril.SSA.RestrictiveExits.Proofs
