module

public import Silmaril.SSA.RestrictiveExits.Sequential.Dispatch

/-! An allocating pair with two total typings at a genuinely freshness-sensitive exit. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Sequential.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open _root_.SSA.Conservativity.Sequential (embed)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

open ConcurrentSyntax (LabOn)
variable {f : S.EOp}

theorem pass_steps (v : Tm S .pure Γ (S.esrc f)) (t : Lbl S Γ l (.arr (S.etrg f))) :
    LabOn (fun c => c ≠ .op_congr) (.op f v (call (pass t))) (.op f v (pass t)) := by
  let emit : Reg S Γ (.arr (S.etrg f)) := .op f v (.app .stoup (.var .z))
  have e : LabOn (fun c => c ≠ .op_congr) (.slet (.lam (pass t)) emit) (.slet t emit) :=
    .slet_congr (by decide) (.arr_eta (by decide) t) (.refl (by decide) _)
  exact .trans (by decide) (.symm (by decide) (.slet_beta (by decide) _ _))
    (.trans (by decide) e (.slet_beta (by decide) _ _))

open _root_.SSA.Std _root_.SSA.HeapTypicality Reserved

private abbrev D := Der (specs ℕ) (effects ℕ)

theorem fresh_iff (a b : ℕ) (h : Heap ℕ) :
    h ∈ freshCell.sat (((), a), b) ↔ h = Heap.single b (.num 0) ∧ b ≠ a := by
  change (h = Heap.single ((model ℕ).val (A := .base .loc) (.var .z) _) ((model ℕ).val (Tm.pop (S := sig) (.num 0) .unit) _) ∧
    Disjoint (supp (𝔸 := ℕ) b) (supp (𝔸 := ℕ) (PUnit.unit, a))) ↔ _
  simp only [Model.val, Model.var, supp_prod, supp_name, Std.supp_punit, Finset.empty_union,
    Finset.disjoint_singleton_left, Finset.mem_singleton]
  rfl

private theorem jump_type {Γ : Ctx sig} (U : Assn (model ℕ) (.base .loc :: Γ)) :
    D (.reg .tot (LTyR.arr _ U .one).wk (.app .stoup (.var .z)) U Fx.one) := by
  refine .conseq (.app .stoup (.var .z) (Fx.le_refl _)) ?_
  rintro ⟨γ, a⟩ w h
  change w ∈ U.sat (γ, (model ℕ).val (.var .z) (γ, a))
  simpa only [Model.val_var, Model.var] using h

private theorem via (r : Reg sig (.base .loc :: ctx) ret)
    (d : D (.reg .tot exit.wk (embed (model ℕ) r) freshCell Fx.one)) :
    D (.reg .tot exit (embed (model ℕ) (.op .alloc zero r)) .emp Fx.detNb) := by
  have release : D (.reg .tot exit.wk (embed (model ℕ) r) (raw.and .fresh) Fx.one) :=
    .conseq d (by
      rintro ⟨γ, x⟩ h ⟨⟨q, _, hq, rfl, j⟩, hx⟩
      rw [join_func j (join_emp q)]
      refine ⟨?_, hx⟩
      change q = Heap.single x ((model ℕ).val zero γ) at hq
      change q = Heap.single ((model ℕ).val (A := .base .loc) (.var .z) _) ((model ℕ).val (Tm.pop (S := sig) (.num 0) .unit) _)
      simpa only [Model.val, Model.var, zero] using hq)
  have step := Der.opFresh (Sg := specs ℕ) (𝓔 := effects ℕ) (ε := Fx.one) (F := .emp)
    (L := exit) (f := .alloc) zero .unit rfl release
  exact .subEffectReg (.conseq step (fun _ h e => ⟨h, emp, e, rfl, join_emp h⟩))
    (Fx.le_both (Fx.le_refl _) (Fx.one_le _))

theorem direct_total : Der (specs ℕ) (effects ℕ) (.reg .tot exit (embed (model ℕ) direct) .emp Fx.detNb) :=
  via jump (jump_type freshCell)

theorem routed_total : Der (specs ℕ) (effects ℕ) (.reg .tot exit (embed (model ℕ) routed) .emp Fx.detNb) := by
  apply via
  have t := jump_type (freshCell.ren (Ren.wk (S := sig) (A := .base .loc)).lift)
  have l := Der.lam t
  refine .conseq (.app l (.var .z) (Fx.le_refl _)) ?_
  rintro ⟨γ, x⟩ h hh
  change h ∈ freshCell.sat ((model ℕ).renEnv Ren.wk.lift ((γ, x), (model ℕ).val (.var .z) (γ, x)))
  erw [Model.renEnv_lift, Model.renEnv_wk, Model.val_var]
  exact hh

theorem not_unit : ¬ Admits (specs ℕ) .unit exit (embed (model ℕ) direct) .emp := by
  intro adm
  let γ : (model ℕ).env ctx := ((), 0)
  obtain ⟨_, z, q, d, hq, hd, j⟩ := adm γ () (show (emp : Heap ℕ) ∈ Assn.emp.sat γ from rfl)
  obtain rfl : q = emp := hq
  have he := join_func j (join_comm (join_emp d))
  subst d
  let cell := Heap.single 0 ((model ℕ).val zero γ)
  have fr : Disjoint (supp (𝔸 := ℕ) (0 : ℕ)) (supp (𝔸 := ℕ) (z : PUnit)) := by
    rw [Std.supp_punit]; exact Finset.disjoint_empty_right _
  have bad := hd (0 : ℕ) (fun _ => fr) cell rfl cell (join_emp cell)
  change cell ∈ freshCell.sat (γ, (model ℕ).val (.var .z) (γ, (0 : ℕ))) at bad
  rw [Model.val_var] at bad
  exact ((fresh_iff 0 0 cell).mp bad).2 rfl

theorem no_raw_eq (E : EffAlg (model ℕ)) (s : RTm (model ℕ) (.base .loc :: ctx) ret .reg) :
    ¬ Der (specs ℕ) E (.eqReg exit.wk (embed (model ℕ) jump) s raw) := by
  intro d
  let γ : (model ℕ).env ctx := ((), 0)
  let cell := Heap.single 0 ((model ℕ).val zero γ)
  have hc : cell ∈ raw.sat (γ, (0 : ℕ)) := ⟨cell, emp, rfl, rfl, join_emp cell⟩
  have valid := Der.sound equivariant noInvent Heap.w1 w2 specs_valid (fun _ _ _ _ bad => bad.elim) d
  have tr := (valid.1 (γ, (0 : ℕ))).1 cell hc emp cell (join_emp cell)
  have ex : (model ℕ).M.Exits ((embed (model ℕ) jump).den (γ, (0 : ℕ))) cell ∅ (0 : ℕ) cell := by
    simp only [jump, embed, RTm.den, Model.val_var, Model.var]
    exact .ret _ _
  obtain ⟨B, x, h, h', he, _, _, _, good⟩ := tr.2 _ _ _ ex
  have e : x = (0 : ℕ) := congrArg Prod.fst (Res.eq_of_mk_eq_mk_empty he.symm).1
  subst x
  exact ((fresh_iff 0 0 h).mp good).2 rfl

end Silmaril.SSA.RestrictiveExits.Sequential.Proofs
