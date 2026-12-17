module

public import Silmaril.Proofs.SSA.StandardResetLoop.Domain
import Silmaril.SSA.BaseRuleRepair.Reset.Thms

/-! Derive the printed premise without adding any region equation. -/

@[expose] public noncomputable section

namespace SSA.StandardResetLoop.Proofs

open StandardReset Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

open ResourceLaws

private abbrev g := BaseStructure.heapSubst ℕ

variable {k : sig.LTy} {J : LTyR I ctx k} {v u : RTm I ctx k (.lab L)}

theorem broad (d : Der sg E (.lab .part J u header)) :
    Der sg E (.lab .part J (hv wide u) header) :=
  hv_of_typed g precise Std.supp_punit d

theorem thin (d : Der sg E (.lab .part J u header)) :
    Der sg E (.lab .part J (hv triangle u) header) := by
  rw [← same] at d ⊢
  exact hv_of_typed g StandardReset.precise Std.supp_punit d

private theorem thin_cong (du : Der sg E (.lab .part J u header))
    (dv : Der sg E (.lab .part J v header)) (h : Der sg E (.eqLab J u v header)) :
    Der sg E (.eqLab J (hv triangle u) (hv triangle v) header) := by
  have a := thin du
  have b := thin dv
  rw [← same] at du dv a b h ⊢
  exact hv_cong g StandardReset.precise du dv a b h

private theorem absorbs (du : Der sg E (.lab .part J u header)) :
    Der sg E (.eqLab J (hv triangle (hv wide u)) (hv wide u) header) := by
  have h := broad du
  have k := thin h
  rw [← same] at k ⊢
  exact (BaseRuleRepair.ignores_weaken g precise (fun _ _ hx => .inl hx)
    h (broad h) k (hv_idempotent g precise Std.supp_punit du).symmLab).symmLab

private abbrev back : RTm I ctx (.prod L L) (.lab L) := .snd .stoup
private abbrev target : RTm I ctx (.prod L L) (.lab L) := .snd (.pair (.fst .stoup) (hv wide back))

private theorem form : modified = hv triangle target := by
  unfold modified onBack body
  rw [hv_cut]
  rfl

private theorem db : Der sg E (.lab .part exits back header) := .snd .stoup
private theorem dt : Der sg E (.lab .part exits target header) :=
  .snd (.pair (.fst .stoup) (broad db))

theorem raw : Der sg E (.lab .part exits body header) := thin db

theorem after : Der sg E (.lab .part exits modified header) := form ▸ thin dt

theorem premise : Der sg E (.eqLab exits modified (hv wide modified) header) := by
  have eq : Der sg E (.eqLab exits modified (hv wide back) header) := by
    rw [form]
    exact (thin_cong dt (broad db) (Der.andBeta2 dt (broad db))).transLab (absorbs db)
  have step := hv_cong g precise after (broad db) (broad after) (broad (broad db)) eq
  exact eq.transLab ((hv_idempotent g precise Std.supp_punit db).symmLab.transLab step.symmLab)

end SSA.StandardResetLoop.Proofs
