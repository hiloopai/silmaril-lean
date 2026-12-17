module

public import Silmaril.SSA.ForkPastTyping.Defs
public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Rules.Thms
import Silmaril.SSA.ThreadS7.Thms

/-! Silmaril proofs for Neel Krishnaswami's original threaded typing rules.
See [the attribution notice](../../../../NOTICES/KrishnaswamiSSA/README.md). -/

public section
noncomputable section

namespace SSA.ForkPastTyping.Proofs

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

/-- The intermediate assertion keeps the incoming part and freshness. -/
private theorem fresh (P : CAssn (thr 𝔸) Γ) (φ : Fx) :
    D (.reg .tot (.arr Loc (P.wk.and Assn.fresh) φ) (generate Γ) P (Fx.detNb.both φ)) := by
  refine CDer.new (𝓔 := eff 𝔸) .tot (ε := φ) ?_
  refine .conseq .tot (.app .tot (.stoup .tot) (.var .z) (Fx.le_refl _)) ?_
  rintro ⟨γ, a⟩ w h
  change w ∈ (P.wk.and Assn.fresh).sat (γ, (thr 𝔸).parts.val (.var .z) (γ, a))
  erw [(thr 𝔸).val_eq, Std.val_var_z]
  exact h

theorem prefix_total (Γ : Ctx sig) :
    D (.reg .tot (.arr Loc (Assn.emp.and Assn.fresh) Fx.one)
      (generate Γ) .emp (Fx.detNb.both Fx.one)) :=
  fresh .emp Fx.one

theorem schema (Γ : Ctx sig) :
    CLaw (eff 𝔸) (ax 𝔸) D true (apart Γ) (early Γ) (late Γ) .emp := by
  have d := CLaw.forkPast (𝓔 := eff 𝔸) (Ax := ax 𝔸) (Ty := D) (L := apart Γ)
    (empty Γ) (empty Γ) (CTm.retUnit (thr 𝔸) Γ) (d := generate Γ) (finish Γ)
    trivial (prefix_total Γ)
  rw [star_emp, empty, fml_emp_assn] at d
  exact d

private theorem early_parent (Γ : Ctx sig) :
    let H := handle (.var .z : Tm sig .pure (Tid :: Γ) Tid) (empty (𝔸 := 𝔸) Γ).wk
    D (.reg .tot (apart Γ).wk.wk (finish Γ) (H.wk.and Assn.fresh) (Fx.nbOnly.both Fx.one)) := by
  intro H
  let F : CAssn (thr 𝔸) (Loc :: Tid :: Γ) := Assn.emp.and Assn.fresh
  have ret : D (.reg .tot (apart Γ).wk.wk (.app .stoup (.pair (.var .z) (.var (.s .z))))
      F Fx.one) := by
    refine .conseq .tot (.app .tot (.stoup .tot) (.pair (.var .z) (.var (.s .z))) (Fx.le_refl _)) ?_
    rintro ⟨⟨γ, t⟩, x⟩ w ⟨_, hx⟩
    change w ∈ (apart Γ).at γ ((thr 𝔸).parts.val (.pair (.var .z) (.var (.s .z))) ((γ, t), x))
    erw [(thr 𝔸).val_eq, Std.val_pair, Std.val_var_z, Std.val_var_s, Std.val_var_z]
    exact hx
  refine .conseq .tot (.detach .tot (Q := (empty Γ).wk.wk) (fun _ _ h => h) ret) ?_
  rw [← handle_wk]
  exact fun _ w h => ⟨w, emp, h.1, ⟨rfl, h.2⟩, join_emp w⟩

theorem early_total (Γ : Ctx sig) :
    D (.reg .tot (apart Γ) (early Γ) .emp Fx.nbOnly) := by
  let H := handle (.var .z : Tm sig .pure (Tid :: Γ) Tid) (empty (𝔸 := 𝔸) Γ).wk
  let ε := Fx.detNb.both (Fx.nbOnly.both Fx.one)
  have k : D (.reg .tot (apart Γ).wk (.slet (.lam (finish Γ)) (generate Γ).wk)
      (H.star Assn.emp.wk) ε) := by
    rw [show Assn.emp.wk = (Assn.emp : CAssn (thr 𝔸) (Tid :: Γ)) from rfl, star_emp]
    exact .sletReg .tot (.lam .tot (early_parent Γ)) (fresh H _)
  have d := CDer.forkTotal (𝓔 := eff 𝔸) (F := .emp) (ε := ε) (fun _ => thr_precise _)
    (fun _ => thr_noHeld _) (ThreadS7.return_child (empty Γ)) k
  rw [star_emp, empty, fml_emp_assn] at d
  exact .subEffectReg .tot d ⟨False.elim, False.elim, fun _ => ⟨trivial, trivial, trivial, trivial, trivial⟩⟩

end SSA.ForkPastTyping.Proofs
