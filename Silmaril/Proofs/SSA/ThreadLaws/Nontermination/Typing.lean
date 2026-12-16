module

public import Silmaril.SSA.ThreadLaws.Nontermination.Defs
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms

/-! The local prefixes of the §4.13 example. The derivation for `free` follows
Neel Krishnaswami, *SSA v2*, `lean/SSA/Std/EqExample.lean` at
`80df7eaef18731316a51ccf036a32b6eb662b033`. -/

public section

namespace Silmaril.Proofs.SSA.ThreadLaws.Nontermination

open _root_.SSA Nom Ref SepAlg Std
open Silmaril.SSA.ThreadLaws.Commute Silmaril.SSA.ThreadLaws.Nontermination
open scoped ProdAlg

noncomputable section

theorem empty_assn : empty.assn = Assn.emp := fml_emp_assn 0

theorem spin_der : CDer (specs ℤ) (eff ℤ) (ax ℤ)
    (.reg .part L spin empty.assn Fx.one) := by
  have h : CDer (specs ℤ) (eff ℤ) (ax ℤ) (.lab .part L (.fix .stoup (.snd .stoup)) L) :=
    .fix (.stoup .part) (.snd .part (.stoup .part))
  exact .app .part h .unit (Fx.le_refl _)

theorem free_der : CDer (specs ℤ) (eff ℤ) (ax ℤ)
    (.reg .tot L free owns.assn (Fx.both Fx.detNb Fx.one)) := by
  unfold free owns L
  rw [show empty.wk.assn = (Assn.emp : CAssn T (.unit :: Γ)) from fml_emp_assn 0]
  rw [fml_ptAny_assn, ← star_emp (liftA _ _)]
  refine CDer.op (Sg := specs ℤ) (𝓔 := eff ℤ) .tot (f := SEOp.free) (.var .z) .unit (F := .emp) ?_
  rw [free_postAt, liftA_emp, wk_emp, emp_star]
  exact Std.CDer.exit .tot .unit (Fx.le_refl _) (fun _ => subset_rfl)

theorem done_der : CDer (specs ℤ) (eff ℤ) (ax ℤ)
    (.reg .part L.wk done (empty.wk.assn.star empty.wk.assn) Fx.one) := by
  unfold L
  rw [show empty.wk.assn = (Assn.emp : CAssn T (.unit :: Γ)) from fml_emp_assn 0, emp_star]
  exact Std.CDer.exit .part .unit (Fx.le_refl _) (fun _ => subset_rfl)

private theorem typed_forms {P : FmlIn T Γ} {D : CAssn T Γ} {c d : CTm T Γ (.arr .unit) .reg}
    {εc εd : Fx}
    (hc : CDer (specs ℤ) (eff ℤ) (ax ℤ) (.reg .part L c P.assn εc))
    (hd : CDer (specs ℤ) (eff ℤ) (ax ℤ) (.reg .part L d D εd)) :
    ∀ t ∈ forms P c d, ∃ ε, CDer (specs ℤ) (eff ℤ) (ax ℤ) (.reg .part L t (P.assn.star D) ε) := by
  obtain ⟨a, b, c', d'⟩ := typings_partial (P := P) (Q := empty) (L := L)
    (CLaw.substClosed ax_substClosed) (fun _ => precise _) hc hd done_der
  intro t ht
  simp only [forms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨_, a⟩
  · exact ⟨_, b⟩
  · exact ⟨_, c'⟩
  · exact ⟨_, d'⟩

theorem typed {r : CTm T Γ (.arr .unit) .reg}
    (h : r ∈ forms empty spin free ∨ r ∈ forms owns free spin) :
    ∃ ε, CDer (specs ℤ) (eff ℤ) (ax ℤ) (.reg .part L r owns.assn ε) := by
  rcases h with h | h
  · have ht := typed_forms spin_der (.forgetReg free_der) r h
    rwa [empty_assn, emp_star] at ht
  · have ht := typed_forms (.forgetReg free_der) spin_der r h
    rwa [empty_assn, star_emp] at ht

end

end Silmaril.Proofs.SSA.ThreadLaws.Nontermination
