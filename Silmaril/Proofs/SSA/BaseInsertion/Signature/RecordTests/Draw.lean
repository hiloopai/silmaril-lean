module

public import Silmaril.SSA.BaseInsertion.Signature.RecordTests.Defs
public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Take

/-!
# Two total, nonblocking producers in any context

New proofs for Neel Krishnaswami's *ssa-v2*. The fallback protects
the freshness promise even under the weak specification of `reserve`.
-/

@[expose] public section
noncomputable section

namespace SSA.BaseInsertion.Signature.RecordTests.Proofs

open Ref Nom SepAlg Signature.Proofs

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

theorem determinate (γ : (model N).env (loc :: loc :: Γ)) :
    (release.fam γ).Determinate := by
  rintro w p q p' q' x y h k ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
  have e := (Heap.join_val (join_comm h) (Std.single_val_self _ _)).symm.trans
    (Heap.join_val (join_comm k) (Std.single_val_self _ _))
  obtain rfl := Val.name.inj (Option.some.inj e)
  exact ⟨ha.trans hb.symm, join_cancel h k⟩

/-- Name the cell's witness temporarily so that the exhale rule applies. -/
theorem release_type {S : Specs (model N)} (R : Assn (model N) (loc :: Γ))
    (hr : ∀ γ, (R.fam γ).Determinate) (P : Assn (model N) Γ) (Q : Assn (model N) (loc :: Γ))
    (h : ∀ γ w, w ∈ P.sat γ → ∃ b, w ∈ R.sat (γ, b) ∧ emp ∈ Q.sat (γ, b)) :
    Der S (effects N) (.reg .tot (.arr loc Q .one) (.exhale loc R (.app .stoup (.var .z))) P takeFx) := by
  let F := Assn.and .emp Q
  let T := ((R.ren (Ren.wk (A := loc)).lift).subst (.var .z)).star F
  refine .conseq (.exReg (𝓔 := effects N) (A := loc) (P := T) ?_) ?_
  · refine .exhale (𝓔 := effects N) (ε := Fx.one) (.var .z) ?_ ?_
    · rintro ⟨γ, b⟩ w p q p' q' x y j k hx hy
      simp only [Assn.fam, Assn.ren, Assn.map] at hx hy
      rw [Model.renEnv_lift, Model.renEnv_wk] at hx hy
      exact hr γ j k hx hy
    refine .conseq (.app .stoup (.var .z) (Fx.one_le _)) ?_
    rintro ⟨⟨γ, b⟩, c⟩ w ⟨⟨_, hq⟩, he⟩
    change c = (model N).val (.var .z) (γ, b) at he
    simp only [Model.val, Model.var] at he
    subst c
    change w ∈ Q.sat (γ, (model N).val (Γ := loc :: loc :: Γ) (.var .z) ((γ, b), b))
    simpa only [Model.val, Model.var] using hq
  · intro γ w hp
    obtain ⟨b, hw, he⟩ := h γ w hp
    refine ⟨b, w, emp, ?_, ⟨rfl, he⟩, join_emp w⟩
    change w ∈ R.sat ((model N).renEnv Ren.wk.lift ((γ, b), (model N).val (.var .z) (γ, b)))
    rw [Model.renEnv_lift, Model.renEnv_wk]
    simpa only [Model.val, Model.var] using hw

abbrev result : Assn (model N) (loc :: loc :: Γ) := (Assn.eqTop (.var .z)).and .emp
abbrev promised : Assn (model N) (loc :: Γ) := Assn.ex ((result.ren Ren.swap).and .fresh₂)

private theorem promise (γ : (model N).env Γ) (y : N) (h : Disjoint (supp (𝔸 := N) y) (supp γ)) :
    emp ∈ promised.sat (γ, y) := by
  refine ⟨y, ⟨?_, rfl⟩, h⟩
  rw [Model.renEnv_swap]
  change y = (model N).val (Γ := loc :: Γ) (.var .z) (γ, y)
  simp only [Model.val, Model.var]

theorem draw_type (s : Source) :
    ∃ ε : Fx, ε.nb ∧ Der (specs N) (effects N)
      (.reg .tot (.arr loc (promised (Γ := Γ)) .one) (draw s) .emp ε) := by
  cases s with
  | direct =>
    refine ⟨Fx.detNb.both Fx.one, ⟨trivial, trivial⟩, .new (𝓔 := effects N) (ε := Fx.one) ?_⟩
    refine .conseq (.app .stoup (.var .z) (Fx.one_le _)) ?_
    rintro ⟨γ, b⟩ w ⟨rfl, h⟩
    change emp ∈ promised.sat (γ, (model N).val (Γ := loc :: Γ) (.var .z) (γ, b))
    simpa only [Model.val, Model.var] using promise γ b h
  | «opaque» =>
    refine ⟨Fx.detNb.both produceFx, ⟨trivial, trivial, trivial, trivial⟩,
      .new (𝓔 := effects N) (ε := produceFx) (.conseq
        (.op (Sg := specs N) (𝓔 := effects N) (f := .reserve)
          (F := Assn.and .emp .fresh) (ε := takeFx) (ptr .z) .unit ?_)
        (fun _ w hw => ⟨emp, w, rfl, hw, join_comm (join_emp w)⟩))⟩
    refine release_type release determinate _ _ ?_
    rintro ⟨⟨γ, b⟩, c⟩ w ⟨p, _, hp, ⟨rfl, hb⟩, hj⟩
    rw [join_func hj (join_emp p)]
    have he : ∃ y, p = Heap.single c (Val.name y) := hp.elim
      (fun h => ⟨b, by rw [val_ptr] at h; simpa only [Model.var] using h⟩) id
    obtain ⟨y, hy⟩ := he
    let z := if y ∈ supp γ then b else y
    refine ⟨z, ⟨y, hy, rfl⟩, ?_⟩
    change emp ∈ promised.sat (γ, z)
    apply promise
    unfold z
    split
    · exact hb
    · rw [Nom.supp_name, Finset.disjoint_singleton_left]; assumption

end SSA.BaseInsertion.Signature.RecordTests.Proofs
