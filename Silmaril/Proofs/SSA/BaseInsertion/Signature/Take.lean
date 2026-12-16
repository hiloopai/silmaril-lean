module

public import Silmaril.SSA.BaseInsertion.Signature.Defs

/-! # Returning the value removed by exhale -/

@[expose] public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Proofs

open Nom Ref SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}

theorem val_ptr (x : Var Γ loc) (γ : (model N).env Γ) :
    (model N).val (ptr x) γ = Val.name ((model N).var x γ) := by
  simp only [ptr, Model.val]
  rfl

theorem empty_support (γ : (model N).env []) : supp (𝔸 := N) γ = ∅ :=
  BaseStructure.Weakening.empty_support γ

theorem contents_ren (x : Var Γ loc) (ρ : Ren Γ Δ) :
    (contents N x).ren ρ.lift = contents N (ρ x) := by
  refine Assn.ext fun ⟨γ, y⟩ => ?_
  simp only [contents, Assn.ren, Assn.map]
  rw [Model.renEnv_lift, Model.var_renEnv]

private theorem determinate (x : Var Γ loc) : ∀ γ, ((contents N x).fam γ).Determinate := by
  rintro γ w p q p' q' y z h k rfl rfl
  have he := (Heap.join_val (join_comm h) (Std.single_val_self _ _)).symm.trans
    (Heap.join_val (join_comm k) (Std.single_val_self _ _))
  obtain rfl := Option.some.inj he
  exact ⟨rfl, join_cancel h k⟩

abbrev take (x : Var Γ loc) : RTm (model N) Γ (.arr value) .reg :=
  .exhale value (contents N x) (.app .stoup (.var .z))

private theorem take_wk {A : sig.Ty} (x : Var Γ loc) :
    (take (N := N) x).wk (A := A) = take (.s x) := by
  simp only [take, RTm.wk, RTm.ren, contents_ren, Tm.ren, Ren.wk, Ren.lift]

abbrev takeFx := Fx.detNb.both Fx.one

/-- The assertion binds the removed value. Its name may now appear at the exit. -/
theorem take_type {S : Specs (model N)} (x : Var Γ loc)
    (P : Assn (model N) Γ) (Q : Assn (model N) (value :: Γ))
    (h : ∀ γ w, w ∈ P.sat γ → ∃ b, w = Heap.single ((model N).var x γ) b ∧ emp ∈ Q.sat (γ, b)) :
    Der S (effects N) (.reg .tot (.arr value Q .one) (take x) P takeFx) := by
  let F : Assn (model N) (value :: Γ) := .and .emp Q
  let T := ((contents N (.s x)).subst (.var .z)).star F
  refine .conseq (.exReg (𝓔 := effects N) (A := value) (P := T) ?_) ?_
  · rw [take_wk]
    refine .exhale (𝓔 := effects N) (ε := Fx.one) (.var .z) (determinate _) ?_
    refine .conseq (.app .stoup (.var .z) (Fx.one_le _)) ?_
    rintro ⟨⟨γ, b⟩, c⟩ w ⟨⟨_, hq⟩, he⟩
    change c = (model N).val (.var .z) (γ, b) at he
    simp only [Model.val, Model.var] at he
    subst c
    change w ∈ Q.sat (γ, (model N).val (Γ := value :: value :: Γ) (.var .z) ((γ, b), b))
    simpa only [Model.val, Model.var] using hq
  · intro γ w hp
    obtain ⟨b, hw, he⟩ := h γ w hp
    refine ⟨b, w, emp, ?_, ⟨rfl, he⟩, join_emp w⟩
    change w = Heap.single ((model N).var (Γ := value :: Γ) (.s x) (γ, b)) ((model N).val (Γ := value :: Γ) (.var .z) (γ, b))
    simpa only [Model.val, Model.var] using hw

abbrev result (N : Type) [DecidableEq N] [Infinite N] : Assn (model N) [value, loc] :=
  (Assn.eqTop (ptr .z)).and .emp

abbrev freshResult := Assn.ex (((result N).ren Ren.swap).and Assn.fresh₂)
abbrev produceFx := Fx.detNb.both takeFx

theorem code_type : Der (specs N) (effects N) (.reg .tot (.arr value freshResult .one)
    (code N) .emp (Fx.detNb.both produceFx)) := by
  refine .new (𝓔 := effects N) (ε := produceFx) (.conseq
    (.op (Sg := specs N) (𝓔 := effects N) (f := .reserve) (F := .emp) (ε := takeFx) (ptr .z) .unit ?_)
    (fun _ w hw => ⟨emp, w, rfl, hw.1, join_comm (join_emp w)⟩))
  refine take_type .z _ _ ?_
  rintro ⟨⟨γ, a⟩, b⟩ w ⟨p, _, hp, rfl, hj⟩
  rw [join_func hj (join_emp p)]
  have he : ∃ y, p = Heap.single b (Val.name y) := hp.elim (fun h => ⟨a, by rw [val_ptr] at h; simpa only [Model.var] using h⟩) id
  obtain ⟨y, hy⟩ := he
  refine ⟨Val.name y, hy, y, ⟨?_, rfl⟩, ?_⟩
  · change Val.name y = (model N).val (Γ := [loc]) (ptr .z) (γ, y)
    rw [val_ptr]; rfl
  change Disjoint _ (supp (𝔸 := N) γ)
  rw [empty_support]
  exact Finset.disjoint_empty_right _

end SSA.BaseInsertion.Signature.Proofs
