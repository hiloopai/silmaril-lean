module

public import Silmaril.SSA.BaseS7.Commute.Defs
import Silmaril.SSA.RuleCorrespondence.Control
import Silmaril.Proofs.SSA.BaseS7.Commute.Model

/-! New Silmaril proofs for Neel Krishnaswami's base commute rule.
See NOTICES/KrishnaswamiSSA. -/

public section
noncomputable section

namespace SSA.BaseS7.Commute.Proofs

open Nom Ref SSA.Std SepAlg HeapTypicality
open Silmaril.SSA.MorphismCompleteness
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

local notation "S₀" => system N
local notation "E" => effects N

open BaseStructure

local macro "ok" : term => `(by unfold Regular; decide)

private theorem single (γ : (model N).env [addr]) {w : Heap N} (h : w ∈ (input N).sat γ) :
    w = Heap.single γ.2 (.num 0) := by
  rw [input, mem_pt, val_numT] at h
  simpa only [Model.val, Model.var] using h

theorem separate :
    let A := ((contracts N).sp SEOp.alloc).preAt (numT 0) .unit
    let C := ((contracts N).sp SEOp.ch).preAt .unit (.inl (.var .z))
    (input N).Entails ((A.star C).star .top) ∧ (input N).Entails ((C.star A).star .top) := by
  have h : (input N).Entails (((contracts N).sp SEOp.ch).preAt .unit (.inl (.var .z))) := by
    intro γ w hw
    change w ∈ (choiceSpec N).pre () ((model N).val (A := .sum addr addr) (.inl (.var .z)) γ)
    rw [Model.val]
    change w = Heap.single ((model N).val (.var .z) γ) (.num 0)
    rwa [input, mem_pt, val_numT] at hw
  exact ⟨fun γ w hw => ⟨w, emp, ⟨emp, w, rfl, h γ hw, join_comm (join_emp w)⟩, trivial, join_emp w⟩,
    fun γ w hw => ⟨w, emp, ⟨w, emp, h γ hw, rfl, join_emp w⟩, trivial, join_emp w⟩⟩

theorem orientations :
    let R := CellRules.Rule (standard N) (Allocation.standardCells N) (contracts N) (input N)
    R (allocateFirst N) (chooseFirst N) ∧ R (chooseFirst N) (allocateFirst N) := by
  exact ⟨CellRules.Rule.commute (I := standard N) (C := Allocation.standardCells N) (G := contracts N)
      .alloc .ch (numT 0) .unit .unit (.inl (.var .z)) (tail N bit addr) separate.1,
    CellRules.Rule.commute (I := standard N) (C := Allocation.standardCells N) (G := contracts N)
      .ch .alloc .unit (numT 0) (.inl (.var .z)) .unit (tail N addr bit) separate.2⟩

theorem total (T : Specs (model N)) :
    On { contracts N with ax := T.ax } E Regular (.reg .tot (finish N) (allocateFirst N) (input N) (actFx .ch)) := by
  let D := { contracts N with ax := T.ax }
  let d := Fx.detNb.both Fx.one
  let e := (actFx .ch).both d
  refine .subEffectReg (𝓔 := E) (ε := Fx.detNb.both e) ok ?_ ⟨fun h => h.elim, fun h => h.elim,
    fun _ => ⟨trivial, trivial, trivial, trivial⟩⟩
  refine .conseq ok (.op (Sg := D) (𝓔 := E) (f := SEOp.alloc) (F := input N) (ε := e) ok (numT 0) .unit ?_)
    (fun _ w hw => ⟨emp, w, rfl, hw, join_comm (join_emp w)⟩)
  refine .conseq ok (.op (Sg := D) (𝓔 := E) (f := SEOp.ch) (F := .emp) (ε := d) ok .unit
    (.inr (.var (.s .z))) ?_) ?_
  · refine .conseq ok (.op (Sg := D) (𝓔 := E) (f := SEOp.free) (F := .top) (ε := Fx.one) ok
      (.var (.s (.s .z))) .unit ?_) ?_
    · exact .conseq ok (.app ok (.stoup ok) .unit (Fx.one_le _)) (fun _ _ _ => trivial)
    rintro ⟨⟨γ, x⟩, y⟩ w ⟨p, _, hp, rfl, hj⟩
    rw [join_func hj (join_emp p)]
    change p ∈ (choiceSpec N).post () ((model N).val (A := .sum addr addr) (.inr (.var (.s .z))) (γ, x)) y at hp
    simp only [Model.val, Model.var] at hp
    obtain ⟨b, hb⟩ := hp
    refine ⟨_, _, ⟨.num 0, ?_⟩, trivial, hb⟩
    simp only [Model.val, Model.var]
  · rintro ⟨γ, x⟩ w ⟨p, q, hp, hq, hj⟩
    refine ⟨w, emp, ?_, rfl, join_emp w⟩
    change w ∈ (choiceSpec N).pre () ((model N).val (A := .sum addr addr) (.inr (.var (.s .z))) (γ, x))
    simp only [Model.val, Model.var]
    change p = Heap.single x ((model N).val (numT 0) γ) at hp
    rw [val_numT] at hp
    rw [hp, single γ hq] at hj
    exact ⟨x, join_comm hj⟩

/-- With the original choice contract the singleton stays in the frame.
This derivation supplies the semantic triple for the unchanged program. -/
theorem original : Der (specs N) E (.reg .tot (finish N) (chooseFirst N) (input N) (actFx .ch)) := by
  let d := Fx.detNb.both Fx.one
  let e := Fx.detNb.both d
  refine .subEffectReg (𝓔 := E) (ε := (actFx .ch).both e) ?_ ⟨fun h => h.elim, fun h => h.elim,
    fun _ => ⟨trivial, trivial, trivial, trivial⟩⟩
  refine .conseq (.op (Sg := specs N) (𝓔 := E) (f := SEOp.ch) (F := input N) (ε := e) .unit .unit ?_)
    (fun _ w hw => ⟨emp, w, rfl, hw, join_comm (join_emp w)⟩)
  refine .op (Sg := specs N) (𝓔 := E) (f := SEOp.alloc) (F := (input N).wk) (ε := d) (numT 0) .unit ?_
  refine .conseq (.op (Sg := specs N) (𝓔 := E) (f := SEOp.free) (F := .top) (ε := Fx.one)
    (.var (.s (.s .z))) .unit ?_) ?_
  · exact .conseq (.app .stoup .unit (Fx.one_le _)) (fun _ _ _ => trivial)
  rintro ⟨⟨γ, x⟩, y⟩ w ⟨p, q, _, hq, hj⟩
  refine ⟨q, p, ⟨.num 0, ?_⟩, trivial, join_comm hj⟩
  simp only [Model.val, Model.var]
  exact single γ hq

/-- Apply the same identity-substitution/empty-frame argument as
RuleCorrespondence.apply_rule at the new specification table. -/
theorem equation : Der S₀ E (.eqReg (finish N) (allocateFirst N) (chooseFirst N) (input N)) := by
  have h := Der.sound equivariant noInvent Heap.w1 SSA.Std.w2 specs_valid (fun _ _ _ _ h => h.elim)
    (original (N := N))
  have hx : (system N).ax (finish N) (allocateFirst N) (chooseFirst N) (input N) :=
    ⟨orientations.1, ValidReg.typ (sound (toDer (total S₀))), ValidReg.typ h⟩
  have eq := Der.ax (𝓔 := E) (Subst.id [addr]) Assn.emp hx
  simpa only [RuleCorrespondence.subst_identity, Assn.substS_id, LTyR.substS_id, LTyR.star_emp, SSA.Std.star_emp] using eq

end SSA.BaseS7.Commute.Proofs
