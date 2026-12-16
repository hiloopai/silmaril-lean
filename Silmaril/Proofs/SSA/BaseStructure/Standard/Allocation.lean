module

public import Silmaril.Proofs.SSA.BaseStructure.Standard.Replace

/-!
# Returning the freshly allocated cell

Extends Neel Krishnaswami's *ssa-v2*, §§1.3–1.8 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Standard.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Sg : Specs (Std.model 𝔸)} {Γ : Ctx Std.sig}

variable (v : Tm Std.sig .pure Γ (.base .val))

private abbrev L : Std.sig.Ty := .base .loc

local macro "ok" : term => `(by unfold NoReplace; decide)

private theorem alloc_type :
    On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) NoReplace
      (.reg .tot (.arr L (freshExit (allocationPost v)) .one) (allocate v) .emp (Fx.detNb.both Fx.one)) := by
  refine .conseq ok (.opFresh (Sg := Std.specs 𝔸) (𝓔 := HeapTypicality.effects 𝔸)
    (f := .alloc) (ε := Fx.one) (F := .emp) ok v .unit rfl ?_) ?_
  · refine .conseq ok (.app ok (.stoup ok) (.var .z) (Fx.one_le _)) ?_
    rintro ⟨γ, a⟩ w ⟨⟨p, q, hp, rfl, hj⟩, hf⟩
    obtain rfl := join_func hj (join_emp p)
    refine ⟨a, ?_, hf⟩
    simp only [Model.val, Model.var]
    change w ∈ (allocationPost v).sat ((Std.model 𝔸).renEnv Ren.swap ((γ, a), a))
    rw [Model.renEnv_swap]
    refine ⟨?_, ?_⟩
    · change a = (Std.model 𝔸).val (.var .z) (γ, a)
      simp only [Model.val, Model.var]
    change w = Heap.single ((Std.model 𝔸).val (.var .z) (γ, a)) ((Std.model 𝔸).val v.wk (γ, a))
    rw [Tm.wk, Model.val_ren, Model.renEnv_wk]
    simp only [Model.val, Model.var]
    exact hp
  · exact fun _ w hw => ⟨w, emp, hw, rfl, join_emp w⟩

/-- An inhabited certificate under the unchanged allocation contract, for any argument. -/
theorem allocate_producer (v : Tm Std.sig .pure Γ (.base .val)) :
    Producer (allocationPost v) (allocate v) (Assn.emp (I := Std.model 𝔸)) :=
  .block (.op .alloc v (fun h => by cases h) (.jump (d := 0) (n := 0) _)) (toDer (alloc_type v)) ⟨trivial, trivial⟩

private theorem unique_post : NoChoice (allocationPost (𝔸 := 𝔸) v) :=
  ⟨fun _ _ _ _ _ h h' => h.2.trans h'.2.symm,
    fun _ _ _ _ _ _ _ _ _ _ h h' => h.1.trans h'.1.symm⟩

variable {A : Std.sig.Ty} {Q : Assn (Std.model 𝔸) (A :: .base .loc :: Γ)}
  {c : RTm (Std.model 𝔸) Γ (.arr A) .reg} {ε : Fx}

theorem forward_type
    (h : On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) NoReplace (.reg .tot (.arr A (freshExit Q) .one) c .emp ε)) :
    On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) NoReplace
      (.reg .tot (.arr A .top .one) (.slet (.lam (.app .stoup (.var .z))) c) .emp ε) := by
  refine .sletReg ok ?_ h
  exact .lam (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.one) ok
    (.conseq ok (.app ok (.stoup ok) (.var .z) (Fx.one_le _)) (fun _ _ _ => trivial))

local macro "both" : term => `(by unfold NoInv NoReplace; decide)

theorem statement_type (Q : Assn (Std.model 𝔸) (A :: .base .loc :: Γ)) :
    On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (fun c => NoInv c ∧ NoReplace c)
      (.reg .part (.arr A .top .one) (statement .emp Q (.app .stoup (.var .z)))
        (.star .emp .emp) (Fx.detNb.both (Fx.detNb.both (Fx.none.both Fx.one)))) := by
  refine .exhale (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.detNb.both (Fx.none.both Fx.one))
    both .unit ?_ ?_
  · rintro γ w w₁ p₁ w₂ p₂ a b h₁ h₂ rfl rfl
    exact ⟨Subsingleton.elim a b, (join_func (join_emp _) h₁).trans (join_func h₂ (join_emp _))⟩
  · refine .new (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.none.both Fx.one) both ?_
    refine .inhale (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.one) both ?_
    exact .conseq both (.app both (.stoup both) (.var .z) (Fx.one_le _)) (fun _ _ _ => trivial)

theorem forward_eq (hb : Producer Q c .emp) (hq : NoChoice Q)
    (h : On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) NoReplace (.reg .tot (.arr A (freshExit Q) .one) c .emp ε)) :
    WithProducers (𝔸 := 𝔸) (.eqReg (.arr A .top .one)
      (.slet (.lam (.app .stoup (.var .z))) c) (statement .emp Q (.app .stoup (.var .z))) .emp) := by
  have hp : HeapTypicality.Exact (Assn.emp (I := Std.model 𝔸) (Γ := Γ)) := fun _ _ h _ h' => h.trans h'.symm
  have hl := On.forgetReg (rules := NoReplace) ok (forward_type h)
  rw [← Std.star_emp (Assn.emp (I := Std.model 𝔸) (Γ := Γ))] at hl
  have e := WithProducers.replace (.app .stoup (.var .z)) hb hp hq
    (of_noReplace hl) (of_noReplace (mono (statement_type Q) (fun _ h => h.2)))
  rwa [Std.star_emp] at e

/-- One application of replacement, with the resulting cell live at the exit. -/
theorem allocation_equation (v : Tm Std.sig .pure Γ (.base .val)) :
    WithProducers (allocationEquation (𝔸 := 𝔸) v) :=
  forward_eq (allocate_producer v) (unique_post v) (alloc_type v)

end SSA.BaseStructure.Standard.Proofs
