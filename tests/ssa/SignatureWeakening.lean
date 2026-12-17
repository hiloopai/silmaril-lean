module

import Silmaril.SSA.BaseInsertion.Signature.Weakening.Thms

/-! S2 in Neel Krishnaswami's base calculus with typed heap equations.
See `NOTICES/KrishnaswamiSSA`. -/

open SSA SSA.Ref SSA.BaseStructure SSA.BaseInsertion.Signature
open SSA.BaseInsertion.Signature.Weakening

-- Literal weakening. Keep the programs and heap fixed while changing one contract.
example :
    let j := equation ℕ
    WithVectors j ∧ (wk loc j).Valid ∧ ¬ WithVectors (wk loc j) ∧
      Der (exactSpecs ℕ) (effects ℕ) (wk loc j) := by
  have d := Graded.of_der (regions ℕ)
  exact ⟨d, valid_wk ℕ d loc, no_equation ℕ, (exact_repair ℕ loc .one).1⟩

-- Allow every rule, including replacement with arbitrarily many private names.
example (φ : Fx) :
    let j := labelEquation ℕ φ
    Graded (unmarked j) ∧ ¬ Graded (wk loc (unmarked j)) :=
  unmarked_failure (labels ℕ φ) (no_labels ℕ φ)

-- The loss is determinism. Modes and nonblocking need not be lost.
example (m : Mode) (ε : Fx) (hd : ε.det) :
    WithVectors (regionTyping ℕ .tot Fx.detNb) ∧ WithVectors (labelTyping ℕ .tot Fx.detNb) ∧
    WithVectors (wk loc (regionTyping ℕ .tot Fx.nbOnly)) ∧ WithVectors (wk loc (labelTyping ℕ .tot Fx.nbOnly)) ∧
    ¬ WithVectors (wk loc (regionTyping ℕ m ε)) ∧ ¬ WithVectors (wk loc (labelTyping ℕ m ε)) :=
  ⟨.of_der (region ℕ), .of_der (label ℕ), .of_der (weakened_nb ℕ loc).1, .of_der (weakened_nb ℕ loc).2,
    no_region ℕ m ε hd, no_label ℕ m ε hd⟩

-- No stronger region grade can restore the comparison under these projection laws.
example (E : EffAlg (model ℕ)) (l : FlagLaws E) :
    ¬ Graded (E := E) (wk loc (.eqReg (Γ := []) (.arr value .emp .one)
      (Conservativity.Sequential.embed (model ℕ) indirect) (Conservativity.Sequential.embed (model ℕ) direct) .emp)) :=
  Graded.not_wk l loc (no_equation ℕ)

-- Both outcomes below are exits of the redirected program.
example (a : ℕ) :
    let r := Conservativity.Sequential.embed (model ℕ) (scheduled (Γ := []))
    let t := (redirect .z (r.wk (A := loc))).den ((), a)
    ∃ o, o ≠ Nom.Res.mk ∅ (Val.name a, SepAlg.emp) ∧
      (model ℕ).M.ExitsTo t SepAlg.emp o ∧ (model ℕ).M.ExitsTo t SepAlg.emp (Nom.Res.mk ∅ (Val.name a, SepAlg.emp)) :=
  two_outcomes ℕ a

-- In particular the allocation expansion is available under the new location.
example (v : Tm sig .pure [loc] value) :
    let r : RTm (model ℕ) [loc, loc] finish .reg := .app .stoup .unit
    WithVectors (.eqReg (.arr .unit .top .one)
      (.op (.builtin .alloc) v r) (.new (.inhale .unit (pt (.var .z) v.wk).wk r.wk)) .emp) := by
  intro r
  refine .equation (a := Fx.detNb.both Fx.one) (b := Fx.detNb.both (Fx.none.both Fx.one))
    (.inl (.allocNew v r)) (.of_der ?_) (.of_der ?_)
  · refine .conseq (.op (Sg := specs ℕ) (𝓔 := effects ℕ) (f := .builtin .alloc)
      (F := .emp) (ε := Fx.one) v .unit ?_) ?_
    · exact .conseq (.app .stoup .unit (Fx.one_le _)) (fun _ _ _ => trivial)
    · exact fun _ w e => ⟨w, _, e, rfl, SepAlg.join_emp w⟩
  · refine .new (𝓔 := effects ℕ) (ε := Fx.none.both Fx.one) (.inhale (𝓔 := effects ℕ) (ε := Fx.one) ?_)
    exact .conseq (.app .stoup .unit (Fx.one_le _)) (fun _ _ _ => trivial)
