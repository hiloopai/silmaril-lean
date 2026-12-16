module

public import Silmaril.SSA.KrishnaswamiValidity.Std.UnitPred.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/UnitPred.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ}

theorem Graded.CDerOn.proof_out_ro_std {Ax : CAx9BA (thrD16 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (Graded.eff 𝔸).E Γ}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax R (.reg .part L r P ε)) (hro : ((Graded.eff 𝔸).fx ε).has .ro)
    {γ : (modelD16 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (((∃ x : (modelD16 𝔸).lab k,
          (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
            (modelD16 𝔸).Mt.withSched.out
              (run (St.init (Tree.forget (Tree.ret x : (thrD16 𝔸).Tr ((modelD16 𝔸).lab k))))) w) ∨
        (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
          (modelD16 𝔸).Mt.withSched.out
            (run (St.init (Tree.forget (⊥ : (thrD16 𝔸).Tr ((modelD16 𝔸).lab k))))) w) ∧
      ¬ (modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w) ∧
      ∃ O, (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some O ∧
        O.Nonempty :=
  ⟨CUnitReg.out_ro equivariantD16 noInventD16 Heap.w1
      (Graded.CDerOn.unit_std hR hR' h hro) hp hj,
    CUnitReg.out_nb equivariantD16 noInventD16 Heap.w1
      (Ref.Graded.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff_actValid 𝔸) hR hR' h).1
      (Graded.CDerOn.unit_nb_of_ro_std hR hR' h hro) hp hj⟩

theorem Graded.proof_unit_forkJoin_of_der {Ax : CAx9BA (thrD16 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {P₀ : CAssnD16 (thrD16 𝔸) Γ}
    (P Q : FmlInD16 (thrD16 𝔸) Γ) (c : CTm9BA (thrD16 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm9BA (thrD16 𝔸) Γ ξ k .reg)
    {ε ε' : (Graded.eff 𝔸).E Γ}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax R (.reg .part L (.fork P Q c (.join (.var .z) r.wk)) P₀ ε))
    (h' : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax R (.reg .part L (.slet (.lam r.wk) c) P₀ ε'))
    {π : Pred} (hπ : ((Graded.eff 𝔸).fx ε').has π) :
    CUnitReg π (.fork P Q c (.join (.var .z) r.wk)) P₀ :=
  (unit_forkJoin_std P Q c r
    (Ref.Graded.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff_actValid 𝔸) hR hR' h).1
    (Ref.Graded.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff_actValid 𝔸) hR hR' h').1 π).2
    (Graded.CDerOn.unit_std hR hR' h' hπ)

/-- The rule is not `eq-effect`. -/
local macro "ok" : term => `(by decide)

theorem Graded.proof_n1L_der {Ax : CAx9BA (thrD16 𝔸)} (μ : Mode) :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect)
      (.reg μ n1Ty n1L n1Pre (Fx.both Fx.none (Fx.both Fx.nbOnly Fx.one))) := by
  unfold n1Ty n1L n1Pre
  lg_simp
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.acquire ok μ (R := lockRD16.wk) (F := AssnD16.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := ∅) (x := 1 / 2) (hx := half_pos') (hx' := half_le_one)
    (fun _ => ⟨WithTop.coe_lt_coe.2 Nat.zero_lt_one,
      fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eqD16 (by lg_simp; rw [halfF_assnD16, star_empD16]))
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.release ok μ (R := lockRD16.wk) (F := AssnD16.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := insert 0 ∅) (x := 1 / 2) (hx := half_pos')
    (hx' := half_le_one) (fun _ _ => thr_noHeldD16 _) ?_)
    (entails_of_eqD16 rfl)
  refine Graded.CDerOn.conseq ok μ
    (P := (Ref.obsAD16 (thrD16 𝔸) _ ((1 : ℕ) : WithTop ℕ) ∅).star halfFD16.assn)
    (Graded.CDerOn.exit (fun _ h => h.1) μ _ (Fx.le_refl _) fun _ _ hq => hq)
    (entails_of_eqD16 ?_)
  show ((Ref.obsAD16 (thrD16 𝔸) _ ((1 : ℕ) : WithTop ℕ) ((insert 0 (∅ : Finset ℕ)).erase 0)).star
    _).star _ = _
  rw [obsA_erase_insertD16, star_empD16, halfF_assnD16]
  lg_simp

theorem Graded.proof_n1R_der {Ax : CAx9BA (thrD16 𝔸)} (μ : Mode) :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ n1Ty n1R n1Pre Fx.one) :=
  Graded.CDerOn.exit (fun _ h => h.1) μ _ (Fx.le_refl _) fun _ _ hq => hq

theorem Graded.proof_n1L_valid : CValidReg9BA (n1Ty (𝔸 := 𝔸)) n1L n1Pre :=
  (Ref.Graded.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff_actValid 𝔸) (fun h => h.1 rfl)
    (fun h => h.2 rfl) (Graded.proof_n1L_der (Ax := fun _ _ _ _ => False) .part)).1

theorem Graded.proof_n1R_valid : CValidReg9BA (n1Ty (𝔸 := 𝔸)) n1R n1Pre :=
  (Ref.Graded.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff_actValid 𝔸) (fun h => h.1 rfl)
    (fun h => h.2 rfl) (Graded.proof_n1R_der (Ax := fun _ _ _ _ => False) .part)).1

theorem Graded.proof_n1_eff : CEffReg9BA (effSemD16 𝔸) (n1Ty (𝔸 := 𝔸)) n1R n1Pre Fx.one :=
  (Ref.Graded.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff_actValid 𝔸) (fun h => h.1 rfl)
    (fun h => h.2 rfl) (Graded.proof_n1R_der (Ax := fun _ _ _ _ => False) .part)).2

end

end Std

end SSA
