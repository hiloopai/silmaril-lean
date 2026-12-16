module

public import Silmaril.SSA.Conservativity.Sequential
public import Silmaril.SSA.Conservativity.Ghosts
import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms
import Silmaril.Proofs.SSA.Conservativity.Sequential

public section

namespace SSA.Conservativity.Sequential.Proofs

open Ref Nom SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

private theorem returns_injective {a b : W} (u : I.ty .unit)
    (h : I.M.out (Tree.ret u) a = I.M.out (Tree.ret u) b) : a = b := by
  have ha := Machine.outIs_ret (M := I.M) u a
  have hb := (Machine.outIs_ret (M := I.M) u b).of_out_eq h
  have he : Res.mk (𝔸 := 𝔸) ∅ (u, a) = Res.mk ∅ (u, b) :=
    (hb.2.2 _).mp ((ha.2.2 _).mpr rfl)
  obtain ⟨π, hx, hf, _⟩ := Res.exists_perm_of_mk_eq he (supp (𝔸 := 𝔸) (u, a))
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
  rw [smul_eq_of_fixes_supp hf] at hx
  exact congrArg Prod.snd hx

-- Exhaling the entire resource, without an extra frame, leaves the empty state.
-- Thus both old states give the same set of outcomes for the next inhale.
theorem exact_of_agree (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {Q : Assn I Γ} (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : AgreeReg (RTm.havoc Q (embed I done)) (embed I done) (Q.star .emp)) :
    ∀ γ, (Q.sat γ).Subsingleton := by
  intro γ a ha b hb
  let U := (Q.wk (A := .unit)).fam γ
  let u : I.ty .unit := PUnit.unit
  have hh (w : W) (hw : w ∈ Q.sat γ) :
      I.M.out (I.inhale .unit U) emp = I.M.out (Tree.ret u) w := by
    have hr := h γ w ⟨w, emp, hw, rfl, join_emp w⟩ emp w (join_emp w)
    rw [RTm.den_havoc] at hr
    change I.M.out (Tree.bind (I.havocT U) Tree.ret) w = I.M.out (Tree.ret u) w at hr
    rw [Tree.bind_ret] at hr
    have hs := exhaleSet_eq (hd γ) (join_comm (join_emp w)) (show w ∈ U.sat u from hw) hW
    have key : I.M.out (I.havocT U) w = I.M.out (I.inhale .unit U) emp :=
      Machine.out_op_bind_uniq (Machine.withGhost_equivariant hE)
        (Machine.withGhost_noInvent hI hW) (sd := supp γ)
        (fun π hπ _ => supports_inhale (Q.wk (A := .unit)) γ π hπ) (by
          show orFault (exhaleSet U w) = _
          rw [hs, orFault_singleton]
          rfl)
    exact key.symm.trans hr
  exact returns_injective u ((hh a ha).symm.trans (hh b hb))

theorem havoc_iff (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hW' : NomSepAlg.W2 𝔸 W)
    (sp : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (ax : ∀ {Δ k} (L : LTyR I Δ k) r s P, Sg.ax L r s P → EqReg L r s P)
    {Q : Assn I Γ} (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    {L : LTyR I Γ (.arr .unit)} {ε δ : E.E Γ}
    (hr : Der Sg E (.reg .part L (RTm.havoc Q (embed I done)) (Q.star .emp) ε))
    (hs : Der Sg E (.reg .part L (embed I done) (Q.star .emp) δ)) :
    Der Sg E (.eqReg L (RTm.havoc Q (embed I done)) (embed I done) (Q.star .emp)) ↔
      ∀ γ, (Q.sat γ).Subsingleton :=
  ⟨fun h => exact_of_agree hE hI hW hd (h.sound hE hI hW hW' sp ax).2.2,
    fun h => .exhaleInhale _ h hr hs⟩

theorem havoc_erase (Q : Assn I Γ) (r : Reg S Γ l) :
    erase (RTm.havoc Q (embed I r)) = some r := by
  simp only [RTm.havoc, erase, ← embed_ren, erase_embed, Option.bind_some, LTm.pren_str_wk]

theorem done_typed (P : Assn I Γ) :
    Der Sg (coarse I) (.reg .part (exits I Γ Fx.none (.arr .unit)) (embed I done) P Fx.none) :=
  .conseq (.app .stoup .unit (Fx.le_refl Fx.none)) (fun _ _ _ => trivial)

theorem havoc_typed {Q : Assn I Γ} (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) :
    Der Sg (coarse I) (.reg .part (exits I Γ Fx.none (.arr .unit))
      (RTm.havoc Q (embed I done)) (Q.star .emp) Fx.none) := by
  refine .subEffectReg (.exhale (F := .emp) .unit hd (.inhale (ε := Fx.none) ?_)) (Fx.le_none _)
  exact done_typed _

theorem std_havoc_iff {Γ : Ctx Std.sig} {Q : Assn (Std.model 𝔸) Γ}
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) :
    Der (Std.specs 𝔸) (coarse (Std.model 𝔸))
      (.eqReg (exits (Std.model 𝔸) Γ Fx.none (.arr .unit))
        (RTm.havoc Q (embed _ done)) (embed _ done) (Q.star .emp)) ↔
      ∀ γ, (Q.sat γ).Subsingleton :=
  havoc_iff Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid
    (fun _ _ _ _ h => h.elim) hd (havoc_typed hd) (done_typed _)

theorem cell_determinate {Γ : Ctx Std.sig} (v : Tm Std.sig .pure Γ (.base .loc))
    (γ : (Std.model 𝔸).env Γ) :
    (((Std.ptAny v).wk (A := .unit)).fam γ).Determinate :=
  Std.ptAnyF_determinate ((Std.model 𝔸).val v γ)

theorem cell_not_equal :
    let I := Std.model ℕ
    let Q : Assn I [.base .loc] := Std.ptAny (.var .z)
    ¬ Der (Std.specs ℕ) (coarse I) (.eqReg (exits I _ Fx.none (.arr .unit))
      (RTm.havoc Q (embed I done)) (embed I done) (Q.star .emp)) := by
  intro I Q h
  have he := (std_havoc_iff (cell_determinate (.var .z))).mp h (PUnit.unit, 0)
  have e := he ⟨Val.num 0, rfl⟩ ⟨Val.num 1, rfl⟩
  cases (Std.single_inj e).2

end SSA.Conservativity.Sequential.Proofs
