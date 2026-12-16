module

public import Silmaril.SSA.ImplementationMaps.Validity.Defs

/-! Exact equations in the reduct. Global progress is one way to obtain source safety. -/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open Nom Machine SepAlg Silmaril.SSA.SpawnLaws

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {F : Syntax I} {U V : Specs I} {E D : EffAlg I} {G : Effects F E D}
  (keep : F.body I.sched.ch.kind = none)

private theorem op_back (hp : Progress F) (a : I.sig.Act) :
    Preserves (reduct F keep).M I.M (F.fullCode a) (Tree.op a) := by
  intro w hf
  refine (reduct_op keep a w ?_).symm
  apply mt faults_op_iff.mp
  rcases a with ⟨f | k, v⟩
  · have g := hp ⟨f, v⟩ w hf
    exact Option.ne_none_iff_exists'.mpr ⟨_, collapse_some.mpr ⟨g, rfl⟩⟩
  · have h : I.M.step ⟨.inr k, v⟩ w ≠ none := mt faults_op_iff.mpr hf
    cases k <;> exact h

theorem reverse_out (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
    (hp : Progress F) {X : Type} [Nominal 𝔸 X] {e : I.T X} {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) e) : Preserves (reduct F keep).M I.M (expand F.fullCode e) e := by
  have hid : Natural (𝔸 := 𝔸) (Tree.op : Code I.sig I.sig) := fun π a => (Tree.smul_op π a).symm
  have k := compare_expansions (withGhost_equivariant he) (withGhost_equivariant (reduct_equivariant keep he))
    (withGhost_noInvent hi hw) (withGhost_noInvent (reduct_noInvent keep hi hw) hw)
    (fullCode_natural F) hid (op_back keep hp) hs
  rwa [expand_id] at k

variable {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {r t : RTm I Γ l .reg} {P : Assn I Γ}

theorem safe_of_progress (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
    (hp : Progress F) (hr : Sequential r) {m a} (ht : ValidReg m (F.label L) (F.term r) (F.assn P) a) :
    Safe F keep r P := by
  intro γ h hh g w hj
  have nf := ((ht γ).triple h hh g w hj).1
  have k := reverse_out keep he hi hw hp ((represent F keep r).supports_den γ)
  rw [region_den F keep r hr γ] at k
  exact ((out_iff nf).mp (k w nf)).1

private theorem reflect_partial (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
    (hr : Sequential r) (safe : Safe F keep r P)
    (ht : ValidReg .part (F.label L) (F.term r) (F.assn P) Fx.none) :
    ValidReg .part (exits F keep L) (represent F keep r) (predicate F keep P) Fx.none := by
  intro γ
  apply holdsL_none_iff.mpr
  have post : (exits F keep L).post γ = (F.label L).post γ := by
    ext p
    change p.2 ∈ (exits F keep L).at γ p.1 ↔ p.2 ∈ (F.label L).at γ p.1
    rw [exits_at]
  rw [post]
  intro h hh g w hj
  have nf := safe γ h hh g w hj
  have eq := region_out F keep he hi hw r hr γ nf
  refine ⟨nf, fun B x v e => ?_⟩
  obtain ⟨B', x', w', e', ho⟩ := (((out_iff nf).mp eq).2.1 _).mp ⟨_, _, _, e, rfl⟩
  obtain ⟨A, y, h', u, ho', hg, hq, j, q⟩ := ((ht γ).triple h hh g w hj).2 B' x' w' e'
  exact ⟨A, y, h', u, ho.trans ho', hg, hq, j, q⟩

theorem reflect_equation (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
    (hr : Sequential r) (ht : Sequential t) (sr : Safe F keep r P) (st : Safe F keep t P)
    (eq : EqReg (F.label L) (F.term r) (F.term t) (F.assn P)) :
    EqReg (exits F keep L) (represent F keep r) (represent F keep t) (predicate F keep P) := by
  refine ⟨reflect_partial keep he hi hw hr sr eq.1, reflect_partial keep he hi hw ht st eq.2.1, ?_⟩
  intro γ h hh g w hj
  exact (region_out F keep he hi hw r hr γ (sr γ h hh g w hj)).trans
    ((eq.2.2 γ h hh g w hj).trans (region_out F keep he hi hw t ht γ (st γ h hh g w hj)).symm)

theorem reduct_valid (H : Actions G U V) (K : Logic F) (m : ValidModel V) (nb : Nonblocking F U E)
    (images : ∀ {Γ l} {L : LTyR I Γ l} {r s P}, U.ax L r s P →
      Sequential r ∧ Sequential s ∧ Safe F keep r P ∧ Safe F keep s P ∧
        EqReg (F.label L) (F.term r) (F.term s) (F.assn P)) : ValidModel (theory F keep U) := by
  refine ⟨reduct_equivariant keep m.equivariant, reduct_noInvent keep m.noInvent m.w1,
    m.w1, m.w2, ?_, ?_⟩
  · exact fun f => contract_valid keep H K m.equivariant m.noInvent m.w1 m.w2 m.specs m.axioms f (nb f)
  · rintro Γ l _ _ _ _ ⟨L, r, s, P, ax, rfl, rfl, rfl, rfl⟩
    obtain ⟨hr, hs, sr, ss, eq⟩ := images ax
    exact reflect_equation keep m.equivariant m.noInvent m.w1 hr hs sr ss eq

theorem axiom_image (H : Rules G U V) (m : ValidModel V) (ax : U.ax L r t P) :
    EqReg (F.label L) (F.term r) (F.term t) (F.assn P) := by
  rcases H.ax ax (Subst.id Γ) with h | h
  · exact m.axioms _ _ _ _ h
  have e : F.sub (Subst.id Γ) = Subst.id Γ := funext fun _ => funext fun x => F.value_var x
  rw [e] at h
  have k := Der.sound m.equivariant m.noInvent m.w1 m.w2 m.specs m.axioms h
  simpa only [Judg.Valid, EqReg, ValidReg, AgreeReg, RTm.den_subst, Assn.substS, Assn.map,
    LTyR.post_substS, LTyR.fx_substS, Model.substEnv_id] using k

theorem rules_model (H : Rules G U V) (m : ValidModel V) (nb : Nonblocking F U E)
    (hp : Progress F)
    (seq : ∀ {Γ l} {L : LTyR I Γ l} {r s P}, U.ax L r s P → Sequential r ∧ Sequential s) :
    ValidModel (theory F keep U) := by
  apply reduct_valid keep H.toActions H.logic m nb
  intro Γ l L r s P ax
  obtain ⟨hr, hs⟩ := seq ax
  have eq := axiom_image H m ax
  exact ⟨hr, hs, safe_of_progress keep m.equivariant m.noInvent m.w1 hp hr eq.1,
    safe_of_progress keep m.equivariant m.noInvent m.w1 hp hs eq.2.1, eq⟩

theorem progress_of_specs (H : Actions G U V) (K : Logic F) (m : ValidModel V) (nb : Nonblocking F U E)
    (domain : ∀ f a w, ¬ I.M.Faults (F.code ⟨f, a⟩) w →
      ∃ b h g, h ∈ (contract F keep (U.sp f)).pre a b ∧ Join h g w) :
    Progress F := by
  rintro ⟨f, a⟩ w k
  obtain ⟨b, h, g, hh, j⟩ := domain f a w k
  obtain ⟨_, step, _⟩ :=
    contract_valid keep H K m.equivariant m.noInvent m.w1 m.w2 m.specs m.axioms f (nb f) a b h hh g w j
  exact (collapse_some.mp step).1

end SSA.Ref.ImplementationMaps.Proofs
