module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.RulesTotal.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/RulesTotal.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S}

namespace LTyR

theorem proof_at_lower {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) : {k : S.LTy} →
    (L : LTyR I (O :: Γ) k) → (γ : I.env Γ) → (n : I.ty O) → (e : I.lab k) →
    (L.lower ρ hρ).at (γ, n) e = {w | ∃ m, ρ m n ∧ w ∈ L.at (γ, m) e}
  | _, .arr _ _ _, _, _, _ => rfl
  | _, .prod L _, γ, n, .inl e => proof_at_lower ρ hρ L γ n e
  | _, .prod _ M, γ, n, .inr e => proof_at_lower ρ hρ M γ n e
  | _, .top, _, _, e => e.elim

theorem proof_fx_lower {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) : {k : S.LTy} →
    (L : LTyR I (O :: Γ) k) → (L.lower ρ hρ).fx = L.fx
  | _, .arr _ _ _ => funext fun _ => rfl
  | _, .prod L M => by
      funext e
      cases e with
      | inl e => exact congrFun (proof_fx_lower ρ hρ L) e
      | inr e => exact congrFun (proof_fx_lower ρ hρ M) e
  | _, .top => funext fun e => e.elim

theorem proof_post_lower {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) {k : S.LTy}
    (L : LTyR I (O :: Γ) k) (γ : I.env Γ) (n : I.ty O) :
    (L.lower ρ hρ).post (γ, n) = {p | ∃ m, ρ m n ∧ p ∈ L.post (γ, m)} := by
  ext q
  show q.2 ∈ (L.lower ρ hρ).at (γ, n) q.1 ↔ _
  rw [proof_at_lower]
  rfl

theorem proof_post_ex {A : S.Ty} {k : S.LTy} (L : LTyR I (A :: Γ) k) (γ : I.env Γ) :
    L.ex.post γ = {p | ∃ a : I.ty A, p ∈ L.post (γ, a)} := by
  ext q
  show q.2 ∈ L.ex.at γ q.1 ↔ _
  rw [at_ex]
  rfl

end LTyR

variable {I : Model 𝔸 𝒟 W}

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

variable {l k k' : S.LTy} {L : LTyR I♭ Γ l}

theorem ValidLab.proof_fixTotal {O : S.Ty} {K : LTyR I♭ Γ k} {M : LTyR I♭ (O :: Γ) k'}
    {s : RTm I♭ Γ l (.lab k)} {t : RTm I♭ Γ (.prod k k') (.lab k')}
    (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (hwf : WellFounded ρ) (hs : ValidLab .tot L s K)
    (ht : ValidLab .tot (.prod K.wk (M.lower ρ hρ)) t.wk M) :
    ValidLab .tot L (.fix s t) M.ex := fun γ e => by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  rw [LTyR.at_ex, LTyR.fx_ex]
  refine Machine.HoldsL.union fun n => ?_
  have hc : ∀ x n, I.M.HoldsL .tot (M.fx x) (supp γ ∪ supp x) (t.den γ x)
      {h | (x, h) ∈ M.post (γ, n)} (sumPost (K.post γ) {p | ∃ m, ρ m n ∧ p ∈ M.post (γ, m)})
      (Sum.elim K.fx M.fx) := fun x n => by
    refine Machine.HoldsL.shrink hN hW1 (D := supp γ ∪ supp x) ((t.funSupports_den γ).apply x)
      (Pf := fun n => M.at (γ, n) x)
      (Qf := fun n => sumPost (K.post γ) {p | ∃ m, ρ m n ∧ p ∈ M.post (γ, m)})
      (fun π hπ a => ?_) (fun n => ?_) n
    · rw [← LTyR.at_smul]
      show M.at (π • γ, π • a) (π • x) = _
      rw [smul_eq_of_fixes_supp (x := γ) fun b hb => hπ b (by simp [hb]),
        smul_eq_of_fixes_supp (x := x) fun b hb => hπ b (by simp [hb])]
    · have := ht (γ, n) x
      rw [RTm.den_wk, LTyR.post_prod, LTyR.post_wk, LTyR.proof_post_lower, LTyR.fx_prod, LTyR.fx_wk,
        LTyR.proof_fx_lower, supp_cons] at this
      exact this.monoD (by intro b; simp only [Finset.mem_union]; tauto)
  have hd := Machine.HoldsL.daggerTotal hM hN hW1 (D₀ := supp γ) (c := t.den γ) (Q := K.post γ)
    (e := K.fx) (eI := M.fx)
    (t.funSupports_den γ) hwf (I := fun n => M.post (γ, n)) (sU := supp γ)
    (sL := fun n => supp γ ∪ supp n) (K.supports_post γ)
    (by rw [← LTyR.proof_post_ex]; exact M.ex.supports_post γ)
    (fun n => by
      rw [← LTyR.proof_post_lower ρ hρ, ← supp_cons]
      exact (M.lower ρ hρ).supports_post (γ, n)) K.fx_inv M.fx_inv hc e n
  show I.M.HoldsL .tot (M.fx e) (supp γ ∪ supp e)
    (Tree.bind (Tree.dagger (t.den γ) e) (s.den γ)) (M.at (γ, n) e) (L.post γ) L.fx
  exact Machine.HoldsL.bind hM hN hW1 ((FunSupports.dagger (t.funSupports_den γ)).apply e)
    (s.funSupports_den γ) (K.supports_post γ) (L.supports_post γ) K.fx_inv L.fx_inv hd
    fun x => (hs γ x).monoD (by intro a; simp only [Finset.mem_union]; tauto)

end

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hW2 : NomSepAlg.W2 𝔸 W)

include hE hI hW1 hW2

variable {ε : Fx} {l : S.LTy} {L : LTyR I♭ Γ l}

theorem ValidReg.proof_inhaleTotal {A : S.Ty} {P : Assn I♭ (A :: Γ)} {F : Assn I♭ Γ}
    {r : RTm I♭ (A :: Γ) l .reg} (hav : P.Avail) (hr : ValidReg .tot L.wk r (P.star F.wk) ε) :
    ValidReg .tot L (.inhale A P r) F (Fx.none.both ε) := fun γ => by
  refine holds_step hE hI hW1 (P' := P.star F.wk) γ id (fun _ _ => rfl) (supports_inhale P γ)
    ⟨⟨triple_inhale (M₀ := I.mach) hW1 (P.fam γ) (F.supports γ), fun h _ g w _ =>
      ⟨Machine.not_diverges_op, ?_⟩⟩, False.elim, False.elim, False.elim⟩ hr
  obtain ⟨a, p, hp, hc⟩ := hav γ w
  exact not_blocked_inhale (M₀ := I.mach) hW2 (P.fam γ) hp hc

theorem ValidReg.proof_refillTotal {A B : S.Ty} {P : Assn I♭ (A :: Γ)} {Q : Assn I♭ (B :: A :: Γ)}
    {F : Assn I♭ Γ} {r : RTm I♭ (B :: A :: Γ) l .reg} (e : Tm S .pure Γ A)
    (hdet : ∀ γ, (P.fam γ).Determinate) (hroom : Assn.Room P Q)
    (hr : ValidReg .tot L.wk.wk r ((Q.star F.wk.wk).and (Assn.eqTop e).wk) ε) :
    ValidReg .tot L (.exhale A P (.inhale B Q r)) ((P.subst e).star F)
      (Fx.detNb.both (Fx.none.both ε)) := by
  have hpart : ValidReg .part L (.exhale A P (.inhale B Q r)) ((P.subst e).star F)
      (Fx.detNb.both (Fx.none.both ε)) :=
    ValidReg.exhale hE hI hW1 e hdet (ValidReg.inhale hE hI hW1 (F := F.wk.and (Assn.eqTop e))
      (hr.forget.conseq fun _ _ ⟨h, f, hh, hf, hj⟩ => ⟨⟨h, f, hh, hf.1, hj⟩, hf.2⟩))
  intro γ
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  refine ⟨⟨(hpart γ).1, fun h hh g w hj => ?_⟩, (hpart γ).2⟩
  have hT := triple_exhale (M₀ := I.mach) hW1 (hdet γ) (I.val e γ) (F.supports γ)
  obtain ⟨p, f, hp, hf, hjpf⟩ := hh
  obtain ⟨fg, h1, h2⟩ := join_assoc hjpf hj
  show ¬ I.M.Diverges (Tree.bind (I.exhale A (P.fam γ)) fun a =>
      Tree.bind (I.inhale B (Q.fam (γ, a))) fun b => r.den ((γ, a), b)) w ∧
    ¬ I.M.Blocked (Tree.bind (I.exhale A (P.fam γ)) fun a =>
      Tree.bind (I.inhale B (Q.fam (γ, a))) fun b => r.den ((γ, a), b)) w
  refine Machine.total_bind_at hM (supports_exhale P γ)
    (supports_postOf (F.wk.and (Assn.eqTop e)) γ id fun _ _ => rfl) hT.1
    ⟨p, f, hp, hf, hjpf⟩ hj (hT.2 _ ⟨p, f, hp, hf, hjpf⟩ g w hj) ∅ ?_
  intro B₁ z w' h₁ hex _ hj₁ hm
  obtain ⟨rfl, rfl⟩ := exits_exhale (M₀ := I.mach) hW1 (hdet γ) (join_comm h2) hp hex
  obtain ⟨b, q, hq, y, hy⟩ := hroom (γ, I.val e γ) p hp w' w (join_comm h2)
  refine Machine.total_bind_at hM (c := I.inhale B (Q.fam (γ, I.val e γ)))
    (P := F.sat γ) (supports_inhale Q (γ, I.val e γ))
    (supports_postOf (Q.star F.wk.wk) (γ, I.val e γ) id fun _ _ => rfl)
    (triple_inhale (M₀ := I.mach) hW1 (Q.fam (γ, I.val e γ)) (F.supports γ)) hm.1 hj₁
    ⟨Machine.not_diverges_op, not_blocked_inhale (M₀ := I.mach) hW2 _ hq ⟨y, hy⟩⟩ ∅ ?_
  intro B' b' w'' h₂ _ _ hj₂ hm₂
  exact (hr ((γ, I.val e γ), b')).1.2 h₂ ⟨hm₂, rfl⟩ g w'' hj₂

theorem ValidReg.proof_newInhaleTotal {A : S.Ty} {P : Assn I♭ (A :: .base I.loc :: Γ)} {F : Assn I♭ Γ}
    {r : RTm I♭ (A :: .base I.loc :: Γ) l .reg} (hav : Assn.AvailNu P)
    (hr : ValidReg .tot L.wk.wk r
      ((P.star F.wk.wk).and (Assn.fresh (Γ := Γ) (A := .base I.loc)).wk) ε) :
    ValidReg .tot L (.new (.inhale A P r)) F (Fx.detNb.both (Fx.none.both ε)) := by
  have hpart : ValidReg .part L (.new (.inhale A P r)) F (Fx.detNb.both (Fx.none.both ε)) :=
    ValidReg.new hE hI hW1 (ValidReg.inhale hE hI hW1 (F := F.wk.and Assn.fresh)
      (hr.forget.conseq fun _ _ ⟨h, f, hh, hf, hj⟩ => ⟨⟨h, f, hh, hf.1, hj⟩, hf.2⟩))
  intro γ
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  refine ⟨⟨(hpart γ).1, fun h hh g w hj => ?_⟩, (hpart γ).2⟩
  have hT := triple_new (M₀ := I.mach) (El := TyDen I.base) (F.supports γ) (supp γ)
  show ¬ I.M.Diverges (Tree.bind I.new fun x =>
      Tree.bind (I.inhale A (P.fam (γ, I.ofName x))) fun a => r.den ((γ, I.ofName x), a)) w ∧
    ¬ I.M.Blocked (Tree.bind I.new fun x =>
      Tree.bind (I.inhale A (P.fam (γ, I.ofName x))) fun a => r.den ((γ, I.ofName x), a)) w
  refine Machine.total_bind_at hM (c := I.new) (s := ∅) (fun π _ => I.smul_new π)
    (supports_newPost (F.supports γ) (supp γ)) hT.1 hh hj (hT.2 h hh g w hj) ∅ ?_
  intro B x w' h₁ hex _ hj₁ hm
  obtain ⟨rfl, hxB, hBw⟩ := exits_new (M₀ := I.mach) hex
  have hxw : x ∉ supp (𝔸 := 𝔸) w' := fun hx => Finset.disjoint_left.1 hBw hxB hx
  obtain ⟨a, p, hp, hc⟩ := hav γ w' x hm.2 hxw
  refine Machine.total_bind_at hM (c := I.inhale A (P.fam (γ, I.ofName x)))
    (P := F.sat γ) (supports_inhale P (γ, I.ofName x))
    (supports_postOf (P.star F.wk.wk) (γ, I.ofName x) id fun _ _ => rfl)
    (triple_inhale (M₀ := I.mach) hW1 (P.fam (γ, I.ofName x)) (F.supports γ)) hm.1 hj₁
    ⟨Machine.not_diverges_op, not_blocked_inhale (M₀ := I.mach) hW2 _ hp hc⟩ ∅ ?_
  intro B' a' w'' h₂ _ _ hj₂ hm₂
  have hfr : Disjoint (supp (𝔸 := 𝔸) (I.ofName x)) (supp γ) := by
    have hsub : supp (𝔸 := 𝔸) (I.ofName x) ⊆ {x} := by
      rw [← supp_name x]
      exact supp_subset fun π hπ => by
        have h : π • I.ofName x = I.ofName (π • x) := (I.ofName_smul π x).symm
        rw [h, smul_eq_of_fixes_supp hπ]
    exact Finset.disjoint_left.2 fun b hb hγ => by
      have := hsub hb
      rw [Finset.mem_singleton] at this
      exact hm.2 (this ▸ hγ)
  exact (hr ((γ, I.ofName x), a')).1.2 h₂ ⟨hm₂, hfr⟩ g w'' hj₂

end

end Ref

end SSA.Designated
