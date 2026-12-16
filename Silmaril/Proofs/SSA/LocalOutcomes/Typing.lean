module

public import Silmaril.SSA.LocalOutcomes.Generators.Thms
public import Silmaril.SSA.LocalOutcomes.Iteration.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, §§6.4–6.5 of lab-assertions-theory.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.LocalOutcomes

open Nom SepAlg Machine Ref
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {𝓔 : EffAlg I} {Γ : Ctx S} {l k k' : S.LTy}

private theorem label_ex {A : S.Ty} {t : RTm I Γ l (.lab k)} {K : LTyR I (A :: Γ) k}
    (ht : Label t.wk K) : Label t K.ex := by
  intro γ e hn h hh
  rw [LTyR.fx_ex] at hn
  rw [LTyR.at_ex] at hh
  obtain ⟨a, ha⟩ := hh
  have H := ht (γ, a) e hn h ha
  rwa [RTm.den_wk] at H

private theorem label_bind (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {c : I.T (I.lab k)} {P : Set W}
    {K : LTyR I Γ k} {t : RTm I Γ l (.lab k)} {γ : I.env Γ} {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (ht : I.M.Triple c P (Fx.restr (K.post γ) K.fx .nb))
    (hc : Local I.M c P) (hl : Label t K) : Local I.M (c.bind (t.den γ)) P := by
  exact local_bind (withGhost_equivariant hE) (withGhost_noInvent hI hW) hW hs
    (t.funSupports_den γ) (Fx.supports_restr (K.supports_post γ) K.fx_inv) ht hc
    fun x p hp => hl γ x hp.2 p hp.1

/-- Use the restricted postcondition as the invariant. It records that
the reached label has the effect predicate, even on a back edge. -/
private theorem label_fix (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {K : LTyR I Γ k} {N : LTyR I Γ k'}
    {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k k') (.lab k')}
    (hv : ValidLab .part (.prod K N) t N) (hs : Label s K) (ht : Label t N) :
    Label (.fix s t) N := by
  intro γ x hn h hh
  let Q := Fx.restr (K.post γ) K.fx .nb
  let J := Fx.restr (N.post γ) N.fx .nb
  have hQ := Fx.supports_restr (π := .nb) (K.supports_post γ) K.fx_inv
  have hJ := Fx.supports_restr (π := .nb) (N.supports_post γ) N.fx_inv
  have hQJ := supports_sumPost hQ hJ
  have hT : ∀ x, I.M.Triple (t.den γ x) {p | (x, p) ∈ J} (sumPost Q J) := by
    intro z p hp
    have H := ((hv γ z).2 .nb hp.2).2
    rw [LTyR.post_prod, LTyR.fx_prod, Fx.restr_sumPost] at H
    exact H p hp.1
  have hL : ∀ x, Local I.M (t.den γ x) {p | (x, p) ∈ J} :=
    fun z p hp => ht γ z hp.2 p hp.1
  have hd := t.funSupports_den γ
  have hM := withGhost_equivariant (El := TyDen I.base) hE
  have hN := withGhost_noInvent (El := TyDen I.base) hI hW
  exact label_bind hE hI hW (hd.dagger.apply x) (Triple.dagger hM hd hQ hQJ hT x)
    (local_dagger hM hN hW hd hQ hQJ hT hL x) hs h ⟨hh, hn⟩

/-- Forget the decreasing index and take the union invariant. -/
private theorem label_fixTotal (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {O : S.Ty} {K : LTyR I Γ k} {N : LTyR I (O :: Γ) k'}
    {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k k') (.lab k')}
    (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (hv : ValidLab .tot (.prod K.wk (N.lower ρ hρ)) t.wk N)
    (hs : Label s K) (ht : Label t.wk N) : Label (.fix s t) N.ex := by
  have hu : (LTyR.prod K N.ex).wk.Sub (.prod K.wk (N.lower ρ hρ)) := by
    constructor
    · rintro ⟨γ, n⟩ e
      rw [LTyR.at_wk]
      cases e with
      | inl e =>
        change K.wk.at (γ, n) e ⊆ K.at γ e
        rw [LTyR.at_wk]
      | inr e =>
        change (N.lower ρ hρ).at (γ, n) e ⊆ N.ex.at γ e
        rw [LTyR.at_lower, LTyR.at_ex]
        exact fun _ ⟨m, _, hm⟩ => ⟨m, hm⟩
    · intro e
      rw [LTyR.fx_wk, LTyR.fx_prod, LTyR.fx_prod, LTyR.fx_wk, LTyR.fx_ex, LTyR.fx_lower]
      exact Fx.le_refl _
  exact label_fix hE hI hW (ValidLab.ex hI hW (ValidLab.narrow hE hv.forget hu)) hs (label_ex ht)

private def OnTyping : Judg I 𝓔 → Prop
  | .lab _ _ t K => Label t K
  | .reg _ _ r P ε => 𝓔.pred .nb ε → Region r P
  | .eqReg .. | .eqLab .. => True

private theorem onTyping (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h9 : I9 Sg)
    (sound : ∀ {j : Judg I 𝓔}, Der Sg 𝓔 j → j.Valid)
    {j : Judg I 𝓔} (hd : Der Sg 𝓔 j) : OnTyping j := by
  induction hd with
  | stoup => exact fun _ e _ h _ => local_ret e h
  | fst _ ih => exact fun γ e => ih γ (.inl e)
  | snd _ ih => exact fun γ e => ih γ (.inr e)
  | pair _ _ ih ih' =>
    intro γ e
    cases e with
    | inl e => exact ih γ e
    | inr e => exact ih' γ e
  | top => exact fun _ e => e.elim
  | lam _ ih => exact fun γ a hn => ih hn (γ, a)
  | fix _ dt ih ih' => exact label_fix hE hI hW (sound dt) ih ih'
  | fixTotal ρ hρ _ _ dt ih ih' => exact label_fixTotal hE hI hW ρ hρ (sound dt) ih ih'
  | @sletLab _ _ _ _ _ _ _ _ _ s _ ds ih ih' =>
    exact fun γ e hn => label_bind hE hI hW ((s.funSupports_den γ).apply e)
      (((sound ds γ e).2 .nb hn).2) (ih' γ e hn) ih
  | subLab _ sub ih =>
    exact fun γ e hn h hh => ih γ e ((sub.sound.2 e).2.2 hn) h (sub.sound.1 γ e hh)
  | narrowLab _ _ ih => exact ih
  | meet _ _ ih ih' =>
    intro γ e hn h hh
    rw [LTyR.fx_meet] at hn
    rw [LTyR.at_meet] at hh
    exact hh.elim (ih γ e hn.1 h) (ih' γ e hn.2 h)
  | exLab _ ih => exact label_ex ih
  | frameLab _ _ ih =>
    intro γ e hn h hh
    rw [LTyR.fx_star] at hn
    rw [LTyR.at_star] at hh
    obtain ⟨p, _, hp, _, j⟩ := hh
    exact frame hW (ih γ e hn p hp) j
  | eqEffectLab _ _ de _ _ _ ih =>
    exact fun γ e hn => of_agree (ih γ e hn) ((sound de).2.2 γ e).symm
  | thenLab _ _ ih =>
    intro γ e hn h hh
    rw [LTyR.fx_seq_apply] at hn
    rw [LTyR.at_seq] at hh
    exact ih γ e hn.1 h hh
  | forgetLab _ ih => exact ih
  | app _ v hφ ih => exact fun hn γ => ih γ (I.val v γ) (hφ.2.2 hn)
  | @let_ _ _ _ _ _ _ v _ _ _ ih =>
    exact fun hn γ h hh => ih (𝓔.pred_wk .nb _ hn) (γ, I.val v γ) h ⟨hh, rfl⟩
  | @letpair _ _ _ _ _ _ _ v _ _ _ ih =>
    exact fun hn γ h hh => ih (𝓔.pred_wk .nb _ (𝓔.pred_wk .nb _ hn))
      ((γ, (I.val v γ).1), (I.val v γ).2) h ⟨hh, rfl⟩
  | @op _ _ _ _ f v e F _ _ _ ih =>
    exact fun hn => region_op hE hI hW h9 (hSg f) v e F fun γ x p hp _ =>
      ih (𝓔.pred_wk .nb _ (𝓔.pred_seq .nb _ _ hn).2) (γ, x) p hp
  | @opFresh _ _ _ _ f v e F _ _ hf _ ih =>
    exact fun hn => region_op hE hI hW h9 (hSg f) v e F fun γ x p hp hd =>
      ih (𝓔.pred_wk .nb _ (𝓔.pred_seq .nb _ _ hn).2) (γ, x) p ⟨hp, hd hf⟩
  | @case _ _ _ _ _ _ _ v _ _ _ _ _ _ ih ih' =>
    intro hn γ h hh
    obtain ⟨h₁, h₂⟩ := 𝓔.pred_join .nb _ _ hn
    simp only [RTm.den]
    cases hv : I.val v γ with
    | inl a => exact ih (𝓔.pred_wk .nb _ h₁) (γ, a) h ⟨hh, hv⟩
    | inr b => exact ih' (𝓔.pred_wk .nb _ h₂) (γ, b) h ⟨hh, hv⟩
  | abort v => exact fun _ γ => (I.val v γ).elim
  | @sletReg _ _ _ _ _ _ _ _ r _ _ dr ih ih' =>
    exact fun hn γ => label_bind hE hI hW (r.supports_den γ)
      (((sound dr γ).2 .nb hn).2) (ih' hn γ) ih
  | conseq _ hp ih => exact fun hn γ h hh => ih hn γ h (hp γ hh)
  | narrowReg _ _ ih => exact ih
  | or _ _ ih ih' => exact fun hn γ h hh => hh.elim (ih hn γ h) (ih' hn γ h)
  | exReg _ ih =>
    rintro hn γ h ⟨a, ha⟩
    have H := ih (𝓔.pred_wk .nb _ hn) (γ, a) h ha
    rwa [RTm.den_wk] at H
  | bot => exact fun _ _ _ hh => hh.elim
  | frameReg _ _ ih =>
    rintro hn γ _ ⟨p, _, hp, _, j⟩
    exact frame hW (ih hn γ p hp) j
  | exhale e hd _ ih =>
    exact fun hn => region_exhale hE hI hW e hd (ih (𝓔.pred_wk .nb _ (𝓔.pred_seq .nb _ _ hn).2))
  | observe e hf _ ih =>
    exact fun hn => region_observe hE hI hW e hf (ih (𝓔.pred_wk .nb _ (𝓔.pred_seq .nb _ _ hn).2))
  | new _ ih =>
    exact fun hn => region_new hE hI hW (ih (𝓔.pred_wk .nb _ (𝓔.pred_seq .nb _ _ hn).2))
  | par => exact fun hn => (𝓔.not_par .nb (𝓔.pred_seq .nb _ _ hn).1).elim
  | inhale | inhaleTotal =>
    exact fun hn => (𝓔.not_inhale .nb (𝓔.pred_seq .nb _ _ hn).1).elim
  | refillTotal | newInhaleTotal =>
    exact fun hn => (𝓔.not_inhale .nb (𝓔.pred_seq .nb _ _ (𝓔.pred_seq .nb _ _ hn).2).1).elim
  | subEffectReg _ hle ih => exact fun hn => ih (𝓔.pred_le .nb _ _ _ hle hn)
  | eqEffectReg _ de _ _ _ ih =>
    exact fun hn γ => of_agree (ih hn γ) ((sound de).2.2 γ).symm
  | thenReg _ _ ih => exact fun hn => ih (𝓔.pred_seq .nb _ _ hn).1
  | roInv _ _ _ _ _ ih =>
    rintro hn γ _ ⟨p, _, hp, _, j⟩
    exact frame hW (ih (𝓔.pred_seq .nb _ _ hn).1 γ p hp.1) j
  | forgetReg _ ih => exact ih
  | _ => exact True.intro

/-- M12 for actual region derivations, including changes of effect by equality. -/
theorem Proofs.region
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Δ : Ctx S} {z : S.LTy} (L : LTyR I Δ z) (r r' : RTm I Δ z .reg) (P : Assn I Δ),
      Sg.ax L r r' P → EqReg L r r' P)
    (h9 : I9 Sg)
    {m : Mode} {L : LTyR I Γ l} {r : RTm I Γ l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (hd : Der Sg 𝓔 (.reg m L r P ε)) (hn : 𝓔.pred .nb ε) : Region r P := by
  exact onTyping hE hI hW1 hSg h9 (Der.sound hE hI hW1 hW2 hSg hAx) hd hn

/-- Label version of M12, restricted separately at each exit. -/
theorem Proofs.label
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Δ : Ctx S} {z : S.LTy} (L : LTyR I Δ z) (r r' : RTm I Δ z .reg) (P : Assn I Δ),
      Sg.ax L r r' P → EqReg L r r' P)
    (h9 : I9 Sg)
    {m : Mode} {L : LTyR I Γ l} {t : RTm I Γ l (.lab k)} {K : LTyR I Γ k}
    (hd : Der Sg 𝓔 (.lab m L t K)) : Label t K := by
  exact onTyping hE hI hW1 hSg h9 (Der.sound hE hI hW1 hW2 hSg hAx) hd

/-- M12 as the set equation of §6.4. A deterministic partial region
can have divergence as its unique outcome. Totality rules that out. -/
theorem Proofs.m12
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Δ : Ctx S} {z : S.LTy} (L : LTyR I Δ z) (r r' : RTm I Δ z .reg) (P : Assn I Δ),
      Sg.ax L r r' P → EqReg L r r' P)
    (h9 : I9 Sg)
    {m : Mode} {L : LTyR I Γ l} {r : RTm I Γ l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (hd : Der Sg 𝓔 (.reg m L r P ε)) (hn : 𝓔.pred .nb ε)
    (γ : I.env Γ) (h : W) (hh : h ∈ P.sat γ) :
    ∃ O, I.M.out (r.den γ) h = some O ∧
      (∀ g w, Join h g w → Fits O g ∧ I.M.out (r.den γ) w = some (tensor O g)) ∧
      O.Nonempty ∧ (𝓔.pred .det ε → ∃ o, O = {o}) ∧ (m = .tot → none ∉ O) := by
  obtain ⟨O, eq, H⟩ := (localAt_iff_framed hW1).mp
    (Proofs.region hE hI hW1 hW2 hSg hAx h9 hd hn γ h hh)
  have hv := Der.sound hE hI hW1 hW2 hSg hAx hd γ
  obtain ⟨_, div, exits⟩ := out_set.mp eq
  refine ⟨O, eq, H, ?_, ?_, ?_⟩
  · rcases ((hv.2 .nb hn).1 h hh _ _ (join_emp h)).2.1 with d | ⟨o, he⟩
    · exact ⟨none, div.mpr d⟩
    · exact ⟨some o, (exits o).mpr he⟩
  · intro hdet
    rcases ((hv.2 .det hdet).1 h hh _ _ (join_emp h)).2 with ⟨d, no⟩ | ⟨o, he, nd, uniq⟩
    · refine ⟨none, Set.eq_singleton_iff_unique_mem.mpr ⟨div.mpr d, ?_⟩⟩
      rintro (_ | u) hu
      · rfl
      · exact (no u ((exits u).mp hu)).elim
    · refine ⟨some o, Set.eq_singleton_iff_unique_mem.mpr ⟨(exits o).mpr he, ?_⟩⟩
      rintro (_ | u) hu
      · exact (nd (div.mp hu)).elim
      · exact congrArg some (uniq u ((exits u).mp hu))
  · rintro rfl hm
    exact (hv.1.2 h hh _ _ (join_emp h)).1 (div.mp hm)

end SSA.LocalOutcomes
