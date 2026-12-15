module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong2.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong2.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Sys

variable {St : Type*}

namespace Agree

variable {U V : Sys St} {Tk : St → Prop}

theorem proof_reach (h : Agree U V Tk) {u u' : St} (hr : U.Reach u u') :
    V.Reach u u' ∨ ∃ w, U.Reach u w ∧ V.Reach u w ∧ Tk w ∧ U.Reach w u' := by
  induction hr with
  | refl => exact Or.inl (Reach.refl u)
  | @tail u₁ u₂ h₁ ht ih =>
    rcases ih with hv | ⟨w, h1, h2, h3, h4⟩
    · rcases ht with hs | ⟨b, hm⟩
      · rcases h.step _ _ hs with hs' | hk
        · exact Or.inl (hv.trans (Reach.step hs'))
        · exact Or.inr ⟨u₁, h₁, hv, hk, Reach.step hs⟩
      · rcases h.move _ _ _ hm with hm' | hk
        · exact Or.inl (hv.trans (Reach.move hm'))
        · exact Or.inr ⟨u₁, h₁, hv, hk, Reach.move hm⟩
    · exact Or.inr ⟨w, h1, h2, h3, h4.tail ht⟩

theorem proof_sreach (h : Agree U V Tk) {u u' : St} (hr : U.SReach u u') :
    V.SReach u u' ∨ ∃ w, U.SReach u w ∧ V.SReach u w ∧ Tk w ∧ U.SReach w u' := by
  induction hr with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail u₁ u₂ h₁ hs ih =>
    rcases ih with hv | ⟨w, h1, h2, h3, h4⟩
    · rcases h.step _ _ hs with hs' | hk
      · exact Or.inl (hv.tail hs')
      · exact Or.inr ⟨u₁, h₁, hv, hk, Relation.ReflTransGen.single hs⟩
    · exact Or.inr ⟨w, h1, h2, h3, h4.tail hs⟩

theorem proof_inf (h : Agree U V Tk) {u : St} (hi : U.Inf u) :
    V.Inf u ∨ ∃ w, U.Reach u w ∧ V.Reach u w ∧ Tk w ∧ U.Inf w := by
  by_cases hex : ∃ w, U.Reach u w ∧ V.Reach u w ∧ Tk w ∧ U.Inf w
  · exact Or.inr hex
  · refine Or.inl ⟨fun x => U.Reach u x ∧ V.Reach u x ∧ U.Inf x,
      ⟨Reach.refl u, Reach.refl u, hi⟩, ?_⟩
    rintro x ⟨hux, hvx, hix⟩
    obtain ⟨x₁, x₂, hr, hm, hi₂⟩ := hix.unfold
    have hi₁ : U.Inf x₁ := Inf.of_move hm hi₂
    rcases h.proof_reach hr with hv | ⟨w, h1, h2, h3, h4⟩
    · rcases h.move _ _ _ hm with hm' | hk
      · exact ⟨x₁, x₂, hv, hm', hux.trans (hr.trans (Reach.move hm)),
          hvx.trans (hv.trans (Reach.move hm')), hi₂⟩
      · exact (hex ⟨x₁, hux.trans hr, hvx.trans hv, hk, hi₁⟩).elim
    · exact (hex ⟨w, hux.trans h1, hvx.trans h2, h3, Inf.of_reach h4 hi₁⟩).elim

theorem proof_div (h : Agree U V Tk) {u : St} (hd : U.Div u) :
    V.Div u ∨ ∃ w, U.SReach u w ∧ V.SReach u w ∧ Tk w ∧ U.Div w := by
  by_cases hex : ∃ w, U.SReach u w ∧ V.SReach u w ∧ Tk w ∧ U.Div w
  · exact Or.inr hex
  · refine Or.inl ⟨fun x => U.SReach u x ∧ V.SReach u x ∧ U.Div x,
      ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, hd⟩, ?_⟩
    rintro x ⟨hux, hvx, hdx⟩
    rcases hdx.unfold with hb | ⟨x', hs, hd'⟩
    · exact Or.inl (h.bot x hb)
    · rcases h.step _ _ hs with hs' | hk
      · exact Or.inr ⟨x', hs', hux.tail hs, hvx.tail hs', hd'⟩
      · exact (hex ⟨x, hux, hvx, hk, hdx⟩).elim

end Agree

end Sys

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W}

section Gate

variable {E₀ : Env 𝔸 W Fml (Y ⊕ A)}

theorem Env.Named.proof_gate [MulAction (FinPerm 𝔸) E₀.Q] {G : Finset 𝔸} {ok : E₀.Q → Prop}
    (hN : E₀.Named G) (hok : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, ok q → ok (π • q)) :
    (E₀.gate ok).Named G where
  part π hπ x := hN.part π hπ x.1
  move π hπ x B N l acc x' hm := by
    obtain ⟨h1, h2, h3⟩ := hm
    refine ⟨hN.move π hπ _ _ _ _ _ _ h1, h2, fun s a r o e => ?_⟩
    cases l with
    | cont s₀ z₀ r₀ o₀ =>
      cases z₀ with
      | inl y =>
        rw [MvLbl.smul_cont, Sum.smul_inl] at e
        cases e
      | inr a₀ =>
        rcases h3 s₀ a₀ r₀ o₀ rfl with h | h
        · exact Or.inl h
        · exact Or.inr (hok π hπ _ h)
    | _ => cases e
  known x B N l acc x' hm := hN.known _ _ _ _ _ _ hm.1
  made s x B N l acc x' hGs hx hm := by
    obtain ⟨h1, h2⟩ := hN.made s x.1 B N l acc x'.1 hGs
      (fun π hπ => congrArg Prod.fst (hx π hπ)) hm.1
    refine ⟨fun π hπ => Prod.ext (h1 π hπ) ?_, h2⟩
    exact rfl
  fresh x B N l acc x' hm := hN.fresh _ _ _ _ _ _ hm.1

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_gate_sim (ok : E₀.Q → Prop) :
    Sys.Sim (sys M sem (E₀.gate ok)) (sys M sem E₀) (fun v u => u = (v.1, v.2.1, v.2.2.1)) where
  step := by
    rintro v _ v' rfl hs
    cases hs with
    | @mk D σ σ' q s B N z hF hs hd => exact ⟨_, EStep.mk hF hs hd, rfl⟩
  move := by
    rintro v _ acc v' rfl hm
    cases hm with
    | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
      exact ⟨acc, _, EMove.mk hF hmE.1 hmv hfit hd, id, rfl⟩
  bot := by
    rintro v _ rfl hb
    exact hb

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_gate_open (ok : E₀.Q → Prop) :
    Sys.Sim (sys M sem E₀) (sys M sem (E₀.gate ok))
      (fun u v => v = (u.1, u.2.1, (u.2.2, true))) where
  step := by
    rintro u _ u' rfl hs
    cases hs with
    | @mk D σ σ' q s B N z hF hs hd =>
      exact ⟨_, EStep.mk (part := (E₀.gate ok).part) (q := (q, true)) hF hs hd, rfl⟩
  move := by
    rintro u _ acc u' rfl hm
    cases hm with
    | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
      exact ⟨acc, _, EMove.mk (part := (E₀.gate ok).part) (q := (q, true)) (q' := (q', true)) hF
        ⟨hmE, rfl, fun _ _ _ _ _ => Or.inl rfl⟩ hmv hfit hd, id, rfl⟩
  bot := by
    rintro u _ rfl hb
    exact hb

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_gate_of_inv (ok : E₀.Q → Prop)
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × E₀.Q → Prop}
    (hstep : ∀ u u', I u → (sys M sem E₀).step u u' → I u')
    (hmove : ∀ u acc u', I u → (sys M sem E₀).move u acc u' → I u')
    (hout : ∀ u, I u → ∀ s a r, u.2.1.out.val s ≠ some (Sum.inr a, r)) :
    Sys.Sim (sys M sem E₀) (sys M sem (E₀.gate ok))
      (fun u v => I u ∧ ∃ b, v = (u.1, u.2.1, (u.2.2, b))) where
  step := by
    rintro u _ u' ⟨hI, b, rfl⟩ hs
    have hI' := hstep u u' hI hs
    cases hs with
    | @mk D σ σ' q s B N z hF hs hd =>
      exact ⟨_, EStep.mk (part := (E₀.gate ok).part) (q := (q, b)) hF hs hd, hI', b, rfl⟩
  move := by
    rintro u _ acc u' ⟨hI, b, rfl⟩ hm
    have hI' := hmove u acc u' hI hm
    have ho := hout u hI
    cases hm with
    | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
      refine ⟨acc, _, EMove.mk (part := (E₀.gate ok).part) (q := (q, b)) (q' := (q', b || acc)) hF
        ⟨hmE, rfl, fun s a r o e => ?_⟩ hmv hfit hd, id, hI', b || acc, rfl⟩
      subst e
      cases hmv with
      | cont ho' _ _ => exact absurd ho' (ho s a r)
  bot := by
    rintro u _ ⟨-, b, rfl⟩ hb
    exact hb

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_gate_move_flag {ok : E₀.Q → Prop} {acc : Bool}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (E₀.gate ok).Q}
    (h : (sys M sem (E₀.gate ok)).move u acc u') : u'.2.2.2 = (u.2.2.2 || acc) := by
  have h' : EMove sem (E₀.gate ok).part (fun q B N l q' => (E₀.gate ok).move q B N l acc q')
      u u' := h
  cases h' with
  | mk _ hm _ _ _ => exact hm.2.1

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_gate_step_flag {ok : E₀.Q → Prop}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (E₀.gate ok).Q}
    (h : (sys M sem (E₀.gate ok)).step u u') : u'.2.2.2 = u.2.2.2 := by
  have h' : EStep M sem (E₀.gate ok).part u u' := h
  cases h' with
  | mk _ _ _ => rfl

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_gate_marked {ok : E₀.Q → Prop}
    {u w : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (E₀.gate ok).Q}
    (h : (sys M sem (E₀.gate ok)).Reach u w) (hu : u.2.2.2 = false) (hw : w.2.2.2 = true) :
    ∃ v₁ v₂, (sys M sem E₀).Reach (u.1, u.2.1, u.2.2.1) v₁ ∧ (sys M sem E₀).move v₁ true v₂ ∧
      (sys M sem E₀).Reach v₂ (w.1, w.2.1, w.2.2.1) := by
  induction h with
  | refl =>
    rw [hu] at hw
    cases hw
  | @tail w₁ w₂ h₁ ht ih =>
    by_cases hw₁ : w₁.2.2.2 = true
    · obtain ⟨v₁, v₂, ha, hb, hc⟩ := ih hw₁
      obtain ⟨_, hr, rfl⟩ := (proof_gate_sim (M := M) (sem := sem) ok).reach
        (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl (Relation.ReflTransGen.single ht)
      exact ⟨v₁, v₂, ha, hb, hc.trans hr⟩
    · rcases ht with hs | ⟨acc, hm⟩
      · rw [proof_gate_step_flag hs] at hw
        exact (hw₁ hw).elim
      · have hacc : acc = true := by
          have e := proof_gate_move_flag hm
          rw [hw, Bool.eq_false_iff.2 hw₁, Bool.false_or] at e
          exact e.symm
        subst hacc
        obtain ⟨_, hr, rfl⟩ := (proof_gate_sim (M := M) (sem := sem) ok).reach
          (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl h₁
        obtain ⟨b', _, hmv, hb', rfl⟩ := (proof_gate_sim (M := M) (sem := sem) ok).move w₁ _ true w₂
          rfl hm
        rw [hb' rfl] at hmv
        exact ⟨_, _, hr, hmv, Sys.Reach.refl _⟩

end Gate

end Pool

end SSA
