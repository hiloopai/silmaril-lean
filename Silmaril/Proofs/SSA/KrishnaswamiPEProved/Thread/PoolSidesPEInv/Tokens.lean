module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEInv.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEInv.Table

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEInv.lean
   Revision 2d0080c609ab86c94ceec0991a2a93b69b488fdf. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V2d0080c6.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.Veacde6ef.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

section TokOk

variable {π : FinPerm 𝔸} {u : 𝔸} {PL PT : Finset 𝔸} {p q r : Part 𝔸 W Fml}

theorem proof_fmap_join_some_left {β : Type u} [NomCell 𝔸 β] {m₁ m₂ m : FMap 𝔸 β} (h : Join m₁ m₂ m)
    {a : 𝔸} {b : β} (e : m.val a = some b) :
    (∃ b₁, m₁.val a = some b₁ ∧ m₂.val a = none ∧ b₁ = b) ∨
      (∃ b₂, m₁.val a = none ∧ m₂.val a = some b₂ ∧ b₂ = b) ∨
      (∃ b₁ b₂, m₁.val a = some b₁ ∧ m₂.val a = some b₂ ∧ Cell.cjoin b₁ b₂ b) := by
  have hj : OJoin (m₁.val a) (m₂.val a) (m.val a) := FMap.join_iff.1 h a
  rw [e] at hj
  cases h1 : m₁.val a with
  | none =>
    rw [h1, OJoin.none_left_iff] at hj
    cases h2 : m₂.val a with
    | none => rw [h2] at hj; cases hj
    | some b₂ => rw [h2] at hj; exact Or.inr (Or.inl ⟨b₂, rfl, rfl, Option.some.inj hj.symm⟩)
  | some b₁ =>
    cases h2 : m₂.val a with
    | none =>
      rw [h1, h2, OJoin.none_right_iff] at hj
      exact Or.inl ⟨b₁, rfl, rfl, Option.some.inj hj.symm⟩
    | some b₂ =>
      rw [h1, h2, OJoin.some_iff] at hj
      exact Or.inr (Or.inr ⟨b₁, b₂, rfl, rfl, hj⟩)

theorem proof_fmap_join_of_left {β : Type u} [NomCell 𝔸 β] {m₁ m₂ m : FMap 𝔸 β} (h : Join m₁ m₂ m)
    {a : 𝔸} {b : β} (e : m₁.val a = some b) : ∃ b', m.val a = some b' := by
  have hj : OJoin (m₁.val a) (m₂.val a) (m.val a) := FMap.join_iff.1 h a
  rw [e] at hj
  cases h3 : m.val a with
  | none =>
    rw [h3] at hj
    cases h2 : m₂.val a with
    | none => rw [h2] at hj; cases hj
    | some _ => rw [h2] at hj; exact absurd hj (OJoin.not_some_some_none)
  | some b' => exact ⟨b', rfl⟩

theorem proof_excl_join_left {m₁ m₂ m : FMap 𝔸 (Excl Fml)} (h : Join m₁ m₂ m) {a : 𝔸} {b : Excl Fml}
    (e : m₁.val a = some b) : m.val a = some b := by
  have hj : OJoin (m₁.val a) (m₂.val a) (m.val a) := FMap.join_iff.1 h a
  rw [e] at hj
  cases h2 : m₂.val a with
  | none => rw [h2, OJoin.none_right_iff] at hj; exact hj
  | some b₂ =>
    rw [h2] at hj
    cases h3 : m.val a with
    | none => rw [h3] at hj; exact absurd hj OJoin.not_some_some_none
    | some b₃ => rw [h3, OJoin.some_iff] at hj; exact absurd hj Excl.not_cjoin

theorem PTokOk.proof_join (h₁ : PTokOk π u PL PT p) (h₂ : PTokOk π u PL PT q) (h : Join p q r) :
    PTokOk π u PL PT r := by
  obtain ⟨-, j1, j2, j3⟩ := part_join_iff.1 h
  refine ⟨fun a Q e ha => ?_, fun ℓ c e hℓ => ?_, fun a Q e ha => ?_⟩
  · rcases proof_fmap_join_some_left j1 e with ⟨b, e1, -, rfl⟩ | ⟨b, -, e2, rfl⟩ | ⟨b₁, b₂, -, -, hc⟩
    · exact h₁.hdl a b e1 ha
    · exact h₂.hdl a b e2 ha
    · exact absurd hc Excl.not_cjoin
  · rcases proof_fmap_join_some_left j2 e with ⟨b, e1, -, rfl⟩ | ⟨b, -, e2, rfl⟩ | ⟨b₁, b₂, e1, -, hc⟩
    · exact h₁.cell ℓ b e1 hℓ
    · exact h₂.cell ℓ b e2 hℓ
    · obtain ⟨-, hf, -⟩ := LCell.cjoin_iff.1 hc
      rw [hf]
      exact h₁.cell ℓ b₁ e1 hℓ
  · rcases proof_fmap_join_some_left j3 e with ⟨b, e1, -, rfl⟩ | ⟨b, -, e2, rfl⟩ | ⟨b₁, b₂, -, -, hc⟩
    · exact h₁.run a b e1 ha
    · exact h₂.run a b e2 ha
    · exact absurd hc Excl.not_cjoin

theorem ETokOk.proof_join (h₁ : ETokOk π PL PT p) (h₂ : ETokOk π PL PT q) (h : Join p q r) :
    ETokOk π PL PT r := by
  obtain ⟨-, j1, j2, j3⟩ := part_join_iff.1 h
  refine ⟨fun a Q e ha => ?_, fun ℓ c e hℓ => ?_, fun a Q e ha => ?_⟩
  · rcases proof_fmap_join_some_left j1 e with ⟨b, e1, -, rfl⟩ | ⟨b, -, e2, rfl⟩ | ⟨b₁, b₂, -, -, hc⟩
    · exact h₁.hdl a b e1 ha
    · exact h₂.hdl a b e2 ha
    · exact absurd hc Excl.not_cjoin
  · rcases proof_fmap_join_some_left j2 e with ⟨b, e1, -, rfl⟩ | ⟨b, -, e2, rfl⟩ | ⟨b₁, b₂, e1, -, hc⟩
    · exact h₁.cell ℓ b e1 hℓ
    · exact h₂.cell ℓ b e2 hℓ
    · obtain ⟨-, hf, -⟩ := LCell.cjoin_iff.1 hc
      rw [hf]
      exact h₁.cell ℓ b₁ e1 hℓ
  · rcases proof_fmap_join_some_left j3 e with ⟨b, e1, -, rfl⟩ | ⟨b, -, e2, rfl⟩ | ⟨b₁, b₂, -, -, hc⟩
    · exact h₁.run a b e1 ha
    · exact h₂.run a b e2 ha
    · exact absurd hc Excl.not_cjoin

theorem proof_cell_join_left {m₁ m₂ m : FMap 𝔸 (LCell Fml)} (h : Join m₁ m₂ m) {a : 𝔸} {b : LCell Fml}
    (e : m₁.val a = some b) : ∃ b', m.val a = some b' ∧ b'.fml = b.fml := by
  obtain ⟨b', e'⟩ := proof_fmap_join_of_left h e
  refine ⟨b', e', ?_⟩
  rcases proof_fmap_join_some_left h e' with ⟨b₁, e1, -, rfl⟩ | ⟨b₂, e1, -, -⟩ | ⟨b₁, b₂, e1, -, hc⟩
  · rw [e] at e1; exact (Option.some.inj e1).symm ▸ rfl
  · rw [e] at e1; cases e1
  · rw [e] at e1
    obtain rfl := Option.some.inj e1
    exact (LCell.cjoin_iff.1 hc).2.1

theorem PTokOk.proof_left (h : PTokOk π u PL PT r) (hj : Join p q r) : PTokOk π u PL PT p := by
  obtain ⟨-, j1, j2, j3⟩ := part_join_iff.1 hj
  refine ⟨fun a Q e ha => h.hdl a Q (proof_excl_join_left j1 e) ha, fun ℓ c e hℓ => ?_,
    fun a Q e ha => h.run a Q (proof_excl_join_left j3 e) ha⟩
  obtain ⟨b', e', hf⟩ := proof_cell_join_left j2 e
  rw [← hf]
  exact h.cell ℓ b' e' hℓ

theorem PTokOk.proof_right (h : PTokOk π u PL PT r) (hj : Join p q r) : PTokOk π u PL PT q :=
  h.proof_left (join_comm hj)

theorem ETokOk.proof_left (h : ETokOk π PL PT r) (hj : Join p q r) : ETokOk π PL PT p := by
  obtain ⟨-, j1, j2, j3⟩ := part_join_iff.1 hj
  refine ⟨fun a Q e ha => h.hdl a Q (proof_excl_join_left j1 e) ha, fun ℓ c e hℓ => ?_,
    fun a Q e ha => h.run a Q (proof_excl_join_left j3 e) ha⟩
  obtain ⟨b', e', hf⟩ := proof_cell_join_left j2 e
  rw [← hf]
  exact h.cell ℓ b' e' hℓ

theorem ETokOk.proof_right (h : ETokOk π PL PT r) (hj : Join p q r) : ETokOk π PL PT q :=
  h.proof_left (join_comm hj)

theorem PTokOk.proof_emp : PTokOk π u PL PT (emp : Part 𝔸 W Fml) :=
  ⟨fun _ _ e => by simp [part_emp] at e, fun _ _ e => by simp [part_emp] at e,
    fun _ _ e => by simp [part_emp] at e⟩

theorem ETokOk.proof_emp : ETokOk π PL PT (emp : Part 𝔸 W Fml) :=
  ⟨fun _ _ e => by simp [part_emp] at e, fun _ _ e => by simp [part_emp] at e,
    fun _ _ e => by simp [part_emp] at e⟩

theorem PTokOk.proof_mono
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml] {π : FinPerm 𝔸} {u : 𝔸} {PL : Finset 𝔸} {PT : Finset 𝔸} {p : Part 𝔸 W Fml}
    {PL' PT' : Finset 𝔸} (h : PTokOk π u PL PT p) (hL : PL ⊆ PL') (hT : PT ⊆ PT') :
    PTokOk π u PL' PT' p :=
  ⟨fun a Q e ha => h.hdl a Q e fun h' => ha (hT h'),
    fun ℓ c e hℓ => h.cell ℓ c e fun h' => hℓ (hL h'),
    fun a Q e ha => h.run a Q e fun h' => ha (hT h')⟩

theorem ETokOk.proof_mono
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml] {π : FinPerm 𝔸} {PL : Finset 𝔸} {PT : Finset 𝔸} {p : Part 𝔸 W Fml}
    {PL' PT' : Finset 𝔸} (h : ETokOk π PL PT p) (hL : PL' ⊆ PL) (hT : PT' ⊆ PT) :
    ETokOk π PL' PT' p :=
  ⟨fun a Q e ha => h.hdl a Q e (hT ha), fun ℓ c e hℓ => h.cell ℓ c e (hL hℓ),
    fun a Q e ha => h.run a Q e (hT ha)⟩

variable {u' : 𝔸}

omit [NomSepAlg 𝔸 W] in
theorem proof_fixed_val_of_fixed {β : Type u} [Nominal 𝔸 β] {m : FMap 𝔸 β} (hm : π • m = m)
    (hu' : u' ∉ supp (𝔸 := 𝔸) m) (hπ : π = FinPerm.swap u u') {a : 𝔸} {b : β}
    (e : m.val a = some b) : a ≠ u ∧ π • b = b := by
  have hfix : ∀ x ∈ supp (𝔸 := 𝔸) m, π x = x := by
    intro x hx
    have hx' : π x ∈ supp (𝔸 := 𝔸) m := by
      have : π x ∈ supp (𝔸 := 𝔸) (π • m) := mem_supp_smul.2 (by rwa [FinPerm.inv_apply_self])
      rwa [hm] at this
    by_cases h1 : x = u
    · subst h1
      rw [hπ, FinPerm.swap_apply_left] at hx'
      exact absurd hx' hu'
    · have h2 : x ≠ u' := fun e => hu' (e ▸ hx)
      rw [hπ]
      exact FinPerm.swap_apply_of_ne_of_ne h1 h2
  have ha : a ∈ supp (𝔸 := 𝔸) m := FMap.mem_supp.2 (Or.inl (FMap.mem_dom_of_eq_some e))
  refine ⟨fun hau => ?_, ?_⟩
  · subst hau
    have := hfix a ha
    rw [hπ, FinPerm.swap_apply_left] at this
    exact hu' (this ▸ ha)
  · have h1 := FMap.smul_val_of_some π e
    rw [hfix a ha, hm, e] at h1
    exact (Option.some.inj h1).symm

theorem proof_supp_tok_sub (p : Part 𝔸 W Fml) :
    supp (𝔸 := 𝔸) p.2.1 ⊆ supp p ∧ supp (𝔸 := 𝔸) p.2.2.1 ⊆ supp p ∧
      supp (𝔸 := 𝔸) p.2.2.2 ⊆ supp p := by
  obtain ⟨w, a, b, c⟩ := p
  simp only [supp_prod]
  refine ⟨?_, ?_, ?_⟩ <;> intro x hx <;> simp only [Finset.mem_union] <;> tauto

theorem PTokOk.proof_of_fixed (hp : π • p = p) (hu' : u' ∉ supp (𝔸 := 𝔸) p)
    (hπ : π = FinPerm.swap u u') : PTokOk π u PL PT p := by
  obtain ⟨s1, s2, s3⟩ := proof_supp_tok_sub p
  have h1 : π • p.2.1 = p.2.1 := congrArg (fun x : Part 𝔸 W Fml => x.2.1) hp
  have h2 : π • p.2.2.1 = p.2.2.1 := congrArg (fun x : Part 𝔸 W Fml => x.2.2.1) hp
  have h3 : π • p.2.2.2 = p.2.2.2 := congrArg (fun x : Part 𝔸 W Fml => x.2.2.2) hp
  refine ⟨fun a Q e _ => ?_, fun ℓ c e _ => ?_, fun a Q e _ => ?_⟩
  · obtain ⟨ha, hQ⟩ := proof_fixed_val_of_fixed h1 (fun h => hu' (s1 h)) hπ e
    exact ⟨ha, by rw [← Excl.smul_val, hQ]⟩
  · obtain ⟨ha, hc⟩ := proof_fixed_val_of_fixed h2 (fun h => hu' (s2 h)) hπ e
    exact ⟨ha, by rw [← LCell.smul_fml, hc]⟩
  · obtain ⟨ha, hQ⟩ := proof_fixed_val_of_fixed h3 (fun h => hu' (s3 h)) hπ e
    exact ⟨ha, by rw [← Excl.smul_val, hQ]⟩

theorem ETokOk.proof_of_fixed (hp : π • p = p) (hu' : u' ∉ supp (𝔸 := 𝔸) p)
    (hπ : π = FinPerm.swap u u') : ETokOk π PL PT p := by
  have h := PTokOk.proof_of_fixed (PL := ∅) (PT := ∅) hp hu' hπ
  exact ⟨fun a Q e _ => (h.hdl a Q e (Finset.notMem_empty a)).2,
    fun ℓ c e _ => (h.cell ℓ c e (Finset.notMem_empty ℓ)).2,
    fun a Q e _ => (h.run a Q e (Finset.notMem_empty a)).2⟩

end TokOk

theorem PEInv.proof_start
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {π : FinPerm 𝔸} {u u' : 𝔸} (hπ : π = FinPerm.swap u u') {T : Tbl 𝔸 W Fml}
    {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {o : Option Fml}
    {g : Part 𝔸 W Fml} (hp : π • p = p) (ht : π t = t) (ho : π • o = o)
    (hu'p : u' ∉ supp (𝔸 := 𝔸) p) (hu't : u' ≠ t) :
    PEInv π u u' ∅ ∅ (Cfg.one T t c p o) g := by
  refine ⟨Finset.notMem_empty u, Finset.notMem_empty u, Finset.notMem_empty u',
    Finset.notMem_empty u', fun s _ hs => ?_, fun s _ _ =>
    ⟨fun _ _ _ h => absurd h (Finset.notMem_empty _), fun _ _ _ h => absurd h (Finset.notMem_empty _),
      fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩⟩
  cases s with
  | thr a =>
    by_cases ha : a = t
    · subst ha
      show PTokOk π u ∅ ∅ (((FMap.single a (c, p)).val a).map Prod.snd |>.getD emp)
      rw [FMap.val_single_self]
      exact PTokOk.proof_of_fixed hp hu'p hπ
    · show PTokOk π u ∅ ∅ (((FMap.single t (c, p)).val a).map Prod.snd |>.getD emp)
      rw [FMap.val_single_of_ne ha]
      exact PTokOk.proof_emp
  | tok a =>
    show PTokOk π u ∅ ∅ (optTok W a ((tokOne t o).val a))
    by_cases ha : a = t
    · subst ha
      rw [tokOne_val_self]
      cases o with
      | none => exact PTokOk.proof_emp
      | some Q =>
        have hQ : π • Q = Q := Option.some.inj ho
        have hut : a ≠ u := by
          intro e
          subst e
          rw [hπ, FinPerm.swap_apply_left] at ht
          exact hu't ht
        refine ⟨fun b R e _ => ?_, fun b R e _ => ?_, fun b R e _ => ?_⟩
        · simp [runTok] at e
        · simp [runTok] at e
        · simp only [optTok_some, runTok] at e
          by_cases hb : b = a
          · subst hb
            rw [FMap.val_single_self] at e
            obtain rfl := Option.some.inj e
            exact ⟨hut, hQ⟩
          · rw [FMap.val_single_of_ne hb] at e
            cases e
    · rw [tokOne_val_of_ne ha]
      exact PTokOk.proof_emp
  | out a =>
    show PTokOk π u ∅ ∅ (((FMap.empty : FMap 𝔸 (X × Part 𝔸 W Fml)).val a).map Prod.snd |>.getD emp)
    exact PTokOk.proof_emp
  | rest => exact PTokOk.proof_emp
  | lock ℓ => exact absurd hs (Finset.notMem_empty ℓ)
  | ent a => exact absurd hs (Finset.notMem_empty a)
  | env => exact hs.elim

end SSA.V2d0080c6.SC.Pool
