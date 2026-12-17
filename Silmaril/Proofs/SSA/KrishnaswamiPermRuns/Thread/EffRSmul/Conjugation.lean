module

public import Silmaril.SSA.KrishnaswamiPermRuns.Thread.EffRSmul.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRSmul.lean
   Revision 26b65f27bbb41acd9277548fd81c824699bcaaa2. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

namespace Proofs.EffRSmul

/-! ## Maps of observers -/

theorem EStep.map (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {Q Q' : Type u} {part : Q → Part 𝔸 W Fml} {part' : Q' → Part 𝔸 W Fml}
    (f : Q → Q') (hpart : ∀ q, part' (f q) = π • part q)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EStep M sem part u u') :
    EStep M sem part' (stMap π f u) (stMap π f u') := by
  cases h with
  | @mk D σ σ' q t B N z hF hs hd =>
    have hF' := hF.smul hsem π
    have hs' := hs.smul hE hsem π
    rw [← hpart] at hF' hs'
    have hd' : Disjoint (B.map π.toEmbedding) (D.map π.toEmbedding ∪ supp (π • z).1) := by
      rw [show (π • z).1 = π • z.1 from rfl, ← map_supp, ← Finset.map_union]
      exact (Finset.disjoint_map _).2 hd
    have h1 := EStep.mk (D := D.map π.toEmbedding) hF' hs' hd'
    show EStep M sem part' (D.map π.toEmbedding, π • σ, f q)
      ((D ∪ N ∪ supp z.1).map π.toEmbedding, π • σ', f q)
    rw [Finset.map_union, Finset.map_union, map_supp]
    exact h1

theorem EMove.map
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {Q Q' : Type u} {part : Q → Part 𝔸 W Fml} {part' : Q' → Part 𝔸 W Fml}
    {mv : Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Q → Prop}
    {mv' : Q' → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Q' → Prop}
    (f : Q → Q') (hpart : ∀ q, part' (f q) = π • part q)
    (hmv : ∀ q B N l q', mv q B N l q' →
      mv' (f q) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) (f q'))
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EMove (S := S) sem part mv u u') :
    EMove sem part' mv' (stMap π f u) (stMap π f u') := by
  cases h with
  | @mk D σ σ' q q' B N l z hF hm hmv' hfit hd =>
    have hF' := hF.smul hsem π
    have hmv'' := hmv'.smul hsem π
    have hfit' := hfit.smul hsem π
    rw [← hpart] at hF' hmv'' hfit'
    rw [← hpart] at hmv''
    have hd' : Disjoint (B.map π.toEmbedding) (D.map π.toEmbedding ∪ supp (π • z).1) := by
      rw [show (π • z).1 = π • z.1 from rfl, ← map_supp, ← Finset.map_union]
      exact (Finset.disjoint_map _).2 hd
    have h1 := EMove.mk (D := D.map π.toEmbedding) hF' (hmv _ _ _ _ _ hm) hmv'' hfit' hd'
    show EMove sem part' mv' (D.map π.toEmbedding, π • σ, f q)
      ((D ∪ N ∪ supp z.1).map π.toEmbedding, π • σ', f q')
    rw [Finset.map_union, Finset.map_union, map_supp]
    exact h1

theorem sys_map (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {E E' : Env 𝔸 W Fml X} (f : E.Q → E'.Q)
    (hpart : ∀ q, E'.part (f q) = π • E.part q)
    (hmv : ∀ q B N l acc q', E.move q B N l acc q' →
      E'.move (f q) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) acc (f q')) :
    Sys.Sim (sys M sem E) (sys M sem E') (fun u v => v = stMap π f u) where
  step u v u' hR hs := by
    subst hR
    exact ⟨_, EStep.map hE hsem π f hpart hs, rfl⟩
  move u v b u' hR hm := by
    subst hR
    exact ⟨b, _, EMove.map hsem π f hpart (fun q B N l q' h => hmv q B N l b q' h) hm, id, rfl⟩
  bot u v hR hb := by
    subst hR
    obtain ⟨t, p, ht⟩ := hb
    exact ⟨π t, π • p, (FMap.smul_val_of_some π ht).trans
      (congrArg (fun c => some (c, π • p)) (Tree.smul_bot π))⟩

/-! ## Support and conjugation -/

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem ConjQ.smul_val {π : FinPerm 𝔸} {Q : Type u} [MulAction (FinPerm 𝔸) Q] (τ : FinPerm 𝔸)
    (q : ConjQ π Q) : (τ • q).val = (π * τ * π⁻¹) • q.val := rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem ConjQ.supports_iff {π : FinPerm 𝔸} {Q : Type u} [MulAction (FinPerm 𝔸) Q] {s : Finset 𝔸}
    {q : ConjQ π Q} :
    Supports (↑s : Set 𝔸) q ↔ Supports (↑(s.map π.toEmbedding) : Set 𝔸) q.val := by
  constructor
  · intro h ρ hρ
    have h1 := h (π⁻¹ * ρ * π) fun a ha => by
      show π⁻¹ (ρ (π a)) = a
      rw [hρ (π a) (by
        rw [Finset.mem_coe, FinPerm.mem_map, FinPerm.inv_apply_self]
        exact Finset.mem_coe.1 ha), FinPerm.inv_apply_self]
    have h2 : (π * (π⁻¹ * ρ * π) * π⁻¹) • q.val = q.val := congrArg ConjQ.val h1
    rwa [show π * (π⁻¹ * ρ * π) * π⁻¹ = ρ by simp [mul_assoc]] at h2
  · intro h τ hτ
    have h1 : (π * τ * π⁻¹) • q.val = q.val := h _ fun a ha => by
      have ha' : π⁻¹ a ∈ s := FinPerm.mem_map.1 (Finset.mem_coe.1 ha)
      show π (τ (π⁻¹ a)) = a
      rw [hτ _ (Finset.mem_coe.2 ha'), FinPerm.apply_inv_self]
    show (⟨(π * τ * π⁻¹) • q.val⟩ : ConjQ π Q) = q
    rw [h1]

theorem MvLbl.given_smul (π : FinPerm 𝔸) (l : MvLbl 𝔸 W Fml X) :
    (π • l).given = l.given.map π.toEmbedding := by
  cases l with
  | quiet => rfl
  | node l => cases l <;> simp [MvLbl.given, Lbl.given, map_supp]
  | cont t x p o =>
    show {π t} ∪ (supp (π • x) ∪ (supp (π • p) ∪ supp (π • o))) = _
    simp [MvLbl.given, Finset.map_union, map_supp]

section Conj

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {π : FinPerm 𝔸} {G D D' : Finset 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem conj_fixes {τ : FinPerm 𝔸} (hτ : ∀ a ∈ G.map π⁻¹.toEmbedding, τ a = a) :
    ∀ a ∈ G, (π * τ * π⁻¹) a = a := fun a ha => by
  show π (τ (π⁻¹ a)) = a
  rw [hτ (π⁻¹ a) (by rw [FinPerm.mem_map, inv_inv, FinPerm.apply_inv_self]; exact ha),
    FinPerm.apply_inv_self]

theorem Env.Named.conj (hN : E.Named G) (π : FinPerm 𝔸) :
    (E.conj π).Named (G.map π⁻¹.toEmbedding) where
  part τ hτ q := by
    show π⁻¹ • E.part ((π * τ * π⁻¹) • q.val) = τ • π⁻¹ • E.part q.val
    rw [hN.part _ (conj_fixes hτ), ← mul_smul, ← mul_smul]
    congr 1
    simp [mul_assoc]
  move τ hτ q B N l acc q' h := by
    have h1 := hN.move _ (conj_fixes hτ) q.val _ _ _ acc q'.val h
    show E.move ((π * τ * π⁻¹) • q.val) ((B.map τ.toEmbedding).map π.toEmbedding)
      ((N.map τ.toEmbedding).map π.toEmbedding) (π • τ • l) acc ((π * τ * π⁻¹) • q'.val)
    have eB : ∀ B : Finset 𝔸, (B.map π.toEmbedding).map (π * τ * π⁻¹).toEmbedding =
        (B.map τ.toEmbedding).map π.toEmbedding := fun B => by
      rw [← map_mul_perm, ← map_mul_perm]
      congr 2
      simp [mul_assoc]
    have el : (π * τ * π⁻¹) • π • l = π • τ • l := by
      rw [← mul_smul, ← mul_smul]
      congr 1
      simp [mul_assoc]
    rwa [eB, eB, el] at h1
  known q B N l acc q' h := (Finset.map_subset_map).1 (hN.known _ _ _ _ _ _ h)
  made s q B N l acc q' hG hs h := by
    have hG' : G ⊆ s.map π.toEmbedding := fun a ha => by
      rw [FinPerm.mem_map]
      exact hG (by rw [FinPerm.mem_map, inv_inv, FinPerm.apply_inv_self]; exact ha)
    obtain ⟨h1, h2⟩ := hN.made (s.map π.toEmbedding) q.val _ _ _ acc q'.val hG'
      (ConjQ.supports_iff.1 hs) h
    have e : s.map π.toEmbedding ∪ B.map π.toEmbedding ∪ (π • l).given =
        (s ∪ B ∪ l.given).map π.toEmbedding := by
      rw [MvLbl.given_smul, Finset.map_union, Finset.map_union]
    rw [e] at h1 h2
    refine ⟨ConjQ.supports_iff.2 h1, ?_⟩
    have h3 := supports_map_smul π⁻¹ h2
    rwa [FinPerm.map_map_inv, inv_smul_smul] at h3
  fresh q B N l acc q' h := by
    have h1 := hN.fresh _ _ _ _ _ _ h
    rw [MvLbl.made_smul] at h1
    exact (Finset.map_subset_map).1 h1

theorem Start.conj {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q}
    (h : Start E D T t p o q) (π : FinPerm 𝔸) :
    Start (E.conj π) (D.map π⁻¹.toEmbedding) (π⁻¹ • T) (π⁻¹ t) (π⁻¹ • p) (π⁻¹ • o) ⟨q⟩ where
  env := Env.Named.conj h.env π
  id := by
    rw [FinPerm.mem_map, inv_inv, FinPerm.apply_inv_self]
    exact h.id
  tbl := supports_map_smul π⁻¹ h.tbl
  part := by
    rw [← map_supp]
    exact Finset.map_subset_map.2 h.part
  tok Q hQ := by
    cases o with
    | none => cases hQ
    | some Q₀ =>
      obtain rfl : π⁻¹ • Q₀ = Q := Option.some.inj hQ
      rw [← map_supp]
      exact Finset.map_subset_map.2 (h.tok Q₀ rfl)
  state := ConjQ.supports_iff.2 (by
    rw [FinPerm.map_inv_map]
    exact h.state)

theorem sys_conj (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (E : Env 𝔸 W Fml X) (π : FinPerm 𝔸) :
    Sys.Sim (sys M sem E) (sys M sem (E.conj π))
      (fun u v => v = stMap π⁻¹ (ConjQ.mk : E.Q → ConjQ π E.Q) u) :=
  sys_map hE hsem π⁻¹ (E' := E.conj π) ConjQ.mk (fun _ => rfl) fun q B N l acc q' h => by
    show E.move q ((B.map π⁻¹.toEmbedding).map π.toEmbedding)
      ((N.map π⁻¹.toEmbedding).map π.toEmbedding) (π • π⁻¹ • l) acc q'
    rwa [FinPerm.map_inv_map, FinPerm.map_inv_map, smul_inv_smul]

theorem sys_unconj (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (E : Env 𝔸 W Fml X) (π : FinPerm 𝔸) :
    Sys.Sim (sys M sem (E.conj π)) (sys M sem E)
      (fun u v => v = stMap π (ConjQ.val : ConjQ π E.Q → E.Q) u) :=
  sys_map hE hsem π (E := E.conj π) ConjQ.val (fun q => (smul_inv_smul π (E.part q.val)).symm)
    fun _ _ _ _ _ _ h => h

variable (hE : M.Equivariant)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))

include hE hsem

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem reach_conj {q q' : E.Q} (hr : (sys M sem E).Reach (D, σ, q) (D', σ', q')) :
    (sys M sem (E.conj π)).Reach (D.map π⁻¹.toEmbedding, π⁻¹ • σ, ⟨q⟩)
      (D'.map π⁻¹.toEmbedding, π⁻¹ • σ', ⟨q'⟩) := by
  obtain ⟨_, hr', rfl⟩ := (sys_conj hE hsem E π).reach
    (R := fun u v => v = stMap π⁻¹ (ConjQ.mk : E.Q → ConjQ π E.Q) u) rfl hr
  exact hr'

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem reach_unconj {q q' : (E.conj π).Q}
    (hr : (sys M sem (E.conj π)).Reach (D, σ, q) (D', σ', q')) :
    (sys M sem E).Reach (D.map π.toEmbedding, π • σ, q.val)
      (D'.map π.toEmbedding, π • σ', q'.val) := by
  obtain ⟨_, hr', rfl⟩ := (sys_unconj hE hsem E π).reach
    (R := fun u v => v = stMap π (ConjQ.val : ConjQ π E.Q → E.Q) u) rfl hr
  exact hr'

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem dead_conj {q : E.Q} (hd : (sys M sem E).Dead (D, σ, q)) :
    (sys M sem (E.conj π)).Dead (D.map π⁻¹.toEmbedding, π⁻¹ • σ, ⟨q⟩) := by
  refine (sys_unconj (M := M) hE hsem E π).dead
    (R := fun u v => v = stMap π (ConjQ.val : ConjQ π E.Q → E.Q) u)
    (u := (D.map π⁻¹.toEmbedding, π⁻¹ • σ, ⟨q⟩)) (v := (D, σ, q)) ?_ hd
  show (D, σ, q) = ((D.map π⁻¹.toEmbedding).map π.toEmbedding, π • π⁻¹ • σ, q)
  rw [FinPerm.map_inv_map, smul_inv_smul]

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem dead_unconj {q : (E.conj π).Q} (hd : (sys M sem (E.conj π)).Dead (D, σ, q)) :
    (sys M sem E).Dead (D.map π.toEmbedding, π • σ, q.val) := by
  refine (sys_conj (M := M) hE hsem E π).dead
    (R := fun u v => v = stMap π⁻¹ (ConjQ.mk : E.Q → ConjQ π E.Q) u)
    (u := (D.map π.toEmbedding, π • σ, q.val)) (v := (D, σ, q)) ?_ hd
  show (D, σ, q) = ((D.map π.toEmbedding).map π⁻¹.toEmbedding, π⁻¹ • π • σ, ⟨q.val⟩)
  rw [FinPerm.map_map_inv, inv_smul_smul]
  rfl

/-! ## Open observations in both directions -/

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem Ends.conj {q q' : E.Q} (h : Ends M sem E D σ q σ' q') :
    Ends M sem (E.conj π) (D.map π⁻¹.toEmbedding) (π⁻¹ • σ) ⟨q⟩ (π⁻¹ • σ') ⟨q'⟩ := by
  obtain ⟨he, D', hr⟩ := h
  refine ⟨?_, _, reach_conj hE hsem hr⟩
  rw [Cfg.smul_pool, FMap.smul_dom, he, Finset.map_empty]

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem Ends.unconj {q q' : (E.conj π).Q} (h : Ends M sem (E.conj π) D σ q σ' q') :
    Ends M sem E (D.map π.toEmbedding) (π • σ) q.val (π • σ') q'.val := by
  obtain ⟨he, D', hr⟩ := h
  refine ⟨?_, _, reach_unconj hE hsem hr⟩
  rw [Cfg.smul_pool, FMap.smul_dom, he, Finset.map_empty]

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem Covers.conj {q q' : E.Q} (h : Covers M sem E D σ q q') :
    Covers M sem (E.conj π) (D.map π⁻¹.toEmbedding) (π⁻¹ • σ) ⟨q⟩ ⟨q'⟩ := by
  obtain ⟨D', σ', hr⟩ := h
  exact ⟨_, _, reach_conj hE hsem hr⟩

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem Covers.unconj {q q' : (E.conj π).Q} (h : Covers M sem (E.conj π) D σ q q') :
    Covers M sem E (D.map π.toEmbedding) (π • σ) q.val q'.val := by
  obtain ⟨D', σ', hr⟩ := h
  exact ⟨_, _, reach_unconj hE hsem hr⟩

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem DivAt.conj {q q' : E.Q} (h : DivAt M sem E D σ q q') :
    DivAt M sem (E.conj π) (D.map π⁻¹.toEmbedding) (π⁻¹ • σ) ⟨q⟩ ⟨q'⟩ := by
  obtain ⟨D', σ', hr, hd⟩ := h
  exact ⟨_, _, reach_conj hE hsem hr, (sys_conj hE hsem E π).div
    (R := fun u v => v = stMap π⁻¹ (ConjQ.mk : E.Q → ConjQ π E.Q) u) rfl hd⟩

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem DivAt.unconj {q q' : (E.conj π).Q} (h : DivAt M sem (E.conj π) D σ q q') :
    DivAt M sem E (D.map π.toEmbedding) (π • σ) q.val q'.val := by
  obtain ⟨D', σ', hr, hd⟩ := h
  exact ⟨_, _, reach_unconj hE hsem hr, (sys_unconj hE hsem E π).div
    (R := fun u v => v = stMap π (ConjQ.val : ConjQ π E.Q → E.Q) u) rfl hd⟩

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem Infs.conj {q : E.Q} (h : Infs M sem E D σ q) :
    Infs M sem (E.conj π) (D.map π⁻¹.toEmbedding) (π⁻¹ • σ) ⟨q⟩ :=
  (sys_conj hE hsem E π).inf
    (R := fun u v => v = stMap π⁻¹ (ConjQ.mk : E.Q → ConjQ π E.Q) u) rfl h

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem Infs.unconj {q : (E.conj π).Q} (h : Infs M sem (E.conj π) D σ q) :
    Infs M sem E (D.map π.toEmbedding) (π • σ) q.val :=
  (sys_unconj hE hsem E π).inf
    (R := fun u v => v = stMap π (ConjQ.val : ConjQ π E.Q → E.Q) u) rfl h

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem StuckAt.conj {q q' : E.Q} (h : StuckAt M sem E D σ q q') :
    StuckAt M sem (E.conj π) (D.map π⁻¹.toEmbedding) (π⁻¹ • σ) ⟨q⟩ ⟨q'⟩ := by
  obtain ⟨D', σ', hr, hne, hd⟩ := h
  refine ⟨_, _, reach_conj hE hsem hr, ?_, dead_conj hE hsem hd⟩
  rw [Cfg.smul_pool, FMap.smul_dom]
  exact fun e => hne (Finset.map_eq_empty.1 e)

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem StuckAt.unconj {q q' : (E.conj π).Q} (h : StuckAt M sem (E.conj π) D σ q q') :
    StuckAt M sem E (D.map π.toEmbedding) (π • σ) q.val q'.val := by
  obtain ⟨D', σ', hr, hne, hd⟩ := h
  refine ⟨_, _, reach_unconj hE hsem hr, ?_, dead_unconj hE hsem hd⟩
  rw [Cfg.smul_pool, FMap.smul_dom]
  exact fun e => hne (Finset.map_eq_empty.1 e)

end Conj

end Proofs.EffRSmul

end SSA.Pool
