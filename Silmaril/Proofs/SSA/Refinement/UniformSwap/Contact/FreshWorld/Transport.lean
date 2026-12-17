module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.FreshWorld.Defs

/-!
# Transport a single marked run between two fresh spellings

Independent work on **Neel Krishnaswami**, *ssa-v2*, concurrent refinement
§4.15 (O-env) at `8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact.FreshWorld

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {p : Part 𝔸 W Fml} {D : Finset 𝔸}

namespace Proofs

variable {x : A} (s : Test sem sd c τ x p) {i j k : 𝔸}
  (H : RunSquare M sem J J' sd c c' τ)

omit [Infinite 𝔸] in
theorem fixes (hi : i ∉ D) (hj : j ∉ D) : ∀ a ∈ D, FinPerm.swap i j a = a :=
  fun _ h => FinPerm.swap_apply_of_ne_of_ne (fun e => hi (e ▸ h)) (fun e => hj (e ▸ h))

omit [Infinite 𝔸] in
theorem keeps (hi : i ∈ D) (hj : j ∈ D) : D.map (FinPerm.swap i j).toEmbedding = D := by
  apply Finset.eq_of_subset_of_card_le _ (by simp)
  rintro a ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
  change FinPerm.swap i j b ∈ D
  by_cases bi : b = i
  · rwa [bi, FinPerm.swap_apply_left]
  by_cases bj : b = j
  · rwa [bj, FinPerm.swap_apply_right]
  rwa [FinPerm.swap_apply_of_ne_of_ne bi bj]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem fixed (hj : j ∉ s.names) : ∀ a ∈ s.fixed, FinPerm.swap s.atom j a = a :=
  fixes (fun h => (Finset.mem_sdiff.mp s.hidden).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    (fun h => hj (s.sub h))

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem owned (hj : j ∉ s.names) : FinPerm.swap s.atom j • p = p := by
  let _ := s.action
  exact smul_eq_of_fixes_supp (fixes (fun h => (Finset.mem_sdiff.mp s.hidden).2 (Finset.mem_union_right _ h))
    (fun h => hj (s.start.part h)))

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem reserve (j : 𝔸) : (insert j s.names).map (FinPerm.swap s.atom j).toEmbedding = insert j s.names :=
  keeps (Finset.mem_insert_of_mem (s.input (Finset.mem_sdiff.mp s.hidden).1)) (Finset.mem_insert_self _ _)

include H in
private theorem swapped (hj : j ∉ s.names) :
    let π := FinPerm.swap s.atom j
    π • Cfg.one (π • s.table) s.root (Tree.dagger c x) p s.token =
      Cfg.one s.table s.root (Tree.dagger c (π • x)) p s.token := by
  let π := FinPerm.swap s.atom j
  have h := fixed s hj
  have tok : π • s.token = s.token := smul_eq_of_fixes_supp fun a ha => h a (s.tok ha)
  have cfg : π • Cfg.one (π • s.table) s.root (Tree.dagger c x) p s.token =
      Cfg.one s.table s.root (Tree.dagger c (π • x)) p s.token := by
    rw [Cfg.smul_one, h _ s.id, H.hcs.dagger π (fun a m => h a (s.base m)), owned s hj, tok,
      show π • π • s.table = s.table from by simpa only [π, FinPerm.swap_inv] using inv_smul_smul π s.table]
  exact cfg

include H in
theorem moved_iff (hj : j ∉ s.names) :
    s.moved M j ↔ Infs M sem s.env (insert j s.names)
      (Cfg.one s.table s.root (Tree.dagger c (FinPerm.swap s.atom j • x)) p s.token) s.state := by
  let _ := s.action
  let π := FinPerm.swap s.atom j
  have h := fixed s hj
  have cfg := swapped s H hj
  have inv : π⁻¹ = π := FinPerm.swap_inv _ _
  constructor
  · intro yes
    have win := Infs.smul H.hE H.hsem s.named h yes
    rw [cfg, reserve] at win
    have eq : π • π • s.state = s.state := by simpa only [inv] using inv_smul_smul π s.state
    rwa [eq] at win
  intro yes
  rw [← cfg] at yes
  have win := Infs.smul H.hE H.hsem s.named h yes
  have cancel (v : Cfg 𝔸 S W Fml Y) : π • π • v = v := by simpa only [inv] using inv_smul_smul π v
  rwa [cancel, reserve] at win

include H in
/-- An infinite run may use both atoms later. Exchange them on
the *whole* run, keeping all initial data except the new input. -/
theorem change_probe (hj : j ∉ s.names) (hk : k ∉ s.names) (yes : s.moved M j) : s.moved M k := by
  let _ := s.action
  let ρ := FinPerm.swap j k
  have h := fixes hj hk
  have act : ρ • FinPerm.swap s.atom j • x = FinPerm.swap s.atom k • x := by
    rw [← mul_smul]
    apply smul_eq_of_eqOn_supp
    intro a ha
    change ρ (FinPerm.swap s.atom j a) = FinPerm.swap s.atom k a
    by_cases hit : a = s.atom
    · rw [hit, FinPerm.swap_apply_left, FinPerm.swap_apply_left, FinPerm.swap_apply_left]
    rw [FinPerm.swap_apply_of_ne_of_ne hit (show a ≠ j from fun e => hj (e ▸ s.input ha)),
      FinPerm.swap_apply_of_ne_of_ne hit (show a ≠ k from fun e => hk (e ▸ s.input ha)), h a (s.input ha)]
  have part : ρ • p = p := smul_eq_of_fixes_supp fun a m => h a (s.start.part m)
  have tok : ρ • s.token = s.token := smul_eq_of_fixes_supp fun a m => h a (s.sub (s.tok m))
  have names : (insert j s.names).map ρ.toEmbedding = insert k s.names := by
    rw [Finset.map_insert, FinPerm.map_eq_of_fixes h]
    exact congrArg (fun a => insert a s.names) (FinPerm.swap_apply_left j k)
  have win := Infs.smul H.hE H.hsem s.start.env h ((moved_iff s H hj).mp yes)
  apply (moved_iff s H hk).mpr
  rwa [names, Cfg.smul_one, s.start.tbl ρ h, h _ s.start.id, part, tok, s.start.state ρ h,
    H.hcs.dagger ρ (fun a m => h a (s.sub (s.base m))), act] at win

include H in
theorem data (hj : j ∉ s.names) : PrivateSwap sd τ x p s.atom j := by
  let _ := s.action
  obtain ⟨hit, out⟩ := Finset.mem_sdiff.mp s.hidden
  have base := s.base.trans s.sub
  have img := supp_subset (H.hτs.apply_of base (supports_iff_supp.mpr s.input))
  exact ⟨Finset.mem_sdiff.mpr ⟨hit, fun h => out
    (Finset.union_subset_union_left (Finset.union_subset_union_left s.base) h)⟩,
    fun h => hj (Finset.union_subset s.input (Finset.union_subset (Finset.union_subset base img) s.start.part) h)⟩

include H in
theorem moved_start (hj : j ∉ s.names) :
    letI := s.action
    let π := FinPerm.swap s.atom j
    Start s.env (insert j s.names) (π • s.table) s.root p s.token (π • s.state) ∧
      Fits sem (Cfg.one (π • s.table) s.root (Tree.dagger c x) p s.token) (s.env.part (π • s.state)) := by
  let _ := s.action
  let π := FinPerm.swap s.atom j
  have h := fixed s hj
  have tok : π • s.token = s.token := smul_eq_of_fixes_supp fun a ha => h a (s.tok ha)
  have st := s.start.mono (Finset.subset_insert j _)
  have tbl := supports_map_smul π st.tbl
  have state := supports_map_smul π st.state
  rw [reserve] at tbl state
  have fit := s.fit.smul H.hsem π
  rw [Cfg.smul_one, h _ s.id, owned s hj, tok, ← s.named.part π h] at fit
  exact ⟨⟨st.env, st.id, tbl, st.part, st.tok, state⟩, fits_one_iff.mp fit⟩

include H in
theorem endpoint_iff (hj : j ∉ s.names) (z : s.env.Q) :
    letI := s.action
    let π := FinPerm.swap s.atom j
    DivAt M sem s.env (insert j s.names) (Cfg.one (π • s.table) s.root (Tree.dagger c x) p s.token)
      (π • s.state) (π • z) ↔
    DivAt M sem s.env (insert j s.names) (Cfg.one s.table s.root (Tree.dagger c (π • x)) p s.token) s.state z := by
  let _ := s.action
  let π := FinPerm.swap s.atom j
  have h := fixed s hj
  have cfg := swapped s H hj
  have inv : π⁻¹ = π := FinPerm.swap_inv _ _
  have cancel (q : s.env.Q) : π • π • q = q := by simpa only [inv] using inv_smul_smul π q
  constructor
  · intro yes
    have win := DivAt.smul H.hE H.hsem s.named h yes
    rwa [cfg, reserve, cancel, cancel] at win
  intro yes
  rw [← cfg] at yes
  have win := DivAt.smul H.hE H.hsem s.named h yes
  have back (v : Cfg 𝔸 S W Fml Y) : π • π • v = v := by simpa only [inv] using inv_smul_smul π v
  rwa [back, reserve] at win

end Proofs
end SSA.Pool.UniformSwap.Contact.FreshWorld
