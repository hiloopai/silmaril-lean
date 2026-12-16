module

public import Silmaril.SSA.ClosedPoolSafety.Segments.Defs
import Silmaril.SSA.Krishnaswami.Thread.Pool.Thms

/-! Segment laws for the all-runs interpretation of nonblocking. -/

public section

universe u

namespace SSA.ClosedPoolSafety.Proofs

open Nom SepAlg Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem acts_of_reaches {A : S.Act → Prop} {t t' : Tree S.R X} {w w' : W}
    (ha : Machine.Acts A t) (hr : M.Reaches t w t' w') : Machine.Acts A t' := by
  induction hr with
  | refl => exact ha
  | step hs _ ih =>
    obtain ⟨_, κ, _, b, rfl, _, _, _, _, _, rfl⟩ := hs
    exact ih (ha.node.2 b)

private theorem obstruction_smul (hE : M.Equivariant) (π : FinPerm 𝔸) (a : S.Act) (w : W)
    (ha : obstruction M a w) : obstruction M (π • a) (π • w) := by
  rcases ha with hf | ⟨g, v, hj, hb⟩
  · exact .inl (hE.fault π a w hf)
  · exact .inr ⟨_, _, NomSepAlg.join_smul π hj, hE.block π a v hb⟩

theorem mustNb_names (hE : M.Equivariant) : M.SegNames (mustNb M) where
  smul π := by
    intro D c h hn hb
    have hh := hb.smul hE (obstruction_smul hE) π⁻¹
    rw [inv_smul_smul, inv_smul_smul] at hh
    exact hn hh
  forget _ _ hn := hn

private theorem noFault {D : Finset 𝔸} {c : Tree S.R X} {h : W}
    (hn : mustNb M X D c h) : ¬ M.Faults c h := by
  rintro ⟨_, _, _, _, hr, e, hf⟩
  exact hn ⟨_, _, _, _, hr, e, .inl hf⟩

/-- A framed step can be reproduced on the owned part. Any test of the
absence of a reachable bad node is therefore preserved. -/
theorem avoid_step (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {bad : S.Act → W → Prop} {B : Finset 𝔸} {c c' : Tree S.R X} {h g w w' : W}
    (hf : ¬ M.Faults c h) (hn : ¬ M.Halts bad c h) (hj : Join h g w) (hs : M.Step c w B c' w') :
    ∃ h', Join h' g w' ∧ ¬ M.Halts bad c' h' := by
  have hi := persInv_acts hW (X := X) (𝒜 := fun _ : S.Act => True) fun a _ => hP a
  have hh : Acts (fun _ : S.Act => True) c ∧ ¬ M.Faults c h := ⟨acts_true _, hf⟩
  obtain ⟨h', hj', _⟩ := hi.frame hh hj hs
  have hs' := hi.move hh hj hs hj' (join_emp h) (join_emp h')
    (by rw [NomSepAlg.supp_emp]; exact Finset.disjoint_empty_right _)
  exact ⟨h', hj', fun hb => hn (Halts.step hs' hb)⟩

theorem mustNb_step (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {D D' B : Finset 𝔸} {c c' : Tree S.R X} {h g w w' : W}
    (hn : mustNb M X D c h) (hj : Join h g w) (hs : M.Step c w B c' w') :
    ∃ h', Join h' g w' ∧ mustNb M X D' c' h' :=
  avoid_step hW hP (noFault hn) hn hj hs

private theorem frame (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {D : Finset 𝔸} {c : Tree S.R X} {h g w : W} (hn : mustNb M X D c h)
    (hj : Join h g w) : mustNb M X D c w := by
  rintro ⟨c', w', a, κ, hr, he, ho⟩
  induction hr generalizing h with
  | refl =>
    have ok : ¬ obstruction M a h := fun hh => hn ⟨_, _, a, κ, .refl _ _, he, hh⟩
    rcases ho with hf | ⟨f, v, hf, hb⟩
    · exact (hP a).safe (fun e => ok (.inl e)) hj hf
    · obtain ⟨gf, _, hv⟩ := join_assoc hj hf
      exact ok (.inr ⟨gf, v, hv, hb⟩)
  | step hs _ ih =>
    obtain ⟨h', hj', hn'⟩ := mustNb_step hW hP (D' := D) hn hj hs
    exact ih hn' hj' he ho

/-- A finite exit can be read as an end, renaming private names off the
current knowledge while fixing the support of the continuation. -/
private theorem exitEnd (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {D B s : Finset 𝔸} {c : Tree S.R X} {h h' : W} {x : X} (hs : Supports (↑D : Set 𝔸) c)
    (hn : mustNb M X D c h) (hex : M.Exits c h B x h') (hd : Disjoint B s) (hsub : s ⊆ D) :
    ∃ (π : FinPerm 𝔸) (D' : Finset 𝔸), (∀ a ∈ s, π a = a) ∧
      M.SegEnd D c h D' (π • x) (π • h') := by
  obtain ⟨_, _, _, hav, heq⟩ := hex.avoiding hE D
  obtain ⟨π, he, hfix, _⟩ := Res.exists_perm_of_mk_eq heq s hd (hav.disjoint.mono_right hsub)
  obtain ⟨D', k, hr, hj⟩ := hav.segEnd hW hP hs (noFault hn) (join_emp h)
  have ex : π • x = _ := congrArg Prod.fst he
  have ew : π • h' = k := (congrArg Prod.snd he).trans (join_func hj (join_emp k))
  exact ⟨π, D', hfix, by rwa [ex, ew]⟩

private theorem loop (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {f : X → Tree S.R (Y ⊕ X)} {I : Finset 𝔸 → X → W → Prop} {s : Finset 𝔸}
    (hf : FunSupports (↑s : Set 𝔸) f)
    (H : ∀ D x h, s ⊆ D → I D x h → Supports (↑D : Set 𝔸) (f x) ∧
      mustNb M (Y ⊕ X) D (f x) h ∧
      ∀ D' x' h', M.SegEnd D (f x) h D' (Sum.inr x') h' → I D' x' h')
    (D : Finset 𝔸) (x : X) (h : W) (hD : s ⊆ D) (hx : I D x h) :
    mustNb M Y D (Tree.dagger f x) h := by
  intro hb
  have hr := (hb.rounds hE (obstruction_smul hE) hf subset_rfl).mono Finset.subset_union_left
  suffices aux : ∀ {e w}, M.RHalts (obstruction M) f s e w →
      ∀ (π : FinPerm 𝔸), (∀ a ∈ s, π a = a) → ∀ D x, π • e = f x →
        s ⊆ D → I D x (π • w) → False from
    aux hr 1 (fun _ _ => rfl) D x (one_smul _ _) hD (by rwa [one_smul])
  intro e w r
  induction r with
  | here hb =>
    intro π _ D x he hD hx
    have hh := hb.smul hE (obstruction_smul hE) π
    rw [he] at hh
    exact (H D x _ hD hx).2.1 hh
  | @next e w w₁ B x' hex hB _ ih =>
    intro π hπ D x he hD hx
    obtain ⟨hs, hn, hi⟩ := H D x _ hD hx
    have hex' := hex.smul hE π
    rw [he] at hex'
    have hd : Disjoint (B.map π.toEmbedding) s := Finset.disjoint_left.2 fun a ha ha' => by
      obtain ⟨b, hb, heq⟩ := Finset.mem_map.1 ha
      have ee : b = a := π.toEmbedding.injective (heq.trans (hπ a ha').symm)
      exact Finset.disjoint_left.1 hB hb (ee ▸ ha')
    obtain ⟨ρ, D', hρ, he'⟩ := exitEnd hE hW hP hs hn hex' hd hD
    have hfix : ∀ a ∈ s, (ρ * π) a = a := fun a ha => by
      change ρ (π a) = a
      rw [hπ a ha, hρ a ha]
    refine ih (ρ * π) hfix D' ((ρ * π) • x') (hf _ hfix _) (hD.trans he'.subset) ?_
    rw [mul_smul, mul_smul]
    exact hi _ _ _ he'

theorem mustNb_laws (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) :
    M.SegLaws (mustNb M) where
  safe := noFault
  ret _ _ _ := not_halts_ret
  frame := frame hW hP
  bind := by
    intro Z Z' _ _ D c k h hs hk hn hc hb
    rcases hb.of_bind hE (obstruction_smul hE) hs D with hb | ⟨_, z, h', hex, hd, hb⟩
    · exact hn hb
    · obtain ⟨π, D', hπ, he⟩ := exitEnd hE hW hP hs hn hex hd subset_rfl
      have hh := hb.smul hE (obstruction_smul hE) π
      rw [hk π hπ] at hh
      exact hc D' _ _ he hh
  dagger := loop hE hW hP

theorem mustNb_op {a : S.Act} {h : W} (D : Finset 𝔸)
    (H : ∀ g w, Join h g w → ∃ O, M.step a w = some O ∧ O ≠ ∅) :
    mustNb M (S.R a) D (Tree.op a) h := by
  intro hb
  rcases halts_node_ret.1 hb with hf | ⟨g, w, hj, hb⟩
  · obtain ⟨_, he, _⟩ := H _ _ (join_emp h)
    rw [he] at hf
    cases hf
  · obtain ⟨_, he, hn⟩ := H g w hj
    exact hn (Option.some.inj (he.symm.trans hb))

end SSA.ClosedPoolSafety.Proofs
