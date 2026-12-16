module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyElim.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyInf.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

theorem proof_link_inf (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D I : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hFm : E.Marks F D) (hS : Start E D T t p o q) (hSp : StopOk sem Sp o)
    (hfit : Fits sem (Cfg.one T t c p o) (E.part q))
    (hl : M.TEqRev sem (fun _ => Set.univ) Sp I c c' p) (hID : I ⊆ D)
    (hi : (markSys M sem E F).Inf (D, Cfg.one T t c p o, q)) :
    (markSys M sem E F).Inf (D, Cfg.one T t c' p o, q) := by
  have hF := hl.unfold
  have hcD : Supports (↑D : Set 𝔸) c := hF.safe.supports.mono (Finset.coe_subset.2 hID)
  have hK₀ : Supports (↑D : Set 𝔸) (FMap.empty : KMap 𝔸) := FMap.supports_empty
  have hig : (gsys M sem E F).Inf (D, Cfg.one T t c p o, (none, FMap.empty, q)) :=
    (mark_le_gsys (M := M) (sem := sem) E F).inf (u := (D, Cfg.one T t c p o, q))
      (v := (D, Cfg.one T t c p o, (none, FMap.empty, q))) ⟨rfl, rfl, rfl, rfl⟩ hi
  have hG : GInv M sem E (D, Cfg.one T t c p o, (none, FMap.empty, q)) :=
    ⟨hS.env, ⟨hS.env.ghost, (hS.known hcD).pool, ghost_supports_iff.2 ⟨hK₀, hS.state⟩⟩,
      good_one_of_safeDRev hF.safe hID hSp hfit⟩
  have hSp' : StopOk sem Sp ((Cfg.one T t c p o : Cfg 𝔸 S W Fml X).tok.val t) := by
    rw [show (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).tok.val t = o from tokOne_val_self t o]
    exact hSp
  have hl' : M.TEqRev sem (fun _ => Set.univ)
      ((Cfg.one T t c p o : Cfg 𝔸 S W Fml X).stopPost sem t) I c c' p :=
    hl.weaken subset_rfl (fun _ _ _ => subset_rfl) (fun D₁ _ _ => hSp'.stopPost D₁)
  obtain ⟨D', K', hDD', hG', hi'⟩ :=
    push hW hM hE hI hsem hFm hG (FMap.val_single_self _ _) hl' hID hig
  have e : (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).setThr t c' p = Cfg.one T t c' p o := by
    simp [Cfg.one, Cfg.setThr, fmap_single_insert]
  rw [e] at hG' hi'
  exact gsys_inf_real hW hM hE hI hsem (b := none) ⟨D', K', hDD', hFm.mono hDD', hG', hi'⟩

end Pool

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

open Pool in
theorem TEqRev.proof_showsInfS (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : M.TEqRev sem (fun _ => Set.univ) Sp s c c' p) :
    ShowsInfS M sem Sp s c c' p := by
  refine ⟨fun E _ D q t T o hsD hS hSp hfit q' => ?_, fun E _ D q t T o hsD hS hSp hfit hi => ?_⟩
  · rintro ⟨D₁, σ₁, hr, hd⟩
    -- beside `E`, which may halt at `q'`, renamed
    let H : E.Q → Prop := fun q₁ => ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ q₁ = π • q'
    have hH : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ q₁, H q₁ → H (π • q₁) := by
      rintro π hπ _ ⟨ρ, hρ, rfl⟩
      exact ⟨π * ρ, fun a ha => by
        rw [FinPerm.mul_apply, hρ a ha, hπ a ha], (mul_smul π ρ q').symm⟩
    have hHq' : H q' := ⟨1, fun _ _ => rfl, (one_smul _ q').symm⟩
    obtain ⟨b, -, hr₀⟩ := halt_reach (H := H) hr hHq'
    have hd₀ : (sys M sem (E.halt H)).Div (D₁, σ₁, (q', true)) := halt_div true hd
    -- the steps are marked at the halted states
    let F' : (E.halt H).Q → Prop := fun x => x.2 = true ∧ H x.1
    have hFm : (E.halt H).Marks F' D :=
      ⟨fun π hπ x hx => ⟨hx.1, hH π hπ _ hx.2⟩,
        fun x _ _ _ _ _ hx hm => Bool.noConfusion (hx.1.symm.trans hm.1),
        fun x _ _ _ _ _ hx hm => Bool.noConfusion (hx.1.symm.trans hm.1)⟩
    have hqb : Supports (X := (E.halt H).Q) (↑D : Set 𝔸) (q, b) := fun π hπ =>
      Prod.ext (hS.state π hπ) rfl
    have hS' : Start (E.halt H) D T t p o (q, b) :=
      ⟨hS.env.halt hH, hS.id, hS.tbl, hS.part, hS.tok, hqb⟩
    have hstep : ∀ u u', F' u.2.2 → (sys M sem (E.halt H)).step u u' → F' u'.2.2 := by
      rintro _ _ hF hs
      cases hs with
      | mk _ _ _ => exact hF
    have hmove : ∀ (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.halt H).Q) (acc : Bool)
        (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.halt H).Q), F' u.2.2 →
        ¬ (sys M sem (E.halt H)).move u acc u' := by
      rintro _ acc _ hF hm
      cases hm with
      | mk _ hmE _ _ _ => exact Bool.noConfusion (hF.1.symm.trans hmE.1)
    have hinf : (markSys M sem (E.halt H) F').Inf (D₁, σ₁, (q', true)) :=
      Sys.Div.mark_inf (F := fun u => F' u.2.2) hstep ⟨rfl, hHq'⟩ hd₀
    have hinf₀ : (markSys M sem (E.halt H) F').Inf (D, Cfg.one T t c p o, (q, b)) :=
      Sys.Inf.of_reach (Sys.mark_reach_iff.2 hr₀) hinf
    have hinf' : (markSys M sem (E.halt H) F').Inf (D, Cfg.one T t c' p o, (q, b)) :=
      proof_link_inf hW hM hE hI hsem hFm hS' hSp hfit h hsD hinf₀
    rcases Sys.mark_inf_cases (S := sys M sem (E.halt H)) (F := fun u => F' u.2.2)
      (Up := fun _ _ => False)
      (fun u u' hF ht => ht.elim (hstep u u' hF) fun ⟨acc, hm⟩ => (hmove u acc u' hF hm).elim)
      (fun u acc u' hF hm => (hmove u acc u' hF hm).elim) (fun _ _ hf => hf.elim) hinf' with
      hi | ⟨w, hrw, hFw, hdw⟩
    · -- `E`, which may halt, marks no move
      obtain ⟨x₁, x₂, -, hm, -⟩ := hi.unfold
      cases hm with
      | mk _ hmE _ _ _ => exact Bool.noConfusion hmE.2.1
    · obtain ⟨D'', σ'', q₁, b₁⟩ := w
      obtain ⟨rfl, π, hπ, rfl⟩ : b₁ = true ∧ H q₁ := hFw
      obtain ⟨_, hr'', rfl⟩ := (halt_sim H).reach
        (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hrw
      exact DivAt.rename hE hsem
        (hS.known (h.unfold.safe'.supports.mono (Finset.coe_subset.2 hsD))) hπ
        ⟨D'', σ'', hr'', (halt_sim H).div (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hdw⟩
  · have hFm : E.Marks (fun _ => False) D :=
      ⟨fun _ _ _ hf => hf, fun _ _ _ _ _ _ hf _ => hf, fun _ _ _ _ _ _ hf _ => hf.elim⟩
    exact Sys.inf_of_mark_false
      (proof_link_inf hW hM hE hI hsem hFm hS hSp hfit h hsD (Sys.Inf.mark hi))

open Pool in
theorem TEqRev.proof_equivS (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {s : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hQ : Monotone Q)
    (hSp : Monotone Sp) (h : M.TEqRev sem Q Sp s c c' p) : EquivSRev M sem Sp s c c' p := by
  have hu : M.TEqRev sem (fun _ => Set.univ) Sp s c c' p :=
    h.weaken subset_rfl (fun _ _ _ _ _ => trivial) fun _ _ hD => hSp hD
  have hs : M.SafeDRev sem (fun _ => Set.univ) Sp s c p :=
    h.unfold.safe.conseq (fun _ _ _ => trivial) fun _ => subset_rfl
  have hs' : M.SafeDRev sem (fun _ => Set.univ) Sp s c' p :=
    h.unfold.safe'.conseq (fun _ _ _ => trivial) fun _ => subset_rfl
  exact ⟨⟨hs, hs', (h.showsFin hW hM hE hI hsem hQ hSp).shows (hu.proof_showsInfS hW hM hE hI hsem)⟩,
    ⟨hs', hs, (h.symm.showsFin hW hM hE hI hsem hQ hSp).shows
      (hu.symm.proof_showsInfS hW hM hE hI hsem)⟩⟩

end Machine

end SSA
