module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolUnion.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolIdle.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidInv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSoundAll.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Move.proof_pool_eq {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') : σ'.pool = σ.pool := by
  cases h <;> rfl

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_reach_pool_empty {E : SSA.Pool.Env 𝔸 W Fml X} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (sys M sem E).Reach u u') (h0 : u.2.1.pool.dom = ∅) : u'.2.1.pool.dom = ∅ := by
  induction hr with
  | refl => exact h0
  | tail _ ht ih =>
    rcases ht with hs | ⟨acc, hm⟩
    · cases hs with
      | @mk D σ σ' q t B N z hF hst hd =>
        have hmem : t ∈ σ.pool.dom := by
          cases hst with
          | _ ht => exact FMap.mem_dom_of_eq_some ht
        have ih' : σ.pool.dom = ∅ := ih
        rw [ih'] at hmem
        exact absurd hmem (Finset.notMem_empty _)
    · cases hm with
      | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
        show σ'.pool.dom = ∅
        rw [Move.proof_pool_eq hmv]
        exact ih

theorem proof_sound_of_pool_empty (hW : NomSepAlg.W1 𝔸 W) {E : SSA.Pool.Env 𝔸 W Fml X}
    [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    (hK : Known E D σ q) (hfit : Fits sem σ (E.part q)) (h0 : σ.pool.dom = ∅) :
    Sound M sem E (D, σ, q) :=
  Sound.of_known hW hK hfit fun u' hr => by
    rintro ⟨t, c, p, ht, -⟩
    have hmem := FMap.mem_dom_of_eq_some ht
    rw [proof_reach_pool_empty hr h0] at hmem
    exact absurd hmem (Finset.notMem_empty _)

theorem Known.proof_split_rest (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    {q : E.Q} (hK : Known E D σ q) (hfit : Fits sem σ (E.part q)) {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) :
    ∃ g₂, JRel sem E (D, σ, q) (D, (σ.dropThr t).dropTok t,
          (Cfg.one Tbl.nil t c p (σ.tok.val t), g₂, q)) ∧
      Known (E.beside M sem fun _ => False) D ((σ.dropThr t).dropTok t)
        (Cfg.one Tbl.nil t c p (σ.tok.val t), g₂, q) ∧
      Fits sem ((σ.dropThr t).dropTok t) g₂ := by
  obtain ⟨z, hF⟩ := hfit
  have hto : t ∉ σ.out.dom := fun hm =>
    Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some ht) hm
  have hsp := Split.start_right ht hto
  obtain ⟨g₂, hside⟩ := hsp.side_exists hF.prod
  obtain ⟨htD, hc, hp⟩ := Cfg.supports_thr hK.pool ht
  have hσ₁ : Supports (↑D : Set 𝔸) ((σ.dropThr t).dropTok t) :=
    Cfg.supports_dropTok (Cfg.supports_dropThr hK.pool (Finset.mem_coe.2 htD))
      (Finset.mem_coe.2 htD)
  have hσ₂ : Supports (↑D : Set 𝔸) (Cfg.one (S := S) (X := X) Tbl.nil t c p (σ.tok.val t)) :=
    (Start.known (E := E) ⟨hK.env, htD, Tbl.supports_nil, hp,
      fun Q hQ => (Cfg.supports_tok hK.pool hQ).2, hK.state⟩ hc).pool
  have hg₂ : Supports (↑D : Set 𝔸) g₂ := Cfg.supports_prod hσ₂
    (supports_iff_supp.2 (hK.env.supp_part (Finset.Subset.refl _) hK.state)) hside
  exact ⟨g₂, JRel.mk hsp hside ⟨z, hF⟩ (Finset.Subset.refl _) (Cfg.ids_subset hσ₂),
    ⟨hK.env.beside hW hM hE hI hsem fun _ _ _ h => h, hσ₁,
      supports_pair hσ₂ (supports_pair hg₂ hK.state)⟩,
    ⟨z, hsp.fitsAt_left hside hF⟩⟩

/-- (union), by induction on the number of threads, over all environments. -/
private theorem sound_all_aux (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (n : ℕ) : ∀ (E : SSA.Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸)
      (σ : Cfg 𝔸 S W Fml X) (q : E.Q), σ.pool.dom.card = n → Known E D σ q →
      Fits sem σ (E.part q) →
      (∀ t c p, σ.pool.val t = some (c, p) →
        ∃ (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D₀ : Finset 𝔸), D₀ ⊆ D ∧
          StopOk sem Sp (σ.tok.val t) ∧ ValidRuns M sem (fun _ => Set.univ) Sp D₀ c p) →
      Sound M sem E (D, σ, q) := by
  induction n with
  | zero =>
    intro E _ D σ q hn hK hfit _
    exact proof_sound_of_pool_empty hW hK hfit (Finset.card_eq_zero.1 hn)
  | succ n ih =>
    intro E _ D σ q hn hK hfit hv
    obtain ⟨t, htm⟩ : σ.pool.dom.Nonempty := Finset.card_pos.1 (by rw [hn]; exact Nat.succ_pos n)
    obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.1 htm
    -- the thread `t` beside `E` with the others
    obtain ⟨g₁, hJA, hSA, hFA⟩ := hK.split_at hW hM hE hI hsem hfit ht
    obtain ⟨Sp, D₀, hD₀, hSp, hval⟩ := hv t c p ht
    have hA : Sound M sem (E.beside M sem fun _ => False)
        (D, Cfg.one σ.toTbl t c p (σ.tok.val t),
          (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q)) :=
      (hval.valid hW hD₀ hSA hSp hFA).sound
    -- the others beside `E` with the thread `t`
    obtain ⟨g₂, hJB, hKB, hFB⟩ := Known.proof_split_rest hW hM hE hI hsem hK hfit ht
    have hto : t ∉ σ.out.dom := by
      obtain ⟨z, hF⟩ := hfit
      exact fun hm => Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some ht) hm
    have hcard : ((σ.dropThr t).dropTok t).pool.dom.card = n := by
      show (σ.pool.erase t).dom.card = n
      rw [FMap.dom_erase, Finset.card_erase_of_mem htm, hn]
      rfl
    have hB : Sound M sem (E.beside M sem fun _ => False)
        (D, (σ.dropThr t).dropTok t, (Cfg.one Tbl.nil t c p (σ.tok.val t), g₂, q)) := by
      refine ih (E.beside M sem fun _ => False) D _ _ hcard hKB hFB fun s c' p' hs => ?_
      have hs' : (σ.pool.erase t).val s = some (c', p') := hs
      have hst : s ≠ t := by
        rintro rfl
        rw [FMap.val_erase_self] at hs'
        cases hs'
      rw [FMap.val_erase_of_ne _ hst] at hs'
      obtain ⟨Sp', D₀', hD₀', hSp', hval'⟩ := hv s c' p' hs'
      refine ⟨Sp', D₀', hD₀', ?_, hval'⟩
      show StopOk sem Sp' ((σ.tok.erase t).val s)
      rw [FMap.val_erase_of_ne _ hst]
      exact hSp'
    -- each thread and each result is on the left in one of the two
    have hdisj : Disjoint
        ((((σ.dropThr t).dropTok t).withTbl Tbl.nil).pool.dom ∪
          (((σ.dropThr t).dropTok t).withTbl Tbl.nil).out.dom)
        ((Cfg.one (S := S) (X := X) Tbl.nil t c p (σ.tok.val t)).pool.dom ∪
          (Cfg.one (S := S) (X := X) Tbl.nil t c p (σ.tok.val t)).out.dom) := by
      refine Finset.disjoint_left.2 fun x hx hx' => ?_
      have ex : x = t := by
        rcases Finset.mem_union.1 hx' with h | h
        · exact Finset.mem_singleton.1 (show x ∈ ({t} : Finset 𝔸) from h)
        · exact absurd (show x ∈ (∅ : Finset 𝔸) from h) (Finset.notMem_empty x)
      subst ex
      rcases Finset.mem_union.1 hx with h | h
      · exact Finset.notMem_erase x σ.pool.dom (show x ∈ σ.pool.dom.erase x from h)
      · exact hto (show x ∈ σ.out.dom from h)
    exact (Both.mk (PA := Ok M sem (E.beside M sem fun _ => False))
      (PB := Ok M sem (E.beside M sem fun _ => False)) hJA hJB hA hB hdisj).sound hW
      (fun _ h => h) (fun _ h => h)

theorem proof_sound_all (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    {q : E.Q} (hK : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (hv : ∀ t c p, σ.pool.val t = some (c, p) →
      ∃ (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D₀ : Finset 𝔸), D₀ ⊆ D ∧
        StopOk sem Sp (σ.tok.val t) ∧ ValidRuns M sem (fun _ => Set.univ) Sp D₀ c p) :
    Sound M sem E (D, σ, q) :=
  sound_all_aux hW hM hE hI hsem _ E D σ q rfl hK hfit hv

end SC.Pool

end SSA
