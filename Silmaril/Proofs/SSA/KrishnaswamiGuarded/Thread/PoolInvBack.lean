module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolUnion.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolInvBack.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

theorem proof_split_tr (hW : NomSepAlg.W1 𝔸 W) {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (hJ : JRel sem E u v) (hD : u.1 = v.1) (hnf : ¬ LFault M sem u.1 u.2.1)
    (hsup : ∀ t c p, u.2.1.pool.val t = some (c, p) → Supports (↑u.1 : Set 𝔸) c)
    (ht : (sys M sem E).tr u u') :
    ∃ v', (W3 M sem E).joined.tr v v' ∧ JRel sem E u' v' ∧ u'.1 = v'.1 := by
  cases hJ with
  | @mk D D₁ σ σ₁ σ₂ g₁ q hsp hside hfit hsub hids =>
    obtain rfl : D = D₁ := hD
    rcases ht with hs | ⟨acc, hm⟩
    · cases hs with
      | @mk _ _ σ' _ s B N z hF hst hd =>
        obtain ⟨σ₁', σ₂', g₁', hv, hJ', -, -⟩ := split_step hW hsp hside hids hF hst hd
          fun c p hs₂ => ⟨fun k v κ e => by
            subst e
            exact not_thrFault_step (o := σ.tok.val s) fun hf =>
              hnf ⟨s, _, p, hsp.pool.right hs₂, hf⟩,
            hsup s c p (hsp.pool.right hs₂)⟩
        exact ⟨_, Or.inl hv, hJ', rfl⟩
    · cases hm with
      | @mk _ _ σ' _ q' B N l z hF hmE hmv hfit' hd =>
        obtain ⟨σ₁', σ₂', g₁', hv, hJ', -⟩ := split_move hsp hside hids hF hmE hmv hfit' hd
        exact ⟨_, Or.inr ⟨acc, hv⟩, hJ', rfl⟩

variable [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {t : 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem proof_sound_of_covers (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (ht : σ.pool.val t = some (c, p)) (hK : Known E D σ q) (hF : Fits sem σ (E.part q))
    (hnf : ∀ x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q,
      Start (E.beside M sem fun _ => False) D σ.toTbl t p (σ.tok.val t) x →
      Fits sem (Cfg.one σ.toTbl t c p (σ.tok.val t)) x.2.1 → ∀ D' σ' x',
      (sys M sem (E.beside M sem fun _ => False)).Reach
        (D, Cfg.one σ.toTbl t c p (σ.tok.val t), x) (D', σ', x') → ¬ LFault M sem D' σ')
    (hcov : ∀ x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q,
      Start (E.beside M sem fun _ => False) D σ.toTbl t p (σ.tok.val t) x →
      Fits sem (Cfg.one σ.toTbl t c p (σ.tok.val t)) x.2.1 → ∀ x',
      Covers M sem (E.beside M sem fun _ => False) D (Cfg.one σ.toTbl t c p (σ.tok.val t)) x x' →
      Covers M sem (E.beside M sem fun _ => False) D (Cfg.one σ.toTbl t c' p (σ.tok.val t)) x x')
    (hG' : Sound M sem E (D, σ.setThr t c' p, q)) : Sound M sem E (D, σ, q) := by
  obtain ⟨g₁, hJ, hSt, hfit₁⟩ := hK.split_at hW hM hE hI hsem hF ht
  have hJ₂ : JRel sem E (D, σ.setThr t c' p, q) (D, Cfg.one σ.toTbl t c' p (σ.tok.val t),
      (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q)) := by
    obtain ⟨-, -, -, hrest⟩ := replace_start ht hF
    cases hJ with
    | mk hsp hside hfit hsub hids => exact JRel.mk (hrest c').1 hside (hrest c').2 hsub hids
  -- a state read apart has no fault
  have nf : ∀ (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q)
      (v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)),
      (sys M sem E).Reach (D, σ, q) u' →
      (W3 M sem E).joined.Reach (D, Cfg.one σ.toTbl t c p (σ.tok.val t),
        (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q)) v' →
      JRel sem E u' v' → u'.1 = v'.1 → ¬ LFault M sem u'.1 u'.2.1 := by
    rintro u' v' hr hv hJ' hD' ⟨s', cs, ps, hs', hf⟩
    have hsup' : Supports (↑u'.1 : Set 𝔸) cs :=
      (Cfg.supports_thr (Known.reach hW hr hK).pool hs').2.1
    cases hJ' with
    | @mk D₁ D₁' σ' σ₁' σ₂' g₁' q' hsp hside hfit hsub hids =>
      obtain rfl : D₁ = D₁' := hD'
      rcases hsp.pool.cases hs' with ⟨h₁, -⟩ | ⟨h₂, -⟩
      · refine hnf _ hSt hfit₁ D₁ σ₁' (σ₂', g₁', q') (reach_beside_iff.2 hv) ⟨s', cs, ps, h₁, ?_⟩
        rw [hsp.tok_left (FMap.mem_dom_of_eq_some h₁)]
        exact hf
      · obtain ⟨D₂, τ₁, hr₂⟩ := hcov _ hSt hfit₁ (σ₂', g₁', q') ⟨D₁, σ₁', reach_beside_iff.2 hv⟩
        obtain ⟨u₂, hr₃, hJ₃⟩ := (merge_sim hW hM).reach (R := fun v u => JRel sem E u v) hJ₂
          (reach_beside_iff.1 hr₂)
        have hok := hG' u₂ hr₃
        cases hJ₃ with
        | @mk D₃ _ τ _ _ _ _ hsp₃ _ _ _ _ =>
          have hτ : τ.pool.val s' = some (cs, ps) := hsp₃.pool.right h₂
          have hsup₃ : Supports (↑D₃ : Set 𝔸) cs := hok.sup s' cs ps hτ
          refine hok.nofault ⟨s', cs, ps, hτ, ?_⟩
          have e : τ.tok.val s' = σ'.tok.val s' :=
            (hsp₃.tok_right (FMap.mem_dom_of_eq_some h₂)).symm.trans
              (hsp.tok_right (FMap.mem_dom_of_eq_some h₂))
          rw [e]
          exact ((hf.mono (Finset.inter_subset_left (s₂ := D₃))).more hE hW
            (Supports.inter hsup' hsup₃) D₃).mono Finset.subset_union_right
  -- each state that the pool reaches is read apart
  have key : ∀ u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q, (sys M sem E).Reach (D, σ, q) u' →
      ∃ v', (W3 M sem E).joined.Reach (D, Cfg.one σ.toTbl t c p (σ.tok.val t),
        (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q)) v' ∧ JRel sem E u' v' ∧ u'.1 = v'.1 := by
    intro u' hr
    induction hr with
    | refl => exact ⟨_, Relation.ReflTransGen.refl, hJ, rfl⟩
    | @tail um u' hrm htr ih =>
      obtain ⟨vm, hvm, hJm, hDm⟩ := ih
      obtain ⟨v', hv', hJ', hD'⟩ := proof_split_tr hW hJm hDm (nf um vm hrm hvm hJm hDm)
        (fun s c₁ p₁ hs => (Cfg.supports_thr (Known.reach hW hrm hK).pool hs).2.1) htr
      exact ⟨v', hvm.tail hv', hJ', hD'⟩
  refine Sound.of_known hW hK hF fun u' hr => ?_
  obtain ⟨v', hv', hJ', hD'⟩ := key u' hr
  exact nf u' v' hr hv' hJ' hD'

section Order

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s : Finset 𝔸}
  {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

theorem ShowsFinS.proof_sound_back (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsFinS M sem Sp s c c' p) (hsD : s ⊆ D) (hv : ValidRuns M sem Post Sp D c p)
    (ht : σ.pool.val t = some (c, p)) (hK : Known E D σ q) (hF : Fits sem σ (E.part q))
    (hSp : StopOk sem Sp (σ.tok.val t)) (hG' : Sound M sem E (D, σ.setThr t c' p, q)) :
    Sound M sem E (D, σ, q) :=
  proof_sound_of_covers hW hM hE hI hsem ht hK hF
    (fun x hSt hfit D' σ' x' hr =>
      (hv.runs (E.beside M sem fun _ => False) D x t σ.toTbl (σ.tok.val t) (Finset.Subset.refl D)
        hSt hSp hfit D' σ' x' hr).nofault)
    (fun x hSt hfit x' hc =>
      h.covers (E.beside M sem fun _ => False) D x t σ.toTbl (σ.tok.val t) hsD hSt hSp hfit x' hc)
    hG'

theorem ShowsLeS.proof_sound_back (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hsD : s ⊆ D) (hv : ValidRuns M sem Post Sp D c p)
    (ht : σ.pool.val t = some (c, p)) (hK : Known E D σ q) (hF : Fits sem σ (E.part q))
    (hSp : StopOk sem Sp (σ.tok.val t)) (hG' : Sound M sem E (D, σ.setThr t c' p, q)) :
    Sound M sem E (D, σ, q) :=
  proof_sound_of_covers hW hM hE hI hsem ht hK hF
    (fun x hSt hfit D' σ' x' hr =>
      (hv.runs (E.beside M sem fun _ => False) D x t σ.toTbl (σ.tok.val t) (Finset.Subset.refl D)
        hSt hSp hfit D' σ' x' hr).nofault)
    (fun x hSt hfit x' hc =>
      h.covers (E.beside M sem fun _ => False) D x t σ.toTbl (σ.tok.val t) hsD hSt hSp hfit x' hc)
    hG'

theorem ShowsFinS.proof_sound_back_safe (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsFinS M sem Sp s c c' p) (hsD : s ⊆ D)
    (hc : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (ht : σ.pool.val t = some (c, p)) (hK : Known E D σ q) (hF : Fits sem σ (E.part q))
    (hSp : StopOk sem Sp (σ.tok.val t)) (hG' : Sound M sem E (D, σ.setThr t c' p, q)) :
    Sound M sem E (D, σ, q) :=
  proof_sound_of_covers hW hM hE hI hsem ht hK hF
    (fun _ _ hfit _ _ _ hr =>
      GoodQRev.not_lfault (GoodRev.reach (E := E.beside M sem fun _ => False) hr
        (good_one_of_safeDRev hc (Finset.Subset.refl D) hSp hfit)))
    (fun x hSt hfit x' hc =>
      h.covers (E.beside M sem fun _ => False) D x t σ.toTbl (σ.tok.val t) hsD hSt hSp hfit x' hc)
    hG'

end Order

end Pool

end SSA
