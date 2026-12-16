module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeRun.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnbridgeOrder.lean
   Adapted from revision dc2923236a7349a66e9b3a9670d6590f23c112b5.
   See NOTICES/KrishnaswamiSSA for attribution. -/

public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {c c' : Tree S.R X} {h : W}

theorem proof_res_eq_of_exits (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {E : SSA.Env 𝔸 W}
    [MulAction (FinPerm 𝔸) E.Q] {h' : W} {q q'' : E.Q} {B B' N : Finset 𝔸} {x : X}
    (k : AKnown E D c h q) (k' : AKnown E D c' h q) (e : M.AExits E D c h q B N x h' q'')
    (e' : M.AExits E D c' h q B' N x h' q'') :
    Res.mk B ((x, h') : X × W) = Res.mk B' (x, h') := by
  have k₁ := e.known hI hW k
  have k₁' := e'.known hI hW k'
  have hd := e.disjoint
  have hd' := e'.disjoint
  refine Res.mk_congr fun a ha => ?_
  rw [supp_prod] at ha
  have ha1 : a ∈ D ∪ B ∪ N :=
    (Finset.mem_union.1 ha).elim (fun hx => k₁.supp_ret hx) (fun hx => k₁.part hx)
  have ha2 : a ∈ D ∪ B' ∪ N :=
    (Finset.mem_union.1 ha).elim (fun hx => k₁'.supp_ret hx) (fun hx => k₁'.part hx)
  simp only [Finset.disjoint_left, Finset.mem_union] at hd hd' ha1 ha2
  constructor
  · intro hB
    have := hd hB
    tauto
  · intro hB'
    have := hd' hB'
    tauto

theorem ShowsLeS.proof_refNom (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (o : Option Fml) (ho : StopOk sem Sp o) (hQ : ∀ Q, o = some Q → supp Q ⊆ D)
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hh : supp h ⊆ D)
    (hS : ShowsLeS M sem Sp D (Tree.thrF c) (Tree.thrF c') ((h, emp) : Part 𝔸 W Fml)) :
    M.RefNom D c c' h := by
  obtain ⟨t⟩ : Nonempty 𝔸 := inferInstance
  refine RefNom.forget hE hI hW hc hc' hh (s' := insert t D) ?_
  have hDt : D ⊆ insert t D := Finset.subset_insert t D
  -- the start of the two pools beside `E.pool`
  have start : ∀ (E : SSA.Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D' : Finset 𝔸) (q : E.Q),
      insert t D ⊆ D' → E.Named D' → Supports (↑D' : Set 𝔸) q →
      Start (E.pool Fml X) D' Tbl.nil t ((h, emp) : Part 𝔸 W Fml) o q ∧
      Known (E.pool Fml X) D'
        (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o : Cfg 𝔸 S W Fml X) q ∧
      Known (E.pool Fml X) D'
        (Cfg.one Tbl.nil t (Tree.thrF c') ((h, emp) : Part 𝔸 W Fml) o : Cfg 𝔸 S W Fml X) q := by
    intro E _ D' q hD' hN hq
    have hDD' := hDt.trans hD'
    have hS' : Start (E.pool Fml X) D' Tbl.nil t ((h, emp) : Part 𝔸 W Fml) o q :=
      start_pool hN (hD' (Finset.mem_insert_self t D)) (hh.trans hDD')
        (fun Q e => (hQ Q e).trans hDD') hq
    exact ⟨hS', hS'.known (Tree.thrF_supports (hc.mono (Finset.coe_subset.2 hDD'))),
      hS'.known (Tree.thrF_supports (hc'.mono (Finset.coe_subset.2 hDD')))⟩
  refine ⟨fun E _ D' q hD' hN hq hf N q'' o' ho' => ?_, fun E _ D' q hD' hN hq hf q' hx => ?_,
    fun E _ D' q hD' hN hq hf q' hx => ?_, fun E _ D' q hD' hN hq hf hx => ?_⟩
  · -- the outcomes, beside the environment with a log of the names made
    obtain ⟨B, x, h', e, rfl⟩ := ho'
    have hDD' := hDt.trans hD'
    have k : AKnown E D' c h q := ⟨hN, hc.mono (Finset.coe_subset.2 hDD'), hh.trans hDD', hq⟩
    have k' : AKnown E D' c' h q := ⟨hN, hc'.mono (Finset.coe_subset.2 hDD'), hh.trans hDD', hq⟩
    obtain ⟨hS', hK, hK'⟩ := start E.log D' (q, ∅) hD' hN.log (Env.log_supports hq)
    have hf' : E.log.Fits h (q, ∅) := hf
    have h1 := ends_of_along (sem := sem) hW hE hI hsem hK hf' (e.log ∅)
    have h2 := hS.ends (E.log.pool Fml X) D' (q, ∅) t Tbl.nil o hDD' hS' ho (fits_pool _ hf') _ _ h1
    obtain ⟨B', N', x', h'', e', heq⟩ := along_of_ends hW hK' h2
    -- the same result and the same state, from the outbox
    have hout := congrArg (fun σ : Cfg 𝔸 S W Fml X => σ.out.val t) heq
    have e1 : some (x, ((h', emp) : Part 𝔸 W Fml)) = some (x', ((h'', emp) : Part 𝔸 W Fml)) :=
      (FMap.val_single_self t _).symm.trans (hout.trans (FMap.val_single_self t _))
    obtain ⟨hx, hp⟩ := Prod.mk.inj (Option.some.inj e1)
    have hh' : h' = h'' := (Prod.mk.inj hp).1
    subst hx hh'
    -- the same names made, from the log
    obtain ⟨e'', hlog⟩ := e'.of_log
    have hNN : N' = N := by
      have h3 : (∅ : Finset 𝔸) ∪ N = ∅ ∪ N' := hlog
      rw [Finset.empty_union, Finset.empty_union] at h3
      exact h3.symm
    subst hNN
    exact ⟨B', _, _, e'', proof_res_eq_of_exits hI hW k k' e e''⟩
  · obtain ⟨hS', hK, hK'⟩ := start E D' q hD' hN hq
    exact along_of_covers hW hK' (hS.covers (E.pool Fml X) D' q t Tbl.nil o (hDt.trans hD') hS' ho
      (fits_pool _ hf) q' (covers_of_along hW hE hI hsem hK hf hx))
  · obtain ⟨hS', hK, hK'⟩ := start E D' q hD' hN hq
    exact along_of_divAt hW hK' (hS.divAt (E.pool Fml X) D' q t Tbl.nil o (hDt.trans hD') hS' ho
      (fits_pool _ hf) q' (divAt_of_along hW hE hI hsem hK hf hx))
  · obtain ⟨hS', hK, hK'⟩ := start E D' q hD' hN hq
    exact along_of_infs hW hK' (hS.infs (E.pool Fml X) D' q t Tbl.nil o (hDt.trans hD') hS' ho
      (fits_pool _ hf) (infs_of_along hW hE hI hsem hK hf hx))

end Pool

end SSA
