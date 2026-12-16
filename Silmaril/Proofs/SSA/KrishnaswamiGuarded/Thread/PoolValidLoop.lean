module

public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolLoopSpare.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoop.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidLoop.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {A X Y : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 X]
  [Nominal 𝔸 Y] {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

theorem ValidRuns.proof_bot (Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (p : Part 𝔸 W Fml) :
    ValidRuns M sem Post Sp D (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p := by
  have h0 : ValidRuns M sem (fun _ => (∅ : Set (X × Part 𝔸 W Fml)))
      (fun _ => (∅ : Set (Part 𝔸 W Fml))) D (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p :=
    Machine.SafeDRev.validRuns (Q := fun _ => (∅ : Set (X × Part 𝔸 W Fml)))
      (Sp := fun _ => (∅ : Set (Part 𝔸 W Fml))) (fun _ _ _ => Set.Subset.rfl)
      (fun _ _ _ => Set.Subset.rfl) (Machine.safeD_botRev _ _ D p)
  exact h0.conseq (fun _ => Set.empty_subset _) fun _ => Set.empty_subset _

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem ThrFault.proof_of_elim {D : Finset 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml}
    {a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {f : A → Tree (thrSigF 𝔸 Fml S).R Y}
    (f' : A → Tree (thrSigF 𝔸 Fml S).R Y) (hr : ∀ z, a ≠ Tree.ret (Sum.inr z))
    (h : ThrFault M sem D (Tree.bind a (Sum.elim Tree.ret f)) p o) :
    ThrFault M sem D (Tree.bind a (Sum.elim Tree.ret f')) p o := by
  rcases Tree.cases a with rfl | ⟨x, rfl⟩ | ⟨α, κ, rfl⟩
  · rw [Tree.bot_bind] at h
    exact (not_thrFault_bot h).elim
  · cases x with
    | inl y =>
      rw [Tree.ret_bind] at h ⊢
      exact h
    | inr z => exact (hr z rfl).elim
  · rw [Tree.bind_node] at h ⊢
    exact h.of_root _

omit [Infinite 𝔸] in
theorem proof_funSupports_elim_ret {s : Set 𝔸} {f : A → Tree (thrSigF 𝔸 Fml S).R Y}
    (h : FunSupports s f) :
    FunSupports s (Sum.elim (Tree.ret : Y → Tree (thrSigF 𝔸 Fml S).R Y) f) := fun π hπ z => by
  cases z with
  | inl y => exact Tree.smul_ret π y
  | inr a => exact h π hπ a

omit [Infinite 𝔸] in
theorem proof_funSupports_cutOff {s : Set 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {d : A → Tree (thrSigF 𝔸 Fml S).R Y} (hc : FunSupports s c) (hd : FunSupports s d) (n : ℕ) :
    FunSupports s (Tree.cutOff c d n) := by
  have := (funSupports_rounds hc n).bind (proof_funSupports_elim_ret hd)
  rw [Set.union_self] at this
  exact this

variable {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {sd : Finset 𝔸}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {Post : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

section Loop

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hPost : ∀ D₁ D₂, D₁ ⊆ D₂ → Post D₁ ⊆ Post D₂) (hcs : FunSupports (↑sd : Set 𝔸) c)
  (hc : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    ValidRuns M sem (fun D => sumPost (Post D) (J D)) Sp D (c a) p)

include hW hM hE hI hsem hPost hcs hc

theorem ValidRuns.proof_cutOff (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ValidRuns M sem Post Sp D
      (Tree.cutOff c (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) n a) p := by
  have hbot : FunSupports (↑sd : Set 𝔸) (fun _ : A => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) :=
    fun π _ _ => Tree.smul_bot π
  induction n generalizing D a p with
  | zero =>
    have e : Tree.cutOff c (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) 0 a = ⊥ :=
      Tree.ret_bind _ _
    rw [e]
    exact ValidRuns.proof_bot _ _ _ _
  | succ n ih =>
    rw [Tree.cutOff_succ]
    refine ValidRuns.bind hW hM hE hI hsem
      (proof_funSupports_elim_ret (proof_funSupports_cutOff hcs hbot n)) hsd (hc D a p hsd ha hm)
      fun D' z r hD hz hzm => ?_
    cases z with
    | inl y =>
      exact ValidRuns.ret (Machine.supports_ret_inl.1 hz) fun D'' h => hPost D' D'' h hzm
    | inr a' => exact ih (hsd.trans hD) (Machine.supports_ret_inr.1 hz) hzm

theorem ValidRuns.proof_dagger {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ValidRuns M sem Post Sp D (Tree.dagger c a) p := by
  have hsup : Supports (↑D : Set 𝔸) (Tree.dagger c a) := fun π hπ => by
    rw [hcs.dagger π (fun x hx => hπ x (Finset.mem_coe.2 (hsd (Finset.mem_coe.1 hx)))) a]
    congr 1
    exact Tree.ret_inj ((Tree.smul_ret π a).symm.trans (ha π hπ))
  refine ⟨hsup, fun E _ D₁ q t T o hD hS hSo hF D' σ' q' hr => ?_⟩
  let d : A → Tree (thrSigF 𝔸 Fml S).R Y := fun _ => ⊥
  have hP₀ : PRel (Bnd (Tree.dagger c)) InlRel (Cfg.one T t (Tree.ret (Sum.inr a)) p o)
      (Cfg.one T t (Tree.dagger c a) p o) :=
    ⟨rfl, rfl, MRel.single t ⟨show Tree.dagger c a =
      Tree.bind (Tree.ret (Sum.inr a)) (Sum.elim Tree.ret (Tree.dagger c)) from
        (Tree.ret_bind (Sum.inr a) (Sum.elim Tree.ret (Tree.dagger c))).symm, rfl⟩, MRel.empty,
      rfl⟩
  obtain ⟨n, σ₀', hB, hcut⟩ := cut_reach_spare (c := c) d hr _ hP₀
  -- the state of the loop cut off, with `k` rounds to spare, is as validity asks
  have hok : ∀ k, ∃ τ' : Cfg 𝔸 S W Fml Y, OkAt M sem Post Sp t D' τ' ∧
      PRel (CutGE c d k) InlRel σ₀' τ' := by
    intro k
    have hPk : PRel (CutGE c d (n + k)) InlRel (Cfg.one T t (Tree.ret (Sum.inr a)) p o)
        (Cfg.one T t (Tree.cutOff c d (n + k) a) p o) :=
      ⟨rfl, rfl, MRel.single t ⟨⟨n + k, le_rfl, show Tree.cutOff c d (n + k) a =
        Tree.bind (Tree.ret (Sum.inr a)) (Sum.elim Tree.ret (Tree.cutOff c d (n + k))) from
          (Tree.ret_bind (Sum.inr a) (Sum.elim Tree.ret (Tree.cutOff c d (n + k)))).symm⟩,
        rfl⟩, MRel.empty, rfl⟩
    obtain ⟨τ', hreach, hC⟩ := hcut k _ hPk
    exact ⟨τ', (ValidRuns.proof_cutOff hW hM hE hI hsem hPost hcs hc (n + k) hsd ha hm).runs E D₁ q t
      T o hD hS hSo (hPk.fits_iff.2 (hP₀.fits_iff.1 hF)) D' τ' q' hreach, hC⟩
  -- a thread of the loop that is not at `⊥` has its root in the loop cut off
  have hthr : ∀ s x p', σ'.pool.val s = some (x, p') → x ≠ ⊥ →
      ∃ (τ' : Cfg 𝔸 S W Fml Y) (a' : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
        (f : A → Tree (thrSigF 𝔸 Fml S).R Y), OkAt M sem Post Sp t D' τ' ∧ τ'.tok = σ'.tok ∧
        (∀ z, a' ≠ Tree.ret (Sum.inr z)) ∧
        x = Tree.bind a' (Sum.elim Tree.ret (Tree.dagger c)) ∧
        τ'.pool.val s = some (Tree.bind a' (Sum.elim Tree.ret f), p') := by
    intro s x p' hs hxb
    obtain ⟨a₀, ha₀, hax⟩ := hB.thr' hs
    have hax' : x = Tree.bind a₀ (Sum.elim Tree.ret (Tree.dagger c)) := hax
    obtain ⟨j, a', -, ha'r, he, hcutj⟩ := Tree.dagger_norm (c := c) a₀ (hax' ▸ hxb)
    obtain ⟨τ', hok', hC⟩ := hok j
    obtain ⟨y, hy, m, hm', rfl⟩ := hC.thr ha₀
    refine ⟨τ', a', Tree.cutOff c d (m - j), hok', hC.tok.trans hB.tok.symm, ha'r,
      hax'.trans he.symm, ?_⟩
    have e := hcutj d (m - j)
    rw [Nat.add_sub_cancel' hm'] at e
    rw [← e]
    exact hy
  refine ⟨?_, fun s y r hs => ?_, fun κ r hs => ?_⟩
  · rintro ⟨s, x, p', hs, hf⟩
    obtain ⟨τ', a', f, hok', htk, ha'r, rfl, hτs⟩ := hthr s x p' hs (fun e => by
      subst e
      exact not_thrFault_bot hf)
    exact hok'.nofault ⟨s, _, p', hτs, by rw [htk]; exact hf.proof_of_elim f ha'r⟩
  · obtain ⟨x₀, hx₀, hxy, hxr⟩ := hB.out.right hs
    obtain ⟨τ', hok', hC⟩ := hok 0
    obtain ⟨y', hy', hxy', hyr'⟩ := hC.out.left hx₀
    have e1 : y'.1 = y :=
      Sum.inl.inj ((show x₀.1 = Sum.inl y'.1 from hxy').symm.trans hxy)
    have hτs : τ'.out.val s = some (y, r) := by
      rw [hy']
      exact congrArg some (Prod.ext e1 (hyr'.trans hxr.symm))
    exact hok'.out s y r hτs
  · obtain ⟨τ', a', f, hok', htk, ha'r, hx, hτs⟩ :=
      hthr t _ r hs (Tree.bot_ne_node _ _).symm
    rcases Tree.cases a' with rfl | ⟨z, rfl⟩ | ⟨α, κ', rfl⟩
    · rw [Tree.bot_bind] at hx
      exact (Tree.bot_ne_node _ _ hx.symm).elim
    · cases z with
      | inl y =>
        rw [Tree.ret_bind] at hx
        exact (Tree.ret_ne_node y _ _ hx.symm).elim
      | inr z => exact (ha'r z rfl).elim
    · rw [Tree.bind_node] at hx hτs
      obtain rfl := Tree.node_act_inj hx
      exact hok'.stop _ r hτs

end Loop

end Pool

end SSA
