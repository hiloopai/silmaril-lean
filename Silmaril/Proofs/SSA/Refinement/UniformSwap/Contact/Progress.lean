module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Suffix
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Target
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Endpoint

/-!
# Advance a semantic square to a real mark or exhibit a contact

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his loop rule at `e71045f52a7cb656dc32970dc2fde64ac5a110ec`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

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

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace Proofs
open UniformSwap.Proofs

variable (H : Square M sem J J' sd c c' τ)
  (hB : BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)

include H hB in
private theorem one_batch (side : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁)
    {m : ℕ} (hi : (sys M sem (E.loop M sem c fun _ => False)).Inf
      (here E D σ t (Tree.rounds c m a) p g₁ q))
    (no : ¬ Incident M sem J c τ E D σ.toTbl t a p (σ.tok.val t) (σ.sansD16 t, g₁, q) m) :
    Progress H E t D_R σ q := by
  let F := fun _ : E.Q => False
  have f : Invariant sd F := fun _ _ _ h => h
  rcases (pause (J := ∅) (τ := τ)).inf hi with same | ⟨v, i, z, pref, edge, cut, tail⟩
  · exact progress_of_guess H hB side (.inl ((include_paused (J := Allowed J D τ)).inf rfl same))
  obtain ⟨s, x, r, g, out, flag, eqz, sides, replay⟩ := cut
  have fl := flag.resolve_right id
  have pre := unpause pref
  let L := E.loop M sem c F
  have rounds := safeD_roundsRev H.hcs H.hc m hB.base hB.supL hB.memL
  have kept₀ := kept_oneD16 (split_fitsD16 hB.thr hB.good.fits side _) rounds
  have kept := KeptRev.reach (E := L) (sumPost_mono H.hJ) pre kept₀
  obtain ⟨st, mem⟩ := kept.out s _ _ out
  subst s
  by_cases done : v.2.1.pool.dom = ∅
  · exact progress_of_end H hB side pref fl done out mem.1 edge eqz (sides _) (.inl tail)
  -- Use the public history before any result is consumed.
  obtain ⟨_, log, U, du, rfl⟩ := (log_sim D).reach ⟨D, Finset.Subset.refl D, rfl⟩ pref
  obtain ⟨_, actual, rfl⟩ := log_resume.reach rfl log
  have k := roundKnown H hB H.hcs f side rounds.supports
  have start := k.start
  have before := Known.reach H.hW pre k
  have kz := Known.reach H.hW (Sys.Reach.move edge) before
  have vz := reach_names (Sys.Reach.move edge)
  have init : Known (record L) D (Cfg.one σ.toTbl t (Tree.rounds c m a) p (σ.tok.val t))
      (D, (σ.sansD16 t, g₁, q), false) :=
    ⟨named_record k.env, k.pool, fun π hp => Prod.ext (reg_sup (Finset.Subset.refl D) π hp) (k.state π hp)⟩
  have reg := Known.reach H.hW actual init
  have uv : U ⊆ v.1 := reg_sub fun π hp => congrArg Prod.fst (reg.state π hp)
  have publicState := log_support k.env (sumPost_mono H.hJ) kept₀ (Finset.Subset.refl D) k.state actual
  have peer : Supports (↑U : Set 𝔸) v.2.2.1 := by
    rcases publicState with ⟨_, bound⟩ | gone
    · exact fun π hp => congrArg Prod.fst (bound π hp)
    · exact (gone.out t _ _ out).2.elim
  have tok : supp (v.2.1.tok.val t) ⊆ D := by
    rcases tok_at pre start.id with h | h
    · rw [h]; exact supp_subset fun _ _ => rfl
    · rw [h]; exact Cfg.supp_tok_val k.pool
  obtain ⟨_, bx, br⟩ := Cfg.supports_out before.pool out
  have sx : supp x ⊆ v.1 := supp_subset fun π hp => Sum.inr.inj ((supports_iff_supp.mpr bx) π hp)
  have part : supp g ⊆ U ∪ supp r := by
    let P := U ∪ supp r
    have dp : D ⊆ P := du.trans Finset.subset_union_left
    have hp : Supports (↑P : Set 𝔸) v.2.2.1 := peer.mono (Finset.coe_subset.mpr Finset.subset_union_left)
    have pool : Supports (↑P : Set 𝔸) v.2.2.1.1 := fun π fix => congrArg Prod.fst (hp π fix)
    have qs : Supports (↑P : Set 𝔸) v.2.2.1.2.2 := fun π fix => congrArg (·.2.2) (hp π fix)
    have state := hB.known.env.supp_part (hB.sub.trans dp) qs
    have tree : Supports (↑P : Set 𝔸) (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) := fun π _ => Tree.smul_bot π
    have head := Cfg.supports_setThr pool (dp start.id) tree (supports_iff_supp.mpr (Finset.subset_union_right (s₂ := supp r)))
    exact supp_subset (Cfg.supports_prod (Cfg.supports_putTok head (dp start.id)
      (supports_iff_supp.mpr (tok.trans dp))) (supports_iff_supp.mpr state) (sides ⊥))
  have removed : z.2.1.out.val t = none := by rw [eqz]; exact FMap.val_erase_self _ _
  have supply : ∀ k ∈ supp x, k ∉ U ∪ supp (τ x) ∪ supp r → ∀ V : Finset 𝔸, z.1 ⊆ V →
      ∃ j ∉ V, ¬ BeforeForget M sem L (FinPerm.swap k j) (insert j z.1, z.2) := by
    intro atom ha hidden V hv
    by_contra! fail
    exact no ⟨v, z, U, i, x, r, actual, fl, Finset.nonempty_iff_ne_empty.mpr done, out, mem.1,
      edge, removed, tail, atom, ha, hidden, V, hv, fail⟩
  obtain ⟨R, y, apart, guess, eq, yes⟩ := guess_suffix H k.env kz hB.base start.id du (uv.trans vz)
    peer tok part eqz mem.1 (sx.trans vz) (br.trans vz) supply tail
  let K := Allowed J (U ∪ R) τ
  have accept := replay R K y guess eq
  let w := next v (z.1 ∪ R) i t r g (Tree.dagger c y)
  have gone : KeptRev M sem t (fun _ => ∅) w.1 w.2.1 w.2.2.1.2.1 := by
    have finish := KeptRev.sys_move (E := L) (sumPost_mono H.hJ) kept edge
    have absent : z.2.1.pool.val t = none := by
      rw [eqz]
      obtain ⟨_, fit⟩ := kept.good.fits
      exact FMap.not_mem_dom_iff.mp fun h => Finset.disjoint_left.mp fit.out h (FMap.mem_dom_of_eq_some out)
    have empty : ∀ j, z.2.1.out.val j = none := by
      intro j
      cases h : z.2.1.out.val j with
      | none => rfl
      | some a =>
        obtain rfl := (finish.out j a.1 a.2 h).1
        rw [removed] at h
        cases h
    have old := finish.gone absent empty
    have plus := old.good.mono (fun _ _ _ _ => subset_rfl) (show z.1 ⊆ z.1 ∪ R from Finset.subset_union_left)
    rw [eqz] at plus old
    exact ⟨plus, old.out⟩
  have ok := choose_gone (J := K) (τ := τ) gone (.inl yes)
  have take := Sys.Inf.of_reach (Sys.Reach.move accept) (ok.resolve_right fun ⟨_, _, bad, _⟩ => bad)
  have win := project_after H hB log (apart.mono_right vz) take
  exact target_progress H (grow H hB Finset.subset_union_left) side m win

include H in
private theorem advance (no : ¬ Recurs M sem J sd c τ)
    (boundary : BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)
    (hi : (sys M sem E).Inf (D, σ.setThr t (Tree.dagger c a) p, q)) : Progress H E t D_R σ q := by
  obtain ⟨g, side⟩ := split_sideD16 boundary.thr boundary.good.fits
  obtain ⟨n, ready⟩ := inf_ready H boundary side hi
  by_contra blocked
  apply no
  have sx := supp_subset fun π hp => Tree.ret_inj ((Tree.smul_ret π a).symm.trans (boundary.supL π hp))
  have k := roundKnown (F := fun _ => False) H boundary H.hcs (fun _ _ _ h => h) side
    (safeD_roundsRev H.hcs H.hc n boundary.base boundary.supL boundary.memL).supports
  refine ⟨E, inferInstance, D, σ.toTbl, t, a, p, σ.tok.val t, (σ.sansD16 t, g, q),
    Finset.union_subset boundary.base sx, boundary.memL.1, k.start, split_fitsD16 boundary.thr boundary.good.fits side _,
    n, fun m hm => ?_⟩
  by_contra clean
  exact blocked (one_batch H boundary side (ready m hm) clean)

include H in
theorem infs_of_not_recurs (no : ¬ Recurs M sem J sd c τ)
    {T : Tbl 𝔸 W Fml} {o : Option Fml} (hd : sd ∪ supp a ⊆ D) (hx : (a, p) ∈ J)
    (st : Start E D T t p o q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (yes : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q := by
  obtain ⟨base, names⟩ := Finset.union_subset_iff.mp hd
  have sa : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) :=
    supports_ret_selfD16 (supports_iff_supp.mpr names)
  have ma : (a, p) ∈ Machine.namesPost J D := ⟨hx, st.part⟩
  exact infs_of_progress H (advance H no) base sa (supports_ret_image H.hτs base sa)
    rfl ma (H.hτJ _ _ _ ma) st fit yes

end Proofs
end SSA.Pool.UniformSwap.Contact
