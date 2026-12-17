module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Descendants.Defs
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Swap.Replace
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Suffix
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Target
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Drained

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

variable (H : RunSquare M sem J J' sd c c' τ)
  (hB : BdrySound M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)

/-- A replacement when changing the spelling alone would block the run.
The reservation V can already contain the new private names. -/
abbrev CanReplace (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (J : Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A')
    (D : Finset 𝔸) (w : A × Part 𝔸 W Fml) : Prop :=
  ∀ V, D ∪ supp w.1 ∪ supp w.2 ⊆ V → ∃ R y, Disjoint R V ∧ (y, w.2) ∈ Allowed J (D ∪ R) τ ∧
    τ y = τ w.1 ∧ EquivRet M sem (V ∪ R) (Tree.dagger c w.1) (Tree.dagger c y) w.2

/-- Only unavoidable contacts need a replacement. Choose the batch
length separately for each named context. -/
abbrev Resolved (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (J : Set (A × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') : Prop :=
  ∀ v ∈ J, ∀ (ctx : Descendants.Trial M sem sd c v) n, ∃ m ≥ n,
    ∀ w ∈ J, ctx.hit τ m w → CanReplace M sem J c τ ctx.names w

/-- Only one direction at a single context and reservation is needed. -/
abbrev CanCarry (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (J : Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A')
    (D : Finset 𝔸) (w : A × Part 𝔸 W Fml) : Prop :=
  ∀ V, D ∪ supp w.1 ∪ supp w.2 ⊆ V → ∃ R y, Disjoint R V ∧ (y, w.2) ∈ Allowed J (D ∪ R) τ ∧
    τ y = τ w.1 ∧ Carries M sem D V (V ∪ R) (Tree.dagger c w.1) (Tree.dagger c y) w.2

/-- Only unavoidable contacts need a replacement. Choose the batch
length separately for each named context. -/
abbrev Carried (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (J : Set (A × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') : Prop :=
  ∀ v ∈ J, ∀ (ctx : Descendants.Trial M sem sd c v) n, ∃ m ≥ n,
    ∀ w ∈ J, ctx.hit τ m w → CanCarry M sem J c τ ctx.names w

include H hB in
private theorem one_batch (side : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁)
    {m : ℕ} (hi : (sys M sem (E.loop M sem c fun _ => False)).Inf
      (here E D σ t (Tree.rounds c m a) p g₁ q))
    (ok : ∀ w ∈ J, Incident M sem {w} c τ E D σ.toTbl t a p (σ.tok.val t) (σ.sansD16 t, g₁, q) m →
      CanCarry M sem J c τ D w) :
    Advances H E t D_R σ q := by
  let F := fun _ : E.Q => False
  have f : Invariant sd F := fun _ _ _ h => h
  rcases (pause (J := ∅) (τ := τ)).inf hi with same | ⟨v, i, z, pref, edge, cut, tail⟩
  · have tail := (log_sim D).inf (v := logAt D _) ⟨D, Finset.Subset.refl _, rfl⟩ same
    apply target_progress H hB side m
    apply (project_log (J := J) ∅ ∅).inf _ tail
    exact ⟨rfl, prel_singleD16 _ _ _ _ rfl, ⟨by simp only [Finset.union_empty]; rfl, Set.empty_subset _⟩, trivial⟩
  obtain ⟨s, x, r, g, out, flag, eqz, sides, replay⟩ := cut
  have fl := flag.resolve_right id
  have pre := unpause pref
  let L := E.loop M sem c F
  have rounds := source_rounds H hB m
  have k := round_known H hB H.hcs f side rounds.sup
  have start := k.start
  have kept := (rounds.valid H.hW (Finset.Subset.refl _) start (stopOk_empty _)
    (split_fitsD16 hB.thr hB.fits side _)).reach pre
  obtain ⟨st, mem⟩ := kept.here.2.out s _ _ out
  subst s
  by_cases done : v.2.1.pool.dom = ∅
  · exact advance_drained H hB side pref fl done out mem.1 edge eqz (sides _) tail
  -- Use the public history before any result is consumed.
  obtain ⟨_, log, U, du, rfl⟩ := (log_sim D).reach ⟨D, Finset.Subset.refl D, rfl⟩ pref
  obtain ⟨_, actual, rfl⟩ := log_resume.reach rfl log
  have before := Known.reach H.hW pre k
  have kz := Known.reach H.hW (Sys.Reach.move edge) before
  have vz := reach_names (Sys.Reach.move edge)
  have init : Known (record L) D (Cfg.one σ.toTbl t (Tree.rounds c m a) p (σ.tok.val t))
      (D, (σ.sansD16 t, g₁, q), false) :=
    ⟨named_record k.env, k.pool, fun π hp => Prod.ext (reg_sup (Finset.Subset.refl D) π hp) (k.state π hp)⟩
  have reg := Known.reach H.hW actual init
  have uv : U ⊆ v.1 := reg_sub fun π hp => congrArg Prod.fst (reg.state π hp)
  have recValid := rounds.valid H.hW (Finset.Subset.refl D) init.start (stopOk_empty _)
    (split_fitsD16 hB.thr hB.fits side _)
  have publicState := log_support k.env recValid start.id (Finset.Subset.refl D) k.state actual
  have peer : Supports (↑U : Set 𝔸) v.2.2.1 := by
    rcases publicState with ⟨_, bound⟩ | gone
    · exact fun π hp => congrArg Prod.fst (bound π hp)
    · exact (Option.some_ne_none _ (out.symm.trans gone.2.2)).elim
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
  have noThread : v.2.1.pool.val t = none := by
    obtain ⟨_, fit⟩ := kept.sound.here.1
    exact FMap.not_mem_dom_iff.mp fun h => Finset.disjoint_left.mp fit.out h (FMap.mem_dom_of_eq_some out)
  obtain ⟨R, y, apart, guess, eq, yes⟩ :
      ∃ R y, Disjoint R z.1 ∧ (y, r) ∈ Allowed J (U ∪ R) τ ∧ τ y = τ x ∧
        (sys M sem L).Inf (next v (z.1 ∪ R) i t r g (Tree.dagger c y)) := by
    by_cases clean : (watch M sem L).Inf (z, ↑(privateNames U τ x r))
    · exact guess_suffix H k.env kz hB.base start.id du (uv.trans vz)
        peer tok part eqz mem.1 (sx.trans vz) (br.trans vz) clean
    have sub := Finset.union_subset (Finset.union_subset (du.trans uv) sx) br
    obtain ⟨R, y, apart, legal, eq, cmp⟩ := ok (x, r) mem.1
      ⟨v, z, U, i, x, r, actual, fl, Finset.nonempty_iff_ne_empty.mpr done, out, rfl,
        edge, removed, tail, du, sx.trans vz, kz,
        by rw [eqz]; exact FMap.val_insert_self _ _ _, by rw [eqz]; exact part, clean⟩ z.1 (sub.trans vz)
    have allow : (y, r) ∈ Allowed J (U ∪ R) τ :=
      ⟨legal.1, legal.2.trans (Finset.union_subset_union_left
        (Finset.union_subset_union_left (Finset.union_subset_union_left du)))⟩
    have only : ∀ j ∈ v.2.1.out.dom, j = t := by
      intro j hj
      obtain ⟨⟨_, _⟩, ret⟩ := FMap.mem_dom_iff.mp hj
      exact (kept.here.2.out j _ _ ret).1
    obtain ⟨_, ρ, _, merged, sound, known, walk⟩ := merged_prefix H hB side pre
    have token : supp (ρ.tok.val t) ⊆ D := by
      rcases tok_at walk start.id with h | h
      · rw [h]; exact supp_subset fun _ _ => rfl
      · rw [h]; exact (Cfg.supp_tok_val hB.known.pool).trans hB.sub
    exact ⟨R, y, apart, allow, eq,
      replace_suffix H merged fl out noThread only sides sound known vz
        (hB.known.env.mono hB.sub) start.id token cmp (eqz ▸ tail)⟩
  let K := Allowed J (U ∪ R) τ
  have accept := replay R K y guess eq
  let w := next v (z.1 ∪ R) i t r g (Tree.dagger c y)
  have gone : Gone t w :=
    ⟨Finset.mem_union_left _ (vz (reach_names pre start.id)), noThread, FMap.val_erase_self _ _⟩
  have win := project_after H hB log (apart.mono_right vz) side (Sys.Reach.move accept) gone yes
  exact target_progress H (enlarged H hB Finset.subset_union_left) side m win

include H in
private theorem advance (ok : Carried M sem J sd c τ)
    (boundary : BdrySound M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)
    (hi : (sys M sem E).Inf (D, σ.setThr t (Tree.dagger c a) p, q)) : Advances H E t D_R σ q := by
  obtain ⟨g, side⟩ := split_sideD16 boundary.thr boundary.fits
  obtain ⟨n, ready⟩ := ready H boundary side hi
  have sx := supp_subset fun π hp => Tree.ret_inj ((Tree.smul_ret π a).symm.trans (boundary.supL π hp))
  have k := round_known (F := fun _ => False) H boundary H.hcs (fun _ _ _ h => h) side
    (source_rounds H boundary n).sup
  let ctx : Descendants.Trial M sem sd c (a, p) :=
    ⟨E, inferInstance, D, σ.toTbl, t, σ.tok.val t, (σ.sansD16 t, g, q),
      Finset.union_subset boundary.base sx, k.start, split_fitsD16 boundary.thr boundary.fits side _⟩
  obtain ⟨m, ge, clear⟩ := ok _ boundary.memL.1 ctx n
  exact one_batch H boundary side (ready m ge) clear

include H in
theorem infs_of_carried (ok : Carried M sem J sd c τ)
    {T : Tbl 𝔸 W Fml} {o : Option Fml} (hd : sd ∪ supp a ⊆ D) (hx : (a, p) ∈ J)
    (st : Start E D T t p o q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (yes : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q := by
  obtain ⟨base, names⟩ := Finset.union_subset_iff.mp hd
  have sa : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) :=
    supports_ret_selfD16 (supports_iff_supp.mpr names)
  have ma : (a, p) ∈ Machine.namesPost J D := ⟨hx, st.part⟩
  exact infs_of_advances H (advance H ok) base sa (supports_ret_image H.hτs base sa)
    rfl ma (H.hτJ _ _ _ ma) st fit yes

include H in
theorem infs_of_resolved (ok : Resolved M sem J sd c τ)
    {T : Tbl 𝔸 W Fml} {o : Option Fml} (hd : sd ∪ supp a ⊆ D) (hx : (a, p) ∈ J)
    (st : Start E D T t p o q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (yes : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q := by
  apply infs_of_carried H _ hd hx st fit yes
  intro v mem ctx n
  obtain ⟨m, ge, f⟩ := ok v mem ctx n
  refine ⟨m, ge, fun w hw hit V names => ?_⟩
  obtain ⟨R, y, dis, good, eq, cmp⟩ := f w hw hit V names
  exact ⟨R, y, dis, good, eq, carries_of_equiv H dis cmp⟩

include H in
theorem infs_of_not_recurs (no : ¬ Recurs M sem J sd c τ)
    {T : Tbl 𝔸 W Fml} {o : Option Fml} (hd : sd ∪ supp a ⊆ D) (hx : (a, p) ∈ J)
    (st : Start E D T t p o q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (yes : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q := by
  apply infs_of_resolved H _ hd hx st fit yes
  rintro ⟨a, p⟩ mem ctx n
  by_contra fail
  push Not at fail
  apply no
  refine ⟨ctx.env, ctx.action, ctx.names, ctx.table, ctx.root, a, p, ctx.token, ctx.state,
    ctx.bound, mem, ctx.start, ctx.fits, n, fun m ge => ?_⟩
  obtain ⟨w, hw, ⟨v, z, U, i, x, r, walk, flag, live, out, rfl, rest⟩, _⟩ := fail m ge
  exact ⟨v, z, U, i, x, r, walk, flag, live, out, hw, rest⟩

end Proofs
end SSA.Pool.UniformSwap.Contact
