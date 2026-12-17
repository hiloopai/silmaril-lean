module

public import Silmaril.SSA.Refinement.UniformSwap.RankOpen.Defs
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankTests
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolGuess.Thms

/-!
# Composing well-founded mark tests at a pool handoff

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Sys.MarkRank Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

variable {sd : Finset 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

namespace Proofs

open Sys.MarkRank.Proofs

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {p g : Part 𝔸 W Fml}
  {a b : Tree (thrSigF 𝔸 Fml S).R Z} {d e : Z → Tree (thrSigF 𝔸 Fml S).R Y}

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
  (hE : M.Equivariant) (hI : M.NoInvent) (hsem : ∀ (π : FinPerm 𝔸) φ, ∀ p ∈ sem φ, π • p ∈ sem (π • φ))

omit [MulAction (FinPerm 𝔸) E.Q] [Nominal 𝔸 Z] [Nominal 𝔸 Y] in
theorem pass_resume {s} (k : Test.{u}) :
    Pass (sys M sem (E.resume M sem d fun _ => False)) k s ↔ Pass (W3r M sem E d).joined k s := by
  rw [sys_resume]
  exact (apart k).symm

include hW hM hE hI hsem

theorem start_split {w} (ht : σ.pool.val t = some (w, p)) (known : Known E D σ q)
    (side : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g)
    (ds : FunSupports (↑sd : Set 𝔸) d) (base : sd ⊆ D) :
    Start (E.resume M sem d fun _ => False) D σ.toTbl t p (σ.tok.val t) (σ.sansD16 t, g, q) := by
  obtain ⟨id, _, hp⟩ := Cfg.supports_thr known.pool ht
  have other := Cfg.supports_withTbl (Cfg.supports_dropTok
    (Cfg.supports_dropThr known.pool id) id) Tbl.supports_nil
  have gs := Cfg.supports_prod other
    (supports_iff_supp.mpr (known.env.supp_part (Finset.Subset.refl _) known.state)) side
  exact ⟨known.env.resume hW hM hE hI hsem ds base (fun _ _ _ h => h),
    id, (Cfg.supports_iff.mp known.pool).1, hp, fun _ h => (Cfg.supports_tok known.pool h).2,
    supports_pair other (supports_pair gs known.state)⟩

theorem rank_bind_left (k : Test.{u}) (cmp : Demand M sem Sp k D a b p)
    (tok : StopOk sem Sp (σ.tok.val t))
    (ds : FunSupports (↑sd : Set 𝔸) d) (base : sd ⊆ D) {w}
    (ht : σ.pool.val t = some (w, p)) (known : Known E D σ q)
    (fit : Fits sem σ (E.part q)) (good : GoodRev M sem D (σ.setThr t (Tree.bind a d) p) (E.part q))
    (yes : Pass (sys M sem E) k (D, σ.setThr t (Tree.bind a d) p, q)) :
    Pass (sys M sem E) k (D, σ.setThr t (Tree.bind b d) p, q) := by
  obtain ⟨g, side⟩ := split_sideD16 ht fit
  have ids := Cfg.ids_of_supportsD16 known.pool
  have fr := split_frelD16 ht fit side ids a good
  have br := split_brelD16 (d := d) ht fit side (Finset.Subset.refl D) ids b
  have start := start_split hW hM hE hI hsem ht known side ds base
  have l := (pass_resume k).mpr (of_wsim (resume_splitRev hW) fr k yes)
  have r := cmp _ _ _ _ _ start tok (split_fitsD16 ht fit side a) l
  exact of_wsim (resume_merge hW hM) br k ((pass_resume k).mp r)

theorem rank_replace (k : Test.{u}) {x y : Tree (thrSigF 𝔸 Fml S).R Y} (cmp : Demand M sem Sp k D x y p)
    (tok : StopOk sem Sp (σ.tok.val t)) (safe : M.SafeDRev sem (fun _ => Set.univ) Sp D x p)
    (ht : σ.pool.val t = some (y, p)) (known : Known E D σ q) (good : GoodRev M sem D σ (E.part q))
    (yes : Pass (sys M sem E) k (D, σ.setThr t x p, q)) : Pass (sys M sem E) k (D, σ, q) := by
  have ds : FunSupports (↑D : Set 𝔸) (Tree.ret : Y → Tree (thrSigF 𝔸 Fml S).R Y) :=
    fun π _ z => Tree.smul_ret π z
  have ok := GoodRev.setThr good ht safe (Finset.Subset.refl _) tok
  have r := rank_bind_left hW hM hE hI hsem k cmp tok ds (Finset.Subset.refl _) ht known good.fits
  rw [Tree.bind_ret, Tree.bind_ret, Cfg.setThr_self ht] at r
  exact r ok yes

omit hW hM hE hI hsem

abbrev Split (S : ActSig.{u}) (E : Env 𝔸 W Fml Y) (Z : Type u) :=
  Finset 𝔸 × Cfg 𝔸 S W Fml Z × Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q

abbrev handoff (E : Env 𝔸 W Fml Y) (d : Z → Tree (thrSigF 𝔸 Fml S).R Y)
    (v w : Split S E Z) (i : 𝔸) (z : Z) (r g : Part 𝔸 W Fml) : Prop :=
  let peer := (v.2.2.1.setThr i (d z) r).putTok i (v.2.1.tok.val i)
  v.2.1.out.val i = some (z, r) ∧ BigJoin (peer.part (E.part v.2.2.2.2)) peer.slots g ∧
    w = (w.1, (v.2.1.dropOut i).dropTok i, peer, g, v.2.2.2.2)

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] [MulAction (FinPerm 𝔸) E.Q] in
/-- An internal step of the split system either does not inspect the
continuation, or it takes the unique parent result. -/
theorem split_step {u v : Split S E Z} (h : (W3r M sem E d).joined.step u v) :
    (W3r M sem E e).joined.step u v ∨ ∃ i x r g, handoff E d u v i x r g := by
  rcases h with h | h
  · exact .inl (.inl h)
  cases h with
  | mk fit action move ok apart =>
    cases action with
    | thr rel node => exact .inl (.inr (.mk fit (.thr rel node) move ok apart))
    | resume _ _ side =>
      cases move with
      | cont out _ _ => exact .inr ⟨_, _, _, _, out, side, rfl⟩

omit [Nominal 𝔸 Y] [MulAction (FinPerm 𝔸) E.Q] in
theorem after_take {u : Split S E Z}
    (gone : KeptRev M sem t (fun _ => ∅) u.1 u.2.1 u.2.2.2.1) :
    Sys.MarkRank.Below (W3r M sem E d).joined u (W3r M sem E e).joined u := by
  let R := fun (u v : Split S E Z) => v = u ∧ KeptRev M sem t (fun _ => ∅) u.1 u.2.1 u.2.2.2.1
  have keep {s z : Split S E Z} (r : (W3r M sem E d).joined.Reach s z)
      (k : KeptRev M sem t (fun _ => ∅) s.1 s.2.1 s.2.2.2.1) :
      KeptRev M sem t (fun _ => ∅) z.1 z.2.1 z.2.2.2.1 :=
    KeptRev.reach (E := E.resume M sem d fun _ => False) (fun _ _ _ _ h => h) (reach_resume_iff.mpr r) k
  apply of_sim (R := R) _ ⟨rfl, gone⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ _ _ ⟨rfl, k⟩ st
    rcases split_step (e := e) st with yes | ⟨i, x, r, g, out, _⟩
    · exact ⟨_, yes, rfl, keep (.step st) k⟩
    · exact (k.out i x r out).2.elim
  · rintro _ _ b _ ⟨rfl, k⟩ mv
    exact ⟨b, _, mv, id, rfl, keep (.move mv) k⟩
  · rintro _ _ ⟨rfl, _⟩ bot
    exact bot

abbrev RankPost (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)) (d e : Z → Tree (thrSigF 𝔸 Fml S).R Y) (k : Test.{u}) : Prop :=
  ∀ D, sd ⊆ D → ∀ z p, (z, p) ∈ Q D → supp z ⊆ D →
    M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (d z) p ∧ RankAt M sem k D (d z) (e z) p

abbrev PostDemand (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)) (d e : Z → Tree (thrSigF 𝔸 Fml S).R Y) (k : Test.{u}) : Prop :=
  ∀ D, sd ⊆ D → ∀ z p, (z, p) ∈ Q D → supp z ⊆ D →
    M.SafeDRev sem (fun _ => Set.univ) Sp D (d z) p ∧ Demand M sem Sp k D (d z) (e z) p

variable {Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {u v : Split S E Z}
  {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

include hW hM hE hI hsem

/-- After feedback, compare at the full set of known names, with
every live thread in place. Only then shrink back to the target set. -/
theorem pass_handoff (k : Test.{u}) (post : PostDemand M sem Sp sd Q d e k)
    (tok : t ∈ s.2.1.pool.dom → StopOk sem Sp (s.2.1.tok.val t)) (base : sd ⊆ u.1)
    (mono : ∀ A B, A ⊆ B → Q A ⊆ Q B)
    (br : BRel sem E e u s) (good : GoodRev M sem s.1 s.2.1 (E.part s.2.2)) (kn : Known E s.1 s.2.1 s.2.2)
    (ku : Known (E.resume M sem d fun _ => False) u.1 u.2.1 u.2.2)
    (kept : KeptRev M sem t Q u.1 u.2.1 u.2.2.2.1)
    (path : (W3r M sem E d).joined.Reach u v) {i x r g'}
    (take : handoff E d u v i x r g') (yes : Pass (W3r M sem E d).joined k v) :
    Pass (sys M sem E) k s := by
  obtain ⟨Dw, σw, peer, _, qw⟩ := u
  obtain ⟨D₂, y⟩ := v
  obtain ⟨D₃, σ₃, q₃⟩ := s
  obtain ⟨out, side, eq⟩ := take
  obtain rfl := (Prod.mk.inj eq).2
  have pth := (reach_resume_iff (F := fun _ => False)).mpr path
  have sub : Dw ⊆ D₂ := reach_names pth
  have kv := KeptRev.reach mono pth kept
  obtain ⟨it, hx⟩ := kept.out _ _ _ out
  subst i
  obtain ⟨_, val, _⟩ := Cfg.supports_out ku.pool out
  have absent : σw.pool.val t = none := by
    obtain ⟨_, fits⟩ := kept.good.fits
    exact FMap.not_mem_dom_iff.mp fun h => Finset.disjoint_left.mp fits.out h (FMap.mem_dom_of_eq_some out)
  have only : ∀ j ∈ σw.out.dom, j = t := by
    intro j hj
    obtain ⟨⟨z, l⟩, h⟩ := FMap.mem_dom_iff.mp hj
    exact (kept.out j z l h).1
  have no : ∀ j, (σw.out.erase t).val j = none := by
    intro j
    apply FMap.not_mem_dom_iff.mp
    rw [FMap.dom_erase]
    exact fun h => (Finset.mem_erase.mp h).1 (only _ (Finset.mem_erase.mp h).2)
  obtain ⟨ht, rfl, restore⟩ := BRel.take (D₂ := D₂) (D_L := D₂) br out absent only side
  obtain ⟨_, _, _, fits⟩ := replace_start ht good.fits
  have restored := restore (fits _).2 sub (Finset.Subset.refl _)
  have tail := after_take (e := e) (kv.gone absent no) k yes
  have src := of_wsim (resume_merge hW hM) restored k tail
  have names := (BRel.subD16 br).trans sub
  obtain ⟨safe, cmp⟩ := post D₂ (base.trans sub) x r (mono _ _ sub hx) (val.trans sub)
  have dst := rank_replace hW hM hE hI hsem k cmp (tok (FMap.mem_dom_of_eq_some ht))
    safe ht (kn.mono names) (good.mono names) src
  exact of_sim fewer_sim (x := (D₂, σ₃, q₃)) ⟨names, rfl⟩ k dst

abbrev Track (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸) (sd : Finset 𝔸)
    (Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)) (d e : Z → Tree (thrSigF 𝔸 Fml S).R Y)
    (u : Split S E Z) (s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) : Prop :=
  BRel sem E e u s ∧ GoodRev M sem s.1 s.2.1 (E.part s.2.2) ∧ Known E s.1 s.2.1 s.2.2 ∧
    Known (E.resume M sem d fun _ => False) u.1 u.2.1 u.2.2 ∧ sd ⊆ u.1 ∧ KeptRev M sem t Q u.1 u.2.1 u.2.2.2.1

omit hM hE hI hsem in
theorem follow (mono : ∀ D V, D ⊆ V → Q D ⊆ Q V) {w}
    (h : Track M sem E t sd Q d e u s) (path : (W3r M sem E d).joined.Reach u v)
    (run : (sys M sem E).Reach s w) (br : BRel sem E e v w) : Track M sem E t sd Q d e v w := by
  obtain ⟨_, hg, hk, hu, base, kept⟩ := h
  have reach := (reach_resume_iff (F := fun _ => False)).mpr path
  exact ⟨br, GoodRev.reach run hg, Known.reach hW run hk, Known.reach hW reach hu,
    base.trans (reach_names reach), KeptRev.reach mono reach kept⟩

/-- Between cuts the runs can share every move. At a cut invoke the
postcondition at the demanded rank, even with live descendants. -/
theorem pass_follow_stop (k : Test.{u}) (post : Within (PostDemand M sem Sp sd Q d e) k)
    (tok : ∀ w, (sys M sem E).Reach s w → t ∈ w.2.1.pool.dom → StopOk sem Sp (w.2.1.tok.val t))
    (mono : ∀ D V, D ⊆ V → Q D ⊆ Q V) (h : Track M sem E t sd Q d e u s)
    (yes : Pass (W3r M sem E d).joined k u) : Pass (sys M sem E) k s := by
  let R x y := Track M sem E t sd Q d e x y ∧ (sys M sem E).Reach s y
  apply of_handoff (R := R) _ _ k post ⟨h, .refl _⟩ yes
  · rintro x y z ⟨rel, seen⟩ tr
    have path : (W3r M sem E d).joined.Reach x z := Relation.ReflTransGen.single tr
    have shared (r : (W3r M sem E e).joined.Reach x z) :
        ∃ w, (sys M sem E).Reach y w ∧ R z w := by
      obtain ⟨w, run, br⟩ := (resume_merge hW hM).reach rel.1 r
      exact ⟨w, run, follow hW mono rel path run br, seen.trans run⟩
    rcases tr with st | ⟨_, mv⟩
    · rcases split_step (e := e) st with same | ⟨i, a, r, g, out⟩
      · exact .inl (shared (.step same))
      right
      obtain ⟨br, good, kn, ku, base, kept⟩ := rel
      exact fun l hyp ok => pass_handoff hW hM hE hI hsem l hyp (tok _ seen) base mono br good kn ku kept path out ok
    · exact .inl (shared (.move mv))
  · rintro x y z ⟨rel, seen⟩ mv
    obtain ⟨b, w, edge, marked, br⟩ := (resume_merge hW hM).move _ _ _ _ rel.1 mv
    exact ⟨w, marked rfl ▸ edge, follow hW mono rel (.move mv) (.move edge) br, seen.trans (.move edge)⟩

omit hW hM hE hI hsem in
private theorem empty_post (k : Test.{u}) (hp : Within (RankPost M sem sd Q d e) k) :
    Within (PostDemand M sem (fun _ => ∅) sd Q d e) k := by
  have lift (j : Test.{u}) (h : RankPost M sem sd Q d e j) :
      PostDemand M sem (fun _ => ∅) sd Q d e j := by
    intro D sub z p mem hs
    obtain ⟨safe, cmp⟩ := h D sub z p mem hs
    exact ⟨safe, fun E _ T t o q st _ => cmp E T t o q st⟩
  induction k with
  | more k ih => exact ⟨lift _ hp.1, ih hp.2⟩
  | all I ks ih => exact ⟨lift _ hp.1, fun i => ih i (hp.2 i)⟩

theorem pass_follow (k : Test.{u}) (post : Within (RankPost M sem sd Q d e) k)
    (mono : ∀ D V, D ⊆ V → Q D ⊆ Q V) (h : Track M sem E t sd Q d e u s)
    (yes : Pass (W3r M sem E d).joined k u) : Pass (sys M sem E) k s :=
  pass_follow_stop hW hM hE hI hsem k (empty_post k post) (fun _ _ _ => stopOk_empty _) mono h yes

abbrev RunsSafe (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (D : Finset 𝔸) (a : Tree (thrSigF 𝔸 Fml S).R Z) (p : Part 𝔸 W Fml) :=
  M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D a p

theorem compose_left (k : Test.{u}) (cmp : RankAt M sem k D a b p)
    (ds : FunSupports (↑sd : Set 𝔸) d) (base : sd ⊆ D) (safe : RunsSafe M sem D (Tree.bind a d) p) :
    RankAt M sem k D (Tree.bind a d) (Tree.bind b d) p := by
  intro E act T t o q start fit yes
  have good := good_one_of_safeDRev safe (Finset.Subset.refl D) (stopOk_empty o) (fits_one_iff.mp fit)
  have ht : (Cfg.one T t (Tree.bind a d) p o).pool.val t = some (Tree.bind a d, p) :=
    FMap.val_single_self _ _
  have h := rank_bind_left hW hM hE hI hsem k
    (fun E _ T t o q st _ => cmp E T t o q st) (stopOk_empty _) ds base ht (start.known safe.supports) fit
  rw [Cfg.setThr_oneD16, Cfg.setThr_oneD16] at h
  exact h good yes

omit hW hM hE hI hsem [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- A known ID cannot be recycled by a fork. As long as it remains
live, its stop token is unchanged by either kind of transition. -/
theorem keep_token {w} (path : (sys M sem E).Reach s w) (ht : t ∈ s.1)
    (ok : t ∈ s.2.1.pool.dom → StopOk sem Sp (s.2.1.tok.val t)) :
    t ∈ w.2.1.pool.dom → StopOk sem Sp (w.2.1.tok.val t) := by
  induction path with
  | refl => exact ok
  | @tail y z l e ih =>
    have known := reach_names l ht
    intro live
    rcases e with step | ⟨_, move⟩
    · cases step with
      | @mk _ _ _ _ _ B _ _ _ a hd =>
        have fresh : t ∉ B := fun h => Finset.disjoint_left.mp hd h (Finset.mem_union_left _ known)
        rw [a.tok_of fresh live]
        exact ih ((Finset.mem_union.mp (a.pool_dom live)).resolve_right fresh)
    · cases move with
      | mk fits _ a _ _ =>
        rw [a.ids.1] at live
        rw [a.tok_of fits.out live]
        exact ih live

theorem compose_right_stop (k : Test.{u}) (post : Within (PostDemand M sem Sp sd Q d e) k)
    (mono : ∀ D V, D ⊆ V → Q D ⊆ Q V) (ds : FunSupports (↑sd : Set 𝔸) d) (base : sd ⊆ D)
    (head : M.SafeDRev sem Q (fun _ => ∅) D a p)
    (sa : M.SafeDRev sem (fun _ => Set.univ) Sp D (Tree.bind a d) p) (sb : M.SafeDRev sem (fun _ => Set.univ) Sp D (Tree.bind a e) p) :
    Demand M sem Sp k D (Tree.bind a d) (Tree.bind a e) p := by
  intro E act T t o q start ok fit yes
  let σ := Cfg.one T t (Tree.bind a d) p o
  have ht : σ.pool.val t = some (Tree.bind a d, p) := FMap.val_single_self _ _
  obtain ⟨g, side⟩ := split_sideD16 ht fit
  have kg := start.known sa.supports
  have ids := Cfg.ids_of_supportsD16 kg.pool
  have good := good_one_of_safeDRev sa (Finset.Subset.refl D) ok (fits_one_iff.mp fit)
  have dst := good_one_of_safeDRev sb (Finset.Subset.refl D) ok (fits_one_iff.mp fit)
  have fr := split_frelD16 (M := M) (d := d) ht fit side ids a
  have br := split_brelD16 (d := e) ht fit side (Finset.Subset.refl D) ids a
  rw [Cfg.setThr_self ht] at fr
  rw [show σ.setThr t (Tree.bind a e) p = _ from Cfg.setThr_oneD16 _ _ _ _ _ _] at br
  have one := start_split hW hM hE hI hsem ht kg side ds base
  have kept := kept_oneD16 (split_fitsD16 ht fit side a) head
  have tk : StopOk sem Sp ((Cfg.one T t (Tree.bind a e) p o).tok.val t) := by
    change StopOk sem Sp ((tokOne t o).val t)
    rw [tokOne_val_self]
    exact ok
  exact pass_follow_stop hW hM hE hI hsem k post
    (fun w reach live => keep_token reach start.id (fun _ => tk) live) mono
    ⟨br, dst, start.known sb.supports, one.known head.supports, base, kept⟩
    (of_wsim (resume_splitRev hW) (fr good) k yes)


theorem compose_right (k : Test.{u}) (post : Within (RankPost M sem sd Q d e) k)
    (mono : ∀ D V, D ⊆ V → Q D ⊆ Q V) (ds : FunSupports (↑sd : Set 𝔸) d) (base : sd ⊆ D)
    (head : M.SafeDRev sem Q (fun _ => ∅) D a p)
    (sa : RunsSafe M sem D (Tree.bind a d) p) (sb : RunsSafe M sem D (Tree.bind a e) p) :
    RankAt M sem k D (Tree.bind a d) (Tree.bind a e) p :=
  fun E _ T t o q st => compose_right_stop hW hM hE hI hsem k (empty_post k post) mono ds base
    head sa sb E T t o q st (stopOk_empty o)

end Proofs

end SSA.Pool.UniformSwap
