module

public import Silmaril.Proofs.SSA.ThreadLaws.Finish

/-! Move a fork past a totally safe local segment on the parent's part. -/

@[expose] public section

namespace SSA.Pool.ThreadLaws

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [NomSepAlg 𝔸 W] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {D : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {t a : 𝔸} {q : E.Q}

local notation "Thread" => Tree (ActSig.R (thrSigF 𝔸 Fml S)) X
local notation "Resource" => Part 𝔸 W Fml
local notation "State" => Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q

variable {Y : Type} {P Q : Fml} {D₀ B : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {d : Tree (thrSigF 𝔸 Fml S).R Y}
  {r : 𝔸 → Y → Tree (thrSigF 𝔸 Fml S).R X} {pc y p : Part 𝔸 W Fml} {o : Obs S E}
  (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
  (hE : M.Equivariant)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))

local notation "U" => sys M sem E
local notation "Segment" => Tree (ActSig.R (thrSigF 𝔸 Fml S)) Y

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem park_set (e k : Thread) (v w : Resource) :
    park (σ.setThr t e v) t a Q c k pc w = park σ t a Q c k pc w := by
  simp only [park, Cfg.setThr, Cfg.withTbl, Cfg.setTok, FMap.insert_insert_mid]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem set_park (e k : Thread) (v w : Resource) :
    (park σ t a Q c e pc v).setThr t k w = park σ t a Q c k pc w := by
  unfold park
  change (((((σ.setThr a c pc).withTbl _).setThr t e v).setThr t k w).setTok a Q) = _
  rw [Cfg.setThr_setThr]

theorem split_unique {x y' : Resource} (hp : Precise sem P)
    (hc : pc ∈ sem P) (hj : Join pc y p) (hx : x ∈ sem P) (hj' : Join x y' p) :
    x = pc ∧ y' = y := by
  obtain rfl : x = pc := hp _ _ _ hx hc (Sub.of_join_left hj') (Sub.of_join_left hj)
  exact ⟨rfl, join_cancel (join_comm hj') (join_comm hj)⟩

include hW hI in
theorem Path.reaches {k : Y → Thread} {x : Y} {g y' p' : Resource}
    (hx : Path M d y B x y') (hj : Join y g p) (hj' : Join y' g p') (hd : Disjoint B D)
    (hw : Waiting M sem E t (Tree.bind d k) p (D, σ, q)) :
    (U).Reach (D, σ, q) (D ∪ B, σ.setThr t (k x) p', q) := by
  obtain ⟨_, he, hr⟩ := hx.run hW hI hj hd hw
  rw [join_func he hj'] at hr
  exact hr.reach

include hW in
theorem wait_after {u v : State} {s : 𝔸} {e e' : Thread} {p' : Resource}
    (hw : Waiting M sem E t e p u) (hr : (U).Reach u v) (ht : v.2.1.pool.val s = some (e', p')) :
    Waiting M sem E s e' p' v :=
  ⟨Known.reach hW hr hw.known, Good.reach hr hw.good, ht⟩

theorem handle_join (h : supp p ⊆ D) (ha : a ∉ D) (hj : Join pc y p) (Q : Fml) :
    ∃ v, Join y (hdl W a Q) v := by
  obtain ⟨v, hh, _⟩ := join_assoc hj (join_hdl_of_not_mem Q (fun hm => ha (handle_dom h hm)))
  exact ⟨v, hh⟩

/-- Common state after a fork and a local prefix. -/
def pastEnd (M : Machine 𝔸 S W) (sem : Fml → Set Resource) (o : Obs S E) (Q : Fml)
    (c : Thread) (d : Segment) (r : 𝔸 → Y → Thread) (pc y : Resource)
    (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) (q : E.Q) : Prop :=
  ∃ a B x y' v, a ∉ D ∪ B ∧ Disjoint B D ∧ Path M d y B x y' ∧ Join y' (hdl W a Q) v ∧
    o.seen (sys M sem E) (insert a (D ∪ B), park σ t a Q c (r a x) pc v, q)

include hW hI hP hE hsem in
theorem past_left (hD : D₀ ⊆ D) (ht : Total M D₀ d y) (hc : pc ∈ sem P) (hj : Join pc y p)
    (hw : Waiting M sem E t (spawn P Q c fun a => Tree.bind d (r a)) p (D, σ, q)) :
    o.seen U (D, σ, q) ↔ pastEnd M sem o Q c d r pc y D σ t q := by
  constructor
  · intro ho
    obtain ⟨a, pc', y', v, ha, hp, hc', hj', hh, ho'⟩ := front_fork hW hI hP hE hsem hw ho
    obtain ⟨he, he'⟩ := split_unique hp hc hj hc' hj'
    subst pc'; subst y'
    have hs := (Ahead.mk (M := M) hw.known ha hw.val hp hc hj hh).step hw.good.fits
    have hw' := wait_after hW hw (Sys.Reach.step hs) (s := t) (FMap.val_insert_self _ _ _)
    obtain ⟨B, x, y', v', hx, hj', hd, ho''⟩ :=
      ht.front hW hI hP hE hsem (hD.trans (Finset.subset_insert _ _)) hh hw' ho'
    obtain ⟨hab, hd'⟩ := Finset.disjoint_insert_right.mp hd
    refine ⟨a, B, x, y', v', by simpa using And.intro ha hab, hd', hx, hj', ?_⟩
    simpa only [set_park, Finset.insert_union] using ho''
  · rintro ⟨a, B, x, y', v, ha, hd, hx, hj', ho⟩
    have ha' : a ∉ D := fun hm => ha (Finset.mem_union_left _ hm)
    have hd' : Disjoint B (insert a D) := Finset.disjoint_insert_right.mpr
      ⟨fun hm => ha (Finset.mem_union_right _ hm), hd⟩
    obtain ⟨v₀, hh⟩ := handle_join (Cfg.supports_thr hw.known.pool hw.val).2.2 ha' hj Q
    have hp := ((hw.good.safe _ _ _ hw.val).unfold.fork P Q _ rfl).1
    have hs := (Ahead.mk (M := M) hw.known ha' hw.val hp hc hj hh).step hw.good.fits
    have hw' := wait_after hW hw (Sys.Reach.step hs) (s := t) (FMap.val_insert_self _ _ _)
    have hr := hx.reaches hW hI hh hj' hd' hw'
    simp only [set_park, Finset.insert_union] at hr
    exact Obs.pre ((Sys.Reach.step hs).trans hr) ho

include hW hI hP hE hsem in
theorem past_right (hD : D₀ ⊆ D) (ht : Total M D₀ d y) (hc : pc ∈ sem P) (hj : Join pc y p)
    (hw : Waiting M sem E t (Tree.bind d fun x => spawn P Q c fun a => r a x) p (D, σ, q)) :
    o.seen U (D, σ, q) ↔ pastEnd M sem o Q c d r pc y D σ t q := by
  constructor
  · intro ho
    obtain ⟨B, x, y', p', hx, hj', hd, ho'⟩ := ht.front hW hI hP hE hsem hD (join_comm hj) hw ho
    have hr := hx.reaches hW hI (join_comm hj) hj' hd hw
    have hw' := wait_after hW hw hr (s := t) (FMap.val_insert_self _ _ _)
    obtain ⟨a, pc', y'', v, ha, hp, hc', hj'', hh, ho''⟩ := front_fork hW hI hP hE hsem hw' ho'
    obtain ⟨he, he'⟩ := split_unique hp hc (join_comm hj') hc' hj''
    subst pc'; subst y''
    exact ⟨a, B, x, y', v, ha, hd, hx, hh, by simpa only [park_set] using ho''⟩
  · rintro ⟨a, B, x, y', v, ha, hd, hx, hj', ho⟩
    obtain ⟨p', he, hr⟩ := hx.run hW hI (join_comm hj) hd hw
    have hw' := wait_after hW hw hr.reach (s := t) (FMap.val_insert_self _ _ _)
    have hp := ((hw'.good.safe _ _ _ hw'.val).unfold.fork P Q _ rfl).1
    have hs := (Ahead.mk (M := M) hw'.known ha hw'.val hp hc (join_comm he) hj').step hw'.good.fits
    simp only [park_set] at hs
    exact Obs.pre (hr.reach.trans (Sys.Reach.step hs)) ho

theorem equiv_of_seen {e f : Thread} (hl : SafeRet M sem D₀ e p) (hr : SafeRet M sem D₀ f p)
    (h : ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (t : 𝔸)
      (σ : Cfg 𝔸 S W Fml X) (q : E.Q) (o : Obs S E), D₀ ⊆ D →
      Waiting M sem E t e p (D, σ.setThr t e p, q) → Waiting M sem E t f p (D, σ.setThr t f p, q) →
      (o.seen (sys M sem E) (D, σ.setThr t e p, q) ↔ o.seen (sys M sem E) (D, σ.setThr t f p, q))) :
    Equiv M sem D₀ e f p := by
  have he (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] D q t T tok (hd : D₀ ⊆ D)
      (hk : Start E D T t p tok q) (hf : Fits sem (Cfg.one T t e p tok) (E.part q)) (o : Obs S E) :
      o.seen (sys M sem E) (D, Cfg.one T t e p tok, q) ↔
        o.seen (sys M sem E) (D, Cfg.one T t f p tok, q) := by
    have hx := h E D t (Cfg.one T t e p tok) q o hd
    have hfset : (Cfg.one T t e p tok).setThr t f p = Cfg.one T t f p tok := by
      simp only [Cfg.one, Cfg.setThr, fmap_single_insert]
    rw [Cfg.one_setThr, hfset] at hx
    exact hx ⟨hk.known (hl.supports.mono hd), (hl.mono hd).good_one hf, FMap.val_single_self _ _⟩
      ⟨hk.known (hr.supports.mono hd), (hr.mono hd).good_one (fits_one_iff.mp hf), FMap.val_single_self _ _⟩
  refine ⟨⟨hl, hr, showsLe_iff.mpr ?_⟩, ⟨hr, hl, showsLe_iff.mpr ?_⟩⟩
  · intro E _ D q t T tok hd hk hf
    have hh := he E D q t T tok hd hk hf
    exact ⟨fun σ q => (hh (.ends σ q)).mp, fun q => (hh (.covers q)).mp, fun q => (hh (.divAt q)).mp,
      (hh .infs).mp⟩
  · intro E _ D q t T tok hd hk hf
    have hh := he E D q t T tok hd hk (fits_one_iff.mpr hf)
    exact ⟨fun σ q => (hh (.ends σ q)).mpr, fun q => (hh (.covers q)).mpr, fun q => (hh (.divAt q)).mpr,
      (hh .infs).mpr⟩

include hW hI hP hE hsem in
theorem past (ht : Total M D₀ d y) (hc : pc ∈ sem P) (hj : Join pc y p)
    (hl : SafeRet M sem D₀ (spawn P Q c fun a => Tree.bind d (r a)) p)
    (hr : SafeRet M sem D₀ (Tree.bind d fun x => spawn P Q c fun a => r a x) p) :
    Equiv M sem D₀ (spawn P Q c fun a => Tree.bind d (r a))
      (Tree.bind d fun x => spawn P Q c fun a => r a x) p := by
  refine equiv_of_seen hl hr ?_
  intro E _ D t σ q o hd hw hw'
  rw [past_left hW hI hP hE hsem hd ht hc hj hw, past_right hW hI hP hE hsem hd ht hc hj hw']
  simp only [pastEnd, park_set]

end SSA.Pool.ThreadLaws
