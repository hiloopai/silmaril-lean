module

public import Silmaril.Proofs.SSA.ThreadLaws.Parked
public import Silmaril.Proofs.SSA.ThreadLaws.Rename

/-! Exchanging two precise, safe forks on Neel Krishnaswami's SSA pools. -/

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

variable (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))

local notation "U" => sys M sem E

theorem Ahead.unique {v : State} (h : Ahead M sem E t a (D, σ, q) v)
    (hs : Step M sem σ (E.part q) t {a} {a} τ) : v = (insert a D, τ, q) := by
  cases h with
  | @mk _ _ _ P Q c r p pc pp p' hk ha ht hP hc hj hh =>
    obtain ⟨xc, xp, x', _, b, T, he, _, _, hxc, hxj, _, _, hact, _, _, rfl⟩ := hs.fork_inv ht
    obtain rfl : a = b := Finset.singleton_inj.mp he
    obtain ⟨_, hxh, rfl⟩ := hact.fork_inv
    obtain rfl : xc = pc := hP _ _ _ hxc hc (Sub.of_join_left hxj) (Sub.of_join_left hj)
    obtain rfl : xp = pp := join_cancel (join_comm hxj) (join_comm hj)
    obtain rfl : x' = p' := join_func hxh hh
    rfl

include hE hsem in
theorem Ahead.catchUp {v : State} {B N : Finset 𝔸} {z : Resource}
    (h : Ahead M sem E t a (D, σ, q) v) (hf : FitsAt sem σ (E.part q) z)
    (hs : Step M sem σ (E.part q) t B N τ) (hd : Disjoint B (D ∪ supp z.1)) :
    ∃ π : FinPerm 𝔸, Fix D π ∧ D ⊆ v.1 ∧ stSmul π (D ∪ N ∪ supp z.1, τ, q) = v := by
  have h' := h
  cases h' with
  | mk hk ha ht _ _ _ _ =>
    obtain ⟨_, _, _, _, b, _, rfl, rfl, _⟩ := hs.fork_inv ht
    have hb : b ∉ D := fun hm => Finset.disjoint_left.mp hd (Finset.mem_singleton_self _)
      (Finset.mem_union_left _ hm)
    let π := FinPerm.swap b a
    have hp : Fix D π := fun x hx =>
      FinPerm.swap_apply_of_ne_of_ne (fun e => hb (e ▸ hx)) (fun e => ha (e ▸ hx))
    have he : ({b} : Finset 𝔸).map π.toEmbedding = {a} := by simp [π]
    have hs' := hs.smul hE hsem π
    rw [hk.pool π hp, ← hk.env.part π hp, hk.state π hp, hp t (Cfg.supports_thr hk.pool ht).1,
      he] at hs'
    refine ⟨π, hp, Finset.subset_insert _ _, ?_⟩
    rw [h.unique hs']
    rw [Finset.union_right_comm D {b}, Finset.union_eq_left.mpr (hk.supp_whole hf),
      stSmul, Finset.map_union, FinPerm.map_eq_of_fixes hp, he, hk.state π hp, Finset.union_singleton]

noncomputable abbrev two (P Q P' Q' : Fml) (c d : Thread) (r : 𝔸 → 𝔸 → Thread) :=
  spawn P Q c fun a => spawn P' Q' d (r a)

/-- Final table, threads and tokens after two consecutive forks. -/
def both (σ : Cfg 𝔸 S W Fml X) (t a b : 𝔸) (Q Q' : Fml)
    (c d k : Thread) (x y w : Resource) : Cfg 𝔸 S W Fml X :=
  ⟨(σ.toTbl.thIns a (Q, .running)).thIns b (Q', .running),
    ((σ.pool.insert a (c, x)).insert b (d, y)).insert t (k, w),
    (σ.tok.insert a Q).insert b Q', σ.out, σ.rest⟩

variable {P Q P' Q' : Fml} {c d : Tree (thrSigF 𝔸 Fml S).R X}
  {r : 𝔸 → 𝔸 → Tree (thrSigF 𝔸 Fml S).R X} {b : 𝔸}
  {p x y w z₁ z₂ : Part 𝔸 W Fml}

include hW in
theorem two_steps {D₀ : Finset 𝔸} (hD : D₀ ⊆ D) (hk : Known E D σ q)
    (hf : Fits sem σ (E.part q)) (ha : a ∉ D) (hb : b ∉ insert a D)
    (ht : σ.pool.val t = some (two P Q P' Q' c d r, p))
    (hs : SafeRet M sem D₀ (two P Q P' Q' c d r) p)
    (hj₁ : Join p (hdl W a Q) z₁) (hj₂ : Join z₁ (hdl W b Q') z₂) :
    ∃ v x y w xy, Precise sem P ∧ x ∈ sem P ∧ y ∈ sem P' ∧ Join x y xy ∧ Join xy w z₂ ∧
      Ahead M sem E t a (D, σ, q) v ∧
      Ahead M sem E t b v (insert b (insert a D), both σ t a b Q Q' c d (r a b) x y w, q) := by
  obtain ⟨hP, x, pp, hx, hj, hs₁⟩ := hs.unfold.fork P Q _ rfl
  obtain ⟨p₁, hh, hxj⟩ := join_assoc hj hj₁
  have hs' := (hs₁ a (fun hm => ha (hD hm))).2 p₁ hh
  obtain ⟨hP', y, pp', hy, hj', _⟩ := hs'.unfold.fork P' Q' _ rfl
  obtain ⟨xy, hxy, hrest⟩ := join_assoc' hxj hj'
  obtain ⟨w, hwh, hw⟩ := join_assoc hrest hj₂
  have h₁ := Ahead.mk (M := M) hk ha ht hP hx hj hh
  have hk' := Known.step hW (s := (D, σ, q)) hk (h₁.step hf)
  let v := park σ t a Q c (spawn P' Q' d (r a)) x p₁
  have ht' : v.pool.val t = some (spawn P' Q' d (r a), p₁) := FMap.val_insert_self _ _ _
  have h₂ := Ahead.mk (M := M) hk' hb ht' hP' hy hj' hwh
  refine ⟨_, x, y, w, xy, hP, hx, hy, hxy, hw, h₁, ?_⟩
  simpa only [v, park, Cfg.setThr, Cfg.withTbl, Cfg.setTok, FMap.insert_insert_mid, both] using h₂

variable {tbl : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
  {rest : Part 𝔸 W Fml}

abbrev solo (tbl : Tbl 𝔸 W Fml) (tk : FMap 𝔸 Fml) (out : FMap 𝔸 (X × Resource))
    (rest : Resource) (t : 𝔸) (p : Resource) (e : Thread) : Cfg 𝔸 S W Fml X :=
  ⟨tbl, FMap.single t (e, p), tk, out, rest⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem both_flip (h : a ≠ b) (ha : a ≠ t) (hb : b ≠ t) (e f k : Thread) :
    both (solo tbl tk out rest t p e) t a b Q Q' c d k x y w =
      both (solo tbl tk out rest t p f) t b a Q' Q d c k y x w := by
  simp only [both]
  rw [Tbl.thIns_comm h, fmap_insert_comm tk h, fmap_insert_comm _ h]
  simp only [fmap_insert_comm _ ha, fmap_insert_comm _ hb, fmap_single_insert]

theorem Ahead.fits {u v : State} (h : Ahead M sem E t a u v)
    (hf : Fits sem u.2.1 (E.part u.2.2)) : Fits sem v.2.1 (E.part v.2.2) := by
  obtain ⟨D, σ, q⟩ := u
  cases h.step hf with
  | mk _ hs _ => exact hs.fits hf

/-- Exchange only starts before either child runs. Both safety premises are used. -/
inductive Exchange (M : Machine 𝔸 S W) (sem : Fml → Set Resource) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) → (Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) → Prop where
  | same (u : (Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q)) : Exchange M sem E 0 u u
  | ahead {t a : 𝔸} {u v : (Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q)} : Ahead M sem E t a u v → Exchange M sem E 1 u v
  | before {D₀ D : Finset 𝔸} {q : E.Q} {t : 𝔸} {p : Resource}
      {tbl : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Resource)} {rest : Resource}
      {P Q P' Q' : Fml} {c d : Thread} {r : 𝔸 → 𝔸 → Thread} :
      D₀ ⊆ D → SafeRet M sem D₀ (two P Q P' Q' c d r) p →
      SafeRet M sem D₀ (two P' Q' P Q d c (fun b a => r a b)) p →
      Known E D (solo tbl tk out rest t p (two P Q P' Q' c d r)) q →
      Known E D (solo tbl tk out rest t p (two P' Q' P Q d c (fun b a => r a b))) q →
      Exchange M sem E 0 (D, solo tbl tk out rest t p (two P Q P' Q' c d r), q)
        (D, solo tbl tk out rest t p (two P' Q' P Q d c (fun b a => r a b)), q)

include hW in
private theorem first_step {D₀ : Finset 𝔸} (hD : D₀ ⊆ D)
    (hs : SafeRet M sem D₀ (two P Q P' Q' c d r) p)
    (hs' : SafeRet M sem D₀ (two P' Q' P Q d c (fun b a => r a b)) p)
    (hk : Known E D (solo tbl tk out rest t p (two P Q P' Q' c d r)) q)
    (hk' : Known E D (solo tbl tk out rest t p (two P' Q' P Q d c (fun b a => r a b))) q)
    {u' : State} (hst : (U).step (D, solo tbl tk out rest t p (two P Q P' Q' c d r), q) u') :
    ∃ v v', (U).step (D, solo tbl tk out rest t p (two P' Q' P Q d c (fun b a => r a b)), q) v ∧
      (U).step v v' ∧ Exchange M sem E 1 u' v' := by
  let e := two P Q P' Q' c d r
  let f := two P' Q' P Q d c (fun b a => r a b)
  let σ := solo tbl tk out rest t p e
  let τ := solo tbl tk out rest t p f
  have ht : σ.pool.val t = some (e, p) := FMap.val_single_self _ _
  have ht' : τ.pool.val t = some (f, p) := FMap.val_single_self _ _
  cases hst with
  | @mk _ _ σ₁ _ s B N z hf hstep hd =>
    have he : s = t := by simpa [solo] using hstep.mem_pool
    subst s
    obtain ⟨_, _, _, _, a, _, rfl, rfl, _⟩ := hstep.fork_inv ht
    have ha : a ∉ D := fun hm => Finset.disjoint_left.mp hd (Finset.mem_singleton_self _)
      (Finset.mem_union_left _ hm)
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert a D)
    have hb' : b ∉ D := fun hm => hb (Finset.mem_insert_of_mem hm)
    have hba : b ≠ a := fun e => hb (e ▸ Finset.mem_insert_self _ _)
    have ha' : a ∉ insert b D := by simp [hba.symm, ha]
    obtain ⟨htD, _, hp⟩ := Cfg.supports_thr hk.pool ht
    have hpa : a ∉ p.2.1.dom := fun hm => ha (handle_dom hp hm)
    have hpb : b ∉ p.2.1.dom := fun hm => hb' (handle_dom hp hm)
    have ja := join_hdl_of_not_mem Q hpa
    have jb := join_hdl_of_not_mem (z := (p.1, p.2.1.insert a ⟨Q⟩, p.2.2)) Q'
      (a := b) (by simp [hpb, hba])
    obtain ⟨_, jh, jtot⟩ := join_assoc ja jb
    obtain ⟨_, jb', ja'⟩ := join_assoc' jtot (join_comm jh)
    have hf' := (prel_one tbl t e f p tk out rest).fitsAt hf
    obtain ⟨u, x, y, w, xy, hP, hx, hy, hxy, hw, hu, hu'⟩ :=
      two_steps hW hD hk ⟨_, hf⟩ ha hb ht hs ja jb
    obtain ⟨v, y', x', w', yx, hP', hy', hx', hyx, hw', hv, hv'⟩ :=
      two_steps hW hD hk' ⟨_, hf'⟩ hb' ha' ht' hs' jb' ja'
    obtain rfl : x' = x := hP _ _ _ hx' hx
      ((Sub.of_join_right hyx).trans (Sub.of_join_left hw')) ((Sub.of_join_left hxy).trans (Sub.of_join_left hw))
    obtain rfl : y' = y := hP' _ _ _ hy' hy
      ((Sub.of_join_left hyx).trans (Sub.of_join_left hw')) ((Sub.of_join_right hxy).trans (Sub.of_join_left hw))
    obtain rfl : yx = xy := join_func (join_comm hyx) hxy
    obtain rfl : w' = w := join_cancel (join_comm hw') (join_comm hw)
    have hvstep := hv.step ⟨_, hf'⟩
    have hvstep' := hv'.step (hv.fits ⟨_, hf'⟩)
    refine ⟨v, _, hvstep, hvstep', ?_⟩
    rw [hu.unique hstep] at hu'
    rw [Finset.union_right_comm D {a}, Finset.union_eq_left.mpr (hk.supp_whole hf), Finset.union_singleton,
      Finset.insert_comm a b, both_flip hba (fun e => hb' (e ▸ htD)) (fun e => ha (e ▸ htD)) f e]
    exact .ahead hu'

theorem Ahead.known {u v : State} (h : Ahead M sem E t a u v) :
    Known E u.1 u.2.1 u.2.2 ∧ a ∉ u.1 := by
  cases h with
  | mk hk ha _ _ _ _ _ => exact ⟨hk, ha⟩

local notation "R" => Exchange M sem E

include hW hE hsem in
private theorem parked_step {u v u' : State} (h : Ahead M sem E t a u v)
    (hs : (U).step u u') (ha : a ∉ u'.1) :
    (∃ v', (U).step v v' ∧ Ren u.1 R 1 u' v') ∨ Ren u.1 R 0 u' v := by
  cases hs with
  | @mk D σ τ q s B N z hf hs hd =>
    by_cases he : s = t
    · subst s
      obtain ⟨π, hp, hD, he⟩ := h.catchUp hE hsem hf hs hd
      right
      refine ⟨π, hp, ?_⟩
      rw [he]
      exact ⟨hD, .same v⟩
    · obtain ⟨v', hv, ha'⟩ := h.other hW hf hs hd he ha
      exact .inl ⟨v', hv, ren_refl (.ahead ha') (Finset.subset_union_left.trans Finset.subset_union_left)⟩

include hW hE hsem in
theorem exchange_isim (hN : E.Named D) : (U).ISim U (Ren D R) := by
  apply ren_isim hE hsem hN
  · intro n u v u' hr hs
    have hD : u.1 ⊆ u'.1 := by cases hs; exact Finset.subset_union_left.trans Finset.subset_union_left
    cases hr with
    | same => exact .inl ⟨0, u', u', hs, .refl, ren_refl (.same u') hD⟩
    | before hd hl hr hk hk' =>
      obtain ⟨v₁, v', hv, hv', hr'⟩ := first_step hW hd hl hr hk hk' hs
      exact .inl ⟨1, v₁, v', hv, .single hv', ren_refl hr' hD⟩
    | ahead h =>
      obtain ⟨hk, ha⟩ := h.known
      obtain ⟨π, hp, hav⟩ := avoid u' ha
      obtain ⟨_, hx, rfl⟩ := (sys_smul hE hsem hk.env hp).step _ _ _ rfl hs
      rw [state_fixed hk hp] at hx
      rcases parked_step hW hE hsem h hx hav with ⟨v', hv, hr'⟩ | hr'
      · exact .inl ⟨1, v', v', hv, .refl, ren_trans hp subset_rfl hr'⟩
      · exact .inr ⟨0, Nat.zero_lt_succ _, ren_trans hp subset_rfl hr'⟩
  · intro n u v mark u' hr hm
    have hD : u.1 ⊆ u'.1 := by cases hm; exact Finset.subset_union_left.trans Finset.subset_union_left
    cases hr with
    | same => exact ⟨0, u', hm, ren_refl (.same u') hD⟩
    | @before D₀ D q t p T tk out rest P Q P' Q' c d r hd hl hr hk hk' =>
      let e := two P Q P' Q' c d r
      let f := two P' Q' P Q d c (fun b a => r a b)
      have hk₁ := Known.move (s := (D, solo T tk out rest t p e, q)) hk hm
      cases hm with
      | mk hf hm hmv hf₁ hb =>
        obtain ⟨T₁, tk₁, out₁, rfl, _, hmv'⟩ := hmv.one f
        have hf' := (prel_one T t e f p tk out rest).fitsAt hf
        obtain ⟨z₁, hz₁⟩ := hf₁
        have hf₁' := (prel_one T₁ t e f p tk₁ out₁ rest).fitsAt hz₁
        have hm' := EMove.mk (mv := fun q B N l q' => E.move q B N l mark q') hf' hm hmv' ⟨_, hf₁'⟩ hb
        have hk₁' := Known.move (M := M) (s := (D, solo T tk out rest t p f, q)) hk' hm'
        exact ⟨0, _, hm', ren_refl (.before (hd.trans hD) hl hr hk₁ hk₁') hD⟩
    | ahead h =>
      obtain ⟨hk, ha⟩ := h.known
      obtain ⟨π, hp, hav⟩ := avoid u' ha
      have hx := EMove.smul hsem π (hk.env.part π hp)
        (fun q B N l q' he => hk.env.move π hp q B N l mark q' he) hm
      rw [state_fixed hk hp] at hx
      obtain ⟨v', hv, hr'⟩ := h.move hx hav
      exact ⟨1, v', hv, π, hp, FinPerm.subset_map_of_fixes hp hD, .ahead hr'⟩
  · intro n u v hr hb
    cases hr with
    | same => exact ⟨_, .refl, hb⟩
    | before => exact (one_not_atBot hb).elim
    | @ahead t a _ _ h =>
      cases h with
      | @mk _ _ _ _ _ _ _ _ _ _ _ hk ha ht _ _ _ _ =>
        obtain ⟨s, p, hb⟩ := hb
        have hsa : s ≠ a := fun e => ha (e ▸ (Cfg.supports_thr hk.pool hb).1)
        refine ⟨_, .refl, s, p, ?_⟩
        apply (FMap.val_insert_of_ne _ ?_ _).trans ((FMap.val_insert_of_ne _ hsa _).trans hb)
        rintro rfl
        exact Tree.bot_ne_node _ _ (congrArg Prod.fst (Option.some.inj (hb.symm.trans ht)))

theorem Exchange.obs {u v : State} {n : ℕ} (h : Exchange M sem E n u v) :
    v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1) := by
  cases h with
  | same => exact ⟨rfl, fun _ => rfl⟩
  | before => simp [solo]
  | ahead h =>
    cases h with
    | mk _ _ ht _ _ _ _ =>
      refine ⟨rfl, fun he => ?_⟩
      have hm := FMap.mem_dom_of_eq_some ht
      simp only at he
      rw [he] at hm
      exact (Finset.notMem_empty _ hm).elim

include hW hE hsem in
theorem exchange_le (hs : SafeRet M sem D (two P Q P' Q' c d r) p)
    (hs' : SafeRet M sem D (two P' Q' P Q d c (fun b a => r a b)) p) :
    Le M sem D (two P Q P' Q' c d r) (two P' Q' P Q d c (fun b a => r a b)) p := by
  refine ⟨hs, hs', showsLe_iff.mpr ?_⟩
  intro E _ D' q t T o hD hK _
  have hk := hK.known (hs.supports.mono hD)
  have hk' := hK.known (hs'.supports.mono hD)
  exact poolLe_ren hE hsem (exchange_isim hW hE hsem hK.env)
    (fun _ _ _ h => h.obs) (.before hD hs hs' hk hk') hk'

end SSA.Pool.ThreadLaws
