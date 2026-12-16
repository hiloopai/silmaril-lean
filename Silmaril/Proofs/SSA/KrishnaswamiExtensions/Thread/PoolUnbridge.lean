module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnbridge.lean
   Adapted from revision dc2923236a7349a66e9b3a9670d6590f23c112b5.
   See NOTICES/KrishnaswamiSSA for attribution. -/

public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace BigJoin

variable {L : Type*} [SepAlg L] {ι : Type*} [DecidableEq ι] {f : ι → L} {s : Finset ι}
  {i j : ι} {x : L}

theorem proof_eq_emp (h0 : ∀ k ∈ s, f k = emp) (hx : BigJoin f s x) : x = emp := by
  induction hx with
  | empty => rfl
  | @insert i s r x hi _ hj ih =>
    obtain rfl := ih fun k hk => h0 k (Finset.mem_insert_of_mem hk)
    rw [h0 i (Finset.mem_insert_self i s)] at hj
    exact join_func hj (join_emp _)

theorem proof_of_emp (h0 : ∀ k ∈ s, f k = emp) : BigJoin f s emp := by
  induction s using Finset.induction_on with
  | empty => exact BigJoin.empty
  | insert a s ha ih =>
    refine BigJoin.insert ha (ih fun k hk => h0 k (Finset.mem_insert_of_mem hk)) ?_
    rw [h0 a (Finset.mem_insert_self a s)]
    exact join_emp _

theorem proof_eq_of_emp (hi : i ∈ s) (h0 : ∀ k ∈ s, k ≠ i → f k = emp) (hx : BigJoin f s x) :
    x = f i := by
  obtain ⟨r, hr, hj⟩ := hx.take hi
  obtain rfl := hr.proof_eq_emp fun k hk =>
    h0 k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
  exact join_func hj (join_emp _)

theorem proof_join_of_emp (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (h0 : ∀ k ∈ s, k ≠ i → k ≠ j → f k = emp) (hx : BigJoin f s x) : Join (f i) (f j) x := by
  obtain ⟨r, hr, hjn⟩ := hx.take hi
  obtain rfl := hr.proof_eq_of_emp (Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩) fun k hk hkj =>
    h0 k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk) hkj
  exact hjn

end BigJoin

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem FitsAt.proof_fst_join {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {i : Slot 𝔸}
    (hF : FitsAt sem σ g z) (hi : i ∈ σ.slots) (hie : i ≠ .env)
    (h0 : ∀ j, j ≠ i → j ≠ .env → (σ.part g j).1 = emp) : Join (σ.part g i).1 g.1 z.1 :=
  BigJoin.proof_join_of_emp (f := fun j => (σ.part g j).1) (i := i) (j := .env) hi Cfg.env_mem_slots hie
    (fun j _ hji hje => h0 j hji hje)
    (BigJoin.map (L' := W) (fun p : Part 𝔸 W Fml => p.1) rfl (fun _ _ _ h => h.1) hF.prod)

theorem proof_bigJoin_erase_fst {σ : Cfg 𝔸 S W Fml X} {g e : Part 𝔸 W Fml} {i : Slot 𝔸}
    (hie : i ≠ .env) (he : BigJoin (σ.part g) (σ.slots.erase i) e)
    (h0 : ∀ j, j ≠ i → j ≠ .env → (σ.part g j).1 = emp) : e.1 = g.1 :=
  BigJoin.proof_eq_of_emp (f := fun j => (σ.part g j).1) (i := .env)
    (Finset.mem_erase.2 ⟨Ne.symm hie, Cfg.env_mem_slots⟩)
    (fun j hj hje => h0 j (Finset.ne_of_mem_erase hj) hje)
    (BigJoin.map (L' := W) (fun p : Part 𝔸 W Fml => p.1) rfl (fun _ _ _ h => h.1) he)

theorem proof_optTok_fst (t : 𝔸) (o : Option Fml) : (optTok W t o).1 = emp := by
  cases o <;> rfl

section Shapes

variable {T : Tbl 𝔸 W Fml} {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml}
  {o : Option Fml} {x : X}

theorem Cfg.proof_one_dropThr_putOut (T : Tbl 𝔸 W Fml) (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p p' : Part 𝔸 W Fml) (o : Option Fml) (x : X) :
    ((Cfg.one T t c p o : Cfg 𝔸 S W Fml X).dropThr t).putOut t x p' = Cfg.oneRet T t x p' o := by
  have h1 : (FMap.single t (c, p)).erase t = FMap.empty := FMap.ext_val (funext fun k => by
    by_cases hk : k = t <;> simp [hk])
  have h2 : (FMap.empty : FMap 𝔸 (X × Part 𝔸 W Fml)).insert t (x, p') = FMap.single t (x, p') :=
    FMap.ext_val (funext fun k => by by_cases hk : k = t <;> simp [hk])
  show (⟨T, (FMap.single t (c, p)).erase t, tokOne t o, (FMap.empty).insert t (x, p'), emp⟩ :
    Cfg 𝔸 S W Fml X) = ⟨T, FMap.empty, tokOne t o, FMap.single t (x, p'), emp⟩
  rw [h1, h2]

variable {g z e : Part 𝔸 W Fml} {h : W} {k : Tok 𝔸 Fml}

theorem Cfg.proof_one_part_fst {j : Slot 𝔸} (hj : j ≠ .thr t) (he : j ≠ .env) :
    ((Cfg.one Tbl.nil t c p o : Cfg 𝔸 S W Fml X).part g j).1 = emp := by
  cases j with
  | thr a =>
    have hat : a ≠ t := fun e => hj (by rw [e])
    show ((((FMap.single t (c, p)).val a).map Prod.snd).getD emp).1 = emp
    rw [FMap.val_single_of_ne hat]
    rfl
  | tok a => exact proof_optTok_fst a _
  | lock ℓ => rfl
  | ent a => rfl
  | out a => rfl
  | rest => rfl
  | env => exact (he rfl).elim

theorem Cfg.proof_oneRet_part_fst {j : Slot 𝔸} (hj : j ≠ .out t) (he : j ≠ .env) :
    ((Cfg.oneRet Tbl.nil t x p o : Cfg 𝔸 S W Fml X).part g j).1 = emp := by
  cases j with
  | thr a => rfl
  | tok a => exact proof_optTok_fst a _
  | lock ℓ => rfl
  | ent a => rfl
  | out a =>
    have hat : a ≠ t := fun e => hj (by rw [e])
    show ((((FMap.single t (x, p)).val a).map Prod.snd).getD emp).1 = emp
    rw [FMap.val_single_of_ne hat]
    rfl
  | rest => rfl
  | env => exact (he rfl).elim

theorem proof_fitsAt_one_fst (hF : FitsAt sem (Cfg.one Tbl.nil t c (h, k) o) g z) : Join h g.1 z.1 := by
  have h1 := hF.proof_fst_join (i := .thr t)
    (Cfg.thr_mem_slots.2 (show t ∈ ({t} : Finset 𝔸) from Finset.mem_singleton_self t))
    (by simp) fun j hj he => Cfg.proof_one_part_fst hj he
  rwa [Cfg.part_thr_of (e := (c, (h, k))) (FMap.val_single_self _ _)] at h1

theorem proof_fitsAt_oneRet_fst
    (hF : FitsAt sem (Cfg.oneRet Tbl.nil t x (h, k) o : Cfg 𝔸 S W Fml X) g z) :
    Join h g.1 z.1 := by
  have h1 := hF.proof_fst_join (i := .out t)
    (Cfg.out_mem_slots.2 (show t ∈ ({t} : Finset 𝔸) from Finset.mem_singleton_self t))
    (by simp) fun j hj he => Cfg.proof_oneRet_part_fst hj he
  rwa [Cfg.part_out_of (e := (x, (h, k))) (FMap.val_single_self _ _)] at h1

theorem proof_fitsAt_one {f w : W} (hj : Join h f w) :
    FitsAt sem (Cfg.one Tbl.nil t c ((h, emp) : Part 𝔸 W Fml) o : Cfg 𝔸 S W Fml X)
      ((f, emp) : Part 𝔸 W Fml) ((w, (optTok W t o).2) : Part 𝔸 W Fml) := by
  set σ : Cfg 𝔸 S W Fml X := Cfg.one Tbl.nil t c ((h, emp) : Part 𝔸 W Fml) o with hσ
  set g : Part 𝔸 W Fml := (f, emp) with hg
  have hthr : Slot.thr t ∈ σ.slots :=
    Cfg.thr_mem_slots.2 (show t ∈ ({t} : Finset 𝔸) from Finset.mem_singleton_self t)
  have hpt : σ.part g (.thr t) = (h, emp) :=
    Cfg.part_thr_of (e := (c, (h, emp))) (FMap.val_single_self _ _)
  -- the parts beside the thread, its run token and the environment are units
  have hunit : ∀ j : Slot 𝔸, j ≠ .env → j ≠ .thr t → j ≠ .tok t → σ.part g j = emp := by
    intro j h1 h2 h3
    cases j with
    | thr a =>
      have hat : a ≠ t := fun e => h2 (by rw [e])
      show (((FMap.single t (c, ((h, emp) : Part 𝔸 W Fml))).val a).map Prod.snd).getD emp = emp
      rw [FMap.val_single_of_ne hat]
      rfl
    | tok a =>
      have hat : a ≠ t := fun e => h3 (by rw [e])
      show optTok W a ((tokOne t o).val a) = emp
      rw [tokOne_val_of_ne hat]
      rfl
    | lock ℓ => rfl
    | ent a => rfl
    | out a => rfl
    | rest => rfl
    | env => exact (h1 rfl).elim
  -- the product of the parts beside the thread and the environment is the run token
  have htok : BigJoin (σ.part g) ((σ.slots.erase .env).erase (.thr t)) (optTok W t o) := by
    cases o with
    | none =>
      refine BigJoin.proof_of_emp fun j hj => ?_
      have h2 := Finset.ne_of_mem_erase hj
      have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      cases j with
      | tok a =>
        have ha : a ∈ (tokOne t (none : Option Fml)).dom :=
          Cfg.tok_mem_slots.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
        exact (Finset.notMem_empty a ha).elim
      | thr a => exact hunit _ h1 h2 (by simp)
      | lock ℓ => rfl
      | ent a => rfl
      | out a => rfl
      | rest => rfl
      | env => exact (h1 rfl).elim
    | some Q =>
      have hmem : Slot.tok t ∈ (σ.slots.erase .env).erase (.thr t) :=
        Finset.mem_erase.2 ⟨by simp, Finset.mem_erase.2 ⟨by simp,
          Cfg.tok_mem_slots.2 (show t ∈ ({t} : Finset 𝔸) from Finset.mem_singleton_self t)⟩⟩
      refine BigJoin.of_take hmem (BigJoin.proof_of_emp fun j hj => ?_) ?_
      · exact hunit j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj)))
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
      · have e : σ.part g (.tok t) = optTok W t (some Q) := by
          show optTok W t ((tokOne t (some Q)).val t) = optTok W t (some Q)
          rw [tokOne_val_self]
        rw [e]
        exact join_emp _
  have hrest : BigJoin (σ.part g) (σ.slots.erase .env) ((h, (optTok W t o).2) : Part 𝔸 W Fml) := by
    refine BigJoin.of_take (Finset.mem_erase.2 ⟨by simp, hthr⟩) htok ?_
    rw [hpt]
    exact ⟨by rw [proof_optTok_fst]; exact join_emp h, join_comm (join_emp _)⟩
  refine ⟨BigJoin.of_take Cfg.env_mem_slots hrest ⟨join_comm hj, join_comm (join_emp _)⟩,
    ⟨fun a => ?_, fun ℓ => ?_, fun a Q hh => ?_, fun a Q p hh => ?_⟩,
    ⟨fun ℓ R r hh => ?_, fun a Q p hh => ?_, fun ℓ e hh => ?_⟩, ?_⟩
  · cases o <;> rfl
  · cases o <;> rfl
  · cases hh
  · cases hh
  · cases hh
  · cases hh
  · cases hh
  · show Disjoint _ (∅ : Finset 𝔸)
    exact Finset.disjoint_empty_right _

end Shapes

end Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]

theorem Env.Named.proof_pool {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W}
    [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G) : (E.pool Fml X).Named G where
  part π hπ q := by
    show ((E.frame (π • q), emp) : Part 𝔸 W Fml) = π • ((E.frame q, emp) : Part 𝔸 W Fml)
    exact Prod.ext (hN.frame π hπ q) (NomSepAlg.smul_emp π).symm
  move π hπ q B N l acc q' := by
    rintro ⟨hm, hNB, hl⟩
    subst hNB hl
    exact ⟨hN.move π hπ q _ acc q' hm, rfl, rfl⟩
  known q B N l acc q' := by
    rintro ⟨-, hNB, -⟩
    rw [hNB]
  made s q B N l acc q' hGs hq := by
    rintro ⟨hm, -, hl⟩
    subst hl
    exact ⟨(hN.made s q B acc q' hGs hq hm).mono
      (Finset.coe_subset.2 Finset.subset_union_left),
      Pool.MvLbl.supports_iff.2 (Finset.empty_subset _)⟩
  fresh q B N l acc q' := by
    rintro ⟨-, -, hl⟩
    subst hl
    exact Finset.empty_subset _

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] in
theorem Env.proof_log_smul (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (π : FinPerm 𝔸) (s : E.log.Q) :
    π • s = ((π • s.1 : E.Q), s.2.map π.toEmbedding) := rfl

omit [Infinite 𝔸] in
theorem Env.Named.proof_log {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    (hN : E.Named G) : E.log.Named G where
  frame π hπ s := hN.frame π hπ s.1
  move π hπ s N acc s' := by
    rintro ⟨hm, e⟩
    refine ⟨hN.move π hπ s.1 N acc s'.1 hm, ?_⟩
    show s'.2.map π.toEmbedding = s.2.map π.toEmbedding ∪ N.map π.toEmbedding
    rw [e, Finset.map_union]
  made s q N acc q' hGs hq := by
    rintro ⟨hm, e⟩ π hπ
    have h1 : (π • q.1 : E.Q) = q.1 := congrArg Prod.fst (hq π fun a ha =>
      hπ a (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 ha))))
    have h2 : q.2.map π.toEmbedding = q.2 := congrArg Prod.snd (hq π fun a ha =>
      hπ a (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 ha))))
    have h3 : N.map π.toEmbedding = N := FinPerm.map_eq_of_fixes fun a ha =>
      hπ a (Finset.mem_coe.2 (Finset.mem_union_right _ ha))
    rw [Env.proof_log_smul]
    refine Prod.ext (hN.made s q.1 N acc q'.1 hGs (fun ρ hρ => congrArg Prod.fst (hq ρ hρ)) hm π hπ)
      ?_
    show q'.2.map π.toEmbedding = q'.2
    rw [e, Finset.map_union, h2, h3]

namespace Machine

variable {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W}

theorem AExits.proof_log {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸}
    {x : X} (e : M.AExits E D c h q B N x h' q'') :
    ∀ N₀ : Finset 𝔸, M.AExits E.log D c h (q, N₀) B N x h' (q'', N₀ ∪ N) := by
  induction e with
  | ret D x h q =>
    intro N₀
    rw [Finset.union_empty]
    exact AExits.ret (E := E.log) D x h (q, N₀)
  | step hj hs hj' hdis _ ih => exact fun N₀ => AExits.step hj hs hj' hdis (ih N₀)
  | @move D c h w h'' q q' q'' B N N' x acc hm hj hdis hdh _ ih =>
    intro N₀
    have h1 := ih (N₀ ∪ N)
    rw [Finset.union_assoc] at h1
    exact AExits.move (E := E.log) (q := (q, N₀)) (q' := (q', N₀ ∪ N)) ⟨hm, rfl⟩ hj hdis hdh h1

theorem AExits.proof_of_log {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {s s' : E.log.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E.log D c h s B N x h' s') :
    M.AExits E D c h s.1 B N x h' s'.1 ∧ s'.2 = s.2 ∪ N := by
  induction e with
  | ret D x h q => exact ⟨AExits.ret D x h q.1, (Finset.union_empty _).symm⟩
  | step hj hs hj' hdis _ ih => exact ⟨AExits.step hj hs hj' hdis ih.1, ih.2⟩
  | @move D c h w h'' q q' q'' B N N' x acc hm hj hdis hdh _ ih =>
    refine ⟨AExits.move hm.1 hj hdis hdh ih.1, ?_⟩
    rw [ih.2, hm.2, Finset.union_assoc]

end Machine

end SSA
