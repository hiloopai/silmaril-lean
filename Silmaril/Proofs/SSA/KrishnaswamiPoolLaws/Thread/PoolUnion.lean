module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolUnion.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnion.lean
   Revision 0073283811a26494f0d9949b79fb87b73d97a6fe. See docs/ssa/ssa-v2/krishnaswami-pool-laws.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

section Sides

variable {σ σ₁ σ₂ τ₁ τ₂ : Cfg 𝔸 S W Fml X}

theorem Split.proof_left_or_left (hA : Split σ σ₁ σ₂) (hB : Split σ τ₁ τ₂)
    (hd : Disjoint (σ₂.pool.dom ∪ σ₂.out.dom) (τ₂.pool.dom ∪ τ₂.out.dom)) {s : 𝔸}
    {e : Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml} (hs : σ.pool.val s = some e) :
    σ₁.pool.val s = some e ∨ τ₁.pool.val s = some e := by
  rcases hA.pool.cases hs with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · rcases hB.pool.cases hs with ⟨h', -⟩ | ⟨h', -⟩
    · exact Or.inr h'
    · exact (Finset.disjoint_left.1 hd (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some h))
        (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some h'))).elim

theorem Split.proof_left_or_left_out (hA : Split σ σ₁ σ₂) (hB : Split σ τ₁ τ₂)
    (hd : Disjoint (σ₂.pool.dom ∪ σ₂.out.dom) (τ₂.pool.dom ∪ τ₂.out.dom)) {s : 𝔸}
    {e : X × Part 𝔸 W Fml} (hs : σ.out.val s = some e) :
    σ₁.out.val s = some e ∨ τ₁.out.val s = some e := by
  rcases hA.out.cases hs with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · rcases hB.out.cases hs with ⟨h', -⟩ | ⟨h', -⟩
    · exact Or.inr h'
    · exact (Finset.disjoint_left.1 hd (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some h))
        (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some h'))).elim

end Sides

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

section Union

variable {E : Env 𝔸 W Fml X}

theorem proof_right_thread {D : Finset 𝔸} {σ σ₁ σ₂ τ₁ τ₂ : Cfg 𝔸 S W Fml X} {g₂ : Part 𝔸 W Fml}
    {q : E.Q} (hA : Split σ σ₁ σ₂) (hB : Split σ τ₁ τ₂)
    (hd : Disjoint (σ₂.pool.dom ∪ σ₂.out.dom) (τ₂.pool.dom ∪ τ₂.out.dom))
    (hok : Ok M sem (E.beside M sem fun _ => False) (D, τ₁, (τ₂, g₂, q))) {s : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hs : σ₂.pool.val s = some (c, p)) :
    (∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X),
      c = Tree.node ⟨.inl k, v⟩ κ → M.step ⟨k, v⟩ p.1 ≠ none) ∧ Supports (↑D : Set 𝔸) c := by
  have hτ : τ₁.pool.val s = some (c, p) := by
    rcases hB.pool.cases (hA.pool.right hs) with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact (Finset.disjoint_left.1 hd (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hs))
        (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some h))).elim
  refine ⟨fun k v κ e => ?_, hok.sup s c p hτ⟩
  subst e
  exact not_thrFault_step (o := τ₁.tok.val s) fun hf => hok.nofault ⟨s, _, p, hτ, hf⟩

variable {PA PB : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q) → Prop}
  {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

theorem Both.proof_ok (hPA : ∀ v, PA v → Ok M sem (E.beside M sem fun _ => False) v)
    (hPB : ∀ v, PB v → Ok M sem (E.beside M sem fun _ => False) v)
    (h : Both M sem E PA PB u) : Ok M sem E u := by
  cases h with
  | @mk D σ σ₁ σ₂ τ₁ τ₂ g₁ g₂ q hJA hJB hA hB hd =>
    cases hJA with
    | mk hspA _ hfit _ _ =>
      cases hJB with
      | mk hspB _ _ _ _ =>
        have hokA := hPA _ hA.here
        have hokB := hPB _ hB.here
        refine ⟨hfit, ?_, fun t c p ht => ?_⟩
        · rintro ⟨t, c, p, ht, hf⟩
          rcases hspA.proof_left_or_left hspB hd ht with h | h
          · refine hokA.nofault ⟨t, c, p, h, ?_⟩
            rw [show σ₁.tok.val t = σ.tok.val t from hspA.tok_left (FMap.mem_dom_of_eq_some h)]
            exact hf
          · refine hokB.nofault ⟨t, c, p, h, ?_⟩
            rw [show τ₁.tok.val t = σ.tok.val t from hspB.tok_left (FMap.mem_dom_of_eq_some h)]
            exact hf
        · rcases hspA.proof_left_or_left hspB hd ht with h | h
          · exact hokA.sup t c p h
          · exact hokB.sup t c p h

theorem Both.proof_tr (hW : NomSepAlg.W1 𝔸 W)
    (hPA : ∀ v, PA v → Ok M sem (E.beside M sem fun _ => False) v)
    (hPB : ∀ v, PB v → Ok M sem (E.beside M sem fun _ => False) v)
    (h : Both M sem E PA PB u) (ht : (sys M sem E).tr u u') : Both M sem E PA PB u' := by
  have htr : ∀ {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)},
      (W3 M sem E).joined.tr v v' → (sys M sem (E.beside M sem fun _ => False)).tr v v' := by
    intro v v' h
    rw [sys_beside]
    exact Sys3.apart_tr_iff.2 h
  cases h with
  | @mk D σ σ₁ σ₂ τ₁ τ₂ g₁ g₂ q hJA hJB hA hB hd =>
    cases hJA with
    | mk hspA hsideA hfit _ hidsA =>
      cases hJB with
      | mk hspB hsideB _ _ hidsB =>
        have hokA := hPA _ hA.here
        have hokB := hPB _ hB.here
        rcases ht with hs | ⟨acc, hm⟩
        · cases hs with
          | @mk _ _ σ' _ s B N z hF hst hd' =>
            obtain ⟨e, hse⟩ := FMap.mem_dom_iff.1 hst.mem_pool
            obtain ⟨σ₁', σ₂', g₁', hvA, hJA', hlA, hiA⟩ :=
              split_step hW hspA hsideA hidsA hF hst hd'
                fun c p h => proof_right_thread hspA hspB hd hokB h
            obtain ⟨τ₁', τ₂', g₂', hvB, hJB', hlB, hiB⟩ :=
              split_step hW hspB hsideB hidsB hF hst hd'
                fun c p h => proof_right_thread hspB hspA hd.symm hokA h
            have hBD : ∀ x ∈ B, x ∉ D := fun x hx hxD =>
              Finset.disjoint_left.1 hd' hx (Finset.mem_union_left _ hxD)
            have hd'' : Disjoint (σ₂'.pool.dom ∪ σ₂'.out.dom) (τ₂'.pool.dom ∪ τ₂'.out.dom) := by
              refine Finset.disjoint_left.2 fun x hx hx' => ?_
              rcases hspA.proof_left_or_left hspB hd hse with h | h
              · rw [hlA (FMap.mem_dom_of_eq_some h)] at hx
                rcases Finset.mem_union.1 (hiB hx') with hx'' | hxB
                · exact Finset.disjoint_left.1 hd hx hx''
                · exact hBD x hxB (hidsA hx)
              · rw [hlB (FMap.mem_dom_of_eq_some h)] at hx'
                rcases Finset.mem_union.1 (hiA hx) with hx'' | hxB
                · exact Finset.disjoint_left.1 hd hx'' hx'
                · exact hBD x hxB (hidsB hx')
            exact Both.mk hJA' hJB' (hA.tr (htr (Or.inl hvA))) (hB.tr (htr (Or.inl hvB))) hd''
        · cases hm with
          | @mk _ _ σ' _ q' B N l z hF hmE hmv hfit' hd' =>
            obtain ⟨σ₁', σ₂', g₁', hvA, hJA', hiA⟩ :=
              split_move hspA hsideA hidsA hF hmE hmv hfit' hd'
            obtain ⟨τ₁', τ₂', g₂', hvB, hJB', hiB⟩ :=
              split_move hspB hsideB hidsB hF hmE hmv hfit' hd'
            exact Both.mk hJA' hJB' (hA.tr (htr (Or.inr ⟨acc, hvA⟩)))
              (hB.tr (htr (Or.inr ⟨acc, hvB⟩)))
              (Finset.disjoint_of_subset_left hiA (Finset.disjoint_of_subset_right hiB hd))

omit [Nominal 𝔸 X] in
theorem proof_beside_ids_tr {F : E.Q → Prop}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (h : (sys M sem (E.beside M sem F)).tr v v') :
    v.1 ⊆ v'.1 ∧ ∀ x ∈ v'.2.2.1.pool.dom ∪ v'.2.2.1.out.dom,
      x ∈ v.2.2.1.pool.dom ∪ v.2.2.1.out.dom ∨ (x ∉ v.1 ∧ x ∈ v'.1) := by
  rcases h with hs | ⟨acc, hm⟩
  · cases hs with
    | mk hF hst hd =>
      exact ⟨Finset.subset_union_left.trans Finset.subset_union_left, fun x hx => Or.inl hx⟩
  · cases hm with
    | @mk D σ σ' x x' B N l z hF hmE hmv hfit hd =>
      refine ⟨Finset.subset_union_left.trans Finset.subset_union_left, fun a ha => ?_⟩
      have hmE' : (BsThr M sem E x B N l x' ∧ (acc = true → F x.2.2)) ∨
          BsEnv sem E x B N l acc x' := hmE
      rcases hmE' with ⟨hb, -⟩ | hb
      · cases hb with
        | mk hbs _ =>
          rcases Finset.mem_union.1 (hbs.ids_new ha) with h | hB
          · exact Or.inl h
          · rcases Finset.mem_union.1 (hbs.ids ha) with h | hN
            · exact Or.inl h
            · exact Or.inr ⟨fun hD => Finset.disjoint_left.1 hd hB (Finset.mem_union_left _ hD),
                Finset.mem_union_left _ (Finset.mem_union_right _ hN)⟩
      · cases hb with
        | env _ _ _ _ => exact Or.inl ha
        | take _ _ _ _ _ =>
          exact Or.inl (Finset.union_subset_union (Finset.Subset.refl _)
            (Finset.erase_subset _ _) ha)

omit [Nominal 𝔸 X] in
theorem proof_beside_ids_reach {F : E.Q → Prop}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (h : (sys M sem (E.beside M sem F)).Reach v v')
    (hids : v.2.2.1.pool.dom ∪ v.2.2.1.out.dom ⊆ v.1) :
    v.1 ⊆ v'.1 ∧ v'.2.2.1.pool.dom ∪ v'.2.2.1.out.dom ⊆ v'.1 ∧
      ∀ x ∈ v'.2.2.1.pool.dom ∪ v'.2.2.1.out.dom, x ∈ v.1 →
        x ∈ v.2.2.1.pool.dom ∪ v.2.2.1.out.dom := by
  induction h with
  | refl => exact ⟨Finset.Subset.refl _, hids, fun _ hx _ => hx⟩
  | tail _ ht ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨k1, k2⟩ := proof_beside_ids_tr ht
    refine ⟨h1.trans k1, fun x hx => ?_, fun x hx hxD => ?_⟩
    · rcases k2 x hx with h | h
      · exact k1 (h2 h)
      · exact h.2
    · rcases k2 x hx with h | h
      · exact h3 x h hxD
      · exact absurd (h1 hxD) h.1

end Union

section Two

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {q : E.Q}

theorem Known.proof_split_at (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (hfit : Fits sem σ (E.part q)) {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) :
    ∃ g₁, JRel sem E (D, σ, q) (D, Cfg.one σ.toTbl t c p (σ.tok.val t),
          (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q)) ∧
      Start (E.beside M sem fun _ => False) D σ.toTbl t p (σ.tok.val t)
        (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q) ∧
      Fits sem (Cfg.one σ.toTbl t c p (σ.tok.val t)) g₁ := by
  obtain ⟨g₁, hside, hfit₁, -⟩ := replace_start ht hfit
  obtain ⟨htD, -, hp⟩ := Cfg.supports_thr hK.pool ht
  have hT : Supports (↑D : Set 𝔸) σ.toTbl := Cfg.supports_tbl hK.pool
  have hσ₂ : Supports (↑D : Set 𝔸) (((σ.dropThr t).dropTok t).withTbl Tbl.nil) :=
    Cfg.supports_withTbl (Cfg.supports_dropTok
      (Cfg.supports_dropThr hK.pool (Finset.mem_coe.2 htD)) (Finset.mem_coe.2 htD))
      Tbl.supports_nil
  have ho : ∀ Q, σ.tok.val t = some Q → supp Q ⊆ D := fun Q hQ =>
    (Cfg.supports_tok hK.pool hQ).2
  have hg₁ : Supports (↑D : Set 𝔸) g₁ := Cfg.supports_prod hσ₂
    (supports_iff_supp.2 (hK.env.supp_part (Finset.Subset.refl _) hK.state)) hside
  have hx : Supports (↑D : Set 𝔸) (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q) :=
    supports_pair hσ₂ (supports_pair hg₁ hK.state)
  have hids' : (((σ.dropThr t).dropTok t).withTbl Tbl.nil).pool.dom ∪
      (((σ.dropThr t).dropTok t).withTbl Tbl.nil).out.dom ⊆ D := Cfg.ids_subset hσ₂
  have hto : t ∉ σ.out.dom := by
    obtain ⟨z, hF⟩ := hfit
    exact fun hm => Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some ht) hm
  exact ⟨g₁, JRel.mk (Split.start ht hto) hside hfit (Finset.Subset.refl _) hids',
    ⟨hK.env.beside hW hM hE hI hsem fun _ _ _ h => h, htD, hT, hp, ho, hx⟩, hfit₁⟩

variable {PA PB : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q) → Prop}
  {t₁ t₂ : 𝔸} {c₁ c₂ : Tree (thrSigF 𝔸 Fml S).R X} {p₁ p₂ : Part 𝔸 W Fml}

theorem proof_both_two (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (ht₁ : σ.pool.val t₁ = some (c₁, p₁)) (ht₂ : σ.pool.val t₂ = some (c₂, p₂))
    (hdom : σ.pool.dom ⊆ {t₁, t₂}) (hout : σ.out.dom = ∅)
    (hA : ∀ g₁, Start (E.beside M sem fun _ => False) D σ.toTbl t₁ p₁ (σ.tok.val t₁)
        (((σ.dropThr t₁).dropTok t₁).withTbl Tbl.nil, g₁, q) →
      Fits sem (Cfg.one σ.toTbl t₁ c₁ p₁ (σ.tok.val t₁)) g₁ →
      (sys M sem (E.beside M sem fun _ => False)).Always PA
        (D, Cfg.one σ.toTbl t₁ c₁ p₁ (σ.tok.val t₁),
          (((σ.dropThr t₁).dropTok t₁).withTbl Tbl.nil, g₁, q)))
    (hB : ∀ g₂, Start (E.beside M sem fun _ => False) D σ.toTbl t₂ p₂ (σ.tok.val t₂)
        (((σ.dropThr t₂).dropTok t₂).withTbl Tbl.nil, g₂, q) →
      Fits sem (Cfg.one σ.toTbl t₂ c₂ p₂ (σ.tok.val t₂)) g₂ →
      (sys M sem (E.beside M sem fun _ => False)).Always PB
        (D, Cfg.one σ.toTbl t₂ c₂ p₂ (σ.tok.val t₂),
          (((σ.dropThr t₂).dropTok t₂).withTbl Tbl.nil, g₂, q))) :
    Both M sem E PA PB (D, σ, q) := by
  obtain ⟨g₁, hJA, hSA, hFA⟩ := hK.proof_split_at hW hM hE hI hsem hfit ht₁
  obtain ⟨g₂, hJB, hSB, hFB⟩ := hK.proof_split_at hW hM hE hI hsem hfit ht₂
  refine Both.mk hJA hJB (hA g₁ hSA hFA) (hB g₂ hSB hFB) (Finset.disjoint_left.2 fun x hx hx' => ?_)
  have e₁ : x ∈ σ.pool.dom ∧ x ≠ t₁ := by
    rcases Finset.mem_union.1 hx with h | h
    · have h' : x ∈ σ.pool.dom.erase t₁ := by simpa [Cfg.dropThr, Cfg.dropTok, Cfg.withTbl] using h
      exact ⟨Finset.mem_of_mem_erase h', Finset.ne_of_mem_erase h'⟩
    · have h' : x ∈ σ.out.dom := by simpa [Cfg.dropThr, Cfg.dropTok, Cfg.withTbl] using h
      rw [hout] at h'
      exact absurd h' (Finset.notMem_empty x)
  have e₂ : x ≠ t₂ := by
    rcases Finset.mem_union.1 hx' with h | h
    · have h' : x ∈ σ.pool.dom.erase t₂ := by simpa [Cfg.dropThr, Cfg.dropTok, Cfg.withTbl] using h
      exact Finset.ne_of_mem_erase h'
    · have h' : x ∈ σ.out.dom := by simpa [Cfg.dropThr, Cfg.dropTok, Cfg.withTbl] using h
      rw [hout] at h'
      exact absurd h' (Finset.notMem_empty x)
  rcases Finset.mem_insert.1 (hdom e₁.1) with h | h
  · exact e₁.2 h
  · exact e₂ (Finset.mem_singleton.1 h)

end Two

end Pool

end SSA
