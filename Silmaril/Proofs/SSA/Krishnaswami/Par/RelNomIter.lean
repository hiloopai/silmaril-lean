module

public import Silmaril.SSA.Krishnaswami.Par.RelNomIter.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/RelNomIter.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' Y Y' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X'] [Nominal 𝔸 Y]
  [Nominal 𝔸 Y']

variable {b : X → Tree S.R (Y ⊕ X)} {b' : X' → Tree S.R (Y' ⊕ X')}
  {ρ : Finset 𝔸 → Y → Y' → W → Prop} {ι : Finset 𝔸 → X → X' → W → Prop} {s₀ G₀ : Finset 𝔸}

section Exits

variable {E : Env 𝔸 W}

omit [Infinite 𝔸] in
private theorem rex_disj {D B₁ N₁ B₂ N₂ : Finset 𝔸} (h1 : Disjoint B₁ (D ∪ N₁))
    (h2 : Disjoint N₁ D) (h3 : Disjoint B₂ (D ∪ B₁ ∪ N₁ ∪ N₂)) (h4 : Disjoint N₂ (D ∪ B₁ ∪ N₁)) :
    Disjoint (B₁ ∪ B₂) (D ∪ (N₁ ∪ N₂)) ∧ Disjoint (N₁ ∪ N₂) D := by
  simp only [Finset.disjoint_left, Finset.mem_union] at h1 h2 h3 h4 ⊢
  constructor
  · intro a ha
    have := @h1 a
    have := @h2 a
    have := @h3 a
    have := @h4 a
    tauto
  · intro a ha
    have := @h2 a
    have := @h4 a
    tauto

omit [Infinite 𝔸] in
private theorem rex_dis₀ {D' B₁ N₁ B₂ N₂ : Finset 𝔸} (h : Disjoint (B₁ ∪ B₂ ∪ (N₁ ∪ N₂)) D') :
    Disjoint (B₁ ∪ N₁) D' := by
  simp only [Finset.disjoint_left, Finset.mem_union] at h ⊢
  intro a ha
  have := @h a
  tauto

omit [Infinite 𝔸] in
private theorem rex_dis₁ {D D' B₁ B₁' N₁ B₂ N₂ F : Finset 𝔸}
    (h : Disjoint (B₁ ∪ B₂ ∪ (N₁ ∪ N₂)) D') (d1 : Disjoint B₂ (D ∪ B₁ ∪ N₁ ∪ N₂))
    (d2 : Disjoint N₂ (D ∪ B₁ ∪ N₁)) (hfr : Disjoint (B₁' \ B₁) (F ∪ B₂ ∪ N₂)) :
    Disjoint (B₂ ∪ N₂) (D' ∪ N₁ ∪ (B₁ ∪ B₁')) := by
  simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_sdiff] at h d1 d2 hfr ⊢
  intro a ha
  have := @h a
  have := @d1 a
  have := @d2 a
  have := @hfr a
  tauto

omit [Infinite 𝔸] in
private theorem rex_dis₂ {D N₁ B₁ B₁' B₂' N₂ : Finset 𝔸}
    (d3 : Disjoint B₂' (D ∪ N₁ ∪ (B₁ ∪ B₁') ∪ N₂)) (d4 : Disjoint N₂ (D ∪ N₁ ∪ (B₁ ∪ B₁'))) :
    Disjoint (B₂' ∪ N₂) (D ∪ B₁' ∪ N₁) := by
  simp only [Finset.disjoint_left, Finset.mem_union] at d3 d4 ⊢
  intro a ha
  have := @d3 a
  have := @d4 a
  tauto

omit [Infinite 𝔸] in
private theorem rex_dis₃ {B₁ B₁' B₂ B₂' N₂ F : Finset 𝔸}
    (h1 : Disjoint (B₁' \ B₁) (F ∪ B₂ ∪ N₂)) (h2 : Disjoint (B₂' \ B₂) F) :
    Disjoint ((B₁' ∪ B₂') \ (B₁ ∪ B₂)) F := by
  simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_sdiff] at h1 h2 ⊢
  intro a ha
  have := @h1 a
  have := @h2 a
  tauto

omit [Infinite 𝔸] in
private theorem rex_eq {D N₁ N₂ B₁ B₁' B₂ B₂' : Finset 𝔸} :
    D ∪ (N₁ ∪ N₂) ∪ (B₁ ∪ B₂ ∪ (B₁' ∪ B₂')) = D ∪ N₁ ∪ (B₁ ∪ B₁') ∪ N₂ ∪ (B₂ ∪ B₂') := by
  ext a
  simp only [Finset.mem_union]
  tauto

theorem ARExits.proof_disjoint {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {h h' : W} {q q'' : E.Q}
    {B N : Finset 𝔸} {y : Y} (r : M.ARExits b E D e h q B N y h' q'') :
    Disjoint B (D ∪ N) ∧ Disjoint N D := by
  induction r with
  | done e₁ => exact ⟨e₁.disjoint, e₁.names_disjoint⟩
  | next e₁ _ ih => exact rex_disj e₁.disjoint e₁.names_disjoint ih.1 ih.2

variable [MulAction (FinPerm 𝔸) E.Q]

theorem ARExits.proof_rel (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hι : ∀ G x x' h, ι G x x' h → s₀ ⊆ G)
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {h h₂ : W} {q q₂ : E.Q} {B N : Finset 𝔸} {y : Y}
    (r : M.ARExits b E D e h q B N y h₂ q₂) :
    ∀ (x : X) (x' : X') (G D' : Finset 𝔸), e = b x → ι G x x' h → G ⊆ D' →
      Disjoint (B ∪ N) D' → E.Named D' → Supports (↑D' : Set 𝔸) q → E.Fits h q →
      ∀ F : Finset 𝔸, ∃ (B' : Finset 𝔸) (y' : Y'),
        M.AExits E D' (Tree.dagger b' x') h q B' N y' h₂ q₂ ∧ Disjoint (B' \ B) F ∧
          ρ (D' ∪ N ∪ (B ∪ B')) y y' h₂ := by
  have hk := hb'.resume
  induction r with
  | @done D e h h₂ q q₂ B N y e₁ =>
    rintro x x' G D' rfl hx hGD hdis hN hq hf F
    obtain ⟨B', z', e', hfr, hrel⟩ := (hbody G x x' h hx).exits E D' q hGD hN hq hf B N _ h₂ q₂
      (e₁.change hdis) F
    cases z' with
    | inr x₁' => exact False.elim hrel
    | inl y' =>
      have := e'.bind hk ((hι G x x' h hx).trans hGD)
        (show M.AExits E _ (Sum.elim Tree.ret (Tree.dagger b') (Sum.inl y')) h₂ q₂ ∅ ∅ y' h₂ q₂
          from AExits.ret _ y' h₂ q₂)
      rw [← Tree.dagger_fix, Finset.union_empty, Finset.union_empty] at this
      exact ⟨B', y', this, hfr, hrel⟩
  | @next D e h h₁ h₂ q q₁ q₂ B₁ N₁ B₂ N₂ x₁ y e₁ rest ih =>
    rintro x x' G D' rfl hx hGD hdis hN hq hf F
    obtain ⟨d1, d2⟩ := rest.proof_disjoint
    have e₁' := e₁.change (D' := D') (rex_dis₀ hdis)
    obtain ⟨B₁', z', e', hfr₁, hrel⟩ := (hbody G x x' h hx).exits E D' q hGD hN hq hf B₁ N₁ _
      h₁ q₁ e₁' (F ∪ B₂ ∪ N₂)
    cases z' with
    | inl y' => exact False.elim hrel
    | inr x₁' =>
      have hsub : D' ⊆ D' ∪ N₁ ∪ (B₁ ∪ B₁') :=
        Finset.subset_union_left.trans Finset.subset_union_left
      obtain ⟨B₂', y', e₂', hfr₂, hρ⟩ := ih x₁ x₁' _ (D' ∪ N₁ ∪ (B₁ ∪ B₁')) rfl hrel subset_rfl
        (rex_dis₁ hdis d1 d2 hfr₁) (hN.mono hsub)
        ((e₁'.state_supports hN hq).mono (Finset.coe_subset.2 Finset.subset_union_left))
        (e₁.fits hf) F
      have e₂'' := e₂'.change (D' := D' ∪ B₁' ∪ N₁) (rex_dis₂ e₂'.disjoint e₂'.names_disjoint)
      have := e'.bind hk ((hι G x x' h hx).trans hGD)
        (show M.AExits E _ (Sum.elim Tree.ret (Tree.dagger b') (Sum.inr x₁')) h₁ q₁ B₂' N₂ y'
          h₂ q₂ from e₂'')
      rw [← Tree.dagger_fix] at this
      refine ⟨B₁' ∪ B₂', y', this, rex_dis₃ hfr₁ hfr₂, ?_⟩
      rw [rex_eq]
      exact hρ

end Exits

section Round

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q]

omit [Infinite 𝔸] in
private theorem rel_dis {D₁ D' B' N : Finset 𝔸} (h1 : Disjoint B' (D₁ ∪ N)) (h2 : Disjoint N D₁)
    (hD : D' ⊆ D₁) : Disjoint (B' ∪ N) D' := by
  simp only [Finset.disjoint_left, Finset.mem_union] at h1 h2 ⊢
  intro a ha hD'
  have := hD hD'
  have := @h1 a
  have := @h2 a
  tauto

omit [Infinite 𝔸] in
private theorem head_eq {D B₁ B₂ N₁ N₂ : Finset 𝔸} :
    D ∪ (B₁ ∪ B₂) ∪ (N₁ ∪ N₂) = D ∪ B₁ ∪ N₁ ∪ B₂ ∪ N₂ := by
  ext a
  simp only [Finset.mem_union]
  tauto

omit [Infinite 𝔸] in
private theorem div_eq {D B N B₁ : Finset 𝔸} : D ∪ B ∪ N ∪ B₁ = D ∪ (B ∪ B₁) ∪ N := by
  ext a
  simp only [Finset.mem_union]
  tauto

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- The image of a set by a product of permutations. -/
private theorem map_mul_perm (σ π : FinPerm 𝔸) (B : Finset 𝔸) :
    B.map (σ * π).toEmbedding = (B.map π.toEmbedding).map σ.toEmbedding := by
  ext a
  rw [FinPerm.mem_map, FinPerm.mem_map, FinPerm.mem_map, mul_inv_rev, FinPerm.mul_apply]

/-- The names of a thing carried by a permutation. -/
private theorem supp_smul_subset {A : Type*} [Nominal 𝔸 A] (σ : FinPerm 𝔸) {a : A}
    {D : Finset 𝔸} (h : supp a ⊆ D) : supp (σ • a) ⊆ D.map σ.toEmbedding := by
  rw [← map_supp]
  exact Finset.map_subset_map.2 h

theorem AExits.proof_rel {Z Z' : Type u} [Nominal 𝔸 Z] [Nominal 𝔸 Z'] (hE : M.Equivariant)
    {r : Finset 𝔸 → Z → Z' → W → Prop} {G : Finset 𝔸} {t : Tree S.R Z} {t' : Tree S.R Z'}
    {h : W} (hr : M.RelHalf r G t t' h) {K D D' : Finset 𝔸} {q : E.Q} (kK : AKnown E K t h q)
    (hK : K ⊆ D) (kD' : AKnown E D' t' h q) (hf : E.Fits h q)
    {B N : Finset 𝔸} {z : Z} {h₁ : W} {q₁ : E.Q} (e : M.AExits E D t h q B N z h₁ q₁) :
    ∃ (σ : FinPerm 𝔸) (B' G₁ : Finset 𝔸) (z' : Z'), (∀ a ∈ K, σ a = a) ∧
      M.AExits E D' t' h q B' (N.map σ.toEmbedding) z' (σ • h₁) (σ • q₁) ∧
      r G₁ (σ • z) z' (σ • h₁) := by
  obtain ⟨σ, hσ, e₁⟩ := e.rename hE kK hK (K ∪ G ∪ D')
  have hD₁ : D' ⊆ K ∪ G ∪ D' := Finset.subset_union_right
  obtain ⟨B', z', e', -, hrel⟩ := hr.exits E (K ∪ G ∪ D') q
    (Finset.subset_union_right.trans Finset.subset_union_left) (kD'.env.mono hD₁)
    (kD'.state.mono (Finset.coe_subset.2 hD₁)) hf _ _ _ _ _ e₁ ∅
  exact ⟨σ, B', _, z', hσ, e'.change (rel_dis e'.disjoint e'.names_disjoint hD₁), hrel⟩

theorem AInfs.proof_ret_change {Z Z' : Type u} [Nominal 𝔸 Z] [Nominal 𝔸 Z'] (hE : M.Equivariant)
    (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {K D D' : Finset 𝔸} {z : Z} {z' : Z'} {h : W}
    {q : E.Q} (hN : E.Named K) (hh : supp h ⊆ K) (hq : Supports (↑K : Set 𝔸) q) (hK : K ⊆ D)
    (hK' : K ⊆ D') (hi : M.AInfs E D (Tree.ret z : Tree S.R Z) h q) :
    M.AInfs E D' (Tree.ret z' : Tree S.R Z') h q := by
  let _ : Nominal 𝔸 PUnit.{u + 1} := Nominal.discrete 𝔸 PUnit
  have h1 : M.AInfs E D (Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1}) h q :=
    (asys_ret (M := M) (E := E) z (Tree.ret PUnit.unit)).inf ⟨rfl, rfl⟩ hi
  have k : AKnown E K (Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1}) h q :=
    ⟨hN, fun π _ => by rw [Tree.smul_ret], hh, hq⟩
  exact (asys_ret (M := M) (E := E) PUnit.unit (Tree.ret z')).inf ⟨rfl, rfl⟩
    (AInfs.change hE hI hW k hK hK' h1)

theorem HPair.proof_start (hι : ∀ G x x' h, ι G x x' h → s₀ ∪ supp x ∪ supp x' ∪ supp h ⊆ G)
    {G D : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q} (hx : ι G x x' h) (hGD : G ⊆ D)
    (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q) : HPair D ι E D x D x' h q :=
  have hs := (hι G x x' h hx).trans hGD
  ⟨G, D, hx, hf, subset_rfl, Finset.subset_union_right.trans hs, hq, subset_rfl, subset_rfl,
    (Finset.subset_union_right.trans (Finset.subset_union_left.trans
      Finset.subset_union_left)).trans hs,
    (Finset.subset_union_right.trans Finset.subset_union_left).trans hs⟩

theorem HPair.proof_sub {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q}
    (hp : HPair G₀ ι E Db x D' x' h q) : G₀ ⊆ D' := by
  obtain ⟨G, Kc, -, -, hG₀, -, -, -, hK', -⟩ := hp
  exact hG₀.trans hK'

theorem HPair.proof_flag {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q} (f : Bool)
    (hp : HPair G₀ ι E Db x D' x' h q) : HPair G₀ ι E.flag Db x D' x' h (E.withFlag q f) := by
  obtain ⟨G, Kc, hx, hf, hG₀, hh, hq, hKb, hK', hxb, hx'⟩ := hp
  exact ⟨G, Kc, hx, hf, hG₀, hh, (Env.supports_flag f).2 hq, hKb, hK', hxb, hx'⟩

theorem HPair.proof_of_flag {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q} {f : Bool}
    (hp : HPair G₀ ι E.flag Db x D' x' h (E.withFlag q f)) : HPair G₀ ι E Db x D' x' h q := by
  obtain ⟨G, Kc, hx, hf, hG₀, hh, hq, hKb, hK', hxb, hx'⟩ := hp
  exact ⟨G, Kc, hx, hf, hG₀, hh, (Env.supports_flag f).1 hq, hKb, hK', hxb, hx'⟩

/-- What a pair gives: the two bodies with their names known. -/
private theorem HPair.known (hb : FunSupports (↑s₀ : Set 𝔸) b)
    (hb' : FunSupports (↑s₀ : Set 𝔸) b') (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {Db D' : Finset 𝔸}
    {x : X} {x' : X'} {h : W} {q : E.Q} (hp : HPair G₀ ι E Db x D' x' h q) :
    ∃ G Kc : Finset 𝔸, ι G x x' h ∧ E.Fits h q ∧ G₀ ⊆ Kc ∧
      Supports (↑Kc : Set 𝔸) q ∧ Kc ⊆ Db ∧ Kc ⊆ D' ∧ AKnown E (Kc ∪ supp x) (b x) h q ∧
      Kc ∪ supp x ⊆ Db ∧ AKnown E D' (b' x') h q := by
  obtain ⟨G, Kc, hx, hf, hG₀, hh, hq, hKb, hK', hxb, hx'⟩ := hp
  have hsK : s₀ ⊆ Kc := hs₀.trans hG₀
  exact ⟨G, Kc, hx, hf, hG₀, hq, hKb, hK',
    ⟨hN₀.mono (hG₀.trans Finset.subset_union_left),
      (hb.apply x).mono (Finset.coe_subset.2 (Finset.union_subset_union_left hsK)),
      hh.trans Finset.subset_union_left, hq.mono (Finset.coe_subset.2 Finset.subset_union_left)⟩,
    Finset.union_subset hKb hxb,
    ⟨hN₀.mono (hG₀.trans hK'),
      (hb'.apply x').mono (Finset.coe_subset.2 (Finset.union_subset (hsK.trans hK') hx')),
      hh.trans hK', hq.mono (Finset.coe_subset.2 hK')⟩⟩

theorem HPair.proof_exits (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q}
    (hp : HPair G₀ ι E Db x D' x' h q) {B N : Finset 𝔸} {z : Y ⊕ X} {h₁ : W} {q₁ : E.Q}
    (e : M.AExits E Db (b x) h q B N z h₁ q₁) :
    ∃ (σ : FinPerm 𝔸) (B' : Finset 𝔸) (z' : Y' ⊕ X') (G₁ Kc₁ : Finset 𝔸),
      (∀ a ∈ G₀, σ a = a) ∧
      M.AExits E D' (b' x') h q B' (N.map σ.toEmbedding) z' (σ • h₁) (σ • q₁) ∧
      sumRel ρ ι G₁ (σ • z) z' (σ • h₁) ∧ E.Fits (σ • h₁) (σ • q₁) ∧
      AKnown E (Db ∪ B ∪ N) (Tree.ret z : Tree S.R (Y ⊕ X)) h₁ q₁ ∧
      AKnown E (D' ∪ B' ∪ N.map σ.toEmbedding) (Tree.ret z' : Tree S.R (Y' ⊕ X')) (σ • h₁)
        (σ • q₁) ∧
      G₀ ⊆ Kc₁ ∧ supp (σ • h₁) ⊆ Kc₁ ∧ Supports (↑Kc₁ : Set 𝔸) (σ • q₁) ∧
      Kc₁ ⊆ (Db ∪ B ∪ N).map σ.toEmbedding ∧ Kc₁ ⊆ D' ∪ B' ∪ N.map σ.toEmbedding := by
  obtain ⟨G, Kc, hx, hf, hG₀, hq, hKb, hK', kb, hK, kD'⟩ := hp.known hb hb' hN₀ hs₀
  obtain ⟨σ, B', G₁, z', hσ, e', hrel⟩ := AExits.proof_rel hE (hbody G x x' h hx) kb hK kD' hf e
  have k₁ := e.known hI hW (kb.mono hK)
  have k' := e'.known hI hW kD'
  have hσK : ∀ a ∈ Kc, σ a = a := fun a ha => hσ a (Finset.mem_union_left _ ha)
  refine ⟨σ, B', z', G₁, Kc ∪ N.map σ.toEmbedding ∪ supp (σ • h₁), fun a ha => hσK a (hG₀ ha),
    e', hrel, e'.fits hf, k₁, k',
    hG₀.trans (Finset.subset_union_left.trans Finset.subset_union_left),
    Finset.subset_union_right, ?_, ?_, ?_⟩
  · exact (e'.state_supports (hN₀.mono hG₀) hq).mono
      (Finset.coe_subset.2 Finset.subset_union_left)
  · refine Finset.union_subset (Finset.union_subset ?_ ?_) (supp_smul_subset σ k₁.part)
    · exact FinPerm.subset_map_of_fixes hσK
        (hKb.trans (Finset.subset_union_left.trans Finset.subset_union_left))
    · exact Finset.map_subset_map.2 Finset.subset_union_right
  · exact Finset.union_subset (Finset.union_subset
      (hK'.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      Finset.subset_union_right) k'.part

theorem HPair.proof_round (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q}
    (hp : HPair G₀ ι E Db x D' x' h q) {B N : Finset 𝔸} {x₁ : X} {h₁ : W} {q₁ : E.Q}
    (e : M.AExits E Db (b x) h q B N (Sum.inr x₁) h₁ q₁) :
    ∃ (σ : FinPerm 𝔸) (B' : Finset 𝔸) (x₁' : X'), (∀ a ∈ G₀, σ a = a) ∧
      M.AExits E D' (b' x') h q B' (N.map σ.toEmbedding) (Sum.inr x₁') (σ • h₁) (σ • q₁) ∧
      HPair G₀ ι E ((Db ∪ B ∪ N).map σ.toEmbedding) (σ • x₁)
        (D' ∪ B' ∪ N.map σ.toEmbedding) x₁' (σ • h₁) (σ • q₁) := by
  obtain ⟨σ, B', z', G₁, Kc₁, hσ, e', hrel, hf₁, k₁, k', hG₀, hh₁, hq₁, hKb₁, hK'₁⟩ :=
    hp.proof_exits hE hI hW hb hb' hbody hN₀ hs₀ e
  rw [Sum.smul_inr] at hrel
  cases z' with
  | inl y' => exact False.elim hrel
  | inr x₁' =>
    exact ⟨σ, B', x₁', hσ, e', G₁, Kc₁, hrel, hf₁, hG₀, hh₁, hq₁, hKb₁, hK'₁,
      supp_smul_subset σ (supp_subset_of_supports_ret_inr k₁.tree),
      supp_subset_of_supports_ret_inr k'.tree⟩

theorem HPair.proof_covers (hE : M.Equivariant)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q}
    (hp : HPair G₀ ι E Db x D' x' h q) {B N : Finset 𝔸} {e' : Tree S.R (Y ⊕ X)} {h' : W}
    {q' : E.Q} (r : M.ARuns E Db (b x) h q B N e' h' q') :
    ∃ σ : FinPerm 𝔸, (∀ a ∈ G₀, σ a = a) ∧ M.ACovers E D' (b' x') h q (σ • q') := by
  obtain ⟨G, Kc, hx, hf, hG₀, hq, hKb, hK', kb, hK, kD'⟩ := hp.known hb hb' hN₀ hs₀
  obtain ⟨σ, hσ, r₁⟩ := r.rename hE kb hK (Kc ∪ supp x ∪ G ∪ D')
  have hD₁ : D' ⊆ Kc ∪ supp x ∪ G ∪ D' := Finset.subset_union_right
  exact ⟨σ, fun a ha => hσ a (Finset.mem_union_left _ (hG₀ ha)),
    ((hbody G x x' h hx).covers E _ q (Finset.subset_union_right.trans Finset.subset_union_left)
      (kD'.env.mono hD₁) (kD'.state.mono (Finset.coe_subset.2 hD₁)) hf _ r₁.covers).anti hD₁⟩

theorem HPair.proof_divAt (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q}
    (hp : HPair G₀ ι E Db x D' x' h q) {B N : Finset 𝔸} {e' : Tree S.R (Y ⊕ X)} {h' : W}
    {q' : E.Q} (r : M.ARuns E Db (b x) h q B N e' h' q')
    (hd : M.ADiv E (Db ∪ B ∪ N) e' h' q') :
    ∃ σ : FinPerm 𝔸, (∀ a ∈ G₀, σ a = a) ∧ M.ADivAt E D' (b' x') h q (σ • q') := by
  obtain ⟨G, Kc, hx, hf, hG₀, hq, hKb, hK', kb, hK, kD'⟩ := hp.known hb hb' hN₀ hs₀
  have hD₁ : D' ⊆ Kc ∪ supp x ∪ G ∪ D' := Finset.subset_union_right
  obtain ⟨σ, hσ, h1⟩ := ARuns.divAt_change hE hI hW kb hK (D' := Kc ∪ supp x ∪ G ∪ D')
    (Finset.subset_union_left.trans Finset.subset_union_left) r hd
  exact ⟨σ, fun a ha => hσ a (Finset.mem_union_left _ (hG₀ ha)),
    ((hbody G x x' h hx).divAt E _ q (Finset.subset_union_right.trans Finset.subset_union_left)
      (kD'.env.mono hD₁) (kD'.state.mono (Finset.coe_subset.2 hD₁)) hf _ h1).anti hD₁⟩

theorem HPair.proof_div (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q}
    (hp : HPair G₀ ι E Db x D' x' h q) (hd : M.ADiv E Db (b x) h q) :
    M.ADiv E D' (b' x') h q := by
  obtain ⟨G, Kc, hx, hf, hG₀, hq, hKb, hK', kb, hK, kD'⟩ := hp.known hb hb' hN₀ hs₀
  have hD₁ : D' ⊆ Kc ∪ supp x ∪ G ∪ D' := Finset.subset_union_right
  have h1 : M.ADivAt E.still (Kc ∪ supp x ∪ G ∪ D') (b x) h q q :=
    ADiv.divAt (E := E.still) (aDiv_still_iff.2 (ADiv.change hE hI hW kb hK
      (Finset.subset_union_left.trans Finset.subset_union_left) hd))
  exact (ADivAt.of_still ((hbody G x x' h hx).divAt E.still _ q
    (Finset.subset_union_right.trans Finset.subset_union_left) (kD'.env.mono hD₁).still
    (kD'.state.mono (Finset.coe_subset.2 hD₁)) hf q h1)).1.anti hD₁

theorem HPair.proof_infs (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q}
    (hp : HPair G₀ ι E Db x D' x' h q) (hi : M.AInfs E Db (b x) h q) :
    M.AInfs E D' (b' x') h q := by
  obtain ⟨G, Kc, hx, hf, hG₀, hq, hKb, hK', kb, hK, kD'⟩ := hp.known hb hb' hN₀ hs₀
  have hD₁ : D' ⊆ Kc ∪ supp x ∪ G ∪ D' := Finset.subset_union_right
  have h1 := AInfs.change hE hI hW kb hK (D' := Kc ∪ supp x ∪ G ∪ D')
    (Finset.subset_union_left.trans Finset.subset_union_left) hi
  exact AInfs.change hE hI hW kD' hD₁ subset_rfl ((hbody G x x' h hx).infs E _ q
    (Finset.subset_union_right.trans Finset.subset_union_left) (kD'.env.mono hD₁)
    (kD'.state.mono (Finset.coe_subset.2 hD₁)) hf h1)

theorem ALoopDiv.proof_rel (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q}
    (hp : HPair G₀ ι E Db x D' x' h q) (hl : M.ALoopDiv b E.still Db x h q) :
    M.ALoopDiv b' E.still D' x' h q := by
  refine ⟨fun D' x' h (q : E.Q) => ∃ Db x, HPair G₀ ι E Db x D' x' h q ∧
    M.ALoopDiv b E.still Db x h q, ⟨Db, x, hp, hl⟩, ?_⟩
  rintro D' x' h q ⟨Db, x, hp, hl⟩
  rcases hl.unfold with hd | ⟨B, N, x₁, h₁, q₁, e, hl₁⟩
  · exact Or.inl (hp.proof_div hE hI hW hb hb' hbody hN₀ hs₀ (aDiv_still_iff.1 hd))
  · obtain ⟨σ, B', x₁', hσ, e', hp₁⟩ :=
      HPair.proof_round (E := E.still) hE hI hW hb hb' hbody hN₀.still hs₀ hp e
    exact Or.inr ⟨B', _, x₁', σ • h₁, σ • q₁, e', _, _, hp₁,
      hl₁.smul hE hb hN₀.still hs₀ hσ⟩

theorem HPair.proof_loop_div (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q}
    (hp : HPair G₀ ι E Db x D' x' h q) (hd : M.ADiv E Db (Tree.dagger b x) h q) :
    M.ADiv E D' (Tree.dagger b' x') h q := by
  obtain ⟨G, Kc, hx, hf, hG₀, hq, hKb, hK', kb, hK, kD'⟩ := hp.known hb hb' hN₀ hs₀
  have kb' := kb.mono hK
  have hsx : s₀ ∪ supp x ⊆ Db :=
    Finset.union_subset ((hs₀.trans hG₀).trans hKb) (Finset.subset_union_right.trans hK)
  exact ((hd.rounds hI hW hb hsx kb'.part kb'.env kb'.state).proof_rel hE hI hW hb hb' hbody hN₀ hs₀
    hp).div hb' ((hs₀.trans hG₀).trans hK')

end Round

section Heads

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q]

theorem ARRuns.proof_head (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {t' : Tree S.R Y}
    {h h' : W} {q q' : E.Q} {B N : Finset 𝔸} (r : M.ARRuns b E D e h q B N t' h' q') :
    ∀ x, e = b x → HKnown s₀ E (D, x, h, q) →
      ∃ (u : Finset 𝔸 × X × W × E.Q) (B₁ N₁ : Finset 𝔸) (e' : Tree S.R (Y ⊕ X)),
        (M.rsys b E).Reach (D, x, h, q) u ∧ HKnown s₀ E u ∧
        M.ARuns E u.1 (b u.2.1) u.2.2.1 u.2.2.2 B₁ N₁ e' h' q' ∧
        t' = Tree.bind e' (Sum.elim Tree.ret (Tree.dagger b)) ∧ D ∪ B ∪ N = u.1 ∪ B₁ ∪ N₁ := by
  induction r with
  | @here D e e' h h' q q' B N r₁ =>
    rintro x rfl hk
    exact ⟨(D, x, h, q), B, N, e', Sys.Reach.refl _, hk, r₁, rfl, rfl⟩
  | @next D e t' h h₁ h' q q₁ q' B₁ N₁ B₂ N₂ x₁ e₁ _ ih =>
    rintro x rfl ⟨hsc, hh, hN, hq⟩
    have kn : AKnown E D (b x) h q := ⟨hN, (hb.apply x).mono (Finset.coe_subset.2 hsc), hh, hq⟩
    have k₁ := e₁.known hI hW kn
    have hk' : HKnown s₀ E (D ∪ B₁ ∪ N₁, x₁, h₁, q₁) :=
      ⟨Finset.union_subset ((Finset.subset_union_left.trans hsc).trans
        (Finset.subset_union_left.trans Finset.subset_union_left))
        (supp_subset_of_supports_ret_inr k₁.tree), k₁.part, k₁.env, k₁.state⟩
    obtain ⟨bf, r₁, -⟩ := e₁.runs.flag false
    have hm₁ : (M.rsys b E).Reach (D, x, h, q) (D ∪ B₁ ∪ N₁, x₁, h₁, q₁) :=
      Sys.Reach.move (b := bf) ⟨B₁, N₁, r₁.exits rfl, rfl⟩
    obtain ⟨u, B₃, N₃, e', hr, hk, r, ht, hD⟩ := ih x₁ rfl hk'
    exact ⟨u, B₃, N₃, e', hm₁.trans hr, hk, r, ht, by rw [← hD]; exact head_eq⟩

theorem HRel.proof_start (hι : ∀ G x x' h, ι G x x' h → s₀ ∪ supp x ∪ supp x' ∪ supp h ⊆ G)
    {G D : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q} (hx : ι G x x' h) (hGD : G ⊆ D)
    (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q) :
    HRel D ι E (D, x, h, q) (D, x', h, q) := by
  refine ⟨1, fun _ _ => rfl, (one_smul _ _).symm, (one_smul _ _).symm, ?_⟩
  show HPair D ι E (D.map (1 : FinPerm 𝔸).toEmbedding) ((1 : FinPerm 𝔸) • x) D x' h q
  rw [FinPerm.map_eq_of_fixes (fun _ _ => rfl), one_smul]
  exact HPair.proof_start hι hx hGD hq hf

theorem proof_rsys_rel (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) :
    Sys.Sim (M.rsys b E) (M.rsys b' E) (HRel G₀ ι E) where
  step := fun _ _ _ _ h => h.elim
  bot := fun _ _ _ h => h.elim
  move := by
    rintro ⟨D, x, h, q⟩ ⟨D', x', h', q'⟩ f ⟨D₁, x₁, h₁, q₁⟩ ⟨π, hπ, hh', hq', hp⟩ ⟨B, N, e, hD₁⟩
    dsimp only at hh' hq' hp e hD₁
    subst hh' hq' hD₁
    have eπ := AExits.round_smul hE hb hN₀ hs₀ hπ e
    obtain ⟨σ, B', x₁', hσ, e', hp₁⟩ :=
      HPair.proof_round (E := E.flag) hE hI hW hb hb' hbody hN₀.flag hs₀ (hp.proof_flag false) eπ
    have hp₂ : HPair G₀ ι E.flag _ _ _ x₁' (σ • π • h₁) (E.withFlag (σ • π • q₁) f) := hp₁
    refine ⟨f, (D' ∪ B' ∪ (N.map π.toEmbedding).map σ.toEmbedding, x₁', σ • π • h₁,
      σ • π • q₁), ⟨B', _, e', rfl⟩, id, σ * π, ?_, (mul_smul _ _ _).symm,
      (mul_smul _ _ _).symm, ?_⟩
    · intro a ha
      rw [FinPerm.mul_apply, hπ a ha, hσ a ha]
    · show HPair G₀ ι E ((D ∪ B ∪ N).map (σ * π).toEmbedding) ((σ * π) • x₁) _ x₁'
        (σ • π • h₁) (σ • π • q₁)
      rw [map_mul_perm, Finset.map_union (f := π.toEmbedding),
        Finset.map_union (f := π.toEmbedding), mul_smul]
      exact hp₂.proof_of_flag

theorem HRel.proof_covers (hE : M.Equivariant)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {u : Finset 𝔸 × X × W × E.Q}
    {v : Finset 𝔸 × X' × W × E.Q} (hR : HRel G₀ ι E u v) {B N : Finset 𝔸}
    {e' : Tree S.R (Y ⊕ X)} {h' : W} {q' : E.Q}
    (r : M.ARuns E u.1 (b u.2.1) u.2.2.1 u.2.2.2 B N e' h' q') :
    ∃ τ : FinPerm 𝔸, (∀ a ∈ G₀, τ a = a) ∧
      M.ACovers E v.1 (Tree.dagger b' v.2.1) v.2.2.1 v.2.2.2 (τ • q') := by
  obtain ⟨D, x, h, q⟩ := u
  obtain ⟨D', x', h₀, q₀⟩ := v
  obtain ⟨π, hπ, hh, hq, hp⟩ := hR
  dsimp only at hh hq hp r ⊢
  subst hh hq
  have hbπ : ∀ x, π • b x = b (π • x) := hb π fun a ha => hπ a (hs₀ (Finset.mem_coe.1 ha))
  have rπ := r.smul hE hN₀ hπ
  rw [hbπ] at rπ
  obtain ⟨σ, hσ, hcv⟩ := hp.proof_covers hE hb hb' hbody hN₀ hs₀ rπ
  obtain ⟨B', N', e'', h'', r'⟩ := aCovers_iff.1 hcv
  refine ⟨σ * π, fun a ha => by rw [FinPerm.mul_apply, hπ a ha, hσ a ha], ?_⟩
  rw [mul_smul, Tree.dagger_fix]
  exact (r'.bind_left hb'.resume (hs₀.trans hp.proof_sub)).covers

theorem HRel.proof_divAt (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {u : Finset 𝔸 × X × W × E.Q}
    {v : Finset 𝔸 × X' × W × E.Q} (hR : HRel G₀ ι E u v) (hk : HKnown s₀ E u)
    {B N : Finset 𝔸} {e' : Tree S.R (Y ⊕ X)} {h' : W} {q' : E.Q}
    (r : M.ARuns E u.1 (b u.2.1) u.2.2.1 u.2.2.2 B N e' h' q')
    (hd : M.ADiv E (u.1 ∪ B ∪ N) (Tree.bind e' (Sum.elim Tree.ret (Tree.dagger b))) h' q') :
    ∃ τ : FinPerm 𝔸, (∀ a ∈ G₀, τ a = a) ∧
      M.ADivAt E v.1 (Tree.dagger b' v.2.1) v.2.2.1 v.2.2.2 (τ • q') := by
  obtain ⟨D, x, h, q⟩ := u
  obtain ⟨D', x', h₀, q₀⟩ := v
  obtain ⟨π, hπ, hh, hq, hp⟩ := hR
  obtain ⟨hsc, hhD, hN, hqD⟩ := hk
  dsimp only at hh hq hp r hd hsc hhD hN hqD ⊢
  subst hh hq
  have hπs : ∀ a ∈ (↑s₀ : Set 𝔸), π a = a := fun a ha => hπ a (hs₀ (Finset.mem_coe.1 ha))
  have hbπ : ∀ x, π • b x = b (π • x) := hb π hπs
  have hk' := hb'.resume
  have hs' : s₀ ⊆ D' := hs₀.trans hp.proof_sub
  have kn : AKnown E D (b x) h q := ⟨hN, (hb.apply x).mono (Finset.coe_subset.2 hsc), hhD, hqD⟩
  rcases ADiv.of_bind hI hW (r.known hI hW kn) hd with h1 | ⟨B₁, z, h₂, e₁, hd₁⟩
  · have rπ := r.smul hE hN₀ hπ
    rw [hbπ] at rπ
    have h1π := h1.smul hE hN₀ hπ
    rw [Finset.map_union, Finset.map_union] at h1π
    obtain ⟨σ, hσ, hdv⟩ := hp.proof_divAt hE hI hW hb hb' hbody hN₀ hs₀ rπ h1π
    obtain ⟨B', N', e'', h'', r', hd''⟩ := aDivAt_iff.1 hdv
    refine ⟨σ * π, fun a ha => by rw [FinPerm.mul_apply, hπ a ha, hσ a ha], ?_⟩
    rw [mul_smul, Tree.dagger_fix]
    exact (r'.bind_left hk' hs').divAt (ADiv.bind_left hk'
      (hs'.trans (Finset.subset_union_left.trans Finset.subset_union_left)) hd'')
  · cases z with
    | inl y => exact (ADiv.not_ret (x := y) hd₁).elim
    | inr x₂ =>
      have hd₁' : M.ADiv E (D ∪ B ∪ N ∪ B₁) (Tree.dagger b x₂) h₂ q' := hd₁
      have ef := (r.trans e₁.of_still.runs).exits rfl
      rw [Finset.union_empty] at ef
      have efπ := ef.smul hE hN₀ hπ
      rw [hbπ, Sum.smul_inr] at efπ
      obtain ⟨σ, B', x₂', hσ, e', hp₁⟩ := hp.proof_round hE hI hW hb hb' hbody hN₀ hs₀ efπ
      have hσs : ∀ a ∈ (↑s₀ : Set 𝔸), σ a = a := fun a ha => hσ a (hs₀ (Finset.mem_coe.1 ha))
      have hd₂ := (hd₁'.smul hE hN₀ hπ).smul hE hN₀ hσ
      have hd₃ : M.ADiv E ((D.map π.toEmbedding ∪ (B ∪ B₁).map π.toEmbedding ∪
          N.map π.toEmbedding).map σ.toEmbedding) (Tree.dagger b (σ • π • x₂)) (σ • π • h₂)
          (σ • π • q') := by
        rw [hb.dagger π hπs, hb.dagger σ hσs, div_eq, Finset.map_union (f := π.toEmbedding),
          Finset.map_union (f := π.toEmbedding)] at hd₂
        exact hd₂
      have hd₄ := hp₁.proof_loop_div hE hI hW hb hb' hbody hN₀ hs₀ hd₃
      refine ⟨σ * π, fun a ha => by rw [FinPerm.mul_apply, hπ a ha, hσ a ha], ?_⟩
      rw [mul_smul, Tree.dagger_fix]
      exact (e'.bind_ret hk' hs').divAt hd₄

theorem HRel.proof_term (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {u : Finset 𝔸 × X × W × E.Q}
    {v : Finset 𝔸 × X' × W × E.Q} (hR : HRel G₀ ι E u v) (ht : M.ATerm b E u) :
    M.AInfs E v.1 (Tree.dagger b' v.2.1) v.2.2.1 v.2.2.2 := by
  obtain ⟨D, x, h, q⟩ := u
  obtain ⟨D', x', h₀, q₀⟩ := v
  obtain ⟨π, hπ, hh, hq, hp⟩ := hR
  dsimp only at hh hq hp ht ⊢
  subst hh hq
  have hbπ : ∀ x, π • b x = b (π • x) := hb π fun a ha => hπ a (hs₀ (Finset.mem_coe.1 ha))
  have hk' := hb'.resume
  have hs' : s₀ ⊆ D' := hs₀.trans hp.proof_sub
  rw [Tree.dagger_fix]
  rcases ht with hi | ⟨B, N, y, h₁, q₁, e, hi⟩
  · have h1 := hi.smul hE hN₀ hπ
    rw [hbπ] at h1
    exact AInfs.bind_left hk' hs' (hp.proof_infs hE hI hW hb hb' hbody hN₀ hs₀ h1)
  · have eπ := e.smul hE hN₀ hπ
    rw [hbπ, Sum.smul_inl] at eπ
    obtain ⟨σ, B', z', G₁, Kc₁, hσ, e', hrel, hf₁, k₁, k', hG₀₁, hh₁, hq₁, hKb₁, hK'₁⟩ :=
      hp.proof_exits hE hI hW hb hb' hbody hN₀ hs₀ eπ
    rw [Sum.smul_inl] at hrel
    cases z' with
    | inr x₁' => exact False.elim hrel
    | inl y' =>
      have hi₂ := (hi.smul hE hN₀ hπ).smul hE hN₀ hσ
      rw [Tree.smul_ret, Tree.smul_ret, Finset.map_union (f := π.toEmbedding),
        Finset.map_union (f := π.toEmbedding)] at hi₂
      exact (e'.bind_ret hk' hs').infs
        (AInfs.proof_ret_change hE hI hW (hN₀.mono hG₀₁) hh₁ hq₁ hKb₁ hK'₁ hi₂)

end Heads

section Dagger

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q]

theorem RelHalf.proof_dagger_aux (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hι : ∀ G x x' h, ι G x x' h → s₀ ∪ supp x ∪ supp x' ∪ supp h ⊆ G)
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    {G : Finset 𝔸} {x : X} {x' : X'} {h : W} (hx : ι G x x' h) {D : Finset 𝔸} {q : E.Q}
    (hGD : G ⊆ D) (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q) :
    (∀ (B N : Finset 𝔸) (y : Y) (h' : W) (q'' : E.Q),
      M.AExits E D (Tree.dagger b x) h q B N y h' q'' →
        ∀ F : Finset 𝔸, ∃ (B' : Finset 𝔸) (y' : Y'),
          M.AExits E D (Tree.dagger b' x') h q B' N y' h' q'' ∧ Disjoint (B' \ B) F ∧
            ρ (D ∪ N ∪ (B ∪ B')) y y' h') ∧
    (∀ q' : E.Q, M.ACovers E D (Tree.dagger b x) h q q' →
      M.ACovers E D (Tree.dagger b' x') h q q') ∧
    (∀ q' : E.Q, M.ADivAt E D (Tree.dagger b x) h q q' →
      M.ADivAt E D (Tree.dagger b' x') h q q') ∧
    (M.AInfs E D (Tree.dagger b x) h q → M.AInfs E D (Tree.dagger b' x') h q) := by
  have hsD := (hι G x x' h hx).trans hGD
  have hιs : ∀ G x x' h, ι G x x' h → s₀ ⊆ G := fun G x x' h hx =>
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans
      Finset.subset_union_left)).trans (hι G x x' h hx)
  have hs : s₀ ⊆ D := (hιs G x x' h hx).trans hGD
  have hxD : supp x ⊆ D := (Finset.subset_union_right.trans (Finset.subset_union_left.trans
    Finset.subset_union_left)).trans hsD
  have hx'D : supp x' ⊆ D := (Finset.subset_union_right.trans Finset.subset_union_left).trans hsD
  have hhD : supp h ⊆ D := Finset.subset_union_right.trans hsD
  have hsx : s₀ ∪ supp x ⊆ D := Finset.union_subset hs hxD
  have kn : AKnown E D (b x) h q := ⟨hN, (hb.apply x).mono (Finset.coe_subset.2 hsx), hhD, hq⟩
  have hk : HKnown s₀ E (D, x, h, q) := ⟨hsx, hhD, hN, hq⟩
  have hR : HRel D ι E (D, x, h, q) (D, x', h, q) := HRel.proof_start hι hx hGD hq hf
  have hS := proof_rsys_rel (ρ := ρ) (ι := ι) hE hI hW hb hb' hbody hN hs
  have hc' : Supports (↑D : Set 𝔸) (Tree.dagger b' x') :=
    (hb'.dagger.apply x').mono (Finset.coe_subset.2 (Finset.union_subset hs hx'D))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B N y h' q'' e F
    exact (e.rounds hI hW hb (b x) (Tree.dagger_fix b x) kn hs).proof_rel hb' hιs hbody x x' G D rfl hx
      hGD (Finset.disjoint_union_left.2
        ⟨e.disjoint.mono_right Finset.subset_union_left, e.names_disjoint⟩) hN hq hf F
  · intro q' hcv
    obtain ⟨B, N, t', h', r⟩ := aCovers_iff.1 hcv
    obtain ⟨u, B₁, N₁, e', hr, -, r₁, -, -⟩ :=
      (r.rounds hI hW hb (b x) (Tree.dagger_fix b x) kn hs).proof_head hI hW hb x rfl hk
    obtain ⟨v, hr', hR₁⟩ := hS.reach hR hr
    obtain ⟨-, hr''⟩ := rsys_reach hb' hr' hs
    obtain ⟨τ, hτ, D'', c'', h'', r''⟩ := hR₁.proof_covers hE hb hb' hbody hN hs r₁
    exact ACovers.back hE hN hτ subset_rfl hc' hhD hq ⟨D'', c'', h'', hr''.trans r''⟩
  · intro q' hdv
    obtain ⟨B, N, t', h', r, hdiv⟩ := aDivAt_iff.1 hdv
    obtain ⟨u, B₁, N₁, e', hr, hku, r₁, rfl, hD⟩ :=
      (r.rounds hI hW hb (b x) (Tree.dagger_fix b x) kn hs).proof_head hI hW hb x rfl hk
    rw [hD] at hdiv
    obtain ⟨v, hr', hR₁⟩ := hS.reach hR hr
    obtain ⟨-, hr''⟩ := rsys_reach hb' hr' hs
    obtain ⟨τ, hτ, D'', c'', h'', r'', hd''⟩ :=
      hR₁.proof_divAt hE hI hW hb hb' hbody hN hs hku r₁ hdiv
    exact ADivAt.back hE hN hτ subset_rfl hc' hhD hq ⟨D'', c'', h'', hr''.trans r'', hd''⟩
  · intro hi
    rcases hi.rounds hI hW hb hsx hhD hN hq with hinf | ⟨u₁, hr, ht⟩
    · exact rsys_inf hb' (hS.inf hR hinf) hs
    · obtain ⟨v₁, hr', hR₁⟩ := hS.reach hR hr
      obtain ⟨-, hr''⟩ := rsys_reach hb' hr' hs
      exact Sys.Inf.of_reach hr'' (hR₁.proof_term hE hI hW hb hb' hbody hN hs ht)

end Dagger

theorem RelHalf.proof_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hι : ∀ G x x' h, ι G x x' h → s₀ ∪ supp x ∪ supp x' ∪ supp h ⊆ G)
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    {G : Finset 𝔸} {x : X} {x' : X'} {h : W} (hx : ι G x x' h) :
    M.RelHalf ρ G (Tree.dagger b x) (Tree.dagger b' x') h where
  exits := fun _ _ _ _ hGD hN hq hf =>
    (RelHalf.proof_dagger_aux hE hI hW hb hb' hι hbody hx hGD hN hq hf).1
  covers := fun _ _ _ _ hGD hN hq hf =>
    (RelHalf.proof_dagger_aux hE hI hW hb hb' hι hbody hx hGD hN hq hf).2.1
  divAt := fun _ _ _ _ hGD hN hq hf =>
    (RelHalf.proof_dagger_aux hE hI hW hb hb' hι hbody hx hGD hN hq hf).2.2.1
  infs := fun _ _ _ _ hGD hN hq hf =>
    (RelHalf.proof_dagger_aux hE hI hW hb hb' hι hbody hx hGD hN hq hf).2.2.2

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 X] [Nominal 𝔸 X'] [Nominal 𝔸 Y]
  [Nominal 𝔸 Y'] in
theorem proof_sumRel_flip {G : Finset 𝔸} {z : Y ⊕ X} {z' : Y' ⊕ X'} {h : W} :
    sumRel (fun G y' y h => ρ G y y' h) (fun G x' x h => ι G x x' h) G z' z h ↔
      sumRel ρ ι G z z' h := by
  cases z <;> cases z' <;> exact Iff.rfl

theorem RelNom.proof_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hι : ∀ G x x' h, ι G x x' h → s₀ ∪ supp x ∪ supp x' ∪ supp h ⊆ G)
    (hbody : ∀ G x x' h, ι G x x' h → M.RelNom (sumRel ρ ι) G (b x) (b' x') h)
    {G : Finset 𝔸} {x : X} {x' : X'} {h : W} (hx : ι G x x' h) :
    M.RelNom ρ G (Tree.dagger b x) (Tree.dagger b' x') h :=
  ⟨RelHalf.proof_dagger hE hI hW hb hb' hι (fun G x x' h hx => (hbody G x x' h hx).left) hx,
    RelHalf.proof_dagger (ρ := fun G y' y h => ρ G y y' h) (ι := fun G x' x h => ι G x x' h) hE hI hW
      hb' hb (fun G x' x h hx => by
        have := hι G x x' h hx
        intro a ha
        have := @this a
        simp only [Finset.mem_union] at ha this ⊢
        tauto)
      (fun G x' x h hx => (hbody G x x' h hx).right.mono subset_rfl
        fun _ _ _ _ hr => proof_sumRel_flip.2 hr) hx⟩

end Machine

end SSA
