module

public import Silmaril.Proofs.SSA.PoolTraces.Infinite
public import Silmaril.Proofs.SSA.PoolTraces.Divergence

/-! Derive a layer from each typed head. Combine the finite, divergent and
infinite observations and apply the order in both directions.

Based on Neel Krishnaswami’s *ssa-v2*, `lean/SSA/Thread/`,
`PoolHoles`. -/

public section

namespace SSA.Pool.PoolTraces.Proofs

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

section Equations

variable {𝔸 Fml X A : Type u} {S H : ActSig.{u}} {Φ : A → Head 𝔸 Fml S H X A}
  (r : Fill 𝔸 S Fml H) {a : A}

theorem plug_bot (he : Φ a = .bot) : plug Φ r a = ⊥ := by
  unfold plug
  rw [Tree.dagger_fix, he, body, Tree.bot_bind]

theorem plug_ret {x : X} (he : Φ a = .ret x) : plug Φ r a = Tree.ret x := by
  unfold plug
  rw [Tree.dagger_fix, he, body, Tree.ret_bind]
  rfl

theorem plug_node {α k} (he : Φ a = .node α k) :
    plug Φ r a = Tree.node α (fun z => plug Φ r (k z)) := by
  unfold plug
  rw [Tree.dagger_fix, he, body, Tree.bind_node]
  simp only [Tree.ret_bind, Sum.elim_inr]

theorem plug_hole {j γ k} (he : Φ a = .hole j γ k) :
    plug Φ r a = Tree.bind (r j γ) (fun z => plug Φ r (k z)) := by
  unfold plug
  rw [Tree.dagger_fix, he, body, Tree.bind_assoc]
  simp only [Tree.ret_bind, Sum.elim_inr]

theorem plug_silent (B : Set A) (ha : a ∈ B)
    (h : ∀ b ∈ B, ∃ d ∈ B, body r (Φ b) = Tree.ret (.inr d)) : plug Φ r a = ⊥ := by
  have stay : ∀ {b d}, Tree.Silent (fun a => body r (Φ a)) b d → b ∈ B → d ∈ B := by
    intro b d hbd
    induction hbd with
    | refl => exact id
    | step he _ ih =>
      intro hb
      obtain ⟨e, hmem, he'⟩ := h _ hb
      obtain rfl := Sum.inr.inj (Tree.ret_inj (he'.symm.trans he))
      exact ih hmem
  by_contra hn
  obtain ⟨d, hs, hd, _⟩ := Tree.dagger_ne_bot hn
  obtain ⟨e, _, he⟩ := h d (stay hs ha)
  exact hd e he

end Equations

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {A : Type u} [Nominal 𝔸 A] {J : Inv 𝔸 W Fml X A} {Q : Post 𝔸 W Fml X}
  {Sp : Stops 𝔸 W Fml} {D s : Finset 𝔸} {p : Part 𝔸 W Fml}
  {c c' : A → Tr 𝔸 Fml S (X ⊕ A)} {a : A} {v v' : Tr 𝔸 Fml S (X ⊕ A)}

variable {H : ActSig.{u}} [∀ j, Nominal 𝔸 (H.Arg j)] [∀ j, Nominal 𝔸 (H.Ret j)]
  {ty : HoleTy 𝔸 W Fml H} {Φ : A → Head 𝔸 Fml S H X A} {r r' : Fill 𝔸 S Fml H}

private theorem nextHead (ht : Typed M sem ty J s Φ) (h : J Q Sp D a p) :
    Layer M sem J Q Sp D (Tree.ret (.inr a)) (Tree.ret (.inr a)) p :=
  .next (ht.address h) h subset_rfl (fun _ _ h' => (ht.post h).1 h') (fun _ _ h' => (ht.post h).2 h')

private theorem derive (ht : Typed M sem ty J s Φ)
    (hr : Fill.Has M sem ty s r) (hr' : Fill.Has M sem ty s r')
    (hle : ∀ j γ D p₁ f p, s ⊆ D → supp γ ⊆ D → supp p₁ ⊆ D → p₁ ∈ ty.pre j γ → Join p₁ f p →
      r j γ = r' j γ ∨ Le M sem D (r j γ) (r' j γ) p) :
    Recursive M sem J s (fun a => body r (Φ a)) (fun a => body r' (Φ a)) := by
  refine ⟨ht.supports r hr.1, ht.supports r' hr'.1, ht.known, ht.post, ?_⟩
  intro Q Sp D a p hj
  have hSp := (ht.post hj).2
  have hD := ht.known hj
  have hv := ht.head hj
  change Layer M sem J Q Sp D (body r (Φ a)) (body r' (Φ a)) p
  have hret : FunSupports (↑D : Set 𝔸) (fun z : A => (Tree.ret (.inr z) : Tr 𝔸 Fml S (X ⊕ A))) :=
    fun π _ z => by rw [Tree.smul_ret, Sum.smul_inr]
  generalize Φ a = n at hv ⊢
  cases hv with
  | bot =>
    have hb := Machine.safeD_bot (M := M) (sem := sem) (X := A) (fun _ => ∅) Sp D p
    have hh := Layer.seq (J := J) (Q := Q) (fun _ _ _ => subset_rfl) hSp hb hb (.inl rfl) hret hret
      fun _ _ _ _ _ he => he.elim
    simpa only [body, Tree.bot_bind] using hh
  | ret hx hq => exact .done hx hq
  | node hm hb hc =>
    have hh := Layer.seq hm hSp hb hb (.inl rfl) hret hret fun i z p' hi hz hp =>
      nextHead ht (hc i z p' hi hz hp)
    simpa only [body, Tree.bind_node, Tree.ret_bind] using hh
  | fork hP hpc he hs hc hp =>
    exact .fork hP hpc he hs hs
      (fun a ha pc pp hc' he => nextHead ht (hc a ha pc pp hc' he))
      (fun a ha pc pp pp' hc' he he' => nextHead ht (hp a ha pc pp pp' hc' he he'))
  | @hole j γ k p₁ f P hj hp hγ hp₁ hm hf hk hc =>
    have hb := ((hr.2 _ _ _ _ hD hγ hp₁ hp).frame hj).conseq (Sp' := Sp) hf (fun _ _ ⟨_, _, h⟩ => h.elim)
    have hb' := ((hr'.2 _ _ _ _ hD hγ hp₁ hp).frame hj).conseq (Sp' := Sp) hf (fun _ _ ⟨_, _, h⟩ => h.elim)
    have hs : FunSupports (↑D : Set 𝔸) (fun z => (Tree.ret (.inr (k z)) : Tr 𝔸 Fml S (X ⊕ A))) :=
      fun π hπ z => by rw [Tree.smul_ret, Sum.smul_inr, hk π hπ]
    exact .seq hm hSp hb hb' (hle _ _ _ _ _ _ hD hγ hp₁ hp hj) hs hs
      fun i z p' hi hz hp => nextHead ht (hc i z p' hi hz hp)

theorem plug_safe (ht : Typed M sem ty J s Φ) (hr : Fill.Has M sem ty s r)
    (hj : J Q Sp D a p) : M.SafeD sem Q Sp D (plug Φ r a) p :=
  safe (derive ht hr hr (fun _ _ _ _ _ _ _ _ _ _ _ => .inl rfl)) hj

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
include hW hM hE hI hsem

theorem recursiveLe (h : Recursive M sem J s c c') (ha : Supports (↑D : Set 𝔸) a)
    (hj : J Q Sp D a p) : LeS M sem Sp D (Tree.dagger c a) (Tree.dagger c' a) p := by
  have H : Progress M sem J s s c c' := ⟨⟨hW, hM, hE, hI, hsem⟩, h, subset_rfl⟩
  have hfin := finiteLayer hW hM hE hI hsem h ha hj
  have hm := (h.post hj).2
  have hwin : ∀ D₁, D ⊆ D₁ → (windows M sem J).ok Sp D₁ (Tree.ret (.inr a)) p :=
    fun _ hd => .next ha hj hd (fun _ _ _ _ _ => trivial) (fun _ _ h => hm h)
  refine ⟨(safe h hj).conseq (fun _ _ _ => trivial) (fun _ => subset_rfl),
    (safe (recursiveRight h) hj).conseq (fun _ _ _ => trivial) (fun _ => subset_rfl),
    ⟨hfin.ends, hfin.covers, ?_, ?_⟩⟩
  · intro E _ D₁ q t T o hd hk ho hf q' hv
    exact divergentContexts H ((h.known hj).trans hd) (Tree.supports_ret_iff.2 (supports_mono hd ha))
      (hwin _ hd) ho hm hk hf q' hv
  · intro E _ D₁ q t T o hd hk ho hf hv
    exact infiniteContexts H ((h.known hj).trans hd) (Tree.supports_ret_iff.2 (supports_mono hd ha))
      (hwin _ hd) ho hm hk hf hv

theorem plug_le (ht : Typed M sem ty J s Φ) (hr : Fill.Has M sem ty s r)
    (hr' : Fill.Has M sem ty s r') (hl : Fill.Le M sem ty s r r') (hj : J Q Sp D a p) :
    LeS M sem Sp D (plug Φ r a) (plug Φ r' a) p := by
  have hh := derive ht hr hr' (fun _ _ _ _ _ _ hd hγ hp hpre he =>
    .inr (Le.frame hW hsem (hl _ _ _ _ hd hγ hp hpre) he))
  exact recursiveLe hW hM hE hI hsem hh (ht.address hj) hj

theorem plug_equiv (ht : Typed M sem ty J s Φ) (hr : Fill.Has M sem ty s r)
    (hr' : Fill.Has M sem ty s r') (he : Fill.Equiv M sem ty s r r') (hj : J Q Sp D a p) :
    EquivS M sem Sp D (plug Φ r a) (plug Φ r' a) p :=
  ⟨plug_le hW hM hE hI hsem ht hr hr' (fun j γ i p a b c d => (he j γ i p a b c d).1) hj,
   plug_le hW hM hE hI hsem ht hr' hr (fun j γ i p a b c d => (he j γ i p a b c d).2) hj⟩

end SSA.Pool.PoolTraces.Proofs
