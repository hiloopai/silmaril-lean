module

public import Silmaril.SSA.PoolTraces.Comparison.Choice.Defs

/-! Simulations up to a result, and admissibility of the choice of continuation.

Adapted from **Neel Krishnaswami**, *ssa-v2*,
`lean/SSA/Thread/PoolGuess.lean` at
`a71b579832bf8f7b353cd4e1b8583e1b9f59672a`. See `docs/ssa/guides/ssa-pool-comparison.md`. -/

@[expose] public section

universe u

namespace SSA

namespace Sys

variable {St : Type*}

namespace AgreeM

variable {U V : Sys St} {Tk : St → Bool → St → Prop}

theorem proof_reach (h : AgreeM U V Tk) {u u' : St} (hr : U.Reach u u') :
    V.Reach u u' ∨ ∃ w₁ b w₂, V.Reach u w₁ ∧ U.move w₁ b w₂ ∧ Tk w₁ b w₂ ∧ U.Reach w₂ u' := by
  induction hr with
  | refl => exact Or.inl (Reach.refl u)
  | @tail u₁ u₂ h₁ ht ih =>
    rcases ih with hv | ⟨w₁, b, w₂, h1, h2, h3, h4⟩
    · rcases ht with hs | ⟨b, hm⟩
      · exact Or.inl (hv.trans (Reach.step (h.step _ _ hs)))
      · rcases h.move _ _ _ hm with hm' | hk
        · exact Or.inl (hv.trans (Reach.move hm'))
        · exact Or.inr ⟨u₁, b, u₂, hv, hm, hk, Reach.refl _⟩
    · exact Or.inr ⟨w₁, b, w₂, h1, h2, h3, h4.tail ht⟩

theorem proof_div (h : AgreeM U V Tk) {u : St} (hd : U.Div u) : V.Div u :=
  ⟨fun x => U.Div x, hd, fun x hx => by
    rcases hx.unfold with hb | ⟨x', hs, hd'⟩
    · exact Or.inl (h.bot x hb)
    · exact Or.inr ⟨x', h.step _ _ hs, hd'⟩⟩

theorem proof_inf (h : AgreeM U V Tk) {u : St} (hi : U.Inf u) :
    V.Inf u ∨ ∃ w₁ b w₂, V.Reach u w₁ ∧ U.move w₁ b w₂ ∧ Tk w₁ b w₂ ∧ U.Inf w₂ := by
  by_cases hex : ∃ w₁ b w₂, V.Reach u w₁ ∧ U.move w₁ b w₂ ∧ Tk w₁ b w₂ ∧ U.Inf w₂
  · exact Or.inr hex
  · refine Or.inl ⟨fun x => V.Reach u x ∧ U.Inf x, ⟨Reach.refl u, hi⟩, ?_⟩
    rintro x ⟨hvx, hix⟩
    obtain ⟨x₁, x₂, hr, hm, hi₂⟩ := hix.unfold
    rcases h.proof_reach hr with hv | ⟨w₁, b, w₂, h1, h2, h3, h4⟩
    · rcases h.move _ _ _ hm with hm' | hk
      · exact ⟨x₁, x₂, hv, hm', hvx.trans (hv.trans (Reach.move hm')), hi₂⟩
      · exact (hex ⟨x₁, true, x₂, hvx.trans hv, hm, hk, hi₂⟩).elim
    · exact (hex ⟨w₁, b, w₂, hvx.trans h1, h2, h3, Inf.of_reach h4 (Inf.of_move hm hi₂)⟩).elim

theorem proof_sim_of_inv (h : AgreeM U V Tk) {I : St → Prop}
    (hstep : ∀ u u', I u → U.step u u' → I u') (hmove : ∀ u b u', I u → U.move u b u' → I u')
    (hno : ∀ u b u', I u → ¬ Tk u b u') : Sim U V (fun u v => v = u ∧ I u) where
  step := by
    rintro u _ u' ⟨rfl, hI⟩ hs
    exact ⟨u', h.step _ _ hs, rfl, hstep _ _ hI hs⟩
  move := by
    rintro u _ b u' ⟨rfl, hI⟩ hm
    rcases h.move _ _ _ hm with hm' | hk
    · exact ⟨b, u', hm', id, rfl, hmove _ _ _ hI hm⟩
    · exact (hno _ _ _ hI hk).elim
  bot := by
    rintro u _ ⟨rfl, -⟩ hb
    exact h.bot _ hb

end AgreeM

section XLe

variable {𝔻 P P' P'' Q : Type*}

theorem XLe.proof_of_sim {U : Sys (𝔻 × P × Q)} {V : Sys (𝔻 × P' × Q)}
    {R : 𝔻 × P × Q → 𝔻 × P' × Q → Prop} (hS : Sim U V R) (hq : ∀ u v, R u v → v.2.2 = u.2.2)
    {u : 𝔻 × P × Q} {v : 𝔻 × P' × Q} (hR : R u v) : XLe U V u v where
  infs := hS.inf hR
  covers u' hr := by
    obtain ⟨v', hv, hR'⟩ := hS.reach hR hr
    exact ⟨v', hv, hq _ _ hR'⟩
  divAt u' hr hd := by
    obtain ⟨v', hv, hR'⟩ := hS.reach hR hr
    exact ⟨v', hv, hq _ _ hR', hS.div hR' hd⟩

theorem XLe.proof_trans {U : Sys (𝔻 × P × Q)} {V : Sys (𝔻 × P' × Q)} {W : Sys (𝔻 × P'' × Q)}
    {u : 𝔻 × P × Q} {v : 𝔻 × P' × Q} {w : 𝔻 × P'' × Q} (h : XLe U V u v) (h' : XLe V W v w) :
    XLe U W u w where
  infs hi := h'.infs (h.infs hi)
  covers u' hr := by
    obtain ⟨v', hv, e⟩ := h.covers u' hr
    obtain ⟨w', hw, e'⟩ := h'.covers v' hv
    exact ⟨w', hw, e'.trans e⟩
  divAt u' hr hd := by
    obtain ⟨v', hv, e, hd'⟩ := h.divAt u' hr hd
    obtain ⟨w', hw, e', hd''⟩ := h'.divAt v' hv hd'
    exact ⟨w', hw, e'.trans e, hd''⟩

end XLe

end Sys

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' X X' Y Z Z' : Type u}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_lrel_noRes_of {Rx : Z → Z' → Prop} {l : MvLbl 𝔸 W Fml Z} {l' : MvLbl 𝔸 W Fml Z'}
    {l₀ : MvLbl 𝔸 W Fml Y} (h : LRel NoRes l l₀) (hl : LRel Rx l l') : LRel NoRes l' l₀ := by
  cases h with
  | quiet =>
    cases hl
    exact .quiet
  | node l₁ =>
    cases hl
    exact .node l₁
  | cont t p o hx => exact hx.elim

omit [Infinite 𝔸] in
theorem proof_fmap_erase_insert {β : Type*} {m : FMap 𝔸 β} {a : 𝔸} (h : m.val a = none) (b : β) :
    (m.insert a b).erase a = m :=
  FMap.ext_val (funext fun k => by
    by_cases hka : k = a
    · subst hka
      rw [FMap.val_erase_self, h]
    · rw [FMap.val_erase_of_ne _ hka, FMap.val_insert_of_ne _ hka])

omit [Infinite 𝔸] in
theorem proof_fmap_insert_erase {β : Type*} (m : FMap 𝔸 β) (a : 𝔸) (b : β) :
    (m.erase a).insert a b = m.insert a b :=
  FMap.ext_val (funext fun k => by
    by_cases hka : k = a
    · subst hka
      rw [FMap.val_insert_self, FMap.val_insert_self]
    · rw [FMap.val_insert_of_ne _ hka, FMap.val_insert_of_ne _ hka, FMap.val_erase_of_ne _ hka])

omit [Infinite 𝔸] in
theorem proof_fmap_erase_eq_self {β : Type*} {m : FMap 𝔸 β} {a : 𝔸} (h : m.val a = none) :
    m.erase a = m :=
  FMap.ext_val (funext fun k => by
    by_cases hka : k = a
    · subst hka
      rw [FMap.val_erase_self, h]
    · rw [FMap.val_erase_of_ne _ hka])

omit [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Infinite 𝔸] in
theorem Cfg.proof_setThr_putTok_drop (σ : Cfg 𝔸 S W Fml X) (t : 𝔸)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    (((σ.dropThr t).dropTok t).setThr t c p).putTok t (σ.tok.val t) = σ.setThr t c p := by
  obtain ⟨T, pool, tok, out, rest⟩ := σ
  have e1 : (pool.erase t).insert t (c, p) = pool.insert t (c, p) := proof_fmap_insert_erase _ _ _
  cases h : tok.val t with
  | none =>
    have e2 : (tok.erase t).erase t = tok := by
      rw [proof_fmap_erase_eq_self (FMap.val_erase_self _ _), proof_fmap_erase_eq_self h]
    simp [Cfg.setThr, Cfg.dropThr, Cfg.dropTok, Cfg.putTok, e1, e2]
  | some Q =>
    have e2 : (tok.erase t).insert t Q = tok := by
      rw [proof_fmap_insert_erase, fmap_insert_eq_self h]
    simp [Cfg.setThr, Cfg.dropThr, Cfg.dropTok, Cfg.putTok, e1, e2]

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem proof_head_img (μ : A → A') {w : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} (hw : w ≠ ⊥) :
    Head (Img μ) (ImgX μ) w (Tree.bind w (Tree.rmap μ)) := by
  rcases Tree.cases w with rfl | ⟨x, rfl⟩ | ⟨α, κ, rfl⟩
  · exact (hw rfl).elim
  · rw [Tree.ret_bind]
    cases x with
    | inl y =>
      show Head _ _ (Tree.ret (Sum.inl y)) (Tree.ret (Sum.inl y))
      exact .ret rfl
    | inr a =>
      show Head _ _ (Tree.ret (Sum.inr a)) (Tree.ret (Sum.inr (μ a)))
      exact .ret rfl
  · rw [Tree.bind_node]
    exact .node fun r => rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem proof_img_bot {μ : A → A'} {w : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    (h : Tree.bind w (Tree.rmap μ) = (⊥ : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))) : w = ⊥ := by
  rcases Tree.cases w with rfl | ⟨x, rfl⟩ | ⟨α, κ, rfl⟩
  · rfl
  · rw [Tree.ret_bind] at h
    cases x with
    | inl y => exact (Tree.bot_ne_ret _ h.symm).elim
    | inr a => exact (Tree.bot_ne_ret _ h.symm).elim
  · rw [Tree.bind_node] at h
    exact (Tree.bot_ne_node _ _ h.symm).elim

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 A']
  [Nominal 𝔸 X] [Nominal 𝔸 X'] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Z'] {M : Machine 𝔸 S W}

theorem Kept.proof_gone {t : 𝔸} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} (h : Kept M sem t Q D σ g)
    (hp : σ.pool.val t = none) (ho : ∀ s, σ.out.val s = none) :
    Kept M sem t (fun _ => ∅) D σ g :=
  ⟨⟨h.good.fits, fun s c p hs => (h.good.safe s c p hs).conseq (fun _ _ he => by
      have hst : s ≠ t := fun e => by
        subst e
        rw [hp] at hs
        cases hs
      exact (hst he.1).elim) (fun _ => subset_rfl)⟩,
    fun s x p e => by
      rw [ho s] at e
      cases e⟩

section Moves

variable {E : Env 𝔸 W Fml Y} {F : E.Q → Prop}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {x x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {B N : Finset 𝔸} {acc : Bool}

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_resume_guess {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {l : MvLbl 𝔸 W Fml Z}
    (h : (E.resume M sem d F).move x B N l acc x')
    (hl : ∀ s z r o, l = MvLbl.cont s z r o → Rs z r (d z)) :
    (E.guess M sem Rs F).move x B N l acc x' := by
  have h' : (RsThr M sem E d x B N l x' ∧ (acc = true → F x.2.2)) ∨
      ∃ l₀, LRel NoRes l l₀ ∧ BsEnv sem E x B N l₀ acc x' := h
  rcases h' with ⟨hr, hacc⟩ | hbs
  · refine Or.inl ⟨?_, hacc⟩
    cases hr with
    | thr hl' hb => exact GsThr.thr hl' hb
    | resume h1 h2 h3 => exact GsThr.resume h1 h2 (hl _ _ _ _ rfl) h3
  · exact Or.inr hbs

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_guess_resume {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {l : MvLbl 𝔸 W Fml Z}
    (h : (E.guess M sem Rs F).move x B N l acc x')
    (hl : ∀ s z r o u, l = MvLbl.cont s z r o → Rs z r u → u = d z) :
    (E.resume M sem d F).move x B N l acc x' := by
  have h' : (GsThr M sem E Rs x B N l x' ∧ (acc = true → F x.2.2)) ∨
      ∃ l₀, LRel NoRes l l₀ ∧ BsEnv sem E x B N l₀ acc x' := h
  rcases h' with ⟨hr, hacc⟩ | hbs
  · refine Or.inl ⟨?_, hacc⟩
    cases hr with
    | thr hl' hb => exact RsThr.thr hl' hb
    | resume h1 h2 h3 h4 =>
      obtain rfl := hl _ _ _ _ _ rfl h3
      exact RsThr.resume h1 h2 h4
  · exact Or.inr hbs

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Z'] in
theorem proof_guess_map {Rs' : Z' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {Rx : Z → Z' → Prop} {l : MvLbl 𝔸 W Fml Z} {l' : MvLbl 𝔸 W Fml Z'}
    (h : (E.guess M sem Rs F).move x B N l acc x') (hl : LRel Rx l l')
    (hR : ∀ s z z' r o u, l = MvLbl.cont s z r o → Rx z z' → Rs z r u → Rs' z' r u) :
    (E.guess M sem Rs' F).move x B N l' acc x' := by
  have h' : (GsThr M sem E Rs x B N l x' ∧ (acc = true → F x.2.2)) ∨
      ∃ l₀, LRel NoRes l l₀ ∧ BsEnv sem E x B N l₀ acc x' := h
  rcases h' with ⟨hr, hacc⟩ | ⟨l₀, hl₀, hbs⟩
  · refine Or.inl ⟨?_, hacc⟩
    cases hr with
    | thr hl₀ hb => exact GsThr.thr (proof_lrel_noRes_of hl₀ hl) hb
    | resume h1 h2 h3 h4 =>
      cases hl with
      | cont _ _ _ hx => exact GsThr.resume h1 h2 (hR _ _ _ _ _ _ rfl hx h3) h4
  · exact Or.inr ⟨l₀, proof_lrel_noRes_of hl₀ hl, hbs⟩

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_guess_cont_inv {s : 𝔸} {z : Z} {r : Part 𝔸 W Fml} {o : Option Fml}
    (h : (E.guess M sem Rs F).move x B N (.cont s z r o) acc x') :
    ∃ (u : Tree (thrSigF 𝔸 Fml S).R Y) (g₁' : Part 𝔸 W Fml), Rs z r u ∧ s ∉ x.1.pool.dom ∧
      s ∉ x.1.out.dom ∧
      BigJoin (((x.1.setThr s u r).putTok s o).part (E.part x.2.2))
        ((x.1.setThr s u r).putTok s o).slots g₁' ∧
      x' = ((x.1.setThr s u r).putTok s o, g₁', x.2.2) := by
  have h' : (GsThr M sem E Rs x B N (.cont s z r o) x' ∧ (acc = true → F x.2.2)) ∨
      ∃ l₀, LRel NoRes (.cont s z r o : MvLbl 𝔸 W Fml Z) l₀ ∧ BsEnv sem E x B N l₀ acc x' := h
  rcases h' with ⟨hr, -⟩ | ⟨l₀, hl₀, -⟩
  · cases hr with
    | thr hl' _ => exact hl'.not_cont.elim
    | resume h1 h2 h3 h4 => exact ⟨_, _, h3, h1, h2, h4, rfl⟩
  · exact hl₀.not_cont.elim

end Moves

theorem Env.Named.proof_guess (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (hRs : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z r u, Rs z r u → Rs (π • z) (π • r) (π • u))
    (hRs' : ∀ z r u, Rs z r u → ∀ s : Finset 𝔸, G ⊆ s → supp z ⊆ s → supp r ⊆ s →
      Supports (↑s : Set 𝔸) u)
    (hN : E.Named G) (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) :
    (E.guess M sem Rs F).Named G where
  part π hπ x := rfl
  move π hπ x B N l acc x' hm := by
    have hm' : (GsThr M sem E Rs x B N l x' ∧ (acc = true → F x.2.2)) ∨
        ∃ l₀, LRel NoRes l l₀ ∧ BsEnv sem E x B N l₀ acc x' := hm
    rcases hm' with ⟨hr, hacc⟩ | ⟨l₀, hl, hm'⟩
    · refine Or.inl ⟨?_, fun h => hF π hπ _ (hacc h)⟩
      cases hr with
      | thr hl hb => exact GsThr.thr (hl.smul_noRes π) (hb.smul hE hsem hN hπ)
      | @resume σ₂ g₁ g₁' q s z r o u hsp hso hu hprod =>
        have h1 : GsThr M sem E Rs (π • σ₂, π • g₁, π • q) ∅ ∅
            (.cont (π s) (π • z) (π • r) (π • o))
            (((π • σ₂).setThr (π s) (π • u) (π • r)).putTok (π s) (π • o), π • g₁',
              π • q) := by
          refine GsThr.resume (fun h => hsp (FMap.mem_smul_dom.1 h))
            (fun h => hso (FMap.mem_smul_dom.1 h)) (hRs π hπ z r u hu) ?_
          have h2 := Cfg.prod_smul π hprod
          rw [← Cfg.slots_smul, Cfg.smul_putTok, Cfg.smul_setThr, ← hN.part π hπ] at h2
          exact h2
        rw [← Cfg.smul_setThr, ← Cfg.smul_putTok] at h1
        exact h1
    · exact Or.inr ⟨π • l₀, hl.smul_noRes π, hm'.smul hsem hN hπ⟩
  known x B N l acc x' hm := by
    have hm' : (GsThr M sem E Rs x B N l x' ∧ (acc = true → F x.2.2)) ∨
        ∃ l₀, LRel NoRes l l₀ ∧ BsEnv sem E x B N l₀ acc x' := hm
    rcases hm' with ⟨hr, -⟩ | ⟨l₀, -, hm'⟩
    · cases hr with
      | thr _ hb => exact hb.known hW
      | resume _ _ _ _ => exact Finset.Subset.refl _
    · exact hm'.known hN
  made s x B N l acc x' hGs hx hm := by
    have hm' : (GsThr M sem E Rs x B N l x' ∧ (acc = true → F x.2.2)) ∨
        ∃ l₀, LRel NoRes l l₀ ∧ BsEnv sem E x B N l₀ acc x' := hm
    rcases hm' with ⟨hr, -⟩ | ⟨l₀, hl, hm'⟩
    · cases hr with
      | thr hl hb =>
        obtain ⟨h1, h2⟩ := hb.made hW hM hI hN hGs hx
        obtain ⟨e1, e2⟩ := hl.names_noRes
        rw [e1]
        exact ⟨h1, MvLbl.supports_iff.2 (e2 ▸ MvLbl.supports_iff.1 h2)⟩
      | @resume σ₂ g₁ g₁' q t z r o u hsp hso hu hprod =>
        have hσ : Supports (↑s : Set 𝔸) σ₂ := fun π hπ => congrArg Prod.fst (hx π hπ)
        have hq : Supports (↑s : Set 𝔸) q := fun π hπ => congrArg (fun y => y.2.2) (hx π hπ)
        have hss : s ⊆ s ∪ ∅ ∪ (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given :=
          Finset.subset_union_left.trans Finset.subset_union_left
        have hgv : (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given
            ⊆ s ∪ ∅ ∪ (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given := Finset.subset_union_right
        have ht : t ∈ s ∪ ∅ ∪ (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given :=
          hgv (Finset.mem_union_left _ (Finset.mem_singleton_self t))
        have hz : supp z ⊆ s ∪ ∅ ∪ (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given := fun a ha =>
          hgv (Finset.mem_union_right _ (Finset.mem_union_left _ ha))
        have hr : supp r ⊆ s ∪ ∅ ∪ (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given := fun a ha =>
          hgv (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ha)))
        have ho : supp o ⊆ s ∪ ∅ ∪ (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given := fun a ha =>
          hgv (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ ha)))
        have hdz : Supports (↑(s ∪ ∅ ∪ (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given) : Set 𝔸) u :=
          hRs' z r u hu _ (hGs.trans hss) hz hr
        have hq' := hq.mono (Finset.coe_subset.2 hss)
        have h1 := Cfg.supports_putTok (Cfg.supports_setThr (hσ.mono (Finset.coe_subset.2 hss))
          (Finset.mem_coe.2 ht) hdz (supports_iff_supp.2 hr)) (Finset.mem_coe.2 ht)
          (supports_iff_supp.2 ho)
        exact ⟨supports_pair h1 (supports_pair (Cfg.supports_prod h1
          (supports_iff_supp.2 (hN.supp_part (hGs.trans hss) hq')) hprod) hq'),
          MvLbl.supports_iff.2 hgv⟩
    · obtain ⟨h1, h2⟩ := hm'.made hN hGs hx
      obtain ⟨e1, e2⟩ := hl.names_noRes
      rw [e1]
      exact ⟨h1, MvLbl.supports_iff.2 (e2 ▸ MvLbl.supports_iff.1 h2)⟩
  fresh x B N l acc x' hm := by
    have hm' : (GsThr M sem E Rs x B N l x' ∧ (acc = true → F x.2.2)) ∨
        ∃ l₀, LRel NoRes l l₀ ∧ BsEnv sem E x B N l₀ acc x' := hm
    rcases hm' with ⟨hr, -⟩ | ⟨l₀, hl, hm'⟩
    · cases hr with
      | thr hl hb =>
        rw [hl.made_noRes]
        exact hb.fresh
      | resume _ _ _ _ => exact Finset.empty_subset _
    · rw [hl.made_noRes]
      exact hm'.fresh hN

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [Nominal 𝔸 X'] in
theorem proof_sim_rel {E₁ : Env 𝔸 W Fml X} {E₂ : Env 𝔸 W Fml X'}
    {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X' → Prop} {Rx : X → X' → Prop}
    {Rq : E₁.Q → E₂.Q → Prop} {I : Finset 𝔸 × Cfg 𝔸 S W Fml X × E₁.Q → Prop}
    (hhead : ∀ c c', Rt c c' → c ≠ ⊥ → Head Rt Rx c c')
    (hbot : ∀ c', Rt ⊥ c' → c' = ⊥)
    (hpart : ∀ q q', Rq q q' → E₂.part q' = E₁.part q)
    (hIs : ∀ u u', I u → (sys M sem E₁).step u u' → I u')
    (hIm : ∀ u acc u', I u → (sys M sem E₁).move u acc u' → I u')
    (hmove : ∀ u q' B N l l' acc q₁, I u → Rq u.2.2 q' → LRel Rx l l' →
      (∀ s z r o, l = MvLbl.cont s z r o → u.2.1.out.val s = some (z, r)) →
      E₁.move u.2.2 B N l acc q₁ → ∃ q₁', E₂.move q' B N l' acc q₁' ∧ Rq q₁ q₁') :
    Sys.Sim (sys M sem E₁) (sys M sem E₂)
      (fun u v => v.1 = u.1 ∧ PRel Rt Rx u.2.1 v.2.1 ∧ Rq u.2.2 v.2.2 ∧ I u) where
  step := by
    rintro u ⟨_, τ, q'⟩ u' ⟨rfl, hR, hq, hI⟩ hs
    have hI' := hIs u u' hI hs
    have hs' : EStep M sem E₁.part u u' := hs
    cases hs' with
    | @mk D σ σ' q s B N z hF hst hd =>
      obtain ⟨τ', hst', hR'⟩ := Step.rel hR hst fun c c' p h1 h2 hne => by
        obtain ⟨c'', h3, hRt⟩ := hR.thr h1
        obtain rfl : c'' = c' := congrArg Prod.fst (Option.some.inj (h3.symm.trans h2))
        exact hhead c c'' hRt hne
      have e := hpart q q' hq
      refine ⟨(D ∪ N ∪ supp z.1, τ', q'), ?_, rfl, hR', hq, hI'⟩
      exact EStep.mk (part := E₂.part) (by rw [e]; exact hR.fitsAt hF) (by rw [e]; exact hst') hd
  move := by
    rintro u ⟨_, τ, q'⟩ acc u' ⟨rfl, hR, hq, hI⟩ hm
    have hI' := hIm u acc u' hI hm
    have hm' : EMove sem E₁.part (fun q B N l q' => E₁.move q B N l acc q') u u' := hm
    cases hm' with
    | @mk D σ σ' q q₁ B N l z hF hmE hmv hfit hd =>
      obtain ⟨l', τ', hmv', hR', hl⟩ := hmv.rel hR
      obtain ⟨q₁', hmE', hq'⟩ := hmove (D, σ, q) q' B N l l' acc q₁ hI hq hl
        (fun s z₀ r o e => by
          subst e
          exact hmv.cont_out) hmE
      have e := hpart q q' hq
      have e' := hpart q₁ q₁' hq'
      refine ⟨acc, (D ∪ N ∪ supp z.1, τ', q₁'), ?_, id, rfl, hR', hq', hI'⟩
      exact EMove.mk (part := E₂.part) (by rw [e]; exact hR.fitsAt hF) hmE'
        (by rw [e, e']; exact hmv') (by rw [e']; exact hR'.fits_iff.2 hfit) hd
  bot := by
    rintro u v ⟨-, hR, -, -⟩ ⟨t, p, ht⟩
    obtain ⟨c', h1, hRt⟩ := hR.thr ht
    rw [hbot c' hRt] at h1
    exact ⟨t, p, h1⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y] in
theorem proof_gate_sim_rel {E₁ : Env 𝔸 W Fml (Y ⊕ A)} {E₂ : Env 𝔸 W Fml (Y ⊕ A')}
    {ok₁ : E₁.Q → Prop} {ok₂ : E₂.Q → Prop}
    {Rt : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A) → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A') → Prop}
    {Rx : Y ⊕ A → Y ⊕ A' → Prop} {Rq₀ : E₁.Q → E₂.Q → Prop}
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (E₁.gate ok₁).Q → Prop}
    (hhead : ∀ c c', Rt c c' → c ≠ ⊥ → Head Rt Rx c c')
    (hbot : ∀ c', Rt ⊥ c' → c' = ⊥)
    (hinr : ∀ z a', Rx z (Sum.inr a') → ∃ a, z = Sum.inr a)
    (hpart : ∀ q q', Rq₀ q q' → E₂.part q' = E₁.part q)
    (hok : ∀ q q', Rq₀ q q' → ok₁ q → ok₂ q')
    (hIs : ∀ u u', I u → (sys M sem (E₁.gate ok₁)).step u u' → I u')
    (hIm : ∀ u acc u', I u → (sys M sem (E₁.gate ok₁)).move u acc u' → I u')
    (hmove : ∀ u q' B N l l' acc q₁, I u → Rq₀ u.2.2.1 q' → LRel Rx l l' →
      (∀ s z r o, l = MvLbl.cont s z r o → u.2.1.out.val s = some (z, r)) →
      E₁.move u.2.2.1 B N l acc q₁ → ∃ q₁', E₂.move q' B N l' acc q₁' ∧ Rq₀ q₁ q₁') :
    Sys.Sim (sys M sem (E₁.gate ok₁)) (sys M sem (E₂.gate ok₂))
      (fun u v => v.1 = u.1 ∧ PRel Rt Rx u.2.1 v.2.1 ∧
        (Rq₀ u.2.2.1 v.2.2.1 ∧ v.2.2.2 = u.2.2.2) ∧ I u) :=
  proof_sim_rel (E₁ := E₁.gate ok₁) (E₂ := E₂.gate ok₂)
    (Rq := fun q q' => Rq₀ q.1 q'.1 ∧ q'.2 = q.2) hhead hbot
    (fun q q' hq => hpart q.1 q'.1 hq.1) hIs hIm
    fun u q' B N l l' acc q₁ hI hq hl ho hm => by
      obtain ⟨h1, h2, h3⟩ := hm
      obtain ⟨y, hy, hR⟩ := hmove u q'.1 B N l l' acc q₁.1 hI hq.1 hl ho h1
      refine ⟨(y, q₁.2), ⟨hy, ?_, fun s a' r o e => ?_⟩, hR, rfl⟩
      · show q₁.2 = (q'.2 || acc)
        rw [h2, hq.2]
      · subst e
        cases hl with
        | cont _ _ _ hx =>
          obtain ⟨a, rfl⟩ := hinr _ _ hx
          rcases h3 s a r o rfl with h | h
          · exact Or.inl (hq.2.trans h)
          · exact Or.inr (hok _ _ hq.1 h)

section Take

variable {E : Env 𝔸 W Fml Y}

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_guess_agree {Rs : Y ⊕ A → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}
    (hd : ∀ y r u, Rs (Sum.inl y) r u → u = d (Sum.inl y)) (F : E.Q → Prop)
    (ok : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q → Prop) :
    Sys.AgreeM
      (sys M sem ((E.guess M sem Rs F).gate ok) :
        Sys (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
          ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)))
      (sys M sem ((E.resume M sem d F).gate ok)) (Take E Rs ok) where
  step := fun _ _ h => h
  move := by
    rintro u b u' h
    have h' : EMove sem
        (fun x : (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool => x.1.2.1)
        (fun q B N l q' => ((E.guess M sem Rs F).gate ok).move q B N l b q') u u' := h
    cases h' with
    | @mk D σ σ' q q' B N l z hF hm hmv hfit hd' =>
      obtain ⟨⟨σ₂, g₁, q₀⟩, b₀⟩ := q
      obtain ⟨hm₀, hfl, hgate⟩ := hm
      by_cases hl : ∃ s a r o, l = MvLbl.cont s (Sum.inr a) r o
      · obtain ⟨s, a, r, o, rfl⟩ := hl
        right
        obtain ⟨w, g', hw, h1, h2, h3, e⟩ := proof_guess_cont_inv hm₀
        cases hmv with
        | cont ho _ _ =>
          refine ⟨s, a, r, w, g', ho, hw, hgate s a r _ rfl, h1, h2, h3,
            Finset.subset_union_left.trans Finset.subset_union_left, ?_⟩
          exact Prod.ext rfl (Prod.ext e hfl)
      · left
        exact EMove.mk (part := ((E.resume M sem d F).gate ok).part) (q := ((σ₂, g₁, q₀), b₀))
          (q' := q') hF
          ⟨proof_guess_resume hm₀ (fun s z r o w e hw => by
            subst e
            cases z with
            | inl y => exact hd y r w hw
            | inr a => exact (hl ⟨s, a, r, o, rfl⟩).elim), hfl, hgate⟩ hmv hfit hd'
  bot := fun _ h => h

theorem proof_guess_sim_gone {Rs : Y ⊕ A → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}
    (hd : ∀ y r u, Rs (Sum.inl y) r u → u = d (Sum.inl y)) (F : E.Q → Prop)
    (ok : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q → Prop) (t : 𝔸) :
    Sys.Sim
      (sys M sem ((E.guess M sem Rs F).gate ok) :
        Sys (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
          ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)))
      (sys M sem ((E.resume M sem d F).gate ok))
      (fun u v => v = u ∧ Kept M sem t (fun _ => ∅) u.1 u.2.1 u.2.2.1.2.1) :=
  (proof_guess_agree (M := M) (sem := sem) hd F ok).proof_sim_of_inv
    (I := fun u => Kept M sem t (fun _ => ∅) u.1 u.2.1 u.2.2.1.2.1)
    (fun u u' hI hs => Kept.sys_step (E := (E.guess M sem Rs F).gate ok)
      (fun _ _ _ => subset_rfl) hI hs)
    (fun u b u' hI hm => Kept.sys_move (E := (E.guess M sem Rs F).gate ok)
      (fun _ _ _ => subset_rfl) hI hm)
    (fun u b u' hI hTk => by
      obtain ⟨s, a, r, _, _, ho, _⟩ := hTk
      exact (hI.out s _ _ ho).2)

end Take

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem BRel.proof_take {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {Dw D₂ D_R D_L : Finset 𝔸}
    {σw : Cfg 𝔸 S W Fml Z} {σ₂ σ_R : Cfg 𝔸 S W Fml Y} {g₁ g₁' : Part 𝔸 W Fml} {q q_R : E.Q}
    {t : 𝔸} {z : Z} {r : Part 𝔸 W Fml} {u : Tree (thrSigF 𝔸 Fml S).R Y}
    (hB : BRel sem E d (Dw, σw, (σ₂, g₁, q)) (D_R, σ_R, q_R))
    (ho : σw.out.val t = some (z, r)) (hp : σw.pool.val t = none)
    (hdom : ∀ s, s ∈ σw.out.dom → s = t)
    (hside : BigJoin (((σ₂.setThr t u r).putTok t (σw.tok.val t)).part (E.part q))
      ((σ₂.setThr t u r).putTok t (σw.tok.val t)).slots g₁') :
    σ_R.pool.val t = some (d z, r) ∧ q_R = q ∧
      (Fits sem (σ_R.setThr t u r) (E.part q) → Dw ⊆ D₂ → D_L ⊆ D₂ →
        BRel sem E d (D₂, (σw.dropOut t).dropTok t,
          ((σ₂.setThr t u r).putTok t (σw.tok.val t), g₁', q)) (D_L, σ_R.setThr t u r, q)) := by
  obtain ⟨τ₁, ρ₁, hU, hP, hJ, hids⟩ := hB
  obtain rfl : τ₁ = (σw.dropOut t).setThr t (Tree.ret z) r :=
    (Unret.single ho hp hdom).func hU
  have hτt : ((σw.dropOut t).setThr t (Tree.ret z) r).pool.val t = some (Tree.ret z, r) :=
    FMap.val_insert_self _ _ _
  obtain ⟨c₀, hc₀, hcc⟩ := hP.thr hτt
  obtain rfl : c₀ = Tree.bind (Tree.ret z) d := hcc
  rw [Tree.ret_bind] at hc₀
  cases hJ with
  | mk hsp hside₀ hfit₀ hsub hids₂ =>
    have hσ₂t : σ₂.pool.val t = none := hsp.pool.right_none hc₀
    have hσ₂k : σ₂.tok.val t = none :=
      hsp.tokR t (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hc₀))
    have hρo : ρ₁.out.val t = none :=
      hP.out.none_left (show ((σw.dropOut t).setThr t (Tree.ret z) r).out.val t = none from
        FMap.val_erase_self _ _)
    have hσ₂o : σ₂.out.val t = none := by
      by_contra hne
      obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hne
      have hpd : t ∈ σ_R.pool.dom := FMap.mem_dom_of_eq_some (hsp.pool.left hc₀)
      have hod : t ∈ σ_R.out.dom := FMap.mem_dom_of_eq_some (hsp.out.right he)
      obtain ⟨w, hw⟩ := hfit₀
      exact Finset.disjoint_left.1 hw.out hpd hod
    refine ⟨hsp.pool.left hc₀, rfl, fun hfit hD hDL => ?_⟩
    -- the run token of `t`
    have hktok : σ_R.tok.val t = σw.tok.val t := by
      have e1 : ρ₁.tok.val t = σw.tok.val t := by
        rw [hP.tok]
        rfl
      rcases hsp.tok t with ⟨e, -⟩ | ⟨e, e'⟩
      · exact e.trans e1
      · rw [e, hσ₂k, ← e1, e']
    -- the pools, with `t` in the second
    have h1 := (hsp.dropThr_left hσ₂t).dropTok_left hσ₂k
    have h2 := h1.setThr_right
      (show ((ρ₁.dropThr t).dropTok t).pool.val t = none from FMap.val_erase_self _ _)
      (show ((ρ₁.dropThr t).dropTok t).tok.val t = none from FMap.val_erase_self _ _) u r
    have h3 := h2.putTok_right
      (show ((ρ₁.dropThr t).dropTok t).pool.val t = none from FMap.val_erase_self _ _)
      (show ((ρ₁.dropThr t).dropTok t).out.val t = none from hρo)
      (show ((ρ₁.dropThr t).dropTok t).tok.val t = none from FMap.val_erase_self _ _)
      (σw.tok.val t)
    rw [← hktok, Cfg.proof_setThr_putTok_drop, hktok] at h3
    -- the first pool, with no result
    have hσd : ((σw.dropOut t).setThr t (Tree.ret z) r).dropThr t = σw.dropOut t := by
      obtain ⟨T, pool, tok, out, rest⟩ := σw
      have e : (pool.insert t (Tree.ret z, r)).erase t = pool := proof_fmap_erase_insert hp _
      simp [Cfg.setThr, Cfg.dropThr, Cfg.dropOut, e]
    have hP' : PRel (Cont d) NoRes ((σw.dropOut t).dropTok t) ((ρ₁.dropThr t).dropTok t) := by
      have := (hP.dropThr t).dropTok t
      rwa [hσd] at this
    have hids' : ((σw.dropOut t).dropTok t).pool.dom ∪ ((σw.dropOut t).dropTok t).out.dom ⊆ D₂ :=
      fun a ha => hD (hids (by
        rcases Finset.mem_union.1 ha with ha | ha
        · exact Finset.mem_union_left _ ha
        · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase ha)))
    have hids₂' : ((σ₂.setThr t u r).putTok t (σw.tok.val t)).pool.dom ∪
        ((σ₂.setThr t u r).putTok t (σw.tok.val t)).out.dom ⊆ D₂ := by
      intro a ha
      have htD : t ∈ Dw := hids (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some ho))
      have hpd : ((σ₂.setThr t u r).putTok t (σw.tok.val t)).pool.dom = insert t σ₂.pool.dom := by
        cases σw.tok.val t <;> rfl
      have hod : ((σ₂.setThr t u r).putTok t (σw.tok.val t)).out.dom = σ₂.out.dom := by
        cases σw.tok.val t <;> rfl
      rw [hpd, hod] at ha
      rcases Finset.mem_union.1 ha with ha | ha
      · rcases Finset.mem_insert.1 ha with rfl | ha
        · exact hD htD
        · exact hD (hids₂ (Finset.mem_union_left _ ha))
      · exact hD (hids₂ (Finset.mem_union_right _ ha))
    exact BRel.of_cont hP' (JRel.mk h3 hside hfit hDL hids₂') hids'

end Pool

end SSA
