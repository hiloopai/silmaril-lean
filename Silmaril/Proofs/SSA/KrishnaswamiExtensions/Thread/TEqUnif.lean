module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRefl.Thms
public import Silmaril.SSA.Krishnaswami.Par.RelNomIter.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqUnif.lean
   Adapted from revision dc2923236a7349a66e9b3a9670d6590f23c112b5.
   See NOTICES/KrishnaswamiSSA for attribution. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace Machine

section MapRet

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X'] [Nominal 𝔸 Y]
  {E : Env 𝔸 W} {φ : X → Y} {s : Finset 𝔸}

theorem AExits.proof_map_ret (hφ : FunSupports (↑s : Set 𝔸) fun x => (Tree.ret (φ x) : Tree S.R Y))
    {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q' : E.Q} {B N : Finset 𝔸} {x : X}
    (e : M.AExits E D c h q B N x h' q') (hs : s ⊆ D) :
    M.AExits E D (Tree.bind c fun x => Tree.ret (φ x)) h q B N (φ x) h' q' := by
  have := e.bind hφ hs (AExits.ret _ (φ x) h' q')
  rwa [Finset.union_empty, Finset.union_empty] at this

theorem AExits.proof_of_map_ret [MulAction (FinPerm 𝔸) E.Q] (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {D : Finset 𝔸} {t : Tree S.R Y} {h h' : W} {q q' : E.Q} {B N : Finset 𝔸} {y : Y}
    (e : M.AExits E D t h q B N y h' q') :
    ∀ {c : Tree S.R X}, (t = Tree.bind c fun x => Tree.ret (φ x)) → AKnown E D c h q →
      ∃ x, y = φ x ∧ M.AExits E D c h q B N x h' q' := by
  induction e with
  | ret D y h q =>
    intro c ht k
    rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at ht
      exact (Tree.bot_ne_ret y ht.symm).elim
    · rw [Tree.ret_bind] at ht
      exact ⟨x, Tree.ret_inj ht, AExits.ret D x h q⟩
    · rw [Tree.bind_node] at ht
      exact (Tree.ret_ne_node y a _ ht).elim
  | @step D t t' h h' w w' h'' q q'' B B' N y hj hs hj' hdis e ih =>
    intro c ht k
    subst ht
    rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at hs
      exact (M.not_step_bot hs).elim
    · rw [Tree.ret_bind] at hs
      exact (M.not_step_ret hs).elim
    · obtain ⟨b, rfl, hs'⟩ := hs.of_bind_node k.tree hdis
      obtain ⟨x, rfl, e₁⟩ := ih rfl (k.step hI hW hj hs' hj')
      exact ⟨x, rfl, AExits.step hj hs' hj' hdis e₁⟩
  | @move D t h w h'' q q' q'' B N N' y acc hm hj hdis hdh e ih =>
    intro c ht k
    obtain ⟨x, rfl, e₁⟩ := ih ht (k.move hm)
    exact ⟨x, rfl, AExits.move hm hj hdis hdh e₁⟩

variable {ρ : Finset 𝔸 → Y → X' → W → Prop} {c : Tree S.R X} {c' : Tree S.R X'} {h : W}

theorem RelNom.proof_of_map_ret (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s)
    (hφ : FunSupports (↑s : Set 𝔸) fun x => (Tree.ret (φ x) : Tree S.R Y))
    (hr : M.RelNom ρ s (Tree.bind c fun x => Tree.ret (φ x)) c' h) :
    M.RelNom (fun G x x' h' => ρ G (φ x) x' h') s c c' h := by
  have hr₀ : M.RelNom ρ s (Tree.bind c fun x => Tree.ret (φ x))
      (Tree.bind c' fun x => Tree.ret (id x)) h := by
    rw [show (fun x : X' => (Tree.ret (id x) : Tree S.R X')) = Tree.ret from rfl, Tree.bind_ret]
    exact hr
  -- the clauses that have no result
  have R := RelNom.of_bind_ret hE hI hW hc hc' hh hφ (fun π _ x => Tree.smul_ret π x) hr₀
  refine ⟨⟨?_, R.left.covers, R.left.divAt, R.left.infs⟩,
    ⟨?_, R.right.covers, R.right.divAt, R.right.infs⟩⟩
  · intro E _ D q hsD hN hq hf B N x h' q'' e F
    exact hr.left.exits E D q hsD hN hq hf B N (φ x) h' q'' (e.proof_map_ret hφ hsD) F
  · intro E _ D q hsD hN hq hf B' N x' h' q'' e' F
    obtain ⟨B, y, e, hd, hρ⟩ := hr.right.exits E D q hsD hN hq hf B' N x' h' q'' e' F
    obtain ⟨x, rfl, e₁⟩ := e.proof_of_map_ret hI hW rfl
      ⟨hN, hc.mono (Finset.coe_subset.2 hsD), hh.trans hsD, hq⟩
    exact ⟨B, x, e₁, hd, hρ⟩

end MapRet

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {J : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sc : Finset 𝔸}
  {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {c' : Z → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)}
  {τ : X → Z}

variable (𝔸 Fml S Y) in
/-- A result of a round of the loop at `X`, as a result of a round of the loop at `Z`. -/
private abbrev unifD (τ : X → Z) : Y ⊕ X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z) :=
  fun w => Tree.ret (Sum.map id τ w)

variable (𝔸 Fml S Y) in
/-- The end of a first segment of a rest of a round of the loop at `X`, as that of a rest of a
round of the loop at `Z`. -/
private noncomputable def unifEnd (τ : X → Z) :
    Tree.End 𝔸 Fml S (Y ⊕ X) → Tree.End 𝔸 Fml S (Y ⊕ Z)
  | .inl w => .inl (Sum.map id τ w)
  | .inr t => .inr (Tree.fs 𝔸 (Tree.bind t.1 (unifD 𝔸 S Fml Y τ)))

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Fml] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
private theorem unifD_eq :
    (Sum.elim (fun y => Tree.ret (Sum.inl y)) fun x => Tree.ret (Sum.inr (τ x))) =
      unifD 𝔸 S Fml Y τ :=
  funext fun w => by cases w <;> rfl

omit [Infinite 𝔸] in
private theorem funSupports_unifD (hτ : FunSupports (↑sc : Set 𝔸) τ) :
    FunSupports (↑sc : Set 𝔸) (unifD 𝔸 S Fml Y τ) := fun π hπ w => by
  cases w with
  | inl y =>
    show π • (Tree.ret (Sum.inl y) : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)) = Tree.ret (Sum.inl (π • y))
    rw [Tree.smul_ret, Sum.smul_inl]
  | inr x =>
    show π • (Tree.ret (Sum.inr (τ x)) : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)) =
      Tree.ret (Sum.inr (τ (π • x)))
    rw [Tree.smul_ret, Sum.smul_inr, hτ π hπ]

omit [Infinite 𝔸] in
private theorem cutThen_unifD :
    Tree.cutThen (unifD 𝔸 S Fml Y τ) = fun w => Tree.ret (unifEnd 𝔸 S Fml Y τ w) :=
  funext fun w => by
    cases w with
    | inl w => exact Tree.cut_ret _
    | inr t => rfl

/-- The first segments of `e` and of `e'` agree, with ends that the function takes to related
ends, if those of `e ; [inl, inr ∘ τ]` and of `e'` agree. -/
private theorem seg_unifEnd (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hτ : FunSupports (↑sc : Set 𝔸) τ)
    {ρ : Finset 𝔸 → Tree.End 𝔸 Fml S (Y ⊕ Z) → Tree.End 𝔸 Fml S (Y ⊕ Z) → W → Prop}
    {D : Finset 𝔸} {e : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}
    {e' : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} {h : W} (hsc : sc ⊆ D)
    (hs : Supports (↑D : Set 𝔸) e) (hs' : Supports (↑D : Set 𝔸) e') (hh : supp h ⊆ D)
    (hr : M.RelNom ρ D (Tree.cut (Tree.bind e (unifD 𝔸 S Fml Y τ))) (Tree.cut e') h) :
    M.RelNom (fun G w w' h' => ρ G (unifEnd 𝔸 S Fml Y τ w) w' h') D (Tree.cut e) (Tree.cut e')
      h := by
  rw [Tree.cut_bind hs, cutThen_unifD] at hr
  refine RelNom.proof_of_map_ret hE hI hW (Tree.supports_cut hs) (Tree.supports_cut hs') hh ?_ hr
  have := (Tree.funSupports_cutThen (funSupports_unifD (𝔸 := 𝔸) (Fml := Fml) (S := S) (Y := Y)
    hτ)).mono (Finset.coe_subset.2 hsc)
  rwa [cutThen_unifD] at this

section Ends

variable {R : TEqRel 𝔸 S W Fml (Y ⊕ Z)} {Q₁ : Finset 𝔸 → Set ((Y ⊕ Z) × Part 𝔸 W Fml)}
  {G : Finset 𝔸} {e' : Tree.End 𝔸 Fml S (Y ⊕ Z)} {p : Part 𝔸 W Fml}

/-- An end related to the image of an exit is the image of the exit. -/
private theorem endRel_unifEnd_inl {w : Y ⊕ X}
    (h : EndRel sem R Q₁ Sp G (unifEnd 𝔸 S Fml Y τ (Sum.inl w)) e' p) :
    e' = Sum.inl (Sum.map id τ w) := by
  rcases h with ⟨x, e1, rfl⟩ | ⟨t₁, t', k₁, v₁, κ₁, κ', e1, -⟩
  · exact congrArg Sum.inl (Sum.inl.inj e1).symm
  · cases e1

/-- An end related to the image of a thread node is the node, with continuations related to
those of the node with the function after them. -/
private theorem endRel_unifEnd_inr {t : FsTree 𝔸 (thrSigF 𝔸 Fml S) (Y ⊕ X)} {k₀ : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k₀} {κ : ThrKind.Ret 𝔸 k₀ → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}
    (hd : FunSupports (↑sc : Set 𝔸) (unifD 𝔸 S Fml Y τ))
    (ht : t.1 = Tree.node (⟨.inr k₀, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
    (h : EndRel sem R Q₁ Sp G (unifEnd 𝔸 S Fml Y τ (Sum.inr t)) e' p) :
    ∃ (t' : FsTree 𝔸 (thrSigF 𝔸 Fml S) (Y ⊕ Z))
      (κ' : ThrKind.Ret 𝔸 k₀ → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)),
      e' = Sum.inr t' ∧ t'.1 = Tree.node (⟨.inr k₀, v⟩ : (thrSigF 𝔸 Fml S).Act) κ' ∧
        NodeRel sem R Q₁ Sp G k₀ v (fun r => Tree.bind (κ r) (unifD 𝔸 S Fml Y τ)) κ' p := by
  rcases h with ⟨x, e1, -⟩ | ⟨t₁, t', k₁, v₁, κ₁, κ', e1, rfl, ht₁, ht', hn⟩
  · cases e1
  · obtain rfl : Tree.fs 𝔸 (Tree.bind t.1 (unifD 𝔸 S Fml Y τ)) = t₁ := Sum.inr.inj e1
    have hnode := ht₁.symm.trans (Tree.fs_bind_node hd ht)
    cases Tree.node_act_inj hnode
    obtain rfl := Tree.node_inj hnode
    exact ⟨t', κ', rfl, ht', hn⟩

end Ends

/-- What a result of a round asks, for the postconditions `Q'` and `Sp'` of what follows it: a
result that leaves the loop is in `Q'`; a result that goes round again is in the invariant, and the
postconditions are those of the loop. -/
private def UnifCont (Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml))
    (J : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml))
    (Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)) (Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml))
    (D : Finset 𝔸) (z : Y ⊕ X) (p : Part 𝔸 W Fml) : Prop :=
  match z with
  | .inl y => (y, p) ∈ Q' D
  | .inr x => Q' = Q ∧ Sp' = Sp ∧ (x, p) ∈ J D

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- A result of a round of the loop, in the postcondition of a round. -/
private theorem unifCont_sumPost {D : Finset 𝔸} {z : Y ⊕ X} {p : Part 𝔸 W Fml}
    (h : (z, p) ∈ sumPost (Q D) (J D)) : UnifCont Q J Sp Q Sp D z p := by
  cases z with
  | inl y => exact h
  | inr x => exact ⟨rfl, rfl, h⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- The postcondition of a round is monotone in the names known. -/
private theorem monotone_sumPost (hQ : Monotone Q) (hJ : Monotone J) :
    Monotone fun D => sumPost (Q D) (J D) := by
  rintro D₁ D₂ hD ⟨z, p⟩ hz
  cases z with
  | inl y => exact hQ hD hz
  | inr x => exact hJ hD hz

/-- What follows a result of a round is safe: `ret`, or the loop. -/
private theorem UnifCont.safe (hc : FunSupports (↑sc : Set 𝔸) c)
    (hbody : ∀ D x p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → (x, p) ∈ J D →
      M.SafeD sem (fun D => sumPost (Q D) (J D)) Sp D (c x) p)
    {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {z : Y ⊕ X} {p : Part 𝔸 W Fml} (hsc : sc ⊆ D)
    (hz : Supports (↑D : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)))
    (h : UnifCont Q J Sp Q' Sp' D z p) :
    M.SafeD sem Q' Sp' D (Sum.elim Tree.ret (Tree.dagger c) z) p := by
  cases z with
  | inl y => exact safeD_ret (supports_ret_inl.1 hz) h
  | inr x =>
    obtain ⟨rfl, rfl, hm⟩ := h
    exact SafeD.dagger hc hbody hsc (supports_ret_inr.1 hz) hm

/-- The rest of a round and then the loop, on the two sides: the rest `e` of a round of the loop at
`X` is safe, and with the function after it it is equal at the type to the rest `e'` of a round of
the loop at `Z`.  The relation of the coinduction. -/
private def UnifRel (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)) (J : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
    (J' : Finset 𝔸 → Set (Z × Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (sc : Finset 𝔸)
    (c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)) (c' : Z → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z))
    (τ : X → Z) : TEqRel 𝔸 S W Fml Y :=
  fun Q' Sp' D t t' p =>
    ∃ (Q₀ : Finset 𝔸 → Set ((Y ⊕ X) × Part 𝔸 W Fml))
      (Q₁ : Finset 𝔸 → Set ((Y ⊕ Z) × Part 𝔸 W Fml))
      (e : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)) (e' : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)),
      t = Tree.bind e (Sum.elim Tree.ret (Tree.dagger c)) ∧
      t' = Tree.bind e' (Sum.elim Tree.ret (Tree.dagger c')) ∧ sc ⊆ D ∧ Monotone Q₀ ∧
      Monotone Q₁ ∧ Monotone Sp' ∧ M.SafeD sem Q₀ Sp' D e p ∧
      M.TEq sem Q₁ Sp' D (Tree.bind e (unifD 𝔸 S Fml Y τ)) e' p ∧
      (∀ D' z p', (z, p') ∈ Q₀ D' → UnifCont Q J Sp Q' Sp' D' z p') ∧
      ∀ D' z p', (z, p') ∈ Q₁ D' → UnifCont Q J' Sp Q' Sp' D' z p'

/-- The continuations of a thread node of a round, each with the rest of the loop after it, are in
the relation of the coinduction.  The node is safe, so its continuation is safe at each part that
its clause gives. -/
private theorem UnifRel.node (hW : NomSepAlg.W1 𝔸 W)
    (hLP : ∀ p, LocksPrecise sem p)
    {Q₀ : Finset 𝔸 → Set ((Y ⊕ X) × Part 𝔸 W Fml)}
    {Q₁ : Finset 𝔸 → Set ((Y ⊕ Z) × Part 𝔸 W Fml)}
    {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {G G₂ : Finset 𝔸} {k₀ : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k₀}
    {κ : ThrKind.Ret 𝔸 k₀ → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}
    {κ' : ThrKind.Ret 𝔸 k₀ → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} {p₁ : Part 𝔸 W Fml}
    (hQ₀ : Monotone Q₀) (hQ₁ : Monotone Q₁) (hSp' : Monotone Sp')
    (hcont : ∀ D' z p', (z, p') ∈ Q₀ D' → UnifCont Q J Sp Q' Sp' D' z p')
    (hcont' : ∀ D' z p', (z, p') ∈ Q₁ D' → UnifCont Q J' Sp Q' Sp' D' z p')
    (hst : M.SafeD sem Q₀ Sp' G₂ (Tree.node (⟨.inr k₀, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p₁)
    (hp : supp p₁ ⊆ G₂)
    (hn : NodeRel sem (M.TEq sem) Q₁ Sp' G k₀ v
      (fun r => Tree.bind (κ r) (unifD 𝔸 S Fml Y τ)) κ' p₁)
    (hG₂ : G ⊆ G₂) (hsc : sc ⊆ G) :
    NodeRel sem (fun Q₂ Sp₂ D t t' p =>
        UnifRel M sem Q J J' Sp sc c c' τ Q₂ Sp₂ D t t' p ∨ M.TEq sem Q₂ Sp₂ D t t' p) Q' Sp' G₂
      k₀ v (fun r => Tree.bind (κ r) (Sum.elim Tree.ret (Tree.dagger c)))
      (fun r => Tree.bind (κ' r) (Sum.elim Tree.ret (Tree.dagger c'))) p₁ := by
  intro r m G₂' p' hg
  obtain ⟨G', hG', hg'⟩ := hg.anti hG₂
  have hrel := (hn r m G' p' hg').weaken hG' (m.post_sub fun _ _ h => hQ₁ h)
    (m.stop_sub sem fun _ _ h => hSp' h)
  -- The original release rule needs precision on the current part and on formula instances.
  obtain ⟨hsafe, -⟩ := hst.unfold.gives hW (fun _ _ _ => hLP _) hp (hLP _) hg
  have hsc' : sc ⊆ G₂' := (hsc.trans hG₂).trans hg.subset
  cases m with
  | main =>
    exact Or.inl ⟨Q₀, Q₁, κ r, κ' r, rfl, rfl, hsc', hQ₀, hQ₁, hSp', hsafe, hrel, hcont, hcont'⟩
  | child Qf =>
    exact Or.inl ⟨fun _ => ∅, fun _ => ∅, κ r, κ' r, rfl, rfl, hsc', monotone_const,
      monotone_const, monotone_const, hsafe, hrel, fun _ _ _ hm => hm.elim,
      fun _ _ _ hm => hm.elim⟩

theorem TEq.proof_unif (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hLP : ∀ p, LocksPrecise sem p)
    (hQ : Monotone Q) (hJ : Monotone J) (hJ' : Monotone J') (hSp : Monotone Sp)
    (hc : FunSupports (↑sc : Set 𝔸) c) (hc' : FunSupports (↑sc : Set 𝔸) c')
    (hτ : FunSupports (↑sc : Set 𝔸) τ)
    (hs : ∀ D x p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → (x, p) ∈ J D →
      M.SafeD sem (fun D => sumPost (Q D) (J D)) Sp D (c x) p)
    (hs' : ∀ D z p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) → (z, p) ∈ J' D →
      M.SafeD sem (fun D => sumPost (Q D) (J' D)) Sp D (c' z) p)
    (h : ∀ D x p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → (x, p) ∈ J D →
      M.TEq sem (fun D => sumPost (Q D) (J' D)) Sp D
        (Tree.bind (c x)
          (Sum.elim (fun y => Tree.ret (Sum.inl y)) fun x' => Tree.ret (Sum.inr (τ x'))))
        (c' (τ x)) p)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (hm : (x, p) ∈ J D) :
    M.TEq sem Q Sp D (Tree.dagger c x) (Tree.dagger c' (τ x)) p := by
  have hQ₀ := monotone_sumPost hQ hJ
  have hQ₁ := monotone_sumPost hQ hJ'
  have hres := hc.resume
  have hres' := hc'.resume
  have hd := funSupports_unifD (𝔸 := 𝔸) (Fml := Fml) (S := S) (Y := Y) hτ
  have hfs : ∀ x, ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) (c x) := fun x => ⟨_, hc.apply x⟩
  have hfs' : ∀ z, ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) (c' z) := fun z => ⟨_, hc'.apply z⟩
  have h' : ∀ D x p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → (x, p) ∈ J D →
      M.TEq sem (fun D => sumPost (Q D) (J' D)) Sp D (Tree.bind (c x) (unifD 𝔸 S Fml Y τ))
        (c' (τ x)) p := by
    intro D x p h1 h2 h3
    have := h D x p h1 h2 h3
    rwa [unifD_eq] at this
  clear h
  refine TEq.coind (UnifRel M sem Q J J' Sp sc c c' τ) ?_
    ⟨fun D => sumPost (Q D) (J D), fun D => sumPost (Q D) (J' D), c x, c' (τ x),
      Tree.dagger_fix c x, Tree.dagger_fix c' (τ x), hsc, hQ₀, hQ₁, hSp, hs D x p hsc hx hm,
      h' D x p hsc hx hm, fun _ _ _ hz => unifCont_sumPost hz, fun _ _ _ hz => unifCont_sumPost hz⟩
  clear hm hx hsc
  rintro Q' Sp' D' t t' k ⟨Q₀, Q₁, e, e', rfl, rfl, hscD, hQ₀', hQ₁', hSp', hse, hee, hcont, hcont'⟩
  have hF := hee.unfold
  have hp1 : supp k.1 ⊆ D' := supp_fst_sub hF.part
  refine ⟨hF.part, ?_, ?_, ?_⟩
  · exact SafeD.bind hres hscD hse fun D'' z p' hD hz hz' =>
      UnifCont.safe hc hs (hscD.trans hD) hz (hcont D'' z p' hz')
  · exact SafeD.bind hres' hscD hF.safe' fun D'' z p' hD hz hz' =>
      UnifCont.safe hc' hs' (hscD.trans hD) hz (hcont' D'' z p' hz')
  rw [Tree.cut_bind hse.supports, Tree.cut_bind hF.safe'.supports]
  refine RelNom.bind hE hI hW (Tree.supports_cut hse.supports)
    (Tree.supports_cut hF.safe'.supports) hp1
    ((Tree.funSupports_cutThen hres).mono (Finset.coe_subset.2 hscD))
    ((Tree.funSupports_cutThen hres').mono (Finset.coe_subset.2 hscD))
    (seg_unifEnd hE hI hW hτ hscD hse.supports hF.safe'.supports hp1 hF.seg) ?_
  intro E _ D₂ q hD₂ hN hq hfit B N e₀ h₁ q₁ B' e₀' ex ex' hee'
  have kn : AKnown E D₂ (Tree.cut e) k.1 q :=
    ⟨hN, (Tree.supports_cut hse.supports).mono (Finset.coe_subset.2 hD₂), hp1.trans hD₂, hq⟩
  have kn' := ex.known hI hW kn
  have hG : D₂ ∪ B ∪ N ⊆ D₂ ∪ N ∪ (B ∪ B') := ends_sub_left
  have hDG : D₂ ⊆ D₂ ∪ N ∪ (B ∪ B') := Finset.subset_union_left.trans Finset.subset_union_left
  have hpG : supp ((h₁, k.2) : Part 𝔸 W Fml) ⊆ D₂ ∪ N ∪ (B ∪ B') := by
    rw [supp_prod]
    exact Finset.union_subset (kn'.part.trans hG) ((supp_snd_sub hF.part).trans (hD₂.trans hDG))
  obtain ⟨D'', hD'', hxz, hxt⟩ := SafeD.aexits (τ := k.2) hI hW ex rfl kn hD₂ hse
  cases e₀ with
  | inl z =>
    -- an exit of the rest of the round
    obtain rfl := endRel_unifEnd_inl hee'
    have hmz : (z, ((h₁, k.2) : Part 𝔸 W Fml)) ∈ Q₀ (D₂ ∪ N ∪ (B ∪ B')) :=
      hQ₀' (hD''.trans hG) (hxz z rfl)
    have hcz := hcont _ z _ hmz
    cases z with
    | inl y =>
      -- it leaves the loop
      show M.RelNom _ _ (Tree.cut (Tree.ret y)) (Tree.cut (Tree.ret y)) h₁
      rw [Tree.cut_ret]
      exact RelNom.ret fun G₂ _ => Or.inl ⟨y, rfl, rfl⟩
    | inr x₁ =>
      -- it goes round: the first segment of the loop, a loop of segments
      obtain ⟨rfl, rfl, hmJ⟩ := hcz
      show M.RelNom _ _ (Tree.cut (Tree.dagger c x₁)) (Tree.cut (Tree.dagger c' (τ x₁))) h₁
      rw [Tree.cut_dagger c hfs x₁, Tree.cut_dagger c' hfs' (τ x₁)]
      have hsG : sc ⊆ D₂ ∪ N ∪ (B ∪ B') := hscD.trans (hD₂.trans hDG)
      refine RelNom.dagger hE hI hW (Tree.funSupports_cutRound hc) (Tree.funSupports_cutRound hc')
        (ι := fun G x z h => z = τ x ∧ sc ⊆ G ∧
          Supports (↑G : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) ∧
          supp ((h, k.2) : Part 𝔸 W Fml) ⊆ G ∧ (x, ((h, k.2) : Part 𝔸 W Fml)) ∈ J G) ?_ ?_
        ⟨rfl, hsG,
          supports_ret_inr.1 (supports_ret_of_inl (kn'.tree.mono (Finset.coe_subset.2 hG))),
          hpG, hmJ⟩
      · rintro G x _ h₂ ⟨rfl, hscG, hxG, hpG', -⟩
        have hxs : Supports (↑G : Set 𝔸) x := Tree.supports_ret_iff.1 hxG
        exact Finset.union_subset (Finset.union_subset
          (Finset.union_subset hscG (supp_subset hxs)) (supp_subset (hτ.apply_of hscG hxs)))
          (supp_fst_sub hpG')
      · -- a round of segments: the first segment of a round, and what its end asks
        rintro G x _ h₂ ⟨rfl, hscG, hxG, hpG', hmG⟩
        have hT := (h' G x (h₂, k.2) hscG hxG hmG).unfold
        have hsx := hs G x (h₂, k.2) hscG hxG hmG
        have hh₂ : supp h₂ ⊆ G := supp_fst_sub hpG'
        refine RelNom.bind hE hI hW (Tree.supports_cut hsx.supports)
          (Tree.supports_cut hT.safe'.supports) hh₂
          ((Tree.funSupports_cutLoop hc).mono (Finset.coe_subset.2 hscG))
          ((Tree.funSupports_cutLoop hc').mono (Finset.coe_subset.2 hscG))
          (seg_unifEnd hE hI hW hτ hscG hsx.supports hT.safe'.supports hh₂ hT.seg) ?_
        intro E _ D₃ q hD₃ hN hq hfit B N e₀ h₃ q₃ B' e₀' ex ex' hee'
        have kn : AKnown E D₃ (Tree.cut (c x)) h₂ q :=
          ⟨hN, (Tree.supports_cut hsx.supports).mono (Finset.coe_subset.2 hD₃),
            hh₂.trans hD₃, hq⟩
        have kn' := ex.known hI hW kn
        have hG₃ : D₃ ∪ B ∪ N ⊆ D₃ ∪ N ∪ (B ∪ B') := ends_sub_left
        have hDG₃ : D₃ ⊆ D₃ ∪ N ∪ (B ∪ B') :=
          Finset.subset_union_left.trans Finset.subset_union_left
        have hp₃ : supp ((h₃, k.2) : Part 𝔸 W Fml) ⊆ D₃ ∪ N ∪ (B ∪ B') := by
          rw [supp_prod]
          exact Finset.union_subset (kn'.part.trans hG₃)
            ((supp_snd_sub hpG').trans (hD₃.trans hDG₃))
        obtain ⟨D'', hD'', hxz, hxt⟩ := SafeD.aexits (τ := k.2) hI hW ex rfl kn hD₃ hsx
        cases e₀ with
        | inl z =>
          obtain rfl := endRel_unifEnd_inl hee'
          have hmz := hxz z rfl
          cases z with
          | inl y =>
            show M.RelNom _ _ (Tree.ret (Sum.inl (Sum.inl y))) (Tree.ret (Sum.inl (Sum.inl y))) h₃
            exact RelNom.ret fun G₄ _ => Or.inl ⟨y, rfl, rfl⟩
          | inr x₂ =>
            show M.RelNom _ _ (Tree.ret (Sum.inr x₂)) (Tree.ret (Sum.inr (τ x₂))) h₃
            exact RelNom.ret fun G₄ hG₄ => ⟨rfl, hscG.trans (hD₃.trans (hDG₃.trans hG₄)),
              supports_ret_inr.1 (supports_ret_of_inl
                (kn'.tree.mono (Finset.coe_subset.2 (hG₃.trans hG₄)))), hp₃.trans hG₄,
              hJ (hD''.trans (hG₃.trans hG₄)) hmz⟩
        | inr t =>
          obtain ⟨hst, k₀, v, κ, ht⟩ := hxt t rfl
          obtain ⟨t', κ', rfl, ht', hn⟩ := endRel_unifEnd_inr hd ht hee'
          have e1 := Tree.fs_bind_node hres ht
          have e2 := Tree.fs_bind_node hres' ht'
          rw [ht] at hst
          show M.RelNom _ _
            (Tree.ret (Sum.inl (Sum.inr (Tree.fs 𝔸 (Tree.bind t.1
              (Sum.elim Tree.ret (Tree.dagger c)))))))
            (Tree.ret (Sum.inl (Sum.inr (Tree.fs 𝔸 (Tree.bind t'.1
              (Sum.elim Tree.ret (Tree.dagger c'))))))) h₃
          exact RelNom.ret fun G₄ hG₄ => Or.inr ⟨_, _, k₀, v, _, _, rfl, rfl, e1, e2,
            UnifRel.node hW hLP hQ₀ hQ₁ hSp (fun _ _ _ hz => unifCont_sumPost hz)
              (fun _ _ _ hz => unifCont_sumPost hz)
              (hst.weaken (hD''.trans (hG₃.trans hG₄)) (fun _ _ h => hQ₀ h) fun _ _ h => hSp h)
              (hp₃.trans hG₄) hn hG₄ (hscG.trans (hD₃.trans hDG₃))⟩
  | inr t =>
    -- a thread node of the rest of the round: the continuations are again such a pair
    obtain ⟨hst, k₀, v, κ, ht⟩ := hxt t rfl
    obtain ⟨t', κ', rfl, ht', hn⟩ := endRel_unifEnd_inr hd ht hee'
    have e1 := Tree.fs_bind_node hres ht
    have e2 := Tree.fs_bind_node hres' ht'
    rw [ht] at hst
    exact RelNom.ret fun G₂ hG₂ => Or.inr ⟨_, _, k₀, v, _, _, rfl, rfl, e1, e2,
      UnifRel.node hW hLP hQ₀' hQ₁' hSp' hcont hcont'
        (hst.weaken (hD''.trans (hG.trans hG₂)) (fun _ _ h => hQ₀' h) fun _ _ h => hSp' h)
        (hpG.trans hG₂) hn hG₂ (hscD.trans (hD₂.trans hDG))⟩

end Machine

end SSA
