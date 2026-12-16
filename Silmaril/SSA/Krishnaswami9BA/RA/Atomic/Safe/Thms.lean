module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Safe.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.RA.Atomic.Safe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Safe.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X]

/-! ## One unfolding of step 1, along a change -/

section Maps

variable {R R' : RSafeRel 𝔸 S Mem Fml X} {Q Q' : RPostQ 𝔸 Mem Fml X} {Sp Sp' : RPostS 𝔸 Mem Fml}
  {D D' : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

/-- One unfolding with more names known and weaker postconditions, for a relation `r` between the
names known before and after, as in `RSafeD.rel`. -/
theorem RSafeDF.rel_map (r : Finset 𝔸 → Finset 𝔸 → Prop) (hsub : ∀ D₁ D₂, r D₁ D₂ → D₁ ⊆ D₂)
    (hun : ∀ D₁ D₂ s, r D₁ D₂ → r (D₁ ∪ s) (D₂ ∪ s))
    (hins : ∀ D₁ D₂ a, r D₁ D₂ → r (insert a D₁) (insert a D₂))
    (hF : RSafeDF MR semR R Q Sp D V c p) (hD : r D D') (hQ : Q D ⊆ Q' D')
    (hSp : Sp D ⊆ Sp' D')
    (hmain : ∀ D₁ D₂ V' c' p', r D₁ D₂ → R Q Sp D₁ V' c' p' → R' Q' Sp' D₂ V' c' p')
    (hchild : ∀ (Qf : Fml) D₁ D₂ V' c' p', r D₁ D₂ →
      R (fun _ => ∅) (stopPost semR Qf) D₁ V' c' p' →
      R' (fun _ => ∅) (stopPost semR Qf) D₂ V' c' p') :
    RSafeDF MR semR R' Q' Sp' D' V c p :=
  RSafeDF.proof_rel_map r hsub hun hins hF hD hQ hSp hmain hchild

/-- One unfolding beside a frame.  The frame goes to what follows; the child of a `fork` has
none. -/
theorem RSafeDF.frame_map {f pf : Part 𝔸 Mem Fml} (hF : RSafeDF MR semR R Q Sp D V c p)
    (hj : Join p f pf)
    (hmain : ∀ D' V' c' p' pf', Join p' f pf' → R Q Sp D' V' c' p' →
      R' (framePostR Q f) (frameStopR Sp f) D' V' c' pf')
    (hchild : ∀ (Qf : Fml) D' V' c' p', R (fun _ => ∅) (stopPost semR Qf) D' V' c' p' →
      R' (fun _ => ∅) (stopPost semR Qf) D' V' c' p') :
    RSafeDF MR semR R' (framePostR Q f) (frameStopR Sp f) D V c pf :=
  RSafeDF.proof_frame_map hF hj hmain hchild

/-- One unfolding above a view, for a machine whose steps do not lower the view. -/
theorem RSafeDF.above_map (hmono : ViewGrows MR) {V₀ : RA.View 𝔸}
    (hF : RSafeDF MR semR R Q Sp D V c p) (hV : V₀ ≤ V)
    (hmain : ∀ D' V' c' p', V₀ ≤ V' → R Q Sp D' V' c' p' →
      R' (abovePostR Q V₀) (aboveStopR Sp V₀) D' V' c' p')
    (hchild : ∀ (Qf : Fml) D' V' c' p', R (fun _ => ∅) (stopPost semR Qf) D' V' c' p' →
      R' (fun _ => ∅) (stopPost semR Qf) D' V' c' p') :
    RSafeDF MR semR R' (abovePostR Q V₀) (aboveStopR Sp V₀) D V c p :=
  RSafeDF.proof_above_map hmono hF hV hmain hchild

end Maps

variable (MR semR) (E : XFam 𝔸 S Mem Fml)

variable {MR semR E}

section Basic

variable {Q Q' : RPostQ 𝔸 Mem Fml X} {Sp Sp' : RPostS 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

theorem RSafeXF.mono {R R' : RSafeRel 𝔸 S Mem Fml X}
    (hR : ∀ Q Sp D V c p, R Q Sp D V c p → R' Q Sp D V c p)
    (hF : RSafeXF MR semR E R Q Sp D V c p) : RSafeXF MR semR E R' Q Sp D V c p :=
  RSafeXF.proof_mono hR hF

theorem RSafeX.unfold (hs : RSafeX MR semR E Q Sp D V c p) :
    RSafeXF MR semR E (RSafeX MR semR E) Q Sp D V c p :=
  RSafeX.proof_unfold hs

/-- A thread that is RA-safe after one unfolding is RA-safe. -/
theorem RSafeX.fold (h : RSafeXF MR semR E (RSafeX MR semR E) Q Sp D V c p) :
    RSafeX MR semR E Q Sp D V c p :=
  RSafeX.proof_fold h

/-- Coinduction: a relation with the clauses is within RA-safety. -/
theorem RSafeX.coind {R : RSafeRel 𝔸 S Mem Fml X}
    (hstep : ∀ Q Sp D V c p, R Q Sp D V c p → RSafeXF MR semR E R Q Sp D V c p)
    (h : R Q Sp D V c p) : RSafeX MR semR E Q Sp D V c p :=
  RSafeX.proof_coind hstep h

theorem RSafeX.supports (hs : RSafeX MR semR E Q Sp D V c p) : Supports (↑D : Set 𝔸) c :=
  RSafeX.proof_supports hs

/-- The names known have the names of the view. -/
theorem RSafeX.supp_view (hs : RSafeX MR semR E Q Sp D V c p) : supp (𝔸 := 𝔸) V ⊆ D :=
  RSafeX.proof_supp_view hs

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A node of a kind with a clause is not old. -/
theorem XOld.not_extra {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {C : XCl 𝔸 S Mem Fml k}
    (hC : E k = some C) (h : XOld E (Tree.node ⟨.inl k, v⟩ κ)) : False :=
  XOld.proof_not_extra hC h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A tree that is not a node of an action of the machine is old. -/
theorem xOld_of_not_base {c : Tree (thrSigF 𝔸 Fml S).R X}
    (h : ∀ (k : S.Kind) (v : S.Arg k) κ, c ≠ Tree.node ⟨.inl k, v⟩ κ) : XOld E c :=
  proof_xOld_of_not_base h

/-- One unfolding of a tree that is not a node of a kind with a clause. -/
theorem RSafeXF.of_old {R : RSafeRel 𝔸 S Mem Fml X} (hF : RSafeDF MR semR R Q Sp D V c p)
    (ho : XOld E c) : RSafeXF MR semR E R Q Sp D V c p :=
  RSafeXF.proof_of_old hF ho

/-- One unfolding of a node of a kind with a clause. -/
theorem RSafeXF.of_extra {R : RSafeRel 𝔸 S Mem Fml X} {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {C : XCl 𝔸 S Mem Fml k}
    (hC : E k = some C) (hsup : Supports (↑D : Set 𝔸) (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (h : C.holds v D V p fun D' V' b p' => R Q Sp D' V' (κ b) p') :
    RSafeXF MR semR E R Q Sp D V (Tree.node ⟨.inl k, v⟩ κ) p :=
  RSafeXF.proof_of_extra hC hsup hV h

/-- A node of a kind with a clause is RA-safe exactly if the names known support it and have the
names of the view, and the clause holds of RA-safety of the subtrees. -/
theorem rSafeX_extra_iff {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {C : XCl 𝔸 S Mem Fml k}
    (hC : E k = some C) :
    RSafeX MR semR E Q Sp D V (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p ↔
      Supports (↑D : Set 𝔸) (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧
        C.holds v D V p fun D' V' b p' => RSafeX MR semR E Q Sp D' V' (κ b) p' :=
  ⟨fun hs => ⟨hs.supports, hs.supp_view, hs.unfold.extra k v κ C rfl hC⟩,
    fun h => RSafeX.fold (RSafeXF.of_extra hC h.1 h.2.1 h.2.2)⟩

end Basic

/-! ## Step 1 is the family with no clause -/

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- With no clause, every tree is old. -/
theorem xOld_none (c : Tree (thrSigF 𝔸 Fml S).R X) : XOld (fun _ => none : XFam 𝔸 S Mem Fml) c :=
  proof_xOld_none c

/-- **Step 1 is the instance with no extra kind**: with no clause, RA-safety with clauses is
RA-safety. -/
theorem rSafeX_none_iff {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸}
    {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} :
    RSafeX MR semR (fun _ => none) Q Sp D V c p ↔ RSafeD MR semR Q Sp D V c p :=
  proof_rSafeX_none_iff

/-! ## It holds of something -/

section Leaves

variable {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
  {p : Part 𝔸 Mem Fml}

/-- `ret x` is RA-safe exactly if the names known support it and have the names of the view, and
the result, the view and the part are in the postcondition. -/
theorem rSafeX_ret_iff {x : X} :
    RSafeX MR semR E Q Sp D V (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) p ↔
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧ (x, V, p) ∈ Q D :=
  proof_rSafeX_ret_iff

/-- `⊥` is RA-safe, at a view whose names are known. -/
theorem rSafeX_bot (Q : RPostQ 𝔸 Mem Fml X) (Sp : RPostS 𝔸 Mem Fml) {D : Finset 𝔸}
    {V : RA.View 𝔸} (hV : supp (𝔸 := 𝔸) V ⊆ D) (p : Part 𝔸 Mem Fml) :
    RSafeX MR semR E Q Sp D V (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p :=
  RSafeX.fold (RSafeXF.of_old (rSafeDF_bot hV)
    (xOld_of_not_base fun _ _ κ e => Tree.bot_ne_node _ κ e))

end Leaves

/-! ## The laws, for every family of clauses -/

section Laws

variable {Q Q' : RPostQ 𝔸 Mem Fml X} {Sp Sp' : RPostS 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

/-- **The rule of consequence**, for any postconditions.  A child of a `fork` keeps its own. -/
theorem RSafeX.conseq (hs : RSafeX MR semR E Q Sp D V c p) (hQ : ∀ D, Q D ⊆ Q' D)
    (hSp : ∀ D, Sp D ⊆ Sp' D) : RSafeX MR semR E Q' Sp' D V c p :=
  RSafeX.proof_conseq hs hQ hSp

/-- A thread that knows more names is RA-safe, for weaker postconditions. -/
theorem RSafeX.weaken (hs : RSafeX MR semR E Q Sp D V c p) (hD : D ⊆ D')
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q' D₂) (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp' D₂) :
    RSafeX MR semR E Q' Sp' D' V c p :=
  RSafeX.proof_weaken hs hD hQ hSp

/-- **Sequencing.**  The second tree is RA-safe from each result, view and part of the
postcondition of the first, whatever names the first has shown; the names of the view are known. -/
theorem RSafeX.bind {Y : Type} [Nominal 𝔸 Y] {d : X → Tree (thrSigF 𝔸 Fml S).R Y}
    {Q' : RPostQ 𝔸 Mem Fml Y} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (hc : RSafeX MR semR E Q Sp D V c p)
    (hk : ∀ D' x V' p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      supp (𝔸 := 𝔸) V' ⊆ D' → (x, V', p') ∈ Q D' → RSafeX MR semR E Q' Sp D' V' (d x) p') :
    RSafeX MR semR E Q' Sp D V (Tree.bind c d) p :=
  RSafeX.proof_bind hd hsd hc hk

/-- **The frame rule.**  A part that the thread does not use is left as it is. -/
theorem RSafeX.frame {f pf : Part 𝔸 Mem Fml} (hs : RSafeX MR semR E Q Sp D V c p)
    (hj : Join p f pf) : RSafeX MR semR E (framePostR Q f) (frameStopR Sp f) D V c pf :=
  RSafeX.proof_frame hs hj

/-- If no step lowers the view, the view at the end is above the view at the start. -/
theorem RSafeX.above (hmono : ViewGrows MR) (hs : RSafeX MR semR E Q Sp D V c p) :
    RSafeX MR semR E (abovePostR Q V) (aboveStopR Sp V) D V c p :=
  RSafeX.proof_above hmono hs

/-- **The frame rule, for a frame in an assertion.**  `F` is a family of sets of parts that is
monotone in the view, and the frame is in it at the view of the start.  At the end the frame is in
the family at the view of the end. -/
theorem RSafeX.frame_sem (hmono : ViewGrows MR) {F : RA.View 𝔸 → Set (Part 𝔸 Mem Fml)}
    (hF : ∀ V V', V ≤ V' → F V ⊆ F V') {f pf : Part 𝔸 Mem Fml}
    (hs : RSafeX MR semR E Q Sp D V c p) (hj : Join p f pf) (hf : f ∈ F V) :
    RSafeX MR semR E
      (fun D => {y | ∃ p' f', Join p' f' y.2.2 ∧ (y.1, y.2.1, p') ∈ Q D ∧ f' ∈ F y.2.1})
      (fun D => {y | ∃ p' f', Join p' f' y.2 ∧ (y.1, p') ∈ Sp D ∧ f' ∈ F y.1}) D V c pf :=
  RSafeX.proof_frame_sem hmono hF hs hj hf

end Laws

end RAV

end SSA
