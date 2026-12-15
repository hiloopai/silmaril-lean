module

public import Silmaril.SSA.Krishnaswami.Par.RelNom.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.RelNom

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/RelNom.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X X' X'' Y Y' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X'] [Nominal 𝔸 X'']
  [Nominal 𝔸 Y] [Nominal 𝔸 Y']

variable {M}

section Laws

variable {ρ ρ' : Finset 𝔸 → X → X' → W → Prop} {s s' : Finset 𝔸} {c : Tree S.R X}
  {c' : Tree S.R X'} {c'' : Tree S.R X''} {h : W}

/-- More names known, and a weaker relation. -/
theorem RelHalf.mono (hr : M.RelHalf ρ s c c' h) (hs : s ⊆ s')
    (hρ : ∀ G x x' h', ρ G x x' h' → ρ' G x x' h') : M.RelHalf ρ' s' c c' h :=
  RelHalf.proof_mono hr hs hρ

theorem RelNom.mono (hr : M.RelNom ρ s c c' h) (hs : s ⊆ s')
    (hρ : ∀ G x x' h', ρ G x x' h' → ρ' G x x' h') : M.RelNom ρ' s' c c' h :=
  RelNom.proof_mono hr hs hρ

/-- A tree is related to itself, by a relation that holds of each of its exits with itself. -/
theorem RelHalf.id {ρ : Finset 𝔸 → X → X → W → Prop}
    (hρ : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
      E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q →
      ∀ (B N : Finset 𝔸) (x : X) (h' : W) (q'' : E.Q), M.AExits E D c h q B N x h' q'' →
        ρ (D ∪ N ∪ B) x x h') : M.RelHalf ρ s c c h :=
  RelHalf.proof_id hρ

/-- Agreement with related ends is reflexive, on a relation that holds of each exit with
itself. -/
theorem RelNom.refl {ρ : Finset 𝔸 → X → X → W → Prop}
    (hρ : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
      E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q →
      ∀ (B N : Finset 𝔸) (x : X) (h' : W) (q'' : E.Q), M.AExits E D c h q B N x h' q'' →
        ρ (D ∪ N ∪ B) x x h') : M.RelNom ρ s c c h :=
  RelNom.proof_refl hρ

/-- Agreement with related ends is symmetric, for the converse relation. -/
theorem RelNom.symm (hr : M.RelNom ρ s c c' h) :
    M.RelNom (fun G x' x h' => ρ G x x' h') s c' c h :=
  RelNom.proof_symm hr

theorem RelHalf.trans {ρ₁ : Finset 𝔸 → X → X' → W → Prop} {ρ₂ : Finset 𝔸 → X' → X'' → W → Prop}
    (h₁ : M.RelHalf ρ₁ s c c' h) (h₂ : M.RelHalf ρ₂ s c' c'' h) :
    M.RelHalf (relComp ρ₁ ρ₂) s c c'' h :=
  RelHalf.proof_trans h₁ h₂

/-- Agreement with related ends is transitive, for the composite relation. -/
theorem RelNom.trans {ρ₁ : Finset 𝔸 → X → X' → W → Prop} {ρ₂ : Finset 𝔸 → X' → X'' → W → Prop}
    (h₁ : M.RelNom ρ₁ s c c' h) (h₂ : M.RelNom ρ₂ s c' c'' h) :
    M.RelNom (relComp ρ₁ ρ₂) s c c'' h :=
  RelNom.proof_trans h₁ h₂

end Laws

/-! ## With equality it is `AgreeNom` -/

section Eq

variable {s : Finset 𝔸} {c c' : Tree S.R X} {h : W}

/-- A refinement is a half of agreement with equal ends: an outcome has a run to each of its
representatives. -/
theorem RefNom.relHalf (hE : M.Equivariant) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s)
    (href : M.RefNom s c c' h) : M.RelHalf (fun _ x x' _ => x = x') s c c' h :=
  RefNom.proof_relHalf hE hc' hh href

/-- A half of agreement with equal ends is a refinement: the two runs made the same names of the
result and of the part. -/
theorem RelHalf.refNom (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s)
    (hr : M.RelHalf (fun _ x x' _ => x = x') s c c' h) : M.RefNom s c c' h :=
  RelHalf.proof_refNom hI hW hc hc' hh hr

/-- `AgreeNom` is agreement with equal ends. -/
theorem agreeNom_iff_relNom (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s) :
    M.AgreeNom s c c' h ↔ M.RelNom (fun _ x x' _ => x = x') s c c' h :=
  proof_agreeNom_iff_relNom hE hI hW hc hc' hh

end Eq

/-! ## `ret` -/

section Ret

variable {E : Env 𝔸 W}

/-- A run of `ret z` is moves of the environment, and they are a run of any other `ret`. -/
theorem AExits.ret_swap {D : Finset 𝔸} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸} {z z₁ : X}
    (z' : X') (r : M.AExits E D (Tree.ret z : Tree S.R X) h q B N z₁ h' q'') :
    M.AExits E D (Tree.ret z' : Tree S.R X') h q ∅ N z' h' q'' :=
  AExits.proof_ret_swap z' r

/-- Two `ret`s are related, if their results are, whatever names are known.  The runs of a `ret`
are the moves of the environment, and it does not diverge. -/
theorem RelHalf.ret {ρ : Finset 𝔸 → X → X' → W → Prop} {s : Finset 𝔸} {x : X} {x' : X'} {h : W}
    (hρ : ∀ G, s ⊆ G → ρ G x x' h) :
    M.RelHalf ρ s (Tree.ret x : Tree S.R X) (Tree.ret x' : Tree S.R X') h :=
  RelHalf.proof_ret hρ

theorem RelNom.ret {ρ : Finset 𝔸 → X → X' → W → Prop} {s : Finset 𝔸} {x : X} {x' : X'} {h : W}
    (hρ : ∀ G, s ⊆ G → ρ G x x' h) :
    M.RelNom ρ s (Tree.ret x : Tree S.R X) (Tree.ret x' : Tree S.R X') h :=
  RelNom.proof_ret hρ

end Ret

/-! ## Sequencing -/

section Bind

variable {ρ : Finset 𝔸 → X → X' → W → Prop} {σ : Finset 𝔸 → Y → Y' → W → Prop} {s : Finset 𝔸}
  {c : Tree S.R X} {c' : Tree S.R X'} {d : X → Tree S.R Y} {d' : X' → Tree S.R Y'} {h : W}

/-- One half of `RelNom.bind`, beside one environment: the four clauses.  It follows
`AgreeNom.bind_aux`; where that has an outcome of the first tree, this has a run of it, whose
names are apart from those of the run that goes on. -/
theorem RelHalf.bind_aux (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s)
    (hd : FunSupports (↑s : Set 𝔸) d) (hd' : FunSupports (↑s : Set 𝔸) d')
    (hcc : M.RelHalf ρ s c c' h)
    (hdd : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
      E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q →
      ∀ (B N : Finset 𝔸) (x : X) (h₁ : W) (q₁ : E.Q) (B' : Finset 𝔸) (x' : X'),
        M.AExits E D c h q B N x h₁ q₁ → M.AExits E D c' h q B' N x' h₁ q₁ →
        ρ (D ∪ N ∪ (B ∪ B')) x x' h₁ → M.RelHalf σ (D ∪ N ∪ (B ∪ B')) (d x) (d' x') h₁)
    (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (hsD : s ⊆ D)
    (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q) :
    (∀ (B N : Finset 𝔸) (y : Y) (h₂ : W) (q₂ : E.Q),
      M.AExits E D (Tree.bind c d) h q B N y h₂ q₂ →
      ∀ F : Finset 𝔸, ∃ (B' : Finset 𝔸) (y' : Y'),
        M.AExits E D (Tree.bind c' d') h q B' N y' h₂ q₂ ∧ Disjoint (B' \ B) F ∧
          σ (D ∪ N ∪ (B ∪ B')) y y' h₂) ∧
    (∀ q' : E.Q, M.ACovers E D (Tree.bind c d) h q q' →
      M.ACovers E D (Tree.bind c' d') h q q') ∧
    (∀ q' : E.Q, M.ADivAt E D (Tree.bind c d) h q q' →
      M.ADivAt E D (Tree.bind c' d') h q q') ∧
    (M.AInfs E D (Tree.bind c d) h q → M.AInfs E D (Tree.bind c' d') h q) :=
  RelHalf.proof_bind_aux hE hI hW hc hc' hh hd hd' hcc hdd E D q hsD hN hq hf

/-- One half of `RelNom.bind`. -/
theorem RelHalf.bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s)
    (hd : FunSupports (↑s : Set 𝔸) d) (hd' : FunSupports (↑s : Set 𝔸) d')
    (hcc : M.RelHalf ρ s c c' h)
    (hdd : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
      E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q →
      ∀ (B N : Finset 𝔸) (x : X) (h₁ : W) (q₁ : E.Q) (B' : Finset 𝔸) (x' : X'),
        M.AExits E D c h q B N x h₁ q₁ → M.AExits E D c' h q B' N x' h₁ q₁ →
        ρ (D ∪ N ∪ (B ∪ B')) x x' h₁ → M.RelHalf σ (D ∪ N ∪ (B ∪ B')) (d x) (d' x') h₁) :
    M.RelHalf σ s (Tree.bind c d) (Tree.bind c' d') h :=
  RelHalf.proof_bind hE hI hW hc hc' hh hd hd' hcc hdd

/-- (A3) (b) for related ends: agreement with related ends is a congruence for `;`.  The
continuations are asked to be related at each pair of related exits of the two prefixes, beside
the same environment at the same state with the same part, knowing the names known there. -/
theorem RelNom.bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s)
    (hd : FunSupports (↑s : Set 𝔸) d) (hd' : FunSupports (↑s : Set 𝔸) d')
    (hcc : M.RelNom ρ s c c' h)
    (hdd : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
      E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q →
      ∀ (B N : Finset 𝔸) (x : X) (h₁ : W) (q₁ : E.Q) (B' : Finset 𝔸) (x' : X'),
        M.AExits E D c h q B N x h₁ q₁ → M.AExits E D c' h q B' N x' h₁ q₁ →
        ρ (D ∪ N ∪ (B ∪ B')) x x' h₁ → M.RelNom σ (D ∪ N ∪ (B ∪ B')) (d x) (d' x') h₁) :
    M.RelNom σ s (Tree.bind c d) (Tree.bind c' d') h :=
  RelNom.proof_bind hE hI hW hc hc' hh hd hd' hcc hdd

end Bind

/-! ## The names known at two ends -/

section Ends

variable {D B B' N : Finset 𝔸}

omit [Infinite 𝔸] in
/-- The names known at the end of the first run are among those known at the two ends. -/
theorem ends_sub_left : D ∪ B ∪ N ⊆ D ∪ N ∪ (B ∪ B') := by
  intro a ha
  simp only [Finset.mem_union] at ha ⊢
  tauto

omit [Infinite 𝔸] in
/-- The names known at the end of the second run are among those known at the two ends. -/
theorem ends_sub_right : D ∪ B' ∪ N ⊆ D ∪ N ∪ (B ∪ B') := by
  intro a ha
  simp only [Finset.mem_union] at ha ⊢
  tauto

end Ends

/-! ## A function of the results -/

section Unbind

variable {ρ : Finset 𝔸 → Y → Y' → W → Prop} {s : Finset 𝔸} {c : Tree S.R X} {c' : Tree S.R X'}
  {φ : X → Y} {φ' : X' → Y'} {h : W}

/-- Two trees whose results, after a function of each, are related: the trees agree, with results
that the functions take to related ones.  The relation is not told the same names: the three runs
that are composed have made other names. -/
theorem RelNom.of_bind_ret (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s)
    (hφ : FunSupports (↑s : Set 𝔸) fun x => (Tree.ret (φ x) : Tree S.R Y))
    (hφ' : FunSupports (↑s : Set 𝔸) fun x => (Tree.ret (φ' x) : Tree S.R Y'))
    (hr : M.RelNom ρ s (Tree.bind c fun x => Tree.ret (φ x)) (Tree.bind c' fun x => Tree.ret (φ' x))
      h) :
    M.RelNom (fun _ x x' h' => ∃ G, ρ G (φ x) (φ' x') h') s c c' h :=
  RelNom.proof_of_bind_ret hE hI hW hc hc' hh hφ hφ' hr

end Unbind

end Machine

end SSA
