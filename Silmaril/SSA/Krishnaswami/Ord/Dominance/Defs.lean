module

public import Silmaril.SSA.Krishnaswami.Ord.Syntax.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Ord.Dominance.Finite

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Dominance.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Ordinary SSA: the dominance derivation (ssa.md §3.3, §3.5)

`Iface.Der` is the judgement `Σ | Γ; K ⊢ D` on the block interfaces of `SSA/Ord/Syntax.lean`, as
data: its constructor `Der.dom` is the rule dom, and a derivation is a tree `ℓ{D₁, …, Dₘ}` with
one instance of dom for each block.

* The scope `Γ` and the labels `K` of the judgement are contexts with a name for each entry.
  The premises `Γ' ⊆ Γ` and `J ⊆ K'` are maps of variables `ρ` and of labels `κ` that preserve
  names.  These are what `reg` (§4.1) needs to read the block as a region in scope `Γ` with labels
  `K'`; since names are distinct there is at most one such map.
* The children of an instance of dom are indexed by the labels of a context `C`, which is the
  where-block `(ℓᵢ(xᵢ) : {…},)ᵢ` that `reg` declares, and `K' = C ++ K`.
* The tree that a derivation follows is given beforehand by its parent function `par`: the
  children at `n` are the blocks with parent `n`, each once.  With `Rooted par` this is "the
  nodes are `main` and the labels of `G`, each once, with root `main`".
* The blocks of the tree are those of a set `keep`, so that the program `G∖U` of §4.4 is the
  same interfaces with a smaller `keep`.  For the whole program, `keep` is `fun _ => True`.

`Iface.Derives` is `Σ | Γ; L ⊢ D` for a dominance tree `D`.  It is equivalent to the description of
`SSA/Ord/Graph.lean` by sets of names (`Iface.derives_iff`), and so (D1) and (D2) hold for it:
`Iface.Derives.anc_mem_path`, `Iface.Derives.sdom`, `Iface.Derives.use_sdom` and
`Iface.Derives.domTree`.
-/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

@[simp]
theorem Var.appCases_appL {L : Ctx S} {A : S.Ty} : (N : Ctx S) →
    {motive : Var (N ++ L) A → Sort _} → (l : ∀ x : Var N A, motive x.appL) →
    (r : ∀ x : Var L A, motive (Var.appR N x)) → (x : Var N A) →
    Var.appCases N l r x.appL = l x
  | _ :: _, _, _, _, .z => rfl
  | _ :: N, motive, l, r, .s x =>
      Var.appCases_appL N (motive := fun y => motive (.s y)) (fun x => l (.s x)) (fun x => r x) x

@[simp]
theorem Var.appCases_appR {L : Ctx S} {A : S.Ty} : (N : Ctx S) →
    {motive : Var (N ++ L) A → Sort _} → (l : ∀ x : Var N A, motive x.appL) →
    (r : ∀ x : Var L A, motive (Var.appR N x)) → (x : Var L A) →
    Var.appCases N l r (Var.appR N x) = r x
  | [], _, _, _, _ => rfl
  | _ :: N, motive, l, r, x =>
      Var.appCases_appR N (motive := fun y => motive (.s y)) (fun x => l (.s x)) (fun x => r x) x

/-- Every label of `N ++ L` is a label of `N` or a label of `L`. -/
theorem Var.app_cases {L : Ctx S} {A : S.Ty} (N : Ctx S) (x : Var (N ++ L) A) :
    (∃ y : Var N A, x = y.appL) ∨ (∃ y : Var L A, x = Var.appR N y) :=
  Var.appCases N (motive := fun x => (∃ y : Var N A, x = y.appL) ∨ (∃ y : Var L A, x = Var.appR N y))
    (fun y => .inl ⟨y, rfl⟩) (fun y => .inr ⟨y, rfl⟩) x

/-- The labels of a program are finitely many. -/
instance Lab.finite : (N : Ctx S) → Finite (Lab N) := by exact Lab.proof_finite

namespace Iface

variable {Γ L : Ctx S} (P : Iface S Γ L)

/-- The names of the inputs. -/
def inpName ⦃A : S.Ty⦄ (x : Var Γ A) : P.VarName A := .inp x

/-- The names of the exits. -/
def exitName ⦃A : S.Ty⦄ (x : Var L A) : P.LabName A := .exit x

/-- The names of the labels `K' = K, ℓ₁(A₁), …, ℓₘ(Aₘ)`, given the names of `K` and the blocks
`ℓᵢ`. -/
def labName {Ks : Ctx S} (C : Ctx S) (ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A)
    (κ : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A) ⦃A : S.Ty⦄ : Var (C ++ Ks) A → P.LabName A :=
  Var.appCases C (motive := fun _ => P.LabName A) (fun c => .blk (ch c)) (fun k => κ k)

variable (keep : Lab P.N → Prop)

/-- The labels of the blocks of `keep`. -/
abbrev KLab : Type := {b : Lab P.N // keep b}

/-- The interfaces of the blocks of `keep`, as a `Flow`. -/
def flowOn : Flow (P.KLab keep) ((A : S.Ty) × P.VarName A) ((A : S.Ty) × P.LabName A) :=
  P.flow.comap Subtype.val Subtype.val_injective

variable (par : P.KLab keep → Option (P.KLab keep))

/-- `Der P keep par Γs νΓ Ks νK n` is the judgement `Σ | Γ; K ⊢ D`, where `Γ` is the scope `Γs` with
the names `νΓ`, `K` is the labels `Ks` with the names `νK`, and `D` is the subtree at `n` of the
tree with parent function `par`.

The constructor is the rule dom.  `C` lists the children of `n`, each once (`ch`, `hpar`, `hinj`,
`hsurj`).  `ρ` is the premise `Γ' ⊆ Γ` and `κ` the premise `J ⊆ K'`, with `K' = C ++ Ks`.  The
children are checked in the scope `Γ, x : A, Δ` with the labels `K'`. -/
inductive Der : (Γs : Ctx S) → (∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A) → (Ks : Ctx S) →
    (∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A) → Option (P.KLab keep) → Type
  | dom {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {Ks : Ctx S}
      {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} (n : Option (P.KLab keep))
      (C : Ctx S) (ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A)
      (hk : ∀ ⦃A : S.Ty⦄ (c : Var C A), keep ⟨A, ch c⟩)
      (hpar : ∀ ⦃A : S.Ty⦄ (c : Var C A), par ⟨⟨A, ch c⟩, hk c⟩ = n)
      (hinj : ∀ ⦃A : S.Ty⦄ (c c' : Var C A), ch c = ch c' → c = c')
      (hsurj : ∀ b : P.KLab keep, par b = n → ∃ c : Var C b.1.1, ch c = b.1.2)
      (ρ : Ren (P.use (n.map Subtype.val)) Γs)
      (hρ : ∀ ⦃A : S.Ty⦄ (x : Var (P.use (n.map Subtype.val)) A), νΓ (ρ x) = P.useName _ x)
      (κ : Ren (P.jmp (n.map Subtype.val)) (C ++ Ks))
      (hκ : ∀ ⦃A : S.Ty⦄ (x : Var (P.jmp (n.map Subtype.val)) A),
        P.labName C ch νK (κ x) = P.jmpName _ x)
      (sub : ∀ ⦃A : S.Ty⦄ (c : Var C A),
        Der (ext (ent (n.map Subtype.val) ++ Γs) (P.bnd (n.map Subtype.val)))
          (P.scopeName (n.map Subtype.val) νΓ) (C ++ Ks) (P.labName C ch νK)
          (some ⟨⟨A, ch c⟩, hk c⟩)) :
      Der Γs νΓ Ks νK n

/-- `Σ | Γ; L ⊢ D` for a dominance tree `D` on the blocks of `keep`, given by its parent function:
`par` is a tree with root `main`, and there is a derivation at `main` with the scope `Γ` and the
labels `L`. -/
def Derives : Prop := Rooted par ∧ Nonempty (P.Der keep par Γ P.inpName L P.exitName none)

end Iface

/-- A well-formed program `Γ ⊢ G ▷ L`: interfaces `Σ`, a program with `Σ ⊢ G`, and a dominance tree
`D` for `G` with `Σ | Γ; L ⊢ D`. -/
structure WfProg (S : Sig) (Γ L : Ctx S) where
  /-- `Σ` -/
  iface : Iface S Γ L
  /-- `G`, with `Σ ⊢ G` -/
  prog : Prog iface
  /-- the dominance tree `D` -/
  par : iface.KLab (fun _ => True) → Option (iface.KLab fun _ => True)
  rooted : Rooted par
  /-- `Σ | Γ; L ⊢ D` -/
  der : iface.Der (fun _ => True) par Γ iface.inpName L iface.exitName none

end SSA.Ord
