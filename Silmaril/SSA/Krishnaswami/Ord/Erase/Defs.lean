module

public import Silmaril.SSA.Krishnaswami.Ord.Strict.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Erase.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Erasing a strict region to ordinary SSA (ssa.md §4.2, (R4))

For a strict region `β : SRgn S Γ L` this file constructs its erasure: block interfaces
`β.iface`, a program `β.prog` with `Σ ⊢ G`, and a dominance tree `β.par` with a derivation
`Σ | Γ; L ⊢ D_β` (`SRgn.exists_der`, `SRgn.der`), packaged as `SRgn.erase : WfProg S Γ L`.
`SRgn.reg_der` is (R4): `reg(D_β) = β`, an equality of regions.

* `STree S Γ K` is a strict region written as the notes write it for the erasure,
  `β = e; (τ where (ℓᵢ(xᵢ) : {βᵢ},)ᵢ)`: a block `e; τ` of ordinary SSA and the strict regions `βᵢ`.
  `SRgn.tree` puts a strict region in this form, and `SRgn.tree_rgn` says that the region is the
  same.
* `At t A` is a position of the tree `t` other than its root: a block `ℓ(x : A)` of the erasure.
  `STree.N` lists the parameter types of all the blocks, and `At.idx`, `STree.pos` are the
  bijection between positions and the labels `Var t.N A` of the program.
* The interface of the block at a position `q` is `(Γ'; x : A ⊣ Δ ▷ J)` where `Γ'` is the whole
  lexical scope of `q` (`At.scope`), `Δ` is what its block binds, and `J` is the whole lexical
  label context: the children of `q`, then `At.labs`.  The names of these variables and labels
  are `At.vname` and `At.lname`.
* `STree.exists_der_at` is the induction of the proof of (R4): the rule dom at each block, with
  `Γ' = Γ` and `J = K'`, so that both inclusions are identities.

Differences from ssa.md §4.2 are in the docstring of `SRgn.reg_der`.
-/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

/-! ## A strict region as a block and its children -/

/-- A strict region in the form `e; (τ where (ℓᵢ(xᵢ) : {βᵢ},)ᵢ)` of ssa.md §4.2: the block `e; τ`,
which binds `Δ` and jumps to the labels `C ++ K`, and for each label of `C` a strict region in the
scope `Γ, Δ, xᵢ : Aᵢ`. -/
inductive STree (S : Sig) : Ctx S → Ctx S → Type
  | node {Γ K : Ctx S} (Δ C : Ctx S) (b : Blk S Γ Δ (C ++ K))
      (kids : ∀ ⦃A : S.Ty⦄, Var C A → STree S (A :: ext Γ Δ) (C ++ K)) : STree S Γ K

namespace STree

variable {Γ K : Ctx S}

/-- `Δ`: the variables that the root block binds. -/
def bnd : STree S Γ K → Ctx S
  | .node Δ _ _ _ => Δ

/-- The labels of the where-block: the children of the root. -/
def lab : STree S Γ K → Ctx S
  | .node _ C _ _ => C

/-- The root block `e; τ`. -/
def blk : (t : STree S Γ K) → Blk S Γ t.bnd (t.lab ++ K)
  | .node _ _ b _ => b

/-- The children `βᵢ`. -/
def kids : (t : STree S Γ K) → ∀ ⦃A : S.Ty⦄, Var t.lab A → STree S (A :: ext Γ t.bnd) (t.lab ++ K)
  | .node _ _ _ kids => kids

/-- The region `e; (τ where (ℓᵢ(xᵢ) : {βᵢ},)ᵢ)`. -/
def rgn : {Γ K : Ctx S} → STree S Γ K → Rgn S Γ K
  | _, _, .node _ C b kids => b.lets.plug (.wh C b.tmr.rgn fun _ c => (kids c).rgn)

end STree

/-- A strict region in the form `e; (τ where (ℓᵢ(xᵢ) : {βᵢ},)ᵢ)`. -/
def SRgn.tree : {Γ L : Ctx S} → SRgn S Γ L → STree S Γ L
  | _, _, .tmr N τ W => .node [] N (.end_ τ) fun _ x => (W x).tree
  | _, _, .let_ v β =>
      match β.tree with
      | .node Δ C b kids => .node (_ :: Δ) C (.let_ v b) kids
  | _, _, .pop p v β =>
      match β.tree with
      | .node Δ C b kids => .node (_ :: Δ) C (.pop p v b) kids
  | _, _, .eop f v β =>
      match β.tree with
      | .node Δ C b kids => .node (_ :: Δ) C (.eop f v b) kids
  | _, _, .letpair v β =>
      match β.tree with
      | .node Δ C b kids => .node (_ :: _ :: Δ) C (.letpair v b) kids

/-! ## The concatenation of a family of contexts -/

/-- The concatenation of the contexts `f c`, for the labels `c` of `C`. -/
def bind : (C : Ctx S) → (∀ ⦃B : S.Ty⦄, Var C B → Ctx S) → Ctx S
  | [], _ => []
  | _ :: C, f => f .z ++ bind C fun _ c => f (.s c)

/-- A variable of `f c` as a variable of the concatenation. -/
def Var.bindIn {A : S.Ty} : {C : Ctx S} → {f : ∀ ⦃B : S.Ty⦄, Var C B → Ctx S} → {B : S.Ty} →
    (c : Var C B) → Var (f c) A → Var (bind C f) A
  | _ :: _, _, _, .z, x => x.appL
  | _ :: _, f, _, .s c, x => Var.appR _ (Var.bindIn (f := fun _ c => f (.s c)) c x)

/-- Every variable of the concatenation is a variable of some `f c`. -/
def Var.bindElim {A : S.Ty} {α : Sort _} : (C : Ctx S) → (f : ∀ ⦃B : S.Ty⦄, Var C B → Ctx S) →
    (∀ ⦃B : S.Ty⦄ (c : Var C B), Var (f c) A → α) → Var (bind C f) A → α
  | [], _, _, x => nomatch x
  | _ :: C, f, h, x =>
      Var.appCases (f .z) (motive := fun _ => α) (fun y => h .z y)
        (fun y => Var.bindElim C (fun _ c => f (.s c)) (fun _ c y => h (.s c) y) y) x

/-! ## The blocks of the erasure -/

/-- A position of the tree other than the root: a block `ℓ(x : A)` of the erasure.  `here c` is
the child `c` of the root, and `there c q` is the position `q` of the child `c`. -/
inductive At : {Γ K : Ctx S} → STree S Γ K → S.Ty → Type
  | here {Γ K Δ C : Ctx S} {b : Blk S Γ Δ (C ++ K)}
      {kids : ∀ ⦃A : S.Ty⦄, Var C A → STree S (A :: ext Γ Δ) (C ++ K)} {A : S.Ty} (c : Var C A) :
      At (.node Δ C b kids) A
  | there {Γ K Δ C : Ctx S} {b : Blk S Γ Δ (C ++ K)}
      {kids : ∀ ⦃A : S.Ty⦄, Var C A → STree S (A :: ext Γ Δ) (C ++ K)} {A B : S.Ty} (c : Var C B) :
      At (kids c) A → At (.node Δ C b kids) A

/-- The parameter types of the blocks of the erasure: for each child of the root, its parameter
and then the blocks of its erasure. -/
def STree.N : {Γ K : Ctx S} → STree S Γ K → Ctx S
  | _, _, .node _ C _ kids => bind C fun B c => B :: (kids c).N

/-- The label of a block. -/
def At.idx : {Γ K : Ctx S} → {t : STree S Γ K} → {A : S.Ty} → At t A → Var t.N A
  | _, _, _, _, .here (kids := kids) c =>
      Var.bindIn (f := fun B c => B :: (kids c).N) c .z
  | _, _, _, _, .there (kids := kids) c q =>
      Var.bindIn (f := fun B c => B :: (kids c).N) c (.s q.idx)

/-- One step of `STree.pos`. -/
def At.ofCons {Γ K Δ C : Ctx S} {b : Blk S Γ Δ (C ++ K)}
    {kids : ∀ ⦃A : S.Ty⦄, Var C A → STree S (A :: ext Γ Δ) (C ++ K)} {A B : S.Ty} (c : Var C B)
    (r : Var (kids c).N A → At (kids c) A) : Var (B :: (kids c).N) A → At (.node Δ C b kids) A
  | .z => .here c
  | .s y => .there c (r y)

/-- The block of a label. -/
def STree.pos : {Γ K : Ctx S} → (t : STree S Γ K) → {A : S.Ty} → Var t.N A → At t A
  | _, _, .node _ C _ kids, _, x =>
      Var.bindElim C (fun B c => B :: (kids c).N)
        (fun _ c y => At.ofCons c (fun y => (kids c).pos y) y) x

namespace At

variable {Γ K : Ctx S}

/-- The lexical scope of a block, without its parameter: the scope of the root, and what the
blocks above it bind. -/
def scope : {Γ K : Ctx S} → {t : STree S Γ K} → {A : S.Ty} → At t A → Ctx S
  | Γ, _, _, _, .here (Δ := Δ) _ => ext Γ Δ
  | _, _, _, _, .there _ q => q.scope

/-- The lexical label context of a block: the labels of the root, and the blocks declared above
it. -/
def labs : {Γ K : Ctx S} → {t : STree S Γ K} → {A : S.Ty} → At t A → Ctx S
  | _, K, _, _, .here (C := C) _ => C ++ K
  | _, _, _, _, .there _ q => q.labs

/-- The strict region at a position. -/
def tree : {Γ K : Ctx S} → {t : STree S Γ K} → {A : S.Ty} → (q : At t A) →
    STree S (A :: q.scope) q.labs
  | _, _, _, _, .here (kids := kids) c => kids c
  | _, _, _, _, .there _ q => q.tree

end At

/-- The child `c` of the root, as a position. -/
def STree.root {Γ K : Ctx S} : (t : STree S Γ K) → {B : S.Ty} → Var t.lab B → At t B
  | .node _ _ _ _, _, c => .here c

namespace At

/-- The child `c` of the block at `q`. -/
def child : {Γ K : Ctx S} → {t : STree S Γ K} → {A : S.Ty} → (q : At t A) → {B : S.Ty} →
    Var q.tree.lab B → At t B
  | _, _, _, _, .here (kids := kids) c, _, c' => .there c ((kids c).root c')
  | _, _, _, _, .there c q, _, c' => .there c (q.child c')

/-- The parent of a block; `none` is the root. -/
def par : {Γ K : Ctx S} → {t : STree S Γ K} → {A : S.Ty} → At t A →
    Option ((B : S.Ty) × At t B)
  | _, _, _, _, .here _ => none
  | _, _, _, _, .there c q =>
      some (match q.par with
        | none => ⟨_, .here c⟩
        | some p => ⟨p.1, .there c p.2⟩)

/-- The depth of a block below the children of the root. -/
def depth : {Γ K : Ctx S} → {t : STree S Γ K} → {A : S.Ty} → At t A → Nat
  | _, _, _, _, .here _ => 0
  | _, _, _, _, .there _ q => q.depth + 1

end At

/-! ## Names -/

section Names

variable {T Tl : S.Ty → Type}

/-- The names of the scope `Γ, x : A`. -/
def consName {Γ : Ctx S} {A : S.Ty} (a : T A) (ν : ∀ ⦃B : S.Ty⦄, Var Γ B → T B) :
    ∀ ⦃B : S.Ty⦄, Var (A :: Γ) B → T B
  | _, .z => a
  | _, .s x => ν x

/-- The names of the scope `Γ, Δ`. -/
def extName {Γ : Ctx S} (Δ : Ctx S) (ν : ∀ ⦃B : S.Ty⦄, Var Γ B → T B)
    (β : ∀ ⦃B : S.Ty⦄, Var Δ B → T B) ⦃B : S.Ty⦄ : Var (ext Γ Δ) B → T B :=
  fun x =>
    match Var.extSplit Δ x with
    | .inl x => ν x
    | .inr y => β y

/-- The names of the labels `C ++ K`. -/
def appName {K : Ctx S} (C : Ctx S) (l : ∀ ⦃B : S.Ty⦄, Var C B → Tl B)
    (r : ∀ ⦃B : S.Ty⦄, Var K B → Tl B) ⦃B : S.Ty⦄ : Var (C ++ K) B → Tl B :=
  Var.appCases C (motive := fun _ => Tl B) (fun c => l c) (fun k => r k)

/-- What gives the variables and labels in scope in a tree their names: the names of the scope
and of the labels of the root, of the parameter of each block, of the variables each block
binds, and of the label of each block. -/
structure Env (T Tl : S.Ty → Type) {Γ K : Ctx S} (t : STree S Γ K) where
  /-- the scope of the root -/
  ν : ∀ ⦃B : S.Ty⦄, Var Γ B → T B
  /-- the parameter of a block -/
  pn : ∀ ⦃B : S.Ty⦄, At t B → T B
  /-- the variables that the root binds -/
  rb : ∀ ⦃B : S.Ty⦄, Var t.bnd B → T B
  /-- the variables that a block binds -/
  bn : ∀ ⦃A : S.Ty⦄ (q : At t A) ⦃B : S.Ty⦄, Var q.tree.bnd B → T B
  /-- the labels of the root -/
  νK : ∀ ⦃B : S.Ty⦄, Var K B → Tl B
  /-- the label of a block -/
  ln : ∀ ⦃B : S.Ty⦄, At t B → Tl B

/-- The names in the child `c` of the root. -/
def Env.kid {Γ K Δ C : Ctx S} {b : Blk S Γ Δ (C ++ K)}
    {kids : ∀ ⦃A : S.Ty⦄, Var C A → STree S (A :: ext Γ Δ) (C ++ K)}
    (e : Env T Tl (.node Δ C b kids)) {B : S.Ty} (c : Var C B) : Env T Tl (kids c) where
  ν := consName (e.pn (.here c)) (extName Δ e.ν e.rb)
  pn := fun _ q => e.pn (.there c q)
  rb := fun _ y => e.bn (.here c) y
  bn := fun _ q _ y => e.bn (.there c q) y
  νK := appName C (fun _ c => e.ln (.here c)) e.νK
  ln := fun _ q => e.ln (.there c q)

/-- The names of the lexical scope of a block. -/
def At.vname : {Γ K : Ctx S} → {t : STree S Γ K} → {A : S.Ty} → (q : At t A) → Env T Tl t →
    ∀ ⦃B : S.Ty⦄, Var q.scope B → T B
  | _, _, _, _, .here (Δ := Δ) _, e => extName Δ e.ν e.rb
  | _, _, _, _, .there c q, e => q.vname (e.kid c)

/-- The names of the lexical label context of a block. -/
def At.lname : {Γ K : Ctx S} → {t : STree S Γ K} → {A : S.Ty} → (q : At t A) → Env T Tl t →
    ∀ ⦃B : S.Ty⦄, Var q.labs B → Tl B
  | _, _, _, _, .here (C := C) _, e => appName C (fun _ c => e.ln (.here c)) e.νK
  | _, _, _, _, .there c q, e => q.lname (e.kid c)

/-- A block `ℓ(x : A)` with its surroundings: its scope and its labels, with their names, and
the strict region. -/
structure Info (S : Sig) (T Tl : S.Ty → Type) (A : S.Ty) where
  scope : Ctx S
  vname : ∀ ⦃B : S.Ty⦄, Var scope B → T B
  labs : Ctx S
  lname : ∀ ⦃B : S.Ty⦄, Var labs B → Tl B
  tree : STree S (A :: scope) labs

/-- The block at a position, with its surroundings. -/
def At.info {Γ K : Ctx S} {t : STree S Γ K} {A : S.Ty} (q : At t A) (e : Env T Tl t) :
    Info S T Tl A :=
  ⟨q.scope, q.vname e, q.labs, q.lname e, q.tree⟩

end Names

/-! ## The erasure -/

namespace STree

variable {Γ L : Ctx S}

/-- `Δ` for each node of the erasure. -/
def bndF (t : STree S Γ L) : Option (Lab t.N) → Ctx S
  | none => t.bnd
  | some b => (t.pos b.2).tree.bnd

/-- The pair of a block's typing and the block, as one type, for the induction. -/
abbrev Pack (S : Sig) : Type := (Γ : Ctx S) × (K : Ctx S) × STree S Γ K

/-- `Kid s s'`: `s` is a child of the root of `s'`. -/
def Kid (s s' : Pack S) : Prop := ∃ (B : S.Ty) (c : Var s'.2.2.lab B), s = ⟨_, _, s'.2.2.kids c⟩

end STree

end SSA.Ord
