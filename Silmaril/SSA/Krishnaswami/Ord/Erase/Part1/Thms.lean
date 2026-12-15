module

public import Silmaril.SSA.Krishnaswami.Ord.Erase.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ord.Erase.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Erase.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

namespace STree

variable {Γ K : Ctx S}

theorem rgn_eq (t : STree S Γ K) :
    t.rgn = t.blk.lets.plug (.wh t.lab t.blk.tmr.rgn fun _ c => (t.kids c).rgn) := by
  cases t
  rfl

end STree

/-- The decomposition of ssa.md §4.2: `β = e; (τ where (ℓᵢ(xᵢ) : {βᵢ},)ᵢ)`, as regions. -/
theorem SRgn.tree_rgn {Γ L : Ctx S} (β : SRgn S Γ L) : β.tree.rgn = β.rgn :=
  SRgn.proof_tree_rgn β

theorem Var.bindElim_bindIn {A : S.Ty} {α : Sort _} : {C : Ctx S} →
    {f : ∀ ⦃B : S.Ty⦄, Var C B → Ctx S} → (h : ∀ ⦃B : S.Ty⦄ (c : Var C B), Var (f c) A → α) →
    {B : S.Ty} → (c : Var C B) → (x : Var (f c) A) →
    Var.bindElim C f h (Var.bindIn c x) = h c x :=
  @Var.proof_bindElim_bindIn S A α

theorem Var.bind_cases {A : S.Ty} : (C : Ctx S) → (f : ∀ ⦃B : S.Ty⦄, Var C B → Ctx S) →
    (x : Var (bind C f) A) → ∃ (B : S.Ty) (c : Var C B) (y : Var (f c) A), x = Var.bindIn c y :=
  Var.proof_bind_cases

theorem STree.pos_idx : {Γ K : Ctx S} → (t : STree S Γ K) → {A : S.Ty} → (q : At t A) →
    t.pos q.idx = q :=
  @STree.proof_pos_idx S

theorem STree.idx_pos : {Γ K : Ctx S} → (t : STree S Γ K) → {A : S.Ty} → (x : Var t.N A) →
    (t.pos x).idx = x :=
  @STree.proof_idx_pos S

theorem At.idx_inj {Γ K : Ctx S} {t : STree S Γ K} {A : S.Ty} {q q' : At t A}
    (h : q.idx = q'.idx) : q = q' := by
  rw [← t.pos_idx q, ← t.pos_idx q', h]

theorem STree.root_par {Γ K : Ctx S} (t : STree S Γ K) {B : S.Ty} (c : Var t.lab B) :
    (t.root c).par = none :=
  STree.proof_root_par t c

theorem STree.root_inj {Γ K : Ctx S} (t : STree S Γ K) {B : S.Ty} {c c' : Var t.lab B}
    (h : t.root c = t.root c') : c = c' :=
  STree.proof_root_inj t h

namespace At

theorem par_child : {Γ K : Ctx S} → {t : STree S Γ K} → {A : S.Ty} → (q : At t A) → {B : S.Ty} →
    (c : Var q.tree.lab B) → (q.child c).par = some ⟨A, q⟩ :=
  @proof_par_child S

theorem child_inj : {Γ K : Ctx S} → {t : STree S Γ K} → {A : S.Ty} → (q : At t A) → {B : S.Ty} →
    {c c' : Var q.tree.lab B} → q.child c = q.child c' → c = c' :=
  @proof_child_inj S

theorem par_none : {Γ K : Ctx S} → {t : STree S Γ K} → {B : S.Ty} → (q : At t B) →
    q.par = none → ∃ c : Var t.lab B, q = t.root c :=
  @proof_par_none S

theorem par_some : {Γ K : Ctx S} → {t : STree S Γ K} → {B : S.Ty} → (q : At t B) → {A : S.Ty} →
    (p : At t A) → q.par = some ⟨A, p⟩ → ∃ c : Var p.tree.lab B, q = p.child c :=
  @proof_par_some S

theorem depth_par : {Γ K : Ctx S} → {t : STree S Γ K} → {B : S.Ty} → (q : At t B) → {A : S.Ty} →
    (p : At t A) → q.par = some ⟨A, p⟩ → p.depth < q.depth :=
  @proof_depth_par S

end At

section Names

variable {T Tl : S.Ty → Type}

/-- The surroundings of a child of the root: the scope `Γ, Δ` and the labels `K'`. -/
theorem STree.root_info {Γ K : Ctx S} (t : STree S Γ K) (e : Env T Tl t) {B : S.Ty}
    (c : Var t.lab B) :
    (t.root c).info e =
      ⟨ext Γ t.bnd, extName t.bnd e.ν e.rb, t.lab ++ K,
        appName t.lab (fun _ c => e.ln (t.root c)) e.νK, t.kids c⟩ := by
  cases t
  rfl

/-- The surroundings of a child of the block `ℓ(x : A)` at `q`: the scope `Γ, x : A, Δ` and the
labels `K'`, as in the premises of the rule dom for the children. -/
theorem At.info_child : {Γ K : Ctx S} → {t : STree S Γ K} → {A : S.Ty} → (q : At t A) →
    (e : Env T Tl t) → {B : S.Ty} → (c : Var q.tree.lab B) →
    (q.child c).info e =
      ⟨ext (A :: q.scope) q.tree.bnd,
        extName q.tree.bnd (consName (e.pn q) (q.vname e)) (e.bn q), q.tree.lab ++ q.labs,
        appName q.tree.lab (fun _ c => e.ln (q.child c)) (q.lname e), q.tree.kids c⟩
  | _, _, _, _, .here (kids := kids) c₀, e, _, c => (kids c₀).root_info (e.kid c₀) c
  | _, _, _, _, .there c₀ q, e, _, c => At.info_child q (e.kid c₀) c

end Names

namespace STree

variable {Γ L : Ctx S}

/-- The names of the erasure: a variable is named by its binder and a label by its block. -/
def env (t : STree S Γ L) : Env (GVar Γ t.N t.bndF) (GLab t.N L) t where
  ν := fun _ x => .inp x
  pn := fun _ q => .param q.idx
  rb := fun _ y => .bnd none y
  bn := fun A q B y =>
    .bnd (some ⟨A, q.idx⟩)
      (cast (congrArg (fun p : At t A => Var p.tree.bnd B) (t.pos_idx q).symm) y)
  νK := fun _ x => .exit x
  ln := fun _ q => .blk q.idx

/-- The interfaces of the erasure (ssa.md §4.2): `Σ(ℓ) = (Γ'; x : A ⊣ Δ ▷ J)` where `Γ'` is the whole
lexical scope of the block and `J` its whole lexical label context. -/
def iface (t : STree S Γ L) : Iface S Γ L where
  N := t.N
  use := fun n =>
    match n with
    | none => Γ
    | some b => (t.pos b.2).scope
  bnd := t.bndF
  jmp := fun n =>
    match n with
    | none => t.lab ++ L
    | some b => (t.pos b.2).tree.lab ++ (t.pos b.2).labs
  useName := fun n =>
    match n with
    | none => fun _ x => .inp x
    | some b => (t.pos b.2).vname t.env
  jmpName := fun n =>
    match n with
    | none => appName t.lab (fun _ c => .blk (t.root c).idx) (fun _ x => .exit x)
    | some b =>
        appName (t.pos b.2).tree.lab (fun _ c => .blk ((t.pos b.2).child c).idx)
          ((t.pos b.2).lname t.env)

/-- The blocks of the erasure (ssa.md §4.2, the `cfg(β)` of [SSA] equation 29). -/
def prog (t : STree S Γ L) : Prog t.iface where
  blk := fun n =>
    match n with
    | none => t.blk
    | some b => (t.pos b.2).tree.blk

/-- The tree `D_β` of the erasure, as a parent function. -/
def par (t : STree S Γ L) :
    t.iface.KLab (fun _ => True) → Option (t.iface.KLab fun _ => True) :=
  fun b => (t.pos b.1.2).par.map fun p => ⟨⟨p.1, p.2.idx⟩, trivial⟩

theorem par_idx (t : STree S Γ L) {A : S.Ty} (q : At t A) :
    t.par ⟨⟨A, q.idx⟩, trivial⟩ = q.par.map fun p => ⟨⟨p.1, p.2.idx⟩, trivial⟩ := by
  show Option.map _ (t.pos q.idx).par = _
  rw [t.pos_idx]

/-- The names of the scope `Γ, x : A, Δ` of `Iface.scopeName`, by `extName`. -/
theorem scopeName_eq (P : Iface S Γ L) (n : P.Node) {Γs : Ctx S}
    (ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A) :
    P.scopeName n ν =
      extName (P.bnd n)
        (fun B x => Var.appCases (ent n) (motive := fun _ => P.VarName B) (fun e => P.entName n e)
          (fun x => ν x) x)
        (fun _ y => .bnd n y) := by
  funext B v
  unfold extName Iface.scopeName
  cases Var.extSplit (P.bnd n) v <;> rfl

theorem extName_congr {T : S.Ty → Type} {Γs : Ctx S} (Δ : Ctx S)
    {ν ν' : ∀ ⦃B : S.Ty⦄, Var Γs B → T B} {β β' : ∀ ⦃B : S.Ty⦄, Var Δ B → T B}
    (hν : ∀ ⦃B : S.Ty⦄ (x : Var Γs B), ν x = ν' x) (hβ : ∀ ⦃B : S.Ty⦄ (y : Var Δ B), β y = β' y) :
    extName Δ ν β = extName Δ ν' β' := by
  have h₁ : ν = ν' := by funext B x; exact hν x
  have h₂ : β = β' := by funext B y; exact hβ y
  rw [h₁, h₂]

/-- The names of the scope in which the children of `main` are checked. -/
theorem scopeName_none (t : STree S Γ L) :
    extName t.bnd t.env.ν t.env.rb = t.iface.scopeName none t.iface.inpName :=
  (scopeName_eq t.iface none _).symm

theorem kid_wf : WellFounded (Kid (S := S)) :=
  proof_kid_wf

/-- There is a derivation for the block `y` in the surroundings `i` whose region is the strict
region of `i`. -/
def Good (t : STree S Γ L) {B : S.Ty} (i : Info S (GVar Γ t.N t.bndF) (GLab t.N L) B)
    (y : Var t.N B) : Prop :=
  ∃ d : t.iface.Der (fun _ => True) t.par i.scope i.vname i.labs i.lname (some ⟨⟨B, y⟩, trivial⟩),
    d.reg t.prog = i.tree.rgn

end STree

/-! ## (R4) -/

namespace SRgn

variable {Γ L : Ctx S}

/-- The interfaces `Σ` of the erasure of `β` (ssa.md §4.2). -/
def iface (β : SRgn S Γ L) : Iface S Γ L := β.tree.iface

/-- The program `G` of the erasure of `β`, with `Σ ⊢ G` (ssa.md §4.2). -/
def prog (β : SRgn S Γ L) : Prog β.iface := β.tree.prog

/-- The tree `D_β` of the erasure of `β`, as a parent function (ssa.md §4.2). -/
def par (β : SRgn S Γ L) : β.iface.KLab (fun _ => True) → Option (β.iface.KLab fun _ => True) :=
  β.tree.par

end SRgn

end SSA.Ord
