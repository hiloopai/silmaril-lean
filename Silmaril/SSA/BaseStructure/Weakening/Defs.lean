module

public import Silmaril.SSA.BaseStructure.Thms

/-!
# Allocation with an imprecise postcondition

New proof for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions-theory.md` §1.3.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-base-structure.md`.
-/

@[expose] public section

namespace SSA.BaseStructure.Weakening

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx Std.sig}

/-- Forget which pointer was stored. Every standard allocation still satisfies this contract. -/
def alloc : Spec (Std.model 𝔸) Std.SEOp.alloc where
  G := .unit
  pre := fun _ _ => {emp}
  post := fun (a : Val 𝔸) _ (l : 𝔸) =>
    {h | h = Heap.single l a ∨ ∃ y, h = Heap.single l (.name y)}
  pre_smul := Std.allocSpec.pre_smul
  post_smul := by
    rintro π (a : Val 𝔸) _ (l : 𝔸) h (rfl | ⟨y, rfl⟩)
    · exact Or.inl (Heap.smul_single π l a)
    · exact Or.inr ⟨π • y, Heap.smul_single π l (.name y)⟩

/-- Keep all other contracts, the freshness flag and the empty region axiom set. -/
def withAlloc (sp : Spec (Std.model 𝔸) Std.SEOp.alloc) : Specs (Std.model 𝔸) :=
  { Std.specs 𝔸 with
    sp := fun f => match f with
    | .alloc => sp
    | .read => Std.readSpec
    | .write => Std.writeSpec
    | .free => Std.freeSpec
    | .ch => Std.chSpec }

/-- The weaker contract is the only change from the standard specification. -/
def specs (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : Specs (Std.model 𝔸) := withAlloc alloc

def ptr (x : Var Γ (.base .loc)) : Tm Std.sig .pure Γ (.base .val) :=
  Tm.pop (S := Std.sig) Std.SPOp.ptr (.var x)

def input (x : Var Γ (.base .loc)) :
    (f : Std.SEOp) → Tm Std.sig .pure Γ (Std.sig.esrc f) → Tm Std.sig .pure Γ (Std.sig.esrc f)
  | .alloc, _ => ptr x
  | .read, v => v
  | .write, v => v
  | .free, v => v
  | .ch, v => v

/-- Replace each sequential allocation argument by the pointer to `x`.
The two isolated threads in `par` retain their original semantic thread premises. -/
noncomputable def redirect : {Γ : Ctx Std.sig} → {l : Std.sig.LTy} → {P : Std.sig.CTy} →
    Var Γ (.base .loc) → RTm (Std.model 𝔸) Γ l P → RTm (Std.model 𝔸) Γ l P
  | _, _, _, _, .stoup => .stoup
  | _, _, _, x, .fst t => .fst (redirect x t)
  | _, _, _, x, .snd t => .snd (redirect x t)
  | _, _, _, x, .pair t s => .pair (redirect x t) (redirect x s)
  | _, _, _, _, .top => .top
  | _, _, _, x, .lam r => .lam (redirect (.s x) r)
  | _, _, _, x, .fix s t => .fix (redirect x s) (redirect x t)
  | _, _, _, x, .app t v => .app (redirect x t) v
  | _, _, _, x, .let_ v r => .let_ v (redirect (.s x) r)
  | _, _, _, x, .op f v r => .op f (input x f v) (redirect (.s x) r)
  | _, _, _, x, .letpair v r => .letpair v (redirect (.s (.s x)) r)
  | _, _, _, x, .case v r s => .case v (redirect (.s x) r) (redirect (.s x) s)
  | _, _, _, _, .abort v => .abort v
  | _, _, _, x, .slet t u => .slet (redirect x t) (redirect x u)
  | _, _, _, x, .inhale A P r => .inhale A P (redirect (.s x) r)
  | _, _, _, x, .exhale A P r => .exhale A P (redirect (.s x) r)
  | _, _, _, x, .observe A P r => .observe A P (redirect (.s x) r)
  | _, _, _, x, .new r => .new (redirect (.s x) r)
  | _, _, _, x, .par r s t => .par r s (redirect (.s (.s x)) t)

noncomputable def redirected (j : Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸)) :
    Var (ctx j) (.base .loc) → Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸) :=
  match j with
  | .reg m L r P ε => fun x => .reg m L (redirect x r) P ε
  | .lab m L t M => fun x => .lab m L (redirect x t) M
  | .eqReg L r s P => fun x => .eqReg L (redirect x r) (redirect x s) P
  | .eqLab L t u M => fun x => .eqLab L (redirect x t) (redirect x u) M

/-- Load the cell into a value, free the cell, then return the value. -/
def load (x : Var Γ (.base .loc)) : RTm (Std.model 𝔸) Γ (.arr (.base .val)) .reg :=
  .op .read (.var x) (.op .free (.var (.s x)) (.app .stoup (.var (.s .z))))

def storeLoad (x : Var Γ (.base .loc)) : RTm (Std.model 𝔸) Γ (.arr (.base .val)) .reg :=
  .op .alloc (ptr x) (load .z)

/-- The fresh pointer is the contents of the cell. The cell address itself does not escape. -/
noncomputable def code (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    RTm (Std.model 𝔸) [] (.arr (.base .val)) .reg :=
  .new (storeLoad .z)

/-- At a fixed name there is exactly one permitted value and heap. -/
noncomputable def result (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    Assn (Std.model 𝔸) [.base .val, .base .loc] :=
  (Assn.eqTop (ptr .z)).and .emp

/-- The stoup-let side and the specification statement of the one-name replacement. -/
noncomputable def equation (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸) :=
  .eqReg (.arr (.base Std.SBase.val) .top Fx.one)
    (.slet (.lam (.app .stoup (.var .z))) (code 𝔸)) (RTm.specTm .emp (result 𝔸)) .emp

/-- The sequential implementation after redirection to the additional variable. -/
noncomputable def aimed (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    RTm (Std.model 𝔸) [.base .loc] (.arr (.base .val)) .reg :=
  .slet (.lam (.app .stoup (.var .z))) (.new (storeLoad (.s .z)))

/-- Return a fresh pointer without storing it. -/
noncomputable def direct (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    RTm (Std.model 𝔸) [] (.arr (.base .val)) .reg :=
  .new (.app .stoup (ptr .z))

/-- Branch on the standard scheduler action, keeping the two bodies independent of its result. -/
noncomputable def branch (r s : RTm (Std.model 𝔸) Γ (.arr (.base .val)) .reg) :
    RTm (Std.model 𝔸) Γ (.arr (.base .val)) .reg :=
  .op Std.SEOp.ch .unit (.case (.var .z) r.wk.wk s.wk.wk)

def forward (r : RTm (Std.model 𝔸) Γ (.arr (.base .val)) .reg) :
    RTm (Std.model 𝔸) Γ (.arr (.base .val)) .reg :=
  .slet (.lam (.app .stoup (.var .z))) r

/-- The two ways of producing a fresh pointer agree in the empty context. -/
noncomputable def program (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    RTm (Std.model 𝔸) [] (.arr (.base .val)) .reg :=
  forward (branch (code 𝔸) (direct 𝔸))

noncomputable def regionTyping (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (m : Mode) (ε : Fx) :
    Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸) :=
  .reg m (.arr (.base Std.SBase.val) .top Fx.one) (program 𝔸) .emp ε

noncomputable def labelTyping (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (m : Mode) (ε : Fx) :
    Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸) :=
  .lab m (.arr (.base Std.SBase.val) .top Fx.one) (.lam (program 𝔸).wk) (.arr .unit .emp ε)

noncomputable def labelEquation (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸) :=
  .eqLab (.arr (.base Std.SBase.val) .top Fx.one)
    (.lam (forward (code 𝔸)).wk) (.lam (RTm.specTm .emp (result 𝔸)).wk) (.arr .unit .emp Fx.none)

end SSA.BaseStructure.Weakening
