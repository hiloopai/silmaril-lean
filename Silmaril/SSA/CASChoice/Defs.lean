module

public import Silmaril.SSA.CASWinners.Flip.Thms
public import Silmaril.SSA.KrishnaswamiStageSound.RA.Atomic.StageInst.Part1.Thms

/-! Neel Krishnaswami's *ssa-v2*, `notes/concurrent/ra/cas.md` §6.
The frozen pure signature has numerals and pointers. The optional
test below changes no action, scheduler or protocol. -/

@[expose] public section
namespace SSA.CASChoice

open Nom RAV
open scoped ProdAlg
open RAV.Atomic (StW)
open RAV.Atomic.Counting (IFam IFml)
open Designated.Ref (CTm FmlIn)
open _root_.SSA.Std (SPOp SBase SEOpD16)
variable {A : Type} [DecidableEq A] [Infinite A]

abbrev Bit := PUnit.{1} ⊕ PUnit.{1}

/-- Left for true, right for false. -/
def isOne : Val A → Bit
  | .num n => if n = 1 then .inl .unit else .inr .unit
  | .name _ => .inr .unit

/-- Vary only the pure operations and their interpretation. -/
structure Pure (A : Type) [DecidableEq A] where
  op : Type
  src : op → Atomic.sig.Ty
  trg : op → Atomic.sig.Ty
  eval : (p : op) → Ref.TyDen (Std.base A) (src p) → Ref.TyDen (Std.base A) (trg p)
  equiv : ∀ p (π : FinPerm A) x, eval p (π • x) = π • eval p x

abbrev Pure.sig (P : Pure A) : Sig :=
  { Atomic.sig with POp := P.op, psrc := P.src, ptrg := P.trg }

abbrev Pure.des (P : Pure A) : P.sig.BaseDes := ⟨⟨.inl .flip, rfl, rfl⟩, .loc⟩
abbrev Pure.names (P : Pure A) : P.sig.ThrDes := ⟨.tid, .lck⟩

noncomputable abbrev Pure.interp (P : Pure A) : Designated.Ref.Interpretation A P.des (StW A (IFam A)) where
  base := Std.base A
  pop := P.eval
  pop_smul := P.equiv
  ofName := id
  ofName_smul := fun _ _ => rfl
  Observable := (Designated.RAV.Atomic.interp A (IFam A)).Observable

noncomputable abbrev Pure.threads (P : Pure A) : Designated.Ref.ThrModel P.interp P.names where
  Fml := IFml A
  sem := (Designated.RAV.Atomic.iThr A).sem
  sem_smul := (Designated.RAV.Atomic.iThr A).sem_smul
  lvl := fun _ => 0
  lvl_smul := fun _ _ => rfl
  tidN := ⟨id, id, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  lckN := ⟨id, id, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

abbrev standard (A : Type) [DecidableEq A] [Infinite A] : Pure A :=
  ⟨SPOp, Atomic.sig.psrc, Atomic.sig.ptrg, Std.popD16, Std.pop_smulD16⟩

abbrev tested (A : Type) [DecidableEq A] [Infinite A] : Pure A where
  op := Option SPOp
  src := fun p => match p with | some f => Atomic.sig.psrc f | none => .base .val
  trg := fun p => match p with | some f => Atomic.sig.ptrg f | none => .sum .unit .unit
  eval := fun p => match p with | some f => Std.popD16 f | none => isOne
  equiv := by
    rintro (_ | f) π x
    · cases x <;> simp [isOne]
    · exact Std.pop_smulD16 f π x

variable (P : Pure A)
abbrev Literal := ∀ {Γ : Ctx P.sig}, ℕ → Tm P.sig .pure Γ (.base .val)

def standardNum : Literal (standard A) := fun {_} n => .pop (SPOp.num n) .unit
def testedNum : Literal (tested A) := fun {_} n => Tm.pop (S := (tested A).sig) (some (SPOp.num n)) .unit

noncomputable section

-- The counter protocol deposits nothing on numbers. Both children
-- receive and return half a token for the fresh atomic location.
def share₁ : FmlIn P.threads [.base .loc] :=
  ⟨fun γ => .tok (1/2) γ.2 .counter, fun _ _ => rfl, 0, fun _ => rfl⟩

def share₂ : FmlIn P.threads [.base .tid, .base .loc] :=
  ⟨fun γ => .tok (1/2) γ.1.2 .counter, fun _ _ => rfl, 0, fun _ => rfl⟩

/-- At the return site the most recent bindings are the result of free
and the value read by unshare, followed by both thread ids and the cell. -/
abbrev Locals : Ctx P.sig := [.unit, .base .val, .base .tid, .base .tid, .base .loc]

def contend {τ : P.sig.Ty} (num : Literal P) (ret : Tm P.sig .pure (Locals P) τ) :
    CTm P.threads [] .nil (.arr τ) .reg :=
  .op (.inr .allocAt) (num 0) <|
  .fork (share₁ P) (share₁ P)
    (.op (.inr .cas) (.pair (.var .z) (.pair (num 0) (num 1))) (.app .stoup .unit)) <|
  .fork (share₂ P) (share₂ P)
    (.op (.inr .cas) (.pair (.var (.s .z)) (.pair (num 0) (num 2))) (.app .stoup .unit)) <|
  .join (.var (.s .z)) <| .join (.var .z) <|
  .op (.inr .unshare) (.var (.s (.s .z))) <|
  .op (.inl .free) (.var (.s (.s (.s .z)))) (.app .stoup ret)

/-- The program up through clean return in the unmodified signature. -/
def number : CTm (Designated.RAV.Atomic.iThr A) [] .nil (.arr (.base SBase.val)) .reg :=
  contend (standard A) standardNum (.var (.s .z))

/-- The literal Boolean observation from §6, inside the source syntax. -/
def flipCas : CTm (tested A).threads [] .nil (.arr (.sum .unit .unit)) .reg :=
  contend (tested A) testedNum (Tm.pop (S := (tested A).sig) none (.var (.s .z)))

def primitive : CTm P.threads [] .nil (.arr (.sum .unit .unit)) .reg :=
  .op (.inl .flip) .unit (.app .stoup (.var .z))

/-- Numeric presentation in the frozen signature, using the actual flip. -/
def pick : CTm (Designated.RAV.Atomic.iThr A) [] .nil (.arr (.base SBase.val)) .reg :=
  .op (.inl .flip) .unit (.case (.var .z)
    (.app .stoup (standardNum (A := A) 1)) (.app .stoup (standardNum (A := A) 2)))

end
end SSA.CASChoice
