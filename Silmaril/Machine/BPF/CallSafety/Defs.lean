module

public import Silmaril.Machine.BPF.Safety.Defs

/-! # External calls and bounded reads in the Extended VM -/

@[expose] public section
namespace Silmaril.Machine.BPF.CallSafety
open Extended ISA ISA.Extended
variable {H K σ : Type}

/-- A readable span outside all reserved stack slots. Its contents are unconstrained. -/
structure Region (m : Memory) (v : Word) (n : Nat) : Prop where
  nonnull : v ≠ 0
  aligned : v.toNat % 8 = 0
  bound : v.toNat + n ≤ 2^64
  separate : v.toNat + n ≤ frameBase 0 ∨ frameBase 0 + maxFrames * frameSize ≤ v.toNat
  readable : ∀ i < n, ∃ b, (m (v.toNat + i)).byte? = some b

inductive Kind where
  | word
  | exact (v : Word)
  | region (n : Nat)
  | nullable (n : Nat)
  deriving DecidableEq

def Kind.holds (m : Memory) (v : Word) : Kind → Prop
  | .word => True
  | .exact x => v = x
  | .region n => Region m v n
  | .nullable n => v = 0 ∨ Region m v n

structure Signature where
  /-- Zero-based argument indices. Unlisted arguments may be unreadable. -/
  args : List (Fin 5 × Kind)
  result : Kind

structure Policy (H K : Type) where
  context : Kind := .word
  resolve : Sum H K → Option Signature

def Signature.accepts (sig : Signature) (req : Request H K σ) : Prop :=
  ∀ arg ∈ sig.args, ∃ v, req.args arg.1 = some v ∧ arg.2.holds req.world.memory v

def Permitted (policy : Policy H K) (req : Request H K σ) : Prop :=
  ∃ sig, policy.resolve req.target = some sig ∧ sig.accepts req

def inStack (i : Nat) : Bool := decide (frameBase 0 ≤ i ∧ i < frameBase 0 + frameSize)

/-- Only frame zero must survive a returning call. No previous region need survive. -/
def Signature.allows (sig : Signature) (req : Request H K σ) : Reply σ → Prop
  | .returned v w => sig.result.holds w.memory v ∧
      ∀ i, inStack i → w.memory i = req.world.memory i
  | .terminate .. => True
  | .fail e => e = .rejected .external

/-- A local obligation on effects of permitted requests, independent of program and checker. -/
def Contract (policy : Policy H K) (env : Environment H K σ) : Prop :=
  ∀ req reply sig, env req reply → policy.resolve req.target = some sig →
    sig.accepts req → sig.allows req reply

/-- A fault must be attributable to an explicit permitted external rejection. -/
def ExternalFailure (policy : Policy H K) (cfg : Config) (p : Program H K) (env : Environment H K σ)
    (e : Fault) (t : State σ) : Prop :=
  e = .rejected .external ∧
    ∃ req, dispatch cfg p t = .call req ∧ Permitted policy req ∧ env req (.fail e)

def system (policy : Policy H K) (cfg : Config) (p : Program H K)
    (env : Environment H K σ) : Verifier.System (State σ) where
  initial s := ∃ w ctx, policy.context.holds w.memory ctx ∧ s = initial w ctx
  step s t := Step cfg p env s (.next t)
  good s := (∀ req, dispatch cfg p s = .call req → Permitted policy req) ∧
    ∀ e t, Step cfg p env s (.stop (.fault e) t) → ExternalFailure policy cfg p env e t

structure Facts where
  base : Safety.Facts
  tags : List (Reg × Kind) := []
  deriving DecidableEq

def entry (policy : Policy H K) : Facts := ⟨Safety.entry, [(1, policy.context)]⟩

structure Covers (a : Facts) (s : State σ) : Prop where
  base : Safety.Covers a.base s
  tagged : ∀ r k, (r, k) ∈ a.tags → ∀ v, s.regs.get r = .ok v → k.holds s.world.memory v

def Facts.kind (a : Facts) (r : Reg) : Kind :=
  ((a.tags.find? fun t => t.1 == r).map Prod.snd).getD .word

def Facts.retag (a : Facts) (r : Reg) (k : Kind) : List (Reg × Kind) :=
  (r, k) :: a.tags.filter fun t => t.1 != r

def Facts.write (a : Facts) (dst : Reg) (k : Kind) (slots : Int := 1) : Facts :=
  ⟨a.base.write dst slots, a.retag dst k⟩

def Facts.sourceKind (a : Facts) : Source → Kind
  | .reg r => a.kind r
  | .imm x => .exact (x.signExtend 64)

def argReg (i : Fin 5) : Reg := .ofNat 4 (1 + i.val)

def Facts.call (a : Facts) (policy : Policy H K) (target : Sum H K) : Option (List Facts) := do
  let sig ← policy.resolve target
  guard (sig.args.all fun arg =>
    let r := argReg arg.1
    decide (r ∈ a.base.ready ∧ (arg.2 = .word ∨ arg.2 = a.kind r)))
  -- The packet ABI has the same register clobbers. Drop even callee-saved borrows.
  let base := { a.base.packet with written := a.base.written.filter inStack }
  return [⟨base, [(0, sig.result)]⟩]

def within (size : Size) (off : Off) (n : Nat) : Bool :=
  let i := (off.signExtend 64).toNat
  decide (0 ≤ off.toInt ∧ i + bytes size ≤ n ∧ i % bytes size = 0)

def Facts.load (a : Facts) (size : Size) (dst src : Reg) (off : Off) : Option (List Facts) :=
  match a.kind src with
  | .region n =>
    if dst.toNat < 10 ∧ src ∈ a.base.ready ∧ within size off n
    then some [a.write dst .word] else none
  | _ => none

def Facts.branch (a : Facts) (r : Reg) (n : Nat) (isNull : Bool) (delta : Int) : Facts :=
  ⟨a.base.advance delta, a.retag r (if isNull then .exact 0 else .region n)⟩

/-- Specialize only instructions that introduce, copy, refine or consume a tag. -/
def specialize (a : Facts) : Core → Option (List Facts)
  | .alu .w64 .mov dst src =>
    if dst.toNat < 10 ∧ a.base.source src then some [a.write dst (a.sourceKind src)] else none
  | .wide dst (.literal v) =>
    if dst.toNat < 10 then some [a.write dst (.exact v) 2] else none
  | .jump .w64 op r (.imm v) off =>
    match a.kind r with
    | .nullable n =>
      if r ∈ a.base.ready ∧ v = 0 ∧ (op = .eq ∨ op = .ne) then
        some [a.branch r n (op == .eq) (1 + off.toInt), a.branch r n (op == .ne) 1]
      else none
    | _ => none
  | .load size dst src off => a.load size dst src off
  | .loadSigned size dst src off => a.load (small size) dst src off
  | _ => none

/-- Preserve facts about untouched registers across scalar operations, jumps and
stack accesses. Packet instructions conservatively invalidate all tags. -/
def retains (i : Core) (r : Reg) : Bool :=
  match i with
  | .alu _ _ dst _ | .neg _ dst | .swap _ _ dst | .movsx _ _ dst _
  | .load _ dst _ _ | .loadSigned _ dst _ _ => r != dst
  | .ja .. | .ja32 .. | .jump .. | .store .. => true
  | _ => false

def Facts.inheritTags (a : Facts) (i : Core) (b : Safety.Facts) : Facts :=
  ⟨b, a.tags.filter fun t => retains i t.1⟩

/-- All remaining instruction checks belong to the base analyzer. -/
def transfer (policy : Policy H K) (p : Program H K) : Verifier.Transfer Facts := fun a =>
  match fetch p a.base.pc with
  | some (.helper h) => a.call policy (.inl h)
  | some (.kfunc k) => a.call policy (.inr k)
  | some (.core i) =>
    match specialize a i with
    | some bs => some bs
    | none => (Safety.analyze a.base i).map (List.map (a.inheritTags i))
  | none => none

def check (policy : Policy H K) (fuel : Nat) : Verifier.Checker (Program H K) :=
  fun p => Verifier.verify (entry policy) (transfer policy p) fuel

def checkBytes (policy : Policy Imm KfuncId) (order : Endian) (profile : Profile)
    (features : Features) (fuel : Nat) : Verifier.Checker (List Byte) :=
  Verifier.translated (fromBytes order profile features) (check policy fuel)

end Silmaril.Machine.BPF.CallSafety
