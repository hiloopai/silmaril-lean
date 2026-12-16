module

public import Silmaril.SSA.SSAClosurePaths.Graph.Defs

/-! # Execute ordinary SSA by global register and block names, without a nesting tree -/

@[expose] public section

namespace SSA.Closure.Paths.Registers

open SSA.Ord

variable {M : Schema} (I : Runtime M) {Γ L : Ctx M.sig} (Q : Iface M.sig Γ L)

/-- All bindings of the latest completed visit to each numbered block. -/
abbrev Frame (n : Q.Node) := I.ctx (ext (ent n ++ Q.use n) (Q.bnd n))

structure File where
  input : I.ctx Γ
  last : (n : Q.Node) → Option (Frame I Q n)

def Arg : Q.Node → Type
  | none => Unit
  | some b => I.val b.1

structure PC where
  node : Q.Node
  arg : Arg I Q node
  file : File I Q

def start (γ : I.ctx Γ) : PC I Q := ⟨none, (), γ, fun _ => none⟩

variable {I Q} {Δ J : Ctx M.sig}

noncomputable def File.write (s : File I Q) (n : Q.Node) (δ : Frame I Q n) : File I Q :=
  letI := Classical.decEq Q.Node
  ⟨s.input, Function.update s.last n (some δ)⟩

def File.read (s : File I Q) {A : M.sig.Ty} : Q.VarName A → Option (I.val A)
  | .inp x => some (I.model.var x s.input)
  | .param x =>
    let n : Q.Node := some ⟨A, x⟩
    (s.last n).map (fun δ => I.model.var (Var.extL (Δ := Q.bnd n) (Var.z (Γ := Q.use n) (A := A))) δ)
  | .bnd n x => (s.last n).map (fun δ => I.model.var (Var.extR (Γ := ent n ++ Q.use n) x) δ)

def File.load (s : File I Q) : (Δ : Ctx M.sig) →
    (∀ ⦃A⦄, Var Δ A → Q.VarName A) → Option (I.ctx Δ)
  | [], _ => some ()
  | _ :: Δ, μ => do
    let δ ← s.load Δ (fun _ x => μ (.s x))
    let v ← s.read (μ .z)
    return (δ, v)

def push : (n : Q.Node) → Arg I Q n → I.ctx Δ → I.ctx (ent n ++ Δ)
  | none, _, δ => δ
  | some _, a, δ => (δ, a)

/-- Enter the selected global block with its payload or return to the selected exit. -/
def transfer (s : File I Q) (ν : ∀ ⦃A⦄, Var J A → Q.LabName A) :
    Target I J → Option (Target I L) ⊕ PC I Q
  | .mk i v => match ν i with
    | .blk j => .inr ⟨some ⟨_, j⟩, v, s⟩
    | .exit j => .inl (some (.mk j v))

variable (I)

/-- An uninitialized read faults immediately (left result 'none').
On well-scoped graphs this outcome is unreachable from entry. -/
noncomputable def machine (G : Prog Q) : Machine I (PC I Q) (Option (Target I L))
  | ⟨n, a, s⟩ => match s.load (Q.use n) (Q.useName n) with
    | none => .done (.inl none)
    | some δ => (Graph.locals I (G.blk n) (push n a δ)).bind fun γ =>
        .done (transfer (s.write n γ) (Q.jmpName n) (Graph.target I (G.blk n).tmr γ))

variable {I}

/-- Include successful observations into the machine with a fault outcome. -/
def success {Z : Type} : Head I Z → Head I (Option Z)
  | .invalid => .invalid
  | .ret z => .ret (some z)
  | .jump => .jump
  | .ask q => .ask q

end SSA.Closure.Paths.Registers
