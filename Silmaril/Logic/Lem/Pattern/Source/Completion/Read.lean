module

public import Silmaril.Logic.Lem.Pattern.Source.Completion.Thms

/-! # Recover optionally completed rows from the exact issued term -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Source.Completion
open Core Linker Reconstruction.Expression
open Pattern.Expression (Rows packed)

variable {w : Elaboration.World} {P : Profile} {host : Elaboration.Rules} {obs : @Observations w.types}
  {ps : List String} (R : @Resolver w.types obs _ w.runtime ps.length)
  (L : @Includes w.types _ _ w.runtime (@Lists.model w.types))
  (go : Pattern.Expression.Lower w.frag ps.length)
  {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {r : Ty ps.length}

def finish? {q : Site ps} {n : Nat} {qs : Fin n → Site ps} (u : q.Code w.frag)
    (tag : Form R q qs) (bs : ∀ i, (qs i).Code w.frag) (ok : Allowed P host q.node) :
    Option (Read.Proposal w (code (R := R) L) (ready P host) q u) :=
  (Read.same? w (code L tag bs) u).map fun eq => ⟨n, qs, tag, bs, eq.down, ok⟩

def parameters? {k} (ts : Ctx ps.length (k+1)) (b : Ty ps.length) (xs : Rows)
    (h : Parameters e (k+1) xs) (ok : Allowed P host e) (u : Term w.frag Γ r) :
    Option (Read.Proposal w (code (R := R) L) (ready P host) ⟨ls, Γ, e, r⟩ u) := do
  let _ := w.types
  let _ := obs
  if eq : Ty.arrows ts b = r then
    let ⟨l, s⟩ := locals ls Γ
    let some A := arms? R l (packed ts) xs | none
    let some bs := A.candidates? go b | none
    let tag : Form R ⟨ls, Γ, e, r⟩ (A.sites b) := eq ▸ Form.function s ts h A
    Completion.finish? R L u tag bs ok
  else none

/-- Retain the original scrutinee and each typed RHS. The common reader
must reconstruct them before it accepts the parent. -/
def propose (grant : Permit P host) : Read.Proposer w (code (R := R) L) (ready P host)
  | ⟨ls, Γ, .cases (some src) xs, b⟩, t => do
    let _ := w.types
    let _ := obs
    let some ⟨ok⟩ := grant (.cases (some src) xs) | none
    let ⟨l, s⟩ := locals ls Γ
    let some ⟨a, u⟩ := (go l src none).toOption | none
    let some A := arms? R l a xs | none
    let some bs := A.candidates? go b | none
    Completion.finish? R L t (.input s (.cases src xs) A) (Fin.cases ((scope l).property.outward u) bs) ok
  | ⟨_, _, .cases none xs, .arr a b⟩, t => do
    let some ⟨ok⟩ := grant (.cases none xs) | none
    Completion.parameters? R L go (fun _ : Fin 1 => a) b xs (.cases xs) ok t
  | ⟨_, _, .lambda (p :: qs) rhs, a⟩, t => do
    let some ⟨ok⟩ := grant (.lambda (p :: qs) rhs) | none
    let .ok (ts, some b) := Pattern.Expression.domains R (p :: qs) (some a) | none
    Completion.parameters? R L go ts b _ (.lambda p qs rhs) ok t
  | _, _ => none

end Silmaril.Logic.Lem.Pattern.Source.Completion
