module

public import Silmaril.SSA.SimpleProfiles.Nominal.Views

/-! # Erase all typed binders into Neel Krishnaswami's scalar λ_iter -/

@[expose] public section

namespace Silmaril.SSA.SimpleProfiles.Nominal

open SQLite.CallsABI.Nominal (View eraseType)
open SQLite.CallsABI (argTy retTy)

variable {s : Schema} {k : Kind}

theorem Pure.src_bits (op : Pure s) : eraseType op.src = op.bits.src := by cases op <;> rfl
theorem Pure.trg_bits (op : Pure s) : eraseType op.trg = op.bits.trg := by cases op <;> rfl

theorem Op.src_bits (op : Op s k) : eraseType op.src = argTy op.bits.params := by
  cases op <;> try rfl
  case invoke site => exact SQLite.CallsABI.Nominal.erase_src _ site.wf

theorem Op.trg_bits (op : Op s k) : eraseType op.trg = retTy op.bits.result := by
  cases op <;> try rfl
  case invoke site => exact SQLite.CallsABI.Nominal.erase_trg _ site.wf

def lowerVar (v : View) {Γ : _root_.SSA.Ctx (s.signature k v)} {a : (s.signature k v).Ty} :
    _root_.SSA.Var (S := s.signature k v) Γ a →
      _root_.SSA.Var (S := (s.opaque k).ssa) (Γ.map eraseType) (eraseType a)
  | .z => .z
  | .s x => .s (lowerVar v x)

/-- Transport between propositionally equal result types. -/
def asResult {ε : _root_.SSA.Eff} {d : Dialect} {Γ : List Code} {a b : Code}
    (e : a = b) (x : _root_.SSA.Tm d.ssa ε Γ a) : _root_.SSA.Tm d.ssa ε Γ b :=
  e ▸ x

/-- Change base types throughout the syntax, preserving de Bruijn
indices and keeping *the same* effectful symbol at each request. -/
def lower (v : View) {ε : _root_.SSA.Eff}
    {Γ : _root_.SSA.Ctx (s.signature k v)} {a : (s.signature k v).Ty} :
    _root_.SSA.Tm (s.signature k v) ε Γ a →
      _root_.SSA.Tm (s.opaque k).ssa ε (Γ.map eraseType) (eraseType a)
  | .var x => .var (lowerVar v x)
  | .unit => .unit
  | .pop op x =>
    let p : Pure s := op
    let arg := asResult ((erase_viewType v p.src).trans p.src_bits) (lower v x)
    asResult ((erase_viewType v p.trg).trans p.trg_bits).symm
      (.pop (S := (s.opaque k).ssa) p.bits arg)
  | .eop op x =>
    let p : Op s k := op
    let arg := asResult ((erase_viewType v p.src).trans p.src_bits) (lower v x)
    asResult ((erase_viewType v p.trg).trans p.trg_bits).symm
      (.eop (S := (s.opaque k).ssa) p arg)
  | .let_ x y => .let_ (lower v x) (lower v y)
  | .pair x y => .pair (lower v x) (lower v y)
  | .letpair x y => .letpair (lower v x) (lower v y)
  | .inl x => .inl (lower v x)
  | .inr x => .inr (lower v x)
  | .case x l r => .case (lower v x) (lower v l) (lower v r)
  | .abort x => .abort (lower v x)
  | .iter x y => .iter (lower v x) (lower v y)

private theorem asResult_acyclic {ε : _root_.SSA.Eff} {d : Dialect} {Γ : List Code}
    {a b : Code} (e : a = b) (x : _root_.SSA.Tm d.ssa ε Γ a) :
    acyclic (asResult e x) = acyclic x := by cases e; rfl

theorem lower_acyclic (v : View) {ε : _root_.SSA.Eff} {Γ : _root_.SSA.Ctx (s.signature k v)} {a : (s.signature k v).Ty}
    (t : _root_.SSA.Tm (s.signature k v) ε Γ a) : acyclic (lower v t) = acyclic t := by
  induction t <;> simp only [lower, acyclic, *]
  all_goals try erw [asResult_acyclic, acyclic, asResult_acyclic]
  all_goals first | assumption | congr 1 <;> assumption

abbrev eraseTerm {ε : _root_.SSA.Eff} {Γ : List (TypeCode s)} {a : TypeCode s}
    (t : _root_.SSA.Tm (s.typed k) ε Γ a) :=
  lower (s := s) (k := k) .typed t

/-- Lower via the void-pointer SSA form, at the original storage endpoints. -/
def viaVoid {ε : _root_.SSA.Eff} {Γ : List (TypeCode s)} {a : TypeCode s}
    (t : _root_.SSA.Tm (s.typed k) ε Γ a) :
    _root_.SSA.Tm (s.opaque k).ssa ε (Γ.map eraseType) (eraseType a) :=
  cast (congr (congrArg (_root_.SSA.Tm (s.opaque k).ssa ε) (erase_voidContext Γ))
    (erase_voidType a)) (lower .voidPtr (voidTerm t))

theorem erase_acyclic {ε : _root_.SSA.Eff} {Γ : List (TypeCode s)} {a : TypeCode s}
    (t : _root_.SSA.Tm (s.typed k) ε Γ a) : acyclic (eraseTerm t) = acyclic t :=
  lower_acyclic (s := s) (k := k) .typed t

/-- The entry is a single parameter tuple, as in CallsABI.Nominal.Body.Term. -/
structure Program (s : Schema) (k : Kind) (ε : _root_.SSA.Eff) where
  checked : s.WF
  term : _root_.SSA.Tm (s.typed k) ε
    [s.spec.self.sig.src checked.1.2.2.2.1] (s.spec.self.sig.trg checked.1.2.2.2.1)
  finite : acyclic term

variable {ε : _root_.SSA.Eff}

def packArgs : (ts : List SQLite.CallsABI.Ty) →
    SQLite.CallsABI.Vals ts → SQLite.CallsABI.Value (argTy ts)
  | [], _ => ()
  | _ :: ts, (v, tail) => (v, packArgs ts tail)

/-- Erase the pointees of SSA operands. Keep the body-indexed primitive
symbols, which carry the metadata needed to execute a request. -/
def Program.tree (p : Program s k ε) (args : s.spec.self.sig.erase.Args) :
    Tree (s.opaque k) s.spec.self.sig.erase.Ret :=
  let wf := p.checked.1.2.2.2.1
  let input := Eq.mpr (congrArg SQLite.CallsABI.Value
    (SQLite.CallsABI.Nominal.erase_src s.spec.self.sig wf))
    (packArgs _ args)
  (denote (eraseTerm p.term) ((erase_acyclic p.term).mpr p.finite) (input, ())).bind
    fun r =>
      let result := Eq.mp (congrArg SQLite.CallsABI.Value
        (SQLite.CallsABI.Nominal.erase_trg s.spec.self.sig wf)) r
      .done (unpackRet _ result)

def Kind.plain (s : Schema) : Kind → Dialect
  | .pure => scalar
  | .mem => memory
  | .calls => wrappers s.spec.eraseEnv

/-- Comparison with the scalar profiles. Dropping checks is only a
one-way simulation on successful runs. -/
def Op.forget : {k : Kind} → (op : Op s k) → op.bits.Args → Tree (k.plain s) op.bits.Ret
  | _, .read c, (p, ()) => readField c.value.val.erase p c.off
  | _, .write c, (p, v, ()) => writeField c.value.val.erase p c.off v
  | _, .first _f, args => .done args.1
  | _, .invoke site, args => SimpleProfiles.invoke site.erase args

def forget {α : Type} (p : Tree (s.opaque k) α) : Tree (k.plain s) α :=
  p.expand (fun op args => Op.forget op args)

end Silmaril.SSA.SimpleProfiles.Nominal
