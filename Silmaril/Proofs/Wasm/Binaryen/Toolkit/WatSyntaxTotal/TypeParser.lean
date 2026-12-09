module

public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ValueParser
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Defs

@[expose] public section

/-! # Canonical singleton function type parser inverse -/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

theorem type_inverse {ps rs : List ValType}
    (hp : ∀ t ∈ ps, NumVal t) (hr : ∀ t ∈ rs, NumVal t)
    (hpl : ps.length < 2 ^ 32) (hrl : rs.length < 2 ^ 32) :
    ∃ x, typeSyntax? (numericType ps rs) = some x ∧
      parseType? x = some (numericType ps rs) := by
  obtain ⟨px, hpx, hpxp⟩ := values_inverse hp
  obtain ⟨rx, hrx, hrxp⟩ := values_inverse hr
  let x := L [K "type", L [K "func", L (K "param" :: px), L (K "result" :: rx)]]
  refine ⟨x, ?_, ?_⟩
  · simp [x, typeSyntax?, numericType, hpx, hrx]
    exact ⟨hpl, hrl⟩
  · change parseType? (L [K "type", L [K "func", L (K "param" :: px),
      L (K "result" :: rx)]]) = some (numericType ps rs)
    have htop : toList? (L [K "type", L [K "func", L (K "param" :: px),
        L (K "result" :: rx)]]) =
        some [K "type", L [K "func", L (K "param" :: px), L (K "result" :: rx)]] := by
      change toList? (listOf _) = _
      rw [toList?_listOf]
    have hfunc : toList? (L [K "func", L (K "param" :: px),
        L (K "result" :: rx)]) =
        some [K "func", L (K "param" :: px), L (K "result" :: rx)] := by
      change toList? (listOf _) = _
      rw [toList?_listOf]
    have hparam : toList? (L (K "param" :: px)) = some (K "param" :: px) := by
      change toList? (listOf _) = _
      rw [toList?_listOf]
    have hresult : toList? (L (K "result" :: rx)) = some (K "result" :: rx) := by
      change toList? (listOf _) = _
      rw [toList?_listOf]
    unfold parseType?
    rw [htop]
    change ((toList? (L [K "func", L (K "param" :: px), L (K "result" :: rx)])) >>= fun z =>
      (match z with
      | [.atom (.sym "func"), p, r] =>
          (parseParameters? p) >>= fun ps' =>
            (parseResults? r) >>= fun rs' => some (numericType ps' rs')
      | _ => none)) = some (numericType ps rs)
    rw [hfunc]
    change (parseParameters? (L (K "param" :: px)) >>= fun ps' =>
      (parseResults? (L (K "result" :: rx)) >>= fun rs' =>
        some (numericType ps' rs'))) = some (numericType ps rs)
    unfold parseParameters? parseResults?
    rw [hparam, hresult]
    change (List.mapM parseValue? px >>= fun ps' =>
      List.mapM parseValue? rx >>= fun rs' => some (numericType ps' rs')) =
      some (numericType ps rs)
    rw [hpxp, hrxp]
    rfl

theorem parseType_head {x : Text.SExp} {rt : RecType}
    (h : parseType? x = some rt) :
    ∃ xs, toList? x = some (.atom (.sym "type") :: xs) := by
  unfold parseType? at h
  cases hx : toList? x with
  | none => simp [hx] at h
  | some xs =>
    cases xs with
    | nil => simp [hx] at h
    | cons a rest =>
      cases a with
      | atom a =>
        cases a with
        | sym s =>
          by_cases hs : s = "type"
          · subst hs
            exact ⟨rest, rfl⟩
          · simp [hx, hs] at h
        | str _ => simp [hx] at h
        | id _ => simp [hx] at h
      | nil => simp [hx] at h
      | cons _ _ => simp [hx] at h

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
