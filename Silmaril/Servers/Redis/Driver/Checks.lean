module

import Silmaril.Servers.Redis.Driver.Thms

namespace Silmaril.Servers.Redis.Driver

private theorem scan_eq (decoder : Decoder) (bytes : Bytes) :
    scan decoder bytes =
      if bytes = [] then ([], .drained) else
        match decoder.read bytes with
        | .error reason => ([], .blocked reason bytes)
        | .ok (argv, rest) =>
          let (actions, remainder) := scan decoder rest
          (Action.ofArgv argv :: actions, remainder) := by
  rw [scan.eq_def]
  split
  · rfl
  · cases decoder.read bytes <;> rfl

attribute [local cbv_eval] scan_eq

private def bytes (text : String) : Bytes := text.toUTF8.data.toList
private def key : Bytes := bytes "key"
private def payload : Bytes := [0, 13, 10, 255]
private def setFrame : Bytes :=
  bytes "*3\r\n$3\r\nsEt\r\n$3\r\nkey\r\n$4\r\n" ++ payload ++ bytes "\r\n"
private def getFrame : Bytes := bytes "GET 'key'\n"
private def blank : Bytes := bytes " \t\r\n"
private def unknown : Bytes := bytes "ECHO key\r\n"
private def malformed : Bytes := bytes "GET \"key\n"
private def truncated : Bytes := bytes "*2\r\n$3\r\nGET\r\n$3\r\nke"

example : driveFrame wireDecoder Store.empty 7 (setFrame ++ getFrame) =
    (.ok (.executed ⟨7, .set key payload, .ok⟩, getFrame),
      Store.empty.write key (some (.string payload))) := by cbv

example (store : Store) : driveFrame wireDecoder store 7 (blank ++ getFrame) =
    (.ok (.blank, getFrame), store) := by cbv

example (store : Store) : driveFrame wireDecoder store 7 (unknown ++ getFrame) =
    (.ok (.rejected .unsupportedCommand, getFrame), store) := by cbv

example (store : Store) : driveFrame wireDecoder store 7 (bytes "LPOP key 2\n") =
    (.ok (.rejected (.wrongArity .lpop), []), store) := by cbv

example (store : Store) : driveFrame wireDecoder store 7 truncated =
    (.error (.incomplete, truncated), store) := by cbv

example (store : Store) : driveFrame wireDecoder store 7 (malformed ++ setFrame) =
    (.error (.invalid, malformed ++ setFrame), store) := by cbv

example : drive wireDecoder Store.empty (setFrame ++ blank ++ unknown ++ getFrame ++ truncated) =
    ⟨[.executed ⟨0, .set key payload, .ok⟩, .blank, .rejected .unsupportedCommand,
      .executed ⟨3, .get key, .bulk payload⟩], Store.empty.write key (some (.string payload)),
      .blocked .incomplete truncated⟩ := by cbv

example : drive wireDecoder Store.empty (setFrame ++ malformed ++ bytes "DEL key\n") =
    ⟨[.executed ⟨0, .set key payload, .ok⟩], Store.empty.write key (some (.string payload)),
      .blocked .invalid (malformed ++ bytes "DEL key\n")⟩ := by cbv

example :
    let result := drive wireDecoder Store.empty (bytes "LPUSH key a b\nGET key\nLPOP key\nDEL key\n")
    (result.events, result.store key, result.remainder) =
    ([.executed ⟨0, .lpush key (bytes "a") [bytes "b"], .integer 2⟩,
      .executed ⟨1, .get key, .error .wrongType⟩, .executed ⟨2, .lpop key, .bulk (bytes "b")⟩,
      .executed ⟨3, .del key [], .integer 1⟩], none, .drained) := by cbv

example (store : Store) : drive wireDecoder store [] = ⟨[], store, .drained⟩ := by cbv

end Silmaril.Servers.Redis.Driver
