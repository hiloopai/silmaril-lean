module

import Silmaril.Servers.Redis.Data.Thms

namespace Silmaril.Servers.Redis.Data

private def key : Key := [0, 255]
private def other : Key := []
private def words : Store := Store.empty.setString key [0, 255, 13, 10]
private def lists : Store := Store.empty.write key (some (.list [255] []))

example : step Limits.default Store.empty (.append key []) =
    (.ok (.integer 0), Store.empty.setString key []) := rfl

example : step Limits.default lists (.append key []) = (.error .wrongType, lists) := rfl

example : step Limits.default words (.strlen key) = (.ok (.integer 4), words) := rfl

example : step Limits.default Store.empty (.strlen key) =
    (.ok (.integer 0), Store.empty) := rfl

example : step Limits.default Store.empty (.getrange key 0 (-1)) =
    (.ok (.bulk []), Store.empty) := rfl

example : step Limits.default words (.getrange key (-3) (-2)) =
    (.ok (.bulk [255, 13]), words) := rfl

example : step Limits.default words (.getrange key 0 (-100)) =
    (.ok (.bulk [0]), words) := rfl

example : step Limits.default words (.getrange key (-99) (-100)) =
    (.ok (.bulk []), words) := rfl

example : step Limits.default words (.getrange key 9223372036854775807 9223372036854775807) =
    (.ok (.bulk []), words) := rfl

example : step Limits.default lists (.getrange key 0 (-9223372036854775809)) =
    (.error .invalidInteger, lists) := rfl

example : step Limits.default lists (.setrange key (-1) []) =
    (.error .offsetOutOfRange, lists) := rfl

example : step Limits.default lists (.setrange key 9223372036854775807 []) =
    (.error .wrongType, lists) := rfl

example : step Limits.default lists (.setrange key 9223372036854775807 [1]) =
    (.error .wrongType, lists) := rfl

example : step Limits.default words (.setrange key 9223372036854775808 []) =
    (.error .invalidInteger, words) := rfl

example : step Limits.default words (.setrange key 9223372036854775807 [1]) =
    (.error .stringTooLarge, words) := rfl

example : step Limits.default Store.empty (.setrange key 9223372036854775807 []) =
    (.ok (.integer 0), Store.empty) := rfl

example : step Limits.default words (.setrange key 9223372036854775807 []) =
    (.ok (.integer 4), words) := rfl

example : step Limits.default words (.setrange key 1 [254]) =
    (.ok (.integer 4), words.setString key [0, 254, 13, 10]) := rfl

example : step Limits.default words (.setrange key 5 [255]) =
    (.ok (.integer 6), words.setString key [0, 255, 13, 10, 0, 255]) := rfl

-- A small synthetic limit exercises both sides of the growth guard in the kernel.
private def small : Limits := ⟨5⟩

example : step small words (.append key [255]) =
    (.ok (.integer 5), words.setString key [0, 255, 13, 10, 255]) := rfl

example : step small words (.append key [255, 0]) = (.error .stringTooLarge, words) := rfl

example : step small words (.setrange key 4 [1]) =
    (.ok (.integer 5), words.setString key [0, 255, 13, 10, 1]) := rfl

example : step small words (.setrange key 5 [1]) = (.error .stringTooLarge, words) := rfl

-- A previously stored value can exceed a newly lowered limit.
example : step ⟨2⟩ words (.setrange key 1 [254]) =
    (.ok (.integer 4), words.setString key [0, 254, 13, 10]) := rfl

example : step ⟨2⟩ words (.append key []) = (.error .stringTooLarge, words) := rfl

example : step Limits.default (lists.setString other []) (.mget key [other, [7], key, other]) =
    (.ok (.array [.null, .bulk [], .null, .null, .bulk []]), lists.setString other []) := rfl

example :
    let (reply, next) := step Limits.default lists (.mset key [7] [(other, [8]), (key, [])])
    (reply, next key, next other) = (.ok .ok, some (.string []), some (.string [8])) := rfl

example :
    let (reply, next) := step Limits.default lists (.lpop key)
    (reply, next key) = (.ok (.bulk [255]), none) := rfl

example :
    let (reply, next) := step Limits.default lists (.del key [key, other])
    (reply, next key, next other) = (.ok (.integer 1), none, none) := rfl

end Silmaril.Servers.Redis.Data
