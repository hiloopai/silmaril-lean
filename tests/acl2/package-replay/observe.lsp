(include-book "use-spine")

(assert-event
 (and (eq 'silmaril-replay::|copySpine| 'silmaril-recursive::|copySpine|)
      (eq 'silmaril-replay::include-book 'acl2::include-book)
      (equal (getpropc 'silmaril-replay::replay-spine 'unnormalized-body nil (w state))
             '(silmaril-recursive::|copySpine| silmaril-replay::items silmaril-replay::keep))
      (equal (getpropc 'silmaril-recursive::|copySpine| 'formals nil (w state))
             '(silmaril-recursive::xs silmaril-recursive::keep))
      (equal (silmaril-replay::replay-spine '(4 7 . 9) t)
             (silmaril-recursive::|copySpine| '(4 7 . 9) t))
      (equal (silmaril-replay::replay-spine '(4 7 . 9) t) '(4 7))
      (equal (silmaril-replay::replay-spine '(4 7 . 9) nil) nil)))

(value-triple :silmaril-package-replay-passed)
(quit)
