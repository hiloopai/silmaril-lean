(in-package "SILMARIL-REPLAY")

(include-book "copy-spine")

(defun replay-spine (items keep)
  (|copySpine| items silmaril-replay::keep))
