;;; Read the submitted b* events and their translated bodies after including std/util/bstar.
(in-package "ACL2")

(defun export-bstar (source output)
  (let* ((state *the-live-state*)
         (world (w state)))
    (multiple-value-bind (expansions pre post live)
        (c1-certificate-evidence source state)
      (declare (ignore expansions))
      (dolist (entry (append pre post live))
        (let* ((book (if (eq (car entry) 'local) (cadr entry) entry))
               (annotations (fourth book)))
          (dolist (key '(:skipped-proofsp :axiomsp :ttags))
            (when (cdr (assoc key annotations))
              (error "Unexpected ~s annotation in ~s" key (car book)))))))
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list
        (loop for fn in '(silmaril-bstar-bind silmaril-bstar-when silmaril-bstar-shadow)
              for body = (getpropc fn 'unnormalized-body nil world)
              collect (progn
                        (unless (and body (function-symbolp fn world) (logicp fn world))
                          (error "Missing logical definition for ~s" fn))
                        ;; The submitted event and ACL2's own translated body, unchanged.
                        (list fn (arity fn world) (formals fn world) (get-event fn world) body)))
        (f-get-global 'bstar-samples state))
       out)
      (terpri out))))
