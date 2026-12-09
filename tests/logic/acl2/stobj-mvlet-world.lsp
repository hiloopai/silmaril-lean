;;; Read the stobj signatures, guards and bodies of the stobj MV-LET samples, and the outcomes of
;;; the rejected events.
(in-package "ACL2")

(defun export-stobj-mvlet (source output)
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
        ;; Name, formals, stobjs-in, stobjs-out, guard, translated body and symbol class.
        (loop for fn in '(toy-scalar update-toy-scalar sil-toyp sil-toy-peek-bump sil-toy-peek-restore)
              for body = (getpropc fn 'unnormalized-body nil world)
              collect (progn
                        (unless (and body (function-symbolp fn world) (logicp fn world))
                          (error "Missing logical definition for ~s" fn))
                        (list fn (formals fn world) (getpropc fn 'stobjs-in nil world)
                              (getpropc fn 'stobjs-out nil world) (guard fn nil world) body
                              (getpropc fn 'symbol-class nil world))))
        (list
         ;; The submitted misuse events and whether ACL2 defined each one.
         (f-get-global 'stobj-mvlet-attempts state)
         (f-get-global 'stobj-mvlet-admitted state)
         ;; Guards of the other callees.
         (loop for fn in (quote (binary-+ integerp mv-nth))
               collect (list fn (formals fn world) (guard fn nil world)))))
       out)
      (terpri out))))
