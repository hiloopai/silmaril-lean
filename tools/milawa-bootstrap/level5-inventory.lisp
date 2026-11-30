;; Inspect the compact proof graph with the pinned kernel's reader.
(defconstant image-extension "sbcl")

(defun load-reader (path)
  (let ((*package* (find-package "CL-USER")) (*read-eval* nil))
    (with-open-file (file path)
      (loop for form = (read file nil :eof)
            when (eq form :eof) do (error "Missing base image-save form")
            until (equal form '(save-and-exit "base"))
              do (eval form)))))

(load-reader (second sb-ext:*posix-argv*))

(defun inspect-appeals (roots)
  (let ((seen (make-hash-table :test 'eq))
        (counts (make-hash-table :test 'eq))
        (first-use (make-hash-table :test 'eq))
        (pending (reverse roots))
        (index 0))
    (loop while pending
          for appeal = (pop pending)
          unless (gethash appeal seen)
            do (setf (gethash appeal seen) t)
               (incf index)
               (let ((method (milawa::logic.method appeal)))
                 (unless (gethash method first-use)
                   (setf (gethash method first-use) index))
                 (incf (gethash method counts 0)))
               (dolist (child (reverse (milawa::logic.subproofs appeal)))
                 (push child pending)))
    (values counts first-use index)))

(defun inventory (input)
  (let ((*package* milawa-package) (*read-eval* nil)
        (methods '(milawa::clause.limsplit-cutoff-bldr-nice
                   milawa::rw.compile-crewrite-rule-trace-lem1
                   milawa::rw.compile-crewrite-rule-trace-lem2
                   milawa::clause.prove-arbitrary-formula-from-its-clause)))
    (with-open-file (events input)
      (loop for event = (read events nil nil)
            for number from 6824
            while event
            for kind = (first event)
            unless (eq kind 'milawa::switch)
              do (let* ((is-verify (eq kind 'milawa::verify))
                        (path (if is-verify (fourth event) (seventh event)))
                        (proof (first (milawa-read-file path)))
                        (roots (if is-verify (list proof) proof)))
                   (when (eq (second event) 'milawa::install-new-proofp-level5.proofp)
                     (unless (and (equal (third event) (milawa::logic.conclusion proof))
                                  (equal (third event) (milawa::logic.fidelity-claim 'milawa::level5.proofp)))
                       (error "Fidelity differs from the kernel claim or appeal conclusion")))
                   (multiple-value-bind (counts first-use total) (inspect-appeals roots)
                     (format t "APPEALS~C~D~C~D~C~A~%" #\Tab number #\Tab total #\Tab path)
                     (dolist (method methods)
                       (when (gethash method counts)
                         (format t "METHOD~C~D~C~A~C~D~C~D~C~A~%"
                                 #\Tab number #\Tab method #\Tab (gethash method counts)
                                 #\Tab (gethash method first-use) #\Tab path)))))))))

(inventory (third sb-ext:*posix-argv*))
