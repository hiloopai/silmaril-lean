;; Produce candidate Level 5 graphs before SIMPLE-SPLIT becomes a high builder.
(in-package "MILAWA")
(include-book "../../levels/level7")
(include-book "../../interface/compact-write-file")
:q
(in-package "CL-USER")
(sb-ext:disable-debugger)
(load "../../interface/read-file-raw.lsp")

;; The upstream diagnostics count expanded cons trees several times per
;; recipe. Evaluate the same recurrence on immutable shared conses, with a
;; fresh cache per recipe. This cache is confined to source generation.
(defun split-recipe (lift lift-limit split-limit clause premises)
  (let ((original (symbol-function 'milawa::unbounded-rank))
        (counts (make-hash-table :test 'eq)))
    (labels ((rank-conses (tree)
               (if (consp tree)
                   (or (gethash tree counts)
                       (setf (gethash tree counts)
                             (+ 1 (rank-conses (car tree)) (rank-conses (cdr tree)))))
                 0)))
      (unwind-protect
          (progn
            (setf (symbol-function 'milawa::unbounded-rank) #'rank-conses)
            (milawa::clause.split-bldr lift lift-limit split-limit clause premises))
        (setf (symbol-function 'milawa::unbounded-rank) original)))))

(defun write-split-recipes (roots directory)
  (let ((seen (make-hash-table :test 'eq)) (count 0))
    (labels ((visit (appeal)
               (unless (gethash appeal seen)
                 (setf (gethash appeal seen) t)
                 (mapc #'visit (milawa::logic.subproofs appeal))
                 (when (eq 'milawa::clause.split-bldr (milawa::logic.method appeal))
                   (destructuring-bind (lift lift-limit split-limit clause) (milawa::logic.extras appeal)
                     (let* ((claims (mapcar #'milawa::logic.conclusion (milawa::logic.subproofs appeal)))
                            (premises (loop for claim in claims for slot from 0
                                            collect (milawa::logic.appeal 'milawa::silmaril.premise
                                                      claim nil slot)))
                            (result (split-recipe lift lift-limit split-limit clause premises)))
                       (unless (and (equal (milawa::logic.conclusion result) (milawa::logic.conclusion appeal))
                                    (equal claims (milawa::clause.clause-list-formulas
                                                    (cdr (milawa::clause.split lift lift-limit split-limit clause)))))
                         (error "Split recipe changed its conclusion or ordered residuals"))
                       (milawa::compact-write-file (list result)
                         (merge-pathnames (format nil "~D.proof" count) directory))
                       (incf count)))))))
      (mapc #'visit roots))
    count))

(defun ACL2::silmaril-write-level8-recipes ()
  (let* ((*package* (find-package "MILAWA"))
         (*read-eval* nil)
         (work (sb-ext:posix-getenv "SILMARIL_LEVEL8_WORK"))
         (start (parse-integer (sb-ext:posix-getenv "SILMARIL_LEVEL8_FIRST"))))
    (with-open-file (events (sb-ext:posix-getenv "SILMARIL_LEVEL8_RANGE"))
      (loop for record = (read events nil nil) for event from start while record
            for verify = (eq (first record) 'milawa::verify)
            for path = (if verify (fourth record) (seventh record))
            for forms = (milawa::milawa-read-file (merge-pathnames path work))
            for directory = (merge-pathnames (format nil "SplitRecipes/~D/" event) work)
            do (unless (= (length forms) 1) (error "Expected one proof object at ~D" event))
               (ensure-directories-exist directory)
               (format t "~&SPLIT-RECIPES ~D ~D~%" event
                       (write-split-recipes (if verify forms (car forms)) directory))
               (finish-output)))
    (format t "~&SILMARIL-LEVEL8-RECIPES-COMPLETE~%")))

(ACL2::LP)
(ACL2::defttag :silmaril-level8-recipes)
(ACL2::progn! (ACL2::set-raw-mode t) (ACL2::silmaril-write-level8-recipes))
(ACL2::exit 44)
