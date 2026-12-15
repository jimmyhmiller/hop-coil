;; Read the file produced by hopc -s with the same reader that wrote it.
;; Bigloo is a build dependency only. Preserve identifiers separately from
;; literal strings, and unpack the compiler's binary constant vectors here.
(module read-hop (main main))

(define (unit-escape n)
  (display "\\u")
  (let loop ((shift 12))
    (write-char (string-ref "0123456789abcdef" (bit-and 15 (bit-rsh n shift))))
    (when (>fx shift 0) (loop (-fx shift 4)))))

;; Bigloo's extended UTF-8 keeps an isolated UTF-16 code unit in four
;; bytes beginning with F8 (high) or FC (low). These are invalid UTF-8
;; outside Bigloo. Send the original code unit as a JSON escape.
(define (isolated-unit s i high?)
  (define (part offset)
    (let ((byte (char->integer (string-ref s (+fx i offset)))))
      (unless (=fx (bit-and byte #xc0) #x80)
        (error "read-hop" "bad code unit continuation" byte))
      (bit-and byte #x3f)))
  (let ((b1 (part 1)) (b2 (part 2)) (b3 (part 3)))
    (if high?
        (let ((bits (+fx (bit-lsh b3 8) (+fx (bit-lsh b1 2) (bit-rsh b2 4)))))
          (unless (and (>=fx bits #x40) (<fx bits #x440))
            (error "read-hop" "bad high surrogate" bits))
          (+fx #xd800 (-fx bits #x40)))
        (+fx #xdc00 (+fx (bit-lsh (bit-and b2 15) 6) b3)))))

(define (json-string s)
  (write-char #\")
  (let loop ((i 0))
    (when (<fx i (string-length s))
      (let* ((c (string-ref s i)) (byte (char->integer c)))
        (if (or (=fx byte #xf8) (=fx byte #xfc))
            (begin
              (unit-escape (isolated-unit s i (=fx byte #xf8)))
              (loop (+fx i 4)))
            (begin
              (case c
                ((#\" #\\) (write-char #\\) (write-char c))
                (else (if (<fx byte 32) (unit-escape byte) (write-char c))))
              (loop (+fx i 1)))))))
  (write-char #\"))

(define (emit-list x)
  (display "[")
  (let loop ((x x))
    (cond ((null? x) #f)
          ((pair? x)
           (emit (car x))
           (unless (null? (cdr x)) (display ","))
           (loop (cdr x)))
          (else (display "\".\",") (emit x))))
  (display "]"))

(define (emit x)
  (cond
    ((symbol? x) (json-string (symbol->string x)))
    ((keyword? x) (json-string (string-append ":" (keyword->string x))))
    ((string? x) (display "{\"s\":") (json-string x) (display "}"))
    ((boolean? x) (display (if x "true" "false")))
    ((vector? x) (display "{\"v\":") (emit-list (vector->list x)) (display "}"))
    ((char? x) (display "{\"c\":") (display (char->integer x)) (display "}"))
    ((and (pair? x) (eq? (car x) 'js-constant-init) (string? (caddr x)))
     (emit-list (list 'js-constant-init (cadr x) (string->obj (caddr x)) (cadddr x))))
    ((and (pair? x) (eq? (car x) '&jsstring-init) (string? (cadr x)))
     (emit-list (list '&jsstring-init (string->obj (cadr x)))))
    ((or (pair? x) (null? x)) (emit-list x))
    (else (display "{\"literal\":") (json-string (with-output-to-string (lambda () (write x)))) (display "}"))))

(define (main argv)
  (call-with-input-file (cadr argv)
    (lambda (in)
      (let loop ((form (read in)))
        (unless (eof-object? form)
          (emit form)
          (newline)
          (loop (read in)))))))
