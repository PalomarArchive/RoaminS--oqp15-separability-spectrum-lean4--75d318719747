module
public import Init

@[expose] public section

namespace OpenQuantumProblem15.Fan

def s : Nat := 100000000
def h : Nat := 50000000
def c : Nat := 70710678
def p : Nat := 70710679
def dn (a b : Nat) := Nat.div (Nat.mul a b) 100000000
def up (a b : Nat) := Nat.div (Nat.add (Nat.mul a b) 99999999) 100000000
def lo (a b : Nat) := Nat.div (Nat.mul a 100000000) b
def hi (a b : Nat) := Nat.div (Nat.add (Nat.mul a 100000000) (Nat.sub b 1)) b
def small (a b : Nat) := bif Nat.ble a b then a else b
def big (a b : Nat) := bif Nat.ble a b then b else a
def ceilHalf (a : Nat) := Nat.div (Nat.add a 1) 2
def sq (a : Nat) := up a a
def sqLo (a : Nat) := dn a a
def gap (l u : Nat) := big (h-u) (l-h)
def near (l u : Nat) := 25000000 - sqLo (gap l u)
def parabola (m l u : Nat) := sq m - sqLo (big (m-u) (l-m))

def loss (l u v w r R a t x y : Nat) : Bool :=
  let q := s-l
  let Q := s-u
  let A := h-near l u
  let B := h-small (dn l q) (dn u Q)
  let df := parabola (ceilHalf (s-v)) (l-R) (u-r)
  let rk := parabola (ceilHalf w) r R
  let b := bif Nat.beq t 0 then l else dn (s+lo s t) r
  let g := s+hi s t
  let m := bif Nat.beq t 0 then near l u else
    big (up (up g R) q) (up (s+t) df + up g rk)
  let k := q + up q (hi m A) - c
  let den := dn c (s+lo m A)
  let f := dn den (sqLo (x+y))
  Nat.ble a s && Nat.ble 1 A && Nat.ble 1 B &&
  (Nat.beq k 0 || (Nat.ble 1 f &&
    Nat.ble (x*x) (s*(s+lo (dn b Q) B)) &&
    Nat.ble (y*y) (s*(s+lo (dn b c) (B+m))) &&
    Nat.ble (hi (sq k) f) a))

/-- The coded upper endpoint is one plus the raw endpoint, or zero for exclusion. -/
def bound (g j cap : Nat) : Bool :=
  let a := s-2*g
  let b := up g j
  let e := up p j + up g (p-h-j/2)
  let t := cap-1
  Nat.ble g h && Nat.blt (g+j) c &&
  (bif Nat.beq cap 0 then
    (Nat.blt (e+ceilHalf b) 25000000 ||
      (Nat.blt e 25000000 && Nat.blt (b*b) (4*a*(25000000-e))))
   else
    Nat.blt (b*s) (2*a*t) &&
    Nat.ble (e*s*s+b*t*s) (25000000*s*s+a*t*t))

def metric (l u v w r R a n j cap : Nat) : Bool :=
  let q := s-l
  let z := q+a-n
  let g := ceilHalf q
  bif Nat.beq j 0 then
    bound g (up (2*p) (near l u + up a u - dn n l)) cap
  else
    let k := w-r
    let f := s+R-l-v
    let A := dn c (c-j)
    let r₀ := bif Nat.ble (up z u) A then r else R
    let gh := small g (hi (up f j) (2*j-k))
    let jh := hi (up (up z (u-r₀)) (p-j)) (A-up z r₀)
    Nat.ble g j && Nat.blt j c && Nat.blt k (2*j) && Nat.blt (up z R) A &&
      bound gh jh cap

def right (l u v w r R z Z zw rad t : Nat) : Nat :=
  let k := w-r
  let zr := up z R
  let m := up p (h-t)+2*zr
  let pos := c+l/2+dn (2*t-u) (dn Z r)+dn (zw-m) (v-R)
  let neg := t+2*up p zw+up (u-2*t) zr+up (m-zw) k+2*up z rad
  dn (c+h+t) (lo (pos-neg) (h-dn Z r))

def weights (u J cost rhs U base gl gh t T x X A Y a n N q t₀ r : Nat) : Bool :=
  let margin := s - hi u A - hi J Y
  let plus := dn rhs base + dn (rhs-A) t + dn (U-Y) x
  let minus := up (A-rhs) T + up (Y-U) X
  let e := plus-minus
  let d := up rhs gl
  let b := dn rhs gh+e
  Nat.blt 0 A && Nat.blt 0 Y && Nat.blt 0 margin && Nat.ble minus plus &&
    ((Nat.beq e d && Nat.beq gl 0 && Nat.blt cost (dn margin rhs) && Nat.beq a 0 &&
      Nat.beq A rhs && Nat.beq Y rhs && Nat.beq n 0 && Nat.beq t₀ 0 && Nat.beq r 0 &&
      Nat.beq N (ceilHalf q)) ||
     (Nat.blt (up cost gl) (dn margin e) && Nat.blt (up cost gh) (dn margin (b-d))))

def quadratic (l u v w r R a rad n N t T A Y : Nat) : Bool :=
  let z := s-l+a-n
  let Z := s-u+a-n
  let d := u-r
  let k := w-r
  let B := h-up z R
  let zr := dn Z r
  let zw₀ := near l u + up a u - dn n l
  let zw₁ := bif Nat.ble (2*u) (s+a-n) then small zw₀ (up u Z) else zw₀
  let zw := bif Nat.ble (s+a-n) (2*l) then small zw₁ (up l z) else zw₁
  let detLo := hi (up p (zw-zr)) (h-up z r)
  let H := bif Nat.ble (2*u) (s+a-n+r) then
      small detLo (hi (up p (up Z d)) (h-up z r)) else detLo
  let D := dn (c+h-H) (c+h)
  let rhs := small (right l u v w r R z Z zw rad t) (right l u v w r R z Z zw rad T)
  let gl := dn r (lo (dn (Z+n) (h-zw)) (h-zr))
  let gh := up R (hi (up (z+n) (h-small (dn l z) (dn u Z))) B)
  let b := sqLo (gap l u)+gl
  let base := b-up a u
  let q := s-v-lo (dn l n) w
  let zzw := bif Nat.ble (s+a-n) (3*l) then up (sq z) l else up z zw
  let J := hi (up (up zzw (h+T)) q) (dn B v)
  let u₀ := up (s+R-l-v) (s-4*sqLo t)
  let h₀ := lo (dn c (dn (s-u+a-N) (l-R))) h
  let eta := lo (dn (2*B) (dn q u)) (up v (sq d))
  let charge := dn (dn h₀ eta) (base+sqLo t+dn (l-R) n)
  let U := rhs+small charge J
  let cost := hi (up (sq 85900000) (up (zw-zr) k)) (dn B (h-zw))
  let C := hi (up cost z) (z+n)
  Nat.blt 0 v && Nat.blt R l && Nat.blt 0 Z && Nat.ble 20000000 B &&
    Nat.ble zw 35000000 && Nat.blt (up H T+sq T) D && Nat.blt (hi (up p k) B) (2*s) &&
    Nat.blt 0 rhs && Nat.ble (up a u) b && Nat.ble 50000 (dn (sqLo B) v) &&
    Nat.blt 0 (up v (sq d)) && Nat.blt 10000 (dn B (h-zw)) &&
    weights u₀ J C rhs U base gl gh (sqLo t) (sq T)
      (lo (dn (l-R) n) (s-2*zr)) (hi (up d N) (2*B)) A Y a n N (s-l) t r

inductive Slice where
  | q : Nat → Nat → Slice
  | n : Nat → Slice → Slice → Slice
  | t : Nat → Slice → Slice → Slice
  | cut : Nat → Nat → Slice → Slice
  | empty : Slice

def Slice.test (l u v w r R a a' rad : Nat) :
    Slice → Nat → Nat → Nat → Nat → Bool
  | .q A Y, nl, N, tl, T => Nat.blt 0 rad && quadratic l u v w r R a rad nl N tl T A Y
  | .n i p₁ p₂, nl, N, tl, T => Nat.ble nl i && Nat.ble i N &&
    test l u v w r R a a' rad p₁ nl i tl T && test l u v w r R a a' rad p₂ i N tl T
  | .t i p₁ p₂, nl, N, tl, T => Nat.ble tl i && Nat.ble i T &&
    test l u v w r R a a' rad p₁ nl N tl i && test l u v w r R a a' rad p₂ nl N i T
  | .cut j e child, nl, N, tl, T =>
    let nl' := lo (dn l nl) w
    let valid := bif Nat.beq (j%2) 0 then metric l u v w r R a nl (j/2) e
      else Nat.blt 0 w && Nat.ble (2*nl') (s-v) && metric v w l u r R a' nl' (j/2) e
    valid && (Nat.ble e tl || (Nat.ble (e-1) T && test l u v w r R a a' rad child nl N tl (e-1)))
  | .empty, _, _, _, _ => false

def checked (l u v w r R rad a b x y a' b' x' y' : Nat) (tree : Slice) : Bool :=
  let l := big l r
  let v := big v r
  let R := small R (small u w)
  let df := parabola (ceilHalf (s-v)) (l-R) (u-r)
  let rk := parabola (ceilHalf w) r R
  loss l u v w r R a b x y && loss v w l u r R a' b' x' y' &&
    (Nat.beq rad 0 || Nat.ble (s*up df rk) (rad*rad)) &&
    Slice.test l u v w r R a a' rad tree 0 (ceilHalf (s-l)) 0 h

inductive Cover : Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | void {l u v w r R} (e : (Nat.blt u r || Nat.blt w r || Nat.blt (s+R) (l+v)) = true) :
      Cover l u v w r R
  | center : Cover 47000000 53000000 47000000 53000000 0 1000000
  | box {l u v w r R} (k a b x y a' b' x' y' : Nat) (tree : Slice)
      (e : (Nat.ble u s && Nat.ble w s && Nat.ble R s &&
        checked l u v w r R k a b x y a' b' x' y' tree) = true) :
      Cover l u v w r R
  | wcut {l u v w r R m} : Cover l m v w r R → Cover m u v w r R → Cover l u v w r R
  | vcut {l u v w r R m} : Cover l u v m r R → Cover l u m w r R → Cover l u v w r R
  | rcut {l u v w r R m} : Cover l u v w r m → Cover l u v w m R → Cover l u v w r R

end OpenQuantumProblem15.Fan
