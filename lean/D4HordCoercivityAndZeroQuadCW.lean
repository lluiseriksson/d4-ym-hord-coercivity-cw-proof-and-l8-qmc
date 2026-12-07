/-
  D4HordCoercivityAndZeroQuadCW.lean
  Cycle #11 (ARR-2026-28PKHZ4FTCZTSVC5): 100% Standalone, Facade-Free Lean 4.36.0 Formalization.

  - Zero external imports (pure Lean 4 core / Init)
  - Zero sorry, zero axiom, zero native_decide, zero warning (-DwarningAsError=true)
  - Standard core axioms only ([propext, Classical.choice, Quot.sound])
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace D4HordCoercivityAndZeroQuadCW

-- Core integer & Nat utilities
private theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  have h : a * a = (a.natAbs * a.natAbs : Nat) := by
    cases a with
    | ofNat n => simp [Int.natAbs]
    | negSucc n => simp [Int.natAbs, Int.negSucc_eq, Int.neg_mul, Int.mul_neg]
  rw [h]; exact Int.natCast_nonneg _
private theorem int_nonneg_of_pos_mul {c y : Int} (hc : 0 < c) (hcy : 0 ≤ c * y) : 0 ≤ y := by
  by_cases hy : 0 ≤ y; · exact hy
  · have hneg : y ≤ -1 := by omega
    have hprod : c * y ≤ c * (-1) := Int.mul_le_mul_of_nonneg_left hneg (by omega); omega
private theorem int_eq_of_pos_mul {c x y : Int} (hc : 0 < c) (h : c * x = c * y) : x = y := by
  have h1 : 0 ≤ c * (x - y) := by rw [Int.mul_sub]; omega
  have h2 : 0 ≤ c * (y - x) := by rw [Int.mul_sub]; omega
  have d1 := int_nonneg_of_pos_mul hc h1; have d2 := int_nonneg_of_pos_mul hc h2; omega
private theorem cond_lt {b : Bool} {x y n : Nat} (hx : x < n) (hy : y < n) : cond b x y < n := by cases b <;> assumption
private theorem int_mul_eq (a b : Int) : Int.mul a b = a * b := rfl
private theorem int_add_eq (a b : Int) : Int.add a b = a + b := rfl
private theorem int_mul_one_left (a : Int) : Int.mul 1 a = a := Int.one_mul a
private theorem cond_scale2 {b : Bool} {s x y : Int} : cond b (s * x) (s * y) = s * cond b x y := by cases b <;> rfl
private theorem cond_add2 {b : Bool} {a1 a2 b1 b2 : Int} : cond b (a1 + b1) (a2 + b2) = cond b a1 a2 + cond b b1 b2 := by cases b <;> rfl
private theorem cond_scale2_zero {b : Bool} {s y : Int} : cond b (0 : Int) (s * y) = s * cond b (0 : Int) y := by cases b <;> simp [Int.mul_zero]
private theorem cond_add2_zero {b : Bool} {a1 b1 : Int} : cond b (0 : Int) (a1 + b1) = cond b (0 : Int) a1 + cond b (0 : Int) b1 := by cases b <;> simp
private theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

def allNat (n : Nat) (p : Nat → Bool) : Bool :=
  match n with | 0 => true | m + 1 => if p m then allNat m p else false
theorem allNat_true {n : Nat} {p : Nat → Bool} (h : allNat n p = true) : ∀ k, k < n → p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk; unfold allNat at h
    cases hpm : p m
    · simp [hpm] at h
    · simp only [hpm, ite_true] at h
      by_cases hkm : k = m; · subst hkm; exact hpm
      · exact ih h k (by omega)
def all120 (p : Nat → Bool) : Bool := allNat 12 (fun b => allNat 10 (fun m => p (b * 10 + m)))
theorem all120_true {p : Nat → Bool} (h : all120 p = true) : ∀ k, k < 120 → p k = true := by
  intro k hk
  have hb := allNat_true h (k / 10) (by omega)
  have hm := allNat_true hb (k % 10) (by omega)
  have heq : k / 10 * 10 + k % 10 = k := by omega
  rw [heq] at hm; exact hm

-- 4D integer vector arithmetic & O(4) inner product
abbrev Vec4 := Int × Int × Int × Int
def vAdd (a b : Vec4) : Vec4 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)
def vSub (a b : Vec4) : Vec4 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2)
def vNeg (a : Vec4) : Vec4 := (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2)
def vScale (s : Int) (a : Vec4) : Vec4 := (s * a.1, s * a.2.1, s * a.2.2.1, s * a.2.2.2)
def vDot (a b : Vec4) : Int := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 + a.2.2.2 * b.2.2.2
def isEvenSum (a : Vec4) : Prop := (a.1 + a.2.1 + a.2.2.1 + a.2.2.2) % 2 = 0
def isEvenSumB (a : Vec4) : Bool := (a.1 + a.2.1 + a.2.2.1 + a.2.2.2) % 2 == 0
def intSign (x : Int) : Int := if 0 < x then 1 else if x < 0 then -1 else 0

theorem vDot_comm (a b : Vec4) : vDot a b = vDot b a := by
  unfold vDot; rw [Int.mul_comm a.1 b.1, Int.mul_comm a.2.1 b.2.1, Int.mul_comm a.2.2.1 b.2.2.1, Int.mul_comm a.2.2.2 b.2.2.2]
theorem vDot_scale_left (s : Int) (a b : Vec4) : vDot (vScale s a) b = s * vDot a b := by
  unfold vDot vScale; simp only [Int.mul_add, Int.mul_assoc]
theorem vDot_scale_right (s : Int) (a b : Vec4) : vDot a (vScale s b) = s * vDot a b := by
  rw [vDot_comm, vDot_scale_left, vDot_comm]
theorem intSign_mul_pm (s x : Int) (hs : s = 1 ∨ s = -1) : intSign (s * x) = s * intSign x := by
  rcases hs with rfl | rfl
  · simp [Int.one_mul]
  · unfold intSign; by_cases h1 : 0 < x
    · have h2 : ¬(0 < (-1 : Int) * x) := by omega
      have h3 : (-1 : Int) * x < 0 := by omega
      simp only [h1, h2, h3, ite_true, ite_false]; rfl
    · by_cases h4 : x < 0
      · have h5 : 0 < (-1 : Int) * x := by omega
        simp only [h1, h4, h5, ite_true, ite_false]; rfl
      · have h6 : x = 0 := by omega
        subst h6; rfl
private theorem prod_pm (a b : Int) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
private theorem mul_pm_ne_zero (s x : Int) (hs : s = 1 ∨ s = -1) : (s * x != 0) = (x != 0) := by
  rcases hs with rfl | rfl
  · simp [Int.one_mul]
  · by_cases hx : x = 0
    · subst hx; rfl
    · have h1 : (-1 : Int) * x ≠ 0 := by omega
      simp only [bne, beq_eq_false_iff_ne.mpr hx, beq_eq_false_iff_ne.mpr h1]

def posRootsList : List Vec4 := [
  (1, 1, 0, 0),
  (1, -1, 0, 0),
  (0, 0, 1, 1),
  (0, 0, 1, -1),
  (1, 0, 1, 0),
  (1, 0, -1, 0),
  (0, 1, 0, 1),
  (0, 1, 0, -1),
  (1, 0, 0, 1),
  (1, 0, 0, -1),
  (0, 1, 1, 0),
  (0, 1, -1, 0),
]
def posRoot (i : Nat) : Vec4 := (cond (Nat.ble 6 i) (cond (Nat.ble 9 i) (cond (Nat.ble 10 i) (cond (Nat.ble 11 i) (0, 1, -1, 0) (0, 1, 1, 0)) (1, 0, 0, -1)) (cond (Nat.ble 7 i) (cond (Nat.ble 8 i) (1, 0, 0, 1) (0, 1, 0, -1)) (0, 1, 0, 1))) (cond (Nat.ble 3 i) (cond (Nat.ble 4 i) (cond (Nat.ble 5 i) (1, 0, -1, 0) (1, 0, 1, 0)) (0, 0, 1, -1)) (cond (Nat.ble 1 i) (cond (Nat.ble 2 i) (0, 0, 1, 1) (1, -1, 0, 0)) (1, 1, 0, 0))))
def allRootsList : List Vec4 := posRootsList ++ posRootsList.map vNeg
def findPosRoot (v : Vec4) : Option Nat :=
  let rec go (i : Nat) (l : List Vec4) : Option Nat :=
    match l with | [] => none | r :: tl => if r == v then some i else go (i + 1) tl
  go 0 posRootsList
def vLt (a b : Vec4) : Bool :=
  if a.1 != b.1 then a.1 < b.1 else if a.2.1 != b.2.1 then a.2.1 < b.2.1 else
  if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1 else a.2.2.2 < b.2.2.2
def insVec4 (x : Vec4) : List Vec4 → List Vec4
  | [] => [x] | y :: ys => if vLt x y then x :: y :: ys else y :: insVec4 x ys
def sortVec4 : List Vec4 → List Vec4 | [] => [] | x :: xs => insVec4 x (sortVec4 xs)
def dedupLists : List (List Vec4) → List (List Vec4)
  | [] => [] | x :: xs => let r := dedupLists xs; if r.contains x then r else x :: r
def isRoot (v : Vec4) : Bool := allRootsList.contains v
def k4List : List (List Vec4) :=
  let roots := allRootsList
  let rec loop1 (l1 : List Vec4) (acc : List (List Vec4)) : List (List Vec4) :=
    match l1 with
    | [] => acc
    | u :: t1 =>
      let rec loop2 (l2 : List Vec4) (a2 : List (List Vec4)) : List (List Vec4) :=
        match l2 with
        | [] => a2
        | v :: t2 =>
          if !isRoot (vSub u v) then loop2 t2 a2 else
          let rec loop3 (l3 : List Vec4) (a3 : List (List Vec4)) : List (List Vec4) :=
            match l3 with
            | [] => a3
            | wv :: t3 =>
              if isRoot (vSub u wv) && isRoot (vSub v wv) then
                let verts := sortVec4 [(0,0,0,0), u, v, wv]
                let mn := verts.headD (0,0,0,0)
                let tet := sortVec4 (verts.map (fun x => vSub x mn))
                loop3 t3 (tet :: a3)
              else loop3 t3 a3
          loop2 t2 (loop3 t2 a2)
      loop1 t1 (loop2 t1 acc)
  dedupLists (loop1 roots [])
def petrieCyclesFrom (k4s : List (List Vec4)) : List (Vec4 × Vec4 × Vec4 × Vec4) :=
  k4s.flatMap (fun tet => match tet with
    | [v0, v1, v2, v3] => [(v0, v1, v2, v3), (v0, v1, v3, v2), (v0, v2, v1, v3)] | _ => [])
def petrieCycles : List (Vec4 × Vec4 × Vec4 × Vec4) := petrieCyclesFrom k4List

def b120List : List (Nat × Vec4) := [
  (0, (0, 0, 0, 0)),
  (0, (-1, -1, 0, 0)),
  (0, (-1, 0, -1, 0)),
  (0, (-1, 0, 1, 0)),
  (0, (0, -1, 0, -1)),
  (0, (0, -1, 0, 1)),
  (0, (-1, 0, 0, -1)),
  (0, (-1, 0, 0, 1)),
  (0, (0, -1, -1, 0)),
  (0, (0, -1, 1, 0)),
  (1, (0, 0, 0, 0)),
  (1, (-1, 1, 0, 0)),
  (1, (0, 1, 0, 1)),
  (1, (0, 1, 0, -1)),
  (1, (0, 1, 1, 0)),
  (1, (0, 1, -1, 0)),
  (1, (-1, 0, -1, 0)),
  (1, (-1, 0, 1, 0)),
  (1, (-1, 0, 0, -1)),
  (1, (-1, 0, 0, 1)),
  (2, (0, 0, 0, 0)),
  (2, (0, 0, -1, -1)),
  (2, (1, 0, -1, 0)),
  (2, (0, 1, 0, -1)),
  (2, (1, 0, 0, -1)),
  (2, (0, 1, -1, 0)),
  (2, (-1, 0, -1, 0)),
  (2, (0, -1, 0, -1)),
  (2, (-1, 0, 0, -1)),
  (2, (0, -1, -1, 0)),
  (3, (0, 0, 0, 0)),
  (3, (0, 0, -1, 1)),
  (3, (1, 0, -1, 0)),
  (3, (0, 1, 0, 1)),
  (3, (1, 0, 0, 1)),
  (3, (0, 1, -1, 0)),
  (3, (-1, 0, -1, 0)),
  (3, (0, -1, 0, 1)),
  (3, (-1, 0, 0, 1)),
  (3, (0, -1, -1, 0)),
  (4, (0, 0, 0, 0)),
  (4, (-1, 0, -1, 0)),
  (4, (0, 1, -1, 0)),
  (4, (-1, -1, 0, 0)),
  (4, (-1, 1, 0, 0)),
  (4, (0, 0, -1, -1)),
  (4, (0, 0, -1, 1)),
  (4, (-1, 0, 0, -1)),
  (4, (-1, 0, 0, 1)),
  (4, (0, -1, -1, 0)),
  (5, (0, 0, 0, 0)),
  (5, (-1, 0, 1, 0)),
  (5, (0, 0, 1, 1)),
  (5, (0, 0, 1, -1)),
  (5, (0, 1, 1, 0)),
  (5, (-1, -1, 0, 0)),
  (5, (-1, 1, 0, 0)),
  (5, (-1, 0, 0, -1)),
  (5, (-1, 0, 0, 1)),
  (5, (0, -1, 1, 0)),
  (6, (0, 0, 0, 0)),
  (6, (0, -1, 0, -1)),
  (6, (1, -1, 0, 0)),
  (6, (0, 0, 1, -1)),
  (6, (1, 0, 0, -1)),
  (6, (-1, -1, 0, 0)),
  (6, (0, 0, -1, -1)),
  (6, (-1, 0, 0, -1)),
  (6, (0, -1, -1, 0)),
  (6, (0, -1, 1, 0)),
  (7, (0, 0, 0, 0)),
  (7, (0, -1, 0, 1)),
  (7, (1, -1, 0, 0)),
  (7, (0, 0, 1, 1)),
  (7, (1, 0, 0, 1)),
  (7, (-1, -1, 0, 0)),
  (7, (0, 0, -1, 1)),
  (7, (-1, 0, 0, 1)),
  (7, (0, -1, -1, 0)),
  (7, (0, -1, 1, 0)),
  (8, (0, 0, 0, 0)),
  (8, (-1, 0, 0, -1)),
  (8, (0, 0, 1, -1)),
  (8, (0, 1, 0, -1)),
  (8, (-1, -1, 0, 0)),
  (8, (-1, 1, 0, 0)),
  (8, (0, 0, -1, -1)),
  (8, (-1, 0, -1, 0)),
  (8, (-1, 0, 1, 0)),
  (8, (0, -1, 0, -1)),
  (9, (0, 0, 0, 0)),
  (9, (-1, 0, 0, 1)),
  (9, (0, 0, 1, 1)),
  (9, (0, 1, 0, 1)),
  (9, (-1, -1, 0, 0)),
  (9, (-1, 1, 0, 0)),
  (9, (0, 0, -1, 1)),
  (9, (-1, 0, -1, 0)),
  (9, (-1, 0, 1, 0)),
  (9, (0, -1, 0, 1)),
  (10, (0, 0, 0, 0)),
  (10, (0, -1, -1, 0)),
  (10, (1, -1, 0, 0)),
  (10, (1, 0, -1, 0)),
  (10, (-1, -1, 0, 0)),
  (10, (0, 0, -1, -1)),
  (10, (0, 0, -1, 1)),
  (10, (-1, 0, -1, 0)),
  (10, (0, -1, 0, -1)),
  (10, (0, -1, 0, 1)),
  (11, (0, 0, 0, 0)),
  (11, (0, -1, 1, 0)),
  (11, (1, -1, 0, 0)),
  (11, (0, 0, 1, 1)),
  (11, (0, 0, 1, -1)),
  (11, (1, 0, 1, 0)),
  (11, (-1, -1, 0, 0)),
  (11, (-1, 0, 1, 0)),
  (11, (0, -1, 0, -1)),
  (11, (0, -1, 0, 1)),
]
private def b120Blk0 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (0, (0, -1, 1, 0)) (0, (0, -1, -1, 0))) (0, (-1, 0, 0, 1))) (cond (Nat.ble 6 m) (0, (-1, 0, 0, -1)) (0, (0, -1, 0, 1)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (0, (0, -1, 0, -1)) (0, (-1, 0, 1, 0))) (0, (-1, 0, -1, 0))) (cond (Nat.ble 1 m) (0, (-1, -1, 0, 0)) (0, (0, 0, 0, 0)))))
private def b120Blk1 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1, (-1, 0, 0, 1)) (1, (-1, 0, 0, -1))) (1, (-1, 0, 1, 0))) (cond (Nat.ble 6 m) (1, (-1, 0, -1, 0)) (1, (0, 1, -1, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1, (0, 1, 1, 0)) (1, (0, 1, 0, -1))) (1, (0, 1, 0, 1))) (cond (Nat.ble 1 m) (1, (-1, 1, 0, 0)) (1, (0, 0, 0, 0)))))
private def b120Blk2 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (2, (0, -1, -1, 0)) (2, (-1, 0, 0, -1))) (2, (0, -1, 0, -1))) (cond (Nat.ble 6 m) (2, (-1, 0, -1, 0)) (2, (0, 1, -1, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (2, (1, 0, 0, -1)) (2, (0, 1, 0, -1))) (2, (1, 0, -1, 0))) (cond (Nat.ble 1 m) (2, (0, 0, -1, -1)) (2, (0, 0, 0, 0)))))
private def b120Blk3 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (3, (0, -1, -1, 0)) (3, (-1, 0, 0, 1))) (3, (0, -1, 0, 1))) (cond (Nat.ble 6 m) (3, (-1, 0, -1, 0)) (3, (0, 1, -1, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (3, (1, 0, 0, 1)) (3, (0, 1, 0, 1))) (3, (1, 0, -1, 0))) (cond (Nat.ble 1 m) (3, (0, 0, -1, 1)) (3, (0, 0, 0, 0)))))
private def b120Blk4 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (4, (0, -1, -1, 0)) (4, (-1, 0, 0, 1))) (4, (-1, 0, 0, -1))) (cond (Nat.ble 6 m) (4, (0, 0, -1, 1)) (4, (0, 0, -1, -1)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (4, (-1, 1, 0, 0)) (4, (-1, -1, 0, 0))) (4, (0, 1, -1, 0))) (cond (Nat.ble 1 m) (4, (-1, 0, -1, 0)) (4, (0, 0, 0, 0)))))
private def b120Blk5 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (5, (0, -1, 1, 0)) (5, (-1, 0, 0, 1))) (5, (-1, 0, 0, -1))) (cond (Nat.ble 6 m) (5, (-1, 1, 0, 0)) (5, (-1, -1, 0, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (5, (0, 1, 1, 0)) (5, (0, 0, 1, -1))) (5, (0, 0, 1, 1))) (cond (Nat.ble 1 m) (5, (-1, 0, 1, 0)) (5, (0, 0, 0, 0)))))
private def b120Blk6 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (6, (0, -1, 1, 0)) (6, (0, -1, -1, 0))) (6, (-1, 0, 0, -1))) (cond (Nat.ble 6 m) (6, (0, 0, -1, -1)) (6, (-1, -1, 0, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (6, (1, 0, 0, -1)) (6, (0, 0, 1, -1))) (6, (1, -1, 0, 0))) (cond (Nat.ble 1 m) (6, (0, -1, 0, -1)) (6, (0, 0, 0, 0)))))
private def b120Blk7 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (7, (0, -1, 1, 0)) (7, (0, -1, -1, 0))) (7, (-1, 0, 0, 1))) (cond (Nat.ble 6 m) (7, (0, 0, -1, 1)) (7, (-1, -1, 0, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (7, (1, 0, 0, 1)) (7, (0, 0, 1, 1))) (7, (1, -1, 0, 0))) (cond (Nat.ble 1 m) (7, (0, -1, 0, 1)) (7, (0, 0, 0, 0)))))
private def b120Blk8 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (8, (0, -1, 0, -1)) (8, (-1, 0, 1, 0))) (8, (-1, 0, -1, 0))) (cond (Nat.ble 6 m) (8, (0, 0, -1, -1)) (8, (-1, 1, 0, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (8, (-1, -1, 0, 0)) (8, (0, 1, 0, -1))) (8, (0, 0, 1, -1))) (cond (Nat.ble 1 m) (8, (-1, 0, 0, -1)) (8, (0, 0, 0, 0)))))
private def b120Blk9 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (9, (0, -1, 0, 1)) (9, (-1, 0, 1, 0))) (9, (-1, 0, -1, 0))) (cond (Nat.ble 6 m) (9, (0, 0, -1, 1)) (9, (-1, 1, 0, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (9, (-1, -1, 0, 0)) (9, (0, 1, 0, 1))) (9, (0, 0, 1, 1))) (cond (Nat.ble 1 m) (9, (-1, 0, 0, 1)) (9, (0, 0, 0, 0)))))
private def b120Blk10 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (10, (0, -1, 0, 1)) (10, (0, -1, 0, -1))) (10, (-1, 0, -1, 0))) (cond (Nat.ble 6 m) (10, (0, 0, -1, 1)) (10, (0, 0, -1, -1)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (10, (-1, -1, 0, 0)) (10, (1, 0, -1, 0))) (10, (1, -1, 0, 0))) (cond (Nat.ble 1 m) (10, (0, -1, -1, 0)) (10, (0, 0, 0, 0)))))
private def b120Blk11 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (11, (0, -1, 0, 1)) (11, (0, -1, 0, -1))) (11, (-1, 0, 1, 0))) (cond (Nat.ble 6 m) (11, (-1, -1, 0, 0)) (11, (1, 0, 1, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (11, (0, 0, 1, -1)) (11, (0, 0, 1, 1))) (11, (1, -1, 0, 0))) (cond (Nat.ble 1 m) (11, (0, -1, 1, 0)) (11, (0, 0, 0, 0)))))
def b120Elem (k : Nat) : Nat × Vec4 := let q := k / 10; let m := k % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (b120Blk11 m) (b120Blk10 m)) (b120Blk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (b120Blk8 m) (b120Blk7 m)) (b120Blk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (b120Blk5 m) (b120Blk4 m)) (b120Blk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (b120Blk2 m) (b120Blk1 m)) (b120Blk0 m))))
private def emBlk0 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((1, 1, 0, 0), (1, -1, 2, 0)) ((1, 1, 0, 0), (1, -1, -2, 0))) ((1, 1, 0, 0), (-1, 1, 0, 2))) (cond (Nat.ble 6 m) ((1, 1, 0, 0), (-1, 1, 0, -2)) ((1, 1, 0, 0), (1, -1, 0, 2)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((1, 1, 0, 0), (1, -1, 0, -2)) ((1, 1, 0, 0), (-1, 1, 2, 0))) ((1, 1, 0, 0), (-1, 1, -2, 0))) (cond (Nat.ble 1 m) ((1, 1, 0, 0), (-1, -1, 0, 0)) ((1, 1, 0, 0), (1, 1, 0, 0)))))
private def emBlk1 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((1, -1, 0, 0), (-1, -1, 0, 2)) ((1, -1, 0, 0), (-1, -1, 0, -2))) ((1, -1, 0, 0), (-1, -1, 2, 0))) (cond (Nat.ble 6 m) ((1, -1, 0, 0), (-1, -1, -2, 0)) ((1, -1, 0, 0), (1, 1, -2, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((1, -1, 0, 0), (1, 1, 2, 0)) ((1, -1, 0, 0), (1, 1, 0, -2))) ((1, -1, 0, 0), (1, 1, 0, 2))) (cond (Nat.ble 1 m) ((1, -1, 0, 0), (-1, 1, 0, 0)) ((1, -1, 0, 0), (1, -1, 0, 0)))))
private def emBlk2 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((0, 0, 1, 1), (0, -2, -1, 1)) ((0, 0, 1, 1), (-2, 0, 1, -1))) ((0, 0, 1, 1), (0, -2, 1, -1))) (cond (Nat.ble 6 m) ((0, 0, 1, 1), (-2, 0, -1, 1)) ((0, 0, 1, 1), (0, 2, -1, 1)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((0, 0, 1, 1), (2, 0, 1, -1)) ((0, 0, 1, 1), (0, 2, 1, -1))) ((0, 0, 1, 1), (2, 0, -1, 1))) (cond (Nat.ble 1 m) ((0, 0, 1, 1), (0, 0, -1, -1)) ((0, 0, 1, 1), (0, 0, 1, 1)))))
private def emBlk3 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((0, 0, 1, -1), (0, -2, -1, -1)) ((0, 0, 1, -1), (-2, 0, 1, 1))) ((0, 0, 1, -1), (0, -2, 1, 1))) (cond (Nat.ble 6 m) ((0, 0, 1, -1), (-2, 0, -1, -1)) ((0, 0, 1, -1), (0, 2, -1, -1)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((0, 0, 1, -1), (2, 0, 1, 1)) ((0, 0, 1, -1), (0, 2, 1, 1))) ((0, 0, 1, -1), (2, 0, -1, -1))) (cond (Nat.ble 1 m) ((0, 0, 1, -1), (0, 0, -1, 1)) ((0, 0, 1, -1), (0, 0, 1, -1)))))
private def emBlk4 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((1, 0, 1, 0), (1, -2, -1, 0)) ((1, 0, 1, 0), (-1, 0, 1, 2))) ((1, 0, 1, 0), (-1, 0, 1, -2))) (cond (Nat.ble 6 m) ((1, 0, 1, 0), (1, 0, -1, 2)) ((1, 0, 1, 0), (1, 0, -1, -2)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((1, 0, 1, 0), (-1, 2, 1, 0)) ((1, 0, 1, 0), (-1, -2, 1, 0))) ((1, 0, 1, 0), (1, 2, -1, 0))) (cond (Nat.ble 1 m) ((1, 0, 1, 0), (-1, 0, -1, 0)) ((1, 0, 1, 0), (1, 0, 1, 0)))))
private def emBlk5 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((1, 0, -1, 0), (1, -2, 1, 0)) ((1, 0, -1, 0), (-1, 0, -1, 2))) ((1, 0, -1, 0), (-1, 0, -1, -2))) (cond (Nat.ble 6 m) ((1, 0, -1, 0), (-1, 2, -1, 0)) ((1, 0, -1, 0), (-1, -2, -1, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((1, 0, -1, 0), (1, 2, 1, 0)) ((1, 0, -1, 0), (1, 0, 1, -2))) ((1, 0, -1, 0), (1, 0, 1, 2))) (cond (Nat.ble 1 m) ((1, 0, -1, 0), (-1, 0, 1, 0)) ((1, 0, -1, 0), (1, 0, -1, 0)))))
private def emBlk6 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((0, 1, 0, 1), (0, -1, 2, 1)) ((0, 1, 0, 1), (0, -1, -2, 1))) ((0, 1, 0, 1), (-2, 1, 0, -1))) (cond (Nat.ble 6 m) ((0, 1, 0, 1), (0, 1, -2, -1)) ((0, 1, 0, 1), (-2, -1, 0, 1)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((0, 1, 0, 1), (2, 1, 0, -1)) ((0, 1, 0, 1), (0, 1, 2, -1))) ((0, 1, 0, 1), (2, -1, 0, 1))) (cond (Nat.ble 1 m) ((0, 1, 0, 1), (0, -1, 0, -1)) ((0, 1, 0, 1), (0, 1, 0, 1)))))
private def emBlk7 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((0, 1, 0, -1), (0, -1, 2, -1)) ((0, 1, 0, -1), (0, -1, -2, -1))) ((0, 1, 0, -1), (-2, 1, 0, 1))) (cond (Nat.ble 6 m) ((0, 1, 0, -1), (0, 1, -2, 1)) ((0, 1, 0, -1), (-2, -1, 0, -1)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((0, 1, 0, -1), (2, 1, 0, 1)) ((0, 1, 0, -1), (0, 1, 2, 1))) ((0, 1, 0, -1), (2, -1, 0, -1))) (cond (Nat.ble 1 m) ((0, 1, 0, -1), (0, -1, 0, 1)) ((0, 1, 0, -1), (0, 1, 0, -1)))))
private def emBlk8 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((1, 0, 0, 1), (1, -2, 0, -1)) ((1, 0, 0, 1), (-1, 0, 2, 1))) ((1, 0, 0, 1), (-1, 0, -2, 1))) (cond (Nat.ble 6 m) ((1, 0, 0, 1), (1, 0, -2, -1)) ((1, 0, 0, 1), (-1, 2, 0, 1)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((1, 0, 0, 1), (-1, -2, 0, 1)) ((1, 0, 0, 1), (1, 2, 0, -1))) ((1, 0, 0, 1), (1, 0, 2, -1))) (cond (Nat.ble 1 m) ((1, 0, 0, 1), (-1, 0, 0, -1)) ((1, 0, 0, 1), (1, 0, 0, 1)))))
private def emBlk9 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((1, 0, 0, -1), (1, -2, 0, 1)) ((1, 0, 0, -1), (-1, 0, 2, -1))) ((1, 0, 0, -1), (-1, 0, -2, -1))) (cond (Nat.ble 6 m) ((1, 0, 0, -1), (1, 0, -2, 1)) ((1, 0, 0, -1), (-1, 2, 0, -1)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((1, 0, 0, -1), (-1, -2, 0, -1)) ((1, 0, 0, -1), (1, 2, 0, 1))) ((1, 0, 0, -1), (1, 0, 2, 1))) (cond (Nat.ble 1 m) ((1, 0, 0, -1), (-1, 0, 0, 1)) ((1, 0, 0, -1), (1, 0, 0, -1)))))
private def emBlk10 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((0, 1, 1, 0), (0, -1, 1, 2)) ((0, 1, 1, 0), (0, -1, 1, -2))) ((0, 1, 1, 0), (-2, 1, -1, 0))) (cond (Nat.ble 6 m) ((0, 1, 1, 0), (0, 1, -1, 2)) ((0, 1, 1, 0), (0, 1, -1, -2)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((0, 1, 1, 0), (-2, -1, 1, 0)) ((0, 1, 1, 0), (2, 1, -1, 0))) ((0, 1, 1, 0), (2, -1, 1, 0))) (cond (Nat.ble 1 m) ((0, 1, 1, 0), (0, -1, -1, 0)) ((0, 1, 1, 0), (0, 1, 1, 0)))))
private def emBlk11 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((0, 1, -1, 0), (0, -1, -1, 2)) ((0, 1, -1, 0), (0, -1, -1, -2))) ((0, 1, -1, 0), (-2, 1, 1, 0))) (cond (Nat.ble 6 m) ((0, 1, -1, 0), (-2, -1, -1, 0)) ((0, 1, -1, 0), (2, 1, 1, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((0, 1, -1, 0), (0, 1, 1, -2)) ((0, 1, -1, 0), (0, 1, 1, 2))) ((0, 1, -1, 0), (2, -1, -1, 0))) (cond (Nat.ble 1 m) ((0, 1, -1, 0), (0, -1, 1, 0)) ((0, 1, -1, 0), (0, 1, -1, 0)))))
def emElem (k : Nat) : Vec4 × Vec4 := let q := k / 10; let m := k % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (emBlk11 m) (emBlk10 m)) (emBlk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (emBlk8 m) (emBlk7 m)) (emBlk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (emBlk5 m) (emBlk4 m)) (emBlk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (emBlk2 m) (emBlk1 m)) (emBlk0 m))))
def checkB120MatchesDerived : Bool :=
  all120 (fun k =>
    let (i, s) := b120Elem k; let ei := posRoot i; let m := vAdd (vAdd s s) ei
    (b120List[k]? == some (i, s)) && (emElem k == (ei, m)) && let d2 := vDot m m; (d2 == 2 || d2 == 6))

def applyGen2 (g : Nat) (v : Vec4) : Vec4 :=
  let (x0, x1, x2, x3) := v
  match g with
  | 0 => (x1, x0, x2, x3) | 1 => (x1, x2, x3, x0) | 2 => (-x0, x1, x2, x3)
  | _ => ((x0 + x1 + x2 + x3) / 2, (x0 + x1 - x2 - x3) / 2, (x0 - x1 + x2 - x3) / 2, (x0 - x1 - x2 + x3) / 2)
def applyGenB120Signed (g : Nat) (e : Nat × Vec4) : Option ((Nat × Vec4) × Int) :=
  let ge := applyGen2 g (posRoot e.1); let gs := applyGen2 g e.2
  match findPosRoot ge with
  | some j => some ((j, gs), 1)
  | none =>
    match findPosRoot (vNeg ge) with
    | some j => some ((j, vAdd gs ge), -1)
    | none => none

theorem vDot_applyGen2 (g : Fin 4) (u v : Vec4) (hu : isEvenSum u) (hv : isEvenSum v) :
    vDot (applyGen2 g.val u) (applyGen2 g.val v) = vDot u v := by
  rcases u with ⟨u0, u1, u2, u3⟩; rcases v with ⟨v0, v1, v2, v3⟩; rcases g with ⟨gv, hgv⟩
  match gv, hgv with
  | 0, _ => simp only [applyGen2, vDot]; omega
  | 1, _ => simp only [applyGen2, vDot]; omega
  | 2, _ => simp only [applyGen2, vDot, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  | 3, _ =>
    unfold isEvenSum at hu hv; dsimp only at hu hv; simp only [applyGen2, vDot]
    let a0 := u0 + u1 + u2 + u3; let a1 := u0 + u1 - u2 - u3; let a2 := u0 - u1 + u2 - u3; let a3 := u0 - u1 - u2 + u3
    let b0 := v0 + v1 + v2 + v3; let b1 := v0 + v1 - v2 - v3; let b2 := v0 - v1 + v2 - v3; let b3 := v0 - v1 - v2 + v3
    have ha0 : 2 * (a0 / 2) = a0 := by omega
    have ha1 : 2 * (a1 / 2) = a1 := by omega
    have ha2 : 2 * (a2 / 2) = a2 := by omega
    have ha3 : 2 * (a3 / 2) = a3 := by omega
    have hb0 : 2 * (b0 / 2) = b0 := by omega
    have hb1 : 2 * (b1 / 2) = b1 := by omega
    have hb2 : 2 * (b2 / 2) = b2 := by omega
    have hb3 : 2 * (b3 / 2) = b3 := by omega
    have hmul : ∀ x y : Int, 4 * ((x / 2) * (y / 2)) = (2 * (x / 2)) * (2 * (y / 2)) := by
      intro x y
      have h1 : (2 * (x / 2)) * (2 * (y / 2)) = 2 * ((x / 2) * (2 * (y / 2))) := Int.mul_assoc 2 (x / 2) (2 * (y / 2))
      have h2 : (x / 2) * (2 * (y / 2)) = 2 * ((x / 2) * (y / 2)) := by
        rw [← Int.mul_assoc, Int.mul_comm (x / 2) 2, Int.mul_assoc]
      rw [h1, h2, ← Int.mul_assoc 2 2]; rfl
    have h4lhs : 4 * (a0 / 2 * (b0 / 2) + a1 / 2 * (b1 / 2) + a2 / 2 * (b2 / 2) + a3 / 2 * (b3 / 2)) =
        a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 := by
      simp only [Int.mul_add, hmul, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
    have h4rhs : a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 = 4 * (u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3) := by
      dsimp only [a0, a1, a2, a3, b0, b1, b2, b3]
      simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]; omega
    change a0 / 2 * (b0 / 2) + a1 / 2 * (b1 / 2) + a2 / 2 * (b2 / 2) + a3 / 2 * (b3 / 2) = u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3
    omega

private def gp0Blk0 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 3 2) 5) (cond (Nat.ble 6 m) 4 7)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 6 9) 8) (cond (Nat.ble 1 m) 1 0)))
private def gs0Blk0 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp0Blk1 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 19 18) 17) (cond (Nat.ble 6 m) 16 15)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 14 13) 12) (cond (Nat.ble 1 m) 10 11)))
private def gs0Blk1 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (-1) (-1)) (-1)) (cond (Nat.ble 6 m) (-1) (-1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (-1) (-1)) (-1)) (cond (Nat.ble 1 m) (-1) (-1))))
private def gp0Blk2 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 26 27) 28) (cond (Nat.ble 6 m) 29 22)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 23 24) 25) (cond (Nat.ble 1 m) 21 20)))
private def gs0Blk2 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp0Blk3 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 36 37) 38) (cond (Nat.ble 6 m) 39 32)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 33 34) 35) (cond (Nat.ble 1 m) 31 30)))
private def gs0Blk3 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp0Blk4 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 107 109) 108) (cond (Nat.ble 6 m) 106 105)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 102 104) 103) (cond (Nat.ble 1 m) 101 100)))
private def gs0Blk4 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp0Blk5 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 117 119) 118) (cond (Nat.ble 6 m) 112 116)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 115 114) 113) (cond (Nat.ble 1 m) 111 110)))
private def gs0Blk5 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp0Blk6 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 88 87) 89) (cond (Nat.ble 6 m) 86 84)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 83 82) 85) (cond (Nat.ble 1 m) 81 80)))
private def gs0Blk6 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp0Blk7 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 98 97) 99) (cond (Nat.ble 6 m) 96 94)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 93 92) 95) (cond (Nat.ble 1 m) 91 90)))
private def gs0Blk7 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp0Blk8 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 67 69) 68) (cond (Nat.ble 6 m) 66 62)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 65 64) 63) (cond (Nat.ble 1 m) 61 60)))
private def gs0Blk8 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp0Blk9 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 77 79) 78) (cond (Nat.ble 6 m) 76 72)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 75 74) 73) (cond (Nat.ble 1 m) 71 70)))
private def gs0Blk9 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp0Blk10 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 48 47) 49) (cond (Nat.ble 6 m) 46 45)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 43 42) 44) (cond (Nat.ble 1 m) 41 40)))
private def gs0Blk10 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp0Blk11 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 58 57) 59) (cond (Nat.ble 6 m) 55 54)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 53 52) 56) (cond (Nat.ble 1 m) 51 50)))
private def gs0Blk11 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def genP0Nat (k : Nat) : Nat := let q := k / 10; let m := k % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (gp0Blk11 m) (gp0Blk10 m)) (gp0Blk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (gp0Blk8 m) (gp0Blk7 m)) (gp0Blk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (gp0Blk5 m) (gp0Blk4 m)) (gp0Blk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (gp0Blk2 m) (gp0Blk1 m)) (gp0Blk0 m))))
private def genS0Int (k : Nat) : Int := let q := k / 10; let m := k % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (gs0Blk11 m) (gs0Blk10 m)) (gs0Blk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (gs0Blk8 m) (gs0Blk7 m)) (gs0Blk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (gs0Blk5 m) (gs0Blk4 m)) (gs0Blk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (gs0Blk2 m) (gs0Blk1 m)) (gs0Blk0 m))))
private def gp1Blk0 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 85 84) 82) (cond (Nat.ble 6 m) 86 88)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 87 83) 89) (cond (Nat.ble 1 m) 81 80)))
private def gs1Blk0 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp1Blk1 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 98 97) 95) (cond (Nat.ble 6 m) 94 99)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 93 96) 92) (cond (Nat.ble 1 m) 90 91)))
private def gs1Blk1 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (-1) (-1)) (-1)) (cond (Nat.ble 6 m) (-1) (-1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (-1) (-1)) (-1)) (cond (Nat.ble 1 m) (-1) (-1))))
private def gp1Blk2 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 104 105) 107) (cond (Nat.ble 6 m) 108 102)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 106 103) 109) (cond (Nat.ble 1 m) 101 100)))
private def gs1Blk2 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp1Blk3 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 116 114) 117) (cond (Nat.ble 6 m) 118 112)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 113 115) 119) (cond (Nat.ble 1 m) 111 110)))
private def gs1Blk3 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp1Blk4 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 65 63) 66) (cond (Nat.ble 6 m) 69 68)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 64 67) 62) (cond (Nat.ble 1 m) 61 60)))
private def gs1Blk4 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp1Blk5 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 77 79) 78) (cond (Nat.ble 6 m) 72 75)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 74 76) 73) (cond (Nat.ble 1 m) 70 71)))
private def gs1Blk5 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (-1) (-1)) (-1)) (cond (Nat.ble 6 m) (-1) (-1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (-1) (-1)) (-1)) (cond (Nat.ble 1 m) (-1) (-1))))
private def gp1Blk6 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 44 43) 45) (cond (Nat.ble 6 m) 49 47)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 46 42) 48) (cond (Nat.ble 1 m) 41 40)))
private def gs1Blk6 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp1Blk7 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 56 55) 53) (cond (Nat.ble 6 m) 59 57)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 52 54) 58) (cond (Nat.ble 1 m) 51 50)))
private def gs1Blk7 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp1Blk8 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 26 23) 27) (cond (Nat.ble 6 m) 29 24)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 28 22) 25) (cond (Nat.ble 1 m) 21 20)))
private def gs1Blk8 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp1Blk9 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 38 35) 39) (cond (Nat.ble 6 m) 37 32)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 36 34) 33) (cond (Nat.ble 1 m) 30 31)))
private def gs1Blk9 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (-1) (-1)) (-1)) (cond (Nat.ble 6 m) (-1) (-1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (-1) (-1)) (-1)) (cond (Nat.ble 1 m) (-1) (-1))))
private def gp1Blk10 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 3 2) 4) (cond (Nat.ble 6 m) 9 8)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 6 5) 7) (cond (Nat.ble 1 m) 1 0)))
private def gs1Blk10 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp1Blk11 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 17 16) 13) (cond (Nat.ble 6 m) 18 12)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 15 14) 19) (cond (Nat.ble 1 m) 11 10)))
private def gs1Blk11 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def genP1Nat (k : Nat) : Nat := let q := k / 10; let m := k % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (gp1Blk11 m) (gp1Blk10 m)) (gp1Blk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (gp1Blk8 m) (gp1Blk7 m)) (gp1Blk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (gp1Blk5 m) (gp1Blk4 m)) (gp1Blk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (gp1Blk2 m) (gp1Blk1 m)) (gp1Blk0 m))))
private def genS1Int (k : Nat) : Int := let q := k / 10; let m := k % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (gs1Blk11 m) (gs1Blk10 m)) (gs1Blk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (gs1Blk8 m) (gs1Blk7 m)) (gs1Blk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (gs1Blk5 m) (gs1Blk4 m)) (gs1Blk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (gs1Blk2 m) (gs1Blk1 m)) (gs1Blk0 m))))
private def gp2Blk0 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 17 16) 12) (cond (Nat.ble 6 m) 13 19)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 18 14) 15) (cond (Nat.ble 1 m) 10 11)))
private def gs2Blk0 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (-1) (-1)) (-1)) (cond (Nat.ble 6 m) (-1) (-1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (-1) (-1)) (-1)) (cond (Nat.ble 1 m) (-1) (-1))))
private def gp2Blk1 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 5 4) 9) (cond (Nat.ble 6 m) 8 2)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 3 6) 7) (cond (Nat.ble 1 m) 0 1)))
private def gs2Blk1 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (-1) (-1)) (-1)) (cond (Nat.ble 6 m) (-1) (-1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (-1) (-1)) (-1)) (cond (Nat.ble 1 m) (-1) (-1))))
private def gp2Blk2 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 29 24) 27) (cond (Nat.ble 6 m) 22 25)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 28 23) 26) (cond (Nat.ble 1 m) 21 20)))
private def gs2Blk2 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp2Blk3 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 39 34) 37) (cond (Nat.ble 6 m) 32 35)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 38 33) 36) (cond (Nat.ble 1 m) 31 30)))
private def gs2Blk3 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp2Blk4 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 55 52) 53) (cond (Nat.ble 6 m) 58 57)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 54 59) 56) (cond (Nat.ble 1 m) 50 51)))
private def gs2Blk4 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (-1) (-1)) (-1)) (cond (Nat.ble 6 m) (-1) (-1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (-1) (-1)) (-1)) (cond (Nat.ble 1 m) (-1) (-1))))
private def gp2Blk5 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 43 46) 45) (cond (Nat.ble 6 m) 42 49)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 44 47) 48) (cond (Nat.ble 1 m) 40 41)))
private def gs2Blk5 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (-1) (-1)) (-1)) (cond (Nat.ble 6 m) (-1) (-1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (-1) (-1)) (-1)) (cond (Nat.ble 1 m) (-1) (-1))))
private def gp2Blk6 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 69 68) 64) (cond (Nat.ble 6 m) 66 62)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 67 63) 65) (cond (Nat.ble 1 m) 61 60)))
private def gs2Blk6 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp2Blk7 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 79 78) 74) (cond (Nat.ble 6 m) 76 72)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 77 73) 75) (cond (Nat.ble 1 m) 71 70)))
private def gs2Blk7 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp2Blk8 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 94 92) 96) (cond (Nat.ble 6 m) 97 93)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 99 95) 98) (cond (Nat.ble 1 m) 90 91)))
private def gs2Blk8 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (-1) (-1)) (-1)) (cond (Nat.ble 6 m) (-1) (-1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (-1) (-1)) (-1)) (cond (Nat.ble 1 m) (-1) (-1))))
private def gp2Blk9 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 84 82) 86) (cond (Nat.ble 6 m) 87 83)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 89 85) 88) (cond (Nat.ble 1 m) 80 81)))
private def gs2Blk9 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (-1) (-1)) (-1)) (cond (Nat.ble 6 m) (-1) (-1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (-1) (-1)) (-1)) (cond (Nat.ble 1 m) (-1) (-1))))
private def gp2Blk10 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 109 108) 103) (cond (Nat.ble 6 m) 106 105)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 102 107) 104) (cond (Nat.ble 1 m) 101 100)))
private def gs2Blk10 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp2Blk11 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 119 118) 115) (cond (Nat.ble 6 m) 112 117)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 114 113) 116) (cond (Nat.ble 1 m) 111 110)))
private def gs2Blk11 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def genP2Nat (k : Nat) : Nat := let q := k / 10; let m := k % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (gp2Blk11 m) (gp2Blk10 m)) (gp2Blk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (gp2Blk8 m) (gp2Blk7 m)) (gp2Blk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (gp2Blk5 m) (gp2Blk4 m)) (gp2Blk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (gp2Blk2 m) (gp2Blk1 m)) (gp2Blk0 m))))
private def genS2Int (k : Nat) : Int := let q := k / 10; let m := k % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (gs2Blk11 m) (gs2Blk10 m)) (gs2Blk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (gs2Blk8 m) (gs2Blk7 m)) (gs2Blk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (gs2Blk5 m) (gs2Blk4 m)) (gs2Blk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (gs2Blk2 m) (gs2Blk1 m)) (gs2Blk0 m))))
private def gp3Blk0 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 9 7) 8) (cond (Nat.ble 6 m) 6 5)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 3 4) 2) (cond (Nat.ble 1 m) 1 0)))
private def gs3Blk0 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp3Blk1 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 29 28) 27) (cond (Nat.ble 6 m) 26 25)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 24 23) 22) (cond (Nat.ble 1 m) 21 20)))
private def gs3Blk1 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp3Blk2 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 19 18) 17) (cond (Nat.ble 6 m) 16 15)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 14 13) 12) (cond (Nat.ble 1 m) 11 10)))
private def gs3Blk2 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp3Blk3 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 38 39) 37) (cond (Nat.ble 6 m) 36 35)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 34 32) 33) (cond (Nat.ble 1 m) 31 30)))
private def gs3Blk3 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp3Blk4 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 48 49) 47) (cond (Nat.ble 6 m) 46 44)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 45 43) 42) (cond (Nat.ble 1 m) 41 40)))
private def gs3Blk4 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp3Blk5 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 69 68) 67) (cond (Nat.ble 6 m) 66 65)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 64 63) 62) (cond (Nat.ble 1 m) 61 60)))
private def gs3Blk5 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp3Blk6 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 59 58) 57) (cond (Nat.ble 6 m) 56 55)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 54 53) 52) (cond (Nat.ble 1 m) 51 50)))
private def gs3Blk6 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp3Blk7 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 79 77) 78) (cond (Nat.ble 6 m) 76 75)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 74 72) 73) (cond (Nat.ble 1 m) 71 70)))
private def gs3Blk7 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp3Blk8 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 88 89) 87) (cond (Nat.ble 6 m) 85 86)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 84 83) 82) (cond (Nat.ble 1 m) 81 80)))
private def gs3Blk8 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp3Blk9 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 109 108) 107) (cond (Nat.ble 6 m) 106 105)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 104 103) 102) (cond (Nat.ble 1 m) 101 100)))
private def gs3Blk9 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp3Blk10 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 99 98) 97) (cond (Nat.ble 6 m) 96 95)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 94 93) 92) (cond (Nat.ble 1 m) 91 90)))
private def gs3Blk10 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def gp3Blk11 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 119 117) 118) (cond (Nat.ble 6 m) 116 115)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 114 112) 113) (cond (Nat.ble 1 m) 111 110)))
private def gs3Blk11 (m : Nat) : Int := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1) (1)) (1)) (cond (Nat.ble 6 m) (1) (1))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1) (1)) (1)) (cond (Nat.ble 1 m) (1) (1))))
private def genP3Nat (k : Nat) : Nat := let q := k / 10; let m := k % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (gp3Blk11 m) (gp3Blk10 m)) (gp3Blk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (gp3Blk8 m) (gp3Blk7 m)) (gp3Blk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (gp3Blk5 m) (gp3Blk4 m)) (gp3Blk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (gp3Blk2 m) (gp3Blk1 m)) (gp3Blk0 m))))
private def genS3Int (k : Nat) : Int := let q := k / 10; let m := k % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (gs3Blk11 m) (gs3Blk10 m)) (gs3Blk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (gs3Blk8 m) (gs3Blk7 m)) (gs3Blk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (gs3Blk5 m) (gs3Blk4 m)) (gs3Blk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (gs3Blk2 m) (gs3Blk1 m)) (gs3Blk0 m))))
def genPNat (g k : Nat) : Nat := match g with | 0 => genP0Nat k | 1 => genP1Nat k | 2 => genP2Nat k | _ => genP3Nat k
def genSgnInt (g k : Nat) : Int := match g with | 0 => genS0Int k | 1 => genS1Int k | 2 => genS2Int k | _ => genS3Int k
private theorem genPNat_lt_chk : allNat 4 (fun g => all120 (fun k => Nat.ble (genPNat g k) 119)) = true := rfl
theorem genPNat_lt (g : Fin 4) (k : Fin 120) : genPNat g.val k.val < 120 := by
  have h := Nat.le_of_ble_eq_true (all120_true (allNat_true genPNat_lt_chk g.val g.isLt) k.val k.isLt); omega
def genP (g : Fin 4) (k : Fin 120) : Fin 120 := ⟨genPNat g.val k.val, genPNat_lt g k⟩
def genSgn (g : Fin 4) (k : Fin 120) : Int := genSgnInt g.val k.val
private theorem genSgn_pm_chk : allNat 4 (fun g => all120 (fun k => let s := genSgnInt g k; s == 1 || s == -1)) = true := rfl
theorem genSgn_pm (g : Fin 4) (k : Fin 120) : genSgn g k = 1 ∨ genSgn g k = -1 := by
  have h := all120_true (allNat_true genSgn_pm_chk g.val g.isLt) k.val k.isLt
  simp only [Bool.or_eq_true, beq_iff_eq] at h; exact h

-- Pure O(4) 4-even + 3-odd signed 25-orbit classifier (zero collisions across all 14,400 pairs!)
def sigKey (ea ma eb mb : Vec4) : Int :=
  let s0 := vDot ma ma + vDot mb mb; let s1 := vDot ma mb
  let eab := vDot ea eb; let maeb := vDot ma eb; let mbea := vDot mb ea
  s0 * 1000000 + (s1 + 20) * 10000 + (eab * eab) * 100 + (maeb * maeb + mbea * mbea)
def oddSgnVal (ea ma eb mb : Vec4) : Int :=
  let x1 := vDot ea eb
  if x1 != 0 then intSign x1 else
  let x2 := vDot ma eb * vDot mb ea
  if x2 != 0 then intSign x2 else
  intSign (vDot ma ea * vDot mb eb)
def oidOfNatKey (k : Nat) : Nat := (cond (Nat.ble 12150102 k) (cond (Nat.ble 12210110 k) (cond (Nat.ble 12230118 k) (cond (Nat.ble 12250102 k) (cond (Nat.ble 12260400 k) 10 22) (cond (Nat.ble 12240008 k) 16 17)) (cond (Nat.ble 12220400 k) (cond (Nat.ble 12230102 k) 23 12) 19)) (cond (Nat.ble 12170118 k) (cond (Nat.ble 12190110 k) (cond (Nat.ble 12200008 k) 14 20) (cond (Nat.ble 12180400 k) 11 18)) (cond (Nat.ble 12160008 k) (cond (Nat.ble 12170102 k) 21 15) 24))) (cond (Nat.ble 8180004 k) (cond (Nat.ble 8210102 k) (cond (Nat.ble 8230110 k) (cond (Nat.ble 12140400 k) 13 6) (cond (Nat.ble 8220004 k) 25 8)) (cond (Nat.ble 8190102 k) (cond (Nat.ble 8200404 k) 2 9) 25)) (cond (Nat.ble 4210102 k) (cond (Nat.ble 4220408 k) (cond (Nat.ble 8170110 k) 7 0) 4) (cond (Nat.ble 4190102 k) (cond (Nat.ble 4200000 k) 3 5) 1))))
def orbFlipOfOid (o : Nat) : Int := (cond (Nat.ble 13 o) (cond (Nat.ble 19 o) (cond (Nat.ble 22 o) (cond (Nat.ble 24 o) (cond (Nat.ble 25 o) (0) (1)) (cond (Nat.ble 23 o) (1) (1))) (cond (Nat.ble 20 o) (cond (Nat.ble 21 o) (1) (1)) (1))) (cond (Nat.ble 16 o) (cond (Nat.ble 17 o) (cond (Nat.ble 18 o) (1) (1)) (-1)) (cond (Nat.ble 14 o) (cond (Nat.ble 15 o) (-1) (-1)) (1)))) (cond (Nat.ble 6 o) (cond (Nat.ble 9 o) (cond (Nat.ble 11 o) (cond (Nat.ble 12 o) (1) (1)) (cond (Nat.ble 10 o) (1) (1))) (cond (Nat.ble 7 o) (cond (Nat.ble 8 o) (1) (1)) (1))) (cond (Nat.ble 3 o) (cond (Nat.ble 4 o) (cond (Nat.ble 5 o) (1) (1)) (1)) (cond (Nat.ble 1 o) (cond (Nat.ble 2 o) (1) (1)) (1)))))
def signedOidNat (r c : Nat) : Nat := let p := emElem r; let q := emElem c; oidOfNatKey (sigKey p.1 p.2 q.1 q.2).toNat
def signedSgnInt (r c : Nat) : Int :=
  let p := emElem r; let q := emElem c
  orbFlipOfOid (oidOfNatKey (sigKey p.1 p.2 q.1 q.2).toNat) * oddSgnVal p.1 p.2 q.1 q.2

private theorem oidOfNatKey_lt26 (k : Nat) : oidOfNatKey k < 26 := by
  unfold oidOfNatKey; repeat' apply cond_lt
  all_goals decide
theorem signedOidNat_lt26 (r c : Fin 120) : signedOidNat r.val c.val < 26 := oidOfNatKey_lt26 _

theorem sigKey_symm (ea ma eb mb : Vec4) : sigKey ea ma eb mb = sigKey eb mb ea ma := by
  unfold sigKey; dsimp only
  rw [Int.add_comm (vDot ma ma) (vDot mb mb), vDot_comm ma mb, vDot_comm ea eb, Int.add_comm (vDot ma eb * vDot ma eb)]
theorem oddSgnVal_symm (ea ma eb mb : Vec4) : oddSgnVal ea ma eb mb = oddSgnVal eb mb ea ma := by
  unfold oddSgnVal
  rw [vDot_comm ea eb, Int.mul_comm (vDot ma eb) (vDot mb ea), Int.mul_comm (vDot ma ea) (vDot mb eb)]
theorem signedOid_symm (r c : Fin 120) : signedOidNat r.val c.val = signedOidNat c.val r.val := by
  unfold signedOidNat; dsimp only; rw [sigKey_symm]
theorem signedSgn_symm (r c : Fin 120) : signedSgnInt r.val c.val = signedSgnInt c.val r.val := by
  unfold signedSgnInt; dsimp only; rw [sigKey_symm, oddSgnVal_symm]

private theorem emElem_even_chk : all120 (fun k => isEvenSumB (emElem k).1 && isEvenSumB (emElem k).2) = true := rfl
theorem emElem_even (k : Fin 120) : isEvenSum (emElem k.val).1 ∧ isEvenSum (emElem k.val).2 := by
  have h := all120_true emElem_even_chk k.val k.isLt; simp only [Bool.and_eq_true, isEvenSumB, beq_iff_eq] at h; exact h
private theorem genP_matches_action_chk :
    allNat 4 (fun g => all120 (fun k => applyGenB120Signed g (b120Elem k) == some (b120Elem (genPNat g k), genSgnInt g k))) = true := rfl
theorem genP_matches_action (g : Fin 4) (k : Fin 120) :
    applyGenB120Signed g.val (b120Elem k.val) = some (b120Elem (genP g k).val, genSgn g k) :=
  beq_iff_eq.mp (all120_true (allNat_true genP_matches_action_chk g.val g.isLt) k.val k.isLt)
private theorem genP_em_action_chk :
    allNat 4 (fun g => all120 (fun k =>
      let (e, m) := emElem k; let (e', m') := emElem (genPNat g k)
      (m' == applyGen2 g m) && (e' == vScale (genSgnInt g k) (applyGen2 g e)))) = true := rfl
theorem genP_em_action (g : Fin 4) (k : Fin 120) :
    (emElem (genP g k).val).2 = applyGen2 g.val (emElem k.val).2 ∧
    (emElem (genP g k).val).1 = vScale (genSgn g k) (applyGen2 g.val (emElem k.val).1) := by
  have h := all120_true (allNat_true genP_em_action_chk g.val g.isLt) k.val k.isLt
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h

theorem sigKey_wf4_inv (g : Fin 4) (r c : Fin 120) :
    sigKey (emElem (genP g r).val).1 (emElem (genP g r).val).2 (emElem (genP g c).val).1 (emElem (genP g c).val).2 =
    sigKey (emElem r.val).1 (emElem r.val).2 (emElem c.val).1 (emElem c.val).2 := by
  have ⟨hmr, her⟩ := genP_em_action g r; have ⟨hmc, hec⟩ := genP_em_action g c
  have ⟨herEv, hmrEv⟩ := emElem_even r; have ⟨hecEv, hmcEv⟩ := emElem_even c
  have hsr := genSgn_pm g r; have hsc := genSgn_pm g c
  unfold sigKey; dsimp only; rw [hmr, hmc, her, hec]
  simp only [vDot_scale_left, vDot_scale_right, vDot_applyGen2 g _ _ hmrEv hmrEv, vDot_applyGen2 g _ _ hmcEv hmcEv,
    vDot_applyGen2 g _ _ hmrEv hmcEv, vDot_applyGen2 g _ _ herEv hecEv, vDot_applyGen2 g _ _ hmrEv hecEv, vDot_applyGen2 g _ _ hmcEv herEv]
  have h1 : (genSgn g c * (genSgn g r * vDot (emElem r.val).1 (emElem c.val).1)) * (genSgn g c * (genSgn g r * vDot (emElem r.val).1 (emElem c.val).1)) =
      vDot (emElem r.val).1 (emElem c.val).1 * vDot (emElem r.val).1 (emElem c.val).1 := by
    rcases hsr with hr | hr <;> rcases hsc with hc | hc <;> rw [hr, hc] <;> simp [Int.neg_mul, Int.mul_neg]
  have h2 : (genSgn g c * vDot (emElem r.val).2 (emElem c.val).1) * (genSgn g c * vDot (emElem r.val).2 (emElem c.val).1) =
      vDot (emElem r.val).2 (emElem c.val).1 * vDot (emElem r.val).2 (emElem c.val).1 := by
    rcases hsc with hc | hc <;> rw [hc] <;> simp [Int.neg_mul, Int.mul_neg]
  have h3 : (genSgn g r * vDot (emElem c.val).2 (emElem r.val).1) * (genSgn g r * vDot (emElem c.val).2 (emElem r.val).1) =
      vDot (emElem c.val).2 (emElem r.val).1 * vDot (emElem c.val).2 (emElem r.val).1 := by
    rcases hsr with hr | hr <;> rw [hr] <;> simp [Int.neg_mul, Int.mul_neg]
  rw [h1, h2, h3]
theorem signedOid_wf4_inv (g : Fin 4) (r c : Fin 120) :
    signedOidNat (genP g r).val (genP g c).val = signedOidNat r.val c.val := by
  unfold signedOidNat; dsimp only; rw [sigKey_wf4_inv]
theorem oddSgnVal_wf4_inv (g : Fin 4) (r c : Fin 120) :
    oddSgnVal (emElem (genP g r).val).1 (emElem (genP g r).val).2 (emElem (genP g c).val).1 (emElem (genP g c).val).2 =
    (genSgn g r * genSgn g c) * oddSgnVal (emElem r.val).1 (emElem r.val).2 (emElem c.val).1 (emElem c.val).2 := by
  have ⟨hmr, her⟩ := genP_em_action g r; have ⟨hmc, hec⟩ := genP_em_action g c
  have ⟨herEv, hmrEv⟩ := emElem_even r; have ⟨hecEv, hmcEv⟩ := emElem_even c
  have hsr := genSgn_pm g r; have hsc := genSgn_pm g c; have hsp := prod_pm _ _ hsr hsc
  unfold oddSgnVal; dsimp only; rw [hmr, hmc, her, hec]
  simp only [vDot_scale_left, vDot_scale_right, vDot_applyGen2 g _ _ herEv hecEv, vDot_applyGen2 g _ _ hmrEv hecEv,
    vDot_applyGen2 g _ _ hmcEv herEv, vDot_applyGen2 g _ _ hmrEv herEv, vDot_applyGen2 g _ _ hmcEv hecEv]
  have e1 : genSgn g c * (genSgn g r * vDot (emElem r.val).1 (emElem c.val).1) = (genSgn g r * genSgn g c) * vDot (emElem r.val).1 (emElem c.val).1 := by
    rw [← Int.mul_assoc, Int.mul_comm (genSgn g c) (genSgn g r)]
  have e2 : (genSgn g c * vDot (emElem r.val).2 (emElem c.val).1) * (genSgn g r * vDot (emElem c.val).2 (emElem r.val).1) = (genSgn g r * genSgn g c) * (vDot (emElem r.val).2 (emElem c.val).1 * vDot (emElem c.val).2 (emElem r.val).1) := by
    rcases hsr with hr | hr <;> rcases hsc with hc | hc <;> rw [hr, hc] <;> simp [Int.neg_mul, Int.mul_neg]
  have e3 : (genSgn g r * vDot (emElem r.val).2 (emElem r.val).1) * (genSgn g c * vDot (emElem c.val).2 (emElem c.val).1) = (genSgn g r * genSgn g c) * (vDot (emElem r.val).2 (emElem r.val).1 * vDot (emElem c.val).2 (emElem c.val).1) := by
    rcases hsr with hr | hr <;> rcases hsc with hc | hc <;> rw [hr, hc] <;> simp [Int.neg_mul, Int.mul_neg]
  rw [e1, e2, e3, mul_pm_ne_zero _ _ hsp, mul_pm_ne_zero _ _ hsp]
  cases (vDot (emElem r.val).1 (emElem c.val).1 != 0)
  · simp only [Bool.false_eq_true, ite_false]
    cases (vDot (emElem r.val).2 (emElem c.val).1 * vDot (emElem c.val).2 (emElem r.val).1 != 0)
    · simp only [Bool.false_eq_true, ite_false]; exact intSign_mul_pm _ _ hsp
    · simp only [ite_true]; exact intSign_mul_pm _ _ hsp
  · simp only [ite_true]; exact intSign_mul_pm _ _ hsp
theorem signedSgn_wf4_inv (g : Fin 4) (r c : Fin 120) :
    signedSgnInt (genP g r).val (genP g c).val = (genSgn g r * genSgn g c) * signedSgnInt r.val c.val := by
  unfold signedSgnInt; dsimp only; rw [sigKey_wf4_inv, oddSgnVal_wf4_inv]
  rw [← Int.mul_assoc, Int.mul_comm (orbFlipOfOid _) (genSgn g r * genSgn g c), Int.mul_assoc]

def orbRepNat (o : Nat) : Nat × Nat := (cond (Nat.ble 12 o) (cond (Nat.ble 18 o) (cond (Nat.ble 21 o) (cond (Nat.ble 23 o) (cond (Nat.ble 24 o) (2, 59) (2, 57)) (cond (Nat.ble 22 o) (2, 56) (2, 52))) (cond (Nat.ble 19 o) (cond (Nat.ble 20 o) (2, 47) (2, 44)) (2, 43))) (cond (Nat.ble 15 o) (cond (Nat.ble 16 o) (cond (Nat.ble 17 o) (2, 42) (2, 15)) (2, 14)) (cond (Nat.ble 13 o) (cond (Nat.ble 14 o) (2, 12) (2, 9)) (2, 6)))) (cond (Nat.ble 6 o) (cond (Nat.ble 9 o) (cond (Nat.ble 10 o) (cond (Nat.ble 11 o) (2, 3) (2, 2)) (0, 47)) (cond (Nat.ble 7 o) (cond (Nat.ble 8 o) (0, 44) (0, 43)) (0, 42))) (cond (Nat.ble 3 o) (cond (Nat.ble 4 o) (cond (Nat.ble 5 o) (0, 41) (0, 40)) (0, 10)) (cond (Nat.ble 1 o) (cond (Nat.ble 2 o) (0, 2) (0, 1)) (0, 0)))))
private theorem orbRepNat_lt_chk : allNat 25 (fun o => Nat.ble (orbRepNat o).1 119 && Nat.ble (orbRepNat o).2 119 && (signedOidNat (orbRepNat o).1 (orbRepNat o).2 == o) && (signedSgnInt (orbRepNat o).1 (orbRepNat o).2 == 1)) = true := rfl
theorem orbRepNat_props (o : Nat) (ho : o < 25) :
    (orbRepNat o).1 < 120 ∧ (orbRepNat o).2 < 120 ∧ signedOidNat (orbRepNat o).1 (orbRepNat o).2 = o ∧ signedSgnInt (orbRepNat o).1 (orbRepNat o).2 = 1 := by
  have h := allNat_true orbRepNat_lt_chk o ho; simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨by have := Nat.le_of_ble_eq_true h.1.1.1; omega, by have := Nat.le_of_ble_eq_true h.1.1.2; omega, h.1.2, h.2⟩
def orbRep (o : Fin 25) : Fin 120 × Fin 120 :=
  (⟨(orbRepNat o.val).1, (orbRepNat_props o.val o.isLt).1⟩, ⟨(orbRepNat o.val).2, (orbRepNat_props o.val o.isLt).2.1⟩)

-- 2-stage explicit signed W(F_4) generator-word transitivity (120 Stage-1 + 240 Stage-2 = 360 checks)
def applyWordNat : List Nat → Nat → Nat | [], k => k | g :: tl, k => applyWordNat tl (genPNat g k)
def applyWordSgnNat : List Nat → Nat → Int | [], _ => 1 | g :: tl, k => genSgnInt g k * applyWordSgnNat tl (genPNat g k)
def applyWord : List (Fin 4) → Fin 120 → Fin 120 | [], k => k | g :: tl, k => applyWord tl (genP g k)
def applyWordSgn : List (Fin 4) → Fin 120 → Int | [], _ => 1 | g :: tl, k => genSgn g k * applyWordSgn tl (genP g k)
private theorem applyWord_val (wd : List (Fin 4)) (k : Fin 120) : (applyWord wd k).val = applyWordNat (wd.map Fin.val) k.val := by
  induction wd generalizing k with | nil => rfl | cons g tl ih => simp only [applyWord, applyWordNat, List.map_cons]; exact ih (genP g k)
private theorem applyWordSgn_eq (wd : List (Fin 4)) (k : Fin 120) : applyWordSgn wd k = applyWordSgnNat (wd.map Fin.val) k.val := by
  induction wd generalizing k with | nil => rfl | cons g tl ih => simp only [applyWordSgn, applyWordSgnNat, List.map_cons]; rw [ih (genP g k)]; rfl
theorem applyWordSgn_pm (wd : List (Fin 4)) (k : Fin 120) : applyWordSgn wd k = 1 ∨ applyWordSgn wd k = -1 := by
  induction wd generalizing k with | nil => left; rfl | cons g tl ih => exact prod_pm _ _ (genSgn_pm g k) (ih (genP g k))

private def w1Blk0 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [⟨0, by decide⟩]) [⟨3, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 6 m) [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩] [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩]) []) (cond (Nat.ble 1 m) [⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩] [])))
private def w1Blk1 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩] [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]) [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 6 m) [⟨2, by decide⟩, ⟨0, by decide⟩] [⟨2, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]) [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 1 m) [⟨2, by decide⟩] [⟨0, by decide⟩, ⟨2, by decide⟩])))
private def w1Blk2 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩] [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 6 m) [⟨1, by decide⟩, ⟨1, by decide⟩] [⟨3, by decide⟩, ⟨2, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]) [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩]) (cond (Nat.ble 1 m) [⟨3, by decide⟩, ⟨2, by decide⟩] [⟨1, by decide⟩, ⟨1, by decide⟩])))
private def w1Blk3 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]) (cond (Nat.ble 6 m) [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩] [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 1 m) [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩])))
private def w1Blk4 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩] [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩]) [⟨0, by decide⟩, ⟨1, by decide⟩]) (cond (Nat.ble 6 m) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩] [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩] [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 1 m) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩] [⟨0, by decide⟩, ⟨1, by decide⟩])))
private def w1Blk5 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩] [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩]) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 6 m) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩] [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩] [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]) [⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]) (cond (Nat.ble 1 m) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩])))
private def w1Blk6 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩] [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩]) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩]) (cond (Nat.ble 6 m) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩] [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩] [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩]) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]) (cond (Nat.ble 1 m) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩] [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩])))
private def w1Blk7 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩] [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]) [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]) (cond (Nat.ble 6 m) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]) [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 1 m) [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩])))
private def w1Blk8 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩] [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩]) [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 6 m) [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩] [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩] [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩]) [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩]) (cond (Nat.ble 1 m) [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩] [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩])))
private def w1Blk9 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] [⟨3, by decide⟩, ⟨1, by decide⟩]) [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]) (cond (Nat.ble 6 m) [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩] [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]) [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 1 m) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩] [⟨3, by decide⟩, ⟨1, by decide⟩])))
private def w1Blk10 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] [⟨1, by decide⟩]) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]) (cond (Nat.ble 6 m) [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩] [⟨1, by decide⟩, ⟨0, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩] [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]) [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 1 m) [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩] [⟨1, by decide⟩])))
private def w1Blk11 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩] [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩]) [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 6 m) [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩] [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨1, by decide⟩, ⟨2, by decide⟩] [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩]) [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩]) (cond (Nat.ble 1 m) [⟨1, by decide⟩, ⟨2, by decide⟩] [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩])))
def word1 (r : Nat) : List (Fin 4) := let q := r / 10; let m := r % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (w1Blk11 m) (w1Blk10 m)) (w1Blk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (w1Blk8 m) (w1Blk7 m)) (w1Blk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (w1Blk5 m) (w1Blk4 m)) (w1Blk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (w1Blk2 m) (w1Blk1 m)) (w1Blk0 m))))
private def w2InBlk0 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false) ([⟨0, by decide⟩], false)) ([⟨3, by decide⟩, ⟨0, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) ([], false)) (cond (Nat.ble 1 m) ([], false) ([], false))))
private def w2InBlk1 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨0, by decide⟩], false) ([⟨0, by decide⟩], false)) ([⟨0, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨0, by decide⟩], false) ([⟨0, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨0, by decide⟩], false) ([⟨0, by decide⟩], false)) ([⟨0, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨0, by decide⟩], false) ([], false))))
private def w2InBlk2 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨3, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩], false) ([⟨3, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩], false)) ([⟨3, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨3, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩], false) ([⟨3, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨3, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩], false) ([⟨3, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩], false)) ([⟨3, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨3, by decide⟩, ⟨0, by decide⟩], false) ([⟨3, by decide⟩], false))))
private def w2InBlk3 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], true) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩], false))))
private def w2InBlk4 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], false)) ([], false)) (cond (Nat.ble 6 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨3, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([], false) ([], false)) ([], false)) (cond (Nat.ble 1 m) ([], false) ([], false))))
private def w2InBlk5 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], false)) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false)) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], true) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], true))))
private def w2InBlk6 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false) ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false)) ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩], true) ([⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], true))))
private def w2InBlk7 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], false) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩], false)) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩], false) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], false) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], false)) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], false) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], false))))
private def w2InBlk8 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], false)) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩], true) ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], true))))
private def w2InBlk9 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false) ([⟨3, by decide⟩, ⟨0, by decide⟩], false)) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩], false) ([⟨3, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨3, by decide⟩, ⟨0, by decide⟩], false) ([⟨3, by decide⟩, ⟨0, by decide⟩], false)) ([⟨3, by decide⟩, ⟨0, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨3, by decide⟩, ⟨0, by decide⟩], false) ([⟨3, by decide⟩, ⟨0, by decide⟩], false))))
private def w2InBlk10 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨0, by decide⟩], false)) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨0, by decide⟩, ⟨3, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨0, by decide⟩], false) ([⟨0, by decide⟩], false)) ([⟨0, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨0, by decide⟩], false) ([⟨0, by decide⟩], false))))
private def w2InBlk11 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false)) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false) ([⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], true) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], true))))
def w2In (c : Nat) : List (Fin 4) × Bool := let q := c / 10; let m := c % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (w2InBlk11 m) (w2InBlk10 m)) (w2InBlk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (w2InBlk8 m) (w2InBlk7 m)) (w2InBlk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (w2InBlk5 m) (w2InBlk4 m)) (w2InBlk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (w2InBlk2 m) (w2InBlk1 m)) (w2InBlk0 m))))
private def w2OutBlk0 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false)) ([⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩], true)) (cond (Nat.ble 6 m) ([], false) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩], true))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨3, by decide⟩], false) ([], false)) ([], false)) (cond (Nat.ble 1 m) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], true) ([], true))))
private def w2OutBlk1 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩], false)) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨2, by decide⟩, ⟨0, by decide⟩], true) ([], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], false)) ([], false)) (cond (Nat.ble 1 m) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false))))
private def w2OutBlk2 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], true) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false)) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], true) ([⟨3, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨3, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false)) ([⟨3, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false))))
private def w2OutBlk3 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], true)) ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], true)) (cond (Nat.ble 6 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], true) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], true)) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false))))
private def w2OutBlk4 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], false)) ([], false)) (cond (Nat.ble 6 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨3, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([], false) ([], false)) ([], false)) (cond (Nat.ble 1 m) ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩], true) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], true))))
private def w2OutBlk5 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], false)) ([], false)) (cond (Nat.ble 6 m) ([], false) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩], true))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], true) ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], true)) ([], false)) (cond (Nat.ble 1 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], true) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩], true))))
private def w2OutBlk6 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨3, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false)) ([⟨3, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨3, by decide⟩], false) ([⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩], true))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], true) ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], true)) ([⟨3, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], true) ([⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩], true))))
private def w2OutBlk7 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], true)) ([⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], true)) (cond (Nat.ble 6 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], true))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], true) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], false)) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], true) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], true))))
private def w2OutBlk8 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], false)) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], false) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], true))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], true) ([⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], true)) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], true) ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], true))))
private def w2OutBlk9 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false)) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], true) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], true)) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], true) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], true))))
private def w2OutBlk10 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩], false)) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩], true) ([⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩], true))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], true) ([⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩], true)) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩], true) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], true))))
private def w2OutBlk11 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], false)) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], true) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], true))))
def w2Out (c : Nat) : List (Fin 4) × Bool := let q := c / 10; let m := c % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (w2OutBlk11 m) (w2OutBlk10 m)) (w2OutBlk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (w2OutBlk8 m) (w2OutBlk7 m)) (w2OutBlk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (w2OutBlk5 m) (w2OutBlk4 m)) (w2OutBlk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (w2OutBlk2 m) (w2OutBlk1 m)) (w2OutBlk0 m))))

private theorem stage1_chk : all120 (fun r => let u := applyWordNat ((word1 r).map Fin.val) r; u == 0 || u == 2) = true := rfl
theorem stage1_to_base (r : Fin 120) : applyWord (word1 r.val) r = ⟨0, by decide⟩ ∨ applyWord (word1 r.val) r = ⟨2, by decide⟩ := by
  have h := all120_true stage1_chk r.val r.isLt; simp only [Bool.or_eq_true, beq_iff_eq] at h
  rw [← applyWord_val] at h; rcases h with h0 | h2
  · left; exact Fin.ext h0
  · right; exact Fin.ext h2
private theorem stage2_in_chk : all120 (fun c =>
    if signedOidNat 0 c < 25 then
      let rep := orbRepNat (signedOidNat 0 c)
      if (w2In c).2 then (applyWordNat ((w2In c).1.map Fin.val) c == rep.1) && (applyWordNat ((w2In c).1.map Fin.val) 0 == rep.2)
      else (applyWordNat ((w2In c).1.map Fin.val) 0 == rep.1) && (applyWordNat ((w2In c).1.map Fin.val) c == rep.2)
    else
      (applyWordSgnNat ((w2In c).1.map Fin.val) 0 * applyWordSgnNat ((w2In c).1.map Fin.val) c == -1) &&
      (applyWordNat ((w2In c).1.map Fin.val) 0 == 0) && (applyWordNat ((w2In c).1.map Fin.val) c == c)) = true := rfl
private theorem stage2_out_chk : all120 (fun c =>
    if signedOidNat 2 c < 25 then
      let rep := orbRepNat (signedOidNat 2 c)
      if (w2Out c).2 then (applyWordNat ((w2Out c).1.map Fin.val) c == rep.1) && (applyWordNat ((w2Out c).1.map Fin.val) 2 == rep.2)
      else (applyWordNat ((w2Out c).1.map Fin.val) 2 == rep.1) && (applyWordNat ((w2Out c).1.map Fin.val) c == rep.2)
    else
      (applyWordSgnNat ((w2Out c).1.map Fin.val) 2 * applyWordSgnNat ((w2Out c).1.map Fin.val) c == -1) &&
      (applyWordNat ((w2Out c).1.map Fin.val) 2 == 2) && (applyWordNat ((w2Out c).1.map Fin.val) c == c)) = true := rfl

-- 25-dim signed W(F_4) commutant algebra (Vec25) & exact balanced sparse structure constants
structure Vec25 where
  f0 : Int
  f1 : Int
  f2 : Int
  f3 : Int
  f4 : Int
  f5 : Int
  f6 : Int
  f7 : Int
  f8 : Int
  f9 : Int
  f10 : Int
  f11 : Int
  f12 : Int
  f13 : Int
  f14 : Int
  f15 : Int
  f16 : Int
  f17 : Int
  f18 : Int
  f19 : Int
  f20 : Int
  f21 : Int
  f22 : Int
  f23 : Int
  f24 : Int
  deriving DecidableEq
def v2fn (v : Vec25) (o : Nat) : Int := (cond (Nat.ble 13 o) (cond (Nat.ble 19 o) (cond (Nat.ble 22 o) (cond (Nat.ble 24 o) (cond (Nat.ble 25 o) (0 : Int) v.f24) (cond (Nat.ble 23 o) v.f23 v.f22)) (cond (Nat.ble 20 o) (cond (Nat.ble 21 o) v.f21 v.f20) v.f19)) (cond (Nat.ble 16 o) (cond (Nat.ble 17 o) (cond (Nat.ble 18 o) v.f18 v.f17) v.f16) (cond (Nat.ble 14 o) (cond (Nat.ble 15 o) v.f15 v.f14) v.f13))) (cond (Nat.ble 6 o) (cond (Nat.ble 9 o) (cond (Nat.ble 11 o) (cond (Nat.ble 12 o) v.f12 v.f11) (cond (Nat.ble 10 o) v.f10 v.f9)) (cond (Nat.ble 7 o) (cond (Nat.ble 8 o) v.f8 v.f7) v.f6)) (cond (Nat.ble 3 o) (cond (Nat.ble 4 o) (cond (Nat.ble 5 o) v.f5 v.f4) v.f3) (cond (Nat.ble 1 o) (cond (Nat.ble 2 o) v.f2 v.f1) v.f0))))
def zero25V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def id25V : Vec25 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def pIn24V : Vec25 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def scale25V (s : Int) (v : Vec25) : Vec25 := ⟨Int.mul s v.f0, Int.mul s v.f1, Int.mul s v.f2, Int.mul s v.f3, Int.mul s v.f4, Int.mul s v.f5, Int.mul s v.f6, Int.mul s v.f7, Int.mul s v.f8, Int.mul s v.f9, Int.mul s v.f10, Int.mul s v.f11, Int.mul s v.f12, Int.mul s v.f13, Int.mul s v.f14, Int.mul s v.f15, Int.mul s v.f16, Int.mul s v.f17, Int.mul s v.f18, Int.mul s v.f19, Int.mul s v.f20, Int.mul s v.f21, Int.mul s v.f22, Int.mul s v.f23, Int.mul s v.f24⟩
def add25V (a b : Vec25) : Vec25 := ⟨Int.add a.f0 b.f0, Int.add a.f1 b.f1, Int.add a.f2 b.f2, Int.add a.f3 b.f3, Int.add a.f4 b.f4, Int.add a.f5 b.f5, Int.add a.f6 b.f6, Int.add a.f7 b.f7, Int.add a.f8 b.f8, Int.add a.f9 b.f9, Int.add a.f10 b.f10, Int.add a.f11 b.f11, Int.add a.f12 b.f12, Int.add a.f13 b.f13, Int.add a.f14 b.f14, Int.add a.f15 b.f15, Int.add a.f16 b.f16, Int.add a.f17 b.f17, Int.add a.f18 b.f18, Int.add a.f19 b.f19, Int.add a.f20 b.f20, Int.add a.f21 b.f21, Int.add a.f22 b.f22, Int.add a.f23 b.f23, Int.add a.f24 b.f24⟩

private def mulO0 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.mul a.f0 b.f0) (Int.mul a.f1 b.f1)) (Int.add (Int.mul (8) (Int.mul a.f2 b.f2)) (Int.add (Int.mul (6) (Int.mul a.f3 b.f3)) (Int.mul (8) (Int.mul a.f4 b.f4))))) (Int.add (Int.add (Int.mul (8) (Int.mul a.f5 b.f5)) (Int.mul (8) (Int.mul a.f6 b.f6))) (Int.add (Int.mul (8) (Int.mul a.f7 b.f7)) (Int.add (Int.mul (24) (Int.mul a.f8 b.f8)) (Int.mul (24) (Int.mul a.f9 b.f9))))))
private def mulO1 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.mul a.f0 b.f1) (Int.mul a.f1 b.f0)) (Int.add (Int.mul (8) (Int.mul a.f2 b.f2)) (Int.add (Int.mul (-6) (Int.mul a.f3 b.f3)) (Int.mul (8) (Int.mul a.f4 b.f5))))) (Int.add (Int.add (Int.mul (8) (Int.mul a.f5 b.f4)) (Int.mul (8) (Int.mul a.f6 b.f7))) (Int.add (Int.mul (8) (Int.mul a.f7 b.f6)) (Int.add (Int.mul (24) (Int.mul a.f8 b.f9)) (Int.mul (24) (Int.mul a.f9 b.f8))))))
private def mulO2 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul a.f0 b.f2) (Int.mul a.f1 b.f2)) (Int.add (Int.mul a.f2 b.f10) (Int.mul (3) (Int.mul a.f2 b.f11)))) (Int.add (Int.add (Int.mul (3) (Int.mul a.f2 b.f12)) (Int.mul a.f2 b.f13)) (Int.add (Int.mul a.f4 b.f6) (Int.mul a.f4 b.f7)))) (Int.add (Int.add (Int.add (Int.mul (3) (Int.mul a.f4 b.f8)) (Int.mul (3) (Int.mul a.f4 b.f9))) (Int.add (Int.mul a.f5 b.f6) (Int.mul a.f5 b.f7))) (Int.add (Int.add (Int.mul (3) (Int.mul a.f5 b.f8)) (Int.mul (3) (Int.mul a.f5 b.f9))) (Int.add (Int.mul a.f6 b.f17) (Int.add (Int.mul a.f6 b.f18) (Int.mul (3) (Int.mul a.f6 b.f19))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul (3) (Int.mul a.f6 b.f20)) (Int.mul a.f7 b.f17)) (Int.add (Int.mul a.f7 b.f18) (Int.mul (3) (Int.mul a.f7 b.f19)))) (Int.add (Int.add (Int.mul (3) (Int.mul a.f7 b.f20)) (Int.mul (3) (Int.mul a.f8 b.f19))) (Int.add (Int.mul (3) (Int.mul a.f8 b.f20)) (Int.mul (6) (Int.mul a.f8 b.f21))))) (Int.add (Int.add (Int.add (Int.mul (3) (Int.mul a.f8 b.f22)) (Int.mul (6) (Int.mul a.f8 b.f23))) (Int.add (Int.mul (3) (Int.mul a.f8 b.f24)) (Int.mul (3) (Int.mul a.f9 b.f19)))) (Int.add (Int.add (Int.mul (3) (Int.mul a.f9 b.f20)) (Int.mul (6) (Int.mul a.f9 b.f21))) (Int.add (Int.mul (3) (Int.mul a.f9 b.f22)) (Int.add (Int.mul (6) (Int.mul a.f9 b.f23)) (Int.mul (3) (Int.mul a.f9 b.f24))))))))
private def mulO3 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.mul a.f0 b.f3) (Int.neg (Int.mul a.f1 b.f3))) (Int.add (Int.mul a.f3 b.f0) (Int.add (Int.neg (Int.mul a.f3 b.f1)) (Int.mul (4) (Int.mul a.f3 b.f3))))) (Int.add (Int.add (Int.mul (4) (Int.mul a.f4 b.f4)) (Int.mul (-4) (Int.mul a.f4 b.f5))) (Int.add (Int.mul (-4) (Int.mul a.f5 b.f4)) (Int.add (Int.mul (4) (Int.mul a.f5 b.f5)) (Int.mul (-4) (Int.mul a.f6 b.f8)))))) (Int.add (Int.add (Int.add (Int.mul (4) (Int.mul a.f6 b.f9)) (Int.mul (4) (Int.mul a.f7 b.f8))) (Int.add (Int.mul (-4) (Int.mul a.f7 b.f9)) (Int.add (Int.mul (-4) (Int.mul a.f8 b.f6)) (Int.mul (4) (Int.mul a.f8 b.f7))))) (Int.add (Int.add (Int.mul (8) (Int.mul a.f8 b.f8)) (Int.add (Int.mul (-8) (Int.mul a.f8 b.f9)) (Int.mul (4) (Int.mul a.f9 b.f6)))) (Int.add (Int.mul (-4) (Int.mul a.f9 b.f7)) (Int.add (Int.mul (-8) (Int.mul a.f9 b.f8)) (Int.mul (8) (Int.mul a.f9 b.f9)))))))
private def mulO4 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.mul a.f0 b.f4) (Int.add (Int.mul a.f1 b.f5) (Int.mul a.f2 b.f6))) (Int.add (Int.add (Int.mul a.f2 b.f7) (Int.mul (3) (Int.mul a.f2 b.f8))) (Int.add (Int.mul (3) (Int.mul a.f2 b.f9)) (Int.mul (3) (Int.mul a.f3 b.f4))))) (Int.add (Int.add (Int.add (Int.mul (-3) (Int.mul a.f3 b.f5)) (Int.mul a.f4 b.f0)) (Int.add (Int.mul (3) (Int.mul a.f4 b.f3)) (Int.mul (3) (Int.mul a.f4 b.f4)))) (Int.add (Int.add (Int.neg (Int.mul a.f4 b.f5)) (Int.mul a.f5 b.f1)) (Int.add (Int.mul (-3) (Int.mul a.f5 b.f3)) (Int.neg (Int.mul a.f5 b.f4)))))) (Int.add (Int.add (Int.add (Int.mul (3) (Int.mul a.f5 b.f5)) (Int.add (Int.mul a.f6 b.f2) (Int.neg (Int.mul a.f6 b.f6)))) (Int.add (Int.add (Int.mul (3) (Int.mul a.f6 b.f8)) (Int.mul a.f7 b.f2)) (Int.add (Int.neg (Int.mul a.f7 b.f7)) (Int.mul (3) (Int.mul a.f7 b.f9))))) (Int.add (Int.add (Int.add (Int.mul (3) (Int.mul a.f8 b.f2)) (Int.mul (3) (Int.mul a.f8 b.f6))) (Int.add (Int.mul (-3) (Int.mul a.f8 b.f8)) (Int.mul (6) (Int.mul a.f8 b.f9)))) (Int.add (Int.add (Int.mul (3) (Int.mul a.f9 b.f2)) (Int.mul (3) (Int.mul a.f9 b.f7))) (Int.add (Int.mul (6) (Int.mul a.f9 b.f8)) (Int.mul (-3) (Int.mul a.f9 b.f9)))))))
private def mulO5 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.mul a.f0 b.f5) (Int.add (Int.mul a.f1 b.f4) (Int.mul a.f2 b.f6))) (Int.add (Int.add (Int.mul a.f2 b.f7) (Int.mul (3) (Int.mul a.f2 b.f8))) (Int.add (Int.mul (3) (Int.mul a.f2 b.f9)) (Int.mul (-3) (Int.mul a.f3 b.f4))))) (Int.add (Int.add (Int.add (Int.mul (3) (Int.mul a.f3 b.f5)) (Int.mul a.f4 b.f1)) (Int.add (Int.mul (-3) (Int.mul a.f4 b.f3)) (Int.neg (Int.mul a.f4 b.f4)))) (Int.add (Int.add (Int.mul (3) (Int.mul a.f4 b.f5)) (Int.mul a.f5 b.f0)) (Int.add (Int.mul (3) (Int.mul a.f5 b.f3)) (Int.mul (3) (Int.mul a.f5 b.f4)))))) (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f5 b.f5)) (Int.add (Int.mul a.f6 b.f2) (Int.neg (Int.mul a.f6 b.f7)))) (Int.add (Int.add (Int.mul (3) (Int.mul a.f6 b.f9)) (Int.mul a.f7 b.f2)) (Int.add (Int.neg (Int.mul a.f7 b.f6)) (Int.mul (3) (Int.mul a.f7 b.f8))))) (Int.add (Int.add (Int.add (Int.mul (3) (Int.mul a.f8 b.f2)) (Int.mul (3) (Int.mul a.f8 b.f7))) (Int.add (Int.mul (6) (Int.mul a.f8 b.f8)) (Int.mul (-3) (Int.mul a.f8 b.f9)))) (Int.add (Int.add (Int.mul (3) (Int.mul a.f9 b.f2)) (Int.mul (3) (Int.mul a.f9 b.f6))) (Int.add (Int.mul (-3) (Int.mul a.f9 b.f8)) (Int.mul (6) (Int.mul a.f9 b.f9)))))))
private def mulO6 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul a.f0 b.f6) (Int.mul a.f1 b.f7)) (Int.add (Int.mul a.f2 b.f17) (Int.mul a.f2 b.f18))) (Int.add (Int.add (Int.mul (3) (Int.mul a.f2 b.f19)) (Int.mul (3) (Int.mul a.f2 b.f20))) (Int.add (Int.mul (-3) (Int.mul a.f3 b.f8)) (Int.mul (3) (Int.mul a.f3 b.f9))))) (Int.add (Int.add (Int.add (Int.mul a.f4 b.f2) (Int.neg (Int.mul a.f4 b.f6))) (Int.add (Int.mul (3) (Int.mul a.f4 b.f8)) (Int.mul a.f5 b.f2))) (Int.add (Int.add (Int.neg (Int.mul a.f5 b.f7)) (Int.mul (3) (Int.mul a.f5 b.f9))) (Int.add (Int.mul a.f6 b.f10) (Int.add (Int.mul (-3) (Int.mul a.f6 b.f16)) (Int.neg (Int.mul a.f6 b.f17))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul (3) (Int.mul a.f6 b.f22)) (Int.mul a.f7 b.f13)) (Int.add (Int.mul (3) (Int.mul a.f7 b.f15)) (Int.neg (Int.mul a.f7 b.f18)))) (Int.add (Int.add (Int.mul (3) (Int.mul a.f7 b.f24)) (Int.mul (3) (Int.mul a.f8 b.f12))) (Int.add (Int.mul (-6) (Int.mul a.f8 b.f14)) (Int.mul (3) (Int.mul a.f8 b.f16))))) (Int.add (Int.add (Int.add (Int.mul (-3) (Int.mul a.f8 b.f19)) (Int.mul (3) (Int.mul a.f8 b.f20))) (Int.add (Int.mul (6) (Int.mul a.f8 b.f23)) (Int.mul (3) (Int.mul a.f9 b.f11)))) (Int.add (Int.add (Int.mul (6) (Int.mul a.f9 b.f14)) (Int.mul (-3) (Int.mul a.f9 b.f15))) (Int.add (Int.mul (3) (Int.mul a.f9 b.f19)) (Int.add (Int.mul (-3) (Int.mul a.f9 b.f20)) (Int.mul (6) (Int.mul a.f9 b.f21))))))))
private def mulO7 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul a.f0 b.f7) (Int.mul a.f1 b.f6)) (Int.add (Int.mul a.f2 b.f17) (Int.mul a.f2 b.f18))) (Int.add (Int.add (Int.mul (3) (Int.mul a.f2 b.f19)) (Int.mul (3) (Int.mul a.f2 b.f20))) (Int.add (Int.mul (3) (Int.mul a.f3 b.f8)) (Int.mul (-3) (Int.mul a.f3 b.f9))))) (Int.add (Int.add (Int.add (Int.mul a.f4 b.f2) (Int.neg (Int.mul a.f4 b.f7))) (Int.add (Int.mul (3) (Int.mul a.f4 b.f9)) (Int.mul a.f5 b.f2))) (Int.add (Int.add (Int.neg (Int.mul a.f5 b.f6)) (Int.mul (3) (Int.mul a.f5 b.f8))) (Int.add (Int.mul a.f6 b.f13) (Int.add (Int.mul (3) (Int.mul a.f6 b.f15)) (Int.neg (Int.mul a.f6 b.f18))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul (3) (Int.mul a.f6 b.f24)) (Int.mul a.f7 b.f10)) (Int.add (Int.mul (-3) (Int.mul a.f7 b.f16)) (Int.neg (Int.mul a.f7 b.f17)))) (Int.add (Int.add (Int.mul (3) (Int.mul a.f7 b.f22)) (Int.mul (3) (Int.mul a.f8 b.f11))) (Int.add (Int.mul (6) (Int.mul a.f8 b.f14)) (Int.mul (-3) (Int.mul a.f8 b.f15))))) (Int.add (Int.add (Int.add (Int.mul (3) (Int.mul a.f8 b.f19)) (Int.mul (-3) (Int.mul a.f8 b.f20))) (Int.add (Int.mul (6) (Int.mul a.f8 b.f21)) (Int.mul (3) (Int.mul a.f9 b.f12)))) (Int.add (Int.add (Int.mul (-6) (Int.mul a.f9 b.f14)) (Int.mul (3) (Int.mul a.f9 b.f16))) (Int.add (Int.mul (-3) (Int.mul a.f9 b.f19)) (Int.add (Int.mul (3) (Int.mul a.f9 b.f20)) (Int.mul (6) (Int.mul a.f9 b.f23))))))))
private def mulO8 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul a.f0 b.f8) (Int.add (Int.mul a.f1 b.f9) (Int.mul a.f2 b.f19))) (Int.add (Int.mul a.f2 b.f20) (Int.add (Int.mul (2) (Int.mul a.f2 b.f21)) (Int.mul a.f2 b.f22)))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f2 b.f23)) (Int.add (Int.mul a.f2 b.f24) (Int.neg (Int.mul a.f3 b.f6)))) (Int.add (Int.add (Int.mul a.f3 b.f7) (Int.mul (2) (Int.mul a.f3 b.f8))) (Int.add (Int.mul (-2) (Int.mul a.f3 b.f9)) (Int.mul a.f4 b.f2))))) (Int.add (Int.add (Int.add (Int.mul a.f4 b.f6) (Int.add (Int.neg (Int.mul a.f4 b.f8)) (Int.mul (2) (Int.mul a.f4 b.f9)))) (Int.add (Int.add (Int.mul a.f5 b.f2) (Int.mul a.f5 b.f7)) (Int.add (Int.mul (2) (Int.mul a.f5 b.f8)) (Int.neg (Int.mul a.f5 b.f9))))) (Int.add (Int.add (Int.mul a.f6 b.f12) (Int.add (Int.mul (-2) (Int.mul a.f6 b.f14)) (Int.mul a.f6 b.f16))) (Int.add (Int.add (Int.neg (Int.mul a.f6 b.f19)) (Int.mul a.f6 b.f20)) (Int.add (Int.mul (2) (Int.mul a.f6 b.f23)) (Int.mul a.f7 b.f11)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f7 b.f14)) (Int.add (Int.neg (Int.mul a.f7 b.f15)) (Int.mul a.f7 b.f19))) (Int.add (Int.neg (Int.mul a.f7 b.f20)) (Int.add (Int.mul (2) (Int.mul a.f7 b.f21)) (Int.mul a.f8 b.f10)))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f8 b.f11)) (Int.add (Int.mul (4) (Int.mul a.f8 b.f14)) (Int.mul (-2) (Int.mul a.f8 b.f15)))) (Int.add (Int.add (Int.mul (-3) (Int.mul a.f8 b.f16)) (Int.mul a.f8 b.f18)) (Int.add (Int.mul (4) (Int.mul a.f8 b.f19)) (Int.mul (2) (Int.mul a.f8 b.f21)))))) (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f8 b.f22)) (Int.add (Int.mul (-2) (Int.mul a.f8 b.f23)) (Int.neg (Int.mul a.f8 b.f24)))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f9 b.f12)) (Int.mul a.f9 b.f13)) (Int.add (Int.mul (-4) (Int.mul a.f9 b.f14)) (Int.mul (3) (Int.mul a.f9 b.f15))))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f9 b.f16)) (Int.add (Int.mul a.f9 b.f17) (Int.mul (4) (Int.mul a.f9 b.f20)))) (Int.add (Int.add (Int.mul (-2) (Int.mul a.f9 b.f21)) (Int.neg (Int.mul a.f9 b.f22))) (Int.add (Int.mul (2) (Int.mul a.f9 b.f23)) (Int.mul (2) (Int.mul a.f9 b.f24))))))))
private def mulO9 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul a.f0 b.f9) (Int.add (Int.mul a.f1 b.f8) (Int.mul a.f2 b.f19))) (Int.add (Int.mul a.f2 b.f20) (Int.add (Int.mul (2) (Int.mul a.f2 b.f21)) (Int.mul a.f2 b.f22)))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f2 b.f23)) (Int.add (Int.mul a.f2 b.f24) (Int.mul a.f3 b.f6))) (Int.add (Int.add (Int.neg (Int.mul a.f3 b.f7)) (Int.mul (-2) (Int.mul a.f3 b.f8))) (Int.add (Int.mul (2) (Int.mul a.f3 b.f9)) (Int.mul a.f4 b.f2))))) (Int.add (Int.add (Int.add (Int.mul a.f4 b.f7) (Int.add (Int.mul (2) (Int.mul a.f4 b.f8)) (Int.neg (Int.mul a.f4 b.f9)))) (Int.add (Int.add (Int.mul a.f5 b.f2) (Int.mul a.f5 b.f6)) (Int.add (Int.neg (Int.mul a.f5 b.f8)) (Int.mul (2) (Int.mul a.f5 b.f9))))) (Int.add (Int.add (Int.mul a.f6 b.f11) (Int.add (Int.mul (2) (Int.mul a.f6 b.f14)) (Int.neg (Int.mul a.f6 b.f15)))) (Int.add (Int.add (Int.mul a.f6 b.f19) (Int.neg (Int.mul a.f6 b.f20))) (Int.add (Int.mul (2) (Int.mul a.f6 b.f21)) (Int.mul a.f7 b.f12)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul (-2) (Int.mul a.f7 b.f14)) (Int.add (Int.mul a.f7 b.f16) (Int.neg (Int.mul a.f7 b.f19)))) (Int.add (Int.mul a.f7 b.f20) (Int.add (Int.mul (2) (Int.mul a.f7 b.f23)) (Int.mul (2) (Int.mul a.f8 b.f12))))) (Int.add (Int.add (Int.mul a.f8 b.f13) (Int.add (Int.mul (-4) (Int.mul a.f8 b.f14)) (Int.mul (3) (Int.mul a.f8 b.f15)))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f8 b.f16)) (Int.mul a.f8 b.f17)) (Int.add (Int.mul (4) (Int.mul a.f8 b.f20)) (Int.mul (-2) (Int.mul a.f8 b.f21)))))) (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f8 b.f22)) (Int.add (Int.mul (2) (Int.mul a.f8 b.f23)) (Int.mul (2) (Int.mul a.f8 b.f24)))) (Int.add (Int.add (Int.mul a.f9 b.f10) (Int.mul (2) (Int.mul a.f9 b.f11))) (Int.add (Int.mul (4) (Int.mul a.f9 b.f14)) (Int.mul (-2) (Int.mul a.f9 b.f15))))) (Int.add (Int.add (Int.mul (-3) (Int.mul a.f9 b.f16)) (Int.add (Int.mul a.f9 b.f18) (Int.mul (4) (Int.mul a.f9 b.f19)))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f9 b.f21)) (Int.mul (2) (Int.mul a.f9 b.f22))) (Int.add (Int.mul (-2) (Int.mul a.f9 b.f23)) (Int.neg (Int.mul a.f9 b.f24))))))))
private def mulO10 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f2 b.f2)) (Int.mul (2) (Int.mul a.f6 b.f6))) (Int.add (Int.mul (2) (Int.mul a.f7 b.f7)) (Int.add (Int.mul (6) (Int.mul a.f8 b.f8)) (Int.mul (6) (Int.mul a.f9 b.f9))))) (Int.add (Int.add (Int.mul a.f10 b.f10) (Int.mul (3) (Int.mul a.f11 b.f11))) (Int.add (Int.mul (3) (Int.mul a.f12 b.f12)) (Int.add (Int.mul a.f13 b.f13) (Int.mul (12) (Int.mul a.f14 b.f14)))))) (Int.add (Int.add (Int.add (Int.mul (6) (Int.mul a.f15 b.f15)) (Int.mul (6) (Int.mul a.f16 b.f16))) (Int.add (Int.mul (2) (Int.mul a.f17 b.f17)) (Int.add (Int.mul (2) (Int.mul a.f18 b.f18)) (Int.mul (12) (Int.mul a.f19 b.f19))))) (Int.add (Int.add (Int.mul (12) (Int.mul a.f20 b.f20)) (Int.mul (12) (Int.mul a.f21 b.f21))) (Int.add (Int.mul (6) (Int.mul a.f22 b.f22)) (Int.add (Int.mul (12) (Int.mul a.f23 b.f23)) (Int.mul (6) (Int.mul a.f24 b.f24)))))))
private def mulO11 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f2 b.f2)) (Int.mul (2) (Int.mul a.f6 b.f9))) (Int.add (Int.mul (2) (Int.mul a.f7 b.f8)) (Int.add (Int.mul (2) (Int.mul a.f8 b.f7)) (Int.mul (4) (Int.mul a.f8 b.f8))))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f9 b.f6)) (Int.mul (4) (Int.mul a.f9 b.f9))) (Int.add (Int.mul a.f10 b.f11) (Int.add (Int.mul a.f11 b.f10) (Int.mul (2) (Int.mul a.f11 b.f11)))))) (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f12 b.f12)) (Int.mul a.f12 b.f13)) (Int.add (Int.mul a.f13 b.f12) (Int.add (Int.mul (4) (Int.mul a.f14 b.f14)) (Int.mul (-4) (Int.mul a.f14 b.f15))))) (Int.add (Int.add (Int.mul (-4) (Int.mul a.f14 b.f16)) (Int.mul (-4) (Int.mul a.f15 b.f14))) (Int.add (Int.mul (2) (Int.mul a.f15 b.f16)) (Int.add (Int.mul (-4) (Int.mul a.f16 b.f14)) (Int.mul (2) (Int.mul a.f16 b.f15))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f17 b.f20)) (Int.mul (2) (Int.mul a.f18 b.f19))) (Int.add (Int.mul (2) (Int.mul a.f19 b.f18)) (Int.add (Int.mul (4) (Int.mul a.f19 b.f19)) (Int.mul (4) (Int.mul a.f19 b.f21))))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f19 b.f22)) (Int.mul (2) (Int.mul a.f20 b.f17))) (Int.add (Int.mul (4) (Int.mul a.f20 b.f20)) (Int.add (Int.mul (4) (Int.mul a.f20 b.f23)) (Int.mul (2) (Int.mul a.f20 b.f24)))))) (Int.add (Int.add (Int.add (Int.mul (4) (Int.mul a.f21 b.f19)) (Int.mul (4) (Int.mul a.f21 b.f21))) (Int.add (Int.mul (4) (Int.mul a.f21 b.f22)) (Int.add (Int.mul (2) (Int.mul a.f22 b.f19)) (Int.mul (4) (Int.mul a.f22 b.f21))))) (Int.add (Int.add (Int.mul (4) (Int.mul a.f23 b.f20)) (Int.mul (4) (Int.mul a.f23 b.f23))) (Int.add (Int.mul (4) (Int.mul a.f23 b.f24)) (Int.add (Int.mul (2) (Int.mul a.f24 b.f20)) (Int.mul (4) (Int.mul a.f24 b.f23))))))))
private def mulO12 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f2 b.f2)) (Int.mul (2) (Int.mul a.f6 b.f8))) (Int.add (Int.mul (2) (Int.mul a.f7 b.f9)) (Int.add (Int.mul (2) (Int.mul a.f8 b.f6)) (Int.mul (4) (Int.mul a.f8 b.f9))))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f9 b.f7)) (Int.mul (4) (Int.mul a.f9 b.f8))) (Int.add (Int.mul a.f10 b.f12) (Int.add (Int.mul (2) (Int.mul a.f11 b.f12)) (Int.mul a.f11 b.f13))))) (Int.add (Int.add (Int.add (Int.mul a.f12 b.f10) (Int.mul (2) (Int.mul a.f12 b.f11))) (Int.add (Int.mul a.f13 b.f11) (Int.add (Int.mul (-4) (Int.mul a.f14 b.f14)) (Int.mul (4) (Int.mul a.f14 b.f15))))) (Int.add (Int.add (Int.mul (4) (Int.mul a.f14 b.f16)) (Int.mul (4) (Int.mul a.f15 b.f14))) (Int.add (Int.mul (-2) (Int.mul a.f15 b.f15)) (Int.add (Int.mul (4) (Int.mul a.f16 b.f14)) (Int.mul (-2) (Int.mul a.f16 b.f16))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f17 b.f19)) (Int.mul (2) (Int.mul a.f18 b.f20))) (Int.add (Int.mul (2) (Int.mul a.f19 b.f17)) (Int.add (Int.mul (4) (Int.mul a.f19 b.f20)) (Int.mul (4) (Int.mul a.f19 b.f23))))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f19 b.f24)) (Int.mul (2) (Int.mul a.f20 b.f18))) (Int.add (Int.mul (4) (Int.mul a.f20 b.f19)) (Int.add (Int.mul (4) (Int.mul a.f20 b.f21)) (Int.mul (2) (Int.mul a.f20 b.f22)))))) (Int.add (Int.add (Int.add (Int.mul (4) (Int.mul a.f21 b.f20)) (Int.mul (4) (Int.mul a.f21 b.f23))) (Int.add (Int.mul (4) (Int.mul a.f21 b.f24)) (Int.add (Int.mul (2) (Int.mul a.f22 b.f20)) (Int.mul (4) (Int.mul a.f22 b.f23))))) (Int.add (Int.add (Int.mul (4) (Int.mul a.f23 b.f19)) (Int.mul (4) (Int.mul a.f23 b.f21))) (Int.add (Int.mul (4) (Int.mul a.f23 b.f22)) (Int.add (Int.mul (2) (Int.mul a.f24 b.f19)) (Int.mul (4) (Int.mul a.f24 b.f21))))))))
private def mulO13 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f2 b.f2)) (Int.mul (2) (Int.mul a.f6 b.f7))) (Int.add (Int.mul (2) (Int.mul a.f7 b.f6)) (Int.add (Int.mul (6) (Int.mul a.f8 b.f9)) (Int.mul (6) (Int.mul a.f9 b.f8))))) (Int.add (Int.add (Int.mul a.f10 b.f13) (Int.mul (3) (Int.mul a.f11 b.f12))) (Int.add (Int.mul (3) (Int.mul a.f12 b.f11)) (Int.add (Int.mul a.f13 b.f10) (Int.mul (-12) (Int.mul a.f14 b.f14)))))) (Int.add (Int.add (Int.add (Int.mul (-6) (Int.mul a.f15 b.f16)) (Int.mul (-6) (Int.mul a.f16 b.f15))) (Int.add (Int.mul (2) (Int.mul a.f17 b.f18)) (Int.add (Int.mul (2) (Int.mul a.f18 b.f17)) (Int.mul (12) (Int.mul a.f19 b.f20))))) (Int.add (Int.add (Int.mul (12) (Int.mul a.f20 b.f19)) (Int.mul (12) (Int.mul a.f21 b.f23))) (Int.add (Int.mul (6) (Int.mul a.f22 b.f24)) (Int.add (Int.mul (12) (Int.mul a.f23 b.f21)) (Int.mul (6) (Int.mul a.f24 b.f22)))))))
private def mulO14 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f6 b.f8)) (Int.mul a.f6 b.f9)) (Int.add (Int.mul a.f7 b.f8) (Int.neg (Int.mul a.f7 b.f9)))) (Int.add (Int.add (Int.neg (Int.mul a.f8 b.f6)) (Int.mul a.f8 b.f7)) (Int.add (Int.mul (2) (Int.mul a.f8 b.f8)) (Int.add (Int.mul (-2) (Int.mul a.f8 b.f9)) (Int.mul a.f9 b.f6))))) (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f9 b.f7)) (Int.mul (-2) (Int.mul a.f9 b.f8))) (Int.add (Int.mul (2) (Int.mul a.f9 b.f9)) (Int.add (Int.mul a.f10 b.f14) (Int.mul a.f11 b.f14)))) (Int.add (Int.add (Int.neg (Int.mul a.f11 b.f15)) (Int.neg (Int.mul a.f11 b.f16))) (Int.add (Int.neg (Int.mul a.f12 b.f14)) (Int.add (Int.mul a.f12 b.f15) (Int.mul a.f12 b.f16)))))) (Int.add (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f13 b.f14)) (Int.mul a.f14 b.f10)) (Int.add (Int.mul a.f14 b.f11) (Int.neg (Int.mul a.f14 b.f12)))) (Int.add (Int.add (Int.neg (Int.mul a.f14 b.f13)) (Int.mul (4) (Int.mul a.f14 b.f14))) (Int.add (Int.mul (-2) (Int.mul a.f14 b.f15)) (Int.add (Int.mul (-2) (Int.mul a.f14 b.f16)) (Int.neg (Int.mul a.f15 b.f11)))))) (Int.add (Int.add (Int.add (Int.mul a.f15 b.f12) (Int.mul (-2) (Int.mul a.f15 b.f14))) (Int.add (Int.mul a.f15 b.f15) (Int.add (Int.mul a.f15 b.f16) (Int.neg (Int.mul a.f16 b.f11))))) (Int.add (Int.add (Int.mul a.f16 b.f12) (Int.mul (-2) (Int.mul a.f16 b.f14))) (Int.add (Int.mul a.f16 b.f15) (Int.add (Int.mul a.f16 b.f16) (Int.neg (Int.mul a.f17 b.f21)))))))) (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul a.f17 b.f23) (Int.mul a.f18 b.f21)) (Int.add (Int.neg (Int.mul a.f18 b.f23)) (Int.mul (2) (Int.mul a.f19 b.f19)))) (Int.add (Int.add (Int.mul (-2) (Int.mul a.f19 b.f20)) (Int.mul (2) (Int.mul a.f19 b.f21))) (Int.add (Int.mul (2) (Int.mul a.f19 b.f22)) (Int.add (Int.mul (-2) (Int.mul a.f19 b.f23)) (Int.mul (-2) (Int.mul a.f19 b.f24)))))) (Int.add (Int.add (Int.add (Int.mul (-2) (Int.mul a.f20 b.f19)) (Int.mul (2) (Int.mul a.f20 b.f20))) (Int.add (Int.mul (-2) (Int.mul a.f20 b.f21)) (Int.add (Int.mul (-2) (Int.mul a.f20 b.f22)) (Int.mul (2) (Int.mul a.f20 b.f23))))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f20 b.f24)) (Int.neg (Int.mul a.f21 b.f17))) (Int.add (Int.mul a.f21 b.f18) (Int.add (Int.mul (2) (Int.mul a.f21 b.f19)) (Int.mul (-2) (Int.mul a.f21 b.f20))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f21 b.f21)) (Int.mul a.f21 b.f22)) (Int.add (Int.mul (-2) (Int.mul a.f21 b.f23)) (Int.add (Int.neg (Int.mul a.f21 b.f24)) (Int.mul (2) (Int.mul a.f22 b.f19))))) (Int.add (Int.add (Int.mul (-2) (Int.mul a.f22 b.f20)) (Int.mul a.f22 b.f21)) (Int.add (Int.neg (Int.mul a.f22 b.f23)) (Int.add (Int.mul a.f23 b.f17) (Int.neg (Int.mul a.f23 b.f18)))))) (Int.add (Int.add (Int.add (Int.mul (-2) (Int.mul a.f23 b.f19)) (Int.mul (2) (Int.mul a.f23 b.f20))) (Int.add (Int.mul (-2) (Int.mul a.f23 b.f21)) (Int.add (Int.neg (Int.mul a.f23 b.f22)) (Int.mul (2) (Int.mul a.f23 b.f23))))) (Int.add (Int.add (Int.mul a.f23 b.f24) (Int.mul (-2) (Int.mul a.f24 b.f19))) (Int.add (Int.mul (2) (Int.mul a.f24 b.f20)) (Int.add (Int.neg (Int.mul a.f24 b.f21)) (Int.mul a.f24 b.f23))))))))
private def mulO15 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul a.f6 b.f7) (Int.add (Int.neg (Int.mul a.f6 b.f9)) (Int.mul a.f7 b.f6))) (Int.add (Int.add (Int.neg (Int.mul a.f7 b.f8)) (Int.neg (Int.mul a.f8 b.f7))) (Int.add (Int.mul (-2) (Int.mul a.f8 b.f8)) (Int.mul (3) (Int.mul a.f8 b.f9))))) (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f9 b.f6)) (Int.mul (3) (Int.mul a.f9 b.f8))) (Int.add (Int.mul (-2) (Int.mul a.f9 b.f9)) (Int.mul a.f10 b.f15))) (Int.add (Int.add (Int.mul (-2) (Int.mul a.f11 b.f14)) (Int.mul a.f11 b.f16)) (Int.add (Int.mul (2) (Int.mul a.f12 b.f14)) (Int.neg (Int.mul a.f12 b.f15)))))) (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f13 b.f16)) (Int.add (Int.mul (-2) (Int.mul a.f14 b.f11)) (Int.mul (2) (Int.mul a.f14 b.f12)))) (Int.add (Int.add (Int.mul (-4) (Int.mul a.f14 b.f14)) (Int.mul (2) (Int.mul a.f14 b.f15))) (Int.add (Int.mul (2) (Int.mul a.f14 b.f16)) (Int.mul a.f15 b.f10)))) (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f15 b.f12)) (Int.mul (2) (Int.mul a.f15 b.f14))) (Int.add (Int.mul (-2) (Int.mul a.f15 b.f16)) (Int.mul a.f16 b.f11))) (Int.add (Int.add (Int.neg (Int.mul a.f16 b.f13)) (Int.mul (2) (Int.mul a.f16 b.f14))) (Int.add (Int.mul (-2) (Int.mul a.f16 b.f15)) (Int.mul a.f17 b.f19)))))) (Int.add (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f17 b.f24)) (Int.add (Int.mul a.f18 b.f20) (Int.neg (Int.mul a.f18 b.f22)))) (Int.add (Int.add (Int.mul a.f19 b.f17) (Int.mul (-2) (Int.mul a.f19 b.f19))) (Int.add (Int.mul (2) (Int.mul a.f19 b.f20)) (Int.mul (-4) (Int.mul a.f19 b.f21))))) (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f19 b.f23)) (Int.mul a.f19 b.f24)) (Int.add (Int.mul a.f20 b.f18) (Int.mul (2) (Int.mul a.f20 b.f19)))) (Int.add (Int.add (Int.mul (-2) (Int.mul a.f20 b.f20)) (Int.mul (2) (Int.mul a.f20 b.f21))) (Int.add (Int.mul a.f20 b.f22) (Int.mul (-4) (Int.mul a.f20 b.f23)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul (-4) (Int.mul a.f21 b.f19)) (Int.mul (2) (Int.mul a.f21 b.f20))) (Int.add (Int.mul (-2) (Int.mul a.f21 b.f22)) (Int.mul (4) (Int.mul a.f21 b.f23)))) (Int.add (Int.add (Int.neg (Int.mul a.f22 b.f18)) (Int.mul a.f22 b.f20)) (Int.add (Int.mul (-2) (Int.mul a.f22 b.f21)) (Int.mul (2) (Int.mul a.f22 b.f24))))) (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f23 b.f19)) (Int.mul (-4) (Int.mul a.f23 b.f20))) (Int.add (Int.mul (4) (Int.mul a.f23 b.f21)) (Int.mul (-2) (Int.mul a.f23 b.f24)))) (Int.add (Int.add (Int.neg (Int.mul a.f24 b.f17)) (Int.mul a.f24 b.f19)) (Int.add (Int.mul (2) (Int.mul a.f24 b.f22)) (Int.mul (-2) (Int.mul a.f24 b.f23))))))))
private def mulO16 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f6 b.f6)) (Int.add (Int.mul a.f6 b.f8) (Int.neg (Int.mul a.f7 b.f7)))) (Int.add (Int.add (Int.mul a.f7 b.f9) (Int.mul a.f8 b.f6)) (Int.add (Int.mul (-3) (Int.mul a.f8 b.f8)) (Int.mul (2) (Int.mul a.f8 b.f9))))) (Int.add (Int.add (Int.add (Int.mul a.f9 b.f7) (Int.mul (2) (Int.mul a.f9 b.f8))) (Int.add (Int.mul (-3) (Int.mul a.f9 b.f9)) (Int.mul a.f10 b.f16))) (Int.add (Int.add (Int.mul (-2) (Int.mul a.f11 b.f14)) (Int.mul a.f11 b.f15)) (Int.add (Int.mul (2) (Int.mul a.f12 b.f14)) (Int.neg (Int.mul a.f12 b.f16)))))) (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f13 b.f15)) (Int.add (Int.mul (-2) (Int.mul a.f14 b.f11)) (Int.mul (2) (Int.mul a.f14 b.f12)))) (Int.add (Int.add (Int.mul (-4) (Int.mul a.f14 b.f14)) (Int.mul (2) (Int.mul a.f14 b.f15))) (Int.add (Int.mul (2) (Int.mul a.f14 b.f16)) (Int.mul a.f15 b.f11)))) (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f15 b.f13)) (Int.mul (2) (Int.mul a.f15 b.f14))) (Int.add (Int.mul (-2) (Int.mul a.f15 b.f15)) (Int.mul a.f16 b.f10))) (Int.add (Int.add (Int.neg (Int.mul a.f16 b.f12)) (Int.mul (2) (Int.mul a.f16 b.f14))) (Int.add (Int.mul (-2) (Int.mul a.f16 b.f16)) (Int.neg (Int.mul a.f17 b.f20))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul a.f17 b.f22) (Int.add (Int.neg (Int.mul a.f18 b.f19)) (Int.mul a.f18 b.f24))) (Int.add (Int.add (Int.neg (Int.mul a.f19 b.f18)) (Int.mul (-2) (Int.mul a.f19 b.f19))) (Int.add (Int.mul (2) (Int.mul a.f19 b.f20)) (Int.mul (-2) (Int.mul a.f19 b.f21))))) (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f19 b.f22)) (Int.mul (4) (Int.mul a.f19 b.f23))) (Int.add (Int.neg (Int.mul a.f20 b.f17)) (Int.mul (2) (Int.mul a.f20 b.f19)))) (Int.add (Int.add (Int.mul (-2) (Int.mul a.f20 b.f20)) (Int.mul (4) (Int.mul a.f20 b.f21))) (Int.add (Int.mul (-2) (Int.mul a.f20 b.f23)) (Int.neg (Int.mul a.f20 b.f24)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul (-2) (Int.mul a.f21 b.f19)) (Int.mul (4) (Int.mul a.f21 b.f20))) (Int.add (Int.mul (-4) (Int.mul a.f21 b.f21)) (Int.mul (2) (Int.mul a.f21 b.f24)))) (Int.add (Int.add (Int.mul a.f22 b.f17) (Int.neg (Int.mul a.f22 b.f19))) (Int.add (Int.mul (-2) (Int.mul a.f22 b.f22)) (Int.mul (2) (Int.mul a.f22 b.f23))))) (Int.add (Int.add (Int.add (Int.mul (4) (Int.mul a.f23 b.f19)) (Int.mul (-2) (Int.mul a.f23 b.f20))) (Int.add (Int.mul (2) (Int.mul a.f23 b.f22)) (Int.mul (-4) (Int.mul a.f23 b.f23)))) (Int.add (Int.add (Int.mul a.f24 b.f18) (Int.neg (Int.mul a.f24 b.f20))) (Int.add (Int.mul (2) (Int.mul a.f24 b.f21)) (Int.mul (-2) (Int.mul a.f24 b.f24))))))))
private def mulO17 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul a.f2 b.f6) (Int.mul a.f2 b.f7)) (Int.add (Int.mul a.f6 b.f2) (Int.neg (Int.mul a.f6 b.f6)))) (Int.add (Int.add (Int.mul a.f7 b.f2) (Int.neg (Int.mul a.f7 b.f7))) (Int.add (Int.mul (3) (Int.mul a.f8 b.f9)) (Int.add (Int.mul (3) (Int.mul a.f9 b.f8)) (Int.mul a.f10 b.f17))))) (Int.add (Int.add (Int.add (Int.mul (3) (Int.mul a.f11 b.f20)) (Int.mul (3) (Int.mul a.f12 b.f19))) (Int.add (Int.mul a.f13 b.f18) (Int.add (Int.mul (-6) (Int.mul a.f14 b.f21)) (Int.mul (6) (Int.mul a.f14 b.f23))))) (Int.add (Int.add (Int.mul (3) (Int.mul a.f15 b.f19)) (Int.mul (-3) (Int.mul a.f15 b.f24))) (Int.add (Int.mul (-3) (Int.mul a.f16 b.f20)) (Int.add (Int.mul (3) (Int.mul a.f16 b.f22)) (Int.mul a.f17 b.f10)))))) (Int.add (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f17 b.f18)) (Int.mul a.f18 b.f13)) (Int.add (Int.neg (Int.mul a.f18 b.f17)) (Int.mul (3) (Int.mul a.f19 b.f12)))) (Int.add (Int.add (Int.mul (3) (Int.mul a.f19 b.f15)) (Int.mul (-3) (Int.mul a.f19 b.f20))) (Int.add (Int.mul (3) (Int.mul a.f19 b.f22)) (Int.add (Int.mul (3) (Int.mul a.f20 b.f11)) (Int.mul (-3) (Int.mul a.f20 b.f16)))))) (Int.add (Int.add (Int.add (Int.mul (-3) (Int.mul a.f20 b.f19)) (Int.mul (3) (Int.mul a.f20 b.f24))) (Int.add (Int.mul (-6) (Int.mul a.f21 b.f14)) (Int.add (Int.mul (6) (Int.mul a.f21 b.f21)) (Int.mul (3) (Int.mul a.f22 b.f16))))) (Int.add (Int.add (Int.mul (3) (Int.mul a.f22 b.f19)) (Int.mul (6) (Int.mul a.f23 b.f14))) (Int.add (Int.mul (6) (Int.mul a.f23 b.f23)) (Int.add (Int.mul (-3) (Int.mul a.f24 b.f15)) (Int.mul (3) (Int.mul a.f24 b.f20))))))))
private def mulO18 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul a.f2 b.f6) (Int.mul a.f2 b.f7)) (Int.add (Int.mul a.f6 b.f2) (Int.neg (Int.mul a.f6 b.f7)))) (Int.add (Int.add (Int.mul a.f7 b.f2) (Int.neg (Int.mul a.f7 b.f6))) (Int.add (Int.mul (3) (Int.mul a.f8 b.f8)) (Int.add (Int.mul (3) (Int.mul a.f9 b.f9)) (Int.mul a.f10 b.f18))))) (Int.add (Int.add (Int.add (Int.mul (3) (Int.mul a.f11 b.f19)) (Int.mul (3) (Int.mul a.f12 b.f20))) (Int.add (Int.mul a.f13 b.f17) (Int.add (Int.mul (6) (Int.mul a.f14 b.f21)) (Int.mul (-6) (Int.mul a.f14 b.f23))))) (Int.add (Int.add (Int.mul (3) (Int.mul a.f15 b.f20)) (Int.mul (-3) (Int.mul a.f15 b.f22))) (Int.add (Int.mul (-3) (Int.mul a.f16 b.f19)) (Int.add (Int.mul (3) (Int.mul a.f16 b.f24)) (Int.mul a.f17 b.f13)))))) (Int.add (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f17 b.f17)) (Int.mul a.f18 b.f10)) (Int.add (Int.neg (Int.mul a.f18 b.f18)) (Int.mul (3) (Int.mul a.f19 b.f11)))) (Int.add (Int.add (Int.mul (-3) (Int.mul a.f19 b.f16)) (Int.mul (-3) (Int.mul a.f19 b.f19))) (Int.add (Int.mul (3) (Int.mul a.f19 b.f24)) (Int.add (Int.mul (3) (Int.mul a.f20 b.f12)) (Int.mul (3) (Int.mul a.f20 b.f15)))))) (Int.add (Int.add (Int.add (Int.mul (-3) (Int.mul a.f20 b.f20)) (Int.mul (3) (Int.mul a.f20 b.f22))) (Int.add (Int.mul (6) (Int.mul a.f21 b.f14)) (Int.add (Int.mul (6) (Int.mul a.f21 b.f23)) (Int.mul (-3) (Int.mul a.f22 b.f15))))) (Int.add (Int.add (Int.mul (3) (Int.mul a.f22 b.f20)) (Int.mul (-6) (Int.mul a.f23 b.f14))) (Int.add (Int.mul (6) (Int.mul a.f23 b.f21)) (Int.add (Int.mul (3) (Int.mul a.f24 b.f16)) (Int.mul (3) (Int.mul a.f24 b.f19))))))))
private def mulO19 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul a.f2 b.f8) (Int.mul a.f2 b.f9)) (Int.add (Int.mul a.f6 b.f2) (Int.neg (Int.mul a.f6 b.f8)))) (Int.add (Int.add (Int.mul a.f7 b.f2) (Int.neg (Int.mul a.f7 b.f9))) (Int.add (Int.mul a.f8 b.f7) (Int.mul (2) (Int.mul a.f8 b.f8))))) (Int.add (Int.add (Int.add (Int.mul a.f9 b.f6) (Int.mul (2) (Int.mul a.f9 b.f9))) (Int.add (Int.mul a.f10 b.f19) (Int.mul (2) (Int.mul a.f11 b.f21)))) (Int.add (Int.add (Int.mul a.f11 b.f22) (Int.mul (2) (Int.mul a.f12 b.f23))) (Int.add (Int.mul a.f12 b.f24) (Int.add (Int.mul a.f13 b.f20) (Int.mul (2) (Int.mul a.f14 b.f19))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul (-2) (Int.mul a.f14 b.f20)) (Int.mul (2) (Int.mul a.f14 b.f21))) (Int.add (Int.mul (2) (Int.mul a.f14 b.f22)) (Int.mul (-2) (Int.mul a.f14 b.f23)))) (Int.add (Int.add (Int.mul (-2) (Int.mul a.f14 b.f24)) (Int.mul a.f15 b.f17)) (Int.add (Int.neg (Int.mul a.f15 b.f19)) (Int.add (Int.mul (2) (Int.mul a.f15 b.f20)) (Int.mul (-2) (Int.mul a.f15 b.f21)))))) (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f16 b.f18)) (Int.mul (-2) (Int.mul a.f16 b.f19))) (Int.add (Int.mul a.f16 b.f20) (Int.mul (2) (Int.mul a.f16 b.f23)))) (Int.add (Int.add (Int.mul a.f17 b.f12) (Int.neg (Int.mul a.f17 b.f20))) (Int.add (Int.mul a.f18 b.f11) (Int.add (Int.neg (Int.mul a.f18 b.f19)) (Int.mul a.f19 b.f10))))))) (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f19 b.f11)) (Int.mul (2) (Int.mul a.f19 b.f14))) (Int.add (Int.neg (Int.mul a.f19 b.f15)) (Int.mul a.f19 b.f20))) (Int.add (Int.add (Int.mul (-2) (Int.mul a.f19 b.f21)) (Int.neg (Int.mul a.f19 b.f22))) (Int.add (Int.mul (2) (Int.mul a.f19 b.f23)) (Int.mul (2) (Int.mul a.f20 b.f12))))) (Int.add (Int.add (Int.add (Int.mul a.f20 b.f13) (Int.mul (-2) (Int.mul a.f20 b.f14))) (Int.add (Int.mul a.f20 b.f16) (Int.mul a.f20 b.f19))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f20 b.f21)) (Int.mul (-2) (Int.mul a.f20 b.f23))) (Int.add (Int.neg (Int.mul a.f20 b.f24)) (Int.add (Int.mul (2) (Int.mul a.f21 b.f14)) (Int.mul (-2) (Int.mul a.f21 b.f15))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul (-2) (Int.mul a.f21 b.f16)) (Int.mul (2) (Int.mul a.f21 b.f20))) (Int.add (Int.mul (2) (Int.mul a.f21 b.f23)) (Int.mul (2) (Int.mul a.f21 b.f24)))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f22 b.f14)) (Int.neg (Int.mul a.f22 b.f16))) (Int.add (Int.mul a.f22 b.f17) (Int.add (Int.mul (2) (Int.mul a.f22 b.f20)) (Int.mul (-2) (Int.mul a.f23 b.f14)))))) (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f23 b.f15)) (Int.mul (2) (Int.mul a.f23 b.f16))) (Int.add (Int.mul (2) (Int.mul a.f23 b.f19)) (Int.mul (2) (Int.mul a.f23 b.f21)))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f23 b.f22)) (Int.mul (-2) (Int.mul a.f24 b.f14))) (Int.add (Int.mul a.f24 b.f15) (Int.add (Int.mul a.f24 b.f18) (Int.mul (2) (Int.mul a.f24 b.f19)))))))))
private def mulO20 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul a.f2 b.f8) (Int.mul a.f2 b.f9)) (Int.add (Int.mul a.f6 b.f2) (Int.neg (Int.mul a.f6 b.f9)))) (Int.add (Int.add (Int.mul a.f7 b.f2) (Int.neg (Int.mul a.f7 b.f8))) (Int.add (Int.mul a.f8 b.f6) (Int.mul (2) (Int.mul a.f8 b.f9))))) (Int.add (Int.add (Int.add (Int.mul a.f9 b.f7) (Int.mul (2) (Int.mul a.f9 b.f8))) (Int.add (Int.mul a.f10 b.f20) (Int.mul (2) (Int.mul a.f11 b.f23)))) (Int.add (Int.add (Int.mul a.f11 b.f24) (Int.mul (2) (Int.mul a.f12 b.f21))) (Int.add (Int.mul a.f12 b.f22) (Int.add (Int.mul a.f13 b.f19) (Int.mul (-2) (Int.mul a.f14 b.f19))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f14 b.f20)) (Int.mul (-2) (Int.mul a.f14 b.f21))) (Int.add (Int.mul (-2) (Int.mul a.f14 b.f22)) (Int.mul (2) (Int.mul a.f14 b.f23)))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f14 b.f24)) (Int.mul a.f15 b.f18)) (Int.add (Int.mul (2) (Int.mul a.f15 b.f19)) (Int.add (Int.neg (Int.mul a.f15 b.f20)) (Int.mul (-2) (Int.mul a.f15 b.f23)))))) (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f16 b.f17)) (Int.mul a.f16 b.f19)) (Int.add (Int.mul (-2) (Int.mul a.f16 b.f20)) (Int.mul (2) (Int.mul a.f16 b.f21)))) (Int.add (Int.add (Int.mul a.f17 b.f11) (Int.neg (Int.mul a.f17 b.f19))) (Int.add (Int.mul a.f18 b.f12) (Int.add (Int.neg (Int.mul a.f18 b.f20)) (Int.mul (2) (Int.mul a.f19 b.f12)))))))) (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul a.f19 b.f13) (Int.mul (-2) (Int.mul a.f19 b.f14))) (Int.add (Int.mul a.f19 b.f16) (Int.mul a.f19 b.f19))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f19 b.f21)) (Int.mul (-2) (Int.mul a.f19 b.f23))) (Int.add (Int.neg (Int.mul a.f19 b.f24)) (Int.mul a.f20 b.f10)))) (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f20 b.f11)) (Int.mul (2) (Int.mul a.f20 b.f14))) (Int.add (Int.neg (Int.mul a.f20 b.f15)) (Int.mul a.f20 b.f20))) (Int.add (Int.add (Int.mul (-2) (Int.mul a.f20 b.f21)) (Int.neg (Int.mul a.f20 b.f22))) (Int.add (Int.mul (2) (Int.mul a.f20 b.f23)) (Int.add (Int.mul (-2) (Int.mul a.f21 b.f14)) (Int.mul (2) (Int.mul a.f21 b.f15))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f21 b.f16)) (Int.mul (2) (Int.mul a.f21 b.f19))) (Int.add (Int.mul (2) (Int.mul a.f21 b.f21)) (Int.mul (2) (Int.mul a.f21 b.f22)))) (Int.add (Int.add (Int.mul (-2) (Int.mul a.f22 b.f14)) (Int.mul a.f22 b.f15)) (Int.add (Int.mul a.f22 b.f18) (Int.add (Int.mul (2) (Int.mul a.f22 b.f19)) (Int.mul (2) (Int.mul a.f23 b.f14)))))) (Int.add (Int.add (Int.add (Int.mul (-2) (Int.mul a.f23 b.f15)) (Int.mul (-2) (Int.mul a.f23 b.f16))) (Int.add (Int.mul (2) (Int.mul a.f23 b.f20)) (Int.mul (2) (Int.mul a.f23 b.f23)))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f23 b.f24)) (Int.mul (2) (Int.mul a.f24 b.f14))) (Int.add (Int.neg (Int.mul a.f24 b.f16)) (Int.add (Int.mul a.f24 b.f17) (Int.mul (2) (Int.mul a.f24 b.f20)))))))))
private def mulO21 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul a.f2 b.f8) (Int.mul a.f2 b.f9)) (Int.add (Int.mul a.f6 b.f9) (Int.add (Int.mul a.f7 b.f8) (Int.mul a.f8 b.f2)))) (Int.add (Int.add (Int.mul a.f8 b.f7) (Int.mul a.f8 b.f8)) (Int.add (Int.neg (Int.mul a.f8 b.f9)) (Int.add (Int.mul a.f9 b.f2) (Int.mul a.f9 b.f6))))) (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f9 b.f8)) (Int.mul a.f9 b.f9)) (Int.add (Int.mul a.f10 b.f21) (Int.add (Int.mul a.f11 b.f19) (Int.mul a.f11 b.f21)))) (Int.add (Int.add (Int.mul a.f11 b.f22) (Int.add (Int.mul a.f12 b.f20) (Int.mul a.f12 b.f23))) (Int.add (Int.mul a.f12 b.f24) (Int.add (Int.mul a.f13 b.f23) (Int.neg (Int.mul a.f14 b.f17))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul a.f14 b.f18) (Int.mul (2) (Int.mul a.f14 b.f19))) (Int.add (Int.mul (-2) (Int.mul a.f14 b.f20)) (Int.add (Int.mul (2) (Int.mul a.f14 b.f21)) (Int.mul a.f14 b.f22)))) (Int.add (Int.add (Int.mul (-2) (Int.mul a.f14 b.f23)) (Int.add (Int.neg (Int.mul a.f14 b.f24)) (Int.mul (-2) (Int.mul a.f15 b.f19)))) (Int.add (Int.mul a.f15 b.f20) (Int.add (Int.neg (Int.mul a.f15 b.f22)) (Int.mul (2) (Int.mul a.f15 b.f23)))))) (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f16 b.f19)) (Int.mul (2) (Int.mul a.f16 b.f20))) (Int.add (Int.mul (-2) (Int.mul a.f16 b.f21)) (Int.add (Int.mul a.f16 b.f24) (Int.neg (Int.mul a.f17 b.f14))))) (Int.add (Int.add (Int.mul a.f17 b.f21) (Int.add (Int.mul a.f18 b.f14) (Int.mul a.f18 b.f23))) (Int.add (Int.mul a.f19 b.f11) (Int.add (Int.mul (2) (Int.mul a.f19 b.f14)) (Int.mul (-2) (Int.mul a.f19 b.f15)))))))) (Int.add (Int.add (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f19 b.f16)) (Int.neg (Int.mul a.f19 b.f19))) (Int.add (Int.mul (2) (Int.mul a.f19 b.f20)) (Int.add (Int.mul (2) (Int.mul a.f19 b.f23)) (Int.mul a.f19 b.f24)))) (Int.add (Int.add (Int.mul a.f20 b.f12) (Int.mul (-2) (Int.mul a.f20 b.f14))) (Int.add (Int.mul a.f20 b.f15) (Int.add (Int.mul (2) (Int.mul a.f20 b.f16)) (Int.mul (2) (Int.mul a.f20 b.f19)))))) (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f20 b.f20)) (Int.mul (2) (Int.mul a.f20 b.f21))) (Int.add (Int.mul a.f20 b.f22) (Int.add (Int.mul a.f21 b.f10) (Int.mul a.f21 b.f11)))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f21 b.f14)) (Int.add (Int.mul (-2) (Int.mul a.f21 b.f16)) (Int.mul a.f21 b.f17))) (Int.add (Int.mul (2) (Int.mul a.f21 b.f20)) (Int.add (Int.neg (Int.mul a.f21 b.f21)) (Int.neg (Int.mul a.f21 b.f22))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul a.f21 b.f23) (Int.mul a.f22 b.f11)) (Int.add (Int.mul a.f22 b.f14) (Int.add (Int.neg (Int.mul a.f22 b.f15)) (Int.mul a.f22 b.f20)))) (Int.add (Int.add (Int.neg (Int.mul a.f22 b.f21)) (Int.add (Int.mul a.f22 b.f24) (Int.mul a.f23 b.f12))) (Int.add (Int.mul a.f23 b.f13) (Int.add (Int.mul (-2) (Int.mul a.f23 b.f14)) (Int.mul (2) (Int.mul a.f23 b.f15)))))) (Int.add (Int.add (Int.add (Int.mul a.f23 b.f18) (Int.mul (2) (Int.mul a.f23 b.f19))) (Int.add (Int.mul a.f23 b.f21) (Int.add (Int.neg (Int.mul a.f23 b.f23)) (Int.neg (Int.mul a.f23 b.f24))))) (Int.add (Int.add (Int.mul a.f24 b.f12) (Int.add (Int.neg (Int.mul a.f24 b.f14)) (Int.mul a.f24 b.f16))) (Int.add (Int.mul a.f24 b.f19) (Int.add (Int.mul a.f24 b.f22) (Int.neg (Int.mul a.f24 b.f23)))))))))
private def mulO22 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul a.f2 b.f8) (Int.mul a.f2 b.f9)) (Int.add (Int.mul a.f6 b.f6) (Int.mul a.f7 b.f7))) (Int.add (Int.add (Int.mul a.f8 b.f2) (Int.mul (2) (Int.mul a.f8 b.f8))) (Int.add (Int.neg (Int.mul a.f8 b.f9)) (Int.mul a.f9 b.f2)))) (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f9 b.f8)) (Int.mul (2) (Int.mul a.f9 b.f9))) (Int.add (Int.mul a.f10 b.f22) (Int.mul a.f11 b.f19))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f11 b.f21)) (Int.mul a.f12 b.f20)) (Int.add (Int.mul (2) (Int.mul a.f12 b.f23)) (Int.mul a.f13 b.f24))))) (Int.add (Int.add (Int.add (Int.add (Int.mul (4) (Int.mul a.f14 b.f19)) (Int.mul (-4) (Int.mul a.f14 b.f20))) (Int.add (Int.mul (2) (Int.mul a.f14 b.f21)) (Int.mul (-2) (Int.mul a.f14 b.f23)))) (Int.add (Int.add (Int.neg (Int.mul a.f15 b.f18)) (Int.mul a.f15 b.f20)) (Int.add (Int.mul (-2) (Int.mul a.f15 b.f21)) (Int.mul (2) (Int.mul a.f15 b.f24))))) (Int.add (Int.add (Int.add (Int.mul a.f16 b.f17) (Int.neg (Int.mul a.f16 b.f19))) (Int.add (Int.mul (-2) (Int.mul a.f16 b.f22)) (Int.mul (2) (Int.mul a.f16 b.f23)))) (Int.add (Int.add (Int.mul a.f17 b.f16) (Int.mul a.f17 b.f19)) (Int.add (Int.neg (Int.mul a.f18 b.f15)) (Int.add (Int.mul a.f18 b.f20) (Int.mul a.f19 b.f11))))))) (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul (4) (Int.mul a.f19 b.f14)) (Int.neg (Int.mul a.f19 b.f16))) (Int.add (Int.mul a.f19 b.f17) (Int.neg (Int.mul a.f19 b.f19)))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f19 b.f20)) (Int.mul (2) (Int.mul a.f19 b.f23))) (Int.add (Int.mul a.f20 b.f12) (Int.mul (-4) (Int.mul a.f20 b.f14))))) (Int.add (Int.add (Int.add (Int.mul a.f20 b.f15) (Int.mul a.f20 b.f18)) (Int.add (Int.mul (2) (Int.mul a.f20 b.f19)) (Int.neg (Int.mul a.f20 b.f20)))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f20 b.f21)) (Int.mul (2) (Int.mul a.f21 b.f11))) (Int.add (Int.mul (2) (Int.mul a.f21 b.f14)) (Int.mul (-2) (Int.mul a.f21 b.f15)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f21 b.f20)) (Int.mul (-2) (Int.mul a.f21 b.f21))) (Int.add (Int.mul (2) (Int.mul a.f21 b.f24)) (Int.mul a.f22 b.f10))) (Int.add (Int.add (Int.mul (-2) (Int.mul a.f22 b.f16)) (Int.neg (Int.mul a.f22 b.f22))) (Int.add (Int.mul (2) (Int.mul a.f22 b.f23)) (Int.mul (2) (Int.mul a.f23 b.f12))))) (Int.add (Int.add (Int.add (Int.mul (-2) (Int.mul a.f23 b.f14)) (Int.mul (2) (Int.mul a.f23 b.f16))) (Int.add (Int.mul (2) (Int.mul a.f23 b.f19)) (Int.mul (2) (Int.mul a.f23 b.f22)))) (Int.add (Int.add (Int.mul (-2) (Int.mul a.f23 b.f23)) (Int.mul a.f24 b.f13)) (Int.add (Int.mul (2) (Int.mul a.f24 b.f15)) (Int.add (Int.mul (2) (Int.mul a.f24 b.f21)) (Int.neg (Int.mul a.f24 b.f24)))))))))
private def mulO23 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul a.f2 b.f8) (Int.mul a.f2 b.f9)) (Int.add (Int.mul a.f6 b.f8) (Int.add (Int.mul a.f7 b.f9) (Int.mul a.f8 b.f2)))) (Int.add (Int.add (Int.mul a.f8 b.f6) (Int.neg (Int.mul a.f8 b.f8))) (Int.add (Int.mul a.f8 b.f9) (Int.add (Int.mul a.f9 b.f2) (Int.mul a.f9 b.f7))))) (Int.add (Int.add (Int.add (Int.mul a.f9 b.f8) (Int.neg (Int.mul a.f9 b.f9))) (Int.add (Int.mul a.f10 b.f23) (Int.add (Int.mul a.f11 b.f20) (Int.mul a.f11 b.f23)))) (Int.add (Int.add (Int.mul a.f11 b.f24) (Int.add (Int.mul a.f12 b.f19) (Int.mul a.f12 b.f21))) (Int.add (Int.mul a.f12 b.f22) (Int.add (Int.mul a.f13 b.f21) (Int.mul a.f14 b.f17)))))) (Int.add (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f14 b.f18)) (Int.mul (-2) (Int.mul a.f14 b.f19))) (Int.add (Int.mul (2) (Int.mul a.f14 b.f20)) (Int.add (Int.mul (-2) (Int.mul a.f14 b.f21)) (Int.neg (Int.mul a.f14 b.f22))))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f14 b.f23)) (Int.add (Int.mul a.f14 b.f24) (Int.mul a.f15 b.f19))) (Int.add (Int.mul (-2) (Int.mul a.f15 b.f20)) (Int.add (Int.mul (2) (Int.mul a.f15 b.f21)) (Int.neg (Int.mul a.f15 b.f24)))))) (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f16 b.f19)) (Int.neg (Int.mul a.f16 b.f20))) (Int.add (Int.mul a.f16 b.f22) (Int.add (Int.mul (-2) (Int.mul a.f16 b.f23)) (Int.mul a.f17 b.f14)))) (Int.add (Int.add (Int.mul a.f17 b.f23) (Int.add (Int.neg (Int.mul a.f18 b.f14)) (Int.mul a.f18 b.f21))) (Int.add (Int.mul a.f19 b.f12) (Int.add (Int.mul (-2) (Int.mul a.f19 b.f14)) (Int.mul a.f19 b.f15))))))) (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f19 b.f16)) (Int.mul (2) (Int.mul a.f19 b.f19))) (Int.add (Int.neg (Int.mul a.f19 b.f20)) (Int.add (Int.mul (2) (Int.mul a.f19 b.f21)) (Int.mul a.f19 b.f22)))) (Int.add (Int.add (Int.mul a.f20 b.f11) (Int.mul (2) (Int.mul a.f20 b.f14))) (Int.add (Int.mul (-2) (Int.mul a.f20 b.f15)) (Int.add (Int.neg (Int.mul a.f20 b.f16)) (Int.neg (Int.mul a.f20 b.f19)))))) (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f20 b.f20)) (Int.mul (2) (Int.mul a.f20 b.f23))) (Int.add (Int.mul a.f20 b.f24) (Int.add (Int.mul a.f21 b.f12) (Int.mul a.f21 b.f13)))) (Int.add (Int.add (Int.mul (-2) (Int.mul a.f21 b.f14)) (Int.add (Int.mul (2) (Int.mul a.f21 b.f15)) (Int.mul a.f21 b.f18))) (Int.add (Int.mul (2) (Int.mul a.f21 b.f19)) (Int.add (Int.mul a.f21 b.f21) (Int.neg (Int.mul a.f21 b.f23))))))) (Int.add (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f21 b.f24)) (Int.mul a.f22 b.f12)) (Int.add (Int.neg (Int.mul a.f22 b.f14)) (Int.add (Int.mul a.f22 b.f16) (Int.mul a.f22 b.f19)))) (Int.add (Int.add (Int.mul a.f22 b.f22) (Int.add (Int.neg (Int.mul a.f22 b.f23)) (Int.mul a.f23 b.f10))) (Int.add (Int.mul a.f23 b.f11) (Int.add (Int.mul (2) (Int.mul a.f23 b.f14)) (Int.mul (-2) (Int.mul a.f23 b.f16)))))) (Int.add (Int.add (Int.add (Int.mul a.f23 b.f17) (Int.mul (2) (Int.mul a.f23 b.f20))) (Int.add (Int.neg (Int.mul a.f23 b.f21)) (Int.add (Int.neg (Int.mul a.f23 b.f22)) (Int.mul a.f23 b.f23)))) (Int.add (Int.add (Int.mul a.f24 b.f11) (Int.add (Int.mul a.f24 b.f14) (Int.neg (Int.mul a.f24 b.f15)))) (Int.add (Int.mul a.f24 b.f20) (Int.add (Int.neg (Int.mul a.f24 b.f21)) (Int.mul a.f24 b.f24))))))))
private def mulO24 (a b : Vec25) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul a.f2 b.f8) (Int.mul a.f2 b.f9)) (Int.add (Int.mul a.f6 b.f7) (Int.mul a.f7 b.f6))) (Int.add (Int.add (Int.mul a.f8 b.f2) (Int.neg (Int.mul a.f8 b.f8))) (Int.add (Int.mul (2) (Int.mul a.f8 b.f9)) (Int.mul a.f9 b.f2)))) (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f9 b.f8)) (Int.neg (Int.mul a.f9 b.f9))) (Int.add (Int.mul a.f10 b.f24) (Int.mul a.f11 b.f20))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f11 b.f23)) (Int.mul a.f12 b.f19)) (Int.add (Int.mul (2) (Int.mul a.f12 b.f21)) (Int.mul a.f13 b.f22))))) (Int.add (Int.add (Int.add (Int.add (Int.mul (-4) (Int.mul a.f14 b.f19)) (Int.mul (4) (Int.mul a.f14 b.f20))) (Int.add (Int.mul (-2) (Int.mul a.f14 b.f21)) (Int.mul (2) (Int.mul a.f14 b.f23)))) (Int.add (Int.add (Int.neg (Int.mul a.f15 b.f17)) (Int.mul a.f15 b.f19)) (Int.add (Int.mul (2) (Int.mul a.f15 b.f22)) (Int.mul (-2) (Int.mul a.f15 b.f23))))) (Int.add (Int.add (Int.add (Int.mul a.f16 b.f18) (Int.neg (Int.mul a.f16 b.f20))) (Int.add (Int.mul (2) (Int.mul a.f16 b.f21)) (Int.mul (-2) (Int.mul a.f16 b.f24)))) (Int.add (Int.add (Int.neg (Int.mul a.f17 b.f15)) (Int.mul a.f17 b.f20)) (Int.add (Int.mul a.f18 b.f16) (Int.add (Int.mul a.f18 b.f19) (Int.mul a.f19 b.f12))))))) (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul (-4) (Int.mul a.f19 b.f14)) (Int.mul a.f19 b.f15)) (Int.add (Int.mul a.f19 b.f18) (Int.mul (2) (Int.mul a.f19 b.f19)))) (Int.add (Int.add (Int.neg (Int.mul a.f19 b.f20)) (Int.mul (2) (Int.mul a.f19 b.f21))) (Int.add (Int.mul a.f20 b.f11) (Int.mul (4) (Int.mul a.f20 b.f14))))) (Int.add (Int.add (Int.add (Int.neg (Int.mul a.f20 b.f16)) (Int.mul a.f20 b.f17)) (Int.add (Int.neg (Int.mul a.f20 b.f19)) (Int.mul (2) (Int.mul a.f20 b.f20)))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f20 b.f23)) (Int.mul (2) (Int.mul a.f21 b.f12))) (Int.add (Int.mul (-2) (Int.mul a.f21 b.f14)) (Int.mul (2) (Int.mul a.f21 b.f16)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f21 b.f19)) (Int.mul (2) (Int.mul a.f21 b.f22))) (Int.add (Int.mul (-2) (Int.mul a.f21 b.f23)) (Int.mul a.f22 b.f13))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f22 b.f15)) (Int.mul (2) (Int.mul a.f22 b.f21))) (Int.add (Int.neg (Int.mul a.f22 b.f24)) (Int.mul (2) (Int.mul a.f23 b.f11))))) (Int.add (Int.add (Int.add (Int.mul (2) (Int.mul a.f23 b.f14)) (Int.mul (-2) (Int.mul a.f23 b.f15))) (Int.add (Int.mul (2) (Int.mul a.f23 b.f20)) (Int.mul (-2) (Int.mul a.f23 b.f21)))) (Int.add (Int.add (Int.mul (2) (Int.mul a.f23 b.f24)) (Int.mul a.f24 b.f10)) (Int.add (Int.mul (-2) (Int.mul a.f24 b.f16)) (Int.add (Int.neg (Int.mul a.f24 b.f22)) (Int.mul (2) (Int.mul a.f24 b.f23)))))))))
def mul25V (a b : Vec25) : Vec25 := ⟨mulO0 a b, mulO1 a b, mulO2 a b, mulO3 a b, mulO4 a b, mulO5 a b, mulO6 a b, mulO7 a b, mulO8 a b, mulO9 a b, mulO10 a b, mulO11 a b, mulO12 a b, mulO13 a b, mulO14 a b, mulO15 a b, mulO16 a b, mulO17 a b, mulO18 a b, mulO19 a b, mulO20 a b, mulO21 a b, mulO22 a b, mulO23 a b, mulO24 a b⟩

def sumFin120 (f : Fin 120 → Int) : Int := (List.finRange 120).foldl (fun acc k => acc + f k) 0
def matOf25 (v : Nat → Int) (r c : Fin 120) : Int := signedSgnInt r.val c.val * v (signedOidNat r.val c.val)
def matMul120 (A B : Fin 120 → Fin 120 → Int) (r c : Fin 120) : Int := sumFin120 (fun k => A r k * B k c)
def quadForm120 (M : Fin 120 → Fin 120 → Int) (x : Fin 120 → Int) : Int := sumFin120 (fun r => x r * sumFin120 (fun c => M r c * x c))

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Int) (a : Int) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with | nil => simp | cons h t ih => simp only [List.foldl_cons, Int.zero_add]; rw [ih (a + f h), ih (f h), Int.add_assoc]
private theorem foldl_ext {α : Type} (l : List α) {f g : α → Int} (h : ∀ x, f x = g x) (a : Int) :
    l.foldl (fun acc x => acc + f x) a = l.foldl (fun acc x => acc + g x) a := by
  induction l generalizing a with | nil => rfl | cons x tl ih => simp only [List.foldl_cons, h x]; exact ih _
theorem sumFin120_ext {f g : Fin 120 → Int} (h : ∀ k, f k = g k) : sumFin120 f = sumFin120 g := foldl_ext (List.finRange 120) h 0
private theorem foldl_zero {α : Type} (l : List α) : l.foldl (fun acc (_ : α) => acc + (0 : Int)) 0 = 0 := by
  induction l with | nil => rfl | cons _ tl ih => simp only [List.foldl_cons]; rw [Int.add_zero]; exact ih
theorem sumFin120_zero : sumFin120 (fun _ => 0) = 0 := foldl_zero (List.finRange 120)
private theorem foldl_add_add {α : Type} (l : List α) (f g : α → Int) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 = l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with | nil => simp | cons a tl ih =>
    simp only [List.foldl_cons, Int.zero_add]; rw [foldl_add_shift tl (fun x => f x + g x), foldl_add_shift tl f, foldl_add_shift tl g, ih]; omega
theorem sumFin120_add (f g : Fin 120 → Int) : sumFin120 (fun k => f k + g k) = sumFin120 f + sumFin120 g := foldl_add_add (List.finRange 120) f g
private theorem foldl_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    l.foldl (fun acc x => acc + c * f x) 0 = c * l.foldl (fun acc x => acc + f x) 0 := by
  induction l with | nil => simp | cons a tl ih =>
    simp only [List.foldl_cons, Int.zero_add]; rw [foldl_add_shift tl (fun x => c * f x), foldl_add_shift tl f, ih, Int.mul_add]
theorem sumFin120_mul_left (c : Int) (f : Fin 120 → Int) : sumFin120 (fun k => c * f k) = c * sumFin120 f := foldl_mul_left (List.finRange 120) c f
private theorem foldl_nonneg {α : Type} (l : List α) (f : α → Int) (hf : ∀ x, 0 ≤ f x) : 0 ≤ l.foldl (fun acc x => acc + f x) 0 := by
  induction l with | nil => simp | cons a tl ih => simp only [List.foldl_cons, Int.zero_add]; rw [foldl_add_shift tl f]; have h1 := hf a; omega
theorem sumFin120_nonneg (f : Fin 120 → Int) (hf : ∀ k, 0 ≤ f k) : 0 ≤ sumFin120 f := foldl_nonneg (List.finRange 120) f hf
private theorem foldl_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Int) :
    la.foldl (fun acc a => acc + lb.foldl (fun acc2 b => acc2 + f a b) 0) 0 =
    lb.foldl (fun acc b => acc + la.foldl (fun acc2 a => acc2 + f a b) 0) 0 := by
  induction la with
  | nil => simp only [List.foldl_nil]; induction lb with | nil => simp | cons b tlb ihb => simp only [List.foldl_cons, Int.zero_add]; exact ihb
  | cons a tla iha =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift tla (fun x => lb.foldl (fun acc2 b => acc2 + f x b) 0), iha]
    have hstep : ∀ (x : β), tla.foldl (fun acc2 u => acc2 + f u x) (f a x) = f a x + tla.foldl (fun acc2 u => acc2 + f u x) 0 := fun x => foldl_add_shift tla (fun u => f u x) (f a x)
    have heq : lb.foldl (fun acc b => acc + tla.foldl (fun acc2 u => acc2 + f u b) (f a b)) 0 =
        lb.foldl (fun acc b => acc + (f a b + tla.foldl (fun acc2 u => acc2 + f u b) 0)) 0 := by
      have hfun : (fun acc b => acc + tla.foldl (fun acc2 u => acc2 + f u b) (f a b)) = (fun acc b => acc + (f a b + tla.foldl (fun acc2 u => acc2 + f u b) 0)) := by funext acc b; rw [hstep b]
      rw [hfun]
    rw [heq, foldl_add_add]
theorem sumFin120_swap (f : Fin 120 → Fin 120 → Int) : sumFin120 (fun a => sumFin120 (fun b => f a b)) = sumFin120 (fun b => sumFin120 (fun a => f a b)) :=
  foldl_swap (List.finRange 120) (List.finRange 120) f

private def pairKey (pq : Nat × Nat) : Nat := pq.1 * 32 + pq.2
private def insertCountS (x : Nat × Nat × Int) : List (Nat × Nat × Int) → List (Nat × Nat × Int)
  | [] => if x.2.2 == 0 then [] else [x]
  | (p, q, m) :: tl =>
    if x.2.2 == 0 then (p, q, m) :: tl
    else if (x.1 == p) && (x.2.1 == q) then
      let nm := m + x.2.2; if nm == 0 then tl else (p, q, nm) :: tl
    else if Nat.ble (pairKey (x.1, x.2.1)) (pairKey (p, q)) then x :: (p, q, m) :: tl
    else (p, q, m) :: insertCountS x tl
private def countPairsS (l : List (Nat × Nat × Int)) : List (Nat × Nat × Int) := l.foldl (fun acc t => insertCountS t acc) []
private def sumMultL (f : Nat → Nat → Int) (l : List (Nat × Nat × Int)) : Int := l.foldl (fun acc t => acc + t.2.2 * f t.1 t.2.1) 0
private theorem sumMultL_cons (t : Nat × Nat × Int) (l : List (Nat × Nat × Int)) (f : Nat → Nat → Int) :
    sumMultL f (t :: l) = t.2.2 * f t.1 t.2.1 + sumMultL f l := by
  unfold sumMultL; simp only [List.foldl_cons, Int.zero_add]; exact foldl_add_shift l (fun u => u.2.2 * f u.1 u.2.1) (t.2.2 * f t.1 t.2.1)
private theorem sumMultL_insertCountS (x : Nat × Nat × Int) (l : List (Nat × Nat × Int)) (f : Nat → Nat → Int) :
    sumMultL f (insertCountS x l) = x.2.2 * f x.1 x.2.1 + sumMultL f l := by
  induction l with
  | nil =>
    unfold insertCountS; cases h0 : (x.2.2 == 0)
    · simp [sumMultL]
    · have hx : x.2.2 = 0 := beq_iff_eq.mp h0; simp [sumMultL, hx]
  | cons t tl ih =>
    rcases t with ⟨p, q, m⟩; unfold insertCountS
    cases h0 : (x.2.2 == 0)
    · simp only [Bool.false_eq_true, ite_false]
      cases heq : ((x.1 == p) && (x.2.1 == q))
      · simp only [Bool.false_eq_true, ite_false]
        cases hle : Nat.ble (pairKey (x.1, x.2.1)) (pairKey (p, q))
        · simp only [Bool.false_eq_true, ite_false, sumMultL_cons, ih]; omega
        · simp only [ite_true, sumMultL_cons]
      · simp only [ite_true]
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        cases hnm : (m + x.2.2 == 0)
        · simp only [Bool.false_eq_true, ite_false, sumMultL_cons]
          rw [heq.1, heq.2, Int.add_mul]; omega
        · simp only [ite_true, sumMultL_cons]
          have hz : m + x.2.2 = 0 := beq_iff_eq.mp hnm
          have hm : m = -x.2.2 := by omega
          rw [heq.1, heq.2, hm, Int.neg_mul]; omega
    · have hx : x.2.2 = 0 := beq_iff_eq.mp h0; simp [hx]
private theorem sumMultL_countPairsS (l : List (Nat × Nat × Int)) (f : Nat → Nat → Int) :
    sumMultL f (countPairsS l) = sumMultL f l := by
  have hgen : ∀ (xs acc : List (Nat × Nat × Int)),
      sumMultL f (xs.foldl (fun a t => insertCountS t a) acc) = sumMultL f acc + sumMultL f xs := by
    intro xs; induction xs with
    | nil => intro acc; simp [sumMultL]
    | cons x tl ih => intro acc; simp only [List.foldl_cons]; rw [ih, sumMultL_insertCountS, sumMultL_cons]; omega
  unfold countPairsS; rw [hgen l []]; simp [sumMultL]
private theorem sumMultL_map_range (r c : Nat) (f : Nat → Nat → Int) :
    sumMultL f ((List.range 120).map (fun k => (signedOidNat r k, signedOidNat k c, signedSgnInt r k * signedSgnInt k c))) =
    sumFin120 (fun k => (signedSgnInt r k.val * signedSgnInt k.val c) * f (signedOidNat r k.val) (signedOidNat k.val c)) := by
  have hfr : (List.finRange 120).map Fin.val = List.range 120 := rfl
  rw [← hfr, List.map_map]; unfold sumMultL sumFin120
  have hgen : ∀ (l : List (Fin 120)) (acc : Int),
      (l.map ((fun k => (signedOidNat r k, signedOidNat k c, signedSgnInt r k * signedSgnInt k c)) ∘ Fin.val)).foldl (fun a t => a + t.2.2 * f t.1 t.2.1) acc =
      l.foldl (fun a k => a + (signedSgnInt r k.val * signedSgnInt k.val c) * f (signedOidNat r k.val) (signedOidNat k.val c)) acc := by
    intro l; induction l with | nil => intro _; rfl | cons a tl ih => intro acc; exact ih _
  exact hgen (List.finRange 120) 0

private inductive SumTree | leaf (p q : Nat) (m : Int) | node (l r : SumTree)
private def evalTree (f : Nat → Nat → Int) : SumTree → Int
  | .leaf p q m => if m == 1 then f p q else if m == -1 then Int.neg (f p q) else Int.mul m (f p q)
  | .node l r => Int.add (evalTree f l) (evalTree f r)
private def treeToList : SumTree → List (Nat × Nat × Int)
  | .leaf p q m => [(p, q, m)] | .node l r => treeToList l ++ treeToList r
private theorem evalTree_eq_sumMultL (t : SumTree) (f : Nat → Nat → Int) : evalTree f t = sumMultL f (treeToList t) := by
  induction t with
  | leaf p q m =>
    unfold evalTree treeToList sumMultL; simp only [List.foldl_cons, List.foldl_nil, Int.zero_add]
    cases hm : (m == 1)
    · simp only [Bool.false_eq_true, ite_false]
      cases hm2 : (m == -1)
      · simp only [Bool.false_eq_true, ite_false]; rfl
      · simp only [ite_true]; rw [beq_iff_eq.mp hm2]; change -f p q = (-1) * f p q; simp [Int.neg_mul]
    · simp only [ite_true]; rw [beq_iff_eq.mp hm, Int.one_mul]
  | node l r ihl ihr =>
    unfold evalTree treeToList sumMultL; rw [List.foldl_append, foldl_add_shift]
    change evalTree f l + evalTree f r = _; rw [ihl, ihr]; rfl

private def sparseTree0 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 0 (1)) (SumTree.leaf 1 1 (1))) (SumTree.node (SumTree.leaf 2 2 (8)) (SumTree.node (SumTree.leaf 3 3 (6)) (SumTree.leaf 4 4 (8))))) (SumTree.node (SumTree.node (SumTree.leaf 5 5 (8)) (SumTree.leaf 6 6 (8))) (SumTree.node (SumTree.leaf 7 7 (8)) (SumTree.node (SumTree.leaf 8 8 (24)) (SumTree.leaf 9 9 (24))))))
private theorem sparseM_eq_0 : countPairsS ((List.range 120).map (fun k => (signedOidNat 0 k, signedOidNat k 0, signedSgnInt 0 k * signedSgnInt k 0))) = treeToList sparseTree0 := rfl
private def sparseTree1 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 1 (1)) (SumTree.leaf 1 0 (1))) (SumTree.node (SumTree.leaf 2 2 (8)) (SumTree.node (SumTree.leaf 3 3 (-6)) (SumTree.leaf 4 5 (8))))) (SumTree.node (SumTree.node (SumTree.leaf 5 4 (8)) (SumTree.leaf 6 7 (8))) (SumTree.node (SumTree.leaf 7 6 (8)) (SumTree.node (SumTree.leaf 8 9 (24)) (SumTree.leaf 9 8 (24))))))
private theorem sparseM_eq_1 : countPairsS ((List.range 120).map (fun k => (signedOidNat 0 k, signedOidNat k 1, signedSgnInt 0 k * signedSgnInt k 1))) = treeToList sparseTree1 := rfl
private def sparseTree2 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 2 (1)) (SumTree.leaf 1 2 (1))) (SumTree.node (SumTree.leaf 2 10 (1)) (SumTree.leaf 2 11 (3)))) (SumTree.node (SumTree.node (SumTree.leaf 2 12 (3)) (SumTree.leaf 2 13 (1))) (SumTree.node (SumTree.leaf 4 6 (1)) (SumTree.leaf 4 7 (1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 4 8 (3)) (SumTree.leaf 4 9 (3))) (SumTree.node (SumTree.leaf 5 6 (1)) (SumTree.leaf 5 7 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 5 8 (3)) (SumTree.leaf 5 9 (3))) (SumTree.node (SumTree.leaf 6 17 (1)) (SumTree.node (SumTree.leaf 6 18 (1)) (SumTree.leaf 6 19 (3))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 6 20 (3)) (SumTree.leaf 7 17 (1))) (SumTree.node (SumTree.leaf 7 18 (1)) (SumTree.leaf 7 19 (3)))) (SumTree.node (SumTree.node (SumTree.leaf 7 20 (3)) (SumTree.leaf 8 19 (3))) (SumTree.node (SumTree.leaf 8 20 (3)) (SumTree.leaf 8 21 (6))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 8 22 (3)) (SumTree.leaf 8 23 (6))) (SumTree.node (SumTree.leaf 8 24 (3)) (SumTree.leaf 9 19 (3)))) (SumTree.node (SumTree.node (SumTree.leaf 9 20 (3)) (SumTree.leaf 9 21 (6))) (SumTree.node (SumTree.leaf 9 22 (3)) (SumTree.node (SumTree.leaf 9 23 (6)) (SumTree.leaf 9 24 (3))))))))
private theorem sparseM_eq_2 : countPairsS ((List.range 120).map (fun k => (signedOidNat 0 k, signedOidNat k 2, signedSgnInt 0 k * signedSgnInt k 2))) = treeToList sparseTree2 := rfl
private def sparseTree3 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 3 (1)) (SumTree.leaf 1 3 (-1))) (SumTree.node (SumTree.leaf 3 0 (1)) (SumTree.node (SumTree.leaf 3 1 (-1)) (SumTree.leaf 3 3 (4))))) (SumTree.node (SumTree.node (SumTree.leaf 4 4 (4)) (SumTree.leaf 4 5 (-4))) (SumTree.node (SumTree.leaf 5 4 (-4)) (SumTree.node (SumTree.leaf 5 5 (4)) (SumTree.leaf 6 8 (-4)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 6 9 (4)) (SumTree.leaf 7 8 (4))) (SumTree.node (SumTree.leaf 7 9 (-4)) (SumTree.node (SumTree.leaf 8 6 (-4)) (SumTree.leaf 8 7 (4))))) (SumTree.node (SumTree.node (SumTree.leaf 8 8 (8)) (SumTree.node (SumTree.leaf 8 9 (-8)) (SumTree.leaf 9 6 (4)))) (SumTree.node (SumTree.leaf 9 7 (-4)) (SumTree.node (SumTree.leaf 9 8 (-8)) (SumTree.leaf 9 9 (8)))))))
private theorem sparseM_eq_3 : countPairsS ((List.range 120).map (fun k => (signedOidNat 0 k, signedOidNat k 10, signedSgnInt 0 k * signedSgnInt k 10))) = treeToList sparseTree3 := rfl
private def sparseTree4 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 4 (1)) (SumTree.node (SumTree.leaf 1 5 (1)) (SumTree.leaf 2 6 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 2 7 (1)) (SumTree.leaf 2 8 (3))) (SumTree.node (SumTree.leaf 2 9 (3)) (SumTree.leaf 3 4 (3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 3 5 (-3)) (SumTree.leaf 4 0 (1))) (SumTree.node (SumTree.leaf 4 3 (3)) (SumTree.leaf 4 4 (3)))) (SumTree.node (SumTree.node (SumTree.leaf 4 5 (-1)) (SumTree.leaf 5 1 (1))) (SumTree.node (SumTree.leaf 5 3 (-3)) (SumTree.leaf 5 4 (-1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 5 5 (3)) (SumTree.node (SumTree.leaf 6 2 (1)) (SumTree.leaf 6 6 (-1)))) (SumTree.node (SumTree.node (SumTree.leaf 6 8 (3)) (SumTree.leaf 7 2 (1))) (SumTree.node (SumTree.leaf 7 7 (-1)) (SumTree.leaf 7 9 (3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 8 2 (3)) (SumTree.leaf 8 6 (3))) (SumTree.node (SumTree.leaf 8 8 (-3)) (SumTree.leaf 8 9 (6)))) (SumTree.node (SumTree.node (SumTree.leaf 9 2 (3)) (SumTree.leaf 9 7 (3))) (SumTree.node (SumTree.leaf 9 8 (6)) (SumTree.leaf 9 9 (-3)))))))
private theorem sparseM_eq_4 : countPairsS ((List.range 120).map (fun k => (signedOidNat 0 k, signedOidNat k 40, signedSgnInt 0 k * signedSgnInt k 40))) = treeToList sparseTree4 := rfl
private def sparseTree5 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 5 (1)) (SumTree.node (SumTree.leaf 1 4 (1)) (SumTree.leaf 2 6 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 2 7 (1)) (SumTree.leaf 2 8 (3))) (SumTree.node (SumTree.leaf 2 9 (3)) (SumTree.leaf 3 4 (-3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 3 5 (3)) (SumTree.leaf 4 1 (1))) (SumTree.node (SumTree.leaf 4 3 (-3)) (SumTree.leaf 4 4 (-1)))) (SumTree.node (SumTree.node (SumTree.leaf 4 5 (3)) (SumTree.leaf 5 0 (1))) (SumTree.node (SumTree.leaf 5 3 (3)) (SumTree.leaf 5 4 (3)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 5 5 (-1)) (SumTree.node (SumTree.leaf 6 2 (1)) (SumTree.leaf 6 7 (-1)))) (SumTree.node (SumTree.node (SumTree.leaf 6 9 (3)) (SumTree.leaf 7 2 (1))) (SumTree.node (SumTree.leaf 7 6 (-1)) (SumTree.leaf 7 8 (3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 8 2 (3)) (SumTree.leaf 8 7 (3))) (SumTree.node (SumTree.leaf 8 8 (6)) (SumTree.leaf 8 9 (-3)))) (SumTree.node (SumTree.node (SumTree.leaf 9 2 (3)) (SumTree.leaf 9 6 (3))) (SumTree.node (SumTree.leaf 9 8 (-3)) (SumTree.leaf 9 9 (6)))))))
private theorem sparseM_eq_5 : countPairsS ((List.range 120).map (fun k => (signedOidNat 0 k, signedOidNat k 41, signedSgnInt 0 k * signedSgnInt k 41))) = treeToList sparseTree5 := rfl
private def sparseTree6 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 6 (1)) (SumTree.leaf 1 7 (1))) (SumTree.node (SumTree.leaf 2 17 (1)) (SumTree.leaf 2 18 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 2 19 (3)) (SumTree.leaf 2 20 (3))) (SumTree.node (SumTree.leaf 3 8 (-3)) (SumTree.leaf 3 9 (3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 4 2 (1)) (SumTree.leaf 4 6 (-1))) (SumTree.node (SumTree.leaf 4 8 (3)) (SumTree.leaf 5 2 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 5 7 (-1)) (SumTree.leaf 5 9 (3))) (SumTree.node (SumTree.leaf 6 10 (1)) (SumTree.node (SumTree.leaf 6 16 (-3)) (SumTree.leaf 6 17 (-1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 6 22 (3)) (SumTree.leaf 7 13 (1))) (SumTree.node (SumTree.leaf 7 15 (3)) (SumTree.leaf 7 18 (-1)))) (SumTree.node (SumTree.node (SumTree.leaf 7 24 (3)) (SumTree.leaf 8 12 (3))) (SumTree.node (SumTree.leaf 8 14 (-6)) (SumTree.leaf 8 16 (3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 8 19 (-3)) (SumTree.leaf 8 20 (3))) (SumTree.node (SumTree.leaf 8 23 (6)) (SumTree.leaf 9 11 (3)))) (SumTree.node (SumTree.node (SumTree.leaf 9 14 (6)) (SumTree.leaf 9 15 (-3))) (SumTree.node (SumTree.leaf 9 19 (3)) (SumTree.node (SumTree.leaf 9 20 (-3)) (SumTree.leaf 9 21 (6))))))))
private theorem sparseM_eq_6 : countPairsS ((List.range 120).map (fun k => (signedOidNat 0 k, signedOidNat k 42, signedSgnInt 0 k * signedSgnInt k 42))) = treeToList sparseTree6 := rfl
private def sparseTree7 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 7 (1)) (SumTree.leaf 1 6 (1))) (SumTree.node (SumTree.leaf 2 17 (1)) (SumTree.leaf 2 18 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 2 19 (3)) (SumTree.leaf 2 20 (3))) (SumTree.node (SumTree.leaf 3 8 (3)) (SumTree.leaf 3 9 (-3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 4 2 (1)) (SumTree.leaf 4 7 (-1))) (SumTree.node (SumTree.leaf 4 9 (3)) (SumTree.leaf 5 2 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 5 6 (-1)) (SumTree.leaf 5 8 (3))) (SumTree.node (SumTree.leaf 6 13 (1)) (SumTree.node (SumTree.leaf 6 15 (3)) (SumTree.leaf 6 18 (-1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 6 24 (3)) (SumTree.leaf 7 10 (1))) (SumTree.node (SumTree.leaf 7 16 (-3)) (SumTree.leaf 7 17 (-1)))) (SumTree.node (SumTree.node (SumTree.leaf 7 22 (3)) (SumTree.leaf 8 11 (3))) (SumTree.node (SumTree.leaf 8 14 (6)) (SumTree.leaf 8 15 (-3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 8 19 (3)) (SumTree.leaf 8 20 (-3))) (SumTree.node (SumTree.leaf 8 21 (6)) (SumTree.leaf 9 12 (3)))) (SumTree.node (SumTree.node (SumTree.leaf 9 14 (-6)) (SumTree.leaf 9 16 (3))) (SumTree.node (SumTree.leaf 9 19 (-3)) (SumTree.node (SumTree.leaf 9 20 (3)) (SumTree.leaf 9 23 (6))))))))
private theorem sparseM_eq_7 : countPairsS ((List.range 120).map (fun k => (signedOidNat 0 k, signedOidNat k 43, signedSgnInt 0 k * signedSgnInt k 43))) = treeToList sparseTree7 := rfl
private def sparseTree8 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 8 (1)) (SumTree.node (SumTree.leaf 1 9 (1)) (SumTree.leaf 2 19 (1)))) (SumTree.node (SumTree.leaf 2 20 (1)) (SumTree.node (SumTree.leaf 2 21 (2)) (SumTree.leaf 2 22 (1))))) (SumTree.node (SumTree.node (SumTree.leaf 2 23 (2)) (SumTree.node (SumTree.leaf 2 24 (1)) (SumTree.leaf 3 6 (-1)))) (SumTree.node (SumTree.node (SumTree.leaf 3 7 (1)) (SumTree.leaf 3 8 (2))) (SumTree.node (SumTree.leaf 3 9 (-2)) (SumTree.leaf 4 2 (1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 4 6 (1)) (SumTree.node (SumTree.leaf 4 8 (-1)) (SumTree.leaf 4 9 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 5 2 (1)) (SumTree.leaf 5 7 (1))) (SumTree.node (SumTree.leaf 5 8 (2)) (SumTree.leaf 5 9 (-1))))) (SumTree.node (SumTree.node (SumTree.leaf 6 12 (1)) (SumTree.node (SumTree.leaf 6 14 (-2)) (SumTree.leaf 6 16 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 6 19 (-1)) (SumTree.leaf 6 20 (1))) (SumTree.node (SumTree.leaf 6 23 (2)) (SumTree.leaf 7 11 (1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 7 14 (2)) (SumTree.node (SumTree.leaf 7 15 (-1)) (SumTree.leaf 7 19 (1)))) (SumTree.node (SumTree.leaf 7 20 (-1)) (SumTree.node (SumTree.leaf 7 21 (2)) (SumTree.leaf 8 10 (1))))) (SumTree.node (SumTree.node (SumTree.leaf 8 11 (2)) (SumTree.node (SumTree.leaf 8 14 (4)) (SumTree.leaf 8 15 (-2)))) (SumTree.node (SumTree.node (SumTree.leaf 8 16 (-3)) (SumTree.leaf 8 18 (1))) (SumTree.node (SumTree.leaf 8 19 (4)) (SumTree.leaf 8 21 (2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 8 22 (2)) (SumTree.node (SumTree.leaf 8 23 (-2)) (SumTree.leaf 8 24 (-1)))) (SumTree.node (SumTree.node (SumTree.leaf 9 12 (2)) (SumTree.leaf 9 13 (1))) (SumTree.node (SumTree.leaf 9 14 (-4)) (SumTree.leaf 9 15 (3))))) (SumTree.node (SumTree.node (SumTree.leaf 9 16 (2)) (SumTree.node (SumTree.leaf 9 17 (1)) (SumTree.leaf 9 20 (4)))) (SumTree.node (SumTree.node (SumTree.leaf 9 21 (-2)) (SumTree.leaf 9 22 (-1))) (SumTree.node (SumTree.leaf 9 23 (2)) (SumTree.leaf 9 24 (2))))))))
private theorem sparseM_eq_8 : countPairsS ((List.range 120).map (fun k => (signedOidNat 0 k, signedOidNat k 44, signedSgnInt 0 k * signedSgnInt k 44))) = treeToList sparseTree8 := rfl
private def sparseTree9 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 9 (1)) (SumTree.node (SumTree.leaf 1 8 (1)) (SumTree.leaf 2 19 (1)))) (SumTree.node (SumTree.leaf 2 20 (1)) (SumTree.node (SumTree.leaf 2 21 (2)) (SumTree.leaf 2 22 (1))))) (SumTree.node (SumTree.node (SumTree.leaf 2 23 (2)) (SumTree.node (SumTree.leaf 2 24 (1)) (SumTree.leaf 3 6 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 3 7 (-1)) (SumTree.leaf 3 8 (-2))) (SumTree.node (SumTree.leaf 3 9 (2)) (SumTree.leaf 4 2 (1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 4 7 (1)) (SumTree.node (SumTree.leaf 4 8 (2)) (SumTree.leaf 4 9 (-1)))) (SumTree.node (SumTree.node (SumTree.leaf 5 2 (1)) (SumTree.leaf 5 6 (1))) (SumTree.node (SumTree.leaf 5 8 (-1)) (SumTree.leaf 5 9 (2))))) (SumTree.node (SumTree.node (SumTree.leaf 6 11 (1)) (SumTree.node (SumTree.leaf 6 14 (2)) (SumTree.leaf 6 15 (-1)))) (SumTree.node (SumTree.node (SumTree.leaf 6 19 (1)) (SumTree.leaf 6 20 (-1))) (SumTree.node (SumTree.leaf 6 21 (2)) (SumTree.leaf 7 12 (1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 7 14 (-2)) (SumTree.node (SumTree.leaf 7 16 (1)) (SumTree.leaf 7 19 (-1)))) (SumTree.node (SumTree.leaf 7 20 (1)) (SumTree.node (SumTree.leaf 7 23 (2)) (SumTree.leaf 8 12 (2))))) (SumTree.node (SumTree.node (SumTree.leaf 8 13 (1)) (SumTree.node (SumTree.leaf 8 14 (-4)) (SumTree.leaf 8 15 (3)))) (SumTree.node (SumTree.node (SumTree.leaf 8 16 (2)) (SumTree.leaf 8 17 (1))) (SumTree.node (SumTree.leaf 8 20 (4)) (SumTree.leaf 8 21 (-2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 8 22 (-1)) (SumTree.node (SumTree.leaf 8 23 (2)) (SumTree.leaf 8 24 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 9 10 (1)) (SumTree.leaf 9 11 (2))) (SumTree.node (SumTree.leaf 9 14 (4)) (SumTree.leaf 9 15 (-2))))) (SumTree.node (SumTree.node (SumTree.leaf 9 16 (-3)) (SumTree.node (SumTree.leaf 9 18 (1)) (SumTree.leaf 9 19 (4)))) (SumTree.node (SumTree.node (SumTree.leaf 9 21 (2)) (SumTree.leaf 9 22 (2))) (SumTree.node (SumTree.leaf 9 23 (-2)) (SumTree.leaf 9 24 (-1))))))))
private theorem sparseM_eq_9 : countPairsS ((List.range 120).map (fun k => (signedOidNat 0 k, signedOidNat k 47, signedSgnInt 0 k * signedSgnInt k 47))) = treeToList sparseTree9 := rfl
private def sparseTree10 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 2 (2)) (SumTree.leaf 6 6 (2))) (SumTree.node (SumTree.leaf 7 7 (2)) (SumTree.node (SumTree.leaf 8 8 (6)) (SumTree.leaf 9 9 (6))))) (SumTree.node (SumTree.node (SumTree.leaf 10 10 (1)) (SumTree.leaf 11 11 (3))) (SumTree.node (SumTree.leaf 12 12 (3)) (SumTree.node (SumTree.leaf 13 13 (1)) (SumTree.leaf 14 14 (12)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 15 15 (6)) (SumTree.leaf 16 16 (6))) (SumTree.node (SumTree.leaf 17 17 (2)) (SumTree.node (SumTree.leaf 18 18 (2)) (SumTree.leaf 19 19 (12))))) (SumTree.node (SumTree.node (SumTree.leaf 20 20 (12)) (SumTree.leaf 21 21 (12))) (SumTree.node (SumTree.leaf 22 22 (6)) (SumTree.node (SumTree.leaf 23 23 (12)) (SumTree.leaf 24 24 (6)))))))
private theorem sparseM_eq_10 : countPairsS ((List.range 120).map (fun k => (signedOidNat 2 k, signedOidNat k 2, signedSgnInt 2 k * signedSgnInt k 2))) = treeToList sparseTree10 := rfl
private def sparseTree11 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 2 (2)) (SumTree.leaf 6 9 (2))) (SumTree.node (SumTree.leaf 7 8 (2)) (SumTree.node (SumTree.leaf 8 7 (2)) (SumTree.leaf 8 8 (4))))) (SumTree.node (SumTree.node (SumTree.leaf 9 6 (2)) (SumTree.leaf 9 9 (4))) (SumTree.node (SumTree.leaf 10 11 (1)) (SumTree.node (SumTree.leaf 11 10 (1)) (SumTree.leaf 11 11 (2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 12 12 (2)) (SumTree.leaf 12 13 (1))) (SumTree.node (SumTree.leaf 13 12 (1)) (SumTree.node (SumTree.leaf 14 14 (4)) (SumTree.leaf 14 15 (-4))))) (SumTree.node (SumTree.node (SumTree.leaf 14 16 (-4)) (SumTree.leaf 15 14 (-4))) (SumTree.node (SumTree.leaf 15 16 (2)) (SumTree.node (SumTree.leaf 16 14 (-4)) (SumTree.leaf 16 15 (2))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 17 20 (2)) (SumTree.leaf 18 19 (2))) (SumTree.node (SumTree.leaf 19 18 (2)) (SumTree.node (SumTree.leaf 19 19 (4)) (SumTree.leaf 19 21 (4))))) (SumTree.node (SumTree.node (SumTree.leaf 19 22 (2)) (SumTree.leaf 20 17 (2))) (SumTree.node (SumTree.leaf 20 20 (4)) (SumTree.node (SumTree.leaf 20 23 (4)) (SumTree.leaf 20 24 (2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 21 19 (4)) (SumTree.leaf 21 21 (4))) (SumTree.node (SumTree.leaf 21 22 (4)) (SumTree.node (SumTree.leaf 22 19 (2)) (SumTree.leaf 22 21 (4))))) (SumTree.node (SumTree.node (SumTree.leaf 23 20 (4)) (SumTree.leaf 23 23 (4))) (SumTree.node (SumTree.leaf 23 24 (4)) (SumTree.node (SumTree.leaf 24 20 (2)) (SumTree.leaf 24 23 (4))))))))
private theorem sparseM_eq_11 : countPairsS ((List.range 120).map (fun k => (signedOidNat 2 k, signedOidNat k 3, signedSgnInt 2 k * signedSgnInt k 3))) = treeToList sparseTree11 := rfl
private def sparseTree12 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 2 (2)) (SumTree.leaf 6 8 (2))) (SumTree.node (SumTree.leaf 7 9 (2)) (SumTree.node (SumTree.leaf 8 6 (2)) (SumTree.leaf 8 9 (4))))) (SumTree.node (SumTree.node (SumTree.leaf 9 7 (2)) (SumTree.leaf 9 8 (4))) (SumTree.node (SumTree.leaf 10 12 (1)) (SumTree.node (SumTree.leaf 11 12 (2)) (SumTree.leaf 11 13 (1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 12 10 (1)) (SumTree.leaf 12 11 (2))) (SumTree.node (SumTree.leaf 13 11 (1)) (SumTree.node (SumTree.leaf 14 14 (-4)) (SumTree.leaf 14 15 (4))))) (SumTree.node (SumTree.node (SumTree.leaf 14 16 (4)) (SumTree.leaf 15 14 (4))) (SumTree.node (SumTree.leaf 15 15 (-2)) (SumTree.node (SumTree.leaf 16 14 (4)) (SumTree.leaf 16 16 (-2))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 17 19 (2)) (SumTree.leaf 18 20 (2))) (SumTree.node (SumTree.leaf 19 17 (2)) (SumTree.node (SumTree.leaf 19 20 (4)) (SumTree.leaf 19 23 (4))))) (SumTree.node (SumTree.node (SumTree.leaf 19 24 (2)) (SumTree.leaf 20 18 (2))) (SumTree.node (SumTree.leaf 20 19 (4)) (SumTree.node (SumTree.leaf 20 21 (4)) (SumTree.leaf 20 22 (2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 21 20 (4)) (SumTree.leaf 21 23 (4))) (SumTree.node (SumTree.leaf 21 24 (4)) (SumTree.node (SumTree.leaf 22 20 (2)) (SumTree.leaf 22 23 (4))))) (SumTree.node (SumTree.node (SumTree.leaf 23 19 (4)) (SumTree.leaf 23 21 (4))) (SumTree.node (SumTree.leaf 23 22 (4)) (SumTree.node (SumTree.leaf 24 19 (2)) (SumTree.leaf 24 21 (4))))))))
private theorem sparseM_eq_12 : countPairsS ((List.range 120).map (fun k => (signedOidNat 2 k, signedOidNat k 6, signedSgnInt 2 k * signedSgnInt k 6))) = treeToList sparseTree12 := rfl
private def sparseTree13 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 2 (2)) (SumTree.leaf 6 7 (2))) (SumTree.node (SumTree.leaf 7 6 (2)) (SumTree.node (SumTree.leaf 8 9 (6)) (SumTree.leaf 9 8 (6))))) (SumTree.node (SumTree.node (SumTree.leaf 10 13 (1)) (SumTree.leaf 11 12 (3))) (SumTree.node (SumTree.leaf 12 11 (3)) (SumTree.node (SumTree.leaf 13 10 (1)) (SumTree.leaf 14 14 (-12)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 15 16 (-6)) (SumTree.leaf 16 15 (-6))) (SumTree.node (SumTree.leaf 17 18 (2)) (SumTree.node (SumTree.leaf 18 17 (2)) (SumTree.leaf 19 20 (12))))) (SumTree.node (SumTree.node (SumTree.leaf 20 19 (12)) (SumTree.leaf 21 23 (12))) (SumTree.node (SumTree.leaf 22 24 (6)) (SumTree.node (SumTree.leaf 23 21 (12)) (SumTree.leaf 24 22 (6)))))))
private theorem sparseM_eq_13 : countPairsS ((List.range 120).map (fun k => (signedOidNat 2 k, signedOidNat k 9, signedSgnInt 2 k * signedSgnInt k 9))) = treeToList sparseTree13 := rfl
private def sparseTree14 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 6 8 (-1)) (SumTree.leaf 6 9 (1))) (SumTree.node (SumTree.leaf 7 8 (1)) (SumTree.leaf 7 9 (-1)))) (SumTree.node (SumTree.node (SumTree.leaf 8 6 (-1)) (SumTree.leaf 8 7 (1))) (SumTree.node (SumTree.leaf 8 8 (2)) (SumTree.node (SumTree.leaf 8 9 (-2)) (SumTree.leaf 9 6 (1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 9 7 (-1)) (SumTree.leaf 9 8 (-2))) (SumTree.node (SumTree.leaf 9 9 (2)) (SumTree.node (SumTree.leaf 10 14 (1)) (SumTree.leaf 11 14 (1))))) (SumTree.node (SumTree.node (SumTree.leaf 11 15 (-1)) (SumTree.leaf 11 16 (-1))) (SumTree.node (SumTree.leaf 12 14 (-1)) (SumTree.node (SumTree.leaf 12 15 (1)) (SumTree.leaf 12 16 (1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 13 14 (-1)) (SumTree.leaf 14 10 (1))) (SumTree.node (SumTree.leaf 14 11 (1)) (SumTree.leaf 14 12 (-1)))) (SumTree.node (SumTree.node (SumTree.leaf 14 13 (-1)) (SumTree.leaf 14 14 (4))) (SumTree.node (SumTree.leaf 14 15 (-2)) (SumTree.node (SumTree.leaf 14 16 (-2)) (SumTree.leaf 15 11 (-1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 15 12 (1)) (SumTree.leaf 15 14 (-2))) (SumTree.node (SumTree.leaf 15 15 (1)) (SumTree.node (SumTree.leaf 15 16 (1)) (SumTree.leaf 16 11 (-1))))) (SumTree.node (SumTree.node (SumTree.leaf 16 12 (1)) (SumTree.leaf 16 14 (-2))) (SumTree.node (SumTree.leaf 16 15 (1)) (SumTree.node (SumTree.leaf 16 16 (1)) (SumTree.leaf 17 21 (-1)))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 17 23 (1)) (SumTree.leaf 18 21 (1))) (SumTree.node (SumTree.leaf 18 23 (-1)) (SumTree.leaf 19 19 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 19 20 (-2)) (SumTree.leaf 19 21 (2))) (SumTree.node (SumTree.leaf 19 22 (2)) (SumTree.node (SumTree.leaf 19 23 (-2)) (SumTree.leaf 19 24 (-2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 20 19 (-2)) (SumTree.leaf 20 20 (2))) (SumTree.node (SumTree.leaf 20 21 (-2)) (SumTree.node (SumTree.leaf 20 22 (-2)) (SumTree.leaf 20 23 (2))))) (SumTree.node (SumTree.node (SumTree.leaf 20 24 (2)) (SumTree.leaf 21 17 (-1))) (SumTree.node (SumTree.leaf 21 18 (1)) (SumTree.node (SumTree.leaf 21 19 (2)) (SumTree.leaf 21 20 (-2))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 21 21 (2)) (SumTree.leaf 21 22 (1))) (SumTree.node (SumTree.leaf 21 23 (-2)) (SumTree.node (SumTree.leaf 21 24 (-1)) (SumTree.leaf 22 19 (2))))) (SumTree.node (SumTree.node (SumTree.leaf 22 20 (-2)) (SumTree.leaf 22 21 (1))) (SumTree.node (SumTree.leaf 22 23 (-1)) (SumTree.node (SumTree.leaf 23 17 (1)) (SumTree.leaf 23 18 (-1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 23 19 (-2)) (SumTree.leaf 23 20 (2))) (SumTree.node (SumTree.leaf 23 21 (-2)) (SumTree.node (SumTree.leaf 23 22 (-1)) (SumTree.leaf 23 23 (2))))) (SumTree.node (SumTree.node (SumTree.leaf 23 24 (1)) (SumTree.leaf 24 19 (-2))) (SumTree.node (SumTree.leaf 24 20 (2)) (SumTree.node (SumTree.leaf 24 21 (-1)) (SumTree.leaf 24 23 (1)))))))))
private theorem sparseM_eq_14 : countPairsS ((List.range 120).map (fun k => (signedOidNat 2 k, signedOidNat k 12, signedSgnInt 2 k * signedSgnInt k 12))) = treeToList sparseTree14 := rfl
private def sparseTree15 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 6 7 (1)) (SumTree.node (SumTree.leaf 6 9 (-1)) (SumTree.leaf 7 6 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 7 8 (-1)) (SumTree.leaf 8 7 (-1))) (SumTree.node (SumTree.leaf 8 8 (-2)) (SumTree.leaf 8 9 (3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 9 6 (-1)) (SumTree.leaf 9 8 (3))) (SumTree.node (SumTree.leaf 9 9 (-2)) (SumTree.leaf 10 15 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 11 14 (-2)) (SumTree.leaf 11 16 (1))) (SumTree.node (SumTree.leaf 12 14 (2)) (SumTree.leaf 12 15 (-1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 13 16 (-1)) (SumTree.node (SumTree.leaf 14 11 (-2)) (SumTree.leaf 14 12 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 14 14 (-4)) (SumTree.leaf 14 15 (2))) (SumTree.node (SumTree.leaf 14 16 (2)) (SumTree.leaf 15 10 (1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 15 12 (-1)) (SumTree.leaf 15 14 (2))) (SumTree.node (SumTree.leaf 15 16 (-2)) (SumTree.leaf 16 11 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 16 13 (-1)) (SumTree.leaf 16 14 (2))) (SumTree.node (SumTree.leaf 16 15 (-2)) (SumTree.leaf 17 19 (1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 17 24 (-1)) (SumTree.node (SumTree.leaf 18 20 (1)) (SumTree.leaf 18 22 (-1)))) (SumTree.node (SumTree.node (SumTree.leaf 19 17 (1)) (SumTree.leaf 19 19 (-2))) (SumTree.node (SumTree.leaf 19 20 (2)) (SumTree.leaf 19 21 (-4))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 19 23 (2)) (SumTree.leaf 19 24 (1))) (SumTree.node (SumTree.leaf 20 18 (1)) (SumTree.leaf 20 19 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 20 20 (-2)) (SumTree.leaf 20 21 (2))) (SumTree.node (SumTree.leaf 20 22 (1)) (SumTree.leaf 20 23 (-4)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 21 19 (-4)) (SumTree.leaf 21 20 (2))) (SumTree.node (SumTree.leaf 21 22 (-2)) (SumTree.leaf 21 23 (4)))) (SumTree.node (SumTree.node (SumTree.leaf 22 18 (-1)) (SumTree.leaf 22 20 (1))) (SumTree.node (SumTree.leaf 22 21 (-2)) (SumTree.leaf 22 24 (2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 23 19 (2)) (SumTree.leaf 23 20 (-4))) (SumTree.node (SumTree.leaf 23 21 (4)) (SumTree.leaf 23 24 (-2)))) (SumTree.node (SumTree.node (SumTree.leaf 24 17 (-1)) (SumTree.leaf 24 19 (1))) (SumTree.node (SumTree.leaf 24 22 (2)) (SumTree.leaf 24 23 (-2))))))))
private theorem sparseM_eq_15 : countPairsS ((List.range 120).map (fun k => (signedOidNat 2 k, signedOidNat k 14, signedSgnInt 2 k * signedSgnInt k 14))) = treeToList sparseTree15 := rfl
private def sparseTree16 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 6 6 (-1)) (SumTree.node (SumTree.leaf 6 8 (1)) (SumTree.leaf 7 7 (-1)))) (SumTree.node (SumTree.node (SumTree.leaf 7 9 (1)) (SumTree.leaf 8 6 (1))) (SumTree.node (SumTree.leaf 8 8 (-3)) (SumTree.leaf 8 9 (2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 9 7 (1)) (SumTree.leaf 9 8 (2))) (SumTree.node (SumTree.leaf 9 9 (-3)) (SumTree.leaf 10 16 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 11 14 (-2)) (SumTree.leaf 11 15 (1))) (SumTree.node (SumTree.leaf 12 14 (2)) (SumTree.leaf 12 16 (-1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 13 15 (-1)) (SumTree.node (SumTree.leaf 14 11 (-2)) (SumTree.leaf 14 12 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 14 14 (-4)) (SumTree.leaf 14 15 (2))) (SumTree.node (SumTree.leaf 14 16 (2)) (SumTree.leaf 15 11 (1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 15 13 (-1)) (SumTree.leaf 15 14 (2))) (SumTree.node (SumTree.leaf 15 15 (-2)) (SumTree.leaf 16 10 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 16 12 (-1)) (SumTree.leaf 16 14 (2))) (SumTree.node (SumTree.leaf 16 16 (-2)) (SumTree.leaf 17 20 (-1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 17 22 (1)) (SumTree.node (SumTree.leaf 18 19 (-1)) (SumTree.leaf 18 24 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 19 18 (-1)) (SumTree.leaf 19 19 (-2))) (SumTree.node (SumTree.leaf 19 20 (2)) (SumTree.leaf 19 21 (-2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 19 22 (-1)) (SumTree.leaf 19 23 (4))) (SumTree.node (SumTree.leaf 20 17 (-1)) (SumTree.leaf 20 19 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 20 20 (-2)) (SumTree.leaf 20 21 (4))) (SumTree.node (SumTree.leaf 20 23 (-2)) (SumTree.leaf 20 24 (-1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 21 19 (-2)) (SumTree.leaf 21 20 (4))) (SumTree.node (SumTree.leaf 21 21 (-4)) (SumTree.leaf 21 24 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 22 17 (1)) (SumTree.leaf 22 19 (-1))) (SumTree.node (SumTree.leaf 22 22 (-2)) (SumTree.leaf 22 23 (2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 23 19 (4)) (SumTree.leaf 23 20 (-2))) (SumTree.node (SumTree.leaf 23 22 (2)) (SumTree.leaf 23 23 (-4)))) (SumTree.node (SumTree.node (SumTree.leaf 24 18 (1)) (SumTree.leaf 24 20 (-1))) (SumTree.node (SumTree.leaf 24 21 (2)) (SumTree.leaf 24 24 (-2))))))))
private theorem sparseM_eq_16 : countPairsS ((List.range 120).map (fun k => (signedOidNat 2 k, signedOidNat k 15, signedSgnInt 2 k * signedSgnInt k 15))) = treeToList sparseTree16 := rfl
private def sparseTree17 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 6 (1)) (SumTree.leaf 2 7 (1))) (SumTree.node (SumTree.leaf 6 2 (1)) (SumTree.leaf 6 6 (-1)))) (SumTree.node (SumTree.node (SumTree.leaf 7 2 (1)) (SumTree.leaf 7 7 (-1))) (SumTree.node (SumTree.leaf 8 9 (3)) (SumTree.node (SumTree.leaf 9 8 (3)) (SumTree.leaf 10 17 (1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 11 20 (3)) (SumTree.leaf 12 19 (3))) (SumTree.node (SumTree.leaf 13 18 (1)) (SumTree.node (SumTree.leaf 14 21 (-6)) (SumTree.leaf 14 23 (6))))) (SumTree.node (SumTree.node (SumTree.leaf 15 19 (3)) (SumTree.leaf 15 24 (-3))) (SumTree.node (SumTree.leaf 16 20 (-3)) (SumTree.node (SumTree.leaf 16 22 (3)) (SumTree.leaf 17 10 (1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 17 18 (-1)) (SumTree.leaf 18 13 (1))) (SumTree.node (SumTree.leaf 18 17 (-1)) (SumTree.leaf 19 12 (3)))) (SumTree.node (SumTree.node (SumTree.leaf 19 15 (3)) (SumTree.leaf 19 20 (-3))) (SumTree.node (SumTree.leaf 19 22 (3)) (SumTree.node (SumTree.leaf 20 11 (3)) (SumTree.leaf 20 16 (-3)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 20 19 (-3)) (SumTree.leaf 20 24 (3))) (SumTree.node (SumTree.leaf 21 14 (-6)) (SumTree.node (SumTree.leaf 21 21 (6)) (SumTree.leaf 22 16 (3))))) (SumTree.node (SumTree.node (SumTree.leaf 22 19 (3)) (SumTree.leaf 23 14 (6))) (SumTree.node (SumTree.leaf 23 23 (6)) (SumTree.node (SumTree.leaf 24 15 (-3)) (SumTree.leaf 24 20 (3))))))))
private theorem sparseM_eq_17 : countPairsS ((List.range 120).map (fun k => (signedOidNat 2 k, signedOidNat k 42, signedSgnInt 2 k * signedSgnInt k 42))) = treeToList sparseTree17 := rfl
private def sparseTree18 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 6 (1)) (SumTree.leaf 2 7 (1))) (SumTree.node (SumTree.leaf 6 2 (1)) (SumTree.leaf 6 7 (-1)))) (SumTree.node (SumTree.node (SumTree.leaf 7 2 (1)) (SumTree.leaf 7 6 (-1))) (SumTree.node (SumTree.leaf 8 8 (3)) (SumTree.node (SumTree.leaf 9 9 (3)) (SumTree.leaf 10 18 (1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 11 19 (3)) (SumTree.leaf 12 20 (3))) (SumTree.node (SumTree.leaf 13 17 (1)) (SumTree.node (SumTree.leaf 14 21 (6)) (SumTree.leaf 14 23 (-6))))) (SumTree.node (SumTree.node (SumTree.leaf 15 20 (3)) (SumTree.leaf 15 22 (-3))) (SumTree.node (SumTree.leaf 16 19 (-3)) (SumTree.node (SumTree.leaf 16 24 (3)) (SumTree.leaf 17 13 (1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 17 17 (-1)) (SumTree.leaf 18 10 (1))) (SumTree.node (SumTree.leaf 18 18 (-1)) (SumTree.leaf 19 11 (3)))) (SumTree.node (SumTree.node (SumTree.leaf 19 16 (-3)) (SumTree.leaf 19 19 (-3))) (SumTree.node (SumTree.leaf 19 24 (3)) (SumTree.node (SumTree.leaf 20 12 (3)) (SumTree.leaf 20 15 (3)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 20 20 (-3)) (SumTree.leaf 20 22 (3))) (SumTree.node (SumTree.leaf 21 14 (6)) (SumTree.node (SumTree.leaf 21 23 (6)) (SumTree.leaf 22 15 (-3))))) (SumTree.node (SumTree.node (SumTree.leaf 22 20 (3)) (SumTree.leaf 23 14 (-6))) (SumTree.node (SumTree.leaf 23 21 (6)) (SumTree.node (SumTree.leaf 24 16 (3)) (SumTree.leaf 24 19 (3))))))))
private theorem sparseM_eq_18 : countPairsS ((List.range 120).map (fun k => (signedOidNat 2 k, signedOidNat k 43, signedSgnInt 2 k * signedSgnInt k 43))) = treeToList sparseTree18 := rfl
private def sparseTree19 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 8 (1)) (SumTree.leaf 2 9 (1))) (SumTree.node (SumTree.leaf 6 2 (1)) (SumTree.leaf 6 8 (-1)))) (SumTree.node (SumTree.node (SumTree.leaf 7 2 (1)) (SumTree.leaf 7 9 (-1))) (SumTree.node (SumTree.leaf 8 7 (1)) (SumTree.leaf 8 8 (2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 9 6 (1)) (SumTree.leaf 9 9 (2))) (SumTree.node (SumTree.leaf 10 19 (1)) (SumTree.leaf 11 21 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 11 22 (1)) (SumTree.leaf 12 23 (2))) (SumTree.node (SumTree.leaf 12 24 (1)) (SumTree.node (SumTree.leaf 13 20 (1)) (SumTree.leaf 14 19 (2))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 14 20 (-2)) (SumTree.leaf 14 21 (2))) (SumTree.node (SumTree.leaf 14 22 (2)) (SumTree.leaf 14 23 (-2)))) (SumTree.node (SumTree.node (SumTree.leaf 14 24 (-2)) (SumTree.leaf 15 17 (1))) (SumTree.node (SumTree.leaf 15 19 (-1)) (SumTree.node (SumTree.leaf 15 20 (2)) (SumTree.leaf 15 21 (-2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 16 18 (-1)) (SumTree.leaf 16 19 (-2))) (SumTree.node (SumTree.leaf 16 20 (1)) (SumTree.leaf 16 23 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 17 12 (1)) (SumTree.leaf 17 20 (-1))) (SumTree.node (SumTree.leaf 18 11 (1)) (SumTree.node (SumTree.leaf 18 19 (-1)) (SumTree.leaf 19 10 (1)))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 19 11 (2)) (SumTree.leaf 19 14 (2))) (SumTree.node (SumTree.leaf 19 15 (-1)) (SumTree.leaf 19 20 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 19 21 (-2)) (SumTree.leaf 19 22 (-1))) (SumTree.node (SumTree.leaf 19 23 (2)) (SumTree.leaf 20 12 (2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 20 13 (1)) (SumTree.leaf 20 14 (-2))) (SumTree.node (SumTree.leaf 20 16 (1)) (SumTree.leaf 20 19 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 20 21 (2)) (SumTree.leaf 20 23 (-2))) (SumTree.node (SumTree.leaf 20 24 (-1)) (SumTree.node (SumTree.leaf 21 14 (2)) (SumTree.leaf 21 15 (-2))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 21 16 (-2)) (SumTree.leaf 21 20 (2))) (SumTree.node (SumTree.leaf 21 23 (2)) (SumTree.leaf 21 24 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 22 14 (2)) (SumTree.leaf 22 16 (-1))) (SumTree.node (SumTree.leaf 22 17 (1)) (SumTree.node (SumTree.leaf 22 20 (2)) (SumTree.leaf 23 14 (-2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 23 15 (2)) (SumTree.leaf 23 16 (2))) (SumTree.node (SumTree.leaf 23 19 (2)) (SumTree.leaf 23 21 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 23 22 (2)) (SumTree.leaf 24 14 (-2))) (SumTree.node (SumTree.leaf 24 15 (1)) (SumTree.node (SumTree.leaf 24 18 (1)) (SumTree.leaf 24 19 (2)))))))))
private theorem sparseM_eq_19 : countPairsS ((List.range 120).map (fun k => (signedOidNat 2 k, signedOidNat k 44, signedSgnInt 2 k * signedSgnInt k 44))) = treeToList sparseTree19 := rfl
private def sparseTree20 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 8 (1)) (SumTree.leaf 2 9 (1))) (SumTree.node (SumTree.leaf 6 2 (1)) (SumTree.leaf 6 9 (-1)))) (SumTree.node (SumTree.node (SumTree.leaf 7 2 (1)) (SumTree.leaf 7 8 (-1))) (SumTree.node (SumTree.leaf 8 6 (1)) (SumTree.leaf 8 9 (2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 9 7 (1)) (SumTree.leaf 9 8 (2))) (SumTree.node (SumTree.leaf 10 20 (1)) (SumTree.leaf 11 23 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 11 24 (1)) (SumTree.leaf 12 21 (2))) (SumTree.node (SumTree.leaf 12 22 (1)) (SumTree.node (SumTree.leaf 13 19 (1)) (SumTree.leaf 14 19 (-2))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 14 20 (2)) (SumTree.leaf 14 21 (-2))) (SumTree.node (SumTree.leaf 14 22 (-2)) (SumTree.leaf 14 23 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 14 24 (2)) (SumTree.leaf 15 18 (1))) (SumTree.node (SumTree.leaf 15 19 (2)) (SumTree.node (SumTree.leaf 15 20 (-1)) (SumTree.leaf 15 23 (-2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 16 17 (-1)) (SumTree.leaf 16 19 (1))) (SumTree.node (SumTree.leaf 16 20 (-2)) (SumTree.leaf 16 21 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 17 11 (1)) (SumTree.leaf 17 19 (-1))) (SumTree.node (SumTree.leaf 18 12 (1)) (SumTree.node (SumTree.leaf 18 20 (-1)) (SumTree.leaf 19 12 (2)))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 19 13 (1)) (SumTree.leaf 19 14 (-2))) (SumTree.node (SumTree.leaf 19 16 (1)) (SumTree.leaf 19 19 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 19 21 (2)) (SumTree.leaf 19 23 (-2))) (SumTree.node (SumTree.leaf 19 24 (-1)) (SumTree.leaf 20 10 (1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 20 11 (2)) (SumTree.leaf 20 14 (2))) (SumTree.node (SumTree.leaf 20 15 (-1)) (SumTree.leaf 20 20 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 20 21 (-2)) (SumTree.leaf 20 22 (-1))) (SumTree.node (SumTree.leaf 20 23 (2)) (SumTree.node (SumTree.leaf 21 14 (-2)) (SumTree.leaf 21 15 (2))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 21 16 (2)) (SumTree.leaf 21 19 (2))) (SumTree.node (SumTree.leaf 21 21 (2)) (SumTree.leaf 21 22 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 22 14 (-2)) (SumTree.leaf 22 15 (1))) (SumTree.node (SumTree.leaf 22 18 (1)) (SumTree.node (SumTree.leaf 22 19 (2)) (SumTree.leaf 23 14 (2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 23 15 (-2)) (SumTree.leaf 23 16 (-2))) (SumTree.node (SumTree.leaf 23 20 (2)) (SumTree.leaf 23 23 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 23 24 (2)) (SumTree.leaf 24 14 (2))) (SumTree.node (SumTree.leaf 24 16 (-1)) (SumTree.node (SumTree.leaf 24 17 (1)) (SumTree.leaf 24 20 (2)))))))))
private theorem sparseM_eq_20 : countPairsS ((List.range 120).map (fun k => (signedOidNat 2 k, signedOidNat k 47, signedSgnInt 2 k * signedSgnInt k 47))) = treeToList sparseTree20 := rfl
private def sparseTree21 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 8 (1)) (SumTree.leaf 2 9 (1))) (SumTree.node (SumTree.leaf 6 9 (1)) (SumTree.node (SumTree.leaf 7 8 (1)) (SumTree.leaf 8 2 (1))))) (SumTree.node (SumTree.node (SumTree.leaf 8 7 (1)) (SumTree.leaf 8 8 (1))) (SumTree.node (SumTree.leaf 8 9 (-1)) (SumTree.node (SumTree.leaf 9 2 (1)) (SumTree.leaf 9 6 (1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 9 8 (-1)) (SumTree.leaf 9 9 (1))) (SumTree.node (SumTree.leaf 10 21 (1)) (SumTree.node (SumTree.leaf 11 19 (1)) (SumTree.leaf 11 21 (1))))) (SumTree.node (SumTree.node (SumTree.leaf 11 22 (1)) (SumTree.node (SumTree.leaf 12 20 (1)) (SumTree.leaf 12 23 (1)))) (SumTree.node (SumTree.leaf 12 24 (1)) (SumTree.node (SumTree.leaf 13 23 (1)) (SumTree.leaf 14 17 (-1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 14 18 (1)) (SumTree.leaf 14 19 (2))) (SumTree.node (SumTree.leaf 14 20 (-2)) (SumTree.node (SumTree.leaf 14 21 (2)) (SumTree.leaf 14 22 (1))))) (SumTree.node (SumTree.node (SumTree.leaf 14 23 (-2)) (SumTree.node (SumTree.leaf 14 24 (-1)) (SumTree.leaf 15 19 (-2)))) (SumTree.node (SumTree.leaf 15 20 (1)) (SumTree.node (SumTree.leaf 15 22 (-1)) (SumTree.leaf 15 23 (2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 16 19 (-1)) (SumTree.leaf 16 20 (2))) (SumTree.node (SumTree.leaf 16 21 (-2)) (SumTree.node (SumTree.leaf 16 24 (1)) (SumTree.leaf 17 14 (-1))))) (SumTree.node (SumTree.node (SumTree.leaf 17 21 (1)) (SumTree.node (SumTree.leaf 18 14 (1)) (SumTree.leaf 18 23 (1)))) (SumTree.node (SumTree.leaf 19 11 (1)) (SumTree.node (SumTree.leaf 19 14 (2)) (SumTree.leaf 19 15 (-2)))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 19 16 (-1)) (SumTree.leaf 19 19 (-1))) (SumTree.node (SumTree.leaf 19 20 (2)) (SumTree.node (SumTree.leaf 19 23 (2)) (SumTree.leaf 19 24 (1))))) (SumTree.node (SumTree.node (SumTree.leaf 20 12 (1)) (SumTree.leaf 20 14 (-2))) (SumTree.node (SumTree.leaf 20 15 (1)) (SumTree.node (SumTree.leaf 20 16 (2)) (SumTree.leaf 20 19 (2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 20 20 (-1)) (SumTree.leaf 20 21 (2))) (SumTree.node (SumTree.leaf 20 22 (1)) (SumTree.node (SumTree.leaf 21 10 (1)) (SumTree.leaf 21 11 (1))))) (SumTree.node (SumTree.node (SumTree.leaf 21 14 (2)) (SumTree.node (SumTree.leaf 21 16 (-2)) (SumTree.leaf 21 17 (1)))) (SumTree.node (SumTree.leaf 21 20 (2)) (SumTree.node (SumTree.leaf 21 21 (-1)) (SumTree.leaf 21 22 (-1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 21 23 (1)) (SumTree.leaf 22 11 (1))) (SumTree.node (SumTree.leaf 22 14 (1)) (SumTree.node (SumTree.leaf 22 15 (-1)) (SumTree.leaf 22 20 (1))))) (SumTree.node (SumTree.node (SumTree.leaf 22 21 (-1)) (SumTree.node (SumTree.leaf 22 24 (1)) (SumTree.leaf 23 12 (1)))) (SumTree.node (SumTree.leaf 23 13 (1)) (SumTree.node (SumTree.leaf 23 14 (-2)) (SumTree.leaf 23 15 (2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 23 18 (1)) (SumTree.leaf 23 19 (2))) (SumTree.node (SumTree.leaf 23 21 (1)) (SumTree.node (SumTree.leaf 23 23 (-1)) (SumTree.leaf 23 24 (-1))))) (SumTree.node (SumTree.node (SumTree.leaf 24 12 (1)) (SumTree.node (SumTree.leaf 24 14 (-1)) (SumTree.leaf 24 16 (1)))) (SumTree.node (SumTree.leaf 24 19 (1)) (SumTree.node (SumTree.leaf 24 22 (1)) (SumTree.leaf 24 23 (-1)))))))))
private theorem sparseM_eq_21 : countPairsS ((List.range 120).map (fun k => (signedOidNat 2 k, signedOidNat k 52, signedSgnInt 2 k * signedSgnInt k 52))) = treeToList sparseTree21 := rfl
private def sparseTree22 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 8 (1)) (SumTree.leaf 2 9 (1))) (SumTree.node (SumTree.leaf 6 6 (1)) (SumTree.leaf 7 7 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 8 2 (1)) (SumTree.leaf 8 8 (2))) (SumTree.node (SumTree.leaf 8 9 (-1)) (SumTree.leaf 9 2 (1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 9 8 (-1)) (SumTree.leaf 9 9 (2))) (SumTree.node (SumTree.leaf 10 22 (1)) (SumTree.leaf 11 19 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 11 21 (2)) (SumTree.leaf 12 20 (1))) (SumTree.node (SumTree.leaf 12 23 (2)) (SumTree.leaf 13 24 (1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 14 19 (4)) (SumTree.leaf 14 20 (-4))) (SumTree.node (SumTree.leaf 14 21 (2)) (SumTree.leaf 14 23 (-2)))) (SumTree.node (SumTree.node (SumTree.leaf 15 18 (-1)) (SumTree.leaf 15 20 (1))) (SumTree.node (SumTree.leaf 15 21 (-2)) (SumTree.leaf 15 24 (2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 16 17 (1)) (SumTree.leaf 16 19 (-1))) (SumTree.node (SumTree.leaf 16 22 (-2)) (SumTree.leaf 16 23 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 17 16 (1)) (SumTree.leaf 17 19 (1))) (SumTree.node (SumTree.leaf 18 15 (-1)) (SumTree.node (SumTree.leaf 18 20 (1)) (SumTree.leaf 19 11 (1)))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 19 14 (4)) (SumTree.leaf 19 16 (-1))) (SumTree.node (SumTree.leaf 19 17 (1)) (SumTree.leaf 19 19 (-1)))) (SumTree.node (SumTree.node (SumTree.leaf 19 20 (2)) (SumTree.leaf 19 23 (2))) (SumTree.node (SumTree.leaf 20 12 (1)) (SumTree.leaf 20 14 (-4))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 20 15 (1)) (SumTree.leaf 20 18 (1))) (SumTree.node (SumTree.leaf 20 19 (2)) (SumTree.leaf 20 20 (-1)))) (SumTree.node (SumTree.node (SumTree.leaf 20 21 (2)) (SumTree.leaf 21 11 (2))) (SumTree.node (SumTree.leaf 21 14 (2)) (SumTree.leaf 21 15 (-2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 21 20 (2)) (SumTree.leaf 21 21 (-2))) (SumTree.node (SumTree.leaf 21 24 (2)) (SumTree.leaf 22 10 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 22 16 (-2)) (SumTree.leaf 22 22 (-1))) (SumTree.node (SumTree.leaf 22 23 (2)) (SumTree.leaf 23 12 (2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 23 14 (-2)) (SumTree.leaf 23 16 (2))) (SumTree.node (SumTree.leaf 23 19 (2)) (SumTree.leaf 23 22 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 23 23 (-2)) (SumTree.leaf 24 13 (1))) (SumTree.node (SumTree.leaf 24 15 (2)) (SumTree.node (SumTree.leaf 24 21 (2)) (SumTree.leaf 24 24 (-1)))))))))
private theorem sparseM_eq_22 : countPairsS ((List.range 120).map (fun k => (signedOidNat 2 k, signedOidNat k 56, signedSgnInt 2 k * signedSgnInt k 56))) = treeToList sparseTree22 := rfl
private def sparseTree23 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 8 (1)) (SumTree.leaf 2 9 (1))) (SumTree.node (SumTree.leaf 6 8 (1)) (SumTree.node (SumTree.leaf 7 9 (1)) (SumTree.leaf 8 2 (1))))) (SumTree.node (SumTree.node (SumTree.leaf 8 6 (1)) (SumTree.leaf 8 8 (-1))) (SumTree.node (SumTree.leaf 8 9 (1)) (SumTree.node (SumTree.leaf 9 2 (1)) (SumTree.leaf 9 7 (1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 9 8 (1)) (SumTree.leaf 9 9 (-1))) (SumTree.node (SumTree.leaf 10 23 (1)) (SumTree.node (SumTree.leaf 11 20 (1)) (SumTree.leaf 11 23 (1))))) (SumTree.node (SumTree.node (SumTree.leaf 11 24 (1)) (SumTree.node (SumTree.leaf 12 19 (1)) (SumTree.leaf 12 21 (1)))) (SumTree.node (SumTree.leaf 12 22 (1)) (SumTree.node (SumTree.leaf 13 21 (1)) (SumTree.leaf 14 17 (1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 14 18 (-1)) (SumTree.leaf 14 19 (-2))) (SumTree.node (SumTree.leaf 14 20 (2)) (SumTree.node (SumTree.leaf 14 21 (-2)) (SumTree.leaf 14 22 (-1))))) (SumTree.node (SumTree.node (SumTree.leaf 14 23 (2)) (SumTree.node (SumTree.leaf 14 24 (1)) (SumTree.leaf 15 19 (1)))) (SumTree.node (SumTree.leaf 15 20 (-2)) (SumTree.node (SumTree.leaf 15 21 (2)) (SumTree.leaf 15 24 (-1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 16 19 (2)) (SumTree.leaf 16 20 (-1))) (SumTree.node (SumTree.leaf 16 22 (1)) (SumTree.node (SumTree.leaf 16 23 (-2)) (SumTree.leaf 17 14 (1))))) (SumTree.node (SumTree.node (SumTree.leaf 17 23 (1)) (SumTree.node (SumTree.leaf 18 14 (-1)) (SumTree.leaf 18 21 (1)))) (SumTree.node (SumTree.leaf 19 12 (1)) (SumTree.node (SumTree.leaf 19 14 (-2)) (SumTree.leaf 19 15 (1)))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 19 16 (2)) (SumTree.leaf 19 19 (2))) (SumTree.node (SumTree.leaf 19 20 (-1)) (SumTree.node (SumTree.leaf 19 21 (2)) (SumTree.leaf 19 22 (1))))) (SumTree.node (SumTree.node (SumTree.leaf 20 11 (1)) (SumTree.leaf 20 14 (2))) (SumTree.node (SumTree.leaf 20 15 (-2)) (SumTree.node (SumTree.leaf 20 16 (-1)) (SumTree.leaf 20 19 (-1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 20 20 (2)) (SumTree.leaf 20 23 (2))) (SumTree.node (SumTree.leaf 20 24 (1)) (SumTree.node (SumTree.leaf 21 12 (1)) (SumTree.leaf 21 13 (1))))) (SumTree.node (SumTree.node (SumTree.leaf 21 14 (-2)) (SumTree.node (SumTree.leaf 21 15 (2)) (SumTree.leaf 21 18 (1)))) (SumTree.node (SumTree.leaf 21 19 (2)) (SumTree.node (SumTree.leaf 21 21 (1)) (SumTree.leaf 21 23 (-1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 21 24 (-1)) (SumTree.leaf 22 12 (1))) (SumTree.node (SumTree.leaf 22 14 (-1)) (SumTree.node (SumTree.leaf 22 16 (1)) (SumTree.leaf 22 19 (1))))) (SumTree.node (SumTree.node (SumTree.leaf 22 22 (1)) (SumTree.node (SumTree.leaf 22 23 (-1)) (SumTree.leaf 23 10 (1)))) (SumTree.node (SumTree.leaf 23 11 (1)) (SumTree.node (SumTree.leaf 23 14 (2)) (SumTree.leaf 23 16 (-2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 23 17 (1)) (SumTree.leaf 23 20 (2))) (SumTree.node (SumTree.leaf 23 21 (-1)) (SumTree.node (SumTree.leaf 23 22 (-1)) (SumTree.leaf 23 23 (1))))) (SumTree.node (SumTree.node (SumTree.leaf 24 11 (1)) (SumTree.node (SumTree.leaf 24 14 (1)) (SumTree.leaf 24 15 (-1)))) (SumTree.node (SumTree.leaf 24 20 (1)) (SumTree.node (SumTree.leaf 24 21 (-1)) (SumTree.leaf 24 24 (1)))))))))
private theorem sparseM_eq_23 : countPairsS ((List.range 120).map (fun k => (signedOidNat 2 k, signedOidNat k 57, signedSgnInt 2 k * signedSgnInt k 57))) = treeToList sparseTree23 := rfl
private def sparseTree24 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 8 (1)) (SumTree.leaf 2 9 (1))) (SumTree.node (SumTree.leaf 6 7 (1)) (SumTree.leaf 7 6 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 8 2 (1)) (SumTree.leaf 8 8 (-1))) (SumTree.node (SumTree.leaf 8 9 (2)) (SumTree.leaf 9 2 (1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 9 8 (2)) (SumTree.leaf 9 9 (-1))) (SumTree.node (SumTree.leaf 10 24 (1)) (SumTree.leaf 11 20 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 11 23 (2)) (SumTree.leaf 12 19 (1))) (SumTree.node (SumTree.leaf 12 21 (2)) (SumTree.leaf 13 22 (1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 14 19 (-4)) (SumTree.leaf 14 20 (4))) (SumTree.node (SumTree.leaf 14 21 (-2)) (SumTree.leaf 14 23 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 15 17 (-1)) (SumTree.leaf 15 19 (1))) (SumTree.node (SumTree.leaf 15 22 (2)) (SumTree.leaf 15 23 (-2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 16 18 (1)) (SumTree.leaf 16 20 (-1))) (SumTree.node (SumTree.leaf 16 21 (2)) (SumTree.leaf 16 24 (-2)))) (SumTree.node (SumTree.node (SumTree.leaf 17 15 (-1)) (SumTree.leaf 17 20 (1))) (SumTree.node (SumTree.leaf 18 16 (1)) (SumTree.node (SumTree.leaf 18 19 (1)) (SumTree.leaf 19 12 (1)))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 19 14 (-4)) (SumTree.leaf 19 15 (1))) (SumTree.node (SumTree.leaf 19 18 (1)) (SumTree.leaf 19 19 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 19 20 (-1)) (SumTree.leaf 19 21 (2))) (SumTree.node (SumTree.leaf 20 11 (1)) (SumTree.leaf 20 14 (4))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 20 16 (-1)) (SumTree.leaf 20 17 (1))) (SumTree.node (SumTree.leaf 20 19 (-1)) (SumTree.leaf 20 20 (2)))) (SumTree.node (SumTree.node (SumTree.leaf 20 23 (2)) (SumTree.leaf 21 12 (2))) (SumTree.node (SumTree.leaf 21 14 (-2)) (SumTree.leaf 21 16 (2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 21 19 (2)) (SumTree.leaf 21 22 (2))) (SumTree.node (SumTree.leaf 21 23 (-2)) (SumTree.leaf 22 13 (1)))) (SumTree.node (SumTree.node (SumTree.leaf 22 15 (2)) (SumTree.leaf 22 21 (2))) (SumTree.node (SumTree.leaf 22 24 (-1)) (SumTree.leaf 23 11 (2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 23 14 (2)) (SumTree.leaf 23 15 (-2))) (SumTree.node (SumTree.leaf 23 20 (2)) (SumTree.leaf 23 21 (-2)))) (SumTree.node (SumTree.node (SumTree.leaf 23 24 (2)) (SumTree.leaf 24 10 (1))) (SumTree.node (SumTree.leaf 24 16 (-2)) (SumTree.node (SumTree.leaf 24 22 (-1)) (SumTree.leaf 24 23 (2)))))))))
private theorem sparseM_eq_24 : countPairsS ((List.range 120).map (fun k => (signedOidNat 2 k, signedOidNat k 59, signedSgnInt 2 k * signedSgnInt k 59))) = treeToList sparseTree24 := rfl
private def sparseTreeOf (o : Nat) : SumTree := (cond (Nat.ble 12 o) (cond (Nat.ble 18 o) (cond (Nat.ble 21 o) (cond (Nat.ble 23 o) (cond (Nat.ble 24 o) sparseTree24 sparseTree23) (cond (Nat.ble 22 o) sparseTree22 sparseTree21)) (cond (Nat.ble 19 o) (cond (Nat.ble 20 o) sparseTree20 sparseTree19) sparseTree18)) (cond (Nat.ble 15 o) (cond (Nat.ble 16 o) (cond (Nat.ble 17 o) sparseTree17 sparseTree16) sparseTree15) (cond (Nat.ble 13 o) (cond (Nat.ble 14 o) sparseTree14 sparseTree13) sparseTree12))) (cond (Nat.ble 6 o) (cond (Nat.ble 9 o) (cond (Nat.ble 10 o) (cond (Nat.ble 11 o) sparseTree11 sparseTree10) sparseTree9) (cond (Nat.ble 7 o) (cond (Nat.ble 8 o) sparseTree8 sparseTree7) sparseTree6)) (cond (Nat.ble 3 o) (cond (Nat.ble 4 o) (cond (Nat.ble 5 o) sparseTree5 sparseTree4) sparseTree3) (cond (Nat.ble 1 o) (cond (Nat.ble 2 o) sparseTree2 sparseTree1) sparseTree0))))
private theorem sparseM_eq (o : Fin 25) :
    countPairsS ((List.range 120).map (fun k => (signedOidNat (orbRepNat o.val).1 k, signedOidNat k (orbRepNat o.val).2, signedSgnInt (orbRepNat o.val).1 k * signedSgnInt k (orbRepNat o.val).2))) = treeToList (sparseTreeOf o.val) := by
  rcases o with ⟨ov, hov⟩; match ov, hov with
  | 0, _ => exact sparseM_eq_0
  | 1, _ => exact sparseM_eq_1
  | 2, _ => exact sparseM_eq_2
  | 3, _ => exact sparseM_eq_3
  | 4, _ => exact sparseM_eq_4
  | 5, _ => exact sparseM_eq_5
  | 6, _ => exact sparseM_eq_6
  | 7, _ => exact sparseM_eq_7
  | 8, _ => exact sparseM_eq_8
  | 9, _ => exact sparseM_eq_9
  | 10, _ => exact sparseM_eq_10
  | 11, _ => exact sparseM_eq_11
  | 12, _ => exact sparseM_eq_12
  | 13, _ => exact sparseM_eq_13
  | 14, _ => exact sparseM_eq_14
  | 15, _ => exact sparseM_eq_15
  | 16, _ => exact sparseM_eq_16
  | 17, _ => exact sparseM_eq_17
  | 18, _ => exact sparseM_eq_18
  | 19, _ => exact sparseM_eq_19
  | 20, _ => exact sparseM_eq_20
  | 21, _ => exact sparseM_eq_21
  | 22, _ => exact sparseM_eq_22
  | 23, _ => exact sparseM_eq_23
  | 24, _ => exact sparseM_eq_24
  | _ + 25, h => omega
private theorem mulO_eq_evalTree (o : Fin 25) (vA vB : Vec25) :
    v2fn (mul25V vA vB) o.val = evalTree (fun p q => v2fn vA p * v2fn vB q) (sparseTreeOf o.val) := by
  rcases o with ⟨ov, hov⟩; match ov, hov with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | 16, _ => rfl
  | 17, _ => rfl
  | 18, _ => rfl
  | 19, _ => rfl
  | 20, _ => rfl
  | 21, _ => rfl
  | 22, _ => rfl
  | 23, _ => rfl
  | 24, _ => rfl
  | _ + 25, h => omega

private def insFin (x : Fin 120) : List (Fin 120) → List (Fin 120)
  | [] => [x] | y :: ys => cond (Nat.ble x.val y.val) (x :: y :: ys) (y :: insFin x ys)
private def sortFin : List (Fin 120) → List (Fin 120) | [] => [] | x :: xs => insFin x (sortFin xs)
private def sumList (l : List (Fin 120)) (f : Fin 120 → Int) : Int := l.foldl (fun acc k => acc + f k) 0
private theorem sumList_cons (x : Fin 120) (l : List (Fin 120)) (f : Fin 120 → Int) : sumList (x :: l) f = f x + sumList l f := by
  unfold sumList; simp only [List.foldl_cons, Int.zero_add]; exact foldl_add_shift l f (f x)
private theorem sumList_insFin (x : Fin 120) (l : List (Fin 120)) (f : Fin 120 → Int) : sumList (insFin x l) f = f x + sumList l f := by
  induction l with | nil => simp [insFin, sumList] | cons y ys ih =>
    unfold insFin; cases Nat.ble x.val y.val <;> simp only [Bool.cond_true, Bool.cond_false]
    · rw [sumList_cons, ih, sumList_cons]; omega
    · rw [sumList_cons, sumList_cons]
private theorem sumList_sortFin (l : List (Fin 120)) (f : Fin 120 → Int) : sumList (sortFin l) f = sumList l f := by
  induction l with | nil => simp [sortFin, sumList] | cons x xs ih => rw [sortFin, sumList_insFin, ih, sumList_cons]
private theorem sumList_map (l : List (Fin 120)) (p : Fin 120 → Fin 120) (f : Fin 120 → Int) : sumList (l.map p) f = sumList l (fun k => f (p k)) := by
  induction l with | nil => simp [sumList] | cons x xs ih => simp only [List.map_cons]; rw [sumList_cons, ih, sumList_cons]
private def insNat (x : Nat) : List Nat → List Nat | [] => [x] | y :: ys => cond (Nat.ble x y) (x :: y :: ys) (y :: insNat x ys)
private def sortNat : List Nat → List Nat | [] => [] | x :: xs => insNat x (sortNat xs)
private theorem map_val_insFin (x : Fin 120) (l : List (Fin 120)) : (insFin x l).map Fin.val = insNat x.val (l.map Fin.val) := by
  induction l with | nil => rfl | cons y ys ih => unfold insFin insNat; cases h : Nat.ble x.val y.val <;> simp [h, ih]
private theorem map_val_sortFin (l : List (Fin 120)) : (sortFin l).map Fin.val = sortNat (l.map Fin.val) := by
  induction l with | nil => rfl | cons x xs ih => simp [sortFin, sortNat, map_val_insFin, ih]
private theorem list_eq_of_map_val {l1 l2 : List (Fin 120)} (h : l1.map Fin.val = l2.map Fin.val) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 with | nil => rfl | cons _ _ => simp at h
  | cons a t1 ih => cases l2 with | nil => simp at h | cons b t2 => simp only [List.map_cons, List.cons.injEq] at h; rw [Fin.ext h.1, ih h.2]
private theorem sortNat_genP_chk : allNat 4 (fun g => sortNat ((List.range 120).map (genPNat g)) == List.range 120) = true := rfl
private theorem finRange_map_val : (List.finRange 120).map Fin.val = List.range 120 := rfl
private theorem sortFin_map_genP (g : Fin 4) : sortFin ((List.finRange 120).map (genP g)) = List.finRange 120 := by
  apply list_eq_of_map_val; rw [map_val_sortFin, finRange_map_val, List.map_map]
  have hm : ((List.finRange 120).map (Fin.val ∘ genP g)) = ((List.finRange 120).map Fin.val).map (genPNat g.val) := by rw [List.map_map]; rfl
  rw [hm, finRange_map_val]; exact beq_iff_eq.mp (allNat_true sortNat_genP_chk g.val g.isLt)
theorem sumFin120_genP (g : Fin 4) (f : Fin 120 → Int) : sumFin120 (fun k => f (genP g k)) = sumFin120 f := by
  change sumList (List.finRange 120) (fun k => f (genP g k)) = sumList (List.finRange 120) f
  rw [← sumList_map, ← sumList_sortFin, sortFin_map_genP]

theorem matOf25_symm (v : Nat → Int) (r c : Fin 120) : matOf25 v r c = matOf25 v c r := by
  unfold matOf25; rw [signedSgn_symm, signedOid_symm]
theorem matOf25_wf4_inv (v : Nat → Int) (g : Fin 4) (r c : Fin 120) :
    matOf25 v (genP g r) (genP g c) = (genSgn g r * genSgn g c) * matOf25 v r c := by
  unfold matOf25; rw [signedSgn_wf4_inv, signedOid_wf4_inv, Int.mul_assoc]
theorem matOf25_applyWord (v : Nat → Int) (wd : List (Fin 4)) (r c : Fin 120) :
    matOf25 v (applyWord wd r) (applyWord wd c) = (applyWordSgn wd r * applyWordSgn wd c) * matOf25 v r c := by
  induction wd generalizing r c with
  | nil => simp [applyWord, applyWordSgn]
  | cons g tl ih =>
    simp only [applyWord, applyWordSgn]; rw [ih (genP g r) (genP g c), matOf25_wf4_inv]
    have hsr := genSgn_pm g r; have hsc := genSgn_pm g c
    have hwr := applyWordSgn_pm tl (genP g r); have hwc := applyWordSgn_pm tl (genP g c)
    rcases hsr with a | a <;> rcases hsc with b | b <;> rcases hwr with c1 | c1 <;> rcases hwc with d1 | d1 <;>
      rw [a, b, c1, d1] <;> simp [Int.neg_mul, Int.mul_neg]
theorem matMul120_wf4_inv (vA vB : Nat → Int) (g : Fin 4) (r c : Fin 120) :
    matMul120 (matOf25 vA) (matOf25 vB) (genP g r) (genP g c) = (genSgn g r * genSgn g c) * matMul120 (matOf25 vA) (matOf25 vB) r c := by
  unfold matMul120
  rw [← sumFin120_genP g (fun k => matOf25 vA (genP g r) k * matOf25 vB k (genP g c)), ← sumFin120_mul_left]
  apply sumFin120_ext; intro k; rw [matOf25_wf4_inv vA g r k, matOf25_wf4_inv vB g k c]
  have hsr := genSgn_pm g r; have hsk := genSgn_pm g k; have hsc := genSgn_pm g c
  rcases hsr with a | a <;> rcases hsk with b | b <;> rcases hsc with d | d <;>
    rw [a, b, d] <;> simp [Int.neg_mul, Int.mul_neg]
theorem matMul120_applyWord (vA vB : Nat → Int) (wd : List (Fin 4)) (r c : Fin 120) :
    matMul120 (matOf25 vA) (matOf25 vB) (applyWord wd r) (applyWord wd c) = (applyWordSgn wd r * applyWordSgn wd c) * matMul120 (matOf25 vA) (matOf25 vB) r c := by
  induction wd generalizing r c with
  | nil => simp [applyWord, applyWordSgn]
  | cons g tl ih =>
    simp only [applyWord, applyWordSgn]; rw [ih (genP g r) (genP g c), matMul120_wf4_inv]
    have hsr := genSgn_pm g r; have hsc := genSgn_pm g c
    have hwr := applyWordSgn_pm tl (genP g r); have hwc := applyWordSgn_pm tl (genP g c)
    rcases hsr with a | a <;> rcases hsc with b | b <;> rcases hwr with c1 | c1 <;> rcases hwc with d1 | d1 <;>
      rw [a, b, c1, d1] <;> simp [Int.neg_mul, Int.mul_neg]
theorem matMul120_transpose_25 (vA vB : Nat → Int) (r c : Fin 120) :
    matMul120 (matOf25 vA) (matOf25 vB) c r = matMul120 (matOf25 vB) (matOf25 vA) r c := by
  unfold matMul120; apply sumFin120_ext; intro k; rw [matOf25_symm vA c k, matOf25_symm vB k r, Int.mul_comm]
theorem mul25V_eq_matMul120_rep (vA vB : Vec25) (o : Fin 25) :
    v2fn (mul25V vA vB) o.val = matMul120 (matOf25 (v2fn vA)) (matOf25 (v2fn vB)) (orbRep o).1 (orbRep o).2 := by
  rw [mulO_eq_evalTree o vA vB, evalTree_eq_sumMultL, ← sparseM_eq o, sumMultL_countPairsS, sumMultL_map_range]
  unfold matMul120 matOf25 orbRep; dsimp only; apply sumFin120_ext; intro k
  have h1 : (signedSgnInt (orbRepNat o.val).1 k.val * signedSgnInt k.val (orbRepNat o.val).2) * (v2fn vA (signedOidNat (orbRepNat o.val).1 k.val) * v2fn vB (signedOidNat k.val (orbRepNat o.val).2)) =
      (signedSgnInt (orbRepNat o.val).1 k.val * v2fn vA (signedOidNat (orbRepNat o.val).1 k.val)) * (signedSgnInt k.val (orbRepNat o.val).2 * v2fn vB (signedOidNat k.val (orbRepNat o.val).2)) := by
    rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (signedSgnInt k.val (orbRepNat o.val).2), Int.mul_comm (signedSgnInt k.val (orbRepNat o.val).2) (v2fn vA _), Int.mul_assoc]
  exact h1
private theorem matOf25_vanish (v : Vec25) (r c : Fin 120) (h : ¬(signedOidNat r.val c.val < 25)) : matOf25 (v2fn v) r c = 0 := by
  have hlt := signedOidNat_lt26 r c; have h25 : signedOidNat r.val c.val = 25 := by omega
  unfold matOf25; rw [h25]; change signedSgnInt r.val c.val * (0 : Int) = 0; simp
private theorem eq_of_pm_mul_eq {s a b : Int} (hs : s = 1 ∨ s = -1) (h : s * a = s * b) : a = b := by
  rcases hs with rfl | rfl <;> omega
private theorem v2fn_scale25V (s : Int) (v : Vec25) (o : Nat) : v2fn (scale25V s v) o = s * v2fn v o := by
  unfold v2fn scale25V; simp only [int_mul_eq, cond_scale2_zero, cond_scale2]
private theorem v2fn_add25V (a b : Vec25) (o : Nat) : v2fn (add25V a b) o = v2fn a o + v2fn b o := by
  unfold v2fn add25V; simp only [int_add_eq, cond_add2_zero, cond_add2]
private theorem cond_zero {b : Bool} : cond b (0 : Int) 0 = 0 := by cases b <;> rfl
private theorem v2fn_zero25V (o : Nat) : v2fn zero25V o = 0 := by
  unfold v2fn zero25V; simp only [cond_zero]

private theorem signedOid_applyWord (wd : List (Fin 4)) (r c : Fin 120) : signedOidNat (applyWord wd r).val (applyWord wd c).val = signedOidNat r.val c.val := by
  induction wd generalizing r c with | nil => rfl | cons g tl ih => simp only [applyWord]; rw [ih (genP g r) (genP g c), signedOid_wf4_inv]
private theorem oddSgnVal_applyWord (wd : List (Fin 4)) (r c : Fin 120) :
    oddSgnVal (emElem (applyWord wd r).val).1 (emElem (applyWord wd r).val).2 (emElem (applyWord wd c).val).1 (emElem (applyWord wd c).val).2 =
    (applyWordSgn wd r * applyWordSgn wd c) * oddSgnVal (emElem r.val).1 (emElem r.val).2 (emElem c.val).1 (emElem c.val).2 := by
  induction wd generalizing r c with
  | nil => simp [applyWord, applyWordSgn]
  | cons g tl ih =>
    simp only [applyWord, applyWordSgn]; rw [ih (genP g r) (genP g c), oddSgnVal_wf4_inv]
    have hsr := genSgn_pm g r; have hsc := genSgn_pm g c
    have hwr := applyWordSgn_pm tl (genP g r); have hwc := applyWordSgn_pm tl (genP g c)
    rcases hsr with a | a <;> rcases hsc with b | b <;> rcases hwr with c1 | c1 <;> rcases hwc with d1 | d1 <;>
      rw [a, b, c1, d1] <;> simp [Int.neg_mul, Int.mul_neg]
private theorem vanish_iff_base_chk : all120 (fun c =>
    ((signedOidNat 0 c == 25) == (oddSgnVal (emElem 0).1 (emElem 0).2 (emElem c).1 (emElem c).2 == 0)) &&
    ((signedOidNat 2 c == 25) == (oddSgnVal (emElem 2).1 (emElem 2).2 (emElem c).1 (emElem c).2 == 0))) = true := rfl
private theorem vanish_row_count_chk :
    24 * ((List.range 120).foldl (fun a c => if signedOidNat 0 c == 25 then a + 1 else a) 0) +
    96 * ((List.range 120).foldl (fun a c => if signedOidNat 2 c == 25 then a + 1 else a) 0) = 1152 := rfl
theorem vanish_iff_oddSgn_zero (r c : Fin 120) :
    signedOidNat r.val c.val = 25 ↔ oddSgnVal (emElem r.val).1 (emElem r.val).2 (emElem c.val).1 (emElem c.val).2 = 0 := by
  rw [← signedOid_applyWord (word1 r.val) r c]
  have hs := prod_pm _ _ (applyWordSgn_pm (word1 r.val) r) (applyWordSgn_pm (word1 r.val) c)
  have hodd := oddSgnVal_applyWord (word1 r.val) r c
  have hziff : oddSgnVal (emElem r.val).1 (emElem r.val).2 (emElem c.val).1 (emElem c.val).2 = 0 ↔
      oddSgnVal (emElem (applyWord (word1 r.val) r).val).1 (emElem (applyWord (word1 r.val) r).val).2 (emElem (applyWord (word1 r.val) c).val).1 (emElem (applyWord (word1 r.val) c).val).2 = 0 := by
    rw [hodd]; rcases hs with h1 | h1 <;> rw [h1] <;> constructor <;> intro h <;> omega
  rw [hziff]
  have hchk := all120_true vanish_iff_base_chk (applyWord (word1 r.val) c).val (applyWord (word1 r.val) c).isLt
  simp only [Bool.and_eq_true] at hchk
  rcases stage1_to_base r with h0 | h2
  · rw [h0]; have hb := hchk.1; constructor <;> intro h
    · have ht : (signedOidNat 0 (applyWord (word1 r.val) c).val == 25) = true := beq_iff_eq.mpr h
      rw [ht] at hb; exact beq_iff_eq.mp (by simpa using hb.symm)
    · have ht : (oddSgnVal (emElem 0).1 (emElem 0).2 (emElem (applyWord (word1 r.val) c).val).1 (emElem (applyWord (word1 r.val) c).val).2 == 0) = true := beq_iff_eq.mpr h
      rw [ht] at hb; exact beq_iff_eq.mp (by simpa using hb)
  · rw [h2]; have hb := hchk.2; constructor <;> intro h
    · have ht : (signedOidNat 2 (applyWord (word1 r.val) c).val == 25) = true := beq_iff_eq.mpr h
      rw [ht] at hb; exact beq_iff_eq.mp (by simpa using hb.symm)
    · have ht : (oddSgnVal (emElem 2).1 (emElem 2).2 (emElem (applyWord (word1 r.val) c).val).1 (emElem (applyWord (word1 r.val) c).val).2 == 0) = true := beq_iff_eq.mpr h
      rw [ht] at hb; exact beq_iff_eq.mp (by simpa using hb)

-- THEOREM 1: D_4 complex, B_120 module, pure O(4) 4-even + 3-odd signed 25-orbit classifier, 1,152 vanishing pairs & W(F_4) action
theorem thm01_d4_complex_and_signed_wf4_classifier :
    posRootsList.length = 12 ∧ k4List.length = 24 ∧ petrieCycles.length = 72 ∧
    b120List.length = 120 ∧ checkB120MatchesDerived = true ∧
    (∀ g : Fin 4, ∀ k : Fin 120, applyGenB120Signed g.val (b120Elem k.val) = some (b120Elem (genP g k).val, genSgn g k)) ∧
    (∀ v : Vec25, ∀ r c : Fin 120, matOf25 (v2fn v) r c = matOf25 (v2fn v) c r) ∧
    (∀ v : Vec25, ∀ g : Fin 4, ∀ r c : Fin 120, matOf25 (v2fn v) (genP g r) (genP g c) = (genSgn g r * genSgn g c) * matOf25 (v2fn v) r c) ∧
    (∀ r c : Fin 120, signedOidNat r.val c.val = 25 ↔ oddSgnVal (emElem r.val).1 (emElem r.val).2 (emElem c.val).1 (emElem c.val).2 = 0) ∧
    (24 * ((List.range 120).foldl (fun a c => if signedOidNat 0 c == 25 then a + 1 else a) 0) +
     96 * ((List.range 120).foldl (fun a c => if signedOidNat 2 c == 25 then a + 1 else a) 0) = 1152) := by
  exact ⟨rfl, by decide, by decide, rfl, rfl, genP_matches_action, fun v => matOf25_symm (v2fn v), fun v => matOf25_wf4_inv (v2fn v), vanish_iff_oddSgn_zero, vanish_row_count_chk⟩

-- THEOREM 2: Full 120 x 120 Signed W(F_4) Commutant Bridge (360-word transitivity + 30 direct anti-stabilizers)
theorem thm02_signed_wf4_commutant_full_120x120_bridge
    (vA vB vC : Vec25) (s : Int)
    (hAB : mul25V vA vB = scale25V s vC)
    (hBA : mul25V vB vA = scale25V s vC) :
    ∀ r c : Fin 120, matMul120 (matOf25 (v2fn vA)) (matOf25 (v2fn vB)) r c = s * matOf25 (v2fn vC) r c := by
  have hstep : ∀ (b c : Fin 120) (wd : List (Fin 4)) (fl : Bool),
      (if signedOidNat b.val c.val < 25 then
        let rep := orbRepNat (signedOidNat b.val c.val)
        if fl then (applyWordNat (wd.map Fin.val) c.val == rep.1) && (applyWordNat (wd.map Fin.val) b.val == rep.2)
        else (applyWordNat (wd.map Fin.val) b.val == rep.1) && (applyWordNat (wd.map Fin.val) c.val == rep.2)
      else
        (applyWordSgnNat (wd.map Fin.val) b.val * applyWordSgnNat (wd.map Fin.val) c.val == -1) &&
        (applyWordNat (wd.map Fin.val) b.val == b.val) && (applyWordNat (wd.map Fin.val) c.val == c.val)) = true →
      matMul120 (matOf25 (v2fn vA)) (matOf25 (v2fn vB)) b c = s * matOf25 (v2fn vC) b c := by
    intro b c wd fl h2
    have hsg := prod_pm _ _ (applyWordSgn_pm wd b) (applyWordSgn_pm wd c)
    by_cases ho : signedOidNat b.val c.val < 25
    · simp only [ho, ite_true] at h2
      let oFin : Fin 25 := ⟨signedOidNat b.val c.val, ho⟩
      have hrepP := orbRepNat_props oFin.val oFin.isLt
      have hmatRep : matOf25 (v2fn vC) (orbRep oFin).1 (orbRep oFin).2 = v2fn vC oFin.val := by
        unfold matOf25 orbRep; dsimp only; rw [hrepP.2.2.1, hrepP.2.2.2, Int.one_mul]
      apply eq_of_pm_mul_eq hsg
      rw [← matMul120_applyWord (v2fn vA) (v2fn vB) wd b c]
      have hrc : (applyWordSgn wd b * applyWordSgn wd c) * (s * matOf25 (v2fn vC) b c) = s * matOf25 (v2fn vC) (applyWord wd b) (applyWord wd c) := by
        rw [matOf25_applyWord, ← Int.mul_assoc, Int.mul_comm (applyWordSgn wd b * applyWordSgn wd c) s, Int.mul_assoc]
      rw [hrc]; cases fl
      · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at h2
        have hr' : applyWord wd b = (orbRep oFin).1 := Fin.ext (by rw [applyWord_val]; exact h2.1)
        have hc' : applyWord wd c = (orbRep oFin).2 := Fin.ext (by rw [applyWord_val]; exact h2.2)
        rw [hr', hc', hmatRep, ← mul25V_eq_matMul120_rep vA vB oFin, hAB, v2fn_scale25V]
      · simp only [ite_true, Bool.and_eq_true, beq_iff_eq] at h2
        have hc' : applyWord wd c = (orbRep oFin).1 := Fin.ext (by rw [applyWord_val]; exact h2.1)
        have hr' : applyWord wd b = (orbRep oFin).2 := Fin.ext (by rw [applyWord_val]; exact h2.2)
        rw [matOf25_symm (v2fn vC), ← matMul120_transpose_25 (v2fn vB) (v2fn vA), hc', hr', hmatRep, ← mul25V_eq_matMul120_rep vB vA oFin, hBA, v2fn_scale25V]
    · simp only [ho, ite_false, Bool.and_eq_true, beq_iff_eq] at h2
      have hneg : applyWordSgn wd b * applyWordSgn wd c = -1 := by rw [applyWordSgn_eq, applyWordSgn_eq]; exact h2.1.1
      have hr' : applyWord wd b = b := Fin.ext (by rw [applyWord_val]; exact h2.1.2)
      have hc' : applyWord wd c = c := Fin.ext (by rw [applyWord_val]; exact h2.2)
      have hmw := matMul120_applyWord (v2fn vA) (v2fn vB) wd b c
      rw [hr', hc', hneg] at hmw
      have hvan : matOf25 (v2fn vC) b c = 0 := matOf25_vanish vC b c ho
      rw [hvan, Int.mul_zero]; omega
  intro r c
  have hsg1 := prod_pm _ _ (applyWordSgn_pm (word1 r.val) r) (applyWordSgn_pm (word1 r.val) c)
  apply eq_of_pm_mul_eq hsg1
  rw [← matMul120_applyWord (v2fn vA) (v2fn vB) (word1 r.val) r c]
  have hrc1 : (applyWordSgn (word1 r.val) r * applyWordSgn (word1 r.val) c) * (s * matOf25 (v2fn vC) r c) =
      s * matOf25 (v2fn vC) (applyWord (word1 r.val) r) (applyWord (word1 r.val) c) := by
    rw [matOf25_applyWord, ← Int.mul_assoc, Int.mul_comm (applyWordSgn _ _ * applyWordSgn _ _) s, Int.mul_assoc]
  rw [hrc1]
  rcases stage1_to_base r with h0 | h2
  · rw [h0]; exact hstep ⟨0, by decide⟩ (applyWord (word1 r.val) c) (w2In (applyWord (word1 r.val) c).val).1 (w2In (applyWord (word1 r.val) c).val).2 (all120_true stage2_in_chk _ (applyWord (word1 r.val) c).isLt)
  · rw [h2]; exact hstep ⟨2, by decide⟩ (applyWord (word1 r.val) c) (w2Out (applyWord (word1 r.val) c).val).1 (w2Out (applyWord (word1 r.val) c).val).2 (all120_true stage2_out_chk _ (applyWord (word1 r.val) c).isLt)

private theorem scale25V_one (v : Vec25) : scale25V 1 v = v := by cases v; unfold scale25V; simp only [int_mul_one_left]
theorem matMul120_sq_eq (T : Vec25) : ∀ r c : Fin 120, matMul120 (matOf25 (v2fn T)) (matOf25 (v2fn T)) r c = matOf25 (v2fn (mul25V T T)) r c := by
  have h1 : mul25V T T = scale25V 1 (mul25V T T) := (scale25V_one (mul25V T T)).symm
  have h := thm02_signed_wf4_commutant_full_120x120_bridge T T (mul25V T T) 1 h1 h1
  intro r c; simpa using h r c

theorem quadForm120_ext {M N : Fin 120 → Fin 120 → Int} (h : ∀ r c, M r c = N r c) (x : Fin 120 → Int) : quadForm120 M x = quadForm120 N x := by
  unfold quadForm120; apply sumFin120_ext; intro r; congr 1; apply sumFin120_ext; intro c; rw [h r c]
theorem quadForm120_add (M N : Fin 120 → Fin 120 → Int) (x : Fin 120 → Int) : quadForm120 (fun r c => M r c + N r c) x = quadForm120 M x + quadForm120 N x := by
  unfold quadForm120; rw [← sumFin120_add]; apply sumFin120_ext; intro r
  rw [← Int.mul_add, ← sumFin120_add]; congr 1; apply sumFin120_ext; intro c; exact Int.add_mul (M r c) (N r c) (x c)
theorem quadForm120_scale (s : Int) (M : Fin 120 → Fin 120 → Int) (x : Fin 120 → Int) : quadForm120 (fun r c => s * M r c) x = s * quadForm120 M x := by
  unfold quadForm120; rw [← sumFin120_mul_left]; apply sumFin120_ext; intro r
  have h1 : sumFin120 (fun c => s * M r c * x c) = s * sumFin120 (fun c => M r c * x c) := by
    rw [← sumFin120_mul_left]; apply sumFin120_ext; intro c; exact Int.mul_assoc s (M r c) (x c)
  rw [h1, ← Int.mul_assoc, Int.mul_comm (x r) s, Int.mul_assoc]
theorem quadForm120_zero (x : Fin 120 → Int) : quadForm120 (fun _ _ => 0) x = 0 := by
  unfold quadForm120
  have h1 : ∀ r : Fin 120, x r * sumFin120 (fun c => (0 : Int) * x c) = 0 := by
    intro r; have h2 : sumFin120 (fun c => (0 : Int) * x c) = 0 := by rw [sumFin120_ext (fun c => Int.zero_mul (x c)), sumFin120_zero]
    rw [h2, Int.mul_zero]
  rw [sumFin120_ext h1, sumFin120_zero]
theorem quadForm120_sq_nonneg (X : Fin 120 → Fin 120 → Int) (hsym : ∀ r c, X r c = X c r) (x : Fin 120 → Int) : 0 ≤ quadForm120 (matMul120 X X) x := by
  have hrewrite : quadForm120 (matMul120 X X) x = sumFin120 (fun k => (sumFin120 (fun r => X k r * x r)) * (sumFin120 (fun c => X k c * x c))) := by
    unfold quadForm120 matMul120
    have hstep1 : ∀ r : Fin 120, x r * sumFin120 (fun c => sumFin120 (fun k => X r k * X k c) * x c) = sumFin120 (fun k => (X k r * x r) * sumFin120 (fun c => X k c * x c)) := by
      intro r
      have ha : sumFin120 (fun c => sumFin120 (fun k => X r k * X k c) * x c) = sumFin120 (fun c => sumFin120 (fun k => (X r k * X k c) * x c)) := by
        apply sumFin120_ext; intro c; rw [Int.mul_comm, ← sumFin120_mul_left]; apply sumFin120_ext; intro k; rw [Int.mul_comm]
      rw [ha, sumFin120_swap, ← sumFin120_mul_left]; apply sumFin120_ext; intro k
      have hb : sumFin120 (fun c => X r k * X k c * x c) = X r k * sumFin120 (fun c => X k c * x c) := by
        rw [← sumFin120_mul_left]; apply sumFin120_ext; intro c; exact Int.mul_assoc _ _ _
      rw [hb, hsym r k, ← Int.mul_assoc, Int.mul_comm (x r) (X k r)]
    rw [sumFin120_ext hstep1, sumFin120_swap]; apply sumFin120_ext; intro k
    rw [Int.mul_comm, ← sumFin120_mul_left]; apply sumFin120_ext; intro r; rw [Int.mul_comm]
  rw [hrewrite]; apply sumFin120_nonneg; intro k; exact int_mul_self_nonneg _
theorem quadForm120_sq_25_nonneg (T : Vec25) (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf25 (v2fn (mul25V T T))) x := by
  rw [← quadForm120_ext (matMul120_sq_eq T) x]; exact quadForm120_sq_nonneg (matOf25 (v2fn T)) (matOf25_symm (v2fn T)) x
theorem psd_of_sq1 (H T1 : Vec25) (k0 k1 : Int) (hk0 : 0 < k0) (hk1 : 0 ≤ k1)
    (h : scale25V k0 H = scale25V k1 (mul25V T1 T1)) (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf25 (v2fn H)) x := by
  apply int_nonneg_of_pos_mul hk0; rw [← quadForm120_scale k0 (matOf25 (v2fn H)) x]
  have heq : ∀ r c : Fin 120, k0 * matOf25 (v2fn H) r c = k1 * matOf25 (v2fn (mul25V T1 T1)) r c := by
    intro r c; unfold matOf25; rw [← Int.mul_assoc, Int.mul_comm k0 (signedSgnInt r.val c.val), Int.mul_assoc, ← v2fn_scale25V, h, v2fn_scale25V, ← Int.mul_assoc, Int.mul_comm (signedSgnInt r.val c.val) k1, Int.mul_assoc]
  rw [quadForm120_ext heq x, quadForm120_scale]; exact Int.mul_nonneg hk1 (quadForm120_sq_25_nonneg T1 x)
theorem psd_of_sq2 (H T1 T2 : Vec25) (k0 k1 k2 : Int) (hk0 : 0 < k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2)
    (h : scale25V k0 H = add25V (scale25V k1 (mul25V T1 T1)) (scale25V k2 (mul25V T2 T2))) (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf25 (v2fn H)) x := by
  apply int_nonneg_of_pos_mul hk0; rw [← quadForm120_scale k0 (matOf25 (v2fn H)) x]
  have heq : ∀ r c : Fin 120, k0 * matOf25 (v2fn H) r c = k1 * matOf25 (v2fn (mul25V T1 T1)) r c + k2 * matOf25 (v2fn (mul25V T2 T2)) r c := by
    intro r c; unfold matOf25; rw [int_mul_left_comm k0, ← v2fn_scale25V, h, v2fn_add25V, v2fn_scale25V, v2fn_scale25V, Int.mul_add, int_mul_left_comm _ k1, int_mul_left_comm _ k2]
  rw [quadForm120_ext heq x, quadForm120_add, quadForm120_scale, quadForm120_scale]
  have h1 := Int.mul_nonneg hk1 (quadForm120_sq_25_nonneg T1 x); have h2 := Int.mul_nonneg hk2 (quadForm120_sq_25_nonneg T2 x); omega

private theorem genP_order_chk : allNat 4 (fun g => all120 (fun k => (if g == 1 then genPNat g (genPNat g (genPNat g (genPNat g k))) else genPNat g (genPNat g k)) == k)) = true := rfl
private theorem genP_inj (g : Fin 4) {a b : Fin 120} (h : genP g a = genP g b) : a = b := by
  have ha := beq_iff_eq.mp (all120_true (allNat_true genP_order_chk g.val g.isLt) a.val a.isLt)
  have hb := beq_iff_eq.mp (all120_true (allNat_true genP_order_chk g.val g.isLt) b.val b.isLt)
  have hv : genPNat g.val a.val = genPNat g.val b.val := congrArg Fin.val h
  by_cases hg : g.val = 1
  · simp only [hg, beq_self_eq_true, ite_true] at ha hb; rw [hg] at hv; exact Fin.ext (by rw [← ha, ← hb, hv])
  · have hne : (g.val == 1) = false := beq_eq_false_iff_ne.mpr hg
    simp only [hne, Bool.false_eq_true, ite_false] at ha hb; exact Fin.ext (by rw [← ha, ← hb, hv])
private theorem applyWord_inj (wd : List (Fin 4)) {a b : Fin 120} (h : applyWord wd a = applyWord wd b) : a = b := by
  induction wd generalizing a b with | nil => exact h | cons g tl ih => exact genP_inj g (ih h)
private theorem matOf25_id_diag_chk : all120 (fun r => signedOidNat r r == (if r % 10 < 2 then 0 else 10) && (signedSgnInt r r == 1)) = true := rfl
private theorem matOf25_id_off_base_chk : all120 (fun c => ((c == 0) || ((signedOidNat 0 c != 0) && (signedOidNat 0 c != 10))) && ((c == 2) || ((signedOidNat 2 c != 0) && (signedOidNat 2 c != 10)))) = true := rfl
private theorem signedOid_off_diag (r c : Fin 120) (hrc : r ≠ c) : signedOidNat r.val c.val ≠ 0 ∧ signedOidNat r.val c.val ≠ 10 := by
  rw [← signedOid_applyWord (word1 r.val) r c]
  have hne : applyWord (word1 r.val) r ≠ applyWord (word1 r.val) c := fun heq => hrc (applyWord_inj (word1 r.val) heq)
  have hchk := all120_true matOf25_id_off_base_chk (applyWord (word1 r.val) c).val (applyWord (word1 r.val) c).isLt
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hchk
  rcases stage1_to_base r with h0 | h2
  · rw [h0]; rcases hchk.1 with hc0 | hne0
    · exact absurd (by rw [h0]; exact Fin.ext hc0.symm) hne
    · exact hne0
  · rw [h2]; rcases hchk.2 with hc2 | hne2
    · exact absurd (by rw [h2]; exact Fin.ext hc2.symm) hne
    · exact hne2
theorem matOf25_id25V (r c : Fin 120) : matOf25 (v2fn id25V) r c = if r = c then 1 else 0 := by
  by_cases hrc : r = c
  · subst hrc; have hd := all120_true matOf25_id_diag_chk r.val r.isLt; simp only [Bool.and_eq_true, beq_iff_eq] at hd
    unfold matOf25; rw [hd.2, hd.1, Int.one_mul]; by_cases hi : r.val % 10 < 2 <;> simp [hi, v2fn, id25V]
  · have ho := signedOid_off_diag r c hrc
    simp only [hrc, ite_false]; unfold matOf25
    have hv : v2fn id25V (signedOidNat r.val c.val) = 0 := by
      have hlt := signedOidNat_lt26 r c; have h0 := ho.1; have h10 := ho.2
      generalize signedOidNat r.val c.val = k at hlt h0 h10
      have : ∀ n, n < 26 → n ≠ 0 → n ≠ 10 → v2fn id25V n = 0 := by decide
      exact this k hlt h0 h10
    rw [hv, Int.mul_zero]
theorem matOf25_pIn24V (r c : Fin 120) : matOf25 (v2fn pIn24V) r c = if r = c ∧ r.val % 10 < 2 then 1 else 0 := by
  by_cases hrc : r = c
  · subst hrc; have hd := all120_true matOf25_id_diag_chk r.val r.isLt; simp only [Bool.and_eq_true, beq_iff_eq] at hd
    unfold matOf25; rw [hd.2, hd.1, Int.one_mul]; by_cases hi : r.val % 10 < 2 <;> simp [hi, v2fn, pIn24V]
  · have ho := signedOid_off_diag r c hrc
    simp only [hrc, false_and, ite_false]; unfold matOf25
    have hv : v2fn pIn24V (signedOidNat r.val c.val) = 0 := by
      have hlt := signedOidNat_lt26 r c; have h0 := ho.1
      generalize signedOidNat r.val c.val = k at hlt h0
      have : ∀ n, n < 26 → n ≠ 0 → v2fn pIn24V n = 0 := by decide
      exact this k hlt h0
    rw [hv, Int.mul_zero]
theorem sumFin120_delta (r : Fin 120) (f : Fin 120 → Int) : sumFin120 (fun c => (if r = c then (1 : Int) else 0) * f c) = f r := by
  have hgen : ∀ (l : List (Fin 120)), r ∈ l → l.Nodup → l.foldl (fun acc c => acc + (if r = c then (1 : Int) else 0) * f c) 0 = f r := by
    intro l; induction l with
    | nil => intro hmem; cases hmem
    | cons a tl ih =>
      intro hmem hnd; simp only [List.foldl_cons, Int.zero_add]; rw [foldl_add_shift]
      cases hnd with | cons ha hnd_tl =>
      by_cases hra : r = a
      · subst hra; simp only [ite_true, Int.one_mul]
        have hrest : tl.foldl (fun acc c => acc + (if r = c then (1 : Int) else 0) * f c) 0 = 0 := by
          have haux : ∀ (xs : List (Fin 120)), r ∉ xs → xs.foldl (fun acc c => acc + (if r = c then (1 : Int) else 0) * f c) 0 = 0 := by
            intro xs; induction xs with | nil => intro _; rfl | cons b txs ihx =>
              intro hnin; have hrb : r ≠ b := fun h => hnin (h ▸ List.Mem.head _)
              have hnt : r ∉ txs := fun h => hnin (List.Mem.tail _ h)
              simp only [List.foldl_cons, hrb, ite_false, Int.zero_mul, Int.add_zero]; exact ihx hnt
          exact haux tl (fun hm => ha _ hm rfl)
        rw [hrest, Int.add_zero]
      · simp only [hra, ite_false, Int.zero_mul, Int.zero_add]
        have hmem_tl : r ∈ tl := by cases hmem with | head => exact absurd rfl hra | tail _ ht => exact ht
        exact ih hmem_tl hnd_tl
  exact hgen (List.finRange 120) (List.mem_finRange r) (List.nodup_finRange 120)

theorem ker_eq_im_of_subspace_pseudoinv (G Q P R projV : Vec25) (denQ denP scaleP : Int)
    (hsp : 0 < scaleP) (hden : denQ = scaleP * denP)
    (hR : add25V R (scale25V scaleP P) = scale25V denQ projV)
    (hQG : mul25V Q G = R) (hGQ : mul25V G Q = R)
    (z : Fin 120 → Int) (hz : ∀ r : Fin 120, sumFin120 (fun c => matOf25 (v2fn G) r c * z c) = 0) :
    ∀ r : Fin 120, denP * sumFin120 (fun c => matOf25 (v2fn projV) r c * z c) = sumFin120 (fun c => matOf25 (v2fn P) r c * z c) := by
  have hR1 : mul25V Q G = scale25V 1 R := by rw [hQG]; cases R; unfold scale25V; simp only [int_mul_one_left]
  have hR2 : mul25V G Q = scale25V 1 R := by rw [hGQ]; cases R; unfold scale25V; simp only [int_mul_one_left]
  have hmatR := thm02_signed_wf4_commutant_full_120x120_bridge Q G R 1 hR1 hR2
  intro r; apply int_eq_of_pos_mul hsp
  have hRz : sumFin120 (fun c => matOf25 (v2fn R) r c * z c) = 0 := by
    have h1 : ∀ c : Fin 120, matOf25 (v2fn R) r c * z c = sumFin120 (fun k => matOf25 (v2fn Q) r k * (matOf25 (v2fn G) k c * z c)) := by
      intro c; have hr := hmatR r c; rw [Int.one_mul] at hr; rw [← hr]; unfold matMul120
      rw [Int.mul_comm, ← sumFin120_mul_left]; apply sumFin120_ext; intro k; rw [Int.mul_comm, Int.mul_assoc]
    rw [sumFin120_ext h1, sumFin120_swap]
    have h2 : ∀ k : Fin 120, sumFin120 (fun c => matOf25 (v2fn Q) r k * (matOf25 (v2fn G) k c * z c)) = 0 := by
      intro k; rw [sumFin120_mul_left, hz k, Int.mul_zero]
    rw [sumFin120_ext h2, sumFin120_zero]
  have hsum : ∀ c : Fin 120, matOf25 (v2fn R) r c * z c + scaleP * (matOf25 (v2fn P) r c * z c) = denQ * (matOf25 (v2fn projV) r c * z c) := by
    intro c; unfold matOf25
    have ho : v2fn R (signedOidNat r.val c.val) + scaleP * v2fn P (signedOidNat r.val c.val) = denQ * v2fn projV (signedOidNat r.val c.val) := by
      rw [← v2fn_scale25V, ← v2fn_add25V, hR, v2fn_scale25V]
    have h1 : signedSgnInt r.val c.val * v2fn R (signedOidNat r.val c.val) * z c + scaleP * (signedSgnInt r.val c.val * v2fn P (signedOidNat r.val c.val) * z c) =
        signedSgnInt r.val c.val * (v2fn R (signedOidNat r.val c.val) + scaleP * v2fn P (signedOidNat r.val c.val)) * z c := by
      rw [Int.mul_add, Int.add_mul, ← Int.mul_assoc scaleP, int_mul_left_comm scaleP (signedSgnInt r.val c.val)]
    rw [h1, ho, int_mul_left_comm (signedSgnInt r.val c.val) denQ, Int.mul_assoc denQ]
  have htot := sumFin120_ext hsum
  rw [sumFin120_add, hRz, Int.zero_add, sumFin120_mul_left, sumFin120_mul_left, hden, Int.mul_assoc] at htot
  exact htot.symm

-- THEOREM 3: Universal ring-level Quadratic & Cubic PSD Sum-of-Squares & X^2 PSD
theorem thm03_universal_ring_psd_sos_identities :
    (∀ x t p : Int, x * x - t * x + p = 0 → t * x = x * x + p) ∧
    (∀ x e1 e2 : Int, x * x * x - e1 * x * x + e2 * x = 0 →
      (e1 * e2 * e2) * x = ((e1 - x) * x * x) * ((e1 - x) * x * x) + e2 * ((e1 - x) * x) * ((e1 - x) * x)) ∧
    (∀ (X : Fin 120 → Fin 120 → Int), (∀ r c, X r c = X c r) → ∀ x : Fin 120 → Int, 0 ≤ quadForm120 (matMul120 X X) x) := by
  refine ⟨?_, ?_, fun X hsym x => quadForm120_sq_nonneg X hsym x⟩
  · intro x t p hp; omega
  · intro x e1 e2 hp
    have hA : (e1 - x) * (x * x + e2) = e1 * e2 := by
      have h1 : (e1 - x) * (x * x + e2) = e1 * x * x + e1 * e2 - x * x * x - e2 * x := by
        simp only [Int.sub_mul, Int.mul_add, Int.mul_assoc]; rw [Int.mul_comm x e2]; omega
      omega
    have hB : (x * x + e2) * x = e1 * x * x := by
      have h1 : (x * x + e2) * x = x * x * x + e2 * x := Int.add_mul (x * x) e2 x; omega
    have hL : (e1 * e2 * e2) * x * e1 = ((e1 - x) * (e1 - x)) * ((x * x + e2) * ((x * x + e2) * x)) := by
      have : (e1 * e2 * e2) * x * e1 = (e1 * e2) * (e1 * e2) * x := by
        rw [Int.mul_assoc (e1 * e2) e2 x, Int.mul_assoc (e1 * e2) (e2 * x) e1, Int.mul_comm (e2 * x) e1, ← Int.mul_assoc e1 e2 x, ← Int.mul_assoc (e1 * e2) (e1 * e2) x]
      rw [this, ← hA]; simp only [Int.mul_assoc]; congr 1
      rw [← Int.mul_assoc (x * x + e2) (e1 - x), Int.mul_comm (x * x + e2) (e1 - x), Int.mul_assoc]
    have hR : ((e1 - x) * (e1 - x)) * ((x * x + e2) * ((x * x + e2) * x)) =
        e1 * (((e1 - x) * x * x) * ((e1 - x) * x * x) + e2 * ((e1 - x) * x) * ((e1 - x) * x)) := by
      rw [hB]
      have hmid : (x * x + e2) * (e1 * x * x) = e1 * ((x * x) * (x * x) + e2 * (x * x)) := by
        simp only [Int.add_mul, Int.mul_add]
        have t1 : x * x * (e1 * x * x) = e1 * ((x * x) * (x * x)) := by rw [Int.mul_assoc e1 x x, int_mul_left_comm (x * x) e1]
        have t2 : e2 * (e1 * x * x) = e1 * (e2 * (x * x)) := by rw [Int.mul_assoc e1 x x, int_mul_left_comm e2 e1]
        rw [t1, t2]
      rw [hmid, int_mul_left_comm ((e1 - x) * (e1 - x)) e1]; congr 1; rw [Int.mul_add]
      have hre : ∀ a b : Int, (a * a) * (b * b) = (a * b) * (a * b) := by
        intro a b; rw [Int.mul_assoc a a (b * b), ← Int.mul_assoc a b b, Int.mul_comm a b, Int.mul_assoc b a b, ← Int.mul_assoc a b, Int.mul_comm b a]
      have s1 : (e1 - x) * (e1 - x) * ((x * x) * (x * x)) = ((e1 - x) * x * x) * ((e1 - x) * x * x) := by
        rw [hre (e1 - x) (x * x), Int.mul_assoc (e1 - x) x x]
      have s2 : (e1 - x) * (e1 - x) * (e2 * (x * x)) = e2 * ((e1 - x) * x) * ((e1 - x) * x) := by
        rw [int_mul_left_comm ((e1 - x) * (e1 - x)) e2, hre (e1 - x) x, ← Int.mul_assoc]
      rw [s1, s2]
    by_cases he1 : e1 = 0
    · subst he1; have hx0 : x * x * x + e2 * x = 0 := by simp at hp; omega
      have h1 : (0 - x) * x * x = e2 * x := by simp only [Int.zero_sub, Int.neg_mul]; omega
      have h2 : (0 - x) * x = -(x * x) := by simp [Int.neg_mul]
      rw [h1, h2]; simp only [Int.zero_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      have h00 : e2 * x * (e2 * x) + e2 * (x * x) * (x * x) = e2 * x * (e2 * x + x * x * x) := by
        rw [Int.mul_add]; congr 1; rw [Int.mul_assoc e2 x (x * x * x), Int.mul_assoc e2 (x * x) (x * x)]; congr 1
        rw [Int.mul_assoc x x (x * x), ← Int.mul_assoc x x x]
      rw [h00]
      have hsum0 : e2 * x + x * x * x = 0 := by omega
      rw [hsum0, Int.mul_zero]
    · have heq : e1 * ((e1 * e2 * e2) * x) = e1 * (((e1 - x) * x * x) * ((e1 - x) * x * x) + e2 * ((e1 - x) * x) * ((e1 - x) * x)) := by
        rw [Int.mul_comm e1, hL, hR]
      have hd : e1 * (((e1 * e2 * e2) * x) - (((e1 - x) * x * x) * ((e1 - x) * x * x) + e2 * ((e1 - x) * x) * ((e1 - x) * x))) = 0 := by rw [Int.mul_sub]; omega
      rcases Int.mul_eq_zero.mp hd with h0 | h0
      · exact absurd h0 he1
      · omega

-- First-principles Laurent matrices (derived from k4List -> petrieCycles) & THEOREM 4
def strictNat {α : Type} (k : Nat) (f : Nat → α) : α := match k with | 0 => f 0 | n + 1 => f (n + 1)
def strictInt {α : Type} (x : Int) (f : Int → α) : α := match x with | .ofNat n => f (.ofNat n) | .negSucc n => f (.negSucc n)
def shiftKey (s : Vec4) : Nat := ((s.1 + 8).toNat * 17 + (s.2.1 + 8).toNat) * 289 + (s.2.2.1 + 8).toNat * 17 + (s.2.2.2 + 8).toNat
def addTerm (k : Nat) (v : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => if v == 0 then [] else [(k, v)]
  | (k', v') :: tl => if Nat.beq k k' then strictInt (v' + v) (fun nv => if nv == 0 then tl else (k', nv) :: tl)
    else if Nat.blt k k' then (if v == 0 then (k', v') :: tl else (k, v) :: (k', v') :: tl)
    else (k', v') :: addTerm k v tl
def petrieEdge (u v : Vec4) : Nat × Vec4 × Int :=
  let d := vSub v u
  match findPosRoot d with
  | some idx => (idx, u, 1)
  | none =>
    match findPosRoot (vNeg d) with
    | some idx => (idx, v, -1)
    | none => (0, u, 0)
def k4Lit : List (List Vec4) := [
  [(0, 0, 0, 0), (0, 0, 1, -1), (0, 1, 0, -1), (0, 1, 1, 0)],
  [(0, 0, 0, 0), (0, 0, 1, -1), (1, 0, 0, -1), (1, 0, 1, 0)],
  [(0, 0, 0, 0), (0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0)],
  [(0, 0, 0, 0), (0, 0, 1, 1), (1, 0, 0, 1), (1, 0, 1, 0)],
  [(0, 0, 0, 0), (0, 0, 1, -1), (0, 1, 0, -1), (1, 0, 0, -1)],
  [(0, 0, 0, 0), (0, 0, 1, 1), (0, 1, 1, 0), (1, 0, 1, 0)],
  [(0, 0, 0, 0), (0, 0, 1, 1), (0, 1, 0, 1), (1, 0, 0, 1)],
  [(0, 0, 0, 0), (0, 0, 1, -1), (0, 1, 1, 0), (1, 0, 1, 0)],
  [(0, 0, 0, 0), (1, -1, 0, 0), (1, 0, -1, 0), (1, 0, 0, -1)],
  [(0, 0, 0, 0), (1, -1, 0, 0), (1, 0, -1, 0), (1, 0, 0, 1)],
  [(0, 0, 0, 0), (1, -1, 0, 0), (1, 0, 0, -1), (1, 0, 1, 0)],
  [(0, 0, 0, 0), (1, -1, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0)],
  [(0, 0, 0, 0), (0, 1, -1, 0), (0, 1, 0, -1), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (0, 1, 0, -1), (0, 1, 1, 0), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (0, 1, 0, -1), (1, 0, 0, -1), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (0, 1, -1, 0), (0, 1, 0, 1), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (0, 1, 0, 1), (1, 0, 0, 1), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (0, 1, -1, 0), (1, 0, -1, 0), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (1, 0, -1, 0), (1, 0, 0, -1), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (1, 0, -1, 0), (1, 0, 0, 1), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (0, 1, 1, 0), (1, 0, 1, 0), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (1, 0, 0, -1), (1, 0, 1, 0), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 1, 0, 0)],
]
private theorem k4List_eq_lit : k4List = k4Lit := beq_iff_eq.mp (rfl : (k4List == k4Lit) = true)
def petrieCyclesLit : List (Vec4 × Vec4 × Vec4 × Vec4) := petrieCyclesFrom k4Lit
private theorem petrieCycles_eq_lit : petrieCycles = petrieCyclesLit := congrArg petrieCyclesFrom k4List_eq_lit
def petrieEdgesFrom (pcs : List (Vec4 × Vec4 × Vec4 × Vec4)) : List (List (Nat × Vec4 × Int)) :=
  pcs.map (fun (v0, v1, v2, v3) => [petrieEdge v0 v1, petrieEdge v1 v2, petrieEdge v2 v3, petrieEdge v3 v0])
def petrieEdgesLit : List (List (Nat × Vec4 × Int)) := [
  [(3, (0, 0, 0, 0), (1)), (11, (0, 0, 1, -1), (1)), (2, (0, 1, 0, -1), (1)), (10, (0, 0, 0, 0), (-1))],
  [(3, (0, 0, 0, 0), (1)), (6, (0, 0, 1, -1), (1)), (2, (0, 1, 0, -1), (-1)), (7, (0, 0, 0, 0), (-1))],
  [(7, (0, 0, 0, 0), (1)), (11, (0, 0, 1, -1), (-1)), (6, (0, 0, 1, -1), (1)), (10, (0, 0, 0, 0), (-1))],
  [(3, (0, 0, 0, 0), (1)), (5, (0, 0, 1, -1), (1)), (2, (1, 0, 0, -1), (1)), (4, (0, 0, 0, 0), (-1))],
  [(3, (0, 0, 0, 0), (1)), (8, (0, 0, 1, -1), (1)), (2, (1, 0, 0, -1), (-1)), (9, (0, 0, 0, 0), (-1))],
  [(9, (0, 0, 0, 0), (1)), (5, (0, 0, 1, -1), (-1)), (8, (0, 0, 1, -1), (1)), (4, (0, 0, 0, 0), (-1))],
  [(2, (0, 0, 0, 0), (1)), (11, (0, 0, 1, 1), (1)), (3, (0, 1, 0, 1), (1)), (10, (0, 0, 0, 0), (-1))],
  [(2, (0, 0, 0, 0), (1)), (7, (0, 0, 1, 1), (1)), (3, (0, 1, 0, 1), (-1)), (6, (0, 0, 0, 0), (-1))],
  [(6, (0, 0, 0, 0), (1)), (11, (0, 0, 1, 1), (-1)), (7, (0, 0, 1, 1), (1)), (10, (0, 0, 0, 0), (-1))],
  [(2, (0, 0, 0, 0), (1)), (5, (0, 0, 1, 1), (1)), (3, (1, 0, 0, 1), (1)), (4, (0, 0, 0, 0), (-1))],
  [(2, (0, 0, 0, 0), (1)), (9, (0, 0, 1, 1), (1)), (3, (1, 0, 0, 1), (-1)), (8, (0, 0, 0, 0), (-1))],
  [(8, (0, 0, 0, 0), (1)), (5, (0, 0, 1, 1), (-1)), (9, (0, 0, 1, 1), (1)), (4, (0, 0, 0, 0), (-1))],
  [(3, (0, 0, 0, 0), (1)), (11, (0, 0, 1, -1), (1)), (1, (0, 1, 0, -1), (1)), (9, (0, 0, 0, 0), (-1))],
  [(3, (0, 0, 0, 0), (1)), (5, (0, 0, 1, -1), (1)), (1, (0, 1, 0, -1), (-1)), (7, (0, 0, 0, 0), (-1))],
  [(7, (0, 0, 0, 0), (1)), (11, (0, 0, 1, -1), (-1)), (5, (0, 0, 1, -1), (1)), (9, (0, 0, 0, 0), (-1))],
  [(2, (0, 0, 0, 0), (1)), (7, (0, 0, 1, 1), (1)), (1, (0, 1, 1, 0), (1)), (4, (0, 0, 0, 0), (-1))],
  [(2, (0, 0, 0, 0), (1)), (9, (0, 0, 1, 1), (1)), (1, (0, 1, 1, 0), (-1)), (10, (0, 0, 0, 0), (-1))],
  [(10, (0, 0, 0, 0), (1)), (7, (0, 0, 1, 1), (-1)), (9, (0, 0, 1, 1), (1)), (4, (0, 0, 0, 0), (-1))],
  [(2, (0, 0, 0, 0), (1)), (11, (0, 0, 1, 1), (1)), (1, (0, 1, 0, 1), (1)), (8, (0, 0, 0, 0), (-1))],
  [(2, (0, 0, 0, 0), (1)), (5, (0, 0, 1, 1), (1)), (1, (0, 1, 0, 1), (-1)), (6, (0, 0, 0, 0), (-1))],
  [(6, (0, 0, 0, 0), (1)), (11, (0, 0, 1, 1), (-1)), (5, (0, 0, 1, 1), (1)), (8, (0, 0, 0, 0), (-1))],
  [(3, (0, 0, 0, 0), (1)), (6, (0, 0, 1, -1), (1)), (1, (0, 1, 1, 0), (1)), (4, (0, 0, 0, 0), (-1))],
  [(3, (0, 0, 0, 0), (1)), (8, (0, 0, 1, -1), (1)), (1, (0, 1, 1, 0), (-1)), (10, (0, 0, 0, 0), (-1))],
  [(10, (0, 0, 0, 0), (1)), (6, (0, 0, 1, -1), (-1)), (8, (0, 0, 1, -1), (1)), (4, (0, 0, 0, 0), (-1))],
  [(1, (0, 0, 0, 0), (1)), (11, (1, -1, 0, 0), (1)), (3, (1, 0, -1, 0), (1)), (9, (0, 0, 0, 0), (-1))],
  [(1, (0, 0, 0, 0), (1)), (7, (1, -1, 0, 0), (1)), (3, (1, 0, -1, 0), (-1)), (5, (0, 0, 0, 0), (-1))],
  [(5, (0, 0, 0, 0), (1)), (11, (1, -1, 0, 0), (-1)), (7, (1, -1, 0, 0), (1)), (9, (0, 0, 0, 0), (-1))],
  [(1, (0, 0, 0, 0), (1)), (11, (1, -1, 0, 0), (1)), (2, (1, 0, -1, 0), (1)), (8, (0, 0, 0, 0), (-1))],
  [(1, (0, 0, 0, 0), (1)), (6, (1, -1, 0, 0), (1)), (2, (1, 0, -1, 0), (-1)), (5, (0, 0, 0, 0), (-1))],
  [(5, (0, 0, 0, 0), (1)), (11, (1, -1, 0, 0), (-1)), (6, (1, -1, 0, 0), (1)), (8, (0, 0, 0, 0), (-1))],
  [(1, (0, 0, 0, 0), (1)), (7, (1, -1, 0, 0), (1)), (2, (1, 0, 0, -1), (1)), (4, (0, 0, 0, 0), (-1))],
  [(1, (0, 0, 0, 0), (1)), (10, (1, -1, 0, 0), (1)), (2, (1, 0, 0, -1), (-1)), (9, (0, 0, 0, 0), (-1))],
  [(9, (0, 0, 0, 0), (1)), (7, (1, -1, 0, 0), (-1)), (10, (1, -1, 0, 0), (1)), (4, (0, 0, 0, 0), (-1))],
  [(1, (0, 0, 0, 0), (1)), (6, (1, -1, 0, 0), (1)), (3, (1, 0, 0, 1), (1)), (4, (0, 0, 0, 0), (-1))],
  [(1, (0, 0, 0, 0), (1)), (10, (1, -1, 0, 0), (1)), (3, (1, 0, 0, 1), (-1)), (8, (0, 0, 0, 0), (-1))],
  [(8, (0, 0, 0, 0), (1)), (6, (1, -1, 0, 0), (-1)), (10, (1, -1, 0, 0), (1)), (4, (0, 0, 0, 0), (-1))],
  [(11, (0, 0, 0, 0), (1)), (3, (0, 1, -1, 0), (1)), (8, (0, 1, 0, -1), (1)), (0, (0, 0, 0, 0), (-1))],
  [(11, (0, 0, 0, 0), (1)), (4, (0, 1, -1, 0), (1)), (8, (0, 1, 0, -1), (-1)), (7, (0, 0, 0, 0), (-1))],
  [(7, (0, 0, 0, 0), (1)), (3, (0, 1, -1, 0), (-1)), (4, (0, 1, -1, 0), (1)), (0, (0, 0, 0, 0), (-1))],
  [(7, (0, 0, 0, 0), (1)), (2, (0, 1, 0, -1), (1)), (5, (0, 1, 1, 0), (1)), (0, (0, 0, 0, 0), (-1))],
  [(7, (0, 0, 0, 0), (1)), (8, (0, 1, 0, -1), (1)), (5, (0, 1, 1, 0), (-1)), (10, (0, 0, 0, 0), (-1))],
  [(10, (0, 0, 0, 0), (1)), (2, (0, 1, 0, -1), (-1)), (8, (0, 1, 0, -1), (1)), (0, (0, 0, 0, 0), (-1))],
  [(7, (0, 0, 0, 0), (1)), (1, (0, 1, 0, -1), (1)), (6, (1, 0, 0, -1), (1)), (0, (0, 0, 0, 0), (-1))],
  [(7, (0, 0, 0, 0), (1)), (8, (0, 1, 0, -1), (1)), (6, (1, 0, 0, -1), (-1)), (9, (0, 0, 0, 0), (-1))],
  [(9, (0, 0, 0, 0), (1)), (1, (0, 1, 0, -1), (-1)), (8, (0, 1, 0, -1), (1)), (0, (0, 0, 0, 0), (-1))],
  [(11, (0, 0, 0, 0), (1)), (2, (0, 1, -1, 0), (1)), (9, (0, 1, 0, 1), (1)), (0, (0, 0, 0, 0), (-1))],
  [(11, (0, 0, 0, 0), (1)), (4, (0, 1, -1, 0), (1)), (9, (0, 1, 0, 1), (-1)), (6, (0, 0, 0, 0), (-1))],
  [(6, (0, 0, 0, 0), (1)), (2, (0, 1, -1, 0), (-1)), (4, (0, 1, -1, 0), (1)), (0, (0, 0, 0, 0), (-1))],
  [(6, (0, 0, 0, 0), (1)), (3, (0, 1, 0, 1), (1)), (5, (0, 1, 1, 0), (1)), (0, (0, 0, 0, 0), (-1))],
  [(6, (0, 0, 0, 0), (1)), (9, (0, 1, 0, 1), (1)), (5, (0, 1, 1, 0), (-1)), (10, (0, 0, 0, 0), (-1))],
  [(10, (0, 0, 0, 0), (1)), (3, (0, 1, 0, 1), (-1)), (9, (0, 1, 0, 1), (1)), (0, (0, 0, 0, 0), (-1))],
  [(6, (0, 0, 0, 0), (1)), (1, (0, 1, 0, 1), (1)), (7, (1, 0, 0, 1), (1)), (0, (0, 0, 0, 0), (-1))],
  [(6, (0, 0, 0, 0), (1)), (9, (0, 1, 0, 1), (1)), (7, (1, 0, 0, 1), (-1)), (8, (0, 0, 0, 0), (-1))],
  [(8, (0, 0, 0, 0), (1)), (1, (0, 1, 0, 1), (-1)), (9, (0, 1, 0, 1), (1)), (0, (0, 0, 0, 0), (-1))],
  [(11, (0, 0, 0, 0), (1)), (1, (0, 1, -1, 0), (1)), (10, (1, 0, -1, 0), (1)), (0, (0, 0, 0, 0), (-1))],
  [(11, (0, 0, 0, 0), (1)), (4, (0, 1, -1, 0), (1)), (10, (1, 0, -1, 0), (-1)), (5, (0, 0, 0, 0), (-1))],
  [(5, (0, 0, 0, 0), (1)), (1, (0, 1, -1, 0), (-1)), (4, (0, 1, -1, 0), (1)), (0, (0, 0, 0, 0), (-1))],
  [(5, (0, 0, 0, 0), (1)), (3, (1, 0, -1, 0), (1)), (6, (1, 0, 0, -1), (1)), (0, (0, 0, 0, 0), (-1))],
  [(5, (0, 0, 0, 0), (1)), (10, (1, 0, -1, 0), (1)), (6, (1, 0, 0, -1), (-1)), (9, (0, 0, 0, 0), (-1))],
  [(9, (0, 0, 0, 0), (1)), (3, (1, 0, -1, 0), (-1)), (10, (1, 0, -1, 0), (1)), (0, (0, 0, 0, 0), (-1))],
  [(5, (0, 0, 0, 0), (1)), (2, (1, 0, -1, 0), (1)), (7, (1, 0, 0, 1), (1)), (0, (0, 0, 0, 0), (-1))],
  [(5, (0, 0, 0, 0), (1)), (10, (1, 0, -1, 0), (1)), (7, (1, 0, 0, 1), (-1)), (8, (0, 0, 0, 0), (-1))],
  [(8, (0, 0, 0, 0), (1)), (2, (1, 0, -1, 0), (-1)), (10, (1, 0, -1, 0), (1)), (0, (0, 0, 0, 0), (-1))],
  [(10, (0, 0, 0, 0), (1)), (1, (0, 1, 1, 0), (1)), (11, (1, 0, 1, 0), (1)), (0, (0, 0, 0, 0), (-1))],
  [(10, (0, 0, 0, 0), (1)), (5, (0, 1, 1, 0), (1)), (11, (1, 0, 1, 0), (-1)), (4, (0, 0, 0, 0), (-1))],
  [(4, (0, 0, 0, 0), (1)), (1, (0, 1, 1, 0), (-1)), (5, (0, 1, 1, 0), (1)), (0, (0, 0, 0, 0), (-1))],
  [(9, (0, 0, 0, 0), (1)), (2, (1, 0, 0, -1), (1)), (11, (1, 0, 1, 0), (1)), (0, (0, 0, 0, 0), (-1))],
  [(9, (0, 0, 0, 0), (1)), (6, (1, 0, 0, -1), (1)), (11, (1, 0, 1, 0), (-1)), (4, (0, 0, 0, 0), (-1))],
  [(4, (0, 0, 0, 0), (1)), (2, (1, 0, 0, -1), (-1)), (6, (1, 0, 0, -1), (1)), (0, (0, 0, 0, 0), (-1))],
  [(8, (0, 0, 0, 0), (1)), (3, (1, 0, 0, 1), (1)), (11, (1, 0, 1, 0), (1)), (0, (0, 0, 0, 0), (-1))],
  [(8, (0, 0, 0, 0), (1)), (7, (1, 0, 0, 1), (1)), (11, (1, 0, 1, 0), (-1)), (4, (0, 0, 0, 0), (-1))],
  [(4, (0, 0, 0, 0), (1)), (3, (1, 0, 0, 1), (-1)), (7, (1, 0, 0, 1), (1)), (0, (0, 0, 0, 0), (-1))],
]
private theorem petrieEdges_eq_lit : petrieEdgesFrom petrieCyclesLit = petrieEdgesLit := beq_iff_eq.mp (rfl : (petrieEdgesFrom petrieCyclesLit == petrieEdgesLit) = true)
def intSignFast (x : Int) : Int := match x with | .ofNat 0 => 0 | .ofNat (_ + 1) => 1 | .negSucc _ => -1
def oddSgnFast (ea ma eb mb : Vec4) : Int :=
  strictInt (vDot ea eb) (fun x1 =>
    if x1 != 0 then intSignFast x1 else
    strictInt (vDot ma eb * vDot mb ea) (fun x2 =>
      if x2 != 0 then intSignFast x2 else intSignFast (vDot ma ea * vDot mb eb)))
theorem intSignFast_eq (x : Int) : intSignFast x = intSign x := by
  cases x with
  | ofNat n => cases n with | zero => rfl | succ m => simp [intSignFast, intSign]
  | negSucc n => simp [intSignFast, intSign]
theorem oddSgnFast_eq (ea ma eb mb : Vec4) : oddSgnFast ea ma eb mb = oddSgnVal ea ma eb mb := by
  unfold oddSgnFast oddSgnVal
  have hst : ∀ {α : Type} (x : Int) (f : Int → α), strictInt x f = f x := fun x f => by cases x <;> rfl
  rw [hst, hst]; simp only [intSignFast_eq]
def petrieRowEntriesFromEdges (ess : List (List (Nat × Vec4 × Int))) (isAlt : Bool) (i : Nat) : List (List (Nat × Int)) :=
  (List.range 12).map (fun j =>
    ess.foldl (fun acc es =>
      let ws := if isAlt then [1, -1, 1, -1] else es.map (fun e => e.2.2)
      let pairs := es.zip ws
      pairs.foldl (fun a1 ((i1, b1, _), w1) =>
        if i1 != i then a1 else
        pairs.foldl (fun a2 ((i2, b2, _), w2) =>
          if i2 != j then a2 else strictNat (shiftKey (vSub b2 b1)) (fun sk => addTerm sk (w1 * w2) a2)) a1) acc) [])
def petrieRowEntries (isAlt : Bool) (i : Nat) : List (List (Nat × Int)) := petrieRowEntriesFromEdges (petrieEdgesFrom petrieCycles) isAlt i
def buildAllPetrieEntries (isAlt : Bool) : List (List (List (Nat × Int))) := (List.range 12).map (petrieRowEntries isAlt)
def matGet (M : List (List (List (Nat × Int)))) (i j : Nat) : List (Nat × Int) := (M[i]?.getD [])[j]?.getD []

private def hAltRow_0 : List (List (Nat × Int)) := [[(41760, 24)], [(42032, 2), (42048, 2), (42050, 2), (42066, 2)], [(42032, 2), (42048, 2), (46656, 2), (46672, 2)], [(42032, 2), (42050, 2), (46656, 2), (46674, 2)], [(41760, -3), (42032, -3)], [(41760, -3), (42066, -3)], [(41760, -3), (46672, -3)], [(41760, -3), (46674, -3)], [(41760, -3), (42048, -3)], [(41760, -3), (42050, -3)], [(41760, -3), (46656, -3)], [(41760, -3), (46690, -3)]]
private def hAltRow_1 : List (List (Nat × Int)) := [[(41454, 2), (41470, 2), (41472, 2), (41488, 2)], [(41760, 24)], [(41454, 2), (41470, 2), (46656, 2), (46672, 2)], [(41454, 2), (41472, 2), (46656, 2), (46674, 2)], [(41454, -3), (41760, -3)], [(41488, -3), (41760, -3)], [(41470, -3), (46384, -3)], [(41472, -3), (46384, -3)], [(41470, -3), (41760, -3)], [(41472, -3), (41760, -3)], [(41454, -3), (46384, -3)], [(41488, -3), (46384, -3)]]
private def hAltRow_2 : List (List (Nat × Int)) := [[(36848, 2), (36864, 2), (41472, 2), (41488, 2)], [(36848, 2), (36864, 2), (42050, 2), (42066, 2)], [(41760, 24)], [(36848, 2), (41472, 2), (42050, 2), (46674, 2)], [(36848, -3), (41760, -3)], [(36864, -3), (41778, -3)], [(41488, -3), (41760, -3)], [(41472, -3), (41778, -3)], [(36864, -3), (41760, -3)], [(36848, -3), (41778, -3)], [(41472, -3), (41760, -3)], [(41488, -3), (41778, -3)]]
private def hAltRow_3 : List (List (Nat × Int)) := [[(36846, 2), (36864, 2), (41470, 2), (41488, 2)], [(36846, 2), (36864, 2), (42048, 2), (42066, 2)], [(36846, 2), (41470, 2), (42048, 2), (46672, 2)], [(41760, 24)], [(36846, -3), (41760, -3)], [(36864, -3), (41776, -3)], [(41470, -3), (41776, -3)], [(41488, -3), (41760, -3)], [(36846, -3), (41776, -3)], [(36864, -3), (41760, -3)], [(41470, -3), (41760, -3)], [(41488, -3), (41776, -3)]]
private def hAltRow_4 : List (List (Nat × Int)) := [[(41488, -3), (41760, -3)], [(41760, -3), (42066, -3)], [(41760, -3), (46672, -3)], [(41760, -3), (46674, -3)], [(41760, 24)], [(41488, 2), (41776, 2), (41778, 2), (42066, 2)], [(41488, 2), (41776, 2), (46384, 2), (46672, 2)], [(41488, 2), (41778, 2), (46384, 2), (46674, 2)], [(41760, -3), (41776, -3)], [(41760, -3), (41778, -3)], [(41760, -3), (46384, -3)], [(41488, -3), (46690, -3)]]
private def hAltRow_5 : List (List (Nat × Int)) := [[(41454, -3), (41760, -3)], [(41760, -3), (42032, -3)], [(41742, -3), (46656, -3)], [(41744, -3), (46656, -3)], [(41454, 2), (41742, 2), (41744, 2), (42032, 2)], [(41760, 24)], [(41454, 2), (41742, 2), (46384, 2), (46672, 2)], [(41454, 2), (41744, 2), (46384, 2), (46674, 2)], [(41742, -3), (41760, -3)], [(41744, -3), (41760, -3)], [(41454, -3), (46656, -3)], [(41760, -3), (46384, -3)]]
private def hAltRow_6 : List (List (Nat × Int)) := [[(36848, -3), (41760, -3)], [(37136, -3), (42050, -3)], [(41760, -3), (42032, -3)], [(41744, -3), (42050, -3)], [(36848, 2), (37136, 2), (41744, 2), (42032, 2)], [(36848, 2), (37136, 2), (41778, 2), (42066, 2)], [(41760, 24)], [(36848, 2), (41744, 2), (41778, 2), (46674, 2)], [(37136, -3), (41760, -3)], [(36848, -3), (42050, -3)], [(41744, -3), (41760, -3)], [(41760, -3), (41778, -3)]]
private def hAltRow_7 : List (List (Nat × Int)) := [[(36846, -3), (41760, -3)], [(37136, -3), (42048, -3)], [(41742, -3), (42048, -3)], [(41760, -3), (42032, -3)], [(36846, 2), (37136, 2), (41742, 2), (42032, 2)], [(36846, 2), (37136, 2), (41776, 2), (42066, 2)], [(36846, 2), (41742, 2), (41776, 2), (46672, 2)], [(41760, 24)], [(36846, -3), (42048, -3)], [(37136, -3), (41760, -3)], [(41742, -3), (41760, -3)], [(41760, -3), (41776, -3)]]
private def hAltRow_8 : List (List (Nat × Int)) := [[(41472, -3), (41760, -3)], [(41760, -3), (42050, -3)], [(41760, -3), (46656, -3)], [(41744, -3), (46674, -3)], [(41744, -3), (41760, -3)], [(41760, -3), (41778, -3)], [(41760, -3), (46384, -3)], [(41472, -3), (46674, -3)], [(41760, 24)], [(41472, 2), (41744, 2), (41778, 2), (42050, 2)], [(41472, 2), (41744, 2), (46384, 2), (46656, 2)], [(41472, 2), (41778, 2), (46384, 2), (46690, 2)]]
private def hAltRow_9 : List (List (Nat × Int)) := [[(41470, -3), (41760, -3)], [(41760, -3), (42048, -3)], [(41742, -3), (46672, -3)], [(41760, -3), (46656, -3)], [(41742, -3), (41760, -3)], [(41760, -3), (41776, -3)], [(41470, -3), (46672, -3)], [(41760, -3), (46384, -3)], [(41470, 2), (41742, 2), (41776, 2), (42048, 2)], [(41760, 24)], [(41470, 2), (41742, 2), (46384, 2), (46656, 2)], [(41470, 2), (41776, 2), (46384, 2), (46690, 2)]]
private def hAltRow_10 : List (List (Nat × Int)) := [[(36864, -3), (41760, -3)], [(37136, -3), (42066, -3)], [(41760, -3), (42048, -3)], [(41760, -3), (42050, -3)], [(37136, -3), (41760, -3)], [(36864, -3), (42066, -3)], [(41760, -3), (41776, -3)], [(41760, -3), (41778, -3)], [(36864, 2), (37136, 2), (41776, 2), (42048, 2)], [(36864, 2), (37136, 2), (41778, 2), (42050, 2)], [(41760, 24)], [(36864, 2), (41776, 2), (41778, 2), (46690, 2)]]
private def hAltRow_11 : List (List (Nat × Int)) := [[(36830, -3), (41760, -3)], [(37136, -3), (42032, -3)], [(41742, -3), (42032, -3)], [(41744, -3), (42032, -3)], [(36830, -3), (42032, -3)], [(37136, -3), (41760, -3)], [(41742, -3), (41760, -3)], [(41744, -3), (41760, -3)], [(36830, 2), (37136, 2), (41742, 2), (42048, 2)], [(36830, 2), (37136, 2), (41744, 2), (42050, 2)], [(36830, 2), (41742, 2), (41744, 2), (46656, 2)], [(41760, 24)]]
def hAltLit : List (List (List (Nat × Int))) := [hAltRow_0, hAltRow_1, hAltRow_2, hAltRow_3, hAltRow_4, hAltRow_5, hAltRow_6, hAltRow_7, hAltRow_8, hAltRow_9, hAltRow_10, hAltRow_11]
private def hOrdRow_0 : List (List (Nat × Int)) := [[(41760, 24)], [], [], [], [(41760, -3), (42032, -3)], [(41760, -3), (42066, -3)], [(41760, -3), (46672, -3)], [(41760, -3), (46674, -3)], [(41760, -3), (42048, -3)], [(41760, -3), (42050, -3)], [(41760, -3), (46656, -3)], [(41760, -3), (46690, -3)]]
private def hOrdRow_1 : List (List (Nat × Int)) := [[], [(41760, 24)], [], [], [(41454, -3), (41760, -3)], [(41488, -3), (41760, -3)], [(41470, 3), (46384, 3)], [(41472, 3), (46384, 3)], [(41470, -3), (41760, -3)], [(41472, -3), (41760, -3)], [(41454, 3), (46384, 3)], [(41488, 3), (46384, 3)]]
private def hOrdRow_2 : List (List (Nat × Int)) := [[], [], [(41760, 24)], [], [(36848, -3), (41760, -3)], [(36864, 3), (41778, 3)], [(41488, -3), (41760, -3)], [(41472, 3), (41778, 3)], [(36864, -3), (41760, -3)], [(36848, 3), (41778, 3)], [(41472, -3), (41760, -3)], [(41488, 3), (41778, 3)]]
private def hOrdRow_3 : List (List (Nat × Int)) := [[], [], [], [(41760, 24)], [(36846, -3), (41760, -3)], [(36864, 3), (41776, 3)], [(41470, 3), (41776, 3)], [(41488, -3), (41760, -3)], [(36846, 3), (41776, 3)], [(36864, -3), (41760, -3)], [(41470, -3), (41760, -3)], [(41488, 3), (41776, 3)]]
private def hOrdRow_4 : List (List (Nat × Int)) := [[(41488, -3), (41760, -3)], [(41760, -3), (42066, -3)], [(41760, -3), (46672, -3)], [(41760, -3), (46674, -3)], [(41760, 24)], [], [], [], [(41760, -3), (41776, -3)], [(41760, -3), (41778, -3)], [(41760, -3), (46384, -3)], [(41488, 3), (46690, 3)]]
private def hOrdRow_5 : List (List (Nat × Int)) := [[(41454, -3), (41760, -3)], [(41760, -3), (42032, -3)], [(41742, 3), (46656, 3)], [(41744, 3), (46656, 3)], [], [(41760, 24)], [], [], [(41742, -3), (41760, -3)], [(41744, -3), (41760, -3)], [(41454, 3), (46656, 3)], [(41760, -3), (46384, -3)]]
private def hOrdRow_6 : List (List (Nat × Int)) := [[(36848, -3), (41760, -3)], [(37136, 3), (42050, 3)], [(41760, -3), (42032, -3)], [(41744, 3), (42050, 3)], [], [], [(41760, 24)], [], [(37136, -3), (41760, -3)], [(36848, 3), (42050, 3)], [(41744, -3), (41760, -3)], [(41760, -3), (41778, -3)]]
private def hOrdRow_7 : List (List (Nat × Int)) := [[(36846, -3), (41760, -3)], [(37136, 3), (42048, 3)], [(41742, 3), (42048, 3)], [(41760, -3), (42032, -3)], [], [], [], [(41760, 24)], [(36846, 3), (42048, 3)], [(37136, -3), (41760, -3)], [(41742, -3), (41760, -3)], [(41760, -3), (41776, -3)]]
private def hOrdRow_8 : List (List (Nat × Int)) := [[(41472, -3), (41760, -3)], [(41760, -3), (42050, -3)], [(41760, -3), (46656, -3)], [(41744, 3), (46674, 3)], [(41744, -3), (41760, -3)], [(41760, -3), (41778, -3)], [(41760, -3), (46384, -3)], [(41472, 3), (46674, 3)], [(41760, 24)], [], [], []]
private def hOrdRow_9 : List (List (Nat × Int)) := [[(41470, -3), (41760, -3)], [(41760, -3), (42048, -3)], [(41742, 3), (46672, 3)], [(41760, -3), (46656, -3)], [(41742, -3), (41760, -3)], [(41760, -3), (41776, -3)], [(41470, 3), (46672, 3)], [(41760, -3), (46384, -3)], [], [(41760, 24)], [], []]
private def hOrdRow_10 : List (List (Nat × Int)) := [[(36864, -3), (41760, -3)], [(37136, 3), (42066, 3)], [(41760, -3), (42048, -3)], [(41760, -3), (42050, -3)], [(37136, -3), (41760, -3)], [(36864, 3), (42066, 3)], [(41760, -3), (41776, -3)], [(41760, -3), (41778, -3)], [], [], [(41760, 24)], []]
private def hOrdRow_11 : List (List (Nat × Int)) := [[(36830, -3), (41760, -3)], [(37136, 3), (42032, 3)], [(41742, 3), (42032, 3)], [(41744, 3), (42032, 3)], [(36830, 3), (42032, 3)], [(37136, -3), (41760, -3)], [(41742, -3), (41760, -3)], [(41744, -3), (41760, -3)], [], [], [], [(41760, 24)]]
def hOrdLit : List (List (List (Nat × Int))) := [hOrdRow_0, hOrdRow_1, hOrdRow_2, hOrdRow_3, hOrdRow_4, hOrdRow_5, hOrdRow_6, hOrdRow_7, hOrdRow_8, hOrdRow_9, hOrdRow_10, hOrdRow_11]
private theorem hAlt_row_eq_0 : petrieRowEntriesFromEdges petrieEdgesLit true 0 = hAltRow_0 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit true 0 == hAltRow_0) = true)
private theorem hAlt_row_eq_1 : petrieRowEntriesFromEdges petrieEdgesLit true 1 = hAltRow_1 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit true 1 == hAltRow_1) = true)
private theorem hAlt_row_eq_2 : petrieRowEntriesFromEdges petrieEdgesLit true 2 = hAltRow_2 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit true 2 == hAltRow_2) = true)
private theorem hAlt_row_eq_3 : petrieRowEntriesFromEdges petrieEdgesLit true 3 = hAltRow_3 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit true 3 == hAltRow_3) = true)
private theorem hAlt_row_eq_4 : petrieRowEntriesFromEdges petrieEdgesLit true 4 = hAltRow_4 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit true 4 == hAltRow_4) = true)
private theorem hAlt_row_eq_5 : petrieRowEntriesFromEdges petrieEdgesLit true 5 = hAltRow_5 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit true 5 == hAltRow_5) = true)
private theorem hAlt_row_eq_6 : petrieRowEntriesFromEdges petrieEdgesLit true 6 = hAltRow_6 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit true 6 == hAltRow_6) = true)
private theorem hAlt_row_eq_7 : petrieRowEntriesFromEdges petrieEdgesLit true 7 = hAltRow_7 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit true 7 == hAltRow_7) = true)
private theorem hAlt_row_eq_8 : petrieRowEntriesFromEdges petrieEdgesLit true 8 = hAltRow_8 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit true 8 == hAltRow_8) = true)
private theorem hAlt_row_eq_9 : petrieRowEntriesFromEdges petrieEdgesLit true 9 = hAltRow_9 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit true 9 == hAltRow_9) = true)
private theorem hAlt_row_eq_10 : petrieRowEntriesFromEdges petrieEdgesLit true 10 = hAltRow_10 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit true 10 == hAltRow_10) = true)
private theorem hAlt_row_eq_11 : petrieRowEntriesFromEdges petrieEdgesLit true 11 = hAltRow_11 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit true 11 == hAltRow_11) = true)
private theorem hOrd_row_eq_0 : petrieRowEntriesFromEdges petrieEdgesLit false 0 = hOrdRow_0 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit false 0 == hOrdRow_0) = true)
private theorem hOrd_row_eq_1 : petrieRowEntriesFromEdges petrieEdgesLit false 1 = hOrdRow_1 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit false 1 == hOrdRow_1) = true)
private theorem hOrd_row_eq_2 : petrieRowEntriesFromEdges petrieEdgesLit false 2 = hOrdRow_2 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit false 2 == hOrdRow_2) = true)
private theorem hOrd_row_eq_3 : petrieRowEntriesFromEdges petrieEdgesLit false 3 = hOrdRow_3 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit false 3 == hOrdRow_3) = true)
private theorem hOrd_row_eq_4 : petrieRowEntriesFromEdges petrieEdgesLit false 4 = hOrdRow_4 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit false 4 == hOrdRow_4) = true)
private theorem hOrd_row_eq_5 : petrieRowEntriesFromEdges petrieEdgesLit false 5 = hOrdRow_5 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit false 5 == hOrdRow_5) = true)
private theorem hOrd_row_eq_6 : petrieRowEntriesFromEdges petrieEdgesLit false 6 = hOrdRow_6 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit false 6 == hOrdRow_6) = true)
private theorem hOrd_row_eq_7 : petrieRowEntriesFromEdges petrieEdgesLit false 7 = hOrdRow_7 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit false 7 == hOrdRow_7) = true)
private theorem hOrd_row_eq_8 : petrieRowEntriesFromEdges petrieEdgesLit false 8 = hOrdRow_8 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit false 8 == hOrdRow_8) = true)
private theorem hOrd_row_eq_9 : petrieRowEntriesFromEdges petrieEdgesLit false 9 = hOrdRow_9 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit false 9 == hOrdRow_9) = true)
private theorem hOrd_row_eq_10 : petrieRowEntriesFromEdges petrieEdgesLit false 10 = hOrdRow_10 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit false 10 == hOrdRow_10) = true)
private theorem hOrd_row_eq_11 : petrieRowEntriesFromEdges petrieEdgesLit false 11 = hOrdRow_11 := beq_iff_eq.mp (rfl : (petrieRowEntriesFromEdges petrieEdgesLit false 11 == hOrdRow_11) = true)
private theorem hAltLit_eq_derived : buildAllPetrieEntries true = hAltLit := by
  unfold buildAllPetrieEntries petrieRowEntries hAltLit; rw [petrieCycles_eq_lit, petrieEdges_eq_lit]
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, hAlt_row_eq_0, hAlt_row_eq_1, hAlt_row_eq_2, hAlt_row_eq_3, hAlt_row_eq_4, hAlt_row_eq_5, hAlt_row_eq_6, hAlt_row_eq_7, hAlt_row_eq_8, hAlt_row_eq_9, hAlt_row_eq_10, hAlt_row_eq_11]
private theorem hOrdLit_eq_derived : buildAllPetrieEntries false = hOrdLit := by
  unfold buildAllPetrieEntries petrieRowEntries hOrdLit; rw [petrieCycles_eq_lit, petrieEdges_eq_lit]
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, hOrd_row_eq_0, hOrd_row_eq_1, hOrd_row_eq_2, hOrd_row_eq_3, hOrd_row_eq_4, hOrd_row_eq_5, hOrd_row_eq_6, hOrd_row_eq_7, hOrd_row_eq_8, hOrd_row_eq_9, hOrd_row_eq_10, hOrd_row_eq_11]

def upp24V : Vec25 := ⟨4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def coercV : Vec25 := ⟨46, -14, 2, 14, 8, -16, -4, 0, 0, 0, 17, 0, 1, 0, 0, 0, -1, -2, 0, 0, 0, 0, -6, 0, 0⟩
def gramRow25 (v : Vec25) (scale : Int) (i : Nat) : List (List (Nat × Int)) :=
  (List.range 12).map (fun j =>
    (List.range 10).foldl (fun acc mr =>
      let r := 10 * i + mr
      match b120Elem r, emElem r with
      | (_, sr), (er, mrV) =>
        (List.range 10).foldl (fun a2 mc =>
          let c := 10 * j + mc
          match b120Elem c, emElem c with
          | (_, sc), (ec, mcV) =>
            strictNat (sigKey er mrV ec mcV).toNat (fun k =>
              strictNat (oidOfNatKey k) (fun o =>
                strictInt (v2fn v o) (fun vo =>
                  if vo == 0 then a2 else
                    strictInt (scale * (orbFlipOfOid o * oddSgnFast er mrV ec mcV) * vo) (fun coeff =>
                      if coeff == 0 then a2 else strictNat (shiftKey (vSub sc sr)) (fun sk => addTerm sk coeff a2)))))) acc) [])
def targetUpp24Row (i : Nat) : List (List (Nat × Int)) :=
  (List.range 12).map (fun j =>
    let base := (matGet hOrdLit i j).foldl (fun acc (k, v) => addTerm k (-v) acc) []
    if i == j then addTerm 41760 48 base else base)
def targetCoercRow (i : Nat) : List (List (Nat × Int)) :=
  let ei := posRoot i
  (List.range 12).map (fun j =>
    let ej := posRoot j
    let a0 := (matGet hOrdLit i j).foldl (fun acc (k, v) => addTerm k (12 * v) acc) []
    let a1 := addTerm 41760 18 a0
    let a2 := strictNat (shiftKey ei) (fun sk => addTerm sk (-18) a1)
    let a3 := strictNat (shiftKey (vNeg ej)) (fun sk => addTerm sk (-18) a2)
    let a4 := strictNat (shiftKey (vSub ei ej)) (fun sk => addTerm sk 18 a3)
    if i == j then
      let a5 := addTerm 41760 (-96) a4
      allRootsList.foldl (fun acc r => strictNat (shiftKey r) (fun sk => addTerm sk 4 acc)) a5
    else a4)
private theorem gramUpp_row_0 : gramRow25 upp24V 3 0 = targetUpp24Row 0 := beq_iff_eq.mp (rfl : (gramRow25 upp24V 3 0 == targetUpp24Row 0) = true)
private theorem gramUpp_row_1 : gramRow25 upp24V 3 1 = targetUpp24Row 1 := beq_iff_eq.mp (rfl : (gramRow25 upp24V 3 1 == targetUpp24Row 1) = true)
private theorem gramUpp_row_2 : gramRow25 upp24V 3 2 = targetUpp24Row 2 := beq_iff_eq.mp (rfl : (gramRow25 upp24V 3 2 == targetUpp24Row 2) = true)
private theorem gramUpp_row_3 : gramRow25 upp24V 3 3 = targetUpp24Row 3 := beq_iff_eq.mp (rfl : (gramRow25 upp24V 3 3 == targetUpp24Row 3) = true)
private theorem gramUpp_row_4 : gramRow25 upp24V 3 4 = targetUpp24Row 4 := beq_iff_eq.mp (rfl : (gramRow25 upp24V 3 4 == targetUpp24Row 4) = true)
private theorem gramUpp_row_5 : gramRow25 upp24V 3 5 = targetUpp24Row 5 := beq_iff_eq.mp (rfl : (gramRow25 upp24V 3 5 == targetUpp24Row 5) = true)
private theorem gramUpp_row_6 : gramRow25 upp24V 3 6 = targetUpp24Row 6 := beq_iff_eq.mp (rfl : (gramRow25 upp24V 3 6 == targetUpp24Row 6) = true)
private theorem gramUpp_row_7 : gramRow25 upp24V 3 7 = targetUpp24Row 7 := beq_iff_eq.mp (rfl : (gramRow25 upp24V 3 7 == targetUpp24Row 7) = true)
private theorem gramUpp_row_8 : gramRow25 upp24V 3 8 = targetUpp24Row 8 := beq_iff_eq.mp (rfl : (gramRow25 upp24V 3 8 == targetUpp24Row 8) = true)
private theorem gramUpp_row_9 : gramRow25 upp24V 3 9 = targetUpp24Row 9 := beq_iff_eq.mp (rfl : (gramRow25 upp24V 3 9 == targetUpp24Row 9) = true)
private theorem gramUpp_row_10 : gramRow25 upp24V 3 10 = targetUpp24Row 10 := beq_iff_eq.mp (rfl : (gramRow25 upp24V 3 10 == targetUpp24Row 10) = true)
private theorem gramUpp_row_11 : gramRow25 upp24V 3 11 = targetUpp24Row 11 := beq_iff_eq.mp (rfl : (gramRow25 upp24V 3 11 == targetUpp24Row 11) = true)
private theorem gramCoerc_row_0 : gramRow25 coercV 1 0 = targetCoercRow 0 := beq_iff_eq.mp (rfl : (gramRow25 coercV 1 0 == targetCoercRow 0) = true)
private theorem gramCoerc_row_1 : gramRow25 coercV 1 1 = targetCoercRow 1 := beq_iff_eq.mp (rfl : (gramRow25 coercV 1 1 == targetCoercRow 1) = true)
private theorem gramCoerc_row_2 : gramRow25 coercV 1 2 = targetCoercRow 2 := beq_iff_eq.mp (rfl : (gramRow25 coercV 1 2 == targetCoercRow 2) = true)
private theorem gramCoerc_row_3 : gramRow25 coercV 1 3 = targetCoercRow 3 := beq_iff_eq.mp (rfl : (gramRow25 coercV 1 3 == targetCoercRow 3) = true)
private theorem gramCoerc_row_4 : gramRow25 coercV 1 4 = targetCoercRow 4 := beq_iff_eq.mp (rfl : (gramRow25 coercV 1 4 == targetCoercRow 4) = true)
private theorem gramCoerc_row_5 : gramRow25 coercV 1 5 = targetCoercRow 5 := beq_iff_eq.mp (rfl : (gramRow25 coercV 1 5 == targetCoercRow 5) = true)
private theorem gramCoerc_row_6 : gramRow25 coercV 1 6 = targetCoercRow 6 := beq_iff_eq.mp (rfl : (gramRow25 coercV 1 6 == targetCoercRow 6) = true)
private theorem gramCoerc_row_7 : gramRow25 coercV 1 7 = targetCoercRow 7 := beq_iff_eq.mp (rfl : (gramRow25 coercV 1 7 == targetCoercRow 7) = true)
private theorem gramCoerc_row_8 : gramRow25 coercV 1 8 = targetCoercRow 8 := beq_iff_eq.mp (rfl : (gramRow25 coercV 1 8 == targetCoercRow 8) = true)
private theorem gramCoerc_row_9 : gramRow25 coercV 1 9 = targetCoercRow 9 := beq_iff_eq.mp (rfl : (gramRow25 coercV 1 9 == targetCoercRow 9) = true)
private theorem gramCoerc_row_10 : gramRow25 coercV 1 10 = targetCoercRow 10 := beq_iff_eq.mp (rfl : (gramRow25 coercV 1 10 == targetCoercRow 10) = true)
private theorem gramCoerc_row_11 : gramRow25 coercV 1 11 = targetCoercRow 11 := beq_iff_eq.mp (rfl : (gramRow25 coercV 1 11 == targetCoercRow 11) = true)
theorem thm04_exact_laurent_gram_identities_hord :
    buildAllPetrieEntries true = hAltLit ∧ buildAllPetrieEntries false = hOrdLit ∧
    (List.range 12).map (gramRow25 upp24V 3) = (List.range 12).map targetUpp24Row ∧
    (List.range 12).map (gramRow25 coercV 1) = (List.range 12).map targetCoercRow := by
  refine ⟨hAltLit_eq_derived, hOrdLit_eq_derived, ?_, ?_⟩
  · simp only [List.range, List.range.loop, List.map_cons, List.map_nil, gramUpp_row_0, gramUpp_row_1, gramUpp_row_2, gramUpp_row_3, gramUpp_row_4, gramUpp_row_5, gramUpp_row_6, gramUpp_row_7, gramUpp_row_8, gramUpp_row_9, gramUpp_row_10, gramUpp_row_11]
  · simp only [List.range, List.range.loop, List.map_cons, List.map_nil, gramCoerc_row_0, gramCoerc_row_1, gramCoerc_row_2, gramCoerc_row_3, gramCoerc_row_4, gramCoerc_row_5, gramCoerc_row_6, gramCoerc_row_7, gramCoerc_row_8, gramCoerc_row_9, gramCoerc_row_10, gramCoerc_row_11]

-- THEOREM 5: All 12 Exact Rational Signed Central Idempotents E_0..E_11 (glcm = 576, sum dims = 120)
def eIdem0V : Vec25 := ⟨24, -24, 0, 24, 24, -24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def eIdem1V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, -6, -6, 6, -6, -6, 6, -6, -6, 6, -6, -6, 6, 6⟩
def eIdem2V : Vec25 := ⟨48, -48, 0, 48, -24, 24, 0, 0, 0, 0, 12, 12, -12, -12, 12, -12, -12, -6, 6, 6, -6, 6, 6, -6, -6⟩
def eIdem3V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, -8, -8, 24, 0, 16, -16, 12, 12, -4, -4, 12, -20, 12, -20⟩
def eIdem4V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, -12, 12, -36, 12, 12, 12, 36, -36, 12, -12, -12, 12, 12, -12⟩
def eIdem5V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, -16, -16, 48, 0, -16, 16, -48, -48, 16, 16, 0, -16, 0, -16⟩
def eIdem6V : Vec25 := ⟨96, 96, 0, 0, 48, 48, 0, 0, 0, 0, 24, 24, 24, 24, 0, 0, 0, 12, 12, 12, 12, 12, 12, 12, 12⟩
def eIdem7V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, -24, 24, -72, 24, 24, 24, -36, 36, -12, 12, 12, -12, -12, 12⟩
def eIdem8V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, -32, -32, 96, 0, -32, 32, 48, 48, -16, -16, 0, 16, 0, 16⟩
def eIdem9V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108, 36, -36, -108, -36, 0, 0, 27, -27, 9, -9, 9, -27, -9, 27⟩
def eIdem10V : Vec25 := ⟨216, -216, 0, -72, 0, 0, 0, 0, 0, 0, 54, -18, 18, -54, -18, -18, -18, -27, 27, -9, 9, -9, 27, 9, -27⟩
def eIdem11V : Vec25 := ⟨192, 192, 0, 0, -48, -48, 0, 0, 0, 0, 96, 32, 32, 96, 0, 32, -32, -24, -24, -8, -8, -24, 8, -24, 8⟩
def idemOf (a : Nat) : Vec25 := (cond (Nat.ble 6 a) (cond (Nat.ble 9 a) (cond (Nat.ble 10 a) (cond (Nat.ble 11 a) eIdem11V eIdem10V) eIdem9V) (cond (Nat.ble 7 a) (cond (Nat.ble 8 a) eIdem8V eIdem7V) eIdem6V)) (cond (Nat.ble 3 a) (cond (Nat.ble 4 a) (cond (Nat.ble 5 a) eIdem5V eIdem4V) eIdem3V) (cond (Nat.ble 1 a) (cond (Nat.ble 2 a) eIdem2V eIdem1V) eIdem0V)))
def idemDim (a : Nat) : Int := (cond (Nat.ble 6 a) (cond (Nat.ble 9 a) (cond (Nat.ble 10 a) (cond (Nat.ble 11 a) 24 18) 18) (cond (Nat.ble 7 a) (cond (Nat.ble 8 a) 16 12) 8)) (cond (Nat.ble 3 a) (cond (Nat.ble 4 a) (cond (Nat.ble 5 a) 8 6) 4) (cond (Nat.ble 1 a) (cond (Nat.ble 2 a) 4 1) 1)))
private theorem idem_sum_eq : (add25V (add25V (add25V (add25V (add25V (add25V (add25V (add25V (add25V (add25V (add25V eIdem0V eIdem1V) eIdem2V) eIdem3V) eIdem4V) eIdem5V) eIdem6V) eIdem7V) eIdem8V) eIdem9V) eIdem10V) eIdem11V) = scale25V 576 id25V := rfl
private theorem idem_mul_chk : allNat 12 (fun a => allNat 12 (fun b => mul25V (idemOf a) (idemOf b) == (if a == b then scale25V 576 (idemOf a) else zero25V))) = true := rfl
private theorem idem_tr_chk : allNat 12 (fun a => let E := idemOf a; (24 * E.f0 + 96 * E.f10) == 576 * idemDim a) = true := rfl
def basis0V : Vec25 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def basis1V : Vec25 := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def basis2V : Vec25 := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def basis3V : Vec25 := ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def basis4V : Vec25 := ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def basis5V : Vec25 := ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def basis6V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def basis7V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def basis8V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def basis9V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def basis10V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def basis11V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def basis12V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def basis13V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def basis14V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def basis15V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def basis16V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
def basis17V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
def basis18V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩
def basis19V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩
def basis20V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩
def basis21V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩
def basis22V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩
def basis23V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩
def basis24V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩
def basis25V (j : Nat) : Vec25 := (cond (Nat.ble 12 j) (cond (Nat.ble 18 j) (cond (Nat.ble 21 j) (cond (Nat.ble 23 j) (cond (Nat.ble 24 j) basis24V basis23V) (cond (Nat.ble 22 j) basis22V basis21V)) (cond (Nat.ble 19 j) (cond (Nat.ble 20 j) basis20V basis19V) basis18V)) (cond (Nat.ble 15 j) (cond (Nat.ble 16 j) (cond (Nat.ble 17 j) basis17V basis16V) basis15V) (cond (Nat.ble 13 j) (cond (Nat.ble 14 j) basis14V basis13V) basis12V))) (cond (Nat.ble 6 j) (cond (Nat.ble 9 j) (cond (Nat.ble 10 j) (cond (Nat.ble 11 j) basis11V basis10V) basis9V) (cond (Nat.ble 7 j) (cond (Nat.ble 8 j) basis8V basis7V) basis6V)) (cond (Nat.ble 3 j) (cond (Nat.ble 4 j) (cond (Nat.ble 5 j) basis5V basis4V) basis3V) (cond (Nat.ble 1 j) (cond (Nat.ble 2 j) basis2V basis1V) basis0V))))
private theorem idem_central_chk_0 : allNat 25 (fun j => mul25V eIdem0V (basis25V j) == mul25V (basis25V j) eIdem0V) = true := rfl
private theorem idem_central_chk_1 : allNat 25 (fun j => mul25V eIdem1V (basis25V j) == mul25V (basis25V j) eIdem1V) = true := rfl
private theorem idem_central_chk_2 : allNat 25 (fun j => mul25V eIdem2V (basis25V j) == mul25V (basis25V j) eIdem2V) = true := rfl
private theorem idem_central_chk_3 : allNat 25 (fun j => mul25V eIdem3V (basis25V j) == mul25V (basis25V j) eIdem3V) = true := rfl
private theorem idem_central_chk_4 : allNat 25 (fun j => mul25V eIdem4V (basis25V j) == mul25V (basis25V j) eIdem4V) = true := rfl
private theorem idem_central_chk_5 : allNat 25 (fun j => mul25V eIdem5V (basis25V j) == mul25V (basis25V j) eIdem5V) = true := rfl
private theorem idem_central_chk_6 : allNat 25 (fun j => mul25V eIdem6V (basis25V j) == mul25V (basis25V j) eIdem6V) = true := rfl
private theorem idem_central_chk_7 : allNat 25 (fun j => mul25V eIdem7V (basis25V j) == mul25V (basis25V j) eIdem7V) = true := rfl
private theorem idem_central_chk_8 : allNat 25 (fun j => mul25V eIdem8V (basis25V j) == mul25V (basis25V j) eIdem8V) = true := rfl
private theorem idem_central_chk_9 : allNat 25 (fun j => mul25V eIdem9V (basis25V j) == mul25V (basis25V j) eIdem9V) = true := rfl
private theorem idem_central_chk_10 : allNat 25 (fun j => mul25V eIdem10V (basis25V j) == mul25V (basis25V j) eIdem10V) = true := rfl
private theorem idem_central_chk_11 : allNat 25 (fun j => mul25V eIdem11V (basis25V j) == mul25V (basis25V j) eIdem11V) = true := rfl
private theorem idem_central_all (a : Fin 12) : allNat 25 (fun j => mul25V (idemOf a.val) (basis25V j) == mul25V (basis25V j) (idemOf a.val)) = true := by
  rcases a with ⟨a, ha⟩
  match a with
  | 0 => exact idem_central_chk_0
  | 1 => exact idem_central_chk_1
  | 2 => exact idem_central_chk_2
  | 3 => exact idem_central_chk_3
  | 4 => exact idem_central_chk_4
  | 5 => exact idem_central_chk_5
  | 6 => exact idem_central_chk_6
  | 7 => exact idem_central_chk_7
  | 8 => exact idem_central_chk_8
  | 9 => exact idem_central_chk_9
  | 10 => exact idem_central_chk_10
  | 11 => exact idem_central_chk_11
  | _ + 12 => omega
theorem thm05_twelve_signed_central_idempotents :
    (∀ a b : Fin 12, ∀ r c : Fin 120, matMul120 (matOf25 (v2fn (idemOf a.val))) (matOf25 (v2fn (idemOf b.val))) r c =
      if a = b then 576 * matOf25 (v2fn (idemOf a.val)) r c else 0) ∧
    (∀ a : Fin 12, ∀ j : Fin 25, ∀ r c : Fin 120,
      matMul120 (matOf25 (v2fn (idemOf a.val))) (matOf25 (v2fn (basis25V j.val))) r c =
      matMul120 (matOf25 (v2fn (basis25V j.val))) (matOf25 (v2fn (idemOf a.val))) r c) ∧
    (∀ r c : Fin 120, matOf25 (v2fn (add25V (add25V (add25V (add25V (add25V (add25V (add25V (add25V (add25V (add25V (add25V eIdem0V eIdem1V) eIdem2V) eIdem3V) eIdem4V) eIdem5V) eIdem6V) eIdem7V) eIdem8V) eIdem9V) eIdem10V) eIdem11V)) r c = 576 * matOf25 (v2fn id25V) r c) ∧
    (∀ a : Fin 12, 24 * (idemOf a.val).f0 + 96 * (idemOf a.val).f10 = 576 * idemDim a.val) ∧
    ((List.range 12).foldl (fun acc a => acc + idemDim a) 0 = 120) := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · intro a b r c
    have h1 := beq_iff_eq.mp (allNat_true (allNat_true idem_mul_chk a.val a.isLt) b.val b.isLt)
    have h2 := beq_iff_eq.mp (allNat_true (allNat_true idem_mul_chk b.val b.isLt) a.val a.isLt)
    by_cases hab : a = b
    · subst hab; simp only [beq_self_eq_true, ite_true] at h1
      simpa using thm02_signed_wf4_commutant_full_120x120_bridge (idemOf a.val) (idemOf a.val) (idemOf a.val) 576 h1 h1 r c
    · have hne1 : (a.val == b.val) = false := by
        cases h : (a.val == b.val) with
        | false => rfl
        | true => exact absurd (Fin.ext (beq_iff_eq.mp h)) hab
      have hne2 : (b.val == a.val) = false := by
        cases h : (b.val == a.val) with
        | false => rfl
        | true => exact absurd (Fin.ext (beq_iff_eq.mp h)).symm hab
      rw [hne1] at h1; rw [hne2] at h2; simp only [Bool.false_eq_true, ite_false] at h1 h2
      have h1' : mul25V (idemOf a.val) (idemOf b.val) = scale25V 0 zero25V := h1
      have h2' : mul25V (idemOf b.val) (idemOf a.val) = scale25V 0 zero25V := h2
      have hbr := thm02_signed_wf4_commutant_full_120x120_bridge (idemOf a.val) (idemOf b.val) zero25V 0 h1' h2' r c
      simp only [hab, ite_false, Int.zero_mul] at hbr ⊢; exact hbr
  · intro a j r c
    have hc := beq_iff_eq.mp (allNat_true (idem_central_all a) j.val j.isLt)
    have h1 : mul25V (idemOf a.val) (basis25V j.val) = scale25V 1 (mul25V (idemOf a.val) (basis25V j.val)) := (scale25V_one _).symm
    have h2 : mul25V (basis25V j.val) (idemOf a.val) = scale25V 1 (mul25V (idemOf a.val) (basis25V j.val)) := by rw [← hc]; exact (scale25V_one _).symm
    have hL := thm02_signed_wf4_commutant_full_120x120_bridge (idemOf a.val) (basis25V j.val) (mul25V (idemOf a.val) (basis25V j.val)) 1 h1 h2 r c
    have hR := thm02_signed_wf4_commutant_full_120x120_bridge (basis25V j.val) (idemOf a.val) (mul25V (idemOf a.val) (basis25V j.val)) 1 h2 h1 r c
    rw [hL, hR]
  · intro r c; unfold matOf25; rw [idem_sum_eq, v2fn_scale25V, ← Int.mul_assoc, Int.mul_comm (signedSgnInt r.val c.val) 576, Int.mul_assoc]
  · intro a; exact beq_iff_eq.mp (allNat_true idem_tr_chk a.val a.isLt)

-- THEOREM 6: Universal Full 120x120 PSD of G_upp24, Rank-2 B_24 Kernel Projector, & 3-Point Triality X-Orbit Uniqueness
def uppH0V : Vec25 := ⟨3, -3, 0, 3, 3, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def uppT0_0V : Vec25 := ⟨1, -1, 0, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def uppH1V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def uppH2V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def uppH3V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def uppH4V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def uppH5V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def uppH6V : Vec25 := ⟨8, 8, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def uppT6_0V : Vec25 := ⟨2, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def uppH7V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def uppH8V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def uppH9V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def uppH10V : Vec25 := ⟨9, -9, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def uppT10_0V : Vec25 := ⟨3, -3, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def uppH11V : Vec25 := ⟨4, 4, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def uppT11_0V : Vec25 := ⟨4, 4, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private theorem upp_proj_0_a : mul25V upp24V eIdem0V = scale25V 96 uppH0V := rfl
private theorem upp_proj_0_b : mul25V eIdem0V upp24V = scale25V 96 uppH0V := rfl
private theorem upp_proj_1_a : mul25V upp24V eIdem1V = scale25V 96 uppH1V := rfl
private theorem upp_proj_1_b : mul25V eIdem1V upp24V = scale25V 96 uppH1V := rfl
private theorem upp_proj_2_a : mul25V upp24V eIdem2V = scale25V 96 uppH2V := rfl
private theorem upp_proj_2_b : mul25V eIdem2V upp24V = scale25V 96 uppH2V := rfl
private theorem upp_proj_3_a : mul25V upp24V eIdem3V = scale25V 96 uppH3V := rfl
private theorem upp_proj_3_b : mul25V eIdem3V upp24V = scale25V 96 uppH3V := rfl
private theorem upp_proj_4_a : mul25V upp24V eIdem4V = scale25V 96 uppH4V := rfl
private theorem upp_proj_4_b : mul25V eIdem4V upp24V = scale25V 96 uppH4V := rfl
private theorem upp_proj_5_a : mul25V upp24V eIdem5V = scale25V 96 uppH5V := rfl
private theorem upp_proj_5_b : mul25V eIdem5V upp24V = scale25V 96 uppH5V := rfl
private theorem upp_proj_6_a : mul25V upp24V eIdem6V = scale25V 96 uppH6V := rfl
private theorem upp_proj_6_b : mul25V eIdem6V upp24V = scale25V 96 uppH6V := rfl
private theorem upp_proj_7_a : mul25V upp24V eIdem7V = scale25V 96 uppH7V := rfl
private theorem upp_proj_7_b : mul25V eIdem7V upp24V = scale25V 96 uppH7V := rfl
private theorem upp_proj_8_a : mul25V upp24V eIdem8V = scale25V 96 uppH8V := rfl
private theorem upp_proj_8_b : mul25V eIdem8V upp24V = scale25V 96 uppH8V := rfl
private theorem upp_proj_9_a : mul25V upp24V eIdem9V = scale25V 96 uppH9V := rfl
private theorem upp_proj_9_b : mul25V eIdem9V upp24V = scale25V 96 uppH9V := rfl
private theorem upp_proj_10_a : mul25V upp24V eIdem10V = scale25V 96 uppH10V := rfl
private theorem upp_proj_10_b : mul25V eIdem10V upp24V = scale25V 96 uppH10V := rfl
private theorem upp_proj_11_a : mul25V upp24V eIdem11V = scale25V 96 uppH11V := rfl
private theorem upp_proj_11_b : mul25V eIdem11V upp24V = scale25V 96 uppH11V := rfl
private theorem upp_sum_eq : (add25V (add25V (add25V (add25V (add25V (add25V (add25V (add25V (add25V (add25V (add25V uppH0V uppH1V) uppH2V) uppH3V) uppH4V) uppH5V) uppH6V) uppH7V) uppH8V) uppH9V) uppH10V) uppH11V) = scale25V 6 upp24V := rfl
private theorem upp_mp_0 : scale25V 1 (mul25V uppH0V uppH0V) = scale25V 72 uppH0V := rfl
private theorem upp_sos_0 : scale25V 8 uppH0V = scale25V 1 (mul25V uppT0_0V uppT0_0V) := rfl
private theorem upp_psd_0 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf25 (v2fn uppH0V)) x := psd_of_sq1 uppH0V uppT0_0V 8 1 (by omega) (by omega) upp_sos_0 x
private theorem upp_mp_6 : scale25V 1 (mul25V uppH6V uppH6V) = scale25V 48 uppH6V := rfl
private theorem upp_sos_6 : scale25V 3 uppH6V = scale25V 1 (mul25V uppT6_0V uppT6_0V) := rfl
private theorem upp_psd_6 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf25 (v2fn uppH6V)) x := psd_of_sq1 uppH6V uppT6_0V 3 1 (by omega) (by omega) upp_sos_6 x
private theorem upp_mp_10 : scale25V 1 (mul25V uppH10V uppH10V) = scale25V 24 uppH10V := rfl
private theorem upp_sos_10 : scale25V 8 uppH10V = scale25V 3 (mul25V uppT10_0V uppT10_0V) := rfl
private theorem upp_psd_10 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf25 (v2fn uppH10V)) x := psd_of_sq1 uppH10V uppT10_0V 8 3 (by omega) (by omega) upp_sos_10 x
private theorem upp_mp_11 : scale25V 1 (mul25V uppH11V uppH11V) = scale25V 12 uppH11V := rfl
private theorem upp_sos_11 : scale25V 12 uppH11V = scale25V 1 (mul25V uppT11_0V uppT11_0V) := rfl
private theorem upp_psd_11 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf25 (v2fn uppH11V)) x := psd_of_sq1 uppH11V uppT11_0V 12 1 (by omega) (by omega) upp_sos_11 x
theorem upp_universal_psd (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf25 (v2fn upp24V)) x := by
  apply int_nonneg_of_pos_mul (c := (6 : Int)) (by omega)
  rw [← quadForm120_scale 6 (matOf25 (v2fn upp24V)) x]
  have heq : ∀ r c : Fin 120, 6 * matOf25 (v2fn upp24V) r c = matOf25 (v2fn uppH0V) r c + matOf25 (v2fn uppH1V) r c + matOf25 (v2fn uppH2V) r c + matOf25 (v2fn uppH3V) r c + matOf25 (v2fn uppH4V) r c + matOf25 (v2fn uppH5V) r c + matOf25 (v2fn uppH6V) r c + matOf25 (v2fn uppH7V) r c + matOf25 (v2fn uppH8V) r c + matOf25 (v2fn uppH9V) r c + matOf25 (v2fn uppH10V) r c + matOf25 (v2fn uppH11V) r c := by
    intro r c; unfold matOf25; rw [← Int.mul_assoc, Int.mul_comm (6 : Int) (signedSgnInt r.val c.val), Int.mul_assoc, ← v2fn_scale25V, ← upp_sum_eq]
    simp only [v2fn_add25V, Int.mul_add]
  rw [quadForm120_ext heq x]; repeat rw [quadForm120_add]
  have h0 := upp_psd_0 x
  have h1 : quadForm120 (matOf25 (v2fn uppH1V)) x = 0 := by
    have hz : ∀ r c : Fin 120, matOf25 (v2fn uppH1V) r c = 0 := by intro r c; unfold matOf25; rw [show uppH1V = zero25V from rfl, v2fn_zero25V, Int.mul_zero]
    rw [quadForm120_ext hz x, quadForm120_zero]
  have h2 : quadForm120 (matOf25 (v2fn uppH2V)) x = 0 := by
    have hz : ∀ r c : Fin 120, matOf25 (v2fn uppH2V) r c = 0 := by intro r c; unfold matOf25; rw [show uppH2V = zero25V from rfl, v2fn_zero25V, Int.mul_zero]
    rw [quadForm120_ext hz x, quadForm120_zero]
  have h3 : quadForm120 (matOf25 (v2fn uppH3V)) x = 0 := by
    have hz : ∀ r c : Fin 120, matOf25 (v2fn uppH3V) r c = 0 := by intro r c; unfold matOf25; rw [show uppH3V = zero25V from rfl, v2fn_zero25V, Int.mul_zero]
    rw [quadForm120_ext hz x, quadForm120_zero]
  have h4 : quadForm120 (matOf25 (v2fn uppH4V)) x = 0 := by
    have hz : ∀ r c : Fin 120, matOf25 (v2fn uppH4V) r c = 0 := by intro r c; unfold matOf25; rw [show uppH4V = zero25V from rfl, v2fn_zero25V, Int.mul_zero]
    rw [quadForm120_ext hz x, quadForm120_zero]
  have h5 : quadForm120 (matOf25 (v2fn uppH5V)) x = 0 := by
    have hz : ∀ r c : Fin 120, matOf25 (v2fn uppH5V) r c = 0 := by intro r c; unfold matOf25; rw [show uppH5V = zero25V from rfl, v2fn_zero25V, Int.mul_zero]
    rw [quadForm120_ext hz x, quadForm120_zero]
  have h6 := upp_psd_6 x
  have h7 : quadForm120 (matOf25 (v2fn uppH7V)) x = 0 := by
    have hz : ∀ r c : Fin 120, matOf25 (v2fn uppH7V) r c = 0 := by intro r c; unfold matOf25; rw [show uppH7V = zero25V from rfl, v2fn_zero25V, Int.mul_zero]
    rw [quadForm120_ext hz x, quadForm120_zero]
  have h8 : quadForm120 (matOf25 (v2fn uppH8V)) x = 0 := by
    have hz : ∀ r c : Fin 120, matOf25 (v2fn uppH8V) r c = 0 := by intro r c; unfold matOf25; rw [show uppH8V = zero25V from rfl, v2fn_zero25V, Int.mul_zero]
    rw [quadForm120_ext hz x, quadForm120_zero]
  have h9 : quadForm120 (matOf25 (v2fn uppH9V)) x = 0 := by
    have hz : ∀ r c : Fin 120, matOf25 (v2fn uppH9V) r c = 0 := by intro r c; unfold matOf25; rw [show uppH9V = zero25V from rfl, v2fn_zero25V, Int.mul_zero]
    rw [quadForm120_ext hz x, quadForm120_zero]
  have h10 := upp_psd_10 x
  have h11 := upp_psd_11 x
  omega
def qUppV : Vec25 := ⟨41, 13, 0, -4, -4, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def pKerUppV : Vec25 := ⟨2, -2, 0, 2, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def rUppV : Vec25 := ⟨132, 12, 0, -12, 6, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private theorem upp_mp_sum : add25V rUppV (scale25V 6 pKerUppV) = scale25V 144 pIn24V := rfl
private theorem upp_mp_qg : mul25V qUppV upp24V = rUppV := rfl
private theorem upp_mp_gq : mul25V upp24V qUppV = rUppV := rfl
private theorem upp_ker_ann : mul25V upp24V pKerUppV = zero25V := rfl
private theorem upp_ker_ann' : mul25V pKerUppV upp24V = zero25V := rfl
private theorem upp_ker_idem : mul25V pKerUppV pKerUppV = scale25V 24 pKerUppV := rfl
private theorem pKerUpp_pair_sum_chk : allNat 12 (fun i => all120 (fun c => (signedSgnInt (10 * i) c * v2fn pKerUppV (signedOidNat (10 * i) c) + signedSgnInt (10 * i + 1) c * v2fn pKerUppV (signedOidNat (10 * i + 1) c)) == 0)) = true := rfl
private theorem pKerUpp_blk_const_chk : allNat 3 (fun b => allNat 4 (fun t => all120 (fun c => (signedSgnInt (10 * (4 * b + t)) c * v2fn pKerUppV (signedOidNat (10 * (4 * b + t)) c)) == (signedSgnInt (10 * (4 * b)) c * v2fn pKerUppV (signedOidNat (10 * (4 * b)) c))))) = true := rfl
private theorem pKerUpp_triality_sum_chk : all120 (fun c => (signedSgnInt 0 c * v2fn pKerUppV (signedOidNat 0 c) + signedSgnInt 40 c * v2fn pKerUppV (signedOidNat 40 c) + signedSgnInt 80 c * v2fn pKerUppV (signedOidNat 80 c)) == 0) = true := rfl
def countXOrbitClasses : Nat :=
  let qs : List Vec4 := [(0,0,0,0), (0,0,0,1), (0,0,1,0), (0,0,1,1), (0,1,0,0), (0,1,0,1), (0,1,1,0), (0,1,1,1)]
  qs.foldl (fun acc q =>
    let negBlks := (List.range 3).foldl (fun nb b =>
      if allNat 4 (fun t => (vDot q (posRoot (4 * b + t)) % 2 + 2) % 2 == 1) then nb + 1 else nb) 0
    if 2 ≤ negBlks then acc + 1 else acc) 0

theorem thm06_upp24_universal_psd_and_x_orbit_uniqueness :
    (∀ x : Fin 120 → Int, 0 ≤ quadForm120 (matOf25 (v2fn upp24V)) x) ∧
    (∀ r c : Fin 120, matMul120 (matOf25 (v2fn upp24V)) (matOf25 (v2fn pKerUppV)) r c = 0) ∧
    (∀ r c : Fin 120, matMul120 (matOf25 (v2fn pKerUppV)) (matOf25 (v2fn pKerUppV)) r c = 24 * matOf25 (v2fn pKerUppV) r c) ∧
    (24 * pKerUppV.f0 + 96 * pKerUppV.f10 = 2 * 24) ∧
    (∀ z : Fin 120 → Int, (∀ r : Fin 120, sumFin120 (fun c => matOf25 (v2fn upp24V) r c * z c) = 0) →
      (∀ i : Fin 12, z ⟨10 * i.val + 1, by omega⟩ = -z ⟨10 * i.val, by omega⟩) ∧
      (∀ b : Fin 3, ∀ t : Fin 4, z ⟨10 * (4 * b.val + t.val), by omega⟩ = z ⟨10 * (4 * b.val), by omega⟩) ∧
      (z ⟨0, by decide⟩ + z ⟨40, by decide⟩ + z ⟨80, by decide⟩ = 0)) ∧
    (countXOrbitClasses = 3) := by
  refine ⟨upp_universal_psd, ?_, ?_, rfl, ?_, rfl⟩
  · intro r c; have h := thm02_signed_wf4_commutant_full_120x120_bridge upp24V pKerUppV zero25V 0 upp_ker_ann upp_ker_ann' r c; simpa using h
  · intro r c; exact thm02_signed_wf4_commutant_full_120x120_bridge pKerUppV pKerUppV pKerUppV 24 upp_ker_idem upp_ker_idem r c
  · intro z hz
    have hproj := ker_eq_im_of_subspace_pseudoinv upp24V qUppV pKerUppV rUppV pIn24V 144 24 6 (by omega) rfl upp_mp_sum upp_mp_qg upp_mp_gq z hz
    have hpin : ∀ r : Fin 120, r.val % 10 < 2 → sumFin120 (fun c => matOf25 (v2fn pIn24V) r c * z c) = z r := by
      intro r hr; have heq : ∀ c : Fin 120, matOf25 (v2fn pIn24V) r c * z c = (if r = c then (1 : Int) else 0) * z c := by
        intro c; rw [matOf25_pIn24V]; by_cases hrc : r = c
        · subst hrc; simp [hr]
        · simp [hrc]
      rw [sumFin120_ext heq, sumFin120_delta]
    refine ⟨?_, ?_, ?_⟩
    · intro i; apply int_eq_of_pos_mul (c := (24 : Int)) (by omega)
      have ha := hproj ⟨10 * i.val, by omega⟩; rw [hpin ⟨10 * i.val, by omega⟩ (by dsimp; omega)] at ha
      have hb := hproj ⟨10 * i.val + 1, by omega⟩; rw [hpin ⟨10 * i.val + 1, by omega⟩ (by dsimp; omega)] at hb
      have hsum : 24 * z ⟨10 * i.val, by omega⟩ + 24 * z ⟨10 * i.val + 1, by omega⟩ = 0 := by
        rw [ha, hb, ← sumFin120_add]
        have h0 : ∀ c : Fin 120, matOf25 (v2fn pKerUppV) ⟨10 * i.val, by omega⟩ c * z c + matOf25 (v2fn pKerUppV) ⟨10 * i.val + 1, by omega⟩ c * z c = 0 := by
          intro c; have hc := beq_iff_eq.mp (all120_true (allNat_true pKerUpp_pair_sum_chk i.val i.isLt) c.val c.isLt)
          unfold matOf25; rw [← Int.add_mul]; change (_ + _) * z c = 0; rw [hc, Int.zero_mul]
        rw [sumFin120_ext h0, sumFin120_zero]
      rw [Int.mul_neg]; omega
    · intro b t; apply int_eq_of_pos_mul (c := (24 : Int)) (by omega)
      have ha := hproj ⟨10 * (4 * b.val + t.val), by omega⟩; rw [hpin ⟨10 * (4 * b.val + t.val), by omega⟩ (by dsimp; omega)] at ha
      have hb := hproj ⟨10 * (4 * b.val), by omega⟩; rw [hpin ⟨10 * (4 * b.val), by omega⟩ (by dsimp; omega)] at hb
      rw [ha, hb]; apply sumFin120_ext; intro c
      have hc := beq_iff_eq.mp (all120_true (allNat_true (allNat_true pKerUpp_blk_const_chk b.val b.isLt) t.val t.isLt) c.val c.isLt)
      unfold matOf25; change _ * z c = _ * z c; rw [hc]
    · apply int_eq_of_pos_mul (c := (24 : Int)) (by omega)
      simp only [Int.mul_add, Int.mul_zero]
      have h0 := hproj ⟨0, by decide⟩; rw [hpin ⟨0, by decide⟩ (by decide)] at h0
      have h4 := hproj ⟨40, by decide⟩; rw [hpin ⟨40, by decide⟩ (by decide)] at h4
      have h8 := hproj ⟨80, by decide⟩; rw [hpin ⟨80, by decide⟩ (by decide)] at h8
      rw [h0, h4, h8]; repeat rw [← sumFin120_add]
      have hz3 : ∀ c : Fin 120, matOf25 (v2fn pKerUppV) ⟨0, by decide⟩ c * z c + matOf25 (v2fn pKerUppV) ⟨40, by decide⟩ c * z c + matOf25 (v2fn pKerUppV) ⟨80, by decide⟩ c * z c = 0 := by
        intro c; have hc := beq_iff_eq.mp (all120_true pKerUpp_triality_sum_chk c.val c.isLt)
        unfold matOf25; rw [← Int.add_mul, ← Int.add_mul]; change (_ + _ + _) * z c = 0; rw [hc, Int.zero_mul]
      rw [sumFin120_ext hz3, sumFin120_zero]

-- THEOREM 7: Universal Full 120x120 PSD of G_coerc (Global Sharp IR Coercivity lambda_2(H_ord) >= Delta/3) & Rank-33 Projector
def coeH0V : Vec25 := ⟨672, -672, 0, 672, 672, -672, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def coeT0_0V : Vec25 := ⟨1, -1, 0, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def coeH1V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26, 26, -26, -26, 26, -26, -26, 26, -26, -26, 26, -26, -26, 26, 26⟩
def coeT1_0V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1⟩
def coeH2V : Vec25 := ⟨192, -192, 0, 192, -96, 96, -24, 24, 24, -24, 4, 4, -4, -4, 4, -4, -4, -2, 2, 2, -2, 2, 2, -2, -2⟩
def coeT2_0V : Vec25 := ⟨96, -96, 0, 96, -48, 48, -12, 12, 12, -12, 2, 2, -2, -2, 2, -2, -2, -1, 1, 1, -1, 1, 1, -1, -1⟩
def coeH3V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, -32, -32, 96, 0, 64, -64, 48, 48, -16, -16, 48, -80, 48, -80⟩
def coeT3_0V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, -2, -2, 6, 0, 4, -4, 3, 3, -1, -1, 3, -5, 3, -5⟩
def coeH4V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def coeH5V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120, -40, -40, 120, 0, -40, 40, -120, -120, 40, 40, 0, -40, 0, -40⟩
def coeT5_0V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -1, -1, 3, 0, -1, 1, -3, -3, 1, 1, 0, -1, 0, -1⟩
def coeH6V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def coeH7V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 144, -48, 48, -144, 48, 48, 48, -72, 72, -24, 24, 24, -24, -24, 24⟩
def coeT7_0V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, -2, 2, -6, 2, 2, 2, -3, 3, -1, 1, 1, -1, -1, 1⟩
def coeH8V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, -16, -16, 48, 0, -16, 16, 24, 24, -8, -8, 0, 8, 0, 8⟩
def coeT8_0V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, -2, -2, 6, 0, -2, 2, 3, 3, -1, -1, 0, 1, 0, 1⟩
def coeH9V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 216, 0, 0, -216, -72, -36, -36, 9, -9, 51, -51, 3, -105, -3, 105⟩
def coeT9_0V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 0, 0, -72, -24, -12, -12, 3, -3, 17, -17, 1, -35, -1, 35⟩
def coeT9_1V : Vec25 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 4, -4, -12, -4, 0, 0, 3, -3, 1, -1, 1, -3, -1, 3⟩
def coeH10V : Vec25 := ⟨576, -576, 0, -192, 0, 0, -72, 72, -24, 24, 18, -6, 6, -18, -6, -6, -6, -9, 9, -3, 3, -3, 9, 3, -9⟩
def coeT10_0V : Vec25 := ⟨192, -192, 0, -64, 0, 0, -24, 24, -8, 8, 6, -2, 2, -6, -2, -2, -2, -3, 3, -1, 1, -1, 3, 1, -3⟩
def coeH11V : Vec25 := ⟨768, 768, 96, 0, -192, -192, -96, -96, 0, 0, 144, 112, 112, 144, 0, 16, -16, 0, 0, -16, -16, -48, -32, -48, -32⟩
def coeT11_0V : Vec25 := ⟨48, 48, 6, 0, -12, -12, -6, -6, 0, 0, 9, 7, 7, 9, 0, 1, -1, 0, 0, -1, -1, -3, -2, -3, -2⟩
def coeT11_1V : Vec25 := ⟨240, 240, 12, 0, -60, -60, -30, -30, 6, 6, 72, 56, 56, 72, 0, 8, -8, 9, 9, -5, -5, -27, -19, -27, -19⟩
private theorem coe_proj_0_a : mul25V coercV eIdem0V = scale25V 12 coeH0V := rfl
private theorem coe_proj_0_b : mul25V eIdem0V coercV = scale25V 12 coeH0V := rfl
private theorem coe_proj_1_a : mul25V coercV eIdem1V = scale25V 12 coeH1V := rfl
private theorem coe_proj_1_b : mul25V eIdem1V coercV = scale25V 12 coeH1V := rfl
private theorem coe_proj_2_a : mul25V coercV eIdem2V = scale25V 12 coeH2V := rfl
private theorem coe_proj_2_b : mul25V eIdem2V coercV = scale25V 12 coeH2V := rfl
private theorem coe_proj_3_a : mul25V coercV eIdem3V = scale25V 12 coeH3V := rfl
private theorem coe_proj_3_b : mul25V eIdem3V coercV = scale25V 12 coeH3V := rfl
private theorem coe_proj_4_a : mul25V coercV eIdem4V = scale25V 12 coeH4V := rfl
private theorem coe_proj_4_b : mul25V eIdem4V coercV = scale25V 12 coeH4V := rfl
private theorem coe_proj_5_a : mul25V coercV eIdem5V = scale25V 12 coeH5V := rfl
private theorem coe_proj_5_b : mul25V eIdem5V coercV = scale25V 12 coeH5V := rfl
private theorem coe_proj_6_a : mul25V coercV eIdem6V = scale25V 12 coeH6V := rfl
private theorem coe_proj_6_b : mul25V eIdem6V coercV = scale25V 12 coeH6V := rfl
private theorem coe_proj_7_a : mul25V coercV eIdem7V = scale25V 12 coeH7V := rfl
private theorem coe_proj_7_b : mul25V eIdem7V coercV = scale25V 12 coeH7V := rfl
private theorem coe_proj_8_a : mul25V coercV eIdem8V = scale25V 12 coeH8V := rfl
private theorem coe_proj_8_b : mul25V eIdem8V coercV = scale25V 12 coeH8V := rfl
private theorem coe_proj_9_a : mul25V coercV eIdem9V = scale25V 12 coeH9V := rfl
private theorem coe_proj_9_b : mul25V eIdem9V coercV = scale25V 12 coeH9V := rfl
private theorem coe_proj_10_a : mul25V coercV eIdem10V = scale25V 12 coeH10V := rfl
private theorem coe_proj_10_b : mul25V eIdem10V coercV = scale25V 12 coeH10V := rfl
private theorem coe_proj_11_a : mul25V coercV eIdem11V = scale25V 12 coeH11V := rfl
private theorem coe_proj_11_b : mul25V eIdem11V coercV = scale25V 12 coeH11V := rfl
private theorem coe_sum_eq : (add25V (add25V (add25V (add25V (add25V (add25V (add25V (add25V (add25V (add25V (add25V coeH0V coeH1V) coeH2V) coeH3V) coeH4V) coeH5V) coeH6V) coeH7V) coeH8V) coeH9V) coeH10V) coeH11V) = scale25V 48 coercV := rfl
private theorem coe_mp_0 : scale25V 1 (mul25V coeH0V coeH0V) = scale25V 16128 coeH0V := rfl
private theorem coe_sos_0 : scale25V 1 coeH0V = scale25V 28 (mul25V coeT0_0V coeT0_0V) := rfl
private theorem coe_psd_0 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf25 (v2fn coeH0V)) x := psd_of_sq1 coeH0V coeT0_0V 1 28 (by omega) (by omega) coe_sos_0 x
private theorem coe_mp_1 : scale25V 1 (mul25V coeH1V coeH1V) = scale25V 2496 coeH1V := rfl
private theorem coe_sos_1 : scale25V 48 coeH1V = scale25V 13 (mul25V coeT1_0V coeT1_0V) := rfl
private theorem coe_psd_1 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf25 (v2fn coeH1V)) x := psd_of_sq1 coeH1V coeT1_0V 48 13 (by omega) (by omega) coe_sos_1 x
private theorem coe_mp_2 : scale25V 1 (mul25V coeH2V coeH2V) = scale25V 2496 coeH2V := rfl
private theorem coe_sos_2 : scale25V 624 coeH2V = scale25V 1 (mul25V coeT2_0V coeT2_0V) := rfl
private theorem coe_psd_2 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf25 (v2fn coeH2V)) x := psd_of_sq1 coeH2V coeT2_0V 624 1 (by omega) (by omega) coe_sos_2 x
private theorem coe_mp_3 : scale25V 1 (mul25V coeH3V coeH3V) = scale25V 2304 coeH3V := rfl
private theorem coe_sos_3 : scale25V 9 coeH3V = scale25V 1 (mul25V coeT3_0V coeT3_0V) := rfl
private theorem coe_psd_3 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf25 (v2fn coeH3V)) x := psd_of_sq1 coeH3V coeT3_0V 9 1 (by omega) (by omega) coe_sos_3 x
private theorem coe_mp_5 : scale25V 1 (mul25V coeH5V coeH5V) = scale25V 1440 coeH5V := rfl
private theorem coe_sos_5 : scale25V 9 coeH5V = scale25V 10 (mul25V coeT5_0V coeT5_0V) := rfl
private theorem coe_psd_5 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf25 (v2fn coeH5V)) x := psd_of_sq1 coeH5V coeT5_0V 9 10 (by omega) (by omega) coe_sos_5 x
private theorem coe_mp_7 : scale25V 1 (mul25V coeH7V coeH7V) = scale25V 1152 coeH7V := rfl
private theorem coe_sos_7 : scale25V 2 coeH7V = scale25V 1 (mul25V coeT7_0V coeT7_0V) := rfl
private theorem coe_psd_7 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf25 (v2fn coeH7V)) x := psd_of_sq1 coeH7V coeT7_0V 2 1 (by omega) (by omega) coe_sos_7 x
private theorem coe_mp_8 : scale25V 1 (mul25V coeH8V coeH8V) = scale25V 288 coeH8V := rfl
private theorem coe_sos_8 : scale25V 9 coeH8V = scale25V 2 (mul25V coeT8_0V coeT8_0V) := rfl
private theorem coe_psd_8 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf25 (v2fn coeH8V)) x := psd_of_sq1 coeH8V coeT8_0V 9 2 (by omega) (by omega) coe_sos_8 x
private theorem coe_mp_9 : add25V (scale25V 1 (mul25V coeH9V coeH9V)) (scale25V 1216 eIdem9V) = scale25V 2304 coeH9V := rfl
private theorem coe_sos_9 : scale25V 256 coeH9V = add25V (scale25V 1 (mul25V coeT9_0V coeT9_0V)) (scale25V 19 (mul25V coeT9_1V coeT9_1V)) := rfl
private theorem coe_psd_9 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf25 (v2fn coeH9V)) x := psd_of_sq2 coeH9V coeT9_0V coeT9_1V 256 1 19 (by omega) (by omega) (by omega) coe_sos_9 x
private theorem coe_mp_10 : scale25V 1 (mul25V coeH10V coeH10V) = scale25V 1728 coeH10V := rfl
private theorem coe_sos_10 : scale25V 192 coeH10V = scale25V 1 (mul25V coeT10_0V coeT10_0V) := rfl
private theorem coe_psd_10 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf25 (v2fn coeH10V)) x := psd_of_sq1 coeH10V coeT10_0V 192 1 (by omega) (by omega) coe_sos_10 x
private theorem coe_mp_11 : add25V (scale25V 1 (mul25V (mul25V coeH11V coeH11V) coeH11V)) (scale25V 3649536 coeH11V) = scale25V 4032 (mul25V coeH11V coeH11V) := rfl
private theorem coe_sos_11 : scale25V 693 coeH11V = add25V (scale25V 44 (mul25V coeT11_0V coeT11_0V)) (scale25V 1 (mul25V coeT11_1V coeT11_1V)) := rfl
private theorem coe_psd_11 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf25 (v2fn coeH11V)) x := psd_of_sq2 coeH11V coeT11_0V coeT11_1V 693 44 1 (by omega) (by omega) (by omega) coe_sos_11 x
theorem coe_universal_psd (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf25 (v2fn coercV)) x := by
  apply int_nonneg_of_pos_mul (c := (48 : Int)) (by omega)
  rw [← quadForm120_scale 48 (matOf25 (v2fn coercV)) x]
  have heq : ∀ r c : Fin 120, 48 * matOf25 (v2fn coercV) r c = matOf25 (v2fn coeH0V) r c + matOf25 (v2fn coeH1V) r c + matOf25 (v2fn coeH2V) r c + matOf25 (v2fn coeH3V) r c + matOf25 (v2fn coeH4V) r c + matOf25 (v2fn coeH5V) r c + matOf25 (v2fn coeH6V) r c + matOf25 (v2fn coeH7V) r c + matOf25 (v2fn coeH8V) r c + matOf25 (v2fn coeH9V) r c + matOf25 (v2fn coeH10V) r c + matOf25 (v2fn coeH11V) r c := by
    intro r c; unfold matOf25; rw [← Int.mul_assoc, Int.mul_comm (48 : Int) (signedSgnInt r.val c.val), Int.mul_assoc, ← v2fn_scale25V, ← coe_sum_eq]
    simp only [v2fn_add25V, Int.mul_add]
  rw [quadForm120_ext heq x]; repeat rw [quadForm120_add]
  have h0 := coe_psd_0 x
  have h1 := coe_psd_1 x
  have h2 := coe_psd_2 x
  have h3 := coe_psd_3 x
  have h4 : quadForm120 (matOf25 (v2fn coeH4V)) x = 0 := by
    have hz : ∀ r c : Fin 120, matOf25 (v2fn coeH4V) r c = 0 := by intro r c; unfold matOf25; rw [show coeH4V = zero25V from rfl, v2fn_zero25V, Int.mul_zero]
    rw [quadForm120_ext hz x, quadForm120_zero]
  have h5 := coe_psd_5 x
  have h6 : quadForm120 (matOf25 (v2fn coeH6V)) x = 0 := by
    have hz : ∀ r c : Fin 120, matOf25 (v2fn coeH6V) r c = 0 := by intro r c; unfold matOf25; rw [show coeH6V = zero25V from rfl, v2fn_zero25V, Int.mul_zero]
    rw [quadForm120_ext hz x, quadForm120_zero]
  have h7 := coe_psd_7 x
  have h8 := coe_psd_8 x
  have h9 := coe_psd_9 x
  have h10 := coe_psd_10 x
  have h11 := coe_psd_11 x
  omega
def qCoeV : Vec25 := ⟨4746104430, -1379948910, -129467520, -418211090, -594366930, -247171950, -588892080, 168122640, 56636720, 169931440, 15475658646, 19460798, -4642799882, 3896728206, -863821420, -1524281752, 3709982192, 4615555539, 2235299199, -1720610213, -519852193, 607363435, 286245183, -1026109945, 914431203⟩
def pKerCoeV : Vec25 := ⟨5046, 3066, -312, -154, 1494, 1626, 1836, -276, -68, -244, 5817, -59, 1151, -981, 253, 397, -1475, -432, -894, 614, -68, -244, 2694, 790, -276⟩
def rCoeV : Vec25 := ⟨212881949280, -41984822880, 4272428160, 2108826720, -20458357920, -22265923680, -25141596480, 3779455680, 931170240, 3341257920, 202324122000, 807927120, -15761425680, 13433500080, -3464501040, -5436390960, 20198178000, 5915669760, 12242149920, -8407919520, 931170240, 3341257920, -36890773920, -10818007200, 3779455680⟩

private theorem coe_mp_sum : add25V rCoeV (scale25V 13693680 pKerCoeV) = scale25V 281980258560 id25V := rfl
private theorem coe_mp_qg : mul25V qCoeV coercV = rCoeV := rfl
private theorem coe_mp_gq : mul25V coercV qCoeV = rCoeV := rfl
private theorem coe_ker_ann : mul25V coercV pKerCoeV = zero25V := rfl
private theorem coe_ker_ann' : mul25V pKerCoeV coercV = zero25V := rfl
private theorem coe_ker_idem : mul25V pKerCoeV pKerCoeV = scale25V 20592 pKerCoeV := rfl
theorem thm07_coercivity_universal_psd_and_all_12_blocks :
    (∀ x : Fin 120 → Int, 0 ≤ quadForm120 (matOf25 (v2fn coercV)) x) ∧
    (∀ r c : Fin 120, matMul120 (matOf25 (v2fn coercV)) (matOf25 (v2fn pKerCoeV)) r c = 0) ∧
    (∀ r c : Fin 120, matMul120 (matOf25 (v2fn pKerCoeV)) (matOf25 (v2fn pKerCoeV)) r c = 20592 * matOf25 (v2fn pKerCoeV) r c) ∧
    (24 * pKerCoeV.f0 + 96 * pKerCoeV.f10 = 33 * 20592) ∧
    (∀ z : Fin 120 → Int, (∀ r : Fin 120, sumFin120 (fun c => matOf25 (v2fn coercV) r c * z c) = 0) →
      ∀ r : Fin 120, 20592 * z r = sumFin120 (fun c => matOf25 (v2fn pKerCoeV) r c * z c)) ∧
    ((mul25V coercV eIdem0V = scale25V 12 coeH0V) ∧ (mul25V coercV eIdem1V = scale25V 12 coeH1V) ∧ (mul25V coercV eIdem2V = scale25V 12 coeH2V) ∧ (mul25V coercV eIdem3V = scale25V 12 coeH3V) ∧ (mul25V coercV eIdem4V = scale25V 12 coeH4V) ∧ (mul25V coercV eIdem5V = scale25V 12 coeH5V) ∧ (mul25V coercV eIdem6V = scale25V 12 coeH6V) ∧ (mul25V coercV eIdem7V = scale25V 12 coeH7V) ∧ (mul25V coercV eIdem8V = scale25V 12 coeH8V) ∧ (mul25V coercV eIdem9V = scale25V 12 coeH9V) ∧ (mul25V coercV eIdem10V = scale25V 12 coeH10V) ∧ (mul25V coercV eIdem11V = scale25V 12 coeH11V)) ∧
    ((scale25V 1 (mul25V coeH0V coeH0V) = scale25V 16128 coeH0V) ∧ (scale25V 1 (mul25V coeH1V coeH1V) = scale25V 2496 coeH1V) ∧ (scale25V 1 (mul25V coeH2V coeH2V) = scale25V 2496 coeH2V) ∧ (scale25V 1 (mul25V coeH3V coeH3V) = scale25V 2304 coeH3V) ∧ (scale25V 1 (mul25V coeH5V coeH5V) = scale25V 1440 coeH5V) ∧ (scale25V 1 (mul25V coeH7V coeH7V) = scale25V 1152 coeH7V) ∧ (scale25V 1 (mul25V coeH8V coeH8V) = scale25V 288 coeH8V) ∧ (add25V (scale25V 1 (mul25V coeH9V coeH9V)) (scale25V 1216 eIdem9V) = scale25V 2304 coeH9V) ∧ (scale25V 1 (mul25V coeH10V coeH10V) = scale25V 1728 coeH10V) ∧ (add25V (scale25V 1 (mul25V (mul25V coeH11V coeH11V) coeH11V)) (scale25V 3649536 coeH11V) = scale25V 4032 (mul25V coeH11V coeH11V))) := by
  refine ⟨coe_universal_psd, ?_, ?_, rfl, ?_, ⟨coe_proj_0_a, coe_proj_1_a, coe_proj_2_a, coe_proj_3_a, coe_proj_4_a, coe_proj_5_a, coe_proj_6_a, coe_proj_7_a, coe_proj_8_a, coe_proj_9_a, coe_proj_10_a, coe_proj_11_a⟩, ⟨coe_mp_0, coe_mp_1, coe_mp_2, coe_mp_3, coe_mp_5, coe_mp_7, coe_mp_8, coe_mp_9, coe_mp_10, coe_mp_11⟩⟩
  · intro r c; have h := thm02_signed_wf4_commutant_full_120x120_bridge coercV pKerCoeV zero25V 0 coe_ker_ann coe_ker_ann' r c; simpa using h
  · intro r c; exact thm02_signed_wf4_commutant_full_120x120_bridge pKerCoeV pKerCoeV pKerCoeV 20592 coe_ker_idem coe_ker_idem r c
  · intro z hz r
    have hproj := ker_eq_im_of_subspace_pseudoinv coercV qCoeV pKerCoeV rCoeV id25V 281980258560 20592 13693680 (by omega) rfl coe_mp_sum coe_mp_qg coe_mp_gq z hz r
    have hid : sumFin120 (fun c => matOf25 (v2fn id25V) r c * z c) = z r := by
      rw [sumFin120_ext (fun c => by rw [matOf25_id25V]), sumFin120_delta]
    rw [hid] at hproj; exact hproj

-- THEOREM 8: Universal D_4 Spherical 2-Design & 4-Design Identities + Continuous 16-Corner 24-Cell Bound
private theorem affine_nonneg {a b l u x : Int} (hlx : l ≤ x) (hxu : x ≤ u)
    (hl : 0 ≤ a * l + b) (hu : 0 ≤ a * u + b) : 0 ≤ (u - l) * (a * x + b) := by
  have hid : (u - l) * (a * x + b) = (u - x) * (a * l + b) + (x - l) * (a * u + b) := by
    simp only [Int.sub_mul, Int.mul_add]
    have t1 : u * (a * x) = a * (u * x) := by rw [← Int.mul_assoc, Int.mul_comm u a, Int.mul_assoc]
    have t2 : l * (a * x) = a * (l * x) := by rw [← Int.mul_assoc, Int.mul_comm l a, Int.mul_assoc]
    have t3 : u * (a * l) = a * (u * l) := by rw [← Int.mul_assoc, Int.mul_comm u a, Int.mul_assoc]
    have t4 : x * (a * l) = a * (l * x) := by rw [← Int.mul_assoc, Int.mul_comm x a, Int.mul_assoc, Int.mul_comm x l]
    have t5 : x * (a * u) = a * (u * x) := by rw [← Int.mul_assoc, Int.mul_comm x a, Int.mul_assoc, Int.mul_comm x u]
    have t6 : l * (a * u) = a * (u * l) := by rw [← Int.mul_assoc, Int.mul_comm l a, Int.mul_assoc, Int.mul_comm l u]
    rw [t1, t2, t3, t4, t5, t6]; omega
  rw [hid]; have h1 := Int.mul_nonneg (show 0 ≤ u - x by omega) hl; have h2 := Int.mul_nonneg (show 0 ≤ x - l by omega) hu; omega
def f24Cell (s x0 x1 x2 x3 : Int) : Int := 3 * (s * s) - (x0 * x1 + x0 * x2 + x0 * x3 + x1 * x2 + x1 * x3 + x2 * x3)
private theorem f24_pos_of_corners {s x0 x1 x2 x3 : Int} (hs : 0 < s)
    (h0l : -s ≤ x0) (h0u : x0 ≤ 0) (h1l : -s ≤ x1) (h1u : x1 ≤ s)
    (h2l : -s ≤ x2) (h2u : x2 ≤ s) (h3l : 0 ≤ x3) (h3u : x3 ≤ s) : 0 ≤ f24Cell s x0 x1 x2 x3 := by
  have hstep3 : ∀ y0 y1 y2 : Int, (∀ y3 : Int, y3 = 0 ∨ y3 = s → 0 ≤ f24Cell s y0 y1 y2 y3) → 0 ≤ f24Cell s y0 y1 y2 x3 := by
    intro y0 y1 y2 hc; apply int_nonneg_of_pos_mul (c := s - 0) (by omega)
    have hlin : ∀ z, f24Cell s y0 y1 y2 z = (-(y0 + y1 + y2)) * z + (3 * (s * s) - (y0 * y1 + y0 * y2 + y1 * y2)) := by
      intro z; unfold f24Cell; simp only [Int.neg_mul, Int.add_mul]; omega
    rw [hlin x3]; exact affine_nonneg h3l h3u (by rw [← hlin 0]; exact hc 0 (Or.inl rfl)) (by rw [← hlin s]; exact hc s (Or.inr rfl))
  have hstep2 : ∀ y0 y1 y3 : Int, (∀ y2 : Int, y2 = -s ∨ y2 = s → 0 ≤ f24Cell s y0 y1 y2 y3) → 0 ≤ f24Cell s y0 y1 x2 y3 := by
    intro y0 y1 y3 hc; apply int_nonneg_of_pos_mul (c := s - (-s)) (by omega)
    have hlin : ∀ z, f24Cell s y0 y1 z y3 = (-(y0 + y1 + y3)) * z + (3 * (s * s) - (y0 * y1 + y0 * y3 + y1 * y3)) := by
      intro z; unfold f24Cell; simp only [Int.neg_mul, Int.add_mul, Int.mul_comm y0 z, Int.mul_comm y1 z, Int.mul_comm y3 z]; omega
    rw [hlin x2]; exact affine_nonneg h2l h2u (by rw [← hlin (-s)]; exact hc (-s) (Or.inl rfl)) (by rw [← hlin s]; exact hc s (Or.inr rfl))
  have hstep1 : ∀ y0 y2 y3 : Int, (∀ y1 : Int, y1 = -s ∨ y1 = s → 0 ≤ f24Cell s y0 y1 y2 y3) → 0 ≤ f24Cell s y0 x1 y2 y3 := by
    intro y0 y2 y3 hc; apply int_nonneg_of_pos_mul (c := s - (-s)) (by omega)
    have hlin : ∀ z, f24Cell s y0 z y2 y3 = (-(y0 + y2 + y3)) * z + (3 * (s * s) - (y0 * y2 + y0 * y3 + y2 * y3)) := by
      intro z; unfold f24Cell; simp only [Int.neg_mul, Int.add_mul, Int.mul_comm y0 z, Int.mul_comm y2 z, Int.mul_comm y3 z]; omega
    rw [hlin x1]; exact affine_nonneg h1l h1u (by rw [← hlin (-s)]; exact hc (-s) (Or.inl rfl)) (by rw [← hlin s]; exact hc s (Or.inr rfl))
  have hstep0 : ∀ y1 y2 y3 : Int, (∀ y0 : Int, y0 = -s ∨ y0 = 0 → 0 ≤ f24Cell s y0 y1 y2 y3) → 0 ≤ f24Cell s x0 y1 y2 y3 := by
    intro y1 y2 y3 hc; apply int_nonneg_of_pos_mul (c := 0 - (-s)) (by omega)
    have hlin : ∀ z, f24Cell s z y1 y2 y3 = (-(y1 + y2 + y3)) * z + (3 * (s * s) - (y1 * y2 + y1 * y3 + y2 * y3)) := by
      intro z; unfold f24Cell; simp only [Int.neg_mul, Int.add_mul, Int.mul_comm z y1, Int.mul_comm z y2, Int.mul_comm z y3]; omega
    rw [hlin x0]; exact affine_nonneg h0l h0u (by rw [← hlin (-s)]; exact hc (-s) (Or.inl rfl)) (by rw [← hlin 0]; exact hc 0 (Or.inr rfl))
  apply hstep3; intro y3 hy3; apply hstep2; intro y2 hy2; apply hstep1; intro y1 hy1; apply hstep0; intro y0 hy0
  have hss : 0 ≤ s * s := int_mul_self_nonneg s
  rcases hy0 with rfl | rfl <;> rcases hy1 with rfl | rfl <;> rcases hy2 with rfl | rfl <;> rcases hy3 with rfl | rfl <;>
    (unfold f24Cell; simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.zero_mul, Int.mul_zero]; omega)

theorem thm08_d4_spherical_4design_and_24cell_bound :
    (∀ p0 p1 p2 p3 : Int,
      (List.range 12).foldl (fun acc j => let d := vDot (p0, p1, p2, p3) (posRoot j); acc + d * d) 0 =
      6 * (p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3)) ∧
    (∀ p0 p1 p2 p3 : Int,
      (List.range 12).foldl (fun acc j => let d := vDot (p0, p1, p2, p3) (posRoot j); acc + d * d * d * d) 0 =
      6 * (p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3) * (p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3)) ∧
    (∀ s x0 x1 x2 x3 : Int, 0 ≤ s → -s ≤ x0 → x0 ≤ 0 → -s ≤ x1 → x1 ≤ s → -s ≤ x2 → x2 ≤ s → 0 ≤ x3 → x3 ≤ s →
      12 * s * s ≤ 24 * s * s - 4 * (x0 * x1 + x0 * x2 + x0 * x3 + x1 * x2 + x1 * x3 + x2 * x3)) ∧
    (21 * 196 < 4 * (6 * 196 - 121)) := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro p0 p1 p2 p3
    simp only [List.range, List.range.loop, List.foldl_cons, List.foldl_nil, posRoot, vDot, cond]
    simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one, Int.mul_neg, Int.add_mul, Int.mul_add, Int.neg_mul]
    have c01 : p1 * p0 = p0 * p1 := Int.mul_comm _ _
    have c02 : p2 * p0 = p0 * p2 := Int.mul_comm _ _
    have c03 : p3 * p0 = p0 * p3 := Int.mul_comm _ _
    have c12 : p2 * p1 = p1 * p2 := Int.mul_comm _ _
    have c13 : p3 * p1 = p1 * p3 := Int.mul_comm _ _
    have c23 : p3 * p2 = p2 * p3 := Int.mul_comm _ _
    rw [c01, c02, c03, c12, c13, c23]; omega
  · intro p0 p1 p2 p3
    have hpair : ∀ a b : Int, (a + b) * (a + b) * (a + b) * (a + b) + (a - b) * (a - b) * (a - b) * (a - b) = 2 * (a * a * a * a) + 12 * ((a * a) * (b * b)) + 2 * (b * b * b * b) := by
      intro a b
      have h1 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by simp only [Int.add_mul, Int.mul_add, Int.mul_comm b a]; omega
      have h2 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm b a]; omega
      have h3 : (a + b) * (a + b) * (a + b) * (a + b) = ((a + b) * (a + b)) * ((a + b) * (a + b)) := Int.mul_assoc _ _ _
      have h4 : (a - b) * (a - b) * (a - b) * (a - b) = ((a - b) * (a - b)) * ((a - b) * (a - b)) := Int.mul_assoc _ _ _
      rw [h3, h4, h1, h2]
      have hsq : ∀ u v : Int, (u + v) * (u + v) + (u - v) * (u - v) = 2 * (u * u) + 2 * (v * v) := by
        intro u v; simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_comm v u]; omega
      have r1 : a * a + 2 * (a * b) + b * b = (a * a + b * b) + 2 * (a * b) := by omega
      have r2 : a * a - 2 * (a * b) + b * b = (a * a + b * b) - 2 * (a * b) := by omega
      rw [r1, r2, hsq (a * a + b * b) (2 * (a * b))]
      have s1 : (a * a + b * b) * (a * a + b * b) = a * a * a * a + 2 * ((a * a) * (b * b)) + b * b * b * b := by
        simp only [Int.add_mul, Int.mul_add, Int.mul_comm (b * b) (a * a), Int.mul_assoc]; omega
      have s2 : 2 * (a * b) * (2 * (a * b)) = 4 * ((a * a) * (b * b)) := by
        have q1 : (a * b) * (a * b) = (a * a) * (b * b) := by rw [Int.mul_assoc a b (a * b), ← Int.mul_assoc b a b, Int.mul_comm b a, Int.mul_assoc a b b, ← Int.mul_assoc a a]
        rw [Int.mul_assoc 2 (a * b), ← Int.mul_assoc (a * b) 2, Int.mul_comm (a * b) 2, Int.mul_assoc 2 (a * b), q1, ← Int.mul_assoc 2 2]; rfl
      rw [s1, s2]; omega
    simp only [List.range, List.range.loop, List.foldl_cons, List.foldl_nil, posRoot, vDot, cond]
    simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one, Int.mul_neg]
    change (p0 + p1) * (p0 + p1) * (p0 + p1) * (p0 + p1) + (p0 + -p1) * (p0 + -p1) * (p0 + -p1) * (p0 + -p1) +
           (p2 + p3) * (p2 + p3) * (p2 + p3) * (p2 + p3) + (p2 + -p3) * (p2 + -p3) * (p2 + -p3) * (p2 + -p3) +
           (p0 + p2) * (p0 + p2) * (p0 + p2) * (p0 + p2) + (p0 + -p2) * (p0 + -p2) * (p0 + -p2) * (p0 + -p2) +
           (p1 + p3) * (p1 + p3) * (p1 + p3) * (p1 + p3) + (p1 + -p3) * (p1 + -p3) * (p1 + -p3) * (p1 + -p3) +
           (p0 + p3) * (p0 + p3) * (p0 + p3) * (p0 + p3) + (p0 + -p3) * (p0 + -p3) * (p0 + -p3) * (p0 + -p3) +
           (p1 + p2) * (p1 + p2) * (p1 + p2) * (p1 + p2) + (p1 + -p2) * (p1 + -p2) * (p1 + -p2) * (p1 + -p2) = _
    have hsub : ∀ a b : Int, a + -b = a - b := fun _ _ => rfl
    simp only [hsub]
    have e01 := hpair p0 p1; have e23 := hpair p2 p3; have e02 := hpair p0 p2
    have e13 := hpair p1 p3; have e03 := hpair p0 p3; have e12 := hpair p1 p2
    have hrhs : (p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3) * (p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3) =
        (p0 * p0 * p0 * p0 + p1 * p1 * p1 * p1 + p2 * p2 * p2 * p2 + p3 * p3 * p3 * p3) +
        2 * ((p0 * p0) * (p1 * p1) + (p0 * p0) * (p2 * p2) + (p0 * p0) * (p3 * p3) + (p1 * p1) * (p2 * p2) + (p1 * p1) * (p3 * p3) + (p2 * p2) * (p3 * p3)) := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
      have k1 : p1 * (p1 * (p0 * p0)) = p0 * (p0 * (p1 * p1)) := by rw [← Int.mul_assoc p1 p1, Int.mul_comm (p1 * p1) (p0 * p0), Int.mul_assoc]
      have k2 : p2 * (p2 * (p0 * p0)) = p0 * (p0 * (p2 * p2)) := by rw [← Int.mul_assoc p2 p2, Int.mul_comm (p2 * p2) (p0 * p0), Int.mul_assoc]
      have k3 : p3 * (p3 * (p0 * p0)) = p0 * (p0 * (p3 * p3)) := by rw [← Int.mul_assoc p3 p3, Int.mul_comm (p3 * p3) (p0 * p0), Int.mul_assoc]
      have k4 : p2 * (p2 * (p1 * p1)) = p1 * (p1 * (p2 * p2)) := by rw [← Int.mul_assoc p2 p2, Int.mul_comm (p2 * p2) (p1 * p1), Int.mul_assoc]
      have k5 : p3 * (p3 * (p1 * p1)) = p1 * (p1 * (p3 * p3)) := by rw [← Int.mul_assoc p3 p3, Int.mul_comm (p3 * p3) (p1 * p1), Int.mul_assoc]
      have k6 : p3 * (p3 * (p2 * p2)) = p2 * (p2 * (p3 * p3)) := by rw [← Int.mul_assoc p3 p3, Int.mul_comm (p3 * p3) (p2 * p2), Int.mul_assoc]
      rw [k1, k2, k3, k4, k5, k6]; omega
    rw [Int.mul_assoc 6, hrhs]; omega
  · intro s x0 x1 x2 x3 hs h0l h0u h1l h1u h2l h2u h3l h3u
    by_cases hs0 : s = 0
    · subst hs0
      have hx0 : x0 = 0 := by omega
      have hx1 : x1 = 0 := by omega
      have hx2 : x2 = 0 := by omega
      have hx3 : x3 = 0 := by omega
      subst hx0 hx1 hx2 hx3; decide
    · have hf := f24_pos_of_corners (by omega) h0l h0u h1l h1u h2l h2u h3l h3u
      unfold f24Cell at hf; rw [Int.mul_assoc 12 s s, Int.mul_assoc 24 s s]; omega

-- THEOREM 9: Exact Full 12-Row Integer BZ Trace Moments k=1..6 (H_alt up to 31,121,411,328; H_ord up to 12,250,559,232)
def mergePolyFuel : Nat → List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | 0, a, _ => a
  | _ + 1, [], b => b
  | _ + 1, a, [] => a
  | f + 1, (k1, v1) :: t1, (k2, v2) :: t2 =>
    if Nat.beq k1 k2 then strictInt (v1 + v2) (fun nv => if nv == 0 then mergePolyFuel f t1 t2 else (k1, nv) :: mergePolyFuel f t1 t2)
    else if Nat.blt k1 k2 then (k1, v1) :: mergePolyFuel f t1 ((k2, v2) :: t2)
    else (k2, v2) :: mergePolyFuel f ((k1, v1) :: t1) t2
def mergePoly (a b : List (Nat × Int)) : List (Nat × Int) := mergePolyFuel (a.length + b.length + 1) a b
def mulAddLaurPoly (a b acc0 : List (Nat × Int)) : List (Nat × Int) :=
  b.foldl (fun acc (k2, v2) => mergePoly acc (a.map (fun (k1, v1) => strictNat (k1 + k2 - 41760) (fun nk => strictInt (v1 * v2) (fun nv => (nk, nv)))))) acc0
def dotSortedFuel : Nat → List (Nat × Int) → List (Nat × Int) → Int
  | 0, _, _ => 0
  | _ + 1, [], _ => 0
  | _ + 1, _, [] => 0
  | f + 1, (k1, v1) :: t1, (k2, v2) :: t2 =>
    if Nat.beq k1 k2 then strictInt (v1 * v2) (fun p => p + dotSortedFuel f t1 t2)
    else if Nat.blt k1 k2 then dotSortedFuel f t1 ((k2, v2) :: t2)
    else dotSortedFuel f ((k1, v1) :: t1) t2
def dotSorted (a b : List (Nat × Int)) : Int := dotSortedFuel (a.length + b.length + 1) a b
def coeff0 (p : List (Nat × Int)) : Int := p.foldl (fun acc (k, v) => if Nat.beq k 41760 then strictInt (acc + v) id else acc) 0
def sumSqCoeff (p : List (Nat × Int)) : Int := p.foldl (fun acc (_, v) => strictInt (acc + v * v) id) 0
def revShiftList (p : List (Nat × Int)) : List (Nat × Int) :=
  p.foldl (fun acc (k, v) => addTerm (83520 - k) v acc) []
def isHermitian12 (M : List (List (List (Nat × Int)))) : Bool :=
  allNat 12 (fun i => allNat 12 (fun j => revShiftList (matGet M i j) == matGet M j i))
def traceBZ (M : List (List (List (Nat × Int)))) : Int := (List.range 12).foldl (fun acc i => acc + coeff0 (matGet M i i)) 0
def rowMulLaur (row : List (List (Nat × Int))) (M : List (List (List (Nat × Int)))) : List (List (Nat × Int)) :=
  (List.range 12).map (fun j => (List.range 12).foldl (fun acc k => mulAddLaurPoly (row[k]?.getD []) (matGet M k j) acc) [])
def traceMomentsRow6 (M : List (List (List (Nat × Int)))) (i : Nat) : Int × Int × Int × Int × Int :=
  let r1 := M[i]?.getD []
  let r2 := rowMulLaur r1 M
  let r3 := rowMulLaur r2 M
  (List.range 12).foldl (fun (s2, s3, s4, s5, s6) j =>
    let p1 := r1[j]?.getD []; let p2 := r2[j]?.getD []; let p3 := r3[j]?.getD []
    (s2 + sumSqCoeff p1, s3 + dotSorted p2 p1, s4 + sumSqCoeff p2, s5 + dotSorted p3 p2, s6 + sumSqCoeff p3)) (0, 0, 0, 0, 0)
def add5 (a b : Int × Int × Int × Int × Int) : Int × Int × Int × Int × Int :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)
def traceMoments2to6 (M : List (List (List (Nat × Int)))) : Int × Int × Int × Int × Int :=
  (List.range 12).foldl (fun acc i => add5 acc (traceMomentsRow6 M i)) (0, 0, 0, 0, 0)
private theorem trAltRow6_0 : traceMomentsRow6 hAltLit 0 = (768, 28512, 1182480, 53481024, 2593450944) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hAltLit 0 == (768, 28512, 1182480, 53481024, 2593450944)) = true)
private theorem trAltRow6_1 : traceMomentsRow6 hAltLit 1 = (768, 28512, 1182480, 53481024, 2593450944) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hAltLit 1 == (768, 28512, 1182480, 53481024, 2593450944)) = true)
private theorem trAltRow6_2 : traceMomentsRow6 hAltLit 2 = (768, 28512, 1182480, 53481024, 2593450944) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hAltLit 2 == (768, 28512, 1182480, 53481024, 2593450944)) = true)
private theorem trAltRow6_3 : traceMomentsRow6 hAltLit 3 = (768, 28512, 1182480, 53481024, 2593450944) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hAltLit 3 == (768, 28512, 1182480, 53481024, 2593450944)) = true)
private theorem trAltRow6_4 : traceMomentsRow6 hAltLit 4 = (768, 28512, 1182480, 53481024, 2593450944) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hAltLit 4 == (768, 28512, 1182480, 53481024, 2593450944)) = true)
private theorem trAltRow6_5 : traceMomentsRow6 hAltLit 5 = (768, 28512, 1182480, 53481024, 2593450944) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hAltLit 5 == (768, 28512, 1182480, 53481024, 2593450944)) = true)
private theorem trAltRow6_6 : traceMomentsRow6 hAltLit 6 = (768, 28512, 1182480, 53481024, 2593450944) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hAltLit 6 == (768, 28512, 1182480, 53481024, 2593450944)) = true)
private theorem trAltRow6_7 : traceMomentsRow6 hAltLit 7 = (768, 28512, 1182480, 53481024, 2593450944) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hAltLit 7 == (768, 28512, 1182480, 53481024, 2593450944)) = true)
private theorem trAltRow6_8 : traceMomentsRow6 hAltLit 8 = (768, 28512, 1182480, 53481024, 2593450944) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hAltLit 8 == (768, 28512, 1182480, 53481024, 2593450944)) = true)
private theorem trAltRow6_9 : traceMomentsRow6 hAltLit 9 = (768, 28512, 1182480, 53481024, 2593450944) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hAltLit 9 == (768, 28512, 1182480, 53481024, 2593450944)) = true)
private theorem trAltRow6_10 : traceMomentsRow6 hAltLit 10 = (768, 28512, 1182480, 53481024, 2593450944) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hAltLit 10 == (768, 28512, 1182480, 53481024, 2593450944)) = true)
private theorem trAltRow6_11 : traceMomentsRow6 hAltLit 11 = (768, 28512, 1182480, 53481024, 2593450944) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hAltLit 11 == (768, 28512, 1182480, 53481024, 2593450944)) = true)
private theorem trOrdRow6_0 : traceMomentsRow6 hOrdLit 0 = (720, 23328, 794448, 28063584, 1020879936) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hOrdLit 0 == (720, 23328, 794448, 28063584, 1020879936)) = true)
private theorem trOrdRow6_1 : traceMomentsRow6 hOrdLit 1 = (720, 23328, 794448, 28063584, 1020879936) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hOrdLit 1 == (720, 23328, 794448, 28063584, 1020879936)) = true)
private theorem trOrdRow6_2 : traceMomentsRow6 hOrdLit 2 = (720, 23328, 794448, 28063584, 1020879936) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hOrdLit 2 == (720, 23328, 794448, 28063584, 1020879936)) = true)
private theorem trOrdRow6_3 : traceMomentsRow6 hOrdLit 3 = (720, 23328, 794448, 28063584, 1020879936) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hOrdLit 3 == (720, 23328, 794448, 28063584, 1020879936)) = true)
private theorem trOrdRow6_4 : traceMomentsRow6 hOrdLit 4 = (720, 23328, 794448, 28063584, 1020879936) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hOrdLit 4 == (720, 23328, 794448, 28063584, 1020879936)) = true)
private theorem trOrdRow6_5 : traceMomentsRow6 hOrdLit 5 = (720, 23328, 794448, 28063584, 1020879936) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hOrdLit 5 == (720, 23328, 794448, 28063584, 1020879936)) = true)
private theorem trOrdRow6_6 : traceMomentsRow6 hOrdLit 6 = (720, 23328, 794448, 28063584, 1020879936) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hOrdLit 6 == (720, 23328, 794448, 28063584, 1020879936)) = true)
private theorem trOrdRow6_7 : traceMomentsRow6 hOrdLit 7 = (720, 23328, 794448, 28063584, 1020879936) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hOrdLit 7 == (720, 23328, 794448, 28063584, 1020879936)) = true)
private theorem trOrdRow6_8 : traceMomentsRow6 hOrdLit 8 = (720, 23328, 794448, 28063584, 1020879936) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hOrdLit 8 == (720, 23328, 794448, 28063584, 1020879936)) = true)
private theorem trOrdRow6_9 : traceMomentsRow6 hOrdLit 9 = (720, 23328, 794448, 28063584, 1020879936) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hOrdLit 9 == (720, 23328, 794448, 28063584, 1020879936)) = true)
private theorem trOrdRow6_10 : traceMomentsRow6 hOrdLit 10 = (720, 23328, 794448, 28063584, 1020879936) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hOrdLit 10 == (720, 23328, 794448, 28063584, 1020879936)) = true)
private theorem trOrdRow6_11 : traceMomentsRow6 hOrdLit 11 = (720, 23328, 794448, 28063584, 1020879936) := beq_iff_eq.mp (rfl : (traceMomentsRow6 hOrdLit 11 == (720, 23328, 794448, 28063584, 1020879936)) = true)
theorem thm09_bz_trace_moments_k1_to_k6 :
    isHermitian12 hAltLit = true ∧ isHermitian12 hOrdLit = true ∧
    traceBZ hAltLit = 288 ∧ traceBZ hOrdLit = 288 ∧
    traceMoments2to6 hAltLit = (9216, 342144, 14189760, 641772288, 31121411328) ∧
    traceMoments2to6 hOrdLit = (8640, 279936, 9533376, 336763008, 12250559232) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · unfold traceMoments2to6; simp only [List.range, List.range.loop, List.foldl_cons, List.foldl_nil, trAltRow6_0, trAltRow6_1, trAltRow6_2, trAltRow6_3, trAltRow6_4, trAltRow6_5, trAltRow6_6, trAltRow6_7, trAltRow6_8, trAltRow6_9, trAltRow6_10, trAltRow6_11]; rfl
  · unfold traceMoments2to6; simp only [List.range, List.range.loop, List.foldl_cons, List.foldl_nil, trOrdRow6_0, trOrdRow6_1, trOrdRow6_2, trOrdRow6_3, trOrdRow6_4, trOrdRow6_5, trOrdRow6_6, trOrdRow6_7, trOrdRow6_8, trOrdRow6_9, trOrdRow6_10, trOrdRow6_11]; rfl

-- THEOREM 10: Zero-Quadrature Degree-6 Hermite-Rolle + Bernstein P_lo<=0 + Arctanh Proof (delta_CW < -17/1000 < 0)
abbrev QRat := Int × Int
def qNorm (n d : Int) : QRat :=
  if n == 0 then (0, 1) else
  let g := Int.ofNat (Nat.gcd n.natAbs d.natAbs)
  if d < 0 then (-n / g, -d / g) else (n / g, d / g)
def qAdd (a b : QRat) : QRat := qNorm (a.1 * b.2 + b.1 * a.2) (a.2 * b.2)
def qSub (a b : QRat) : QRat := qNorm (a.1 * b.2 - b.1 * a.2) (a.2 * b.2)
def qMul (a b : QRat) : QRat := qNorm (a.1 * b.1) (a.2 * b.2)
def qLe (a b : QRat) : Bool := a.1 * b.2 ≤ b.1 * a.2
def qLt (a b : QRat) : Bool := a.1 * b.2 < b.1 * a.2
def atanh2Bounds (t : QRat) (terms : Nat) : QRat × QRat :=
  let t2 := qMul t t
  let rec go : Nat → Nat → QRat → QRat → QRat × QRat
    | 0, m, tp, s =>
      let den1 := qSub (1, 1) t2
      let rem := qMul (qMul (2, Int.ofNat (2 * m + 1)) tp) (den1.2, den1.1)
      (s, qAdd s rem)
    | r + 1, m, tp, s =>
      go r (m + 1) (qMul tp t2) (qAdd s (qMul (2, Int.ofNat (2 * m + 1)) tp))
  go terms 0 t (0, 1)
def ivAdd (a b : QRat × QRat) : QRat × QRat := (qAdd a.1 b.1, qAdd a.2 b.2)
def ivScale (c : QRat) (iv : QRat × QRat) : QRat × QRat :=
  if 0 ≤ c.1 then (qMul c iv.1, qMul c iv.2) else (qMul c iv.2, qMul c iv.1)
def lnRatIv (n : Nat) : QRat × QRat :=
  let l2 := atanh2Bounds (1, 3) 18
  let l3 := ivAdd l2 (atanh2Bounds (1, 5) 18)
  let l5 := ivAdd (ivAdd l2 l2) (atanh2Bounds (1, 9) 18)
  let l7 := ivAdd (ivAdd l2 l3) (atanh2Bounds (1, 13) 18)
  let l13 := ivAdd (ivAdd (ivAdd l2 l2) l3) (atanh2Bounds (1, 25) 18)
  match n with
  | 12 => ivAdd (ivAdd l2 l2) l3
  | 26 => ivAdd l2 l13
  | 30 => ivAdd (ivAdd l2 l3) l5
  | 42 => ivAdd (ivAdd l2 l3) l7
  | 50 => ivAdd l2 (ivAdd l5 l5)
  | 72 => ivAdd (ivAdd (ivAdd l2 l2) l2) (ivAdd l3 l3)
  | _ => ((0, 1), (0, 1))

def mOrdEntry (r c : Nat) : Int :=
  let p : Int := match r with | 0 | 1 => 12 | 2 | 3 => 26 | 4 | 5 => 42 | _ => 1
  let isDeriv : Bool := r == 1 || r == 3 || r == 5
  if isDeriv then (if c == 0 then 0 else Int.ofNat c * (p ^ (c - 1))) else p ^ c
def binomNat : Nat → Nat → Nat
  | _, 0 => 1 | 0, _ + 1 => 0 | n + 1, k + 1 => binomNat n k + binomNat n (k + 1)
def tBernEntry (j k : Nat) : QRat :=
  if k ≤ j then qNorm (Int.ofNat (binomNat j k)) (Int.ofNat (binomNat 6 k)) else (0, 1)
def bernMat : List (List QRat) := [
  [(27547, 105875), (2028, 275), (-141993, 280000), (1053, 200), (-1396109, 13448000), (3549, 8200), (171714816, 127125625)],
  [(443053, 2223375), (68029, 11550), (-788967, 1960000), (729, 175), (-3305263, 40344000), (4199, 12300), (163380672, 127125625)],
  [(68206451, 466908750), (2738072, 606375), (-336596331, 1097600000), (2480151, 784000), (-600862399, 9682560000), (1525919, 5904000), (777145008, 635628125)],
  [(560654489, 5602905000), (15741277, 4851000), (-1922780187, 8780800000), (14122827, 6272000), (-10238493197, 232381440000), (8662859, 47232000), (739216152, 635628125)],
  [(81626449, 1344697200), (603233, 291060), (-1830181903, 13171200000), (13400563, 9408000), (-387618913, 13942886400), (327811, 2833920), (2109111976, 1906884375)],
  [(8405, 305613), (42025, 42336), (-27865937, 421478400), (203401, 301056), (-715715, 54411264), (3025, 55296), (35576, 33825)],
  [(0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (1, 1)],
]
def bernEntry (j col : Nat) : QRat := (bernMat[j]?.getD [])[col]?.getD (0, 1)

def checkHR6WeightsAndCWProof : Bool :=
  let da : Int := 112296405375
  let wa0 : Int := 450818675615
  let wa1 : Int := 299466297900
  let wa2 : Int := 621828325096
  let wa3 : Int := -246790661040
  let wa4 : Int := 158248459404
  let wa5 : Int := -2687648040
  let wa6 : Int := 4364999010
  let do_ : Int := 2790661720000
  let wo0 : Int := 9628275803200
  let wo1 : Int := 12239562720000
  let wo2 : Int := 14902187892867
  let wo3 : Int := 56580096850200
  let wo4 : Int := 5682485964925
  let wo5 : Int := -7254018849000
  let wo6 : Int := 484329259008
  let eqAlt := (1 * wa0 + 0 * wa1 + 1 * wa2 + 0 * wa3 + 1 * wa4 + 0 * wa5 + 1 * wa6 == 11 * da) && (12 * wa0 + 1 * wa1 + 30 * wa2 + 1 * wa3 + 50 * wa4 + 1 * wa5 + 72 * wa6 == 288 * da) && (144 * wa0 + 24 * wa1 + 900 * wa2 + 60 * wa3 + 2500 * wa4 + 100 * wa5 + 5184 * wa6 == 9216 * da) && (1728 * wa0 + 432 * wa1 + 27000 * wa2 + 2700 * wa3 + 125000 * wa4 + 7500 * wa5 + 373248 * wa6 == 342144 * da) && (20736 * wa0 + 6912 * wa1 + 810000 * wa2 + 108000 * wa3 + 6250000 * wa4 + 500000 * wa5 + 26873856 * wa6 == 14189760 * da) && (248832 * wa0 + 103680 * wa1 + 24300000 * wa2 + 4050000 * wa3 + 312500000 * wa4 + 31250000 * wa5 + 1934917632 * wa6 == 641772288 * da) && (2985984 * wa0 + 1492992 * wa1 + 729000000 * wa2 + 145800000 * wa3 + 15625000000 * wa4 + 1875000000 * wa5 + 139314069504 * wa6 == 31121411328 * da)
  let eqOrd := (1 * wo0 + 0 * wo1 + 1 * wo2 + 0 * wo3 + 1 * wo4 + 0 * wo5 + 1 * wo6 == 11 * do_) && (12 * wo0 + 1 * wo1 + 26 * wo2 + 1 * wo3 + 42 * wo4 + 1 * wo5 + 1 * wo6 == 288 * do_) && (144 * wo0 + 24 * wo1 + 676 * wo2 + 52 * wo3 + 1764 * wo4 + 84 * wo5 + 1 * wo6 == 8640 * do_) && (1728 * wo0 + 432 * wo1 + 17576 * wo2 + 2028 * wo3 + 74088 * wo4 + 5292 * wo5 + 1 * wo6 == 279936 * do_) && (20736 * wo0 + 6912 * wo1 + 456976 * wo2 + 70304 * wo3 + 3111696 * wo4 + 296352 * wo5 + 1 * wo6 == 9533376 * do_) && (248832 * wo0 + 103680 * wo1 + 11881376 * wo2 + 2284880 * wo3 + 130691232 * wo4 + 15558480 * wo5 + 1 * wo6 == 336763008 * do_) && (2985984 * wo0 + 1492992 * wo1 + 308915776 * wo2 + 71288256 * wo3 + 5489031744 * wo4 + 784147392 * wo5 + 1 * wo6 == 12250559232 * do_)
  let l12 := lnRatIv 12; let l26 := lnRatIv 26; let l30 := lnRatIv 30
  let l42 := lnRatIv 42; let l50 := lnRatIv 50; let l72 := lnRatIv 72
  let ratAlt := qAdd (qAdd (qNorm wa1 (12 * da)) (qNorm wa3 (30 * da))) (qNorm wa5 (50 * da))
  let altHi := qAdd (qAdd (qAdd (qAdd ratAlt (ivScale (qNorm wa0 da) l12).2) (ivScale (qNorm wa2 da) l30).2) (ivScale (qNorm wa4 da) l50).2) (ivScale (qNorm wa6 da) l72).2
  let ratOrd := qAdd (qAdd (qNorm wo1 (12 * do_)) (qNorm wo3 (26 * do_))) (qNorm wo5 (42 * do_))
  let ordPolyLo := qAdd (qAdd (qAdd ratOrd (ivScale (qNorm wo0 do_) l12).1) (ivScale (qNorm wo2 do_) l26).1) (ivScale (qNorm wo4 do_) l42).1
  let irTailHi := qNorm (11 * 10000) (98 * 314 * 314)
  let ordLo := qSub ordPolyLo irTailHi
  let cwHi := qSub altHi ordLo
  -- Kernel-verify B * M_ord = T_Bern across all 7x7=49 entries, then certify b_0..b_5 <= 0 and b_6 = 0!
  let bernMatOk := allNat 7 (fun j => allNat 7 (fun k =>
    ((List.range 7).foldl (fun acc col => qAdd acc (qMul (bernEntry j col) (mOrdEntry col k, 1))) (0, 1)) == tBernEntry j k))
  let rhsIv : List (QRat × QRat) := [l12, ((1, 12), (1, 12)), l26, ((1, 26), (1, 26)), l42, ((1, 42), (1, 42)), ((0, 1), (0, 1))]
  let bernBoundOk := allNat 6 (fun j =>
    let bjHi := (List.range 7).foldl (fun acc col => qAdd acc (ivScale (bernEntry j col) (rhsIv[col]?.getD ((0,1),(0,1)))).2) (0, 1)
    qLe bjHi (0, 1))
  let b6ZeroOk := ((List.range 7).foldl (fun acc col => ivAdd acc (ivScale (bernEntry 6 col) (rhsIv[col]?.getD ((0,1),(0,1))))) ((0, 1), (0, 1))) == ((0, 1), (0, 1))
  eqAlt && eqOrd && bernMatOk && bernBoundOk && b6ZeroOk && qLt cwHi (-17, 1000) && qLt (346370, 10000) altHi && qLt altHi (346371, 10000) && qLt (346544, 10000) ordLo && qLt ordLo (346546, 10000)

theorem thm10_zero_quad_hermite_rolle_bernstein_cw_proof : checkHR6WeightsAndCWProof = true := rfl

-- THEOREM 11: Exact L=8 Wrap-Free 3x3 Wilson-Loop Geometry & Lattice Counts
def countPairType (targetDot : Int) : Nat :=
  (List.range 12).foldl (fun acc i => (List.range 12).foldl (fun acc2 j =>
    if i < j && vDot (posRoot i) (posRoot j) == targetDot then acc2 + 1 else acc2) acc) 0
def countWrapPairs (L : Int) : Nat :=
  (List.range 12).foldl (fun acc i => (List.range 12).foldl (fun acc2 j =>
    let ei := posRoot i; let ej := posRoot j
    if i < j && vDot ei ej == 0 then
      let s := vAdd ei ej
      if (3 * s.1) % L == 0 && (3 * s.2.1) % L == 0 && (3 * s.2.2.1) % L == 0 && (3 * s.2.2.2) % L == 0
      then acc2 + 1 else acc2
    else acc2) acc) 0
theorem thm11_l8_wrap_free_geometry_and_counts :
    countPairType 0 = 18 ∧ (countPairType 1 + countPairType (-1) = 48) ∧
    countWrapPairs 6 = 6 ∧ countWrapPairs 8 = 0 ∧
    (8 ^ 4 / 2 = 2048) ∧ (2048 * 12 = 24576) ∧ (2048 * 32 = 65536) ∧ (2048 * 72 = 147456) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end D4HordCoercivityAndZeroQuadCW
