module
public import Std

public section

/-!
# 移动模数递推的有理终局

本文件只处理 整数终局。所需库为 Std。全文以自然数计算权重，
以整数表示未知的两个端点值和平移量。没有把 Python 输出当作公理。

* 'terminalAtOrigin' 覆盖 (Q,s)=(24,24),(5,20) 的全部有界初值。
  先证明每一行的模检验，再合并行。每个封闭判定最多处理 25 对。
* 'normalizedImpossible' 是独立的短路线。它只检查三个标准初值，
  对任意整数偏移量有效，不引用整张表。若只取此路线，可在
  'end Normalized' 后结束命名空间并省略下面的 Full 部分。
* 分母下降和原数列的连接分别在 CarryDescent 和 CarryBridge 中给出。
-/

namespace CarryEnd

/-- (F_n, F_{n+1})，其中 F_0 = 0 且 F_1 = 1。 -/
@[expose] def fibPair : Nat → Nat × Nat :=
  Nat.rec (motive := fun _n => Nat × Nat) (0,1)
    (fun _n p => (p.2, p.1 + p.2))

/-- 闭式最小非负代表。使用时要求 x,y < Q。 -/
@[expose] def residue (Q x y : Nat) : Nat → Nat
  | 0 => x
  | n + 1 =>
    let p := fibPair n
    (p.1 * x + p.2 * y) % Q

/-- 下标 j 表示原式中的 n=j+2。 -/
@[expose] def carry (Q x y j : Nat) : Nat :=
  (residue Q x y j + residue Q x y (j + 1)) / Q

/--
加总前 count 项。使用处 count=s，d 为 0 或 1。
在 0 ≤ j < s 时，s - 1 - j + d = s + 1 - (j + 2) + d。
-/
@[expose] def weighted (Q s x y d : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    weighted Q s x y d j +
      (j + 2) * carry Q x y j * (fibPair (s - 1 - j + d)).1

/--  w。两条坐标分开计算，第一条已排除时可略过第二条。 -/
@[expose] def weight (Q s x y : Nat) : Nat × Nat :=
  ((s / Q) * x + weighted Q s x y 0 s,
   (s / Q) * y + weighted Q s x y 1 s)

/-! 端点等式 A (u,v)ᵀ = w + k (A/Q) (x,y)ᵀ，其中 A=P^s-I。
    k 是原点平移量。u,v 是两个整数端点值，不是斜率。 -/

@[expose] def boundary24 (x y : Nat) (k u v : Int) : Prop :=
  28656 * u + 46368 * v =
      Int.ofNat (weight 24 24 x y).1 + k * (1194 * Int.ofNat x + 1932 * Int.ofNat y) ∧
  46368 * u + 75024 * v =
      Int.ofNat (weight 24 24 x y).2 + k * (1932 * Int.ofNat x + 3126 * Int.ofNat y)

@[expose] def boundary5 (x y : Nat) (k u v : Int) : Prop :=
  4180 * u + 6765 * v =
      Int.ofNat (weight 5 20 x y).1 + k * (836 * Int.ofNat x + 1353 * Int.ofNat y) ∧
  6765 * u + 10945 * v =
      Int.ofNat (weight 5 20 x y).2 + k * (1353 * Int.ofNat x + 2189 * Int.ofNat y)

section Normalized

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem weight67 : weight 24 24 6 7 = (104460, 169020) := by decide
theorem weight181 : weight 24 24 18 1 = (118788, 192204) := by decide
theorem weight01 : weight 5 20 0 1 = (8303, 13434) := by decide

/-- 两个 24 分母标准初值都有此模 9 障碍。 -/
theorem obstruction9 (k : Int) :
    (6 + 6 * k) % 9 ≠ 0 ∨ (3 * k) % 9 ≠ 0 := by
  omega

/-- 取第二式的两倍减去第一式，所得等式左边被 9 整除，常数项余 3。 -/
theorem reject67 (k u v : Int) (h : boundary24 6 7 k u v) : False := by
  unfold boundary24 at h
  rw [weight67] at h
  change 28656 * u + 46368 * v = 104460 + k * 20688 ∧
         46368 * u + 75024 * v = 169020 + k * 33474 at h
  have e : 64080 * u + 103680 * v = 233580 + 46260 * k := by omega
  clear h
  omega

theorem reject181 (k u v : Int) (h : boundary24 18 1 k u v) : False := by
  unfold boundary24 at h
  rw [weight181] at h
  change 28656 * u + 46368 * v = 118788 + k * 23424 ∧
         46368 * u + 75024 * v = 192204 + k * 37902 at h
  have e : 64080 * u + 103680 * v = 265620 + 52380 * k := by omega
  clear h
  omega

/-- 模 11 第一坐标余 9，平移修正余 0。 -/
theorem reject01 (k u v : Int) (h : boundary5 0 1 k u v) : False := by
  unfold boundary5 at h
  rw [weight01] at h
  change 4180 * u + 6765 * v = 8303 + k * 1353 ∧
         6765 * u + 10945 * v = 13434 + k * 2189 at h
  omega

/-- 只要另证任意非零终局可化为这三个标准初值之一，本定理即给出矛盾。 -/
theorem normalizedImpossible (k u v : Int) :
    ¬ (boundary24 6 7 k u v ∨ boundary24 18 1 k u v ∨ boundary5 0 1 k u v) := by
  intro h
  rcases h with h | h | h
  · exact reject67 k u v h
  · exact reject181 k u v h
  · exact reject01 k u v h

end Normalized

section Full

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- 只要求必要的同余条件。先判定第一坐标。 -/
private def good (Q s R x y : Nat) : Bool :=
  decide ((weight Q s x y).1 % R = 0 →
          (weight Q s x y).2 % R = 0 → x = 0 ∧ y = 0)

private def allLT (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allLT p n && p n

private theorem extendLT {p : Nat → Bool} {n : Nat}
    (h : allLT p n = true) (a : p n = true) : allLT p (n + 1) = true := by
  simp [allLT, h, a]

private theorem below {p : Nat → Bool} (n : Nat) :
    allLT p n = true → ∀ i : Nat, i < n → p i = true := by
  induction n with
  | zero =>
    intro _ i hi
    omega
  | succ n ih =>
    intro h i hi
    simp [allLT] at h
    by_cases e : i = n
    · subst i
      exact h.2
    · exact ih h.1 i (by omega)

private def row24 (x : Nat) : Bool := allLT (good 24 24 24 x) 24
private def row5 (x : Nat) : Bool := allLT (good 5 20 55 x) 5

/- 按行独立归约，避免将 576 对的计算塞入同一个核判定。
   rows24_NN 的 NN 表示已覆盖的行数，坐标范围为 0 ≤ x < NN。 -/
private theorem rows24_00 : allLT row24 0 = true := rfl
private theorem rows24_01 : allLT row24 1 = true :=
  extendLT rows24_00 (by decide)
private theorem rows24_02 : allLT row24 2 = true :=
  extendLT rows24_01 (by decide)
private theorem rows24_03 : allLT row24 3 = true :=
  extendLT rows24_02 (by decide)
private theorem rows24_04 : allLT row24 4 = true :=
  extendLT rows24_03 (by decide)
private theorem rows24_05 : allLT row24 5 = true :=
  extendLT rows24_04 (by decide)
private theorem rows24_06 : allLT row24 6 = true :=
  extendLT rows24_05 (by decide)
private theorem rows24_07 : allLT row24 7 = true :=
  extendLT rows24_06 (by decide)
private theorem rows24_08 : allLT row24 8 = true :=
  extendLT rows24_07 (by decide)
private theorem rows24_09 : allLT row24 9 = true :=
  extendLT rows24_08 (by decide)
private theorem rows24_10 : allLT row24 10 = true :=
  extendLT rows24_09 (by decide)
private theorem rows24_11 : allLT row24 11 = true :=
  extendLT rows24_10 (by decide)
private theorem rows24_12 : allLT row24 12 = true :=
  extendLT rows24_11 (by decide)
private theorem rows24_13 : allLT row24 13 = true :=
  extendLT rows24_12 (by decide)
private theorem rows24_14 : allLT row24 14 = true :=
  extendLT rows24_13 (by decide)
private theorem rows24_15 : allLT row24 15 = true :=
  extendLT rows24_14 (by decide)
private theorem rows24_16 : allLT row24 16 = true :=
  extendLT rows24_15 (by decide)
private theorem rows24_17 : allLT row24 17 = true :=
  extendLT rows24_16 (by decide)
private theorem rows24_18 : allLT row24 18 = true :=
  extendLT rows24_17 (by decide)
private theorem rows24_19 : allLT row24 19 = true :=
  extendLT rows24_18 (by decide)
private theorem rows24_20 : allLT row24 20 = true :=
  extendLT rows24_19 (by decide)
private theorem rows24_21 : allLT row24 21 = true :=
  extendLT rows24_20 (by decide)
private theorem rows24_22 : allLT row24 22 = true :=
  extendLT rows24_21 (by decide)
private theorem rows24_23 : allLT row24 23 = true :=
  extendLT rows24_22 (by decide)
private theorem rows24_24 : allLT row24 24 = true :=
  extendLT rows24_23 (by decide)

private theorem rows5 : allLT row5 5 = true := by decide

theorem modular24 (x y : Nat) (hx : x < 24) (hy : y < 24) :
    (weight 24 24 x y).1 % 24 = 0 →
    (weight 24 24 x y).2 % 24 = 0 → x = 0 ∧ y = 0 := by
  have hrow : row24 x = true := below 24 rows24_24 x hx
  have h : good 24 24 24 x y = true :=
    below (p := good 24 24 24 x) 24 hrow y hy
  unfold good at h
  exact of_decide_eq_true h

theorem modular5 (x y : Nat) (hx : x < 5) (hy : y < 5) :
    (weight 5 20 x y).1 % 55 = 0 →
    (weight 5 20 x y).2 % 55 = 0 → x = 0 ∧ y = 0 := by
  have hrow : row5 x = true := below 5 rows5 x hx
  have h : good 5 20 55 x y = true :=
    below (p := good 5 20 55 x) 5 hrow y hy
  unfold good at h
  exact of_decide_eq_true h

/- 将自然数余数与有符号端点等式分开，避免 omega 展开权重。 -/
private theorem multiple24 (z : Nat) (m : Int) (h : Int.ofNat z = 24 * m) :
    z % 24 = 0 := by
  change (z : Int) = 24 * m at h
  omega

private theorem multiple55 (z : Nat) (m : Int) (h : Int.ofNat z = 55 * m) :
    z % 55 = 0 := by
  change (z : Int) = 55 * m at h
  omega

private theorem residues24 (a b : Nat) (u v : Int)
    (ha : 28656 * u + 46368 * v = Int.ofNat a)
    (hb : 46368 * u + 75024 * v = Int.ofNat b) :
    a % 24 = 0 ∧ b % 24 = 0 := by
  constructor
  · exact multiple24 a (1194 * u + 1932 * v) (by omega)
  · exact multiple24 b (1932 * u + 3126 * v) (by omega)

private theorem residues5 (a b : Nat) (u v : Int)
    (ha : 4180 * u + 6765 * v = Int.ofNat a)
    (hb : 6765 * u + 10945 * v = Int.ofNat b) :
    a % 55 = 0 ∧ b % 55 = 0 := by
  constructor
  · exact multiple55 a (76 * u + 123 * v) (by omega)
  · exact multiple55 b (123 * u + 199 * v) (by omega)

theorem terminal24 (x y : Nat) (u v : Int) (hx : x < 24) (hy : y < 24)
    (h : boundary24 x y 0 u v) : x = 0 ∧ y = 0 := by
  unfold boundary24 at h
  simp only [Int.zero_mul, Int.add_zero] at h
  have r := residues24 _ _ u v h.1 h.2
  exact modular24 x y hx hy r.1 r.2

theorem terminal5 (x y : Nat) (u v : Int) (hx : x < 5) (hy : y < 5)
    (h : boundary5 x y 0 u v) : x = 0 ∧ y = 0 := by
  unfold boundary5 at h
  simp only [Int.zero_mul, Int.add_zero] at h
  have r := residues5 _ _ u v h.1 h.2
  exact modular5 x y hx hy r.1 r.2

/-- 不需要先做轨道标准化的完整整数终局。 -/
theorem terminalAtOrigin (x y : Nat) (u v : Int)
    (h : (x < 24 ∧ y < 24 ∧ boundary24 x y 0 u v) ∨
         (x < 5 ∧ y < 5 ∧ boundary5 x y 0 u v)) :
    x = 0 ∧ y = 0 := by
  rcases h with ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩
  · exact terminal24 x y u v hx hy h
  · exact terminal5 x y u v hx hy h

end Full

end CarryEnd
