module
public import CarryEnd

public section

/-!
# 整数化周期对的分母下降

依赖同目录 CarryEnd.lean。所有自变量、分母、斜率分子、截距分子均为 Int。
下标可以倒推。结论 'classification' 从分母上界和局部平移条件构造终局；
'noNontrivial' 再接 CarryEnd 的整数端点判定。末尾标明仍需补的引理。
inductiveLaw 在文末消去了 OrbitSource 条件。
-/

namespace CarryDescent

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- 若 d 是最小公共分母，则 z_i=d·v_i，b_i=d·原截距。
    exactDen 只取最小分母整除性质的必要方向。 -/
structure Scaled (d : Int) where
  z : Int → Int
  b : Int → Int
  bounds : ∀ i, 0 ≤ z i ∧ z i < d
  carry : ∀ i, d ∣ z i + z (i+1) - z (i+2)
  linear : ∀ i, b i + b (i+1) - b (i+2) = 2 * z i + z (i+1)
  integral : ∀ i, d ∣ b i + i * z i
  periodic : ∃ m : Int, 0 < m ∧ ∀ i, z (i+m) = z i ∧ b (i+m) = b i
  exactDen : ∀ n : Int, (∀ i, d ∣ n * z i) → d ∣ n

/-- 一个公共周期必为分母的倍数。这里不要求它是最小周期。 -/
theorem denominator_dvd_period {d : Int} (p : Scaled d) (m : Int)
    (hm : ∀ i, p.z (i+m) = p.z i ∧ p.b (i+m) = p.b i) : d ∣ m := by
  apply p.exactDen
  intro i
  obtain ⟨u, hu⟩ := p.integral i
  obtain ⟨v, hv⟩ := p.integral (i+m)
  rw [(hm i).1, (hm i).2, Int.add_mul] at hv
  refine ⟨v-u, ?_⟩
  rw [Int.mul_sub]
  omega

/-- 以 t 为步长的局部条件。只用首坐标，不需将矩阵放进下降引理。 -/
structure Orbit (q t : Int) (z : Int → Int) : Prop where
  aligned : ∀ i, q ∣ z (i+t) - z i
  moves : ∀ i, z (i+t) ≠ z i
  second : ∀ i, 5*q ∣ z (i+t+t) - 2*z (i+t) + z i

/-- 两个区间 [0,q) 中的余数及商均唯一。 -/
private theorem uniqueParts {q r s m n : Int} (hq : 0 < q)
    (hr : 0 ≤ r ∧ r < q) (hs : 0 ≤ s ∧ s < q)
    (h : r + q*m = s + q*n) : r = s ∧ m = n := by
  have he : m = n := by
    by_cases hmn : m < n
    · have hi := Int.mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ n-m-1 by omega)
      rw [Int.mul_sub, Int.mul_sub, Int.mul_one] at hi
      omega
    · by_cases hnm : n < m
      · have hi := Int.mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ m-n-1 by omega)
        rw [Int.mul_sub, Int.mul_sub, Int.mul_one] at hi
        omega
      · omega
  subst n
  exact ⟨by omega, rfl⟩

private theorem cancelPos {q m n : Int} (hq : 0 < q) (h : q*m = q*n) : m = n :=
  (uniqueParts (q := q) (r := 0) (s := 0) (m := m) (n := n)
    hq (by omega) (by omega) (by omega)).2

private theorem smallMultiple {d x : Int} (hd : 0 < d)
    (hx : 0 ≤ x ∧ x < d) (h : d ∣ x) : x = 0 := by
  obtain ⟨k, hk⟩ := h
  exact (uniqueParts (q := d) (r := x) (s := 0) (m := 0) (n := k)
    hd hx (by omega) (by omega)).1

/-- 对 0 ≤ x < 5q 的整数，用四次比较取商。这样不需要除以变量 q。 -/
@[expose] def digit (q x : Int) : Int :=
  if x < q then 0 else if x < 2*q then 1 else if x < 3*q then 2
  else if x < 4*q then 3 else 4

@[expose] def reduced (q : Int) (z : Int → Int) (i : Int) : Int := z i - q * digit q (z i)

theorem pieces (q x : Int) (hx : 0 ≤ x ∧ x < 5*q) :
    (0 ≤ digit q x ∧ digit q x < 5) ∧
    (0 ≤ x - q * digit q x ∧ x - q * digit q x < q) := by
  unfold digit
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split <;> omega

private theorem sameRemainder {q t : Int} (hq : 0 < q)
    (p : Scaled (5*q)) (h : Orbit q t p.z) (i : Int) :
    reduced q p.z (i+t) = reduced q p.z i ∧
    digit q (p.z (i+t)) ≠ digit q (p.z i) := by
  obtain ⟨k, hk⟩ := h.aligned i
  have a := (pieces q _ (p.bounds (i+t))).2
  have b := (pieces q _ (p.bounds i)).2
  have e := uniqueParts (m := digit q (p.z (i+t))) (n := digit q (p.z i) + k)
    hq a b (by rw [Int.mul_add]; omega)
  refine ⟨e.1, ?_⟩
  have neq := h.moves i
  intro he
  have er := e.1
  rw [he] at er
  omega

private theorem nextDigit {q t : Int} (hq : 0 < q)
    (p : Scaled (5*q)) (h : Orbit q t p.z) (i : Int) :
    digit q (p.z (i+t+t)) =
      (2 * digit q (p.z (i+t)) - digit q (p.z i)) % 5 := by
  have r1 := (sameRemainder hq p h i).1
  have r2 := (sameRemainder hq p h (i+t)).1
  unfold reduced at r1 r2
  obtain ⟨k, hk⟩ := h.second i
  have e : q * (digit q (p.z (i+t+t)) - 2 * digit q (p.z (i+t)) +
                digit q (p.z i)) = q * (5 * k) := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_left_comm q 2, Int.mul_left_comm q 5]
    rw [Int.mul_assoc 5 q] at hk
    omega
  have he := cancelPos hq e
  have hc := (pieces q _ (p.bounds (i+t+t))).1
  omega

/- 五个商只有 20 个非平凡的有序起点。封闭判定仅涉及模 5。 -/
private theorem digitTable (a b : Int) (ha : 0 ≤ a ∧ a < 5)
    (hb : 0 ≤ b ∧ b < 5) :
    let c := (2*b-a) % 5
    let d := (2*c-b) % 5
    let e := (2*d-c) % 5
    b ≠ a → a+b+c+d+e = 10 ∧ (b+2*c+3*d+4*e) % 5 = 0 := by
  have aa : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  have bb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 := by omega
  rcases aa with rfl | rfl | rfl | rfl | rfl <;>
    rcases bb with rfl | rfl | rfl | rfl | rfl <;> decide

@[expose] def sum5 (t : Int) (f : Int → Int) (i : Int) : Int :=
  f i + f (i+t) + f (i+t+t) + f (i+t+t+t) + f (i+t+t+t+t)

@[expose] def moment (t : Int) (f : Int → Int) (i : Int) : Int :=
  f (i+t) + 2*f (i+t+t) + 3*f (i+t+t+t) + 4*f (i+t+t+t+t)

/-- 五项之和与一阶矩。这是保留截距整性的关键。 -/
theorem trace_digits {q t : Int} (hq : 0 < q)
    (p : Scaled (5*q)) (h : Orbit q t p.z) (i : Int) :
    sum5 t p.z i = 5 * reduced q p.z i + 10*q ∧ 5 ∣ moment t p.z i := by
  have r1 := sameRemainder hq p h i
  have r2 := (sameRemainder hq p h (i+t)).1
  have r3 := (sameRemainder hq p h (i+t+t)).1
  have r4 := (sameRemainder hq p h (i+t+t+t)).1
  have htab := digitTable _ _ (pieces q _ (p.bounds i)).1
                              (pieces q _ (p.bounds (i+t))).1 r1.2
  let f := fun j => digit q (p.z j)
  have tab : sum5 t f i = 10 ∧ moment t f i % 5 = 0 := by
    unfold sum5 moment
    dsimp only [f]
    rw [nextDigit hq p h (i+t+t), nextDigit hq p h (i+t), nextDigit hq p h i]
    exact htab
  have hsum := congrArg (fun x : Int => q*x) tab.1
  have hm : moment t f i = 5 * (moment t f i / 5) := by omega
  have hmult := congrArg (fun x : Int => q*x) hm
  let k := moment t f i / 5
  change q * moment t f i = q * (5 * k) at hmult
  change q * sum5 t f i = q * 10 at hsum
  rw [Int.mul_left_comm q 5] at hmult
  simp only [sum5, f, Int.mul_add] at hsum
  simp only [moment, f, Int.mul_add, Int.mul_left_comm q 2,
             Int.mul_left_comm q 3, Int.mul_left_comm q 4] at hmult
  have r0 := r1.1
  unfold reduced at r0 r2 r3 r4
  constructor
  · unfold sum5 reduced
    omega
  · refine ⟨2 * reduced q p.z i + q*k, ?_⟩
    unfold moment reduced
    omega

private theorem shiftSum (t : Int) (f : Int → Int) (i a : Int) :
    sum5 t f (i+a) =
      f (i+a) + f (i+t+a) + f (i+t+t+a) + f (i+t+t+t+a) + f (i+t+t+t+t+a) := by
  unfold sum5
  rw [show i+a+t+t+t+t = i+t+t+t+t+a by omega,
      show i+a+t+t+t = i+t+t+t+a by omega,
      show i+a+t+t = i+t+t+a by omega,
      show i+a+t = i+t+a by omega]

private theorem sumCarry {d : Int} (p : Scaled d) (t i : Int) :
    d ∣ sum5 t p.z i + sum5 t p.z (i+1) - sum5 t p.z (i+2) := by
  obtain ⟨a, ha⟩ := p.carry i
  obtain ⟨b, hb⟩ := p.carry (i+t)
  obtain ⟨c, hc⟩ := p.carry (i+t+t)
  obtain ⟨e, he⟩ := p.carry (i+t+t+t)
  obtain ⟨f, hf⟩ := p.carry (i+t+t+t+t)
  refine ⟨a+b+c+e+f, ?_⟩
  rw [shiftSum t p.z i 1, shiftSum t p.z i 2]
  simp only [sum5, Int.mul_add]
  omega

private theorem sumLinear {d : Int} (p : Scaled d) (t i : Int) :
    sum5 t p.b i + sum5 t p.b (i+1) - sum5 t p.b (i+2) =
        2 * sum5 t p.z i + sum5 t p.z (i+1) := by
  have h0 := p.linear i
  have h1 := p.linear (i+t)
  have h2 := p.linear (i+t+t)
  have h3 := p.linear (i+t+t+t)
  have h4 := p.linear (i+t+t+t+t)
  rw [shiftSum t p.b i 1, shiftSum t p.b i 2, shiftSum t p.z i 1]
  unfold sum5
  omega

private theorem sumIntegral {d : Int} (p : Scaled d) (t i : Int) :
    d ∣ sum5 t p.b i + i * sum5 t p.z i + t * moment t p.z i := by
  obtain ⟨a, ha⟩ := p.integral i
  obtain ⟨b, hb⟩ := p.integral (i+t)
  obtain ⟨c, hc⟩ := p.integral (i+t+t)
  obtain ⟨e, he⟩ := p.integral (i+t+t+t)
  obtain ⟨f, hf⟩ := p.integral (i+t+t+t+t)
  refine ⟨a+b+c+e+f, ?_⟩
  simp only [Int.add_mul] at hb hc he hf
  simp only [sum5, moment, Int.mul_add, Int.mul_left_comm t 2,
             Int.mul_left_comm t 3, Int.mul_left_comm t 4]
  omega

@[expose] def reducedB (q t : Int) (b : Int → Int) (i : Int) : Int :=
  (sum5 t b i - 30*q) / 5

/-- 先由一阶矩把五个整端点合并，再用恒等式消去除法。
    仅仅知道 b_i 为整数，不足以推出这个结论。 -/
theorem trace_integral {q t : Int} (hq : 0 < q) (ht : q ∣ t)
    (p : Scaled (5*q)) (h : Orbit q t p.z) (i : Int) :
    5 * reducedB q t p.b i = sum5 t p.b i - 30*q ∧
    q ∣ reducedB q t p.b i + i * reduced q p.z i := by
  obtain ⟨l, hl⟩ := ht
  obtain ⟨hz, w, hw⟩ := trace_digits hq p h i
  obtain ⟨u, hu⟩ := sumIntegral p t i
  rw [hz, hw, Int.mul_add i, Int.mul_left_comm i 5,
      Int.mul_left_comm i 10, Int.mul_comm i q, Int.mul_left_comm t 5,
      Int.mul_assoc 5 q] at hu
  have htw : t*w = q*(l*w) := by rw [hl, Int.mul_assoc]
  rw [htw] at hu
  have e : sum5 t p.b i - 30*q =
      5 * (q * (u-l*w-2*i-6) - i * reduced q p.z i) := by
    rw [Int.mul_sub q, Int.mul_sub q, Int.mul_sub q, Int.mul_left_comm q 2]
    omega
  unfold reducedB
  constructor
  · omega
  · exact ⟨u-l*w-2*i-6, by omega⟩

theorem reducedExact {q : Int} (p : Scaled (5*q)) (n : Int)
    (hn : ∀ i, q ∣ n * reduced q p.z i) : q ∣ n := by
  have hp : 5*q ∣ 5*n := by
    apply p.exactDen
    intro i
    obtain ⟨a, ha⟩ := hn i
    unfold reduced at ha
    rw [Int.mul_sub, Int.mul_left_comm n q] at ha
    refine ⟨a + n * digit q (p.z i), ?_⟩
    rw [Int.mul_assoc 5 n, Int.mul_assoc 5 q, Int.mul_add q]
    omega
  obtain ⟨k, hk⟩ := hp
  rw [Int.mul_assoc] at hk
  exact ⟨k, by omega⟩

/-- 真正降到 q，包含范围、模递推、线性截距、整性、周期与最小分母。
    不要求新序列来自原数列的另一个区间。 -/
@[expose] def descend {q t : Int} (hq : 0 < q) (ht : q ∣ t)
    (p : Scaled (5*q)) (h : Orbit q t p.z) : Scaled q where
  z := reduced q p.z
  b := reducedB q t p.b
  bounds i := (pieces q _ (p.bounds i)).2
  carry i := by
    obtain ⟨k, hk⟩ := sumCarry p t i
    have a := (trace_digits hq p h i).1
    have b := (trace_digits hq p h (i+1)).1
    have c := (trace_digits hq p h (i+2)).1
    rw [Int.mul_assoc] at hk
    refine ⟨k-2, ?_⟩
    rw [Int.mul_sub]
    omega
  linear i := by
    have hlin := sumLinear p t i
    have z0 := (trace_digits hq p h i).1
    have z1 := (trace_digits hq p h (i+1)).1
    have b0 := (trace_integral hq ht p h i).1
    have b1 := (trace_integral hq ht p h (i+1)).1
    have b2 := (trace_integral hq ht p h (i+2)).1
    omega
  integral i := (trace_integral hq ht p h i).2
  periodic := by
    obtain ⟨m, hm, hp⟩ := p.periodic
    refine ⟨m, hm, ?_⟩
    intro i
    constructor
    · unfold reduced
      rw [(hp i).1]
    · unfold reducedB
      rw [shiftSum t p.b i m, (hp i).2, (hp (i+t)).2,
          (hp (i+t+t)).2, (hp (i+t+t+t)).2, (hp (i+t+t+t+t)).2]
      rfl
  exactDen := reducedExact p

/-! ## 仅用整除上界拆分终局

若 d∣5t 而 d 不整除 t，则 5∣d 且 d/5∣t。这使归纳不需要
先取 d 的精确 5 进赋值，也不需要在 Std 中调用素因子分解。
-/

private theorem removeFive {d t : Int} (h : d ∣ 5*t) (hne : ¬ d ∣ t) :
    ∃ q : Int, d = 5*q ∧ q ∣ t := by
  obtain ⟨k, hk⟩ := h
  have e : 5*t = d*(k%5) + 5*(d*(k/5)) := by
    calc
      5*t = d*k := hk
      _ = d*(k%5 + 5*(k/5)) :=
        congrArg (fun n : Int => d*n) (Int.emod_add_mul_ediv k 5).symm
      _ = d*(k%5) + 5*(d*(k/5)) := by rw [Int.mul_add, Int.mul_left_comm d 5]
  have hd : d = 5 * (d/5) := by
    have cases5 : k%5=0 ∨ k%5=1 ∨ k%5=2 ∨ k%5=3 ∨ k%5=4 := by omega
    rcases cases5 with h0 | h1 | h2 | h3 | h4
    · rw [h0] at e
      exact False.elim (hne ⟨k/5, by omega⟩)
    · rw [h1] at e
      omega
    · rw [h2] at e
      have he : d = 5*(3*(t-d*(k/5))-d) := by omega
      omega
    · rw [h3] at e
      have he : d = 5*(2*(t-d*(k/5))-d) := by omega
      omega
    · rw [h4] at e
      have he : d = 5*(d-(t-d*(k/5))) := by omega
      omega
  refine ⟨d/5, hd, k, ?_⟩
  have hdk : d*k = 5*((d/5)*k) := by
    calc
      d*k = (5*(d/5))*k := congrArg (fun a : Int => a*k) hd
      _ = 5*((d/5)*k) := Int.mul_assoc _ _ _
  omega

/-- 分母下降所需的矩阵输入。只要求在末次含 5 的层上给出三个局部事实。
    不要求降后的序列来自原序列，故此输入必须对所有符合条件的整数对有效。 -/
@[expose] def OrbitSource : Prop :=
  ∀ (g : Nat) (q : Int) (p : Scaled (5*q)), 1 < q →
    q ∣ 24 * (5:Int)^g → ¬ (5*q ∣ 24 * (5:Int)^g) →
    Orbit q (24 * (5:Int)^g) p.z

@[expose] def TerminalExists : Prop :=
  ∃ e : Int, 1 < e ∧ (e ∣ 24 ∨ e = 5) ∧ Nonempty (Scaled e)

/-- 对上界中的指数归纳。在较短指数已够用时直接缩短上界；
    否则取 t=24·5^g，严格剥离分母中的一个 5。 -/
theorem classification (src : OrbitSource) (g : Nat) :
    ∀ (d : Int), 1 < d → d ∣ 24 * (5:Int)^g → Scaled d → TerminalExists := by
  induction g with
  | zero =>
    intro d hd h p
    have he : d ∣ 24 := by simpa using h
    exact ⟨d, hd, Or.inl he, ⟨p⟩⟩
  | succ g ih =>
    intro d hd h p
    have hh : d ∣ 5 * (24 * (5:Int)^g) := by
      rw [Int.pow_succ, ← Int.mul_assoc, Int.mul_comm (24 * (5:Int)^g) 5] at h
      exact h
    by_cases hsm : d ∣ 24 * (5:Int)^g
    · exact ih d hd hsm p
    · obtain ⟨q, eq, hq⟩ := removeFive hh hsm
      subst d
      by_cases he : q = 1
      · exact ⟨5*q, hd, Or.inr (by omega), ⟨p⟩⟩
      · have hq1 : 1 < q := by omega
        have orbit := src g q p hq1 hq hsm
        exact ih q hq1 hq (descend (by omega) hq p orbit)

/-! ## 与 CarryEnd 的连接

不需要把标准初值三分支写成穷尽公理。以下直接用原点版完整终局。
-/

/-- 从相邻两个零逐项向前、向后传播。只用整除和余数范围。 -/
theorem zero_everywhere {d : Int} (hd : 0 < d) (p : Scaled d)
    (h0 : p.z 0 = 0) (h1 : p.z 1 = 0) : ∀ i, p.z i = 0 := by
  have fwd : ∀ n : Nat, p.z ((n : Int)) = 0 ∧ p.z ((n : Int) + 1) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      have h2 : p.z ((n : Int) + 2) = 0 := by
        apply smallMultiple hd (p.bounds _)
        obtain ⟨k, hk⟩ := p.carry ((n : Int))
        refine ⟨-k, ?_⟩
        rw [Int.mul_neg]
        omega
      rw [show ((n+1 : Nat) : Int) = (n : Int) + 1 by omega,
          show (n : Int) + 1 + 1 = (n : Int) + 2 by omega]
      exact ⟨ih.2, h2⟩
  have bwd : ∀ n : Nat, p.z (-(n : Int)) = 0 ∧ p.z (-(n : Int) + 1) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      have ha : -((n+1 : Nat) : Int) + 1 = -(n : Int) := by omega
      have hb : -((n+1 : Nat) : Int) + 2 = -(n : Int) + 1 := by omega
      constructor
      · apply smallMultiple hd (p.bounds _)
        obtain ⟨k, hk⟩ := p.carry (-((n+1 : Nat) : Int))
        rw [ha, hb] at hk
        exact ⟨k, by omega⟩
      · rw [ha]
        exact ih.1
  intro i
  cases i with
  | ofNat n => exact (fwd n).1
  | negSucc n => exact (bwd (n+1)).1

theorem zero_excludes_large_denominator {d : Int} (hd : 1 < d) (p : Scaled d)
    (h0 : p.z 0 = 0) (h1 : p.z 1 = 0) : False := by
  have hz := zero_everywhere (by omega) p h0 h1
  have hu : d ∣ 1 := by
    apply p.exactDen
    intro i
    refine ⟨0, ?_⟩
    rw [hz i]
    omega
  have hone := smallMultiple (show 0 < d by omega) (show 0 ≤ (1:Int) ∧ 1 < d by omega) hu
  omega

/-- 要从移位模递推证明的端点数据。x,y 的比例式明确原始分母与 Q 的区别。
    例如 d=6 而 Q=24 时 x=4·z_0，不能直接把 x 认作 z_0。 -/
@[expose] def Endpoint {d : Int} (p : Scaled d) : Prop :=
  ∃ (x y : Nat) (u v : Int),
    (x < 24 ∧ y < 24 ∧ CarryEnd.boundary24 x y 0 u v ∧
      d * Int.ofNat x = 24 * p.z 0 ∧ d * Int.ofNat y = 24 * p.z 1) ∨
    (x < 5 ∧ y < 5 ∧ CarryEnd.boundary5 x y 0 u v ∧
      d * Int.ofNat x = 5 * p.z 0 ∧ d * Int.ofNat y = 5 * p.z 1)

theorem endpointImpossible {d : Int} (hd : 1 < d) (p : Scaled d)
    (h : Endpoint p) : False := by
  obtain ⟨x, y, u, v, hx⟩ := h
  rcases hx with ⟨a, b, e, sx, sy⟩ | ⟨a, b, e, sx, sy⟩
  · obtain ⟨h0, h1⟩ := CarryEnd.terminal24 x y u v a b e
    subst x
    subst y
    change d * 0 = 24 * p.z 0 at sx
    change d * 0 = 24 * p.z 1 at sy
    exact zero_excludes_large_denominator hd p (by omega) (by omega)
  · obtain ⟨h0, h1⟩ := CarryEnd.terminal5 x y u v a b e
    subst x
    subst y
    change d * 0 = 5 * p.z 0 at sx
    change d * 0 = 5 * p.z 1 at sy
    exact zero_excludes_large_denominator hd p (by omega) (by omega)

@[expose] def EndpointSource : Prop :=
  ∀ (d : Int) (p : Scaled d), 1 < d → (d ∣ 24 ∨ d = 5) → Endpoint p

/-- 条件化的总连接。两个来源在此仍是假设，未把它们当成已证引理。 -/
theorem noNontrivial (src : OrbitSource) (ends : EndpointSource)
    (d : Int) (hd : 1 < d) (p : Scaled d)
    (bound : ∃ g : Nat, d ∣ 24 * (5:Int)^g) : False := by
  obtain ⟨g, hg⟩ := bound
  obtain ⟨e, he, hs, ⟨r⟩⟩ := classification src g d hd hg p
  exact endpointImpossible he r (ends e r he hs)

/-! ## 将 OrbitSource 的输入缩成一个首坐标同余

首先证明：若 z 以 t 为周期，则 b 也以 t 为周期。对截距之差 u，
用 3u_i=u_{i-2}+u_{i+2}。一旦出现正项，沿步长 2 或 -2 可以严格增长，
直到 m 步后由周期性回到原点。 -/

private theorem noRise {m : Int} (u : Int → Int) (hm : 0 < m)
    (per : ∀ i, u (i+m) = u i)
    (tri : ∀ i, 3*u i = u (i-2) + u (i+2))
    (i s : Int) (hs : s = 2 ∨ s = -2)
    (hp : 0 < u i) (hu : u i < u (i+s)) : False := by
  have step : ∀ j, 3*u (j+s) = u j + u (j+s+s) := by
    intro j
    have h := tri (j+s)
    rcases hs with he | he
    · rw [show j+s-2=j by omega, show j+s+2=j+s+s by omega] at h
      exact h
    · rw [show j+s+2=j by omega, show j+s-2=j+s+s by omega] at h
      omega
  have grow : ∀ n : Nat, u i ≤ u (i+(n : Int)*s) ∧
      u (i+(n : Int)*s) < u (i+(n : Int)*s+s) := by
    intro n
    induction n with
    | zero =>
      have h0 : i+((0 : Nat) : Int)*s = i := by omega
      rw [h0]
      omega
    | succ n ih =>
      have h := step (i+(n : Int)*s)
      rw [show ((n+1 : Nat) : Int) = (n : Int) + 1 by omega, Int.add_mul,
          Int.one_mul, ← Int.add_assoc i]
      omega
  have g := grow (m-1).toNat
  rcases hs with he | he
  · subst s
    rw [show i+((m-1).toNat : Int)*2+2 = i+m+m by omega, per (i+m), per i] at g
    omega
  · subst s
    have ha := per (i-m)
    have hb := per (i-m-m)
    rw [show i-m+m=i by omega] at ha
    rw [show i-m-m+m=i-m by omega] at hb
    rw [show i+((m-1).toNat : Int)*(-2)+(-2) = i-m-m by omega] at g
    omega

theorem nonpositive {m : Int} (u : Int → Int) (hm : 0 < m)
    (per : ∀ i, u (i+m) = u i)
    (tri : ∀ i, 3*u i = u (i-2) + u (i+2)) (i : Int) : u i ≤ 0 := by
  by_cases hp : 0 < u i
  · have h := tri i
    by_cases h1 : u i < u (i+2)
    · exact False.elim (noRise u hm per tri i 2 (Or.inl rfl) hp h1)
    · have h2 : u i < u (i+(-2)) := by
        rw [show i+(-2)=i-2 by omega]
        omega
      exact False.elim (noRise u hm per tri i (-2) (Or.inr rfl) hp h2)
  · omega

theorem denominator_dvd_zperiod {d : Int} (p : Scaled d) (t : Int)
    (hz : ∀ i, p.z (i+t) = p.z i) : d ∣ t := by
  obtain ⟨m, hm, hper⟩ := p.periodic
  let u := fun i => p.b (i+t) - p.b i
  have hp : ∀ i, u (i+m) = u i := by
    intro i
    dsimp only [u]
    rw [show i+m+t=i+t+m by omega, (hper (i+t)).2, (hper i).2]
  have recu : ∀ i, u i + u (i+1) = u (i+2) := by
    intro i
    have h0 := p.linear i
    have h1 := p.linear (i+t)
    rw [show i+t+1=i+1+t by omega, show i+t+2=i+2+t by omega,
        hz i, hz (i+1)] at h1
    dsimp only [u]
    omega
  have tri : ∀ i, 3*u i = u (i-2) + u (i+2) := by
    intro i
    have e0 := recu (i-2)
    have e1 := recu (i-1)
    have e2 := recu i
    rw [show i-2+1=i-1 by omega, show i-2+2=i by omega] at e0
    rw [show i-1+1=i by omega, show i-1+2=i+1 by omega] at e1
    omega
  apply denominator_dvd_period p t
  intro i
  refine ⟨hz i, ?_⟩
  have hi := nonpositive u hm hp tri i
  have hlo := nonpositive (fun j => -u j) hm
    (by intro j; change -u (j+m) = -u j; rw [hp j])
    (by intro j; change 3 * (-u j) = -u (j-2) + -u (j+2); have h := tri j; omega) i
  change -u i ≤ 0 at hlo
  dsimp only [u] at hi hlo
  omega

private theorem propagate {P : Int → Prop} (step : ∀ i, P i ↔ P (i+1))
    (i : Int) (hi : P i) : ∀ j, P j := by
  have fw : ∀ n : Nat, P (i+(n : Int)) := by
    intro n
    induction n with
    | zero => simpa using hi
    | succ n ih =>
      rw [show i+((n+1 : Nat) : Int) = i+(n : Int)+1 by omega]
      exact (step _).mp ih
  have bw : ∀ n : Nat, P (i-(n : Int)) := by
    intro n
    induction n with
    | zero => simpa using hi
    | succ n ih =>
      apply (step _).mpr
      rw [show i-((n+1 : Nat) : Int)+1 = i-(n : Int) by omega]
      exact ih
  intro j
  by_cases h : i ≤ j
  · have a := fw (j-i).toNat
    rw [show i+((j-i).toNat : Int)=j by omega] at a
    exact a
  · have a := bw (i-j).toNat
    rw [show i-((i-j).toNat : Int)=j by omega] at a
    exact a

@[expose] def delta (t : Int) (z : Int → Int) (i : Int) : Int := z (i+t) - z i

/-- 只用矩阵展开 (6) 的第一行。a 满足 q·a 在 5 主分量上等于
    6·5^g，且在互素分量上为零。不用预设 a 非零。 -/
@[expose] def FirstRow (q t a : Int) (z : Int → Int) : Prop :=
  ∀ i, 5*q ∣ delta t z i - q * (a * (z i + 3*z (i+1)))

private theorem combine {q a r u v x y : Int}
    (hu : 5*q ∣ u - q*(a*x)) (hv : 5*q ∣ v - q*(a*y))
    (he : 5 ∣ x - r*y) : 5*q ∣ u - r*v := by
  obtain ⟨k, hk⟩ := hu
  obtain ⟨l, hl⟩ := hv
  obtain ⟨w, hw⟩ := he
  have h1 : r*v - q*(a*(r*y)) = 5*q*(r*l) := by
    rw [Int.mul_left_comm a r, Int.mul_left_comm q r, Int.mul_left_comm (5*q) r,
        ← Int.mul_sub, hl]
  have h2 : q*(a*x) - q*(a*(r*y)) = 5*q*(a*w) := by
    rw [← Int.mul_sub, ← Int.mul_sub, hw, Int.mul_left_comm a 5,
        Int.mul_left_comm q 5, Int.mul_assoc 5 q]
  refine ⟨k-r*l+a*w, ?_⟩
  rw [Int.mul_add, Int.mul_sub]
  omega

private theorem equalOfDiff {d x y : Int} (hd : 0 < d)
    (hx : 0 ≤ x ∧ x < d) (hy : 0 ≤ y ∧ y < d) (h : d ∣ x-y) : x = y := by
  obtain ⟨k, hk⟩ := h
  exact (uniqueParts (m := 0) (n := k) hd hx hy (by omega)).1

/-- 由首行标量同余导出局部平移条件。非零性通过倒推和分母整除周期得到。 -/
theorem orbit_of_firstRow {q t a : Int} (hq : 0 < q) (hnt : ¬ (5*q ∣ t))
    (p : Scaled (5*q)) (hs : FirstRow q t a p.z) : Orbit q t p.z := by
  have aligned : ∀ i, q ∣ delta t p.z i := by
    intro i
    obtain ⟨k, hk⟩ := hs i
    refine ⟨a * (p.z i + 3*p.z (i+1)) + 5*k, ?_⟩
    rw [Int.mul_add q, Int.mul_left_comm q 5]
    rw [Int.mul_assoc 5 q] at hk
    omega
  have link : ∀ i, 5*q ∣ delta t p.z (i+1) - 3*delta t p.z i := by
    intro i
    apply combine (r := 3) (hs (i+1)) (hs i)
    obtain ⟨k, hk⟩ := p.carry i
    rw [Int.mul_assoc 5 q] at hk
    rw [show i+1+1=i+2 by omega]
    exact ⟨-p.z (i+1) - 3*(q*k), by omega⟩
  have equiv : ∀ i, p.z (i+t) = p.z i ↔ p.z (i+1+t) = p.z (i+1) := by
    intro i
    obtain ⟨k, hk⟩ := link i
    unfold delta at hk
    constructor
    · intro h
      apply equalOfDiff (by omega) (p.bounds _) (p.bounds _)
      exact ⟨k, by omega⟩
    · intro h
      obtain ⟨n, hn⟩ := aligned i
      unfold delta at hn
      have he : q*(-3*n) = q*(5*k) := by
        rw [Int.mul_left_comm q (-3), Int.mul_left_comm q 5]
        rw [Int.mul_assoc 5 q] at hk
        omega
      have hem := cancelPos hq he
      have he5 : n = 5*(-2*k-n) := by omega
      have h5 : n = 5*(n/5) := by omega
      apply equalOfDiff (by omega) (p.bounds _) (p.bounds _)
      refine ⟨n/5, ?_⟩
      calc
        _ = q*n := hn
        _ = q*(5*(n/5)) := congrArg (fun b : Int => q*b) h5
        _ = 5*q*(n/5) := by rw [Int.mul_left_comm q 5, Int.mul_assoc 5 q]
  refine ⟨aligned, ?_, ?_⟩
  · intro i he
    have hp := propagate (P := fun j => p.z (j+t) = p.z j) equiv i he
    exact hnt (denominator_dvd_zperiod p t hp)
  · intro i
    have diff : 5*q ∣ delta t p.z (i+t) - 1*delta t p.z i := by
      apply combine (r := 1) (hs (i+t)) (hs i)
      obtain ⟨k, hk⟩ := link i
      unfold delta at hk
      rw [Int.mul_assoc 5 q] at hk
      rw [show i+t+1=i+1+t by omega]
      exact ⟨2 * (p.z (i+t) - p.z i) + 3 * (q*k), by omega⟩
    obtain ⟨k, hk⟩ := diff
    unfold delta at hk
    exact ⟨k, by omega⟩

@[expose] def FirstRowSource : Prop :=
  ∀ (g : Nat) (q : Int) (p : Scaled (5*q)), 1 < q →
    q ∣ 24 * (5:Int)^g → ¬ (5*q ∣ 24 * (5:Int)^g) →
    ∃ a : Int, FirstRow q (24 * (5:Int)^g) a p.z

theorem source_of_firstRow (src : FirstRowSource) : OrbitSource := by
  intro g q p hq ha hb
  obtain ⟨a, hs⟩ := src g q p hq ha hb
  exact orbit_of_firstRow (by omega) hb p hs

theorem viaFirstRow (src : FirstRowSource) (ends : EndpointSource)
    (d : Int) (hd : 1 < d) (p : Scaled d)
    (bound : ∃ g : Nat, d ∣ 24 * (5:Int)^g) : False :=
  noNontrivial (source_of_firstRow src) ends d hd p bound

/-! ## 不用素数分解的矩阵首行提升

设 T=24·5^g。对任意 q>0、q∣T、任意模 5q 的 Fibonacci 序列 z，证明
  z(i+T) - z(i) + T·(z(i)+3z(i+1)) ≡ 0 (mod 5q)。
常数 24 的底层只用 23 次单步递推。提升时先把二阶差分除以 q，
再把上一层在模 5 上的结论用于这个新序列。
-/

@[expose] def Recurrence (d : Int) (z : Int → Int) : Prop :=
  ∀ i, d ∣ z i + z (i+1) - z (i+2)

@[expose] def PowerLaw (q t : Int) (z : Int → Int) : Prop :=
  ∀ i, 5*q ∣ delta t z i + t*(z i + 3*z (i+1))

private def Rep (d : Int) (z : Int → Int) (n a b : Int) : Prop :=
  ∀ i, d ∣ z (i+n) - (a*z i + b*z (i+1))

private theorem advance {d n a b : Int} {z : Int → Int}
    (h : Recurrence d z) (f : Rep d z n a b) : Rep d z (n+1) b (a+b) := by
  intro i
  obtain ⟨k, hk⟩ := f (i+1)
  obtain ⟨l, hl⟩ := h i
  rw [show i+1+n = i+(n+1) by omega, show i+1+1 = i+2 by omega] at hk
  have hz : b*z (i+2) = b*z i + b*z (i+1) - b*(d*l) := by
    calc
      _ = b*(z i + z (i+1) - d*l) :=
        congrArg (fun w : Int => b*w) (show z (i+2) = z i + z (i+1) - d*l by omega)
      _ = _ := by rw [Int.mul_sub, Int.mul_add]
  refine ⟨k-b*l, ?_⟩
  rw [Int.mul_sub d, Int.mul_left_comm d b, Int.add_mul]
  omega

private theorem base24 {d : Int} {z : Int → Int} (h : Recurrence d z) :
    Rep d z 24 28657 46368 := by
  have h1 : Rep d z 1 0 1 := by
    intro i
    exact ⟨0, by omega⟩
  exact (advance h (advance h (advance h (advance h (advance h (advance h (advance h (advance h (advance h (advance h (advance h (advance h (advance h (advance h (advance h (advance h (advance h (advance h (advance h (advance h (advance h (advance h (advance h h1)))))))))))))))))))))))

private theorem at24 {q : Int} {z : Int → Int} (hq : q ∣ 24)
    (h : Recurrence (5*q) z) : PowerLaw q 24 z := by
  intro i
  obtain ⟨l, hl⟩ := hq
  obtain ⟨k, hk⟩ := base24 h i
  have hmul : 5*q*(l*(239*z i + 387*z (i+1))) = 120*(239*z i + 387*z (i+1)) := by
    rw [Int.mul_assoc 5 q, ← Int.mul_assoc q l, ← hl, ← Int.mul_assoc] <;> rfl
  refine ⟨k+l*(239*z i+387*z (i+1)), ?_⟩
  rw [Int.mul_add (5*q), hmul]
  unfold delta
  omega

private theorem toFirstRow {q t : Int} {z : Int → Int}
    (hq : q ∣ t) (h : PowerLaw q t z) : ∃ a : Int, FirstRow q t a z := by
  obtain ⟨l, hl⟩ := hq
  refine ⟨-l, ?_⟩
  intro i
  obtain ⟨k, hk⟩ := h i
  refine ⟨k, ?_⟩
  rw [Int.neg_mul, Int.mul_neg, ← Int.mul_assoc q l, ← hl]
  omega

private theorem nilOfPower {q t : Int} {z : Int → Int} (ht : q ∣ t)
    (hc : Recurrence (5*q) z) (pow : PowerLaw q t z) :
    ∀ i, 5*q ∣ delta t (delta t z) i := by
  obtain ⟨a, hs⟩ := toFirstRow ht pow
  have link : ∀ i, 5*q ∣ delta t z (i+1) - 3*delta t z i := by
    intro i
    apply combine (r := 3) (hs (i+1)) (hs i)
    obtain ⟨k, hk⟩ := hc i
    rw [Int.mul_assoc 5 q] at hk
    rw [show i+1+1=i+2 by omega]
    exact ⟨-z (i+1) - 3*(q*k), by omega⟩
  intro i
  have diff : 5*q ∣ delta t z (i+t) - 1*delta t z i := by
    apply combine (r := 1) (hs (i+t)) (hs i)
    obtain ⟨k, hk⟩ := link i
    unfold delta at hk
    rw [Int.mul_assoc 5 q] at hk
    rw [show i+t+1=i+1+t by omega]
    exact ⟨2 * (z (i+t) - z i) + 3 * (q*k), by omega⟩
  rw [Int.one_mul] at diff
  exact diff

private theorem deltaRec {d : Int} {z : Int → Int}
    (t : Int) (hc : Recurrence d z) : Recurrence d (delta t z) := by
  intro i
  obtain ⟨k, hk⟩ := hc i
  obtain ⟨l, hl⟩ := hc (i+t)
  rw [show i+t+1=i+1+t by omega, show i+t+2=i+2+t by omega] at hl
  refine ⟨l-k, ?_⟩
  unfold delta
  rw [Int.mul_sub]
  omega

private theorem weaken {q x : Int} (h : 5*q ∣ x) : q ∣ x := by
  obtain ⟨l, hl⟩ := h
  exact ⟨5*l, by rw [Int.mul_left_comm q 5, ← Int.mul_assoc 5 q]; exact hl⟩

private theorem liftStep {q t : Int} {z : Int → Int} (hq : 0 < q)
    (hc : Recurrence (5*q) z)
    (base : ∀ i, q ∣ delta t z i + t*(z i + 3*z (i+1)))
    (nil : ∀ i, q ∣ delta t (delta t z) i)
    (aux : ∀ w : Int → Int, Recurrence 5 w → ∀ i, 5 ∣ delta t (delta t w) i) :
    PowerLaw q (5*t) z := by
  let w := fun i => Classical.choose (nil i)
  have hw : ∀ i, delta t (delta t z) i = q*w i :=
    fun i => Classical.choose_spec (nil i)
  have cw : Recurrence 5 w := by
    intro i
    obtain ⟨k, hk⟩ := deltaRec t (deltaRec t hc) i
    rw [hw i, hw (i+1), hw (i+2)] at hk
    refine ⟨k, cancelPos hq ?_⟩
    rw [Int.mul_sub, Int.mul_add, Int.mul_left_comm q 5, ← Int.mul_assoc 5 q]
    exact hk
  intro i
  obtain ⟨u, hu⟩ := aux w cw i
  obtain ⟨v, hv⟩ := aux w cw (i+t)
  simp only [delta] at hu hv
  have wt : 4*w i + 3*w (i+t) + 2*w (i+t+t) + w (i+t+t+t) =
            5*(2*w (i+t) + 4*u + v) := by omega
  have hm := congrArg (fun b : Int => q*b) wt
  change q*(4*w i + 3*w (i+t) + 2*w (i+t+t) + w (i+t+t+t)) =
         q*(5*(2*w (i+t) + 4*u + v)) at hm
  rw [Int.mul_left_comm q 5] at hm
  simp only [Int.mul_add, Int.mul_left_comm q 4, Int.mul_left_comm q 3,
             Int.mul_left_comm q 2] at hm
  have h0 := hw i
  have h1 := hw (i+t)
  have h2 := hw (i+t+t)
  have h3 := hw (i+t+t+t)
  obtain ⟨k, hk⟩ := base i
  refine ⟨k + (2*w (i+t) + 4*u + v), ?_⟩
  simp only [delta] at h0 h1 h2 h3 hk ⊢
  rw [show i+5*t=i+t+t+t+t+t by omega, Int.mul_assoc 5 t, Int.mul_assoc 5 q]
  simp only [Int.mul_add q, Int.mul_left_comm q 2, Int.mul_left_comm q 4]
  omega

/-- 任意正因子 q∣24·5^g 上的统一矩阵首行同余。 -/
theorem inductiveLaw (g : Nat) :
    ∀ (q : Int), 0 < q → q ∣ 24 * (5:Int)^g →
    ∀ z : Int → Int, Recurrence (5*q) z → PowerLaw q (24 * (5:Int)^g) z := by
  induction g with
  | zero =>
    intro q hq h z hz
    have h24 : q ∣ 24 := by simpa using h
    simpa using at24 h24 hz
  | succ g ih =>
    intro q hq h z hz
    rw [Int.pow_succ, ← Int.mul_assoc, Int.mul_comm (24 * (5:Int)^g) 5] at h ⊢
    let t := 24 * (5:Int)^g
    have aux : ∀ w : Int → Int, Recurrence 5 w → ∀ i, 5 ∣ delta t (delta t w) i := by
      intro w hw i
      have h1 : (1:Int) ∣ t := ⟨t, by omega⟩
      have h5 : Recurrence (5*1) w := hw
      have hpow : PowerLaw 1 t w := ih 1 (by omega) h1 w h5
      exact nilOfPower h1 h5 hpow i
    by_cases ht : q ∣ t
    · have hp : PowerLaw q t z := ih q hq ht z hz
      have hn := nilOfPower ht hz hp
      exact liftStep hq hz (fun i => weaken (hp i)) (fun i => weaken (hn i)) aux
    · obtain ⟨r, er, hr⟩ := removeFive h ht
      subst q
      have hzr : Recurrence (5*r) z := fun i => weaken (hz i)
      have hp : PowerLaw r t z := ih r (by omega) hr z hzr
      have hn := nilOfPower hr hzr hp
      exact liftStep hq hz hp hn aux

theorem firstRowSource_proved : FirstRowSource := by
  intro g q p hq ht _
  exact toFirstRow ht (inductiveLaw g q (by omega) ht p.z p.carry)

theorem orbitSource_proved : OrbitSource := source_of_firstRow firstRowSource_proved

/-- 已消去平移来源假设。只剩起始分母上界和终局端点转写。 -/
theorem classifyBounded (g : Nat) (d : Int) (hd : 1 < d)
    (h : d ∣ 24 * (5:Int)^g) (p : Scaled d) : TerminalExists :=
  classification orbitSource_proved g d hd h p

theorem fromBound (ends : EndpointSource)
    (d : Int) (hd : 1 < d) (p : Scaled d)
    (bound : ∃ g : Nat, d ∣ 24 * (5:Int)^g) : False :=
  noNontrivial orbitSource_proved ends d hd p bound

/-!
## 剩余距离

* classifyBounded 是本文件的分母分类入口。它不要求任何矩阵或轨道假设，
  但必须先从素因子和周期论证给出 d∣24·5^g。上面的
  denominator_dvd_zperiod 已给出 d 整除任一斜率周期，仍需在外部证明
  一般素数的 Fibonacci 矩阵周期上界并排除最大素因子大于 5 的情形。
* fromBound 把上述分类与 CarryEnd.terminal24 和 CarryEnd.terminal5 相接。
  EndpointSource 是随后由 CarryBound 验证的条件，要求对终局周期对产生两个整数端点 u,v，
  而非仅给出初值范围。需证斜率周期分别整除 24 或 20、截距同周期、
  最小非负代表满足 CarryEnd.residue、带权和等于展开后的端点差。
  本文件没有假设整数端点必须为零。
* 从原数列局部长周期块构造 Scaled、非平凡性以及最后的相邻零矛盾仍需外接。
  这里没有将数列主定理、任何推论或 OEIS 根问题声明为已形式化。
-/

end CarryDescent
