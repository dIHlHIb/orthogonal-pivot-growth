-- Copyright (c) 2026 dIHlHIb. MIT.
import Std

namespace Pivot

-- Entries are |γ_j| in units of 1/t. The index s starts at 1
-- on the last entry and doubles at every step to the left.
inductive Row (t : Nat) : Nat → List Nat → Prop where
  | last : Row t 1 [t]
  | step {s x xs} : Row t s xs → x ≤ xs.sum → Row t (s+s) (x :: xs)

def energy : List Nat → Nat
  | [] => 0
  | x :: xs => x*x + energy xs

def peak : List Nat → Nat
  | [] => 0
  | x :: xs => max x (peak xs)

theorem scale {t s : Nat} {xs : List Nat} (h : Row t s xs) :
    2*s = 2^xs.length := by
  induction h with
  | last => simp
  | step _ _ ih => rw [List.length_cons, Nat.pow_succ, ← ih]; omega

theorem sizes {t s : Nat} {xs : List Nat} (h : Row t s xs) :
    xs.sum ≤ s*t ∧ 3*energy xs ≤ (s*t)*(s*t)+2*(t*t) := by
  induction h with
  | last => simp [energy]; omega
  | @step k x ys _ hx ih =>
    have bound := Nat.le_trans hx ih.1
    have sq := Nat.mul_le_mul bound bound
    rw [List.sum_cons, energy, Nat.add_mul k, Nat.add_mul, Nat.mul_add (k*t)]
    omega

private theorem peakSum (xs : List Nat) : peak xs ≤ xs.sum := by
  induction xs with
  | nil => simp [peak]
  | cons x xs ih => rw [peak,List.sum_cons]; omega

private theorem energySum (xs : List Nat) : energy xs ≤ peak xs * xs.sum := by
  induction xs with
  | nil => simp [energy]
  | cons x xs ih =>
    rw [energy, peak, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right x (Nat.le_max_left _ _))
      (Nat.le_trans ih (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)))

-- Equivalent to (b-a)(d-c) ≥ 0, with no subtraction of naturals.
private theorem rectangle {a b c d : Nat} (h : a ≤ b) (k : c ≤ d) :
    a*d+b*c ≤ a*c+b*d := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  have := Nat.mul_le_mul_left u k
  rw [Nat.add_mul,Nat.add_mul]
  omega

-- K = st/2. For the large-peak branch the remaining difference
-- factors as (K-M)(3KM-K²-2t²).
private theorem large (K M t E : Nat) (hK : 4*t ≤ K) (hm : M ≤ K)
    (big : 2*K ≤ 5*M) (he : 3*E ≤ 3*(M*M) + K*K + 2*(t*t)) :
    3*(K+K)*E ≤ (2*((K+K)*(K+K))+4*(t*t))*M := by
  have h₁ := Nat.mul_le_mul_left K big
  have h₂ := Nat.mul_le_mul hK hK
  have h₃ := Nat.mul_le_mul_left K he
  have bound : K*K+t*t+t*t ≤ K*M+K*M+K*M := by
    rw [Nat.mul_left_comm K 2, Nat.mul_left_comm K 5] at h₁
    rw [Nat.mul_assoc, Nat.mul_left_comm t 4] at h₂
    omega
  have h := rectangle hm bound
  simp only [show (2:Nat) = 1+1 from rfl, show (3:Nat) = 1+1+1 from rfl,
    show (4:Nat) = 1+1+1+1 from rfl, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at h h₃ ⊢
  omega

private theorem small (S M t E : Nat) (low : 3*E ≤ 2*(S*M)) :
    3*S*E ≤ (2*(S*S)+4*(t*t))*M := by
  have a := Nat.mul_le_mul_left S low
  rw [Nat.mul_left_comm S 3, Nat.mul_left_comm S 2, ← Nat.mul_assoc S S] at a
  rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 3]
  omega

-- Lemma 2, in cross-multiplied form. Divide by 3 (st)² M
-- to bound energy / (st M) by 2/3 + 4/(3s²).
theorem cap {t s : Nat} {xs : List Nat} (_ht : 0 < t) (h : Row t s xs)
    (hn : 5 ≤ xs.length) :
    3*(s*t)*energy xs ≤ (2*((s*t)*(s*t))+4*(t*t))*peak xs := by
  have sc := scale h
  have hs : 16 ≤ s := by
    have : 2^5 ≤ 2^xs.length := Nat.pow_le_pow_right (by decide) hn
    omega
  cases h with
  | last => simp at hn
  | @step k x ys tail hx =>
    obtain ⟨sum,sq⟩ := sizes tail
    have pm : peak (x::ys) ≤ k*t := by
      rw [peak]
      have := peakSum ys
      omega
    by_cases big : 2*(k*t) ≤ 5*peak (x::ys)
    · rw [Nat.add_mul k]
      apply large _ _ _ _ (Nat.mul_le_mul_right t (by omega)) pm big
      have a : x ≤ peak (x::ys) := Nat.le_max_left _ _
      have := Nat.mul_le_mul a a
      rw [energy]
      omega
    · apply small
      have mass : 3*(x::ys).sum ≤ 2*((k+k)*t) := by
        cases tail with
        | last => omega
        | @step j y zs rest _ =>
          have sum' := (sizes rest).1
          simp only [List.sum_cons, peak, Nat.add_mul] at big ⊢
          omega
      have b := Nat.mul_le_mul_left (peak (x::ys)) mass
      rw [Nat.mul_left_comm _ 3, Nat.mul_left_comm _ 2, Nat.mul_comm (peak _) ((k+k)*t)] at b
      have := energySum (x::ys)
      omega

#print axioms scale
#print axioms sizes
#print axioms cap
end Pivot

namespace Pivot

-- A_{n+1}^{-1}, last row. This saturates the row estimate, even
-- though the maximum over all columns of Q may spoil equality for P.
def baseline (t : Nat) : Nat → List Nat
  | 0 => [t]
  | n+1 => (baseline t n).sum :: baseline t n

theorem exactRow (t n : Nat) :
    Row t (2^n) (baseline t n) ∧
    (baseline t n).length = n+1 ∧ (baseline t n).sum = 2^n*t ∧
    3*energy (baseline t n) = (2^n*t)*(2^n*t)+2*(t*t) := by
  induction n with
  | zero => simp [baseline, Row.last, energy]; omega
  | succ n ih =>
    obtain ⟨hr,hl,hm,he⟩ := ih
    rw [baseline, Nat.pow_succ, Nat.mul_two]
    refine ⟨Row.step hr (Nat.le_refl _), by simp [hl], ?_, ?_⟩
    · rw [List.sum_cons, hm, Nat.add_mul]
    · rw [energy, hm, Nat.add_mul, Nat.add_mul, Nat.mul_add (2^n*t)]
      omega

theorem sharp (t n : Nat) :
    let S := 2^(n+1)*t
    let xs := baseline t (n+1)
    3*S*energy xs = (2*(S*S)+4*(t*t))*peak xs := by
  have e := (exactRow t (n+1)).2.2.2
  have b : 2*peak (baseline t (n+1)) = 2^(n+1)*t := by
    rw [baseline, peak, Nat.max_eq_left (peakSum _), (exactRow t n).2.2.1,
      Nat.pow_succ, Nat.mul_two, Nat.add_mul, Nat.two_mul]
  dsimp only
  rw [Nat.mul_assoc, Nat.mul_left_comm, e]
  generalize 2^(n+1)*t = S at b ⊢
  rw [← b]
  simp only [show (2:Nat) = 1+1 from rfl, show (4:Nat) = 1+1+1+1 from rfl,
    Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  omega

theorem orderFive : Row 1 16 [8,4,2,1,1] :=
  (exactRow 1 4).1
example : 3*(16*1)*energy [8,4,2,1,1] ≤ (2*((16*1)*(16*1))+4*(1*1))*peak [8,4,2,1,1] :=
  cap (by decide) orderFive (by decide)

#print axioms exactRow
#print axioms sharp
#print axioms orderFive
end Pivot
namespace Pivot

-- Zero-based (i,j) of A⁻¹. The diagonal also gives 2^0.
def inv (i j : Nat) := if j ≤ i then 2^(i-j-1) else 0

-- Sum through the first r rows of the identity part of Z.
def convolution (b j : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => convolution b j i + inv (b-1) i * inv i j

-- Four times the loss in coordinate j, extended by zero on the right.
def loss (m b j : Nat) :=
  7 * (convolution b j m + (if b = m+1 then inv (m/2) j else 0))

def budget (m b : Nat) := 7*((m+1)*2^(b-1))

private theorem invBound (i j : Nat) : inv i j ≤ 2^(i-j) := by
  unfold inv
  split
  · apply Nat.pow_le_pow_right (by decide)
    omega
  · exact Nat.zero_le _

private theorem convBound (b j r : Nat) (hr : r ≤ b) :
    convolution b j r ≤ r*2^(b-1) := by
  induction r with
  | zero => simp [convolution]
  | succ i ih =>
    rw [convolution, Nat.succ_mul]
    apply Nat.add_le_add (ih (by omega))
    apply Nat.le_trans (Nat.mul_le_mul (invBound (b-1) i) (invBound i j))
    rw [← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega

theorem lossBound {m b : Nat} (shape : b=m ∨ b=m+1) (j : Nat) :
    loss m b j ≤ budget m b := by
  unfold loss budget
  apply Nat.mul_le_mul_left
  rw [Nat.succ_mul]
  apply Nat.add_le_add (convBound b j m (by omega))
  split
  · apply Nat.le_trans (invBound _ _)
    apply Nat.pow_le_pow_right (by decide)
    omega
  · exact Nat.zero_le _

def change (f : Nat → Nat) (j : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => ((x-f j)+(f j-x)) :: change f (j+1) xs

-- 4 |γ| from the displayed inverse-block formula, n = m+b.
def modified (m b : Nat) :=
  change (loss m b) 0 (baseline 4 (m+b-1))

private theorem retained {f : Nat → Nat} {D : Nat} (h : ∀ j, f j ≤ D)
    (xs : List Nat) (j : Nat) :
    energy xs ≤ energy (change f j xs)+2*(D*xs.sum) ∧
    peak (change f j xs) ≤ max (peak xs) D := by
  induction xs generalizing j with
  | nil => simp [energy,change,peak]
  | cons x xs ih =>
    obtain ⟨he,hp⟩ := ih (j+1)
    have hd := h j
    let y := x-f j+(f j-x)
    have a : x ≤ y+D := by unfold y; omega
    have b : y ≤ max x D := by unfold y; omega
    have c : x*x ≤ y*y + 2*(D*x) := by
      by_cases xy : x ≤ y
      · have := Nat.mul_le_mul xy xy
        omega
      · have l := Nat.mul_le_mul_left x a
        have r := Nat.mul_le_mul_right y a
        rw [Nat.mul_add, Nat.mul_comm x D] at l
        rw [Nat.add_mul] at r
        have u := Nat.mul_le_mul_left D (Nat.le_of_not_ge xy)
        omega
    rw [energy,change,energy,List.sum_cons,Nat.mul_add D,peak,peak]
    change x*x + energy xs ≤ y*y + energy (change f (j+1) xs) + _ ∧
      max y (peak (change f (j+1) xs)) ≤ _
    omega

private theorem exponential (m : Nat) (hm : 4 ≤ m) : m*m ≤ 2^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases k : m = 3
    · subst m; decide
    have e := ih (by omega)
    have l := Nat.mul_le_mul_right m (show 3 ≤ m by omega)
    rw [Nat.succ_mul, Nat.mul_succ, Nat.pow_succ]
    omega

theorem enough {k m b : Nat} (hk : 0 < k) (hm : 42*k ≤ m) (hb : 0 < b) :
    12*k*budget m b ≤ 2^(m+b-1)*4 := by
  have a := Nat.mul_le_mul hm (show m+1 ≤ 2*m by omega)
  rw [Nat.mul_assoc 42, Nat.mul_left_comm m 2] at a
  have e := exponential m (by omega)
  have c : 84*(k*(m+1)) ≤ 4*2^m := by omega
  have v := Nat.mul_le_mul_right (2^(b-1)) c
  rw [show m+b-1 = m+(b-1) by omega, Nat.pow_add]
  unfold budget
  rw [← Nat.mul_assoc 7, ← Nat.mul_assoc, Nat.mul_assoc 12, Nat.mul_left_comm k 7,
    ← Nat.mul_assoc 12, Nat.mul_comm _ 4, ← Nat.mul_assoc]
  rw [Nat.mul_assoc (12*7) k (m+1), ← Nat.mul_assoc 4]
  exact v

private theorem approach (S M E D k : Nat) (hk : 0 < k) (hs : 0 < S)
    (e : S*S ≤ 3*E+6*(D*S)) (h : 2*M ≤ S) (d : 12*k*D ≤ S) :
    0 < E ∧ 2*k*S*M ≤ 3*k*E+S*M := by
  have a := Nat.mul_le_mul_left k e
  have b := Nat.mul_le_mul_right S d
  have l := Nat.mul_le_mul_right S hk
  rw [Nat.mul_add, Nat.mul_left_comm k 3, Nat.mul_left_comm k 6] at a
  rw [Nat.mul_assoc, Nat.mul_assoc 12] at b
  have r := rectangle h (show S ≤ 2*(k*S) by omega)
  rw [Nat.mul_assoc 2, Nat.mul_assoc 2, Nat.mul_assoc 3]
  rw [Nat.mul_assoc 2 M, Nat.mul_left_comm M 2, Nat.mul_left_comm S 2,
    Nat.mul_assoc 2 M, Nat.mul_comm M S, Nat.mul_comm M (k*S),
    Nat.mul_left_comm S k, Nat.mul_assoc k S M] at r
  have := Nat.mul_pos hs hs
  have l₂ := Nat.mul_le_mul_right (S*S) hk
  rw [Nat.mul_assoc k S M]
  constructor
  · by_cases z : E = 0
    · rw [z,Nat.mul_zero] at a
      omega
    · omega
  · omega

-- At every precision k, for both order parities. After division by
-- 3 k S M the lower bound is 2/3 - 1/(3k) for the last-column ratio.
theorem lower {m b k : Nat} (hk : 0 < k) (hm : 42*k ≤ m) (shape : b=m ∨ b=m+1) :
    let S := 2^(m+b-1)*4
    let xs := modified m b
    0 < peak xs ∧ 2*k*S*peak xs ≤ 3*k*energy xs+S*peak xs := by
  let S := 2^(m+b-1)*4
  have hs : 0 < S := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
  have d := enough hk hm (show 0 < b by omega)
  have i := Nat.mul_le_mul_right (budget m b) (show 2 ≤ 12*k by omega)
  obtain ⟨_,_,sum,e⟩ := exactRow 4 (m+b-1)
  obtain ⟨l,p⟩ := retained (lossBound shape) (baseline 4 (m+b-1)) 0
  rw [sum] at l
  have a : 2*peak (baseline 4 (m+b-1)) = S := by
    unfold S
    rw [show m+b-1 = (m+b-2)+1 by omega, baseline, peak, Nat.max_eq_left (peakSum _),
      (exactRow 4 (m+b-2)).2.2.1, Nat.pow_succ, Nat.mul_two, Nat.add_mul, Nat.two_mul]
  unfold S at a
  have ans := approach S (peak (modified m b)) (energy (modified m b)) (budget m b) k hk hs
    (by unfold modified S; omega) (by unfold modified S; omega) d
  have ee := energySum (modified m b)
  refine ⟨?_, ans.2⟩
  by_cases z : peak (modified m b) = 0
  · rw [z, Nat.zero_mul] at ee
    have := ans.1
    omega
  · omega

#print axioms lossBound
#print axioms enough
#print axioms lower
end Pivot

namespace Pivot

-- Sharpen the entrywise perturbation estimate by retaining the column.
private theorem localConv (b j r : Nat) (hr : r ≤ b) :
    convolution b j r ≤ r*2^(b-1-j) := by
  induction r with
  | zero => simp [convolution]
  | succ i ih =>
    rw [convolution,Nat.succ_mul]
    apply Nat.add_le_add (ih (by omega))
    by_cases h : j ≤ i
    · apply Nat.le_trans (Nat.mul_le_mul (invBound (b-1) i) (invBound i j))
      rw [← Nat.pow_add]
      apply Nat.pow_le_pow_right (by decide)
      omega
    · have z : inv i j = 0 := if_neg h
      rw [z,Nat.mul_zero]
      exact Nat.zero_le _

private theorem rightBlock (m b j : Nat) (hm : 6 ≤ m) (hj : m ≤ j) :
    loss m b j = 0 := by
  have z : ∀ r : Nat, r ≤ j → convolution b j r = 0 := by
    intro r hr
    induction r with
    | zero => rfl
    | succ i ih =>
      have v : inv i j = 0 := if_neg (by omega)
      rw [convolution,ih (by omega),v,Nat.mul_zero]
  have v : inv (m/2) j = 0 := if_neg (by omega)
  simp [loss,z m hj,v]

private theorem decay (m : Nat) (hm : 6 ≤ m) : 7*(m+1) ≤ 4*2^(m-1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m=5
    · subst m; decide
    have e := ih (by omega)
    rw [show m+1-1 = m-1+1 by omega, Nat.pow_succ]
    omega

theorem localLoss (m b j n : Nat) (hm : 6 ≤ m) (shape : b=m ∨ b=m+1)
    (h : j+n+1 = m+b-1) : loss m b j ≤ 2^n*4 := by
  by_cases hj : m ≤ j
  · rw [rightBlock _ _ _ hm hj]; exact Nat.zero_le _
  have a : loss m b j ≤ 7*((m+1)*2^(b-1-j)) := by
    unfold loss
    apply Nat.mul_le_mul_left
    rw [Nat.succ_mul]
    apply Nat.add_le_add (localConv b j m (by omega))
    split
    · apply Nat.le_trans (invBound _ _)
      apply Nat.pow_le_pow_right (by decide)
      omega
    · exact Nat.zero_le _
  apply Nat.le_trans a
  rw [show n = m-1+(b-1-j) by omega, Nat.pow_add, Nat.mul_comm _ 4, ← Nat.mul_assoc,
      ← Nat.mul_assoc 4]
  exact Nat.mul_le_mul_right _ (decay m hm)

private theorem noIncrease {m b : Nat} (hm : 6 ≤ m) (shape : b=m ∨ b=m+1)
    (j n : Nat) (h : j+n = m+b-1) :
    energy (change (loss m b) j (baseline 4 n)) ≤ energy (baseline 4 n) := by
  induction n generalizing j with
  | zero => simp [baseline,change,rightBlock m b j hm (by omega),energy]
  | succ n ih =>
    have hx := localLoss m b j n hm shape (by omega)
    rw [baseline, change, energy, energy, (exactRow 4 n).2.2.1]
    apply Nat.add_le_add _ (ih (j+1) (by omega))
    exact Nat.mul_le_mul (by omega) (by omega)

private theorem upperArithmetic (S D M k E : Nat) (hk : 0 < k) (hd : 7 ≤ D)
    (h : 12*k*D ≤ S) (hp : S ≤ 2*M+2*D) (he : 3*E ≤ S*S+32) :
    3*k*E ≤ 2*k*S*M+S*M := by
  have d := Nat.mul_le_mul_right D (show 12 ≤ 12*k by omega)
  have l := Nat.mul_le_mul_left S hp
  have v := Nat.mul_le_mul_left D (show 5*S ≤ 12*M by omega)
  have w := Nat.mul_le_mul hd (show 12 ≤ S by omega)
  rw [Nat.mul_add, Nat.mul_left_comm S 2, Nat.mul_left_comm S 2] at l
  rw [Nat.mul_left_comm D 5, Nat.mul_left_comm D 12, Nat.mul_comm D S] at v
  rw [Nat.mul_comm D S] at w
  have e : 3*E ≤ 2*(S*M)+6*(D*M) := by omega
  have r := Nat.mul_le_mul_left k e
  have a := Nat.mul_le_mul_right M h
  rw [Nat.mul_add, Nat.mul_left_comm k 3, Nat.mul_left_comm k 2, Nat.mul_left_comm k 6] at r
  rw [Nat.mul_assoc, Nat.mul_assoc] at a
  rw [Nat.mul_assoc 3, Nat.mul_assoc 2, Nat.mul_assoc 2, Nat.mul_assoc k S M]
  omega

theorem upper {m b k : Nat} (hk : 0 < k) (hm : 42*k ≤ m) (shape : b=m ∨ b=m+1) :
    let S := 2^(m+b-1)*4
    let xs := modified m b
    3*k*energy xs ≤ 2*k*S*peak xs+S*peak xs := by
  have h := enough hk hm (show 0 < b by omega)
  have a := noIncrease (m := m) (by omega) shape 0 (m+b-1) (by omega)
  have e := (exactRow 4 (m+b-1)).2.2.2
  have d : 7 ≤ budget m b := by
    unfold budget
    exact Nat.mul_le_mul_left 7 (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide)))
  dsimp only [modified]
  apply upperArithmetic _ _ _ _ _ hk d h _ (by omega)
  have l := lossBound shape 0
  rw [show m+b-1 = (m+b-2)+1 by omega, baseline, change, peak,
    (exactRow 4 (m+b-2)).2.2.1, Nat.pow_succ, Nat.mul_two, Nat.add_mul]
  omega

-- Both shapes at the first order allowed by the precision estimate.
example := @lower 42 42 1 (by decide) (by decide) (by decide)
example := @upper 42 43 1 (by decide) (by decide) (by decide)

#print axioms localLoss
#print axioms upper
end Pivot

namespace Pivot

-- Last-column calculation only. Truncate squared normalized ratio to
-- nine digits. No assumptions about the other columns enter these tests.
def RowDigits (n digits : Nat) : Prop :=
  let xs := modified (n/2) (n-n/2)
  let u := energy xs
  let v := 2^(n-1)*4*peak xs
  0 < v ∧ digits*(v*v) ≤ 10^9*(u*u) ∧ 10^9*(u*u) < (digits+1)*(v*v)

instance (n digits : Nat) : Decidable (RowDigits n digits) := by
  dsimp only [RowDigits]
  infer_instance

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
theorem table :
    RowDigits 12 359878116 ∧ RowDigits 13 368091922 ∧
    RowDigits 24 441916243 ∧ RowDigits 25 442099690 ∧
    RowDigits 40 444428620 ∧ RowDigits 41 444429360 ∧
    RowDigits 64 444444438 ∧ RowDigits 65 444444438 := by
  repeat' apply And.intro
  all_goals decide +kernel

#print axioms table
end Pivot

namespace Pivot

-- The first entry alone will dominate the other columns.
def leading (m b : Nat) := (modified m b).headD 0

theorem peakSq (xs : List Nat) : peak xs * peak xs ≤ energy xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [peak,energy]
    cases Nat.le_total x (peak xs) with
    | inl h => rw [Nat.max_eq_right h]; omega
    | inr h => rw [Nat.max_eq_left h]; omega

private theorem firstArithmetic (S D A E : Nat) (d : 0 < D) (h : 480*D ≤ S)
    (hp : S ≤ 2*A+2*D) (he : 3*E ≤ S*S+32) :
    0 < A ∧ 74*E < 100*(A*A) := by
  have near : 100*S ≤ 201*A := by omega
  have a := Nat.mul_le_mul near near
  rw [Nat.mul_assoc, Nat.mul_left_comm S 100, Nat.mul_assoc 201, Nat.mul_left_comm A 201] at a
  have t := Nat.mul_le_mul (show 200 ≤ A by omega) (show 200 ≤ A by omega)
  omega

theorem firstShare {m b : Nat} (hm : 2000 ≤ m) (shape : b=m ∨ b=m+1) :
    let xs := modified m b
    let a := leading m b
    0 < energy xs ∧ peak xs = a ∧ 74*energy xs < 100*(a*a) := by
  have h := enough (k := 40) (by decide) (show 42*40 ≤ m by omega)
    (show 0 < b by omega)
  have d : 0 < budget m b :=
    Nat.mul_pos (by decide) (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide)))
  have u := noIncrease (m := m) (by omega) shape 0 (m+b-1) (by omega)
  have e := (exactRow 4 (m+b-1)).2.2.2
  have hp : 2^(m+b-1)*4 ≤ 2*leading m b+2*budget m b := by
    have l := lossBound shape 0
    unfold leading modified
    rw [show m+b-1 = (m+b-2)+1 by omega, baseline, change, List.headD_cons,
      (exactRow 4 (m+b-2)).2.2.1, Nat.pow_succ, Nat.mul_two, Nat.add_mul]
    omega
  have t := firstArithmetic _ _ _ (energy (modified m b)) d h hp (by unfold modified; omega)
  dsimp only [leading,modified] at t ⊢
  generalize change (loss m b) 0 (baseline 4 (m+b-1)) = xs at t ⊢
  cases xs with
  | nil => simp at t
  | cons x xs =>
    rw [List.headD_cons,energy] at t
    rw [List.headD_cons,energy,peak]
    have := Nat.mul_pos t.1 t.1
    have hle : peak xs ≤ x := by
      apply Nat.le_of_not_gt
      intro hc
      have hh := Nat.mul_le_mul (show x ≤ peak xs by omega) (show x ≤ peak xs by omega)
      have := peakSq xs
      omega
    rw [Nat.max_eq_left hle]
    omega

#print axioms firstShare
end Pivot
