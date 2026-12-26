-- Copyright (c) 2026 dIHlHIb. MIT.
import Cap
import Perp

namespace Pivot

-- First-row budget from orthogonality of two directions. Pair the
-- remaining entries of the last and competing columns in l, in order.
theorem rowBudget (a t G E : Int) (l : Terms)
    (g : weight l + a*a = G) (e : norm l + t*t = E) (perp : dot l + a*t = 0) :
    G*(t*t) + E*(a*a) ≤ E*G := by
  have cs : dot l * dot l ≤ weight l * norm l := by
    by_cases h : 0 < weight l
    · exact cauchy l h
    have zero : ∀ s : Terms, weight s ≤ 0 → weight s = 0 ∧ dot s = 0 := by
      intro s
      induction s with
      | nil => simp [dot,weight]
      | cons p s ih =>
        obtain ⟨c,x⟩ := p
        rw [weight,dot]
        intro le
        have := sq c
        obtain ⟨w,d⟩ := ih (by omega)
        have cc : c*c = 0 := by omega
        have z : c = 0 := by
          rcases Int.mul_eq_zero.mp cc with z|z <;> exact z
        simp [z,w,d]
    obtain ⟨w,d⟩ := zero l (by omega)
    simp [d,w]
  rw [show dot l = -(a*t) by omega,Int.neg_mul,Int.mul_neg,Int.neg_neg,
      show a*t*(a*t) = t*t*(a*a) by ac_rfl,
      show weight l = G-a*a by omega,show norm l = E-t*t by omega,
      Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm G E,Int.mul_comm (a*a) E,
      Int.mul_comm (a*a) (t*t)] at cs
  omega

def lastMass (m b : Nat) : Int := energy (modified m b)
def firstSquare (m b : Nat) : Int := ↑(leading m b * leading m b : Nat)

-- Only the remaining columns of S-perp need the first-row budget.
def Competitor (m b : Nat) (v y : Vec) : Prop :=
  InSpan m b v y ∨ (Perp m b v y ∧
    lastMass m b * (v 0*v 0) + (mass v m + mass y b)*firstSquare m b ≤
    (mass v m + mass y b)*lastMass m b)

private theorem compareEntry {G A E t : Int} (pos : 0 < G) (big : 74*G < 100*A)
    (live : 0 < E) (small : 100*(t*t) ≤ 74*E) : G*(t*t) < E*A := by
  have l := Int.mul_le_mul_of_nonneg_left small (Int.le_of_lt pos)
  have r := Int.mul_lt_mul_of_pos_left big live
  rw [Int.mul_left_comm G 100,Int.mul_left_comm G 74,Int.mul_comm G E] at l
  rw [Int.mul_left_comm E 74,Int.mul_left_comm E 100] at r
  omega

def Dominates (m b : Nat) : Prop :=
  ∀ v y, Competitor m b v y → 0 < mass v m + mass y b →
    let E := mass v m + mass y b
    (∀ i, i < m → lastMass m b * (v i*v i) < E*firstSquare m b) ∧
    (∀ i, i < b → lastMass m b * (y i*y i) < E*firstSquare m b)

theorem dominates {m b : Nat} (hm : 2000 ≤ m) (shape : b=m ∨ b=m+1) :
    Dominates m b := by
  obtain ⟨g,_,a⟩ := firstShare hm shape
  have pos : 0 < lastMass m b := by unfold lastMass; omega
  have big : 74*lastMass m b < 100*firstSquare m b := by
    unfold lastMass firstSquare
    omega
  intro v y h live
  rcases h with s|⟨p,row⟩
  · obtain ⟨u,w⟩ := spanColumns hm shape s
    exact ⟨fun i hi => compareEntry pos big live (u i hi),
      fun i hi => compareEntry pos big live (w i hi)⟩
  obtain ⟨u,w⟩ := perpColumns (by omega) shape p
  refine ⟨?_,fun i hi => compareEntry pos big live (w i hi)⟩
  intro i hi
  by_cases z : i=0
  · subst i
    have q := Int.mul_lt_mul_of_pos_left big live
    rw [Int.mul_left_comm _ 74,Int.mul_left_comm _ 100] at q
    have := Int.mul_pos live pos
    omega
  exact compareEntry pos big live (u i (by omega) hi)

-- At every precision the attained input maximum is the leading entry
-- of the specified last direction. The resulting ratio is E/(S a).
theorem allColumns {m b k : Nat} (hk : 0 < k) (hm : 2000 ≤ m) (prec : 42*k ≤ m)
    (shape : b=m ∨ b=m+1) :
    let S := 2^(m+b-1)*4
    let xs := modified m b
    let a := leading m b
    Dominates m b ∧ peak xs = a ∧ 0 < a ∧
      2*k*S*a ≤ 3*k*energy xs+S*a ∧ 3*k*energy xs ≤ 2*k*S*a+S*a := by
  have e := (firstShare hm shape).2.1
  have lo := lower hk prec shape
  have hi := upper hk prec shape
  dsimp only at lo hi
  rw [e] at lo hi
  exact ⟨dominates hm shape,e,lo.1,lo.2,hi⟩

-- Nonzero span example at every order. Take every x_i equal to four.
theorem spanExample {m b : Nat} (hm : 2000 ≤ m) (shape : b=m ∨ b=m+1) :
    ∃ v y, InSpan m b v y ∧ 0 < mass v m + mass y b ∧ Competitor m b v y := by
  let x : Vec := fun _ => 4
  let v : Vec := fun i => 4 - total x i
  let y : Vec := fun _ => 7 - total x m
  have h : InSpan m b v y := by
    refine ⟨x,fun _ _ => rfl,?_⟩
    intro i _
    simp only [x,y]
    omega
  have l := one v (show 0 < m by omega)
  rw [show v 0 = 4 by rfl] at l
  have := positiveMass y b
  have : m ≤ b := by omega
  exact ⟨v,y,h,by omega,Or.inl h⟩

example := @allColumns 2000 2001 47 (by decide) (by decide) (by decide) (by decide)

#print axioms rowBudget
#print axioms dominates
#print axioms allColumns
#print axioms spanExample
end Pivot

namespace Pivot

-- Opposite entries at the two occurrences of h cancel in every
-- first-block dot product. This also tests the first-row condition.
theorem perpExample {m : Nat} (hm : 2000 ≤ m) :
    ∃ v y, Perp m (m+1) v y ∧ 0 < mass v m + mass y (m+1) ∧
      Competitor m (m+1) v y := by
  let v : Vec := fun _ => 0
  let y : Vec := fun i => if i=m then -1 else if i=m/2 then 1 else 0
  have z : ∀ i, total v i = 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => simp [total,ih,v]
  have sum : ∀ i, i ≤ m → total y i = if m/2 < i then 1 else 0 := by
    intro i hi
    induction i with
    | zero => simp [total]
    | succ i ih =>
      rw [total,ih (by omega)]
      unfold y
      repeat' first | omega | split
  have endSum : total y (m+1) = 0 := by
    rw [total,sum m (by omega),if_pos (by omega)]
    simp [y]
  have p : Perp m (m+1) v y := by
    intro i hi
    rw [z,z,endSum]
    simp only [extra,v,y,if_pos rfl,if_neg (show i ≠ m by omega),true_and]
    split <;> omega
  have hi := one y (show m < m+1 by omega)
  rw [show y m = -1 by simp [y]] at hi
  have := positiveMass v m
  have live : 0 < mass v m + mass y (m+1) := by omega
  refine ⟨v,y,p,live,Or.inr ⟨p,?_⟩⟩
  rw [show v 0 = 0 by rfl,Int.zero_mul,Int.mul_zero,Int.zero_add]
  apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt live)
  have q := peakSq (modified m (m+1))
  rw [(firstShare hm (Or.inr rfl : m+1=m ∨ m+1=m+1)).2.1] at q
  unfold firstSquare lastMass
  omega

#print axioms perpExample
end Pivot
