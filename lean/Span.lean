-- Copyright (c) 2026 dIHlHIb. MIT.
import Direction

namespace Pivot

-- Allow one extra coordinate 4u with squared cost at most 1% of E.
theorem short (t E c : Int) (l : Terms) (eq : dot l = c*t)
    (pos : 0 < weight l) (size : 10*weight l ≤ 27*(c*c))
    (budget : 100*(norm l + t*t) ≤ 101*E) : 100*(t*t) ≤ 74*E := by
  have h := cauchy l pos
  rw [eq, show c*t*(c*t) = c*c*(t*t) by ac_rfl] at h
  have n : 0 ≤ norm l := Int.le_of_mul_le_mul_left
    (by rw [Int.mul_zero]; exact Int.le_trans (sq (dot l)) (cauchy l pos)) pos
  have k := Int.mul_le_mul_of_nonneg_right size n
  rw [Int.mul_assoc, Int.mul_assoc 27] at k
  have a : 10*(t*t) ≤ 27*norm l := by
    apply Int.le_of_mul_le_mul_left _ (show 0 < c*c by omega)
    rw [Int.mul_left_comm _ 10, Int.mul_left_comm _ 27]
    omega
  have := sq t
  omega

def Controlled (m b : Nat) (v y : Vec) : Prop :=
  let E := mass v m + mass y b
  (∀ i, i < m → 100*(v i*v i) ≤ 74*E) ∧
  (∀ i, i < b → 100*(y i*y i) ≤ 74*E)

private theorem adjacent (a d e f r E : Int)
    (link : 7*a-7*d = 8*e-4*f+4*r)
    (bound : a*a+d*d+e*e+f*f ≤ E) (small : 100*((4*r)*(4*r)) ≤ E) :
    100*(a*a) ≤ 74*E ∧ 100*(d*d) ≤ 74*E ∧ 100*(e*e) ≤ 74*E := by
  refine ⟨short a E 7 [(7,d),(8,e),(-4,f),(1,4*r)] ?_ ?_ ?_ ?_,
          short d E 7 [(7,a),(-8,e),(4,f),(-1,4*r)] ?_ ?_ ?_ ?_,
          short e E 8 [(7,a),(-7,d),(4,f),(-1,4*r)] ?_ ?_ ?_ ?_⟩
  all_goals simp only [dot,norm,weight]; omega

theorem spanColumns {m b : Nat} (hm : 2000 ≤ m) (shape : b=m ∨ b=m+1)
    {v y : Vec} (s : InSpan m b v y) : Controlled m b v y := by
  obtain ⟨x,hv,hy⟩ := s
  have Y : ∀ i, i < m → 4*y i = 7*x i - 4*total x m := by
    intro i hi
    simpa only [if_pos hi] using hy i (by omega)
  let E := mass v m + mass y b
  have small : 100*((4*total x m)*(4*total x m)) ≤ E := by
    have := smallDrift hm x y Y
    have := grow y (show m ≤ b by omega)
    have := positiveMass v m
    unfold E
    omega
  have step : ∀ i, i+1 < m →
      100*(v i*v i) ≤ 74*E ∧ 100*(v (i+1)*v (i+1)) ≤ 74*E ∧
        100*(y i*y i) ≤ 74*E := by
    intro i hi
    apply adjacent _ _ _ (y (i+1)) _ _ _ _ small
    · rw [hv i (by omega),hv (i+1) hi,total]
      have := Y i (by omega)
      have := Y (i+1) hi
      omega
    · have := two v hi
      have := two y (show i+1 < b by omega)
      unfold E
      omega
  constructor
  · intro i hi
    cases i with
    | zero => exact (step 0 (by omega)).1
    | succ i => exact (step i hi).2.1
  · intro i hi
    by_cases left : i+1 < m
    · exact (step i left).2.2
    by_cases last : i < m
    · have u : total x m = total x i + x i := by
        rw [show m = i+1 by omega,total]
      apply short _ _ 8 [(7,v i),(-1,total x m)]
      · simp only [dot,hv i last]
        have := Y i last
        omega
      · simp only [weight]; omega
      · simp only [weight]; omega
      · have := one v last
        have := one y hi
        have := sq (total x m)
        simp only [norm]
        unfold E at small
        rw [Int.mul_assoc 4, Int.mul_left_comm (total x m) 4] at small
        omega
    · have eq : y i = y (m/2) := by
        have h := hy i hi
        rw [if_neg last] at h
        have := Y (m/2) (by omega)
        omega
      rw [eq]
      exact (step (m/2) (by omega)).2.2

#print axioms short
#print axioms spanColumns
end Pivot
