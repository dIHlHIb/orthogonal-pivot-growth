-- Copyright (c) 2026 dIHlHIb. MIT.
import Std

namespace Pivot

-- A direction is normalized by dividing by the square root of its mass.
abbrev Vec := Nat → Int
def mass (v : Vec) : Nat → Int
  | 0 => 0
  | i+1 => mass v i + v i * v i

theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (a := -x) (b := -x) (by omega) (by omega)
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using this

theorem grow (v : Vec) {i n : Nat} (hi : i ≤ n) : mass v i ≤ mass v n := by
  induction n with
  | zero => rw [show i = 0 by omega]; omega
  | succ n ih =>
    by_cases h : i = n+1
    · rw [h]; omega
    have := ih (by omega)
    have := sq (v n)
    rw [mass]
    omega

theorem positiveMass (v : Vec) (n : Nat) : 0 ≤ mass v n :=
  grow v (Nat.zero_le n)

theorem one (v : Vec) {i n : Nat} (hi : i < n) : v i * v i ≤ mass v n := by
  have h := grow v hi
  rw [mass] at h
  have := positiveMass v i
  omega

theorem two (v : Vec) {i n : Nat} (hi : i+1 < n) :
    v i*v i + v (i+1)*v (i+1) ≤ mass v n := by
  have h := grow v hi
  rw [mass,mass] at h
  have := positiveMass v i
  omega

theorem three (v : Vec) {i n : Nat} (hi : i+2 < n) :
    v i*v i + v (i+1)*v (i+1) + v (i+2)*v (i+2) ≤ mass v n := by
  have h := grow v hi
  rw [mass,mass,mass] at h
  have := positiveMass v i
  omega

-- Lists of (coefficient, coordinate) pairs for short linear forms.
abbrev Terms := List (Int × Int)
def dot : Terms → Int
  | [] => 0
  | (c,x)::l => c*x + dot l
def weight : Terms → Int
  | [] => 0
  | (c,_)::l => c*c + weight l
def norm : Terms → Int
  | [] => 0
  | (_,x)::l => x*x + norm l

private theorem quadratic (a b : Int) (l : Terms) :
    a*b*dot l + a*b*dot l ≤ a*a*weight l + b*b*norm l := by
  induction l with
  | nil => simp [dot,weight,norm]
  | cons p l ih =>
    obtain ⟨c,x⟩ := p
    have h := sq (a*c-b*x)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,
      show a*c*(a*c) = a*a*(c*c) by ac_rfl,
      show b*x*(b*x) = b*b*(x*x) by ac_rfl,
      show a*c*(b*x) = a*b*(c*x) by ac_rfl,
      show b*x*(a*c) = a*b*(c*x) by ac_rfl] at h
    rw [dot,weight,norm,Int.mul_add,Int.mul_add (a*a),Int.mul_add (b*b)]
    omega

theorem cauchy (l : Terms) (pos : 0 < weight l) :
    dot l * dot l ≤ weight l * norm l := by
  have h := quadratic (dot l) (weight l) l
  rw [show dot l * weight l * dot l = weight l * (dot l * dot l) by ac_rfl,
    Int.mul_comm (dot l * dot l), Int.mul_assoc (weight l)] at h
  apply Int.le_of_mul_le_mul_left _ pos
  omega

-- The first m columns span S. v=A x, 4y=7Zx-4u, u=sum x.
def total (x : Vec) : Nat → Int
  | 0 => 0
  | i+1 => total x i + x i

def InSpan (m b : Nat) (v y : Vec) : Prop :=
  ∃ x : Vec, (∀ i, i < m → v i = x i - total x i) ∧
    ∀ i, i < b → 4*y i = 7*x (if i < m then i else m/2) - 4*total x m

private theorem drift (x y : Vec) (u : Int) (n : Nat)
    (hy : ∀ i, i < n → 4*y i = 7*x i - 4*u) :
    2*(n:Int)*(u*u) ≤ 2*mass y n + 7*(total x n * u) := by
  induction n with
  | zero => simp [mass,total]
  | succ n ih =>
    have prev := ih (fun i hi => hy i (by omega))
    have t := congrArg (fun z => z*u) (hy n (by omega))
    change 4*y n*u = (7*x n-4*u)*u at t
    rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc 7, Int.mul_assoc 4 u] at t
    have h := sq (y n + u)
    simp only [Int.add_mul,Int.mul_add,Int.mul_comm u (y n)] at h
    rw [Int.ofNat_succ,Int.mul_add,Int.add_mul, Int.mul_one, mass, total, Int.add_mul]
    omega

theorem smallDrift {m : Nat} (hm : 2000 ≤ m) (x y : Vec)
    (hy : ∀ i, i < m → 4*y i = 7*x i - 4*total x m) :
    100*((4*total x m)*(4*total x m)) ≤ mass y m := by
  have h := drift x y (total x m) m hy
  have := sq (total x m)
  have k := Int.mul_le_mul_of_nonneg_right (show (4000:Int) ≤ 2*(m:Int) by omega)
    (sq (total x m))
  rw [Int.mul_assoc 4, Int.mul_left_comm (total x m) 4]
  omega

#print axioms cauchy
#print axioms smallDrift
end Pivot
