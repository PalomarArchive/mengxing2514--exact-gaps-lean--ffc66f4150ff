module

public import Quantitative
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Round

@[expose] public section

/-! Basic scales, signals, supporting congruences and finite prime assignments. -/

section FastBase

open Finset Filter
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed
open scoped ArithmeticFunction
open scoped BigOperators
attribute [local instance] prNZ

structure Layout where
  D : ℕ
  R : ℕ
  u : Fin D → ℕ
  hD : 0 < D
  hD2 : 2 ≤ D
  hR : 32 * (D + 1) ≤ R
  hs : ∀ i, 100000 * D * (2^D)^2 ≤ u i
  hn : ∀ i j, i < j → 16 * (u j + 6) ≤ u i
  hr : ∀ i, D * (u i + 6) ≤ R

structure Scale extends Layout where
  W : ℕ
  l : ℕ
  hl : 1 ≤ l
  hw : 4 * (2^D + D) ≤ W
  hw' : 100 * (2 * R + 4) ≤ W
  hlog : 256 ≤ Real.log W
  small : W^(R-1) ≤ 2^D * l
  slots : D * (2^D*l) ≤ W^R

lemma pay {x w : ℝ} {a m t : ℕ} (hw : 1 ≤ w) (hc : x ≤ w^a)
    (h : a + t ≤ m) : x / w^m ≤ 1 / w^t := by
  have hw' : 0 < w := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hw'.le t))
  rw [←pow_add]
  exact pow_le_pow_right₀ hw h

lemma half_pay {w : ℝ} (hw : 2 ≤ w) (t : ℕ) :
    1 / w^(t+1) + 1 / w^(t+1) ≤ 1 / w^t := by
  have hw' : 0 < w := by linarith
  rw [pow_succ,←add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hw (pow_nonneg hw'.le t)]

namespace Scale
variable (s : Scale)

abbrev I := Fin s.D
abbrev v := 2^s.D
abbrev b := s.v * s.l
def Q := s.W ^ (4*s.R)
def H := (s.W^s.b) ^ (64*s.R)
def N := (s.W^s.b) ^ (128*s.R)
def J := (s.W^s.b) ^ (12*s.R)
def G := (s.W:ℝ)^s.b
def B (i : s.I) := (s.W:ℝ)^(s.u i+6)
def err := 1 / s.G^(10*s.D)

lemma umin (i : s.I) : 16 ≤ s.u i := by
  have hv : 1 ≤ (2^s.D)^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have := Nat.mul_le_mul_left (100000*s.D) hv
  have := s.hs i
  have := s.hD
  omega
lemma bpos : 1 ≤ s.b := Nat.mul_pos (pow_pos (by decide) _) s.hl
lemma wp : 0 < s.W := by have := s.hw'; omega
lemma wp' : 0 < (s.W:ℝ) := by exact_mod_cast s.wp
lemma w2 : 2 ≤ (s.W:ℝ) := by exact_mod_cast (show 2 ≤ s.W by have := s.hw'; omega)
lemma w1 : 1 ≤ (s.W:ℝ) := by exact_mod_cast s.wp
lemma wn : 1 ≤ s.W := s.wp
lemma wg : (s.W:ℝ) ≤ s.G := le_self_pow₀ s.w1 (Nat.ne_of_gt s.bpos)
lemma g2 : 2 ≤ s.G := s.w2.trans s.wg
lemma g1 : 1 ≤ s.G := s.w1.trans s.wg
lemma gp : 0 < s.G := s.wp'.trans_le s.wg
lemma rpos : 0 < s.R := by have := s.hR; omega
lemma qpos : 1 ≤ s.Q := pow_pos s.wp _
lemma err_pos : 0 < s.err := one_div_pos.mpr (pow_pos s.gp _)
lemma cap : (s.D : ℝ)*4 ≤ s.G := by
  apply le_trans _ s.wg
  exact_mod_cast (show s.D * 4 ≤ s.W by linarith [s.hw,Nat.zero_le (2^s.D)])
lemma vmax : (s.v:ℝ) ≤ s.W := by
  exact_mod_cast (show s.v ≤ s.W by have := s.hw; unfold v; omega)

local instance nonemptyI : Nonempty s.I := ⟨⟨0,s.hD⟩⟩
local instance nzH : NeZero s.H := ⟨ne_of_gt (pow_pos (pow_pos s.wp _) _)⟩
local instance nzN : NeZero s.N := ⟨ne_of_gt (pow_pos (pow_pos s.wp _) _)⟩

lemma vk : s.D ≤ s.v := (Nat.lt_two_pow_self).le
lemma hU (i : s.I) : s.u i + 6 ≤ s.R :=
  le_trans (Nat.le_mul_of_pos_left _ s.hD) (s.hr i)
lemma castH : (s.H:ℝ) = s.G^(64*s.R) := by simp [H,G]
lemma castN : (s.N:ℝ) = s.G^(128*s.R) := by simp [N,G]
lemma castJ : (s.J:ℝ) = s.G^(12*s.R) := by simp [J,G]
lemma castQ : (s.Q:ℝ) = (s.W:ℝ)^(4*s.R) := by simp [Q]

lemma B_le (i : s.I) : s.B i ≤ (s.W:ℝ)^s.R :=
  pow_le_pow_right₀ s.w1 (s.hU i)
lemma B_ge (i : s.I) : 2 * (↑(s.W^s.u i : ℕ):ℝ) ≤ s.B i := by
  simp only [B,Nat.cast_pow,pow_add]
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (s.w2.trans (le_self_pow₀ s.w1 (by decide : (6:ℕ) ≠ 0)))
    (by positivity)
lemma B_pos (i : s.I) : 0 < s.B i := pow_pos s.wp' _

lemma defect_est {B : ℝ} (hb : 0 ≤ B) (hb' : B ≤ (s.W:ℝ)^s.R)
    {n t M : ℕ} (hn : 2 * (n:ℝ) ≤ s.G) (ht : t ≤ 2*s.b)
    (hm : s.G^(64*s.R) ≤ (M:ℝ)) :
    defect B s.Q n t M ≤ 1 / s.G^(32*s.R) := by
  have hg := s.gp
  let u := 2 * B^t * (n:ℝ) * (s.Q:ℝ)^t
  have hu : u ≤ s.G^(10*s.R + 1) := by
    calc
      u = 2 * (n:ℝ) * (B^t * (s.Q:ℝ)^t) := by unfold u; ring
      _ ≤ s.G * (((s.W:ℝ)^s.R)^(2*s.b) * ((s.W:ℝ)^(4*s.R))^(2*s.b)) := by
        rw [s.castQ]
        refine mul_le_mul hn (mul_le_mul ?_ ?_ (by positivity) (by positivity)) (by positivity) hg.le
        · exact (pow_le_pow_left₀ hb hb' _).trans
            (pow_le_pow_right₀ (one_le_pow₀ s.w1) ht)
        · exact pow_le_pow_right₀ (one_le_pow₀ s.w1) ht
      _ = _ := by
        unfold G
        simp only [←pow_mul,←pow_add]
        congr 1; ring
  exact le_trans (div_le_div_of_nonneg_left (by positivity)
      (pow_pos hg (64*s.R)) hm : u / (M:ℝ) ≤ _) (pay s.g1 hu (by have := s.rpos; omega))

lemma early_defect {t : ℕ} (ht : t ≤ 2*s.b) :
    defect ((s.W:ℝ)^s.R) s.Q 1 t s.N ≤ 1 / s.G^(32*s.R) := by
  apply s.defect_est (by positivity) le_rfl (by simpa using s.g2) ht
  rw [s.castN]
  exact pow_le_pow_right₀ s.g1 (by omega)

lemma early_est {t : ℕ} (ht : t ≤ 2*s.b) :
    1 / s.G^(32*s.R) + (2:ℝ)^t ≤ s.G^3 := by
  have h1 : 1 / s.G^(32*s.R) ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ s.g1) (pow_nonneg s.gp.le _)
  have h2 : (2:ℝ)^t ≤ s.G^2 := by
    unfold G
    rw [←pow_mul,mul_comm s.b]
    exact (pow_le_pow_left₀ (by norm_num) s.w2 _).trans (pow_le_pow_right₀ s.w1 ht)
  nlinarith only [h1,h2,s.g2,mul_le_mul_of_nonneg_right s.g2 (sq_nonneg s.G)]

end Scale

abbrev Signal := (p : Pr) → Res p → ℝ

def block {A : Type} (f : Signal) (r : A → Pr) (E : Finset A) (x : ℕ) :=
  ∏ a ∈ E, f (r a) x

lemma periodic_block {A : Type} (f : Signal) (r : A → Pr) {E : Finset A} {d : ℕ}
    (h : period r E ∣ d) : Periodic d (block f r E) := by
  intro x k
  refine prod_congr rfl fun a ha => ?_
  apply congrArg (f (r a))
  have hd : (r a).val^2 ∣ d := dvd_trans (dvd_prod_of_mem (fun b => (r b).val^2) ha) h
  have hz : (d : Res (r a)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simp [hz]

lemma expect_attach {α : Type} (t : Finset α) (f : α → ℝ) :
    (𝔼 x ∈ t, f x) = 𝔼 x : t, f x := by
  simp only [expect_eq_sum_div_card, card_univ,Fintype.card_coe]
  rw [← sum_attach t f]; rfl

lemma prod_bound' {A : Type} {E : Finset A} {f : A → ℝ} {B : ℝ} (h : ∀ i ∈ E, |f i| ≤ B) :
    |∏ i ∈ E, f i| ≤ B ^ E.card := by
  rw [abs_prod,←prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) h

lemma mean_abs' {A : Type} {s : Finset A} (hne : s.Nonempty) {f : A → ℝ} {B : ℝ}
    (h : ∀ a ∈ s, |f a| ≤ B) : |𝔼 a ∈ s, f a| ≤ B :=
  (abs_expect_le _ _).trans (expect_le hne h)

lemma card_bands {A I : Type} [Fintype I] [DecidableEq I]
    (j : A → I) (E : Finset A) (n : I → ℕ)
    (h : ∀ i, (E.filter (fun a => j a = i)).card ≤ n i) :
    E.card ≤ ∑ i, n i := by
  have ht := sum_card_fiberwise_eq_card_filter E univ j
  rw [filter_true_of_mem (fun _ _ => mem_univ _)] at ht
  exact ht.ge.trans (sum_le_sum (fun i _ => h i))

structure Rack (s : Scale) (A : Type) [Fintype A] where
  band : A → s.I
  cap : ∀ i, (univ.filter (fun a => band a = i)).card ≤ s.b
  pool : A → Finset Pr
  count : ∀ a, (pool a).card = s.W ^ s.u (band a)
  disj : ∀ a b p, p ∈ pool a → p ∈ pool b → a = b
  small : ∀ a p, p ∈ pool a → p.val^2 ≤ s.Q

namespace Rack
variable {s : Scale} {A : Type} [Fintype A] (r : Rack s A)

def event (f : Signal) (E : Finset A) (x : ℕ) :=
  ∏ a ∈ E, 𝔼 p ∈ r.pool a, f p x

structure Good (f : Signal) : Prop where
  bounded : ∀ a p, p ∈ r.pool a → ∀ z, |f p z| ≤ s.B (r.band a)
  zero : ∀ a p, p ∈ r.pool a → (𝔼 z, f p z) = 0
  l1 : ∀ a p, p ∈ r.pool a → (𝔼 z, |f p z|) ≤ 2

lemma nonempty (a : A) : (r.pool a).Nonempty := by
  rw [← card_pos,r.count]
  exact pow_pos s.wp _

include r in
lemma total : Fintype.card A ≤ s.D * s.b := by
  simpa [Scale.I] using card_bands r.band univ (fun _ => s.b) r.cap

lemma bound {E : Finset A} {i : s.I} (h : ∀ a ∈ E, r.band a = i) : E.card ≤ s.b :=
  le_trans (card_le_card (fun a ha => mem_filter.mpr ⟨mem_univ a,h a ha⟩)) (r.cap i)

def Pick (p : A → Pr) := ∀ a, p a ∈ r.pool a

lemma injective {p : A → Pr} (hp : r.Pick p) : Function.Injective p := by
  intro a b e
  exact r.disj a b (p b) (e ▸ hp a) (hp b)

lemma picked {p : A → Pr} (hp : r.Pick p) (E : Finset A) :
    period p E ≤ s.Q ^ E.card :=
  prod_le_pow_card _ _ _ (fun a _ => r.small a _ (hp a))

lemma expand [DecidableEq A] (f : Signal) (E : Finset A) (x : ℕ) :
    r.event f E x = 𝔼 p ∈ Fintype.piFinset r.pool, block f p E x := by
  let G := fun a (p : Pr) => if a ∈ E then f p x else 1
  have hh (p : A → Pr) : block f p E x = ∏ a, G a (p a) := by
    dsimp [G,block]
    rw [← prod_filter]
    simp
  have ht : r.event f E x = ∏ a, 𝔼 p ∈ r.pool a, G a p := by
    have hg (a : A) : (𝔼 p ∈ r.pool a, G a p) =
        if a ∈ E then (𝔼 p ∈ r.pool a, f p x) else 1 := by
      by_cases ha : a ∈ E
      · simp [G,ha]
      · simp [G,ha,expect_const (r.nonempty a)]
    simp_rw [hg]
    rw [←prod_filter]
    simp [event]
  simp_rw [hh, ht, expect_eq_sum_div_card]
  rw [prod_div_distrib,prod_univ_sum,Fintype.card_piFinset,Nat.cast_prod]

attribute [local instance] Scale.nonemptyI Scale.nzH Scale.nzN
variable [DecidableEq A]

lemma small_sums {p : A → Pr} (hp : r.Pick p) {E : Finset A} (he : E.card ≤ 2*s.b)
    {f : Signal} (hs : ∀ a z, |f (p a) z| ≤ (s.W:ℝ)^s.R) :
    |(𝔼 x : Fin s.N, block f p E x.val) - ∏ a ∈ E, 𝔼 z, f (p a) z| ≤
      1 / s.G^(32*s.R) := by
  exact (deterministic E p (r.injective hp).injOn (by positivity)
    (fun a _ => r.small a _ (hp a)) (fun a => f (p a)) (fun a _ => hs a) s.N).trans
      (s.early_defect he)

lemma light {E : Finset A} (he : E.card ≤ 2*s.b) (hne : E.Nonempty)
    {f : Signal} (hf : r.Good f) :
    |𝔼 x : Fin s.N, r.event f E x.val| ≤ s.err := by
  simp_rw [r.expand]
  rw [expect_comm]
  apply mean_abs' (Fintype.piFinset_nonempty.mpr r.nonempty)
  intro p hp
  have hr : r.Pick p := Fintype.mem_piFinset.mp hp
  have h := r.small_sums hr he (f := f)
    (fun a z => (hf.bounded a _ (hr a) z).trans (s.B_le _))
  obtain ⟨a,ha⟩ := hne
  rw [prod_eq_zero ha (hf.zero a _ (hr a)), sub_zero] at h
  exact h.trans (one_div_le_one_div_of_le (pow_pos s.gp _)
    (pow_le_pow_right₀ s.g1 (by have := s.hR; omega)))

lemma early {p : A → Pr} (hp : r.Pick p) {E : Finset A} (he : E.card ≤ 2*s.b)
    {f : Signal} (hf : r.Good f) :
    (𝔼 x : Fin s.N, |block f p E x.val|) ≤ s.G^3 := by
  let g : Signal := fun q z => |f q z|
  have h := r.small_sums hp he (f := g)
    (fun a z => by
      rw [show |g (p a) z| = |f (p a) z| by simp [g]]
      exact (hf.bounded a _ (hp a) z).trans (s.B_le _))
  simp only [block,abs_prod]
  apply le_trans (le_abs_self _)
  apply le_trans _ (s.early_est he)
  apply abs_total h
  apply prod_bound'
  intro a _
  unfold g
  rw [abs_of_nonneg (expect_nonneg (fun _ _ => abs_nonneg _))]
  exact hf.l1 a _ (hp a)

end Rack
end ExactGaps.Fast
end

end FastBase

section LinearTarget

open Filter

namespace ExactGaps.Fast

/-- Translated covering with a budget linear in the third iterated logarithm. -/
def LinearCover (c : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ y M : ℕ, Odd M → Real.log M ≤ Real.log X / 8 →
    ∀ S : Finset ℕ, (∀ t ∈ S, 0 < t ∧ (t : ℝ) ≤ c * logThree X * Real.log X) →
      (S.card : ℝ) * Real.log (Real.log X) ≤ c * logThree X * Real.log X →
      ∃ n : ℕ, 2 * X + 3 * y < 3 * n ∧ 4 * n < 3 * X + 4 * y ∧ 4 * n ≡ 1 [MOD M] ∧
        ∀ t ∈ S, ∃ q, Inert q ∧ q ∣ n - t ∧ ¬q ^ 2 ∣ n - t

end ExactGaps.Fast

end LinearTarget

section FullRate

open Finset Filter
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed

/-- The logarithmic scale at the full linear covering budget. -/
def fullScale (X : ℝ) : ℝ :=
  Real.log X * logThree X / Real.sqrt (Real.log (logThree X))

end ExactGaps.Fast
end

end FullRate

section KernelDef

open Finset
open scoped ComplexConjugate
noncomputable section
namespace ExactGaps.Fast

def e (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

def K (T : ℕ) (x : ℝ) : ℝ := ‖∑ n ∈ range T, e (n * x)‖ ^ 2 / T

/-- Fourier indices are ordered from `1-T` to `T-1`. -/
def freq {T : ℕ} (j : Fin (2 * T - 1)) : ℤ := (j.val : ℤ) + 1 - T

lemma freq_injective {T : ℕ} : Function.Injective (freq (T := T)) := by
  intro i j hij
  unfold freq at hij
  exact Fin.ext (by omega)

lemma freq_zero_iff {T : ℕ} (j : Fin (2 * T - 1)) :
    freq j = 0 ↔ j.val = T - 1 := by
  unfold freq
  omega

def pairIndex {T : ℕ} (p : Fin T × Fin T) : Fin (2 * T - 1) :=
  ⟨p.1.val + T - 1 - p.2.val, by omega⟩

lemma freq_pairIndex {T : ℕ} (p : Fin T × Fin T) :
    freq (pairIndex p) = (p.1.val : ℤ) - p.2.val := by
  dsimp [freq, pairIndex]
  omega

def pairs (T : ℕ) (j : Fin (2 * T - 1)) : Finset (Fin T × Fin T) :=
  univ.filter fun p => pairIndex p = j

/-- The coefficient counts all ordered pairs with the prescribed difference. -/
def coeff (T : ℕ) (j : Fin (2 * T - 1)) : ℝ := ((pairs T j).card : ℝ) / T

end ExactGaps.Fast
end

end KernelDef

section NearDef

open Finset
noncomputable section
namespace ExactGaps.Fast.Rack
open ExactGaps.Fixed

variable {s : Scale} {A : Type} [Fintype A] (r : Rack s A)

abbrev m (a : A) := s.W ^ s.u (r.band a)

abbrev Modes (T : Finset A) := (a : ↥T) → Fin (2 * r.m a.val - 1)

def Near (T : Finset A) (d : (A → Pr) → ℕ) (p : A → Pr) (t : r.Modes T) : Prop :=
  ∃ b : ℕ, 0 < b ∧ b ≤ s.Q ^ s.b ∧
    (∀ a ∈ T, ∀ q ∈ r.pool a, b.Coprime q.val) ∧
    ∃ z : ℤ, |(∑ a : ↥T, (d p : ℝ) * freq (t a) / (p a.val).val) - z / (b : ℝ)| ≤
      1 / s.G ^ (32 * s.R)

def Z [DecidableEq A] (T : Finset A) (d : (A → Pr) → ℕ) (p : A → Pr) : ℝ := by
  classical
  exact ((univ.filter (r.Near T d p)).card : ℝ)

end ExactGaps.Fast.Rack
end

end NearDef

section FastSupport

open Finset
open scoped BigOperators
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed (Pr Res)
attribute [local instance] ExactGaps.Fixed.prNZ

namespace Rack

variable {s : Scale} {A : Type} [Fintype A] (r : Rack s A)

/-- Outside the listed congruence classes a supported signal has size at most one. -/
structure Supported (f : Signal) (M a : ℕ) : Prop where
  coprime : ∀ i p, p ∈ r.pool i → M.Coprime p.val
  lower : ∀ i p, p ∈ r.pool i → s.W^(s.R+s.u (r.band i)+2) < p.val
  upper : ∀ i p, p ∈ r.pool i → p.val ≤ s.W^(s.R+s.u (r.band i)+4)
  support : ∀ i p, p ∈ r.pool i → ∀ x : ℕ, 1 < |f p (x : Res p)| →
    ∃ t : ℕ, t ≤ s.W^(s.R+1) ∧ a+M*x ≡ t [MOD p.val]

variable {r} {g : Signal} {μ : ℝ} {M a : ℕ}

lemma Supported.centered (hs : r.Supported g M a) (h0 : 0 ≤ μ) (h1 : μ ≤ 1)
    (hg : ∀ i p, p ∈ r.pool i → ∀ z, 0 ≤ g p z ∧ g p z ≤ s.B (r.band i)) :
    r.Supported (fun p z => g p z - μ) M a := by
  refine ⟨hs.coprime, hs.lower, hs.upper, ?_⟩
  intro i p hp x hx
  apply hs.support i p hp x
  have hn := (hg i p hp (x : Res p)).1
  rw [abs_of_nonneg hn]
  rcases lt_abs.mp hx with h | h <;> linarith

end Rack

/-- The distribution estimate used by the matching argument. -/
def Distribution : Prop :=
  ∀ {s : Scale} {A : Type} [Fintype A] [DecidableEq A] (r : Rack s A) (g : Signal)
    {μ : ℝ} {M a : ℕ}, 0 ≤ μ → μ ≤ 1 →
    (∀ i p, p ∈ r.pool i → ∀ z, 0 ≤ g p z ∧ g p z ≤ s.B (r.band i)) →
    (∀ i p, p ∈ r.pool i → (𝔼 z, g p z) = μ) → r.Supported g M a →
    |(𝔼 x : Fin s.N, r.event g univ x.val) - μ ^ Fintype.card A| ≤
      2 ^ Fintype.card A * s.err

end ExactGaps.Fast
end

end FastSupport

section CenterDefs

open Finset
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed
attribute [local instance] prNZ

variable {A V I : Type} [Fintype A] [DecidableEq A] [Fintype V]
    [Fintype I] [DecidableEq I] {P : A → Type}  [∀ a, DecidableEq (P a)]

abbrev Assign (P : A → Type) (V : Type) := (a : A) → V → P a

def used (r : Assign P V) : Finset (Sigma P) :=
  univ.image (fun t : A × V => ⟨t.1, r t.1 t.2⟩)

def denom (q : (a : A) → P a → Pr) (r : Assign P V) : ℕ :=
  period (Sigma.uncurry q) (used r)

def Rare (r ref : Assign P V) : Prop :=
  ∀ a v, (∀ u, r a u = r a v → u = v) → r a v ∈ univ.image (ref a)

def raw (q : (a : A) → P a → Pr) (f : (a : A) → (p : P a) → Res (q a p) → ℝ)
    (r : Assign P V) (d0 : ℕ) (x : A → V → ℕ) (u : ℕ) : ℝ :=
  ∏ a, ∏ v, f a (r a v) ((x a v + d0*u : ℕ) : Res (q a (r a v)))

def testAbs (q : (a : A) → P a → Pr)
    (g : (a : A) → (p : P a) → V → (I → Res (q a p)) → ℝ)
    (r : Assign P V) (z : Model (Sigma.uncurry q) I) : ℝ :=
  ∏ a, ∏ v, g a (r a v) v (z ⟨a, r a v⟩)

lemma denom_pos (q : (a : A) → P a → Pr) (r : Assign P V) : 0 < denom q r :=
  prod_pos fun a _ => pow_pos (q a.1 a.2).property.pos _

lemma denom_le (q : (a : A) → P a → Pr) (r : Assign P V)
    {Q : ℕ} (hQ : 1 ≤ Q) (hsize : ∀ a p, (q a p).val^2 ≤ Q) :
    denom q r ≤ Q ^ (Fintype.card V * Fintype.card A) := by
  unfold denom period
  refine le_trans (prod_le_pow_card _ _ Q (fun t _ => hsize t.1 t.2)) ?_
  apply Nat.pow_le_pow_right hQ
  apply le_trans card_image_le
  simp [Fintype.card_prod,mul_comm]

lemma denom_dvd (q : (a : A) → P a → Pr) (r : Assign P V) (a : A) (v : V) :
    (q a (r a v)).val^2 ∣ denom q r := by
  exact dvd_prod_of_mem (fun t : Sigma P => (q t.1 t.2).val^2)
    (show (⟨a,r a v⟩ : Sigma P) ∈ used r from mem_image.mpr ⟨(a,v),mem_univ _,rfl⟩)

end ExactGaps.Fast
end

end CenterDefs
