module

public import Erdos222.Foundation

@[expose] public section

/-! Frequency recovery on an initial segment and a second moment for the number of close frequencies. -/

section FreqRecover

open Finset
noncomputable section
namespace ExactGaps.Fast

/-! With denominators pᵉ, a nonzero residue modulo pᵉ need not be a unit.
After correcting for two rational translates, the short arc forces exact
equality. Isolating one slot then detects both its prime and its residue. -/

private def Clears (d : ℕ) (y : ℝ) : Prop := ∃ t : ℤ, (d : ℝ) * y = t

private lemma Clears.sub {d f : ℕ} {y u : ℝ} (hy : Clears d y) (hu : Clears f u) :
    Clears (d * f) (y - u) := by
  obtain ⟨t, ht⟩ := hy
  obtain ⟨v, hv⟩ := hu
  refine ⟨f * t - d * v, ?_⟩
  push_cast
  rw [← ht, ← hv]
  ring

private lemma clears_div {d : ℕ} (hd : 0 < d) (z : ℤ) : Clears d ((z : ℝ) / d) := by
  exact ⟨z, mul_div_cancel₀ _ (by positivity)⟩

private lemma clears_sum {A : Type*} (s : Finset A) {p : A → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (a e : ℕ) (m : A → ℤ) :
    Clears (∏ i ∈ s, p i ^ e) (∑ i ∈ s, (a : ℝ) * m i / (p i : ℝ)^e) := by
  classical
  refine ⟨∑ i ∈ s, ((∏ j ∈ s.erase i, p j ^ e : ℕ) : ℤ) * a * m i, ?_⟩
  rw [mul_sum, Int.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  have hn : (p i : ℝ) ≠ 0 := by exact_mod_cast (hp i).ne_zero
  rw [← s.prod_erase_mul (fun j => p j ^ e) hi]
  push_cast
  field_simp

private lemma Clears.small {d : ℕ} {y δ : ℝ} (h : Clears d y)
    (hd : 0 < d) (hy : |y| ≤ δ) (hlim : δ * d < 1) : y = 0 := by
  obtain ⟨t, ht⟩ := h
  have hpos : 0 < (d : ℝ) := by positivity
  have hb : |(t : ℝ)| < 1 := by
    rw [← ht, abs_mul, abs_of_pos hpos, mul_comm]
    exact (mul_le_mul_of_nonneg_right hy hpos.le).trans_lt hlim
  have ht0 := Int.abs_lt_one_iff.mp (show |t| < 1 by exact_mod_cast hb)
  rw [ht0, Int.cast_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_left hpos.ne'

private lemma Clears.extract {p a e d : ℕ} {m : ℤ} (hp : Nat.Prime p)
    (ha : a.Coprime p) (hd : p.Coprime d)
    (h : Clears d ((a : ℝ) * m / (p : ℝ)^e)) : (p : ℤ)^e ∣ m := by
  obtain ⟨t, ht⟩ := h
  have hn : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [mul_div_assoc', ← mul_assoc, div_eq_iff (by positivity), mul_comm (t : ℝ)] at ht
  have hc := ((hd.mul_right ha.symm).pow_left e).isCoprime
  rw [Nat.cast_pow, Nat.cast_mul] at hc
  exact hc.dvd_of_dvd_mul_left ⟨t, by exact_mod_cast ht⟩

private lemma recover_slot {p q a e d : ℕ} {m n : ℤ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hm : ¬ (p : ℤ)^e ∣ m)
    (ha : a.Coprime p) (hd : p.Coprime d)
    (h : Clears d ((a : ℝ) * n / (q : ℝ)^e - (a : ℝ) * m / (p : ℝ)^e)) :
    p = q ∧ m ≡ n [ZMOD (p : ℤ)^e] := by
  by_cases he : p = q
  · subst q
    refine ⟨rfl, Int.modEq_iff_dvd.mpr (Clears.extract hp ha hd ?_)⟩
    rw [Int.cast_sub, mul_sub, sub_div]
    exact h
  · have hq' : Clears (q ^ e) ((a : ℝ) * n / (q : ℝ)^e) := by
      simpa only [Nat.cast_pow, Int.cast_mul, Int.cast_natCast] using
        clears_div (pow_pos hq.pos e) ((a : ℤ) * n)
    have ht := hq'.sub h
    rw [sub_sub_cancel] at ht
    have hcop := ((Nat.coprime_primes hp hq).mpr he).pow_right e
    exact (hm (ht.extract hp ha (hcop.mul_right hd))).elim

/-- Recovery in a short arc around a common real shift. It suffices for the
left sample to have nonzero local classes and distinct primes. -/
theorem recover_frequency {A : Type*} [Fintype A] {p q : A → ℕ} {m n : A → ℤ}
    {a b c e : ℕ} {z w : ℤ} {x δ : ℝ}
    (hp : ∀ i, Nat.Prime (p i)) (hq : ∀ i, Nat.Prime (q i))
    (hip : Function.Injective p) (hcross : ∀ i j, p i = q j → i = j)
    (hm : ∀ i, ¬ (p i : ℤ)^e ∣ m i) (ha : ∀ i, a.Coprime (p i))
    (hb : 0 < b) (hc : 0 < c)
    (hbp : ∀ i, b.Coprime (p i)) (hcp : ∀ i, c.Coprime (p i))
    (h₁ : |x + ∑ i, (a : ℝ) * m i / (p i : ℝ)^e - z / (b : ℝ)| ≤ δ)
    (h₂ : |x + ∑ i, (a : ℝ) * n i / (q i : ℝ)^e - w / (c : ℝ)| ≤ δ)
    (hlim : 2 * δ * (∏ i, (p i : ℝ)^e) * (∏ i, (q i : ℝ)^e) * b * c < 1) :
    p = q ∧ ∀ i, m i ≡ n i [ZMOD (p i : ℤ)^e] := by
  classical
  let f := fun i => (a : ℝ) * m i / (p i : ℝ)^e
  let g := fun i => (a : ℝ) * n i / (q i : ℝ)^e
  have hd (s : Finset A) :=
    ((clears_sum s hp a e m).sub (clears_div hb z)).sub
      ((clears_sum s hq a e n).sub (clears_div hc w))
  have hzero : (∑ i, f i) - z / (b : ℝ) - ((∑ i, g i) - w / (c : ℝ)) = 0 := by
    apply (hd univ).small (δ := 2 * δ)
    · exact Nat.mul_pos (Nat.mul_pos (prod_pos fun i _ => pow_pos (hp i).pos e) hb)
        (Nat.mul_pos (prod_pos fun i _ => pow_pos (hq i).pos e) hc)
    · obtain ⟨h₁l, h₁u⟩ := abs_le.mp h₁
      obtain ⟨h₂l, h₂u⟩ := abs_le.mp h₂
      exact abs_le.mpr ⟨by linarith only [h₁l, h₂u], by linarith only [h₁u, h₂l]⟩
    · push_cast
      convert hlim using 1
      ring
  have hi (i : A) : p i = q i ∧ m i ≡ n i [ZMOD (p i : ℤ)^e] := by
    let s := univ.erase i
    have he : g i - f i = (∑ j ∈ s, f j) - z / (b : ℝ) -
        ((∑ j ∈ s, g j) - w / (c : ℝ)) := by
      rw [← univ.sum_erase_add f (mem_univ i), ← univ.sum_erase_add g (mem_univ i)] at hzero
      unfold s
      linarith only [hzero]
    have h' : Clears (((∏ j ∈ s, p j ^ e) * b) * ((∏ j ∈ s, q j ^ e) * c))
        (g i - f i) := he.symm ▸ hd s
    refine recover_slot (hp i) (hq i) (hm i) (ha i) ?_ h'
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ (hbp i).symm)
      (Nat.Coprime.mul_right ?_ (hcp i).symm)
    · refine Nat.Coprime.prod_right fun j hj => Nat.Coprime.pow_right _ ?_
      exact (Nat.coprime_primes (hp i) (hp j)).mpr fun heq =>
        (mem_erase.mp hj).1 (hip heq.symm)
    · refine Nat.Coprime.prod_right fun j hj => Nat.Coprime.pow_right _ ?_
      exact (Nat.coprime_primes (hp i) (hq j)).mpr fun heq =>
        (mem_erase.mp hj).1 (hcross i j heq).symm
  exact ⟨funext fun i => (hi i).1, fun i => (hi i).2⟩

end ExactGaps.Fast
end

end FreqRecover

section NearMass

open Finset
open scoped BigOperators
noncomputable section
namespace ExactGaps.Fast.Rack
open ExactGaps.Fixed

variable {s : Scale} {A : Type} [Fintype A] [DecidableEq A] (r : Rack s A)
variable {T : Finset A}

/-- Each band after the cut costs at most a geometric fraction of the preceding one. -/
private lemma tail_weight (F : Finset ↥T) (k : s.I)
    (h : ∀ a ∈ F, k < r.band a.val) :
    2 * (∑ a ∈ F, (s.u (r.band a.val) + 1)) ≤ s.b * s.u k := by
  induction F using Finset.strongInductionOn generalizing k with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with he | he
    · simp [he]
    let j (a : ↥T) := r.band a.val
    let i := (F.image j).min' (he.image j)
    obtain ⟨a, ha, hai⟩ := mem_image.mp (min'_mem (F.image j) (he.image j))
    have hki : k < i := by change j a = i at hai; rw [← hai]; exact h a ha
    let U := F.filter (fun a => j a = i)
    let V := F.filter (fun a => ¬ j a = i)
    have hv : V ⊂ F := by
      refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨a, ha, ?_⟩
      exact fun hw => (mem_filter.mp hw).2 hai
    have hi := ih V hv i (by
      intro y hy
      obtain ⟨hy', hne⟩ := mem_filter.mp hy
      exact lt_of_le_of_ne (min'_le _ _ (mem_image_of_mem j hy')) (Ne.symm hne))
    have huc : U.card ≤ s.b := by
      rw [← card_image_of_injective U Subtype.val_injective]
      apply r.bound (i := i)
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    have hu : (∑ a ∈ U, (s.u (r.band a.val) + 1)) ≤ s.b * (s.u i + 1) := by
      calc
        _ = ∑ _a ∈ U, (s.u i + 1) := by
          apply sum_congr rfl
          intro x hx
          rw [show r.band x.val = i from (mem_filter.mp hx).2]
        _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ huc
    rw [← sum_filter_add_sum_filter_not F (fun x => j x = i)]
    change 2 * ((∑ a ∈ U, (s.u (r.band a.val) + 1)) +
      (∑ a ∈ V, (s.u (r.band a.val) + 1))) ≤ _
    have hb := Nat.mul_le_mul_left s.b (s.hn k i hki)
    simp only [Nat.mul_add, ← Nat.mul_assoc] at hu hb
    linarith only [hu, hi, hb, Nat.zero_le (s.b * s.u i), Nat.zero_le s.b]

/-- Stop at the first complete band that supplies at least b active positions. -/
private lemma split_support (S : Finset ↥T) :
    ∃ E ⊆ S, E.card ≤ 2 * s.b ∧
      2 * (∑ a ∈ S \ E, (s.u (r.band a.val) + 1)) ≤ ∑ a ∈ E, s.u (r.band a.val) := by
  by_cases h : S.card ≤ s.b
  · exact ⟨S, Subset.rfl, by omega, by simp⟩
  let F (n : ℕ) := S.filter (fun a => (r.band a.val).val ≤ n)
  have hex : ∃ n, s.b ≤ (F n).card := by
    refine ⟨s.D - 1, ?_⟩
    have hf : F (s.D - 1) = S := filter_true_of_mem (by
      intro a _
      have := (r.band a.val).isLt
      omega)
    rw [hf]; omega
  let n := Nat.find hex
  have hin : n ≤ s.D - 1 := by
    apply Nat.find_min' hex
    have hf : F (s.D - 1) = S := filter_true_of_mem (by
      intro a _
      have := (r.band a.val).isLt
      omega)
    rw [hf]; omega
  let i : s.I := ⟨n, by have := s.hD; omega⟩
  let E := F n
  have hE : s.b ≤ E.card := Nat.find_spec hex
  refine ⟨E, filter_subset _ _, ?_, ?_⟩
  · let U := E.filter (fun a => r.band a.val = i)
    let V := E.filter (fun a => ¬ r.band a.val = i)
    have hc : U.card ≤ s.b := by
      rw [← card_image_of_injective U Subtype.val_injective]
      apply r.bound (i := i)
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    have hd : V.card ≤ s.b := by
      by_cases hn : n = 0
      · have hv : V = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro a ha
          obtain ⟨ha', hne⟩ := mem_filter.mp ha
          have hl : (r.band a.val).val ≤ n := (mem_filter.mp ha').2
          exact hne (Fin.ext (show (r.band a.val).val = n by omega))
        simp [hv]
      · have hv : V ⊆ F (n - 1) := by
          intro a ha
          obtain ⟨ha', hne⟩ := mem_filter.mp ha
          have hl : (r.band a.val).val ≤ n := (mem_filter.mp ha').2
          have hne' : (r.band a.val).val ≠ n := fun eq => hne (Fin.ext eq)
          exact mem_filter.mpr ⟨(mem_filter.mp ha').1, by omega⟩
        have ht : ¬ s.b ≤ (F (n - 1)).card := Nat.find_min hex (show n - 1 < n by omega)
        exact (card_le_card hv).trans (le_of_not_ge ht)
    have hsum : U.card + V.card = E.card :=
      card_filter_add_card_filter_not (s := E) (fun a => r.band a.val = i)
    omega
  · have ht := r.tail_weight (S \ E) i (by
      intro x hx
      obtain ⟨hx', hx''⟩ := mem_sdiff.mp hx
      exact lt_of_not_ge (fun hl => hx'' (mem_filter.mpr ⟨hx', hl⟩)))
    refine ht.trans ?_
    calc
      _ ≤ E.card * s.u i := Nat.mul_le_mul_right _ hE
      _ = ∑ _x ∈ E, s.u i := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        have hle : r.band x.val ≤ i := (mem_filter.mp hx).2
        rcases hle.eq_or_lt with he | he
        · rw [he]
        · have := s.hn _ _ he
          omega

/-- A pair of solutions over the same sample can be encoded by the restricted
sample and two restricted solutions. -/
private lemma count_pairs {X Y U V : Type} [Fintype V] (P : Finset X) (R : X → Finset Y)
    (W : Finset U) (f : X → U) (g : Y → V)
    (hf : ∀ p ∈ P, f p ∈ W)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, ∀ t ∈ R p, ∀ u ∈ R q, f p = f q → g t = g u →
      p = q ∧ t = u) :
    (∑ p ∈ P, (R p).card ^ 2) ≤ W.card * (Fintype.card V) ^ 2 := by
  let B := P.sigma (fun p => R p ×ˢ R p)
  let C := W ×ˢ ((univ : Finset V) ×ˢ (univ : Finset V))
  let h : (Σ _p : X, Y × Y) → U × V × V := fun a => (f a.1, g a.2.1, g a.2.2)
  have hb : B.card ≤ C.card := by
    apply card_le_card_of_injOn h
    · intro a ha
      exact mem_product.mpr ⟨hf _ (mem_sigma.mp ha).1,
        mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩
    · rintro ⟨p, t, v⟩ ha ⟨q, u, w⟩ hb he
      obtain ⟨hp, htv⟩ := mem_sigma.mp ha
      obtain ⟨hq, huw⟩ := mem_sigma.mp hb
      obtain ⟨ht, hv⟩ := mem_product.mp htv
      obtain ⟨hu, hw⟩ := mem_product.mp huw
      have heg : f p = f q ∧ g t = g u ∧ g v = g w := by simpa [h] using he
      obtain ⟨hpq, htu⟩ := hinj p hp q hq t ht u hu heg.1 heg.2.1
      have hvw := (hinj p hp q hq v hv w hw heg.1 heg.2.2).2
      rw [hpq, htu, hvw]
  simpa only [B, C, card_sigma, card_product, card_univ, sq] using hb

private lemma tail_card (E L : Finset ↥T)
    (h : 2 * (∑ a ∈ L, (s.u (r.band a.val) + 1)) ≤ ∑ a ∈ E, s.u (r.band a.val)) :
    (Fintype.card ((a : ↥L) → Fin (2 * r.m a.val.val - 1))) ^ 2 ≤
      ∏ a ∈ E, r.m a.val := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, univ_eq_attach L]
  rw [prod_attach L (fun a => 2 * r.m a.val - 1)]
  have hw : 2 ≤ s.W := by have := s.hw'; omega
  calc
    _ ≤ (∏ a ∈ L, s.W ^ (s.u (r.band a.val) + 1)) ^ 2 := by
      apply Nat.pow_le_pow_left
      apply prod_le_prod
      intro i _
      rw [pow_succ, mul_comm _ s.W]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ hw)
    _ = s.W ^ (2 * (∑ a ∈ L, (s.u (r.band a.val) + 1))) := by
      rw [prod_pow_eq_pow_sum, ← pow_mul, mul_comm _ 2]
    _ ≤ s.W ^ (∑ a ∈ E, s.u (r.band a.val)) := Nat.pow_le_pow_right s.wp h
    _ = _ := (prod_pow_eq_pow_sum E (fun a => s.u (r.band a.val)) s.W).symm

private lemma sample_card (E : Finset ↥T) :
    (Fintype.piFinset (fun a : ↥(E.image Subtype.val)ᶜ => r.pool a.val)).card *
      (∏ a ∈ E, r.m a.val) = (Fintype.piFinset r.pool).card := by
  let C := E.image Subtype.val
  rw [Fintype.card_piFinset, Fintype.card_piFinset]
  have hu : (∏ a : ↥Cᶜ, (r.pool a.val).card) = ∏ a ∈ Cᶜ, (r.pool a).card :=
    prod_attach Cᶜ (fun a => (r.pool a).card)
  have hv : (∏ a ∈ E, r.m a.val) = ∏ a ∈ C, (r.pool a).card := by
    unfold C
    rw [prod_image Subtype.val_injective.injOn]
    simp only [r.count, m]
  rw [hu, hv, mul_comm, prod_mul_prod_compl]

omit [DecidableEq A] in
private lemma small_prod (E : Finset ↥T) (hE : E.card ≤ 2 * s.b)
    {p : A → Pr} (hp : r.Pick p) :
    (∏ i : ↥E, ((p i.val.val).val : ℝ) ^ 1) ≤ s.G ^ (8 * s.R) := by
  have hq : 1 ≤ (s.Q : ℝ) := by exact_mod_cast s.qpos
  calc
    _ ≤ ∏ _i : ↥E, (s.Q : ℝ) := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro i _
      rw [pow_one]
      have h := r.small i.val.val _ (hp i.val.val)
      exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans h
    _ = (s.Q : ℝ) ^ E.card := by rw [prod_const, card_univ, Fintype.card_coe]
    _ ≤ (s.Q : ℝ) ^ (2 * s.b) := pow_le_pow_right₀ hq hE
    _ = _ := by
      rw [s.castQ, Scale.G, ← pow_mul, ← pow_mul]
      congr 1; ring

omit [DecidableEq A] in
private lemma recovery_budget (E : Finset ↥T) (hE : E.card ≤ 2 * s.b)
    {p q : A → Pr} (hp : r.Pick p) (hq : r.Pick q)
    {b c : ℕ} (hb : b ≤ s.Q ^ s.b) (hc : c ≤ s.Q ^ s.b) :
    2 * (1 / s.G ^ (32 * s.R)) * (∏ i : ↥E, ((p i.val.val).val : ℝ) ^ 1) *
      (∏ i : ↥E, ((q i.val.val).val : ℝ) ^ 1) * b * c < 1 := by
  have hg := s.gp
  have hden (n : ℕ) (hn : n ≤ s.Q ^ s.b) : (n : ℝ) ≤ s.G ^ (4 * s.R) := by
    have ht : (n : ℝ) ≤ (s.Q : ℝ) ^ s.b := by exact_mod_cast hn
    rw [s.castQ, ← pow_mul, mul_comm] at ht
    rwa [Scale.G, ← pow_mul]
  calc
    _ ≤ s.G * (1 / s.G ^ (32 * s.R)) * s.G ^ (8 * s.R) *
        s.G ^ (8 * s.R) * s.G ^ (4 * s.R) * s.G ^ (4 * s.R) := by
      gcongr
      · exact s.g2
      · exact r.small_prod E hE hp
      · exact r.small_prod E hE hq
      · exact hden _ hb
      · exact hden _ hc
    _ = s.G ^ (1 + 8*s.R + 8*s.R + 4*s.R + 4*s.R) / s.G ^ (32*s.R) := by
      simp only [pow_add, pow_one]; ring
    _ < 1 := by
      rw [div_lt_one (by positivity)]
      exact pow_lt_pow_right₀ (by linarith [s.g2]) (by have := s.rpos; omega)

private lemma reconstruct (E : Finset ↥T) (hE : E.card ≤ 2 * s.b)
    {d : (A → Pr) → ℕ}
    (hlarge : ∀ a, ∀ q ∈ r.pool a, 2 * r.m a + 1 ≤ q.val)
    (hdep : ∀ p q, r.Pick p → r.Pick q → (∀ a, a ∉ T → p a = q a) → d p = d q)
    (hcop : ∀ p, r.Pick p → ∀ a ∈ T, ∀ q ∈ r.pool a, (d p).Coprime q.val)
    {p q : A → Pr} (hp : r.Pick p) (hq : r.Pick q)
    {t u : r.Modes T} (ht : r.Near T d p t) (hu : r.Near T d q u)
    (hnz : ∀ a ∈ E, freq (t a) ≠ 0)
    (hpq : ∀ a, a ∉ E.image Subtype.val → p a = q a)
    (htu : ∀ a, a ∉ E → t a = u a) : p = q ∧ t = u := by
  have hd : d p = d q := hdep _ _ hp hq (by
    intro a ha
    apply hpq
    intro h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact ha i.property)
  have hpq' (a : ↥T) (ha : a ∉ E) : p a.val = q a.val := by
    apply hpq
    intro h
    obtain ⟨i, hi, he⟩ := mem_image.mp h
    exact ha (Subtype.val_injective he ▸ hi)
  let f (a : ↥T) : ℝ := (d p : ℝ) * freq (t a) / (p a.val).val
  let g (a : ↥T) : ℝ := (d p : ℝ) * freq (u a) / (q a.val).val
  let x := ∑ a ∈ Eᶜ, f a
  have hx : (∑ a ∈ Eᶜ, g a) = x := by
    apply sum_congr rfl
    intro a ha
    have h := mem_compl.mp ha
    unfold f g
    rw [htu a h, hpq' a h]
  have hs (v : ↥T → ℝ) : (∑ a, v a) = (∑ a ∈ Eᶜ, v a) + ∑ i : ↥E, v i.val := by
    rw [add_comm, univ_eq_attach E, sum_attach, sum_add_sum_compl]
  obtain ⟨b, hb, hbq, hbp, z, hz⟩ := ht
  obtain ⟨c, hc, hcq, hcp, w, hw⟩ := hu
  rw [← hd] at hw
  change |(∑ a, f a) - z / (b : ℝ)| ≤ _ at hz
  change |(∑ a, g a) - w / (c : ℝ)| ≤ _ at hw
  rw [hs f] at hz
  rw [hs g, hx] at hw
  let P (i : ↥E) := (p i.val.val).val
  let Q (i : ↥E) := (q i.val.val).val
  have hi : Function.Injective P := by
    intro i j he
    exact Subtype.ext (Subtype.ext (r.injective hp (Subtype.ext he)))
  have hj (i j : ↥E) (he : P i = Q j) : i = j :=
    Subtype.ext (Subtype.ext (r.disj _ _ (q j.val.val) ((show p i.val.val = q j.val.val from
      Subtype.ext he) ▸ hp _) (hq _)))
  have hm (i : ↥E) : ¬ (P i : ℤ)^1 ∣ freq (t i.val) := by
    rw [pow_one]
    intro hdiv
    apply hnz i.val i.property
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
    have hl : 2 * r.m i.val.val + 1 ≤ P i := hlarge _ _ (hp i.val.val)
    have ht' := (t i.val).isLt
    unfold freq
    omega
  obtain ⟨he, heq⟩ := recover_frequency (p := P) (q := Q) (e := 1)
    (m := fun i => freq (t i.val)) (n := fun i => freq (u i.val))
    (a := d p) (b := b) (c := c) (z := z) (w := w) (x := x)
    (δ := 1 / s.G ^ (32 * s.R)) (fun i => (p i.val.val).property)
    (fun i => (q i.val.val).property) hi hj hm
    (fun i => hcop p hp _ i.val.property _ (hp _)) hb hc
    (fun i => hbp _ i.val.property _ (hp _)) (fun i => hcp _ i.val.property _ (hp _))
    (by simp only [pow_one]; exact hz) (by simp only [pow_one]; exact hw)
    (r.recovery_budget E hE hp hq hbq hcq)
  constructor
  · funext a
    by_cases ha : a ∈ E.image Subtype.val
    · obtain ⟨i, hi', rfl⟩ := mem_image.mp ha
      exact Subtype.ext (congrFun he ⟨i, hi'⟩)
    · exact hpq a ha
  · funext a
    by_cases ha : a ∈ E
    · apply freq_injective
      have hdiv := Int.modEq_iff_dvd.mp (heq ⟨a, ha⟩)
      rw [pow_one] at hdiv
      apply Eq.symm
      apply sub_eq_zero.mp
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
      have hl : 2 * r.m a.val + 1 ≤ P ⟨a, ha⟩ := hlarge _ _ (hp a.val)
      have ht' := (t a).isLt
      have hu' := (u a).isLt
      simp only [freq]
      omega
    · exact htu a ha

private lemma square_by_fibers {X Y I : Type} [Fintype I] [DecidableEq I]
    (P : Finset X) (F : X → Finset Y) (k : Y → I)
    (h : ∀ i, (∑ p ∈ P, ((F p).filter (fun y => k y = i)).card ^ 2) ≤ P.card) :
    (∑ p ∈ P, (F p).card ^ 2) ≤ (Fintype.card I) ^ 2 * P.card := by
  let B (p : X) (i : I) := ((F p).filter (fun y => k y = i)).card
  have hpf (p : X) : (F p).card ^ 2 ≤ Fintype.card I * ∑ i, B p i ^ 2 := by
    have ha : ∑ i, B p i = (F p).card := by
      simpa [B] using sum_card_fiberwise_eq_card_filter (F p) univ k
    have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1 : ℕ)) (B p)
    simpa only [one_mul, ha, one_pow, sum_const, smul_eq_mul, card_univ, mul_one] using hc
  calc
    _ ≤ ∑ p ∈ P, Fintype.card I * ∑ i, B p i ^ 2 := sum_le_sum (fun p _ => hpf p)
    _ = Fintype.card I * ∑ i, ∑ p ∈ P, B p i ^ 2 := by rw [← mul_sum, sum_comm]
    _ ≤ Fintype.card I * ∑ _i : I, P.card :=
      Nat.mul_le_mul_left _ (sum_le_sum (fun i _ => h i))
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul, sq, mul_assoc]

/-- For each support the two tail modes together cost no more than the number
of possible samples in the prefix. -/
theorem near_second_card (T : Finset A) (d : (A → Pr) → ℕ)
    (hlarge : ∀ a, ∀ q ∈ r.pool a, 2 * r.m a + 1 ≤ q.val)
    (hdep : ∀ p q, r.Pick p → r.Pick q → (∀ a, a ∉ T → p a = q a) → d p = d q)
    (hcop : ∀ p, r.Pick p → ∀ a ∈ T, ∀ q ∈ r.pool a, (d p).Coprime q.val) :
    (𝔼 p ∈ Fintype.piFinset r.pool, (r.Z T d p) ^ 2) ≤ ((2 : ℝ) ^ T.card) ^ 2 := by
  classical
  let P := Fintype.piFinset r.pool
  let F (p : A → Pr) := univ.filter (r.Near T d p)
  let k (t : r.Modes T) := univ.filter (fun a => freq (t a) ≠ 0)
  have hk : ∀ S, (∑ p ∈ P, ((F p).filter (fun t => k t = S)).card ^ 2) ≤ P.card := by
    intro S
    obtain ⟨E, hES, hE, hL⟩ := r.split_support S
    let L := S \ E
    let C := E.image Subtype.val
    let W := Fintype.piFinset (fun a : ↥Cᶜ => r.pool a.val)
    let f (p : A → Pr) (a : ↥Cᶜ) := p a.val
    let g (t : r.Modes T) (a : ↥L) := t a.val
    let R (p : A → Pr) := (F p).filter (fun t => k t = S)
    refine (count_pairs P R W f g ?_ ?_).trans ?_
    · intro p hp
      exact Fintype.mem_piFinset.mpr (fun a => Fintype.mem_piFinset.mp hp a.val)
    · intro p hp q hq t ht u hu hf hg
      obtain ⟨ht', hkt⟩ := mem_filter.mp ht
      obtain ⟨hu', hku⟩ := mem_filter.mp hu
      refine r.reconstruct E hE hlarge hdep hcop (Fintype.mem_piFinset.mp hp)
        (Fintype.mem_piFinset.mp hq) (mem_filter.mp ht').2 (mem_filter.mp hu').2 ?_ ?_ ?_
      · intro a ha
        have h : a ∈ k t := hkt.symm ▸ hES ha
        exact (mem_filter.mp h).2
      · intro a ha
        exact congrFun hf ⟨a, mem_compl.mpr ha⟩
      · intro a ha
        by_cases hs : a ∈ S
        · exact congrFun hg ⟨a, mem_sdiff.mpr ⟨hs, ha⟩⟩
        · have hz (v : r.Modes T) (hv : k v = S) : freq (v a) = 0 := by
            by_contra hne
            exact hs (hv ▸ (show a ∈ k v from mem_filter.mpr ⟨mem_univ _, hne⟩))
          exact freq_injective ((hz t hkt).trans (hz u hku).symm)
    · exact (Nat.mul_le_mul_left W.card (r.tail_card E L hL)).trans_eq (r.sample_card E)
  have h := square_by_fibers P F k hk
  rw [Fintype.card_finset, Fintype.card_coe] at h
  have hp : 0 < (P.card : ℝ) := by
    exact_mod_cast (card_pos.mpr (Fintype.piFinset_nonempty.mpr r.nonempty))
  rw [expect_eq_sum_div_card, div_le_iff₀ hp]
  change (∑ p ∈ P, ((F p).card : ℝ) ^ 2) ≤ ((2 : ℝ) ^ T.card) ^ 2 * P.card
  exact_mod_cast h

theorem near_second (T : Finset A) (d : (A → Pr) → ℕ)
    (hlarge : ∀ a, ∀ q ∈ r.pool a, 2 * r.m a + 1 ≤ q.val)
    (hdep : ∀ p q, r.Pick p → r.Pick q → (∀ a, a ∉ T → p a = q a) → d p = d q)
    (hcop : ∀ p, r.Pick p → ∀ a ∈ T, ∀ q ∈ r.pool a, (d p).Coprime q.val) :
    (𝔼 p ∈ Fintype.piFinset r.pool, (r.Z T d p) ^ 2) ≤ s.G ^ (10 * s.D) := by
  apply (r.near_second_card T d hlarge hdep hcop).trans
  rw [Scale.G, ← pow_mul, ← pow_mul]
  have hc := T.card_le_univ.trans r.total
  apply (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) s.w2 _).trans
  apply pow_le_pow_right₀ s.w1
  rw [show s.b * (10 * s.D) = 10 * (s.D * s.b) by ring]
  omega

end ExactGaps.Fast.Rack
end

end NearMass

section BudgetZ

open Finset
open scoped BigOperators
noncomputable section
namespace ExactGaps.Fast.Rack
open ExactGaps.Fixed

variable {s : Scale} {A : Type} [Fintype A] (r : Rack s A)

lemma outside {p : A → Pr} (hp : r.Pick p) {C : Finset A}
    (E : Finset A) (hx : Disjoint C E) {a : A} (ha : a ∈ C)
    {q : Pr} (hq : q ∈ r.pool a) :
    (period p E).Coprime q.val := by
  apply Nat.Coprime.prod_left
  intro b hb
  apply Nat.Coprime.pow_left
  rw [Nat.coprime_primes (p b).property q.property]
  intro he
  have he' : p b = q := Subtype.ext he
  have h : b = a := r.disj b a q (he' ▸ hp b) hq
  exact Finset.disjoint_left.mp hx ha (h ▸ hb)

variable [DecidableEq A]

def bulk (E T : Finset A) (M : ℕ) (p : A → Pr) : ℝ :=
  1 + r.Z T (fun q => M * period q E) p +
    ∑ j : s.I, r.Z (T \ T.filter (fun a => r.band a = j))
      (fun q => M * (period q E * period q (T.filter (fun a => r.band a = j)))) p

lemma bulk_one (E T : Finset A) (M : ℕ) (p : A → Pr) : 1 ≤ r.bulk E T M p := by
  unfold bulk Z
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => Nat.cast_nonneg _))

private lemma sum_second {I P : Type} [Fintype I] (S : Finset P) (z : I → P → ℝ)
    (C : ℝ) (h : ∀ i, (𝔼 p ∈ S, z i p ^ 2) ≤ C) :
    (𝔼 p ∈ S, (∑ i, z i p)^2) ≤ (Fintype.card I : ℝ)^2 * C := by
  calc
    _ ≤ 𝔼 p ∈ S, (Fintype.card I : ℝ) * ∑ i, z i p ^ 2 := by
      refine expect_le_expect fun p _ => ?_
      simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1 : ℝ)) (fun i => z i p)
    _ = (Fintype.card I : ℝ) * (∑ i, 𝔼 p ∈ S, z i p ^ 2) := by
      rw [← mul_expect, expect_sum_comm]
    _ ≤ (Fintype.card I : ℝ) * (∑ _i : I, C) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, sq, mul_assoc]

omit [Fintype A] [DecidableEq A] in
private lemma period_outside {E T : Finset A} (he : Disjoint E T)
    {p q : A → Pr} (h : ∀ a, a ∉ T → p a = q a) : period p E = period q E := by
  refine prod_congr rfl fun a ha => ?_
  rw [h a (disjoint_left.mp he ha)]

lemma bulk_second {E T : Finset A} (he : Disjoint E T)
    {f : Signal} {M a0 : ℕ} (hs : r.Supported f M a0) :
    (𝔼 p ∈ Fintype.piFinset r.pool, (r.bulk E T M p)^2) ≤ s.G ^ (14 * s.D) := by
  have hlarge (a : A) (q : Pr) (hq : q ∈ r.pool a) : 2 * r.m a + 1 ≤ q.val := by
    apply Nat.succ_le_iff.mpr
    refine lt_of_le_of_lt ?_ (hs.lower a q hq)
    calc
      _ ≤ s.W * s.W ^ s.u (r.band a) :=
        Nat.mul_le_mul_right _ (show 2 ≤ s.W by have := s.hw'; omega)
      _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right s.wp (by omega)
  let U (j : s.I) := T.filter (fun a => r.band a = j)
  let z : Option (Option s.I) → (A → Pr) → ℝ
    | none => fun _ => 1
    | some none => r.Z T (fun q => M * period q E)
    | some (some j) => r.Z (T \ U j) (fun q => M * (period q E * period q (U j)))
  have hz (p : A → Pr) : r.bulk E T M p = ∑ i, z i p := by
    rw [Fintype.sum_option, Fintype.sum_option, ← add_assoc]
    rfl
  have hsecond (i : Option (Option s.I)) :
      (𝔼 p ∈ Fintype.piFinset r.pool, z i p ^ 2) ≤ s.G ^ (10 * s.D) := by
    rcases i with _ | (_ | j)
    · rw [show (fun p => z none p ^ 2) = (fun _ => (1 : ℝ)) by funext; simp [z],
        expect_const (Fintype.piFinset_nonempty.mpr r.nonempty)]
      exact one_le_pow₀ s.g1
    · apply r.near_second _ _ hlarge
      · intro p q _ _ h
        rw [period_outside he h]
      · intro p hp a ha q hq
        exact (hs.coprime a q hq).mul_left (r.outside hp E he.symm ha hq)
    · apply r.near_second _ _ hlarge
      · intro p q _ _ h
        rw [period_outside (he.mono_right sdiff_subset) h, period_outside disjoint_sdiff h]
      · intro p hp a ha q hq
        exact (hs.coprime a q hq).mul_left
          ((r.outside hp E he.symm (mem_sdiff.mp ha).1 hq).mul_left
            (r.outside hp (U j) sdiff_disjoint ha hq))
  simp_rw [hz]
  refine (sum_second _ z _ hsecond).trans ?_
  have hcard : (Fintype.card (Option (Option s.I)) : ℝ) ≤ s.G := by
    simp only [Fintype.card_option, Scale.I, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    have hd : (2 : ℝ) ≤ s.D := by exact_mod_cast s.hD2
    linarith only [hd, s.cap]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2)
    (pow_nonneg s.gp.le _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ s.g1 (by have := s.hD; omega)

end ExactGaps.Fast.Rack
end

end BudgetZ
