module

public import CouplesAreForeverGrundyPeriodicity.Defs
public import Mathlib.Data.Nat.Lattice
public import Mathlib.Data.Finset.Interval
public import Mathlib.Tactic

@[expose] public section

namespace Arxiv.«2609.30302»

end Arxiv.«2609.30302»

namespace Stage3Shunt

open Arxiv.«2609.30302»

lemma mex_iff (n k : ℕ) (hn : 2 < n) :
    grundy n = k ↔ (∀ x < k, Cut n x) ∧ ¬ Cut n k := by
  let f : ℕ → ℕ := fun a => grundy a ^^^ grundy (n - a)
  let S : Set ℕ := {m | ∀ a ∈ Finset.Ico 1 n, m ≠ f a}
  have hS (x : ℕ) : x ∈ S ↔ ¬ Cut n x := by
    change (∀ a ∈ Finset.Ico 1 n,
      x ≠ grundy a ^^^ grundy (n - a)) ↔ ¬ Cut n x
    constructor
    · intro h hc
      obtain ⟨a, b, ha, hb, hab, he⟩ := hc
      apply h a (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      rw [show n - a = b by omega]
      exact he
    · intro h a ha he
      obtain ⟨ha₁, ha₂⟩ := Finset.mem_Ico.mp ha
      exact h ⟨a, n - a, by omega, by omega, by omega, he⟩
  have hne : S.Nonempty := by
    refine ⟨(Finset.Ico 1 n).sup f + 1, ?_⟩
    intro a ha
    have hle : f a ≤ (Finset.Ico 1 n).sup f :=
      Finset.le_sup (f := f) ha
    exact ne_of_gt (Nat.lt_succ_of_le hle)
  have hg : grundy n = sInf S := by
    rw [grundy, if_neg (not_le.mpr hn)]
  have hfree : ¬ Cut n (grundy n) := by
    apply (hS _).mp
    rw [hg]
    exact Nat.sInf_mem hne
  have hmin (x : ℕ) (hx : ¬ Cut n x) : grundy n ≤ x := by
    rw [hg]
    exact Nat.sInf_le ((hS x).mpr hx)
  constructor
  · intro he
    subst k
    refine ⟨?_, hfree⟩
    intro x hx
    by_contra hm
    exact (not_le.mpr hx) (hmin x hm)
  · rintro ⟨hl, hu⟩
    exact le_antisymm (hmin k hu)
      (le_of_not_gt fun h => hfree (hl _ h))

lemma factor {N p : ℕ} (hN : 2 ≤ N) (hp : 0 < p) :
    (∀ n ≥ N, grundy (n + p) = grundy n) ↔ A N p ∧ J N p := by
  constructor
  · intro h
    have aux (n : ℕ) (hn : N ≤ n) :=
      (mex_iff (n + p) (grundy n) (by omega)).mp (h n hn)
    exact ⟨fun n hn => (aux n hn).1,
      fun n hn => (aux n hn).2⟩
  · rintro ⟨ha, hj⟩ n hn
    exact (mex_iff (n + p) (grundy n) (by omega)).mpr
      ⟨ha n hn, hj n hn⟩

lemma window {N p : ℕ} (hN : 2 ≤ N) (hp : 0 < p) :
    A N p ∧ J N p ↔ Seed N p ∧ Core N p := by
  constructor
  · intro h
    have he := (factor hN hp).mpr h
    refine ⟨fun n hn _ => he n hn, ?_⟩
    intro a ha b hb hs heq
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_Ico.mp ha
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_Ico.mp hb
    exact h.2 (a + b - p) (by omega)
      ⟨a, b, by omega, by omega, by omega, heq⟩
  · rintro ⟨hs, hc⟩
    apply (factor hN hp).mp
    intro m
    refine Nat.strongRecOn
      (motive := fun n => N ≤ n → grundy (n + p) = grundy n) m ?_
    intro n ih hn
    by_cases hd : n + 1 < 2 * N
    · exact hs n hn hd
    have hg := (mex_iff n (grundy n) (by omega)).mp rfl
    apply (mex_iff (n + p) (grundy n) (by omega)).mpr
    constructor
    · intro x hx
      obtain ⟨a, b, ha, hb, hab, he⟩ := hg.1 x hx
      by_cases haN : N ≤ a
      · refine ⟨a + p, b, by omega, hb, by omega, ?_⟩
        rw [ih a (by omega) haN]
        exact he
      · refine ⟨a, b + p, ha, by omega, by omega, ?_⟩
        rw [ih b (by omega) (by omega)]
        exact he
    · rintro ⟨a, b, ha, hb, hab, he⟩
      by_cases haN : N + p ≤ a
      · have he' := ih (a - p) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega : p ≤ a)] at he'
        rw [he'] at he
        exact hg.2 ⟨a - p, b, by omega, hb, by omega, he⟩
      by_cases hbN : N + p ≤ b
      · have he' := ih (b - p) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega : p ≤ b)] at he'
        rw [he'] at he
        exact hg.2 ⟨a, b - p, ha, by omega, by omega, he⟩
      have haI : a ∈ Finset.Ico N (N + p) :=
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hbI : b ∈ Finset.Ico N (N + p) :=
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have ho := hc a haI b hbI (by omega)
      rw [show a + b - p = n by omega] at ho
      exact ho he

lemma iterate {f : ℕ → ℕ} {N p : ℕ}
    (h : ∀ n ≥ N, f (n + p) = f n)
    (n : ℕ) (hn : N ≤ n) (k : ℕ) :
    f (n + k * p) = f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih]

lemma short_of_even {N p : ℕ} (hN : 2 < N)
    (he : ∀ n ≥ N, n % 2 = 0 →
      ∀ k : ℕ, grundy (n + k * p) = grundy n) :
    Short N p := by
  intro n hn x hx hr
  obtain ⟨m, hm, hmod, hem⟩ := hr n
  let k := m / p - n / p
  have hk : n + k * p = m := by
    dsimp only [k]
    rw [Nat.mul_comm, Nat.mul_sub]
    have h₁ := Nat.mod_add_div n p
    have h₂ := Nat.mod_add_div m p
    omega
  have hodd : n % 2 ≠ 0 := by
    intro h₂
    have h := he n hn h₂ k
    rw [hk, hem] at h
    omega
  have hf := ((mex_iff m (grundy m) (by omega)).mp rfl).2
  have small (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
      (hab : a + b = n) (ha₂ : a % 2 = 0)
      (heq : x = grundy a ^^^ grundy b) : a < N := by
    by_contra! hge
    apply hf
    refine ⟨a + k * p, b, by omega, hb, by omega, ?_⟩
    rw [he a hge ha₂ k, hem]
    exact heq
  obtain ⟨a, b, ha, hb, hab, heq⟩ :=
    ((mex_iff n (grundy n) (by omega)).mp rfl).1 x hx
  by_cases ha₂ : a % 2 = 0
  · refine ⟨a, small a b ha hb hab ha₂ heq, ha, ?_⟩
    rw [show n - a = b by omega]
    exact heq
  · have hb₂ : b % 2 = 0 := by omega
    have hrev : x = grundy b ^^^ grundy a :=
      heq.trans (Nat.xor_comm _ _)
    refine ⟨b, small b a hb ha (by omega) hb₂ hrev, hb, ?_⟩
    rw [show n - b = a by omega]
    exact hrev

lemma returns_bound {N p : ℕ} (hp : 0 < p) (hs : Short N p) :
    ∃ B : ℕ, ∀ n x : ℕ, Returns p (n % p) x → x < B := by
  classical
  have aux (r : ℕ) : ∃ b : ℕ, ∀ x, Returns p r x → x < b := by
    by_contra! hu
    have many (k : ℕ) :
        ∃ s : Finset ℕ, s.card = k ∧ ∀ x ∈ s, Returns p r x := by
      induction k with
      | zero => exact ⟨∅, by simp⟩
      | succ k ih =>
        obtain ⟨s, hc, hret⟩ := ih
        obtain ⟨x, hx, hbig⟩ := hu (s.sup id + 1)
        have hnot : x ∉ s := by
          intro hmem
          have hle : x ≤ s.sup id := Finset.le_sup (f := id) hmem
          omega
        refine ⟨insert x s, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hnot, hc]
        · intro y hy
          rcases Finset.mem_insert.mp hy with hxy | hy'
          · exact hxy.symm ▸ hx
          · exact hret y hy'
    obtain ⟨s, hc, hret⟩ := many (N + 1)
    obtain ⟨z, hz, hbig⟩ := hu (s.sup id + 1)
    obtain ⟨n, hn, hnr, hgn⟩ := hz N
    let f : ℕ → ℕ := fun i => grundy i ^^^ grundy (n - i)
    have hsub : s ⊆ (Finset.range N).image f := by
      intro y hy
      have hle : y ≤ s.sup id := Finset.le_sup (f := id) hy
      have hyr := hret y hy
      rw [← hnr] at hyr
      obtain ⟨i, hi, _, heq⟩ := hs n hn y (by omega) hyr
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, heq.symm⟩
    have hcard : s.card ≤ (Finset.range N).card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range, hc] at hcard
    omega
  choose b hb using aux
  refine ⟨(Finset.range p).sup b, ?_⟩
  intro n x hx
  exact lt_of_lt_of_le (hb _ _ hx)
    (Finset.le_sup (f := b) (Finset.mem_range.mpr (Nat.mod_lt n hp)))

lemma late (p K : ℕ) (hp : 0 < p) :
    ∃ T : ℕ, ∀ n ≥ T, grundy n < K →
      Returns p (n % p) (grundy n) := by
  classical
  have aux (r x : ℕ) :
      ∃ t : ℕ, ∀ n ≥ t, n % p = r → grundy n = x →
        Returns p r x := by
    by_cases h : Returns p r x
    · exact ⟨0, fun _ _ _ _ => h⟩
    · unfold Returns at h
      push_neg at h
      obtain ⟨t, ht⟩ := h
      exact ⟨t, fun n hn hr he => (ht n hn hr he).elim⟩
  choose f hf using aux
  let b : ℕ → ℕ := fun r => (Finset.range K).sup (f r)
  refine ⟨(Finset.range p).sup b, ?_⟩
  intro n hn hx
  have h₁ : f (n % p) (grundy n) ≤ b (n % p) :=
    Finset.le_sup (f := f (n % p)) (Finset.mem_range.mpr hx)
  have h₂ : b (n % p) ≤ (Finset.range p).sup b :=
    Finset.le_sup (f := b) (Finset.mem_range.mpr (Nat.mod_lt n hp))
  exact hf _ _ n (h₁.trans (h₂.trans hn)) rfl rfl

lemma capped_period {N p B : ℕ} (hN : 2 < N) (hp : 0 < p)
    (hs : Short N p)
    (hB : ∀ n x : ℕ, Returns p (n % p) x → x < B) :
    ∃ d : ℕ, 0 < d ∧ ∃ A : ℕ, ∀ n ≥ A,
      min (grundy (n + d)) B = min (grundy n) B := by
  classical
  let L : ℕ → ℕ := fun i =>
    (Finset.range B).sup (fun x => grundy i ^^^ x)
  let K := (Finset.range N).sup L + B + 1
  obtain ⟨T, ht⟩ := late p K hp
  let c : ℕ → ℕ := fun n => min (grundy n) B
  have step (n m : ℕ) (hn : T + N ≤ n) (hm : T + N ≤ m)
      (hr : n % p = m % p)
      (prev : ∀ i, 0 < i → i < N → c (n - i) = c (m - i)) :
      c n ≤ c m := by
    by_contra! hlt
    have hsmall : grundy m < B := by
      dsimp only [c] at hlt
      omega
    have hmn : grundy m < grundy n := by
      dsimp only [c] at hlt
      omega
    have hret := ht m (by omega) (show grundy m < K by
      dsimp only [K]
      omega)
    rw [← hr] at hret
    obtain ⟨i, hiN, hi, heq⟩ :=
      hs n (by omega) (grundy m) hmn hret
    have h₁ : grundy i ^^^ grundy m ≤ L i :=
      Finset.le_sup (f := fun x => grundy i ^^^ x)
        (Finset.mem_range.mpr hsmall)
    have h₂ : L i ≤ (Finset.range N).sup L :=
      Finset.le_sup (f := L) (Finset.mem_range.mpr hiN)
    have hx : grundy i ^^^ grundy m = grundy (n - i) := by
      rw [heq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [hx] at h₁
    have hk : grundy (n - i) < K := by
      dsimp only [K]
      omega
    have hb := hB _ _ (ht (n - i) (by omega) hk)
    have he := prev i hi hiN
    dsimp only [c] at he
    have he' : grundy (m - i) = grundy (n - i) := by omega
    apply ((mex_iff m (grundy m) (by omega)).mp rfl).2
    refine ⟨i, m - i, hi, by omega, by omega, ?_⟩
    rw [he']
    exact heq
  let S := Fin p × (Fin N → Fin (B + 1))
  let state : ℕ → S := fun a =>
    (⟨(T + a) % p, Nat.mod_lt _ hp⟩,
      fun i => ⟨c (T + a + i.val), by
        dsimp only [c]
        omega⟩)
  have pair : ∃ a b : ℕ, a < b ∧ state a = state b := by
    by_contra! h
    have inj : Function.Injective state := by
      intro a b hab
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact (h a b hlt hab).elim
      · exact heq
      · exact (h b a hgt hab.symm).elim
    have inj' : Function.Injective
        (fun i : Fin (Fintype.card S + 1) => state i.val) := by
      intro i j hij
      exact Fin.ext (inj hij)
    have hc := Fintype.card_le_of_injective _ inj'
    rw [Fintype.card_fin] at hc
    omega
  obtain ⟨a, b, hab, he⟩ := pair
  have hphase : (T + a) % p = (T + b) % p :=
    congrArg Fin.val (congrArg Prod.fst he)
  have rep (j : ℕ) : c (T + a + j) = c (T + b + j) := by
    refine Nat.strongRecOn
      (motive := fun i => c (T + a + i) = c (T + b + i)) j ?_
    intro i ih
    by_cases hi : i < N
    · exact congrArg Fin.val
        (congrFun (congrArg Prod.snd he) ⟨i, hi⟩)
    have hr : (T + a + i) % p = (T + b + i) % p := by
      rw [Nat.add_mod (T + a) i p, Nat.add_mod (T + b) i p, hphase]
    have prev (u : ℕ) (hu : 0 < u) (huN : u < N) :
        c (T + a + i - u) = c (T + b + i - u) := by
      rw [show T + a + i - u = T + a + (i - u) by omega,
          show T + b + i - u = T + b + (i - u) by omega]
      exact ih (i - u) (by omega)
    exact le_antisymm
      (step _ _ (by omega) (by omega) hr prev)
      (step _ _ (by omega) (by omega) hr.symm
        (fun u hu huN => (prev u hu huN).symm))
  refine ⟨b - a, by omega, T + a, ?_⟩
  intro n hn
  have h := rep (n - (T + a))
  rw [show T + a + (n - (T + a)) = n by omega,
      show T + b + (n - (T + a)) = n + (b - a) by omega] at h
  exact h.symm

end Stage3Shunt

namespace Arxiv.«2609.30302»

open Stage3Shunt

/-- Exact finite split certificate for a prescribed period and onset. -/
theorem couples_are_forever_period_iff {N p : ℕ}
    (hN : 2 ≤ N) (hp : 0 < p) :
    (∀ n ≥ N, grundy (n + p) = grundy n) ↔
    (∀ n ≥ N, n + 1 < 2 * N → grundy (n + p) = grundy n) ∧
    (∀ a ∈ Finset.Ico N (N + p),
      ∀ b ∈ Finset.Ico N (N + p),
        2 * N + p ≤ a + b + 1 →
          grundy (a + b - p) ≠ grundy a ^^^ grundy b) := by
  exact (factor hN hp).trans (window hN hp)

/-- Periodicity reduces to the even subsequence and absence of
    divergence along every odd arithmetic progression. -/
theorem couples_are_forever_eventually_periodic_iff :
    (∃ p, 0 < p ∧ ∃ N, ∀ n ≥ N, grundy (n + p) = grundy n) ↔
    (∃ q, 0 < q ∧ ∃ N, ∀ n ≥ N,
      grundy (2 * (n + q)) = grundy (2 * n)) ∧
    (∀ a d : ℕ, 0 < d → ∃ M : ℕ, ∀ t : ℕ, ∃ k ≥ t,
      grundy (2 * (a + k * d) + 1) < M) := by
  constructor
  · rintro ⟨p, hp, N, h⟩
    constructor
    · refine ⟨p, hp, N, ?_⟩
      intro n hn
      rw [show 2 * (n + p) = 2 * n + 2 * p by ring]
      exact Stage3Shunt.iterate h (2 * n) (by omega) 2
    · intro a d hd
      refine ⟨grundy (2 * (a + N * d) + 1) + 1, ?_⟩
      intro t
      have htd : t ≤ t * p := by
        simpa using Nat.mul_le_mul_left t hp
      have hNd : N ≤ N * d := by
        simpa using Nat.mul_le_mul_left N hd
      refine ⟨N + t * p, by omega, ?_⟩
      rw [show 2 * (a + (N + t * p) * d) + 1 =
        2 * (a + N * d) + 1 + (2 * t * d) * p by ring]
      rw [Stage3Shunt.iterate h _ (by omega) (2 * t * d)]
      exact Nat.lt_succ_self _
  · rintro ⟨⟨q, hq, R, he⟩, hodd⟩
    let p := 2 * q
    let N := 2 * R + 3
    have hp : 0 < p := by
      dsimp only [p]
      omega
    have hN : 2 < N := by
      dsimp only [N]
      omega
    have hev (n : ℕ) (hn : N ≤ n) (hn₂ : n % 2 = 0) (k : ℕ) :
        grundy (n + k * p) = grundy n := by
      have hnr : R ≤ n / 2 := by
        dsimp only [N] at hn
        omega
      have hi := Stage3Shunt.iterate
        (f := fun j => grundy (2 * j)) (N := R) (p := q)
        he (n / 2) hnr k
      change grundy (2 * (n / 2 + k * q)) =
        grundy (2 * (n / 2)) at hi
      rw [Nat.mul_add, show 2 * (n / 2) = n by omega,
        show 2 * (k * q) = k * p by dsimp only [p]; ring] at hi
      exact hi
    have hs := short_of_even hN hev
    obtain ⟨B, hB⟩ := returns_bound hp hs
    obtain ⟨d, hd, A₀, hc⟩ := capped_period hN hp hs hB
    have small (n : ℕ) (hn : A₀ + N ≤ n) : grundy n < B := by
      by_cases hn₂ : n % 2 = 0
      · apply hB n
        intro t
        have htp : t ≤ t * p := by
          simpa using Nat.mul_le_mul_left t hp
        refine ⟨n + t * p, by omega, ?_, hev n (by omega) hn₂ t⟩
        rw [Nat.add_mod]
        simp
      · obtain ⟨M, hM⟩ := hodd (n / 2) d hd
        obtain ⟨T, ht⟩ := late p M hp
        obtain ⟨k, hk, hlow⟩ := hM T
        have hform : 2 * (n / 2 + k * d) + 1 =
            n + (2 * k) * d := by
          rw [Nat.mul_add, ← Nat.mul_assoc]
          omega
        rw [hform] at hlow
        have hkd : 2 * k ≤ (2 * k) * d := by
          simpa using Nat.mul_le_mul_left (2 * k) hd
        have hr := ht (n + (2 * k) * d) (by omega) hlow
        have hb := hB _ _ hr
        have heq := Stage3Shunt.iterate
          (f := fun j => min (grundy j) B) (N := A₀) (p := d)
          hc n (by omega) (2 * k)
        change min (grundy (n + 2 * k * d)) B =
          min (grundy n) B at heq
        omega
    refine ⟨d, hd, A₀ + N, ?_⟩
    intro n hn
    have h₁ := small n hn
    have h₂ := small (n + d) (by omega)
    have heq := hc n (by omega)
    rw [min_eq_left h₂.le, min_eq_left h₁.le] at heq
    exact heq

end Arxiv.«2609.30302»
