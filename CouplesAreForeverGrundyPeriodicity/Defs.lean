module

public import Mathlib.Data.Nat.Lattice
public import Mathlib.Data.Finset.Interval
public import Mathlib.Tactic

@[expose] public section

namespace Arxiv.«2609.30302»

noncomputable def grundy (n : ℕ) : ℕ :=
  if n ≤ 2 then 0 else
    sInf {m | ∀ a ∈ Finset.Ico 1 n, m ≠ grundy a ^^^ grundy (n - a)}
termination_by n
decreasing_by
  all_goals
    simp only [Finset.mem_Ico] at *
    omega

end Arxiv.«2609.30302»

namespace Stage3Shunt

open Arxiv.«2609.30302»

def Cut (n x : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧
    x = grundy a ^^^ grundy b

def LiftAnchor (N p : ℕ) : Prop :=
  ∀ n ≥ N, ∀ x < grundy n, Cut (n + p) x

abbrev A (N p : ℕ) : Prop := LiftAnchor N p

def J (N p : ℕ) : Prop :=
  ∀ n ≥ N, ¬ Cut (n + p) (grundy n)

def Seed (N p : ℕ) : Prop :=
  ∀ n ≥ N, n + 1 < 2 * N → grundy (n + p) = grundy n

def Core (N p : ℕ) : Prop :=
  ∀ a ∈ Finset.Ico N (N + p),
    ∀ b ∈ Finset.Ico N (N + p),
      2 * N + p ≤ a + b + 1 →
        grundy (a + b - p) ≠ grundy a ^^^ grundy b

def Returns (p r x : ℕ) : Prop :=
  ∀ t : ℕ, ∃ n ≥ t, n % p = r ∧ grundy n = x

def Short (N p : ℕ) : Prop :=
  ∀ n ≥ N, ∀ x < grundy n, Returns p (n % p) x →
    ∃ i < N, 0 < i ∧ x = grundy i ^^^ grundy (n - i)

end Stage3Shunt

namespace Arxiv.«2609.30302»

open Stage3Shunt

end Arxiv.«2609.30302»
