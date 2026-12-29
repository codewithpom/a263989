import Mathlib
open Equiv Finset
namespace A263989

/-- `b` is at distance at most one from `a`. -/
def Near {L : ℕ} (a b : Fin L) : Prop := (b : ℕ) ≤ a + 1 ∧ (a : ℕ) ≤ b + 1
instance {L : ℕ} (a b : Fin L) : Decidable (Near a b) := by unfold Near; infer_instance

def A (L : ℕ) : ℕ := Fintype.card {τ : Perm (Fin L) // ∀ a, Near a (τ a)}

theorem near_zero_case {L : ℕ} (e : Perm (Fin L)) :
    (∀ a, Near a (Perm.decomposeFin.symm (0, e) a)) ↔ ∀ a, Near a (e a) := by
  constructor
  · intro h a
    have := h a.succ
    simp [Near] at this ⊢
    omega
  · intro h a
    refine Fin.cases ?_ (fun x => ?_) a
    · simp [Near]
    · have := h x
      simp [Near] at this ⊢
      omega

theorem near_one_case {L : ℕ} (e : Perm (Fin (L+1))) :
    (∀ a, Near a (Perm.decomposeFin.symm (1, e) a)) ↔ (∀ a, Near a (e a)) ∧ e 0 = 0 := by
  have key : ∀ x : Fin (L+1), ((Perm.decomposeFin.symm (1, e) x.succ : Fin (L+2)) : ℕ)
      = if e x = 0 then 0 else (e x : ℕ) + 1 := by
    intro x
    rw [Perm.decomposeFin_symm_apply_succ]
    by_cases hx : e x = 0
    · simp [hx]
    · have h1 : (e x).succ ≠ (0 : Fin (L+2)) := Fin.succ_ne_zero _
      have h2 : (e x).succ ≠ (1 : Fin (L+2)) := by
        intro h; apply hx; apply Fin.succ_injective; simpa using h
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [hx]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := e.surjective 0
    have hz0 : z = 0 := by
      have := h z.succ
      simp only [Near, key, hz, ite_true, Fin.val_succ] at this
      rw [Fin.ext_iff, Fin.val_zero]; omega
    subst hz0
    refine ⟨fun a => ?_, hz⟩
    by_cases ha : e a = 0
    · have : a = 0 := e.injective (ha.trans hz.symm)
      subst this; simp [Near, hz]
    · have := h a.succ
      simp only [Near, key, ha, ite_false, Fin.val_succ] at this ⊢
      omega
  · rintro ⟨h, h0⟩ a
    refine Fin.cases ?_ (fun x => ?_) a
    · simp [Near]
    · by_cases hx : e x = 0
      · have : x = 0 := e.injective (hx.trans h0.symm)
        subst this; simp [Near, hx]
      · have := h x
        simp only [Near, key, hx, ite_false, Fin.val_succ] at this ⊢
        omega

theorem split {L : ℕ} (P : Perm (Fin (L+1)) → Prop) [DecidablePred P] :
    Fintype.card {σ // P σ} = ∑ p : Fin (L+1), Fintype.card {e : Perm (Fin L) // P (Perm.decomposeFin.symm (p, e))} := by
  classical
  rw [← Fintype.card_sigma]
  refine Fintype.card_congr ?_
  refine (Equiv.subtypeEquiv Perm.decomposeFin (q := fun x => P (Perm.decomposeFin.symm x)) (by simp)).trans ?_
  exact { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩, invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }

theorem A_fix (L : ℕ) : Fintype.card {e : Perm (Fin (L+1)) // (∀ a, Near a (e a)) ∧ e 0 = 0} = A L := by
  classical
  rw [split, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · refine Fintype.card_congr (Equiv.subtypeEquivRight fun e => ?_)
    rw [near_zero_case]; simp
  · intro p _
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨e, _, h⟩ => Fin.succ_ne_zero p (by simp at h)⟩

theorem A_rec (L : ℕ) : A (L+2) = A (L+1) + A L := by
  classical
  unfold A
  rw [split, Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · congr 1
    · exact Fintype.card_congr (Equiv.subtypeEquivRight fun e => near_zero_case e)
    · rw [← A.eq_1 L, ← A_fix L]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun e => near_one_case e)
  · intro p _
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨e, h⟩ => ?_⟩
    have := h 0
    simp [Near] at this

theorem A_fib : ∀ L, A L = Nat.fib (L+1)
  | 0 => by decide
  | 1 => by decide
  | L+2 => by rw [A_rec, A_fib (L+1), A_fib L, Nat.fib_add_two (n := L+1), add_comm]

/-! ### Chains -/

/-- If the positions split into chains and the allowed moves are exactly "stay in your chain and
move by at most one place", the allowed permutations are counted by a product of Fibonacci numbers. -/
theorem chain_count {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (L : ι → ℕ) (e : α ≃ Σ i, Fin (L i)) (S : α → α → Prop) [DecidableRel S]
    (hS : ∀ p q, S p q ↔ ∃ i a b, e p = ⟨i, a⟩ ∧ e q = ⟨i, b⟩ ∧ Near a b) :
    Fintype.card {σ : Perm α // ∀ p, S p (σ p)} = ∏ i, Nat.fib (L i + 1) := by
  classical
  have h1 : ∏ i, Nat.fib (L i + 1) = Fintype.card (∀ i, {τ : Perm (Fin (L i)) // ∀ a, Near a (τ a)}) := by
    rw [Fintype.card_pi]; exact Finset.prod_congr rfl fun i _ => (A_fib (L i)).symm
  rw [h1]
  symm
  let f : (∀ i, {τ : Perm (Fin (L i)) // ∀ a, Near a (τ a)}) → {σ : Perm α // ∀ p, S p (σ p)} := fun t =>
    ⟨(e.trans (Equiv.sigmaCongrRight fun i => (t i).1)).trans e.symm, fun p => by
      rw [hS]
      refine ⟨(e p).1, (e p).2, (t (e p).1).1 (e p).2, rfl, ?_, (t (e p).1).2 _⟩
      simp [Equiv.sigmaCongrRight]⟩
  refine Fintype.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro t u h
    funext i
    apply Subtype.ext; apply Equiv.ext; intro a
    have h2 := congrArg (fun s => e (s.1 (e.symm ⟨i, a⟩))) h
    simpa [f, Equiv.sigmaCongrRight] using h2
  · rintro ⟨σ, hσ⟩
    have hx : ∀ i (a : Fin (L i)), ∃ b, e (σ (e.symm ⟨i, a⟩)) = ⟨i, b⟩ ∧ Near a b := by
      intro i a
      obtain ⟨j, a', b, h1, h2, h3⟩ := (hS _ _).1 (hσ (e.symm ⟨i, a⟩))
      rw [Equiv.apply_symm_apply] at h1
      cases h1
      exact ⟨b, h2, h3⟩
    choose g hg hn using hx
    have ginj : ∀ i, Function.Injective (g i) := by
      intro i a b hab
      have : e (σ (e.symm ⟨i, a⟩)) = e (σ (e.symm ⟨i, b⟩)) := by rw [hg, hg, hab]
      have := e.symm.injective (σ.injective (e.injective this))
      simpa using this
    refine ⟨fun i => ⟨Equiv.ofBijective (g i) (Finite.injective_iff_bijective.1 (ginj i)), fun a => hn i a⟩, ?_⟩
    apply Subtype.ext; apply Equiv.ext; intro p
    apply e.injective
    obtain ⟨⟨i, a⟩, rfl⟩ := e.symm.surjective p
    simp [f, Equiv.sigmaCongrRight, hg]

/-! ### The grid -/

/-- The allowed moves: stay, or move by (1,2), or by (-1,-2). -/
def Step {N M : ℕ} (p q : Fin N × Fin M) : Prop :=
  q = p ∨ ((q.1 : ℕ) = p.1 + 1 ∧ (q.2 : ℕ) = p.2 + 2) ∨ ((p.1 : ℕ) = q.1 + 1 ∧ (p.2 : ℕ) = q.2 + 2)
instance {N M : ℕ} : DecidableRel (@Step N M) := fun p q => by unfold Step; infer_instance

/-- Permutations of an `N` by `M` grid that use only allowed moves. -/
def G (N M : ℕ) : ℕ := Fintype.card {σ : Perm (Fin N × Fin M) // ∀ p, Step p (σ p)}

/-- The table of A263989: arrays with `n+1` rows and `k+1` columns. -/
def T (n k : ℕ) : ℕ := G (n+1) (k+1)

/-- First cells of chains. -/
abbrev Start (N M : ℕ) := {s : Fin N × Fin M // (s.1 : ℕ) = 0 ∨ (s.2 : ℕ) < 2}
/-- Length of the chain that starts at `s`. -/
def len {N M : ℕ} (s : Start N M) : ℕ := min (N - s.1.1) ((M + 1 - s.1.2) / 2)

def depth {N M : ℕ} (p : Fin N × Fin M) : ℕ := min (p.1 : ℕ) ((p.2 : ℕ) / 2)

def toChain {N M : ℕ} (p : Fin N × Fin M) : Σ s : Start N M, Fin (len s) :=
  ⟨⟨(⟨p.1 - depth p, by have := p.1.2; omega⟩, ⟨p.2 - 2 * depth p, by have := p.2.2; omega⟩),
      by unfold depth; dsimp only; omega⟩,
    ⟨depth p, by have := p.1.2; have := p.2.2; unfold len depth; dsimp only; omega⟩⟩

def ofChain {N M : ℕ} (x : Σ s : Start N M, Fin (len s)) : Fin N × Fin M :=
  (⟨x.1.1.1 + x.2, by have := x.2.2; unfold len at this; omega⟩,
   ⟨x.1.1.2 + 2 * x.2, by have := x.2.2; unfold len at this; omega⟩)

theorem sigma_eq {N M : ℕ} {x y : Σ s : Start N M, Fin (len s)}
    (h1 : (x.1.1.1 : ℕ) = y.1.1.1) (h2 : (x.1.1.2 : ℕ) = y.1.1.2) (h3 : (x.2 : ℕ) = y.2) : x = y := by
  obtain ⟨⟨⟨a, b⟩, h⟩, i⟩ := x
  obtain ⟨⟨⟨c, d⟩, h'⟩, j⟩ := y
  have hac : a = c := Fin.ext h1
  have hbd : b = d := Fin.ext h2
  subst hac hbd
  have : i = j := Fin.ext h3
  subst this; rfl

def chainEquiv (N M : ℕ) : Fin N × Fin M ≃ Σ s : Start N M, Fin (len s) where
  toFun := toChain
  invFun := ofChain
  left_inv p := by
    apply Prod.ext <;> apply Fin.ext <;> simp only [ofChain, toChain, depth] <;> omega
  right_inv x := by
    have hs := x.1.2
    apply sigma_eq <;> simp only [ofChain, toChain, depth] <;> omega

theorem step_iff {N M : ℕ} (p q : Fin N × Fin M) :
    Step p q ↔ ∃ i a b, chainEquiv N M p = ⟨i, a⟩ ∧ chainEquiv N M q = ⟨i, b⟩ ∧ Near a b := by
  constructor
  · intro h
    have hv : ((q.1 : ℕ) - depth q = p.1 - depth p ∧ (q.2 : ℕ) - 2 * depth q = p.2 - 2 * depth p) ∧
        depth q ≤ depth p + 1 ∧ depth p ≤ depth q + 1 := by
      unfold depth
      rcases h with h | h | h
      · subst h; omega
      · omega
      · omega
    refine ⟨(toChain p).1, (toChain p).2, ⟨depth q, ?_⟩, rfl, ?_, hv.2⟩
    · have := p.1.2; have := p.2.2; have := q.1.2; have := q.2.2
      unfold len toChain; dsimp only
      unfold depth at *; omega
    · exact sigma_eq hv.1.1 hv.1.2 rfl
  · rintro ⟨i, a, b, hp, hq, hn⟩
    have hp' : p = ofChain ⟨i, a⟩ := by rw [← hp]; exact ((chainEquiv N M).left_inv p).symm
    have hq' : q = ofChain ⟨i, b⟩ := by rw [← hq]; exact ((chainEquiv N M).left_inv q).symm
    subst hp' hq'
    obtain ⟨h1, h2⟩ := hn
    by_cases hab : (a : ℕ) = b
    · left; have : a = b := Fin.ext hab
      rw [this]
    · right; simp only [ofChain]; omega

/-- Contribution of a cell at depth `t` in its chain. -/
noncomputable def rho (t : ℕ) : ℚ := (Nat.fib (t+2) : ℚ) / Nat.fib (t+1)

theorem prod_rho (L : ℕ) : ∏ t ∈ range L, rho t = Nat.fib (L+1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [prod_range_succ, ih, rho]
    have : (Nat.fib (L+1) : ℚ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.2 (Nat.succ_pos L)).ne'
    field_simp

/-- Every cell contributes one ratio of Fibonacci numbers. -/
theorem G_formula (N M : ℕ) : (G N M : ℚ) = ∏ r ∈ range N, ∏ c ∈ range M, rho (min r (c/2)) := by
  have h := chain_count (fun s : Start N M => len s) (chainEquiv N M) Step step_iff
  have hG : G N M = ∏ s : Start N M, Nat.fib (len s + 1) := by
    unfold G; convert h
  rw [hG]; push_cast
  calc ∏ s : Start N M, (Nat.fib (len s + 1) : ℚ)
      = ∏ s : Start N M, ∏ t : Fin (len s), rho t := by
        refine prod_congr rfl fun s _ => ?_
        rw [← prod_rho, Finset.prod_range]
    _ = ∏ x : Σ s : Start N M, Fin (len s), rho x.2 := by rw [Fintype.prod_sigma]
    _ = ∏ p : Fin N × Fin M, rho (depth p) := by
        rw [← (chainEquiv N M).prod_comp]; rfl
    _ = _ := by
        rw [Fintype.prod_prod_type, Finset.prod_range]
        refine prod_congr rfl fun r _ => ?_
        rw [Finset.prod_range]; rfl

/-! ### The conjectured recurrences -/

theorem G_col (N M : ℕ) (h : N ≤ M/2 + 1) : G N (M+1) = Nat.fib (N+1) * G N M := by
  have : (G N (M+1) : ℚ) = Nat.fib (N+1) * G N M := by
    rw [G_formula, G_formula, ← prod_rho N, ← prod_mul_distrib]
    refine prod_congr rfl fun r hr => ?_
    rw [prod_range_succ, mul_comm]
    have : min r (M/2) = r := by have := mem_range.1 hr; omega
    rw [this]
  exact_mod_cast this

theorem prod_half (M : ℕ) : ∏ c ∈ range M, rho (c/2) = Nat.fib ((M+1)/2 + 1) * Nat.fib (M/2 + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [prod_range_succ, ih, rho]
    have hp : ∀ j, (Nat.fib (j+1) : ℚ) ≠ 0 := fun j => by exact_mod_cast (Nat.fib_pos.2 (Nat.succ_pos j)).ne'
    have h1 := hp (M/2)
    rcases Nat.even_or_odd' M with ⟨j, rfl | rfl⟩
    · have e1 : (2*j+1)/2 = j := by omega
      have e2 : 2*j/2 = j := by omega
      have e3 : (2*j+1+1)/2 = j+1 := by omega
      rw [e1, e2, e3]; have := hp j; field_simp
    · have e1 : (2*j+1+1)/2 = j+1 := by omega
      have e2 : (2*j+1)/2 = j := by omega
      have e3 : (2*j+1+1+1)/2 = j+1 := by omega
      rw [e1, e2, e3]; have := hp j; field_simp

theorem G_row (N M : ℕ) (h : (M+1)/2 ≤ N + 1) :
    G (N+1) M = Nat.fib ((M+1)/2 + 1) * Nat.fib (M/2 + 1) * G N M := by
  have : (G (N+1) M : ℚ) = Nat.fib ((M+1)/2 + 1) * Nat.fib (M/2 + 1) * G N M := by
    rw [G_formula, G_formula, prod_range_succ, mul_comm, ← prod_half]
    congr 1
    refine prod_congr rfl fun c hc => ?_
    have : min N (c/2) = c/2 := by have := mem_range.1 hc; omega
    rw [this]
  exact_mod_cast this

/-- **Rows.** For every `k ≥ 2n` (and `k ≥ 1`), `T(n,k) = F(n+2) * T(n,k-1)`. -/
theorem row_recurrence (n k : ℕ) (hk : 1 ≤ k) (h : 2 * n ≤ k) : T n k = Nat.fib (n+2) * T n (k-1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k-1, by omega⟩
  exact G_col (n+1) (m+1) (by omega)

/-- **Columns.** For every `n ≥ 1` with `n + 1 ≥ ⌈(k+1)/2⌉`,
`T(n,k) = F(⌈(k+1)/2⌉+1) * F(⌊(k+1)/2⌋+1) * T(n-1,k)`. -/
theorem column_recurrence (n k : ℕ) (hn : 1 ≤ n) (h : (k+2)/2 ≤ n + 1) :
    T n k = Nat.fib ((k+2)/2 + 1) * Nat.fib ((k+1)/2 + 1) * T (n-1) k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  exact G_row (m+1) (k+1) (by omega)

/-- The seven empirical column formulas of A263989. -/
theorem columns_oeis (n : ℕ) :
    (2 ≤ n → T n 1 = T (n-1) 1) ∧ (2 ≤ n → T n 2 = 2 * T (n-1) 2) ∧ (2 ≤ n → T n 3 = 4 * T (n-1) 3) ∧
    (2 ≤ n → T n 4 = 6 * T (n-1) 4) ∧ (2 ≤ n → T n 5 = 9 * T (n-1) 5) ∧
    (2 < n → T n 6 = 15 * T (n-1) 6) ∧ (2 < n → T n 7 = 25 * T (n-1) 7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hn <;>
    rw [column_recurrence n _ (by omega) (by omega)] <;> norm_num [Nat.fib_add_two]

/-- The seven empirical row formulas of A263989. -/
theorem rows_oeis (k : ℕ) :
    (1 < k → T 1 k = 2 * T 1 (k-1)) ∧ (3 < k → T 2 k = 3 * T 2 (k-1)) ∧ (5 < k → T 3 k = 5 * T 3 (k-1)) ∧
    (7 < k → T 4 k = 8 * T 4 (k-1)) ∧ (9 < k → T 5 k = 13 * T 5 (k-1)) ∧
    (11 < k → T 6 k = 21 * T 6 (k-1)) ∧ (13 < k → T 7 k = 34 * T 7 (k-1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hk <;>
    rw [row_recurrence _ k (by omega) (by omega)] <;> norm_num [Nat.fib_add_two]

end A263989

#print axioms A263989.row_recurrence
#print axioms A263989.columns_oeis
#print axioms A263989.rows_oeis
