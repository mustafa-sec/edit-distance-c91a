/-
  C91a/EditDist.lean: Standalone Pure Lean 4.36.0 (`Init`-only) formalization of
  exact Levenshtein edit distance on binary strings, its equivalence with valid
  single-letter edit scripts, fundamental symmetry/Lipschitz/adjustment properties,
  and exact finite-string expectation sums `sumEd n`.
-/

namespace C91a

/-! ### Bitstream Representation & Finite Integer Sums -/

/-- Bit `t` of natural number `x` (little-endian: bit 0 is `x % 2 == 1`). -/
def bitFn (x : Nat) (t : Nat) : Bool :=
  ((x / 2 ^ t) % 2) == 1

theorem bitFn_zero (x : Nat) : bitFn x 0 = (x % 2 == 1) := by
  simp [bitFn]

theorem bitFn_double_zero (x : Nat) : bitFn (2 * x) 0 = false := by
  simp [bitFn]

theorem bitFn_double_succ_zero (x : Nat) : bitFn (2 * x + 1) 0 = true := by
  simp [bitFn]

theorem bitFn_double_succ (x t : Nat) : bitFn (2 * x) (t + 1) = bitFn x t := by
  unfold bitFn
  have h : 2 * x / 2 ^ (t + 1) = x / 2 ^ t := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_div_mul_left _ _ (by omega)]
  rw [h]

theorem bitFn_double_succ_succ (x t : Nat) : bitFn (2 * x + 1) (t + 1) = bitFn x t := by
  unfold bitFn
  have h : (2 * x + 1) / 2 ^ (t + 1) = x / 2 ^ t := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, ← Nat.div_div_eq_div_mul]
    have h1 : (2 * x + 1) / 2 = x := by omega
    rw [h1]
  rw [h]

theorem bitFn_mod_pow (x n t : Nat) (ht : t < n) : bitFn (x % 2 ^ n) t = bitFn x t := by
  unfold bitFn
  have hpow : 2 ^ n = 2 ^ t * 2 ^ (n - t) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt ht)]
  have hdiv : (x % 2 ^ n) / 2 ^ t = (x / 2 ^ t) % 2 ^ (n - t) := by
    rw [hpow, Nat.mod_mul_right_div_self]
  rw [hdiv]
  have heven : 2 ∣ 2 ^ (n - t) := by
    have hk : n - t = (n - t - 1) + 1 := by omega
    rw [hk, Nat.pow_succ]
    exact Nat.dvd_mul_left 2 _
  rw [Nat.mod_mod_of_dvd _ heven]

/-- Finite sum over `0 .. n - 1` in `Int`. -/
def finSumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSumInt n f + f n

/-- Finite sum over `0 .. n - 1` in `Nat`. -/
def finSumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSumNat n f + f n

theorem finSumInt_ofNat (n : Nat) (f : Nat → Nat) :
    finSumInt n (fun i => (f i : Int)) = (finSumNat n f : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumInt, finSumNat, ih]
    omega

theorem finSumInt_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    finSumInt n f = finSumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumInt]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem finSumInt_add (n : Nat) (f g : Nat → Int) :
    finSumInt n (fun i => f i + g i) = finSumInt n f + finSumInt n g := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih => simp only [finSumInt, ih]; omega

theorem finSumInt_sub (n : Nat) (f g : Nat → Int) :
    finSumInt n (fun i => f i - g i) = finSumInt n f - finSumInt n g := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih => simp only [finSumInt, ih]; omega

theorem finSumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    finSumInt n (fun i => c * f i) = c * finSumInt n f := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt, ih, Int.mul_add]

theorem finSumInt_const (n : Nat) (c : Int) :
    finSumInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt, ih]
    have h : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul]

theorem finSumInt_le (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i ≤ g i) :
    finSumInt n f ≤ finSumInt n g := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

theorem finSumInt_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ finSumInt n f := by
  have h0 : finSumInt n (fun _ => (0 : Int)) = 0 := by rw [finSumInt_const]; simp
  rw [← h0]
  exact finSumInt_le n _ f h

theorem finSumInt_swap (m n : Nat) (f : Nat → Nat → Int) :
    finSumInt m (fun i => finSumInt n (fun j => f i j)) =
    finSumInt n (fun j => finSumInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSumInt]
    symm
    have : finSumInt n (fun _ => (0 : Int)) = 0 := by rw [finSumInt_const]; simp
    exact this
  | succ m ih =>
    simp only [finSumInt, ih, finSumInt_add]

theorem finSumInt_split_even_odd (m : Nat) (f : Nat → Int) :
    finSumInt (2 * m) f = finSumInt m (fun i => f (2 * i)) + finSumInt m (fun i => f (2 * i + 1)) := by
  induction m with
  | zero => simp [finSumInt]
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2]
    simp only [finSumInt, ih]
    omega

theorem finSumInt_two_pow_succ (k : Nat) (f : Nat → Int) :
    finSumInt (2 ^ (k + 1)) f =
    finSumInt (2 ^ k) (fun i => f (2 * i)) + finSumInt (2 ^ k) (fun i => f (2 * i + 1)) := by
  have h : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [h, finSumInt_split_even_odd]

theorem finSumInt_split_add (a b : Nat) (f : Nat → Int) :
    finSumInt (a + b) f = finSumInt a f + finSumInt b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [finSumInt]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [finSumInt, ih]
    omega

theorem finSumInt_periodic (k m : Nat) (f : Nat → Int)
    (hper : ∀ x, f (x % m) = f x) :
    finSumInt (k * m) f = (k : Int) * finSumInt m f := by
  induction k with
  | zero => simp [finSumInt]
  | succ k ih =>
    have hmul : (k + 1) * m = k * m + m := by rw [Nat.add_mul, Nat.one_mul]
    rw [hmul, finSumInt_split_add, ih]
    have hseg : finSumInt m (fun i => f (k * m + i)) = finSumInt m f := by
      apply finSumInt_congr
      intro i hi
      rw [← hper (k * m + i)]
      have hmod : (k * m + i) % m = i := by
        rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]
      rw [hmod]
    rw [hseg]
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hk, Int.add_mul, Int.one_mul]

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Elementary Cauchy–Schwarz inequality for finite `Int` sums:
    `(∑ f)^2 ≤ n * ∑ (f^2)`. -/
theorem finSumInt_cauchy_schwarz (n : Nat) (f : Nat → Int) :
    finSumInt n f * finSumInt n f ≤ (n : Int) * finSumInt n (fun i => f i * f i) := by
  have hnn : 0 ≤ finSumInt n (fun i => finSumInt n (fun j => (f i - f j) * (f i - f j))) := by
    apply finSumInt_nonneg; intro i _
    apply finSumInt_nonneg; intro j _
    exact int_sq_nonneg (f i - f j)
  have hexp :
      finSumInt n (fun i => finSumInt n (fun j => (f i - f j) * (f i - f j))) =
      2 * ((n : Int) * finSumInt n (fun i => f i * f i) - finSumInt n f * finSumInt n f) := by
    have hinner : ∀ i,
        finSumInt n (fun j => (f i - f j) * (f i - f j)) =
        (n : Int) * (f i * f i) - 2 * (f i * finSumInt n f) + finSumInt n (fun j => f j * f j) := by
      intro i
      have hsq : ∀ j, (f i - f j) * (f i - f j) = f i * f i - 2 * (f i * f j) + f j * f j := by
        intro j
        have h1 : (f i - f j) * (f i - f j) = f i * f i - f i * f j - f j * f i + f j * f j := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
        rw [h1, Int.mul_comm (f j) (f i)]; omega
      rw [finSumInt_congr n _ _ (fun j _ => hsq j)]
      rw [finSumInt_add, finSumInt_sub, finSumInt_const]
      rw [finSumInt_mul_left n 2, finSumInt_mul_left n (f i)]
    rw [finSumInt_congr n _ _ (fun i _ => hinner i)]
    rw [finSumInt_add, finSumInt_sub, finSumInt_mul_left n (n : Int)]
    rw [finSumInt_mul_left n 2]
    have hmulr : finSumInt n (fun i => f i * finSumInt n f) = finSumInt n f * finSumInt n f := by
      rw [finSumInt_congr n _ (fun i => finSumInt n f * f i) (fun i _ => Int.mul_comm _ _)]
      rw [finSumInt_mul_left]
    rw [hmulr, finSumInt_const]
    omega
  omega

/-! ### Exact Levenshtein Edit Distance -/

/-- Exact Wagner–Fischer Levenshtein edit distance between `X[0..i-1]` and `Y[0..j-1]`
    (single-letter insertion, deletion, and substitution each cost `1`; match costs `0`). -/
def ed (X Y : Nat → Bool) : Nat → Nat → Nat
  | 0, j => j
  | i + 1, 0 => i + 1
  | i + 1, j + 1 =>
    min (ed X Y i j + (if X i == Y j then 0 else 1))
      (min (ed X Y i (j + 1) + 1) (ed X Y (i + 1) j + 1))

theorem ed_zero_left (X Y : Nat → Bool) (j : Nat) : ed X Y 0 j = j := by
  simp [ed]

theorem ed_zero_right (X Y : Nat → Bool) (i : Nat) : ed X Y i 0 = i := by
  cases i <;> simp [ed]

theorem ed_succ_succ (X Y : Nat → Bool) (i j : Nat) :
    ed X Y (i + 1) (j + 1) =
    min (ed X Y i j + (if X i == Y j then 0 else 1))
      (min (ed X Y i (j + 1) + 1) (ed X Y (i + 1) j + 1)) := by
  simp [ed]

theorem ed_del (X Y : Nat → Bool) (i j : Nat) : ed X Y (i + 1) j ≤ ed X Y i j + 1 := by
  cases j with
  | zero => simp [ed_zero_right]
  | succ j =>
    rw [ed_succ_succ]
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)

theorem ed_ins (X Y : Nat → Bool) (i j : Nat) : ed X Y i (j + 1) ≤ ed X Y i j + 1 := by
  cases i with
  | zero => simp [ed_zero_left]
  | succ i =>
    rw [ed_succ_succ]
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)

theorem ed_sub (X Y : Nat → Bool) (i j : Nat) :
    ed X Y (i + 1) (j + 1) ≤ ed X Y i j + (if X i == Y j then 0 else 1) := by
  rw [ed_succ_succ]
  exact Nat.min_le_left _ _

theorem ed_sym (X Y : Nat → Bool) (i j : Nat) : ed X Y i j = ed Y X j i := by
  induction i generalizing j with
  | zero => rw [ed_zero_left, ed_zero_right]
  | succ i ih =>
    induction j with
    | zero => rw [ed_zero_right, ed_zero_left]
    | succ j ihj =>
      rw [ed_succ_succ, ed_succ_succ, ih (j + 1), ih j, ihj]
      have hbeq : (X i == Y j) = (Y j == X i) := by cases X i <;> cases Y j <;> rfl
      rw [hbeq, Nat.min_comm (ed Y X (j + 1) i + 1) (ed Y X j (i + 1) + 1)]

theorem ed_flip (X Y : Nat → Bool) (i j : Nat) :
    ed (fun t => !X t) (fun t => !Y t) i j = ed X Y i j := by
  induction i generalizing j with
  | zero => rw [ed_zero_left, ed_zero_left]
  | succ i ih =>
    induction j with
    | zero => rw [ed_zero_right, ed_zero_right]
    | succ j ihj =>
      rw [ed_succ_succ, ed_succ_succ, ih (j + 1), ih j, ihj]
      have hbeq : ((!X i) == (!Y j)) = (X i == Y j) := by cases X i <;> cases Y j <;> rfl
      rw [hbeq]

theorem ed_congr (X Y X' Y' : Nat → Bool) (i j : Nat)
    (hX : ∀ t < i, X t = X' t) (hY : ∀ t < j, Y t = Y' t) :
    ed X Y i j = ed X' Y' i j := by
  induction i generalizing j with
  | zero => rw [ed_zero_left, ed_zero_left]
  | succ i ih =>
    induction j with
    | zero => rw [ed_zero_right, ed_zero_right]
    | succ j ihj =>
      rw [ed_succ_succ, ed_succ_succ]
      rw [hX i (by omega), hY j (by omega)]
      rw [ih j (fun t ht => hX t (by omega)) (fun t ht => hY t (by omega))]
      rw [ih (j + 1) (fun t ht => hX t (by omega)) hY]
      rw [ihj (fun t ht => hY t (by omega))]

private theorem le_min_three {m a b c : Nat} (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c) :
    m ≤ min a (min b c) :=
  Nat.le_min.mpr ⟨ha, Nat.le_min.mpr ⟨hb, hc⟩⟩

theorem ed_lipschitz_x_rev (X Y : Nat → Bool) (i j : Nat) :
    ed X Y i j ≤ ed X Y (i + 1) j + 1 := by
  induction i generalizing j with
  | zero =>
    rw [ed_zero_left]
    induction j with
    | zero => simp [ed_zero_right]
    | succ j ihj =>
      rw [ed_succ_succ]
      have h1 : j ≤ ed X Y 0 j + (if X 0 == Y j then 0 else 1) := by rw [ed_zero_left]; omega
      have h2 : j ≤ ed X Y 0 (j + 1) + 1 := by rw [ed_zero_left]; omega
      have h3 : j ≤ ed X Y (0 + 1) j + 1 := ihj
      have hm := le_min_three h1 h2 h3
      omega
  | succ i ih =>
    induction j with
    | zero => rw [ed_zero_right, ed_zero_right]; omega
    | succ j ihj =>
      rw [ed_succ_succ X Y (i + 1) j]
      have h1 : ed X Y (i + 1) (j + 1) ≤ ed X Y (i + 1) j + (if X (i + 1) == Y j then 0 else 1) + 1 := by
        have := ed_ins X Y (i + 1) j; omega
      have h2 : ed X Y (i + 1) (j + 1) ≤ (ed X Y (i + 1) (j + 1) + 1) + 1 := by omega
      have h3 : ed X Y (i + 1) (j + 1) ≤ (ed X Y (i + 1 + 1) j + 1) + 1 := by
        have := ed_ins X Y (i + 1) j; omega
      have hmin : ed X Y (i + 1) (j + 1) - 1 ≤
          min (ed X Y (i + 1) j + (if X (i + 1) == Y j then 0 else 1))
            (min (ed X Y (i + 1) (j + 1) + 1) (ed X Y (i + 1 + 1) j + 1)) :=
        le_min_three (by omega) (by omega) (by omega)
      omega

theorem ed_lipschitz_y_rev (X Y : Nat → Bool) (i j : Nat) :
    ed X Y i j ≤ ed X Y i (j + 1) + 1 := by
  rw [ed_sym X Y i j, ed_sym X Y i (j + 1)]
  exact ed_lipschitz_x_rev Y X j i

theorem ed_add_x_le (X Y : Nat → Bool) (i k j : Nat) :
    ed X Y (i + k) j ≤ ed X Y i j + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : i + (k + 1) = (i + k) + 1 := by omega
    rw [hadd]
    have := ed_del X Y (i + k) j
    omega

theorem ed_sub_x_le (X Y : Nat → Bool) (i k j : Nat) :
    ed X Y i j ≤ ed X Y (i + k) j + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : i + (k + 1) = (i + k) + 1 := by omega
    rw [hadd]
    have := ed_lipschitz_x_rev X Y (i + k) j
    omega

theorem ed_add_y_le (X Y : Nat → Bool) (i j k : Nat) :
    ed X Y i (j + k) ≤ ed X Y i j + k := by
  rw [ed_sym X Y i (j + k), ed_sym X Y i j]
  exact ed_add_x_le Y X j k i

theorem ed_sub_y_le (X Y : Nat → Bool) (i j k : Nat) :
    ed X Y i j ≤ ed X Y i (j + k) + k := by
  rw [ed_sym X Y i j, ed_sym X Y i (j + k)]
  exact ed_sub_x_le Y X j k i

/-- **End-of-string triangle adjustment**:
    Whenever `i + j = 2 * n` or `i + j + 1 = 2 * n`, converting `(i, j)` to `(n, n)`
    adds at most `|i - j|` edits. -/
theorem ed_adjust (X Y : Nat → Bool) (i j n : Nat)
    (hsum : i + j = 2 * n ∨ i + j + 1 = 2 * n) :
    (ed X Y n n : Int) ≤ (ed X Y i j : Int) + Int.natAbs ((i : Int) - (j : Int)) := by
  by_cases hij : i ≤ j
  · have hni : i ≤ n := by omega
    have hnj : n ≤ j := by omega
    have h1 : ed X Y n j ≤ ed X Y i j + (n - i) := by
      have hk := ed_add_x_le X Y i (n - i) j
      rwa [Nat.add_sub_cancel' hni] at hk
    have h2 : ed X Y n n ≤ ed X Y n j + (j - n) := by
      have hk := ed_sub_y_le X Y n n (j - n)
      rwa [Nat.add_sub_cancel' hnj] at hk
    have habs : Int.natAbs ((i : Int) - (j : Int)) = j - i := by omega
    omega
  · have hni : n ≤ i := by omega
    have hnj : j ≤ n := by omega
    have h1 : ed X Y i n ≤ ed X Y i j + (n - j) := by
      have hk := ed_add_y_le X Y i j (n - j)
      rwa [Nat.add_sub_cancel' hnj] at hk
    have h2 : ed X Y n n ≤ ed X Y i n + (i - n) := by
      have hk := ed_sub_x_le X Y n (i - n) n
      rwa [Nat.add_sub_cancel' hni] at hk
    have habs : Int.natAbs ((i : Int) - (j : Int)) = i - j := by omega
    omega

/-! ### Equivalence with Inductive Edit Scripts (Definition Validation) -/

/-- Prefix list `X[0..k-1]` in reverse order (head is `X (k - 1)`), matching `ed` recursion. -/
def revPrefix (X : Nat → Bool) : Nat → List Bool
  | 0 => []
  | k + 1 => X k :: revPrefix X k

/-- Inductive single-letter edit script relation: `ValidEdit u v c` means `u` can be
    transformed into `v` using single-letter match (`0`), sub (`1`), del (`1`), ins (`1`)
    of total cost `c`. -/
inductive ValidEdit : List Bool → List Bool → Nat → Prop where
  | nil : ValidEdit [] [] 0
  | del (a : Bool) (u v : List Bool) (c : Nat) :
      ValidEdit u v c → ValidEdit (a :: u) v (c + 1)
  | ins (b : Bool) (u v : List Bool) (c : Nat) :
      ValidEdit u v c → ValidEdit u (b :: v) (c + 1)
  | sub (a b : Bool) (u v : List Bool) (c : Nat) :
      ValidEdit u v c → ValidEdit (a :: u) (b :: v) (c + (if a == b then 0 else 1))

/-- Every prefix pair `(i, j)` admits a valid edit script of cost `ed X Y i j`. -/
theorem exists_validEdit_ed (X Y : Nat → Bool) (i j : Nat) :
    ValidEdit (revPrefix X i) (revPrefix Y j) (ed X Y i j) := by
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => rw [ed_zero_left]; exact ValidEdit.nil
    | succ j ihj =>
      rw [ed_zero_left] at ihj ⊢
      exact ValidEdit.ins (Y j) [] (revPrefix Y j) j ihj
  | succ i ih =>
    induction j with
    | zero =>
      have h0 := ih 0
      rw [ed_zero_right] at h0 ⊢
      exact ValidEdit.del (X i) (revPrefix X i) [] i h0
    | succ j ihj =>
      rw [ed_succ_succ]
      simp only [revPrefix]
      by_cases h1 : ed X Y i j + (if X i == Y j then 0 else 1) ≤
          min (ed X Y i (j + 1) + 1) (ed X Y (i + 1) j + 1)
      · rw [Nat.min_eq_left h1]
        exact ValidEdit.sub (X i) (Y j) (revPrefix X i) (revPrefix Y j) (ed X Y i j) (ih j)
      · rw [Nat.min_eq_right (Nat.le_of_not_le h1)]
        by_cases h2 : ed X Y i (j + 1) + 1 ≤ ed X Y (i + 1) j + 1
        · rw [Nat.min_eq_left h2]
          exact ValidEdit.del (X i) (revPrefix X i) (Y j :: revPrefix Y j) (ed X Y i (j + 1)) (ih (j + 1))
        · rw [Nat.min_eq_right (Nat.le_of_not_le h2)]
          exact ValidEdit.ins (Y j) (X i :: revPrefix X i) (revPrefix Y j) (ed X Y (i + 1) j) ihj

/-- Exact sum of Levenshtein edit distances over all `4^n` pairs of binary strings of length `n`. -/
def sumEd (n : Nat) : Nat :=
  finSumNat (2 ^ n) (fun x => finSumNat (2 ^ n) (fun y => ed (bitFn x) (bitFn y) n n))

/-- Lifting `sumEd n` from length `n` to length `2 * n` multiplies by `4^n = 2^n * 2^n`. -/
theorem sumEd_lift_2n (n : Nat) :
    finSumInt (2 ^ (2 * n)) (fun x =>
      finSumInt (2 ^ (2 * n)) (fun y => (ed (bitFn x) (bitFn y) n n : Int))) =
    ((4 ^ n : Nat) : Int) * (sumEd n : Int) := by
  have h2n : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by
    rw [← Nat.pow_add]; congr 1; omega
  have hinner : ∀ x,
      finSumInt (2 ^ (2 * n)) (fun y => (ed (bitFn x) (bitFn y) n n : Int)) =
      ((2 ^ n : Nat) : Int) * finSumInt (2 ^ n) (fun y => (ed (bitFn x) (bitFn y) n n : Int)) := by
    intro x
    rw [h2n]
    apply finSumInt_periodic (2 ^ n) (2 ^ n)
    intro y
    congr 1
    exact ed_congr _ _ _ _ n n (fun _ _ => rfl) (fun t ht => bitFn_mod_pow y n t ht)
  rw [finSumInt_congr _ _ _ (fun x _ => hinner x), finSumInt_mul_left]
  rw [h2n]
  rw [finSumInt_periodic (2 ^ n) (2 ^ n)]
  · have h4 : ((4 ^ n : Nat) : Int) = ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
      have : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← Nat.mul_pow]
      omega
    rw [← Int.mul_assoc, ← h4]
    congr 1
    unfold sumEd
    rw [← finSumInt_ofNat]
    apply finSumInt_congr
    intro x _
    rw [← finSumInt_ofNat]
  · intro x
    apply finSumInt_congr
    intro y _
    congr 1
    exact ed_congr _ _ _ _ n n (fun t ht => bitFn_mod_pow x n t ht) (fun _ _ => rfl)

end C91a
