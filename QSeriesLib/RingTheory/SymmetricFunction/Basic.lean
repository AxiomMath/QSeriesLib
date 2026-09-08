module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Module.End

/-!
# The ring of symmetric functions on power-sum generators

Towards stating the rational compositional shuffle theorem (BGLX arXiv:1404.4616 eq.
(3.7), proved by Mellit) on its own, rather than assuming the scalar recurrence the
paper derives from it — which also uses the paper's own multiplicativity result and is
therefore a stronger hypothesis than the literature supplies.

Mathlib has the symmetric *polynomials* `MvPolynomial.psum`, `hsymm`, `esymm` in a fixed
variable set, but not the ring `Λ` of symmetric functions itself, and no plethysm. This
file supplies `Λ` presented on power-sum generators, plethystic substitution by a scalar
multiple of the alphabet, and the complete homogeneous functions via Newton's identity.

Supplied here: `Λ` on power-sum generators, plethysm by a scalar multiple of the alphabet
and by `X + M/z`, the complete homogeneous and elementary functions via Newton's
identities, `ω`, the axis generators `U_k`, the operators `D_k`, and the slope operators
`Q_{m,n}` via the `Split` recursion. Parking functions with `dinv`, `tdinv`, `area` and
`ides` are in `HJODraft.ParkingFunctions`.

Still needed before (3.7) is statable: `Θ_{a,b}` as the algebra map sending `U_k` to
`Q_{ak,bk}`, which rests on `U_1, U_2, …` freely generating `Λ`; and the fundamental
quasisymmetric functions `F_{n,S}`.
-/

@[expose] public section

open Finset

namespace SymmetricFunction

variable (K : Type*) [CommRing K]

/-- The ring of symmetric functions over `K`, presented on power-sum generators: the
polynomial generator `i` stands for the power sum `p_{i+1}`. Every element has bounded
degree and so is a polynomial in finitely many power sums, which is what this presentation
records. -/
abbrev Lambda := MvPolynomial ℕ K

/-- `psum K k` is the power sum `p_{k+1}`. Indexing from zero because the generators are
indexed by `ℕ` and `p_0` is not one of them. -/
noncomputable def psum (k : ℕ) : Lambda K := MvPolynomial.X k

variable {K}

/-- Plethystic substitution by a scalar multiple of the alphabet: `f ↦ f[cX]`, which
sends `p_j` to `c^j p_j`. This is the only plethysm the axis generators `U_k` and the
seed `h_N[X/(1-q)]` require. -/
noncomputable def scaleAlphabet (c : K) : Lambda K →ₐ[K] Lambda K :=
  MvPolynomial.aeval fun i => MvPolynomial.C (c ^ (i + 1)) * MvPolynomial.X i

@[simp] theorem scaleAlphabet_psum (c : K) (k : ℕ) :
    scaleAlphabet c (psum K k) = MvPolynomial.C (c ^ (k + 1)) * psum K k := by
  simp [scaleAlphabet, psum]

@[simp] theorem scaleAlphabet_one : scaleAlphabet (1 : K) = AlgHom.id K (Lambda K) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  simp [scaleAlphabet]

theorem scaleAlphabet_comp (c d : K) :
    (scaleAlphabet c).comp (scaleAlphabet d) = scaleAlphabet (c * d) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  simp [scaleAlphabet, mul_pow, mul_comm, mul_assoc, mul_left_comm]

section Rat

variable [Algebra ℚ K]

/-- The complete homogeneous symmetric function `h n`, defined on power sums by Newton's
identity `n · h_n = ∑_{k=1}^{n} p_k h_{n-k}`. Dividing by `n` is why the coefficients
must contain `ℚ`. -/
noncomputable def h : ℕ → Lambda K
  | 0 => 1
  | n + 1 =>
      algebraMap ℚ (Lambda K) ((n + 1 : ℚ)⁻¹) *
        ∑ k ∈ range (n + 1), psum K k * h (n - k)

@[simp] theorem h_zero : h (K := K) 0 = 1 := by simp [h]

theorem h_succ (n : ℕ) :
    h (K := K) (n + 1) =
      algebraMap ℚ (Lambda K) ((n + 1 : ℚ)⁻¹) *
        ∑ k ∈ range (n + 1), psum K k * h (n - k) := by
  rw [h]

/-- `h 1` is the first power sum. -/
theorem h_one : h (K := K) 1 = psum K 0 := by
  rw [h_succ]
  simp

/-- The elementary symmetric function `e n`, defined on power sums by the signed Newton
identity `n · e_n = ∑_{k=1}^{n} (-1)^{k-1} p_k e_{n-k}`. -/
noncomputable def e : ℕ → Lambda K
  | 0 => 1
  | n + 1 =>
      algebraMap ℚ (Lambda K) ((n + 1 : ℚ)⁻¹) *
        ∑ k ∈ range (n + 1), (-1 : Lambda K) ^ k * psum K k * e (n - k)

@[simp] theorem e_zero : e (K := K) 0 = 1 := by simp [e]

theorem e_succ (n : ℕ) :
    e (K := K) (n + 1) =
      algebraMap ℚ (Lambda K) ((n + 1 : ℚ)⁻¹) *
        ∑ k ∈ range (n + 1), (-1 : Lambda K) ^ k * psum K k * e (n - k) := by
  rw [e]

/-- `e 1 = p_1 = h 1`. -/
theorem e_one : e (K := K) 1 = psum K 0 := by
  rw [e_succ]
  simp

end Rat

/-- The involution `ω`, determined by `ω(p_k) = (-1)^{k-1} p_k`. Since the generator `i`
stands for `p_{i+1}`, the sign is `(-1)^i`. -/
noncomputable def omega : Lambda K →ₐ[K] Lambda K :=
  MvPolynomial.aeval fun i => MvPolynomial.C ((-1 : K) ^ i) * MvPolynomial.X i

@[simp] theorem omega_psum (k : ℕ) :
    omega (psum K k) = MvPolynomial.C ((-1 : K) ^ k) * psum K k := by
  simp [omega, psum]

/-- `ω` is an involution. -/
theorem omega_comp_omega : (omega (K := K)).comp omega = AlgHom.id K (Lambda K) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  have hsq : ((-1 : K) ^ i) * ((-1 : K) ^ i) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  simp only [AlgHom.comp_apply, AlgHom.id_apply, omega, MvPolynomial.aeval_X, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  rw [← mul_assoc, ← MvPolynomial.C_mul, hsq, MvPolynomial.C_1, one_mul]

section AxisGenerators

variable {F : Type*} [Field F] [CharZero F] [Algebra ℚ F]

/-- The axis generator `U_k[X; q, u] = (qu/(qu-1)) · h_k[((1-qu)/(qu)) X]` of BGLX
eq. (2.11), written with `c` for `qu`. The slope homomorphism is the algebra map sending
`U_k` to `Q_{ak,bk}`, so these are the generators `Θ` is defined on. -/
noncomputable def axisGen (c : F) (k : ℕ) : Lambda F :=
  MvPolynomial.C (c / (c - 1)) * scaleAlphabet ((1 - c) / c) (h k)

/-- `U_0 = qu/(qu-1)`, a scalar. -/
@[simp] theorem axisGen_zero (c : F) :
    axisGen c 0 = MvPolynomial.C (c / (c - 1)) := by
  simp [axisGen]

end AxisGenerators

/-! ## The plethystic displacement `X + M/z`

`D_k f[X] = [z^k] f[X + M/z] ∑_{r≥0} (-z)^r e_r[X]` with `M = (1-q)(1-u)`. The
displacement sends `p_j` to `p_j + (1-q^j)(1-u^j) z^{-j}`, so on a fixed input it lands
in Laurent polynomials in `z` with coefficients in `Λ`: only finitely many negative powers
occur, which is why coefficient extraction is finite. -/

/-- `f ↦ f[X + M/z]`, valued in Laurent polynomials in `z` over `Λ`. -/
noncomputable def plethShift (q u : K) : Lambda K →ₐ[K] LaurentPolynomial (Lambda K) :=
  MvPolynomial.aeval fun i =>
    LaurentPolynomial.C (psum K i) +
      LaurentPolynomial.C (MvPolynomial.C ((1 - q ^ (i + 1)) * (1 - u ^ (i + 1)))) *
        LaurentPolynomial.T (-(i + 1 : ℤ))

theorem plethShift_psum (q u : K) (k : ℕ) :
    plethShift q u (psum K k) =
      LaurentPolynomial.C (psum K k) +
        LaurentPolynomial.C (MvPolynomial.C ((1 - q ^ (k + 1)) * (1 - u ^ (k + 1)))) *
          LaurentPolynomial.T (-(k + 1 : ℤ)) := by
  simp [plethShift, psum]

/-- At `q = u = 1` the displacement collapses: `M = 0`, so `X + M/z` is just `X` and every
power sum is sent to itself. This degeneration is exactly why the specialization to
multiplication has to be proved rather than obtained by substituting `M = 0`. -/
@[simp] theorem plethShift_one_one_psum (k : ℕ) :
    plethShift (1 : K) 1 (psum K k) = LaurentPolynomial.C (psum K k) := by
  simp [plethShift_psum]

section Dop

variable [Algebra ℚ K]

/-- `D_k f[X] = [z^k] f[X + M/z] ∑_{r≥0} (-z)^r e_r[X]`, BGLX eq. (2.12).

The `r`-sum is infinite, but `f[X + M/z]` is a Laurent *polynomial* in `z`, so only
`r = k - j` for `j` in its finite `z`-support can reach the coefficient of `z^k`. That is
what makes the extraction below a finite sum, and it is the precise sense in which BGLX's
"coefficient extraction is finite on each input". -/
noncomputable def Dop (q u : K) (k : ℕ) (f : Lambda K) : Lambda K :=
  ∑ j ∈ (plethShift q u f).coeff.support.filter (fun j => j ≤ (k : ℤ)),
    (plethShift q u f).coeff j * (-1) ^ ((k : ℤ) - j).toNat * e ((k : ℤ) - j).toNat

/-- `D_k` kills the zero input. -/
@[simp] theorem Dop_zero_input (q u : K) (k : ℕ) : Dop q u k 0 = 0 := by
  simp [Dop]

/-- BGLX's base case of the slope-operator recursion is `Q_{1,n} = D_n`; recording it as a
definition keeps the recursion's start honest about what it rests on. -/
noncomputable def Qop_one (q u : K) (n : ℕ) : Lambda K → Lambda K := Dop q u n

end Dop

/-! ## `Split` and the slope operators

BGLX Prop. 2.1 / Def. 2.1: for coprime `m, n > 1` there are unique `1 ≤ r < m`,
`1 ≤ s < n` with `m s + 1 = n r`; writing `Split(m,n) = (r,s) + (c,e)` with
`(c,e) = (m-r, n-s)`, the slope operators satisfy `Q_{m,n} = [Q_{c,e}, Q_{r,s}] / M`,
starting from `Q_{1,n} = D_n`. For `n = 1 < m` the convention is `(r,s) = (1,0)`. -/

/-- The `Split(m,n)` search: the first `(r,s)` with `1 ≤ r < m`, `1 ≤ s < n` and
`m s + 1 = n r`, falling back to `(1,0)`, which is BGLX's own convention at `n = 1`. -/
def rawSplit (m n : ℕ) : ℕ × ℕ :=
  (((List.range m).flatMap fun r => (List.range n).map fun s => (r, s)).find?
      fun p => 1 ≤ p.1 && 1 ≤ p.2 && m * p.2 + 1 == n * p.1).getD (1, 0)

/-- `Split`'s first component, clamped to `[1, m-1]`. The clamp is a no-op on the genuine
value, which satisfies `1 ≤ r < m`; it is here so the recursion below terminates by `omega`
rather than by a lemma about `List.find?`. -/
def splitFst (m n : ℕ) : ℕ := max 1 (min (m - 1) (rawSplit m n).1)

/-- `Split`'s second component. -/
def splitSnd (m n : ℕ) : ℕ := (rawSplit m n).2

theorem one_le_splitFst (m n : ℕ) : 1 ≤ splitFst m n := le_max_left _ _

theorem splitFst_lt (m n : ℕ) (hm : 2 ≤ m) : splitFst m n < m := by
  have hmin : min (m - 1) (rawSplit m n).1 ≤ m - 1 := min_le_left _ _
  simp only [splitFst]
  omega

section SlopeOperators

variable {F : Type*} [Field F]

/-- The normalized commutator `[P, Q] / M` the recursion divides by, with
`M = (1-q)(1-u)`. Division is field division, so this is total; it means what BGLX means
only when `M ≠ 0`, which is why the specialization at `u = 1` is a theorem. -/
noncomputable def normComm (M : F) (P Q : Lambda F → Lambda F) : Lambda F → Lambda F :=
  fun f => M⁻¹ • (P (Q f) - Q (P f))

variable [Algebra ℚ F]

/-- `Q_{m,n}`, by the `Split` recursion. -/
noncomputable def Qop (q u : F) : ℕ → ℕ → Lambda F → Lambda F
  | 0, _ => id
  | 1, n => Dop q u n
  | m + 2, n =>
      normComm ((1 - q) * (1 - u))
        (Qop q u (m + 2 - splitFst (m + 2) n) (n - splitSnd (m + 2) n))
        (Qop q u (splitFst (m + 2) n) (splitSnd (m + 2) n))
  termination_by m _ => m
  decreasing_by
  · have h := one_le_splitFst (m + 2) n
    omega
  · have h := splitFst_lt (m + 2) n (by omega)
    omega

@[simp] theorem Qop_zero (q u : F) (n : ℕ) : Qop q u 0 n = id := by rw [Qop]

@[simp] theorem Qop_one_eq (q u : F) (n : ℕ) : Qop q u 1 n = Dop q u n := by rw [Qop]

end SlopeOperators

/-! ## Sign extraction -/

/-- Sign extraction `ε`, the algebra map with `ε(p_k) = (-1)^{k-1}`. Equivalently
`ε f = ω(f)[1]`, and on a homogeneous element of degree `n` it is the coefficient of
`s_{(1^n)}` — which is what makes it multiplicative, and so usable alongside the
specialization argument. -/
noncomputable def epsilon : Lambda K →ₐ[K] K :=
  MvPolynomial.aeval fun i => (-1 : K) ^ i

@[simp] theorem epsilon_psum (k : ℕ) : epsilon (psum K k) = (-1 : K) ^ k := by
  simp [epsilon, psum]

@[simp] theorem epsilon_one : epsilon (1 : Lambda K) = 1 := map_one _

/-! ## The creation operators

`C_r f[X] = (-q)^{1-r} [z^r] f[X - (1-q⁻¹)/z] ∑_{m≥0} h_m[X] z^m`, BGLX (1.4)–(1.5). The
displacement is a virtual difference, so `p_j ↦ p_j - (1 - q^{-j}) z^{-j}`: the sign is not
squared, which is the convention that fixes the signs throughout. -/

section Creation

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- `f ↦ f[X - (1-q⁻¹)/z]`, valued in Laurent polynomials in `z` over `Λ`. -/
noncomputable def plethCreate (q : F) : Lambda F →ₐ[F] LaurentPolynomial (Lambda F) :=
  MvPolynomial.aeval fun i =>
    LaurentPolynomial.C (psum F i) -
      LaurentPolynomial.C (MvPolynomial.C (1 - (q⁻¹) ^ (i + 1))) *
        LaurentPolynomial.T (-(i + 1 : ℤ))

theorem plethCreate_psum (q : F) (k : ℕ) :
    plethCreate q (psum F k) =
      LaurentPolynomial.C (psum F k) -
        LaurentPolynomial.C (MvPolynomial.C (1 - (q⁻¹) ^ (k + 1))) *
          LaurentPolynomial.T (-(k + 1 : ℤ)) := by
  simp [plethCreate, psum]

/-- The creation operator `C_r`. As with `D_k`, the `m`-sum is infinite but only
`m = r - j` for `j` in the finite `z`-support contributes to `[z^r]`. -/
noncomputable def Cop (q : F) (r : ℕ) (f : Lambda F) : Lambda F :=
  ((-q) ^ (1 - (r : ℤ))) •
    ∑ j ∈ (plethCreate q f).coeff.support.filter (fun j => j ≤ (r : ℤ)),
      (plethCreate q f).coeff j * h ((r : ℤ) - j).toNat

/-- `C_r` kills the zero input. -/
@[simp] theorem Cop_zero_input (q : F) (r : ℕ) : Cop q r 0 = 0 := by
  simp [Cop]

/-- `C_α = C_{α₁} ∘ ⋯ ∘ C_{α_ℓ}` for a composition `α`, read as a list. -/
noncomputable def CopComp (q : F) (α : List ℕ) : Lambda F → Lambda F :=
  α.foldr (fun r g => Cop q r ∘ g) id

@[simp] theorem CopComp_nil (q : F) : CopComp q [] = id := rfl

end Creation

/-! ## What a slope homomorphism is

BGLX Algorithm 3.1 defines `Θ_{a,b}` as the algebra map sending `U_k` to `Q_{ak,bk}`,
which is legitimate because `U_1, U_2, …` freely generate `Λ`. Rather than assume that
construction, (3.7) can be stated for *every* map with that property: if none exists the
statement is vacuous and so yields nothing, which is the safe direction for a hypothesis,
and if one exists — as BGLX prove — the statement has exactly the content of (3.7). -/

section SlopeHom

variable {F : Type*} [Field F] [CharZero F] [Algebra ℚ F]

/-- `Θ` is a slope homomorphism at `(a, b)` when it is an `F`-algebra map from `Λ` to its
endomorphisms carrying each axis generator `U_k` to the slope operator `Q_{ak,bk}`. -/
def IsSlopeHom (a b : ℕ) (q u : F) (Θ : Lambda F →ₐ[F] Module.End F (Lambda F)) : Prop :=
  ∀ (k : ℕ) (f : Lambda F), Θ (axisGen (q * u) k) f = Qop q u (a * k) (b * k) f

end SlopeHom

end SymmetricFunction
