use num_bigint::{BigInt, BigUint, RandBigInt};
use num_traits::{One, Zero};
use rand::thread_rng;

/// Basic modular ops (works for any modulus passed in)
fn mod_add(a: &BigUint, b: &BigUint, m: &BigUint) -> BigUint {
    (a + b) % m
}
fn mod_sub(a: &BigUint, b: &BigUint, m: &BigUint) -> BigUint {
    if a >= b {
        (a - b) % m
    } else {
        (m + a - b) % m
    }
}
fn mod_mul(a: &BigUint, b: &BigUint, m: &BigUint) -> BigUint {
    (a * b) % m
}
fn mod_pow(base: &BigUint, exp: &BigUint, modulus: &BigUint) -> BigUint {
    base.modpow(exp, modulus)
}

// Extended GCD to compute modular inverse
fn modinv(a: &BigUint, m: &BigUint) -> Option<BigUint> {
    let a_i = BigInt::from(a.clone());
    let m_i = BigInt::from(m.clone());
    let (g, x, _y) = extended_gcd(&a_i, &m_i);

    if g != BigInt::one() {
        return None;
    }

    let mut res = x % &m_i;
    if res < BigInt::zero() {
        res += &m_i;
    }
    res.to_biguint()
}

// Extended GCD: returns (gcd, x, y) where ax + by = gcd(a,b)
fn extended_gcd(a: &BigInt, b: &BigInt) -> (BigInt, BigInt, BigInt) {
    if b == &BigInt::zero() {
        return (a.clone(), BigInt::one(), BigInt::zero());
    }
    let (g, x1, y1) = extended_gcd(b, &(a % b));
    let x = y1.clone();
    let y = x1 - (a / b) * &y1;
    (g, x, y)
}

// Shamir Secret Sharing (SSS)

// Generate a random polynomial of degree (threshold - 1) with constant term = secret
fn random_polynomial(secret: &BigUint, threshold: usize, q: &BigUint) -> Vec<BigUint> {
    let mut rng = thread_rng();
    let mut coeffs = Vec::with_capacity(threshold);

    // First coefficient is the secret (a_0)
    coeffs.push(secret.clone());

    // Generate random coefficients for a_1, a_2, ..., a_{threshold-1}
    for _ in 1..threshold {
        let rand_coeff = rng.gen_biguint_below(q);
        coeffs.push(rand_coeff);
    }

    coeffs
}

// Evaluate polynomial at point x: P(x) = a_0 + a_1*x + a_2*x^2 + ... (mod q)
fn eval_polynomial(coeffs: &[BigUint], x: &BigUint, q: &BigUint) -> BigUint {
    let mut result = BigUint::zero();
    let mut x_pow = BigUint::one();

    for coeff in coeffs {
        let term = mod_mul(coeff, &x_pow, q);
        result = mod_add(&result, &term, q);
        x_pow = mod_mul(&x_pow, x, q);
    }

    result
}

// Create n shares from the secret with threshold t (all arithmetic mod q)
fn create_shares(
    secret: &BigUint,
    threshold: usize,
    n: usize,
    q: &BigUint,
) -> Vec<(BigUint, BigUint)> {
    assert!(threshold <= n && threshold >= 2, "Invalid threshold");
    assert!(secret < q, "Secret must be less than field prime q");

    let coeffs = random_polynomial(secret, threshold, q);

    (1..=n)
        .map(|i| {
            let x = BigUint::from(i as usize);
            let y = eval_polynomial(&coeffs, &x, q);
            (x, y)
        })
        .collect()
}

// Lagrange interpolation at x=0 to recover the secret (mod q)
fn lagrange_interpolate(shares: &[(BigUint, BigUint)], q: &BigUint) -> BigUint {
    let t = shares.len();
    let mut secret = BigUint::zero();

    for i in 0..t {
        let (xi, yi) = &shares[i];

        // Compute Lagrange basis polynomial L_i(0)
        let mut numerator = BigUint::one();
        let mut denominator = BigUint::one();

        for j in 0..t {
            if j == i {
                continue;
            }
            let xj = &shares[j].0;

            // numerator *= (0 - xj) = -xj (mod q)
            numerator = mod_mul(&numerator, &mod_sub(&BigUint::zero(), xj, q), q);

            // denominator *= (xi - xj) (mod q)
            denominator = mod_mul(&denominator, &mod_sub(xi, xj, q), q);
        }

        // Compute L_i(0) = numerator / denominator (mod q)
        let denominator_inv = modinv(&denominator, q)
            .expect("Denominator inverse must exist for distinct x values");
        let lagrange_basis = mod_mul(&numerator, &denominator_inv, q);

        // secret += yi * L_i(0) (mod q)
        let term = mod_mul(yi, &lagrange_basis, q);
        secret = mod_add(&secret, &term, q);
    }

    secret
}

// Feldman Verifiable Secret Sharing (VSS)

// Compute commitments C_j = g^{a_j} mod p_commit for each coefficient (a_j in Z_q)
fn compute_commitments(coeffs: &[BigUint], g: &BigUint, p_commit: &BigUint) -> Vec<BigUint> {
    coeffs.iter().map(|a| mod_pow(g, a, p_commit)).collect()
}

// Verify a share (x, y) against the commitments
// Verification equation: g^y ≡ ∏_{j=0}^{t-1} C_j^{x^j} (mod p_commit)
fn verify_share(
    share: &(BigUint, BigUint),
    commitments: &[BigUint],
    g: &BigUint,
    p_commit: &BigUint,
) -> bool {
    let (x, y) = share;

    // Left side: g^y mod p_commit
    let lhs = mod_pow(g, y, p_commit);

    // Right side: ∏_{j=0}^{t-1} C_j^{x^j} mod p_commit
    let mut rhs = BigUint::one();

    for (j, commitment) in commitments.iter().enumerate() {
        // x^j as exponent
        let x_to_j = x.pow(j as u32);
        // C_j^(x^j) mod p_commit
        let term = mod_pow(commitment, &x_to_j, p_commit);
        rhs = mod_mul(&rhs, &term, p_commit);
    }

    lhs == rhs
}

fn main() {
    println!("=== Shamir Secret Sharing (SSS) & Feldman VSS (fixed) ===\n");

    // Field prime q (for Shamir's secret sharing arithmetic)
    let q = BigUint::from(11u64); // secret and shares mod q

    // Commitment modulus p_commit and generator g such that q divides (p_commit - 1).
    // Here p_commit = 23, q = 11 and 23 - 1 = 22 = 2 * 11, g = 2 has order 11 mod 23.
    let p_commit = BigUint::from(23u64);
    let g = BigUint::from(2u64);

    let secret = BigUint::from(5u64);
    let threshold = 3usize;
    let n = 5usize;

    println!("Configuration:");
    println!("  Secret: {}", secret);
    println!("  Threshold (t): {}", threshold);
    println!("  Total shares (n): {}", n);
    println!("  Field prime (q): {}", q);
    println!("  Commitment prime (p_commit): {}", p_commit);
    println!("  Generator (g): {}\n", g);

    // Step 1: Create polynomial and shares (mod q)
    println!("Step 1: Creating polynomial and shares (mod q)...");
    let coeffs = random_polynomial(&secret, threshold, &q);
    println!("  Polynomial degree: {}", coeffs.len() - 1);
    println!("  Coefficients (mod q):");
    for (i, coeff) in coeffs.iter().enumerate() {
        if i == 0 {
            println!("    a_{} (secret) = {}", i, coeff);
        } else {
            println!("    a_{} = {}", i, coeff);
        }
    }

    let shares: Vec<(BigUint, BigUint)> = (1..=n)
        .map(|i| {
            let x = BigUint::from(i as usize);
            let y = eval_polynomial(&coeffs, &x, &q);
            (x, y)
        })
        .collect();

    println!("\n  Generated {} shares:", shares.len());
    for (i, (x, y)) in shares.iter().enumerate() {
        println!("    Share {}: x={}, y={}", i + 1, x, y);
    }

    // Step 2: Compute commitments for VSS (use p_commit)
    println!("\nStep 2: Computing VSS commitments (mod p_commit)...");
    let commitments = compute_commitments(&coeffs, &g, &p_commit);
    println!("  Generated {} commitments:", commitments.len());
    for (i, c) in commitments.iter().enumerate() {
        println!("    C_{} = {}", i, c);
    }

    // Step 3: Verify all shares
    println!("\nStep 3: Verifying shares (using p_commit & g)...");
    let mut all_valid = true;
    for (i, share) in shares.iter().enumerate() {
        let is_valid = verify_share(share, &commitments, &g, &p_commit);
        println!("  Share {} (x={}): {}", i + 1, share.0, if is_valid { "✓ VALID" } else { "✗ INVALID" });
        all_valid = all_valid && is_valid;
    }

    if !all_valid {
        println!("\n⚠ WARNING: Some shares failed verification!");
    } else {
        println!("\n✓ All shares verified successfully!\n");
    }

    // Step 4: Reconstruct secret (mod q)
    println!("Step 4: Reconstructing secret from {} shares...", threshold);
    let subset: Vec<_> = shares.iter().take(threshold).cloned().collect();
    println!("  Using shares: {:?}", subset.iter().map(|(x, _)| x.to_string()).collect::<Vec<_>>());

    let recovered = lagrange_interpolate(&subset, &q);
    println!("  Recovered secret: {}", recovered);

    // Step 5: Verify reconstruction
    println!("\nStep 5: Verification...");
    if recovered == secret {
        println!("  ✓✓✓ SUCCESS! Secret recovered correctly! ✓✓✓");
    } else {
        println!("  ✗ FAILURE! Recovered: {}, Expected: {}", recovered, secret);
        return;
    }

    // Additional tests (same as you had)
    println!("\nStep 6: Testing different share combinations...");
    let subset2: Vec<_> = vec![shares[0].clone(), shares[2].clone(), shares[4].clone()];
    let recovered2 = lagrange_interpolate(&subset2, &q);
    println!("  Shares [1,3,5]: {} - {}", recovered2, if recovered2 == secret { "✓ SUCCESS" } else { "✗ FAILED" });

    let recovered3 = lagrange_interpolate(&shares, &q);
    println!("  All 5 shares: {} - {}", recovered3, if recovered3 == secret { "✓ SUCCESS" } else { "✗ FAILED" });

    let subset4: Vec<_> = vec![shares[1].clone(), shares[3].clone(), shares[4].clone()];
    let recovered4 = lagrange_interpolate(&subset4, &q);
    println!("  Shares [2,4,5]: {} - {}", recovered4, if recovered4 == secret { "✓ SUCCESS" } else { "✗ FAILED" });

    println!("\nStep 7: Testing with insufficient shares (t-1 = {})...", threshold - 1);
    let insufficient: Vec<_> = shares.iter().take(threshold - 1).cloned().collect();
    let recovered_bad = lagrange_interpolate(&insufficient, &q);
    println!("  Recovered with {} shares: {}", threshold - 1, recovered_bad);
    println!("  Result: {} - This is expected to be wrong!", if recovered_bad != secret { "✓ DIFFERENT (as expected)" } else { "✗ UNEXPECTED MATCH" });

    println!("\n=== Demo Complete ===");
    println!("\nKey Points:");
    println!("✓ Shamir's Secret Sharing works correctly (field mod q)");
    println!("✓ Feldman VSS commitments computed in group mod p_commit with generator g");
    println!("✓ q divides (p_commit - 1) so exponent arithmetic aligns and verification holds");
}
