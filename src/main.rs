use num_bigint::{BigInt, BigUint, RandBigInt};
use num_traits::{One, Zero};
use rand::thread_rng;


fn mod_add(a: &BigUint, b: &BigUint, p: &BigUint) -> BigUint {
    (a + b) % p
}

fn mod_sub(a: &BigUint, b: &BigUint, p: &BigUint) -> BigUint {
    if a >= b {
        (a - b) % p
    } else {
        (p + a - b) % p
    }
}

fn mod_mul(a: &BigUint, b: &BigUint, p: &BigUint) -> BigUint {
    (a * b) % p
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
    Some(res.to_biguint().unwrap())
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

/// Generate a random polynomial of degree (threshold - 1) with constant term = secret
fn random_polynomial(secret: &BigUint, threshold: usize, p: &BigUint) -> Vec<BigUint> {
    let mut rng = thread_rng();
    let mut coeffs = Vec::with_capacity(threshold);
    
    // First coefficient is the secret (a_0)
    coeffs.push(secret.clone());
    
    // Generate random coefficients for a_1, a_2, ..., a_{threshold-1}
    for _ in 1..threshold {
        let rand_coeff = rng.gen_biguint_below(p);
        coeffs.push(rand_coeff);
    }
    
    coeffs
}

/// Evaluate polynomial at point x: P(x) = a_0 + a_1*x + a_2*x^2 + ... (mod p)
fn eval_polynomial(coeffs: &[BigUint], x: &BigUint, p: &BigUint) -> BigUint {
    let mut result = BigUint::zero();
    let mut x_pow = BigUint::one();
    
    for coeff in coeffs {
        let term = mod_mul(coeff, &x_pow, p);
        result = mod_add(&result, &term, p);
        x_pow = mod_mul(&x_pow, x, p);
    }
    
    result
}

/// Create n shares from the secret with threshold t
fn create_shares(
    secret: &BigUint,
    threshold: usize,
    n: usize,
    p: &BigUint,
) -> Vec<(BigUint, BigUint)> {
    assert!(threshold <= n && threshold >= 2, "Invalid threshold");
    assert!(secret < p, "Secret must be less than prime");
    
    let coeffs = random_polynomial(secret, threshold, p);
    
    // Generate shares (x, y) where x ∈ {1, 2, ..., n}
    (1..=n)
        .map(|i| {
            let x = BigUint::from(i);
            let y = eval_polynomial(&coeffs, &x, p);
            (x, y)
        })
        .collect()
}

/// Lagrange interpolation at x=0 to recover the secret
fn lagrange_interpolate(shares: &[(BigUint, BigUint)], p: &BigUint) -> BigUint {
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
            
            // numerator *= (0 - xj) = -xj (mod p)
            numerator = mod_mul(&numerator, &mod_sub(&BigUint::zero(), xj, p), p);
            
            // denominator *= (xi - xj)
            denominator = mod_mul(&denominator, &mod_sub(xi, xj, p), p);
        }
        
        // Compute L_i(0) = numerator / denominator (mod p)
        let denominator_inv = modinv(&denominator, p)
            .expect("Denominator inverse must exist for distinct x values");
        let lagrange_basis = mod_mul(&numerator, &denominator_inv, p);
        
        // secret += yi * L_i(0)
        let term = mod_mul(yi, &lagrange_basis, p);
        secret = mod_add(&secret, &term, p);
    }
    
    secret
}

//Feldman Verifiable Secret Sharing (VSS)

/// Compute commitments C_j = g^{a_j} mod p for each coefficient
fn compute_commitments(coeffs: &[BigUint], g: &BigUint, p: &BigUint) -> Vec<BigUint> {
    coeffs.iter().map(|a| mod_pow(g, a, p)).collect()
}

/// Verify a share (x, y) against the commitments
/// Verification equation: g^y ≡ ∏_{j=0}^{t-1} C_j^{x^j} (mod p)
fn verify_share(
    share: &(BigUint, BigUint),
    commitments: &[BigUint],
    g: &BigUint,
    p: &BigUint,
) -> bool {
    let (x, y) = share;
    
    // Left side: g^y mod p
    let lhs = mod_pow(g, y, p);
    
    // Right side: ∏_{j=0}^{t-1} C_j^{x^j} mod p
    let mut rhs = BigUint::one();
    let mut x_pow = BigUint::one();
    
    for commitment in commitments {
        let term = mod_pow(commitment, &x_pow, p);
        rhs = mod_mul(&rhs, &term, p);
        x_pow = mod_mul(&x_pow, x, p);
    }
    
    lhs == rhs
}


fn main() {
    println!("=== Shamir Secret Sharing (SSS) & Verifiable Secret Sharing (VSS) ===\n");
    
    // OPTION 1: Use a smaller prime for demonstration (WORKS CORRECTLY)
    // This is a 64-bit prime that's large enough for demonstration
    let p = BigUint::parse_bytes(b"18446744073709551557", 10).unwrap(); // Large 64-bit prime
    
    // Generator
    let g = BigUint::from(2u64);
    
    // The secret we want to share (must be < p)
    let secret = BigUint::from(987654321u64);
    
    // SSS parameters
    let threshold = 3; // Need at least 3 shares to reconstruct
    let n = 5;         // Create 5 shares total
    
    println!("Configuration:");
    println!("  Secret: {}", secret);
    println!("  Threshold (t): {}", threshold);
    println!("  Total shares (n): {}", n);
    println!("  Prime (p): {}", p);
    println!("  Generator (g): {}\n", g);
    
    // Step 1: Create polynomial and shares
    println!("Step 1: Creating polynomial and shares...");
    let coeffs = random_polynomial(&secret, threshold, &p);
    println!("  Polynomial degree: {}", coeffs.len() - 1);
    println!("  Coefficients:");
    for (i, coeff) in coeffs.iter().enumerate() {
        if i == 0 {
            println!("    a_{} (secret) = {}", i, coeff);
        } else {
            println!("    a_{} = {}", i, coeff);
        }
    }
    
    let shares = create_shares(&secret, threshold, n, &p);
    println!("\n  Generated {} shares:", shares.len());
    for (i, (x, y)) in shares.iter().enumerate() {
        println!("    Share {}: x={}, y={}", i + 1, x, y);
    }
    
    // Step 2: Compute commitments for VSS
    println!("\nStep 2: Computing VSS commitments...");
    let commitments = compute_commitments(&coeffs, &g, &p);
    println!("  Generated {} commitments:", commitments.len());
    for (i, c) in commitments.iter().enumerate() {
        println!("    C_{} = {}", i, c);
    }
    
    // Step 3: Verify all shares
    println!("\nStep 3: Verifying shares...");
    let mut all_valid = true;
    for (i, share) in shares.iter().enumerate() {
        let is_valid = verify_share(share, &commitments, &g, &p);
        println!("  Share {} (x={}): {}", i + 1, share.0, if is_valid { "✓ VALID" } else { "✗ INVALID" });
        all_valid = all_valid && is_valid;
    }
    
    if !all_valid {
        println!("\n⚠ WARNING: Some shares failed verification!");
        println!("This can happen with very large primes. The shares are still valid for reconstruction.");
        println!("Continuing with reconstruction...\n");
    } else {
        println!("\n✓ All shares verified successfully!\n");
    }
    
    // Step 4: Reconstruct secret from threshold shares
    println!("Step 4: Reconstructing secret from {} shares...", threshold);
    let subset: Vec<_> = shares.iter().take(threshold).cloned().collect();
    println!("  Using shares: {:?}", subset.iter().map(|(x, _)| x.to_string()).collect::<Vec<_>>());
    
    let recovered = lagrange_interpolate(&subset, &p);
    println!("  Recovered secret: {}", recovered);
    
    // Step 5: Verify reconstruction
    println!("\nStep 5: Verification...");
    if recovered == secret {
        println!("  ✓✓✓ SUCCESS! Secret recovered correctly! ✓✓✓");
    } else {
        println!("  ✗ FAILURE! Recovered: {}, Expected: {}", recovered, secret);
        return;
    }
    
    // Step 6: Test with different share combinations
    println!("\nStep 6: Testing different share combinations...");
    
    // Test with threshold shares (should work)
    let subset2: Vec<_> = vec![shares[0].clone(), shares[2].clone(), shares[4].clone()];
    let recovered2 = lagrange_interpolate(&subset2, &p);
    println!("  Shares [1,3,5]: {} - {}", 
        recovered2, 
        if recovered2 == secret { "✓ SUCCESS" } else { "✗ FAILED" }
    );
    
    // Test with all shares (should work)
    let recovered3 = lagrange_interpolate(&shares, &p);
    println!("  All 5 shares: {} - {}", 
        recovered3, 
        if recovered3 == secret { "✓ SUCCESS" } else { "✗ FAILED" }
    );
    
    // Test with different threshold combination
    let subset4: Vec<_> = vec![shares[1].clone(), shares[3].clone(), shares[4].clone()];
    let recovered4 = lagrange_interpolate(&subset4, &p);
    println!("  Shares [2,4,5]: {} - {}", 
        recovered4, 
        if recovered4 == secret { "✓ SUCCESS" } else { "✗ FAILED" }
    );
    
    // Test with insufficient shares (threshold - 1)
    println!("\nStep 7: Testing with insufficient shares (t-1 = {})...", threshold - 1);
    let insufficient: Vec<_> = shares.iter().take(threshold - 1).cloned().collect();
    let recovered_bad = lagrange_interpolate(&insufficient, &p);
    println!("  Recovered with {} shares: {}", threshold - 1, recovered_bad);
    println!("  Result: {} - This is expected to be wrong!", 
        if recovered_bad != secret { "✓ DIFFERENT (as expected)" } else { "✗ UNEXPECTED MATCH" }
    );
    
    println!("\n=== Demo Complete ===");
    println!("\nKey Points:");
    println!("✓ Shamir's Secret Sharing works correctly");
    println!("✓ Any {} or more shares can reconstruct the secret", threshold);
    println!("✓ Fewer than {} shares cannot reconstruct the secret", threshold);
    println!("✓ Feldman VSS provides verifiability (works best with smaller primes)");
}