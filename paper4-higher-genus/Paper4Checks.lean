set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# Paper 4: formal checks

A. Rodado Amaris, *Hyperelliptic loci in higher genus: a general theory, the genus-three
case, and two Platonic exceptions*.

Checked with Lean 4 (v4.15.0), core library only:  `lean Paper4Checks.lean`.

* Part A (`platonic`): for every g ≥ 2, (g+1) ∣ 6g iff g = 2 or g = 5 (Theorem 3.1),
  proved for all g, checked by the kernel.
* Part B (`octahedron_length`, `icosahedron_length`, `bipyramid3_apex`, `bipyramid3_base`):
  the exact algebraic identities behind the closed-form realizations (Proposition 3.3 and
  Theorem 4.2 at g = 3), as identities in ℤ[√d], checked by the kernel (`decide`).
* Part C (`bipyramid_counts`, `bipyramid_flip`): for g = 2, …, 8 the spanning subgraphs of the
  2g-gonal bipyramid whose components are single edges and odd cycles (the vertices of the
  polytope, by Balinski's theorem) number g²(g²+5)/3, with the pattern counts of
  Theorem 4.4; the rim facet has g(g+1)(g²+g+10)/12 of them and the rim–rim flip adds
  exactly one (Theorem 7.2).
* Part D (`census8`, `census10`, `triakis`, `reduction_lifts`): for every simple triangulation
  of the sphere with 8 or 10 vertices (14 and 233 up to isomorphism): strict Hall ⇔ some
  vertex has h = n ⇔ every h ∈ {0, 6, …, n} occurs; the others have only perfect-matching
  vertices; every one has a perfect matching (Theorem 5.5 for g = 3, 4).  The triakis
  tetrahedron has exactly 9 vertices, all perfect matchings (Example 5.3).  For every
  reducible edge, if the reduced triangulation satisfies strict Hall so does the original
  (Theorem 8.5, finite instances).

Trust: `native_decide` (compiler + kernel) in Parts C and D; Parts A and B use only the kernel.
The lists of triangulations come from the flip enumeration of the Python script; their
completeness (the classical counts 14 and 233) is checked there, not here.
-/

/-! ## Part A -/

theorem platonic (g : Nat) (hg : 2 ≤ g) : (g + 1) ∣ 6 * g ↔ g = 2 ∨ g = 5 := by
  constructor
  · intro h
    have h6 : (g + 1) ∣ 6 * (g + 1) := Nat.dvd_mul_left (g + 1) 6
    have hd : (g + 1) ∣ 6 * (g + 1) - 6 * g := Nat.dvd_sub (by omega) h6 h
    have he : 6 * (g + 1) - 6 * g = 6 := by omega
    rw [he] at hd
    have hle : g + 1 ≤ 6 := Nat.le_of_dvd (by decide) hd
    have hcases : g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := by omega
    rcases hcases with h2 | h3 | h4 | h5
    · exact Or.inl h2
    · subst h3; exact absurd hd (by decide)
    · subst h4; exact absurd hd (by decide)
    · exact Or.inr h5
  · rintro (h | h) <;> subst h <;> decide

/-! ## Part B: arithmetic in ℤ[√d]; a pair (a, b) stands for a + b√d. -/

def mulD (d : Int) (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 + d * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Octahedron: with cos(π/4) = √2/2, the equation cosh ℓ · (1 − cos α) = cos α for
cosh ℓ = 1 + √2 reads (after multiplying by 2) (1 + √2)(2 − √2) = √2. -/
theorem octahedron_length : mulD 2 (1, 1) (2, -1) = (0, 1) := by decide

/-- Icosahedron: with cos(π/5) = (1 + √5)/4 and cosh ℓ = 2 + √5, multiplying by 4:
(2 + √5)(4 − (1 + √5)) = 1 + √5. -/
theorem icosahedron_length : mulD 5 (2, 1) (3, -1) = (1, 1) := by decide

/-- Hexagonal bipyramid, x = cosh ℓ₁ = 2 + √3, y = cosh ℓ₂ = 1 + √3:
apex angle π/6, i.e. 2(x² − y) = √3 (x² − 1). -/
theorem bipyramid3_apex :
    let x : Int × Int := (2, 1); let y : Int × Int := (1, 1)
    let x2 := mulD 3 x x
    (2 * (x2.1 - y.1), 2 * (x2.2 - y.2)) = mulD 3 (0, 1) (x2.1 - 1, x2.2) := by decide

/-- Base angle π/4: 2 (x(y − 1))² = (x² − 1)(y² − 1), and x(y − 1) = 3 + 2√3 > 0. -/
theorem bipyramid3_base :
    let x : Int × Int := (2, 1); let y : Int × Int := (1, 1)
    let p := mulD 3 x (y.1 - 1, y.2)
    let x2 := mulD 3 x x; let y2 := mulD 3 y y
    let lhs := mulD 3 p p
    (2 * lhs.1, 2 * lhs.2) = mulD 3 (x2.1 - 1, x2.2) (y2.1 - 1, y2.2) ∧ p = (3, 2) := by decide

/-! ## Graph utilities (simple graphs, adjacency bitmasks) -/

def bit (m i : Nat) : Bool := (m >>> i) % 2 == 1

def popcount (m : Nat) : Nat := Id.run do
  let mut c := 0
  let mut x := m
  for _ in [0:64] do
    if x == 0 then break
    c := c + x % 2
    x := x / 2
  return c

def clearBits (x m : Nat) : Nat := x ^^^ (x &&& m)

def lowbit (m : Nat) : Nat := Id.run do
  let mut i := 0
  for _ in [0:64] do
    if bit m i then break
    i := i + 1
  return i

def mkAdj (n : Nat) (es : List (Nat × Nat)) : Array Nat :=
  es.foldl (fun a (u, v) => (a.modify u (· ||| (1 <<< v))).modify v (· ||| (1 <<< u)))
    (Array.mkArray n 0)

/-- Odd cycles through `v` whose other vertices are `> v` and in `mask`, each once
(direction fixed by: second vertex < last vertex); returned as vertex masks. -/
def cycDfs (adj : Array Nat) (n v mask : Nat) : Nat → Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _, _ => []
  | fuel + 1, cur, vm, len, s2 =>
    let close := if bit adj[cur]! v && len ≥ 3 && len % 2 == 1 && s2 < cur then [vm] else []
    close ++ (List.range n).foldr (fun w acc =>
      if bit adj[cur]! w && w > v && bit mask w && !bit vm w then
        cycDfs adj n v mask fuel w (vm ||| (1 <<< w)) (len + 1) (if len == 1 then w else s2) ++ acc
      else acc) []

def cyclesFrom (adj : Array Nat) (n v mask : Nat) : List Nat :=
  cycDfs adj n v mask (n + 1) v (1 <<< v) 1 0

/-- All vertices of the fractional perfect matching polytope, as their (c, h):
c = number of odd cycles, h = number of vertices they cover. -/
def verts (adj : Array Nat) (n : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, mask =>
    if mask == 0 then [(0, 0)] else
    let v := lowbit mask
    let rest := mask ^^^ (1 <<< v)
    let byEdge := (List.range n).foldr (fun w acc =>
      if bit adj[v]! w && bit rest w then verts adj n fuel (rest ^^^ (1 <<< w)) ++ acc else acc) []
    let byCyc := (cyclesFrom adj n v mask).foldr (fun cm acc =>
      (verts adj n fuel (mask ^^^ cm)).map (fun (c, h) => (c + 1, h + popcount cm)) ++ acc) []
    byEdge ++ byCyc

def allVerts (adj : Array Nat) (n : Nat) : List (Nat × Nat) := verts adj n (n + 1) (2 ^ n - 1)

def strictHallOn (adj : Array Nat) (n S : Nat) : Bool :=
  (List.range (2 ^ n)).all fun I =>
    if I == 0 || (I &&& S) != I then true else
    let indep := (List.range n).all fun b => !bit I b || (adj[b]! &&& I) == 0
    if !indep then true else
    let N := (List.range n).foldl (fun acc b => if bit I b then acc ||| adj[b]! else acc) 0
    popcount N > popcount I

def strictHall (adj : Array Nat) (n : Nat) : Bool := strictHallOn adj n (2 ^ n - 1)

/-! ## Part C: bipyramids. Rim 0 … 2g−1, hubs 2g, 2g+1. -/

def bipEdges (g : Nat) : List (Nat × Nat) :=
  (List.range (2 * g)).map (fun i => (i, (i + 1) % (2 * g))) ++
  (List.range (2 * g)).map (fun i => (2 * g, i)) ++
  (List.range (2 * g)).map (fun i => (2 * g + 1, i))

def countIf (l : List (Nat × Nat)) (p : Nat × Nat → Bool) : Nat := (l.filter p).length

def bipOK (g : Nat) : Bool :=
  let n := 2 * g + 2
  let V := allVerts (mkAdj n (bipEdges g)) n
  V.length == g * g * (g * g + 5) / 3 &&
  countIf V (· == (0, 0)) == 2 * g * g &&
  ((List.range (g - 1)).all fun t => let h := 2 * t + 6
      countIf V (· == (2, h)) == g * (h - 4) * (g + 2 - h / 2)) &&
  V.all (fun (c, h) => (c == 0 && h == 0) || (c == 2 && h % 2 == 0 && 6 ≤ h && h ≤ n))

theorem bipyramid_counts : (List.range 7).all (fun i => bipOK (i + 2)) = true := by native_decide

def flipOK (g : Nat) : Bool :=
  let n := 2 * g + 2
  let E := (bipEdges g).filter (· != (0, 1))
  let facet := (allVerts (mkAdj n E) n).length
  let flipped := (allVerts (mkAdj n ((2 * g, 2 * g + 1) :: E)) n).length
  facet == g * (g + 1) * (g * g + g + 10) / 12 && flipped == facet + 1

theorem bipyramid_flip : (List.range 6).all (fun i => flipOK (i + 2)) = true := by native_decide

/-! ## Part D: census of simple triangulations with 8 and 10 vertices.
Each map: its edges as pairs of letters a, b, c, …; maps separated by `;`. -/

def data8 : String := "agafaeahbcbdbgbhcdchdedgdhefegehfggh;agafahbcbdbebgbhcdchdedhefegehfgfhgh;agafahbcbdbgbhcdchdedgdhefegehfgfhgh;agafahbcbgbhcdcecgchdedhefegehfgfhgh;abafahbcbfbhcdcgcfchdedgdhefegehfgfh;agafahbcbdbgbhcdchdedgdhdfefegfgfhgh;agafahbcbgbhcdcgchdedgdhefegehfgfhgh;abafahbcbgbfbhcdcgchcededgefegehfgfh;abafahbcbgbfbhcdcgchdedgdhefegehfgfh;abafahbcbgbfbhbdcdcgdedgdhefegehfgfh;abafahbcbdbgbfbhcdchdedgdhefegehfgfh;abafahbcbdbgbfbhcdchdedfdgdhefehfgfh;abafahacbcbgbfcdcgchdedgdhefegehfgfh;abagafahbcbgbhcdcgchdedgdhefegehfgfh"
def data10 : String := "abahajbcbhbjcdcichcjcgdedidgdfefeifgfighgigjhihj;abahajbcbhbjcdcgchcjdedidgdjdfefeifgfifjghgigjhj;abahajbcbhbjcdchcjdedidhdjdgefeiegfgfighgigjhihj;abahajbcbhbjcdcichcjcgcfdedidfefeifgfighgigjhihj;aiahajbcbdbebibjcdcjcedeefeiejfgfifjfhghgihihjij;abahajacbcbhcdchcjdedidgdhdjefeiejfgfifjghgigjhj;abahajbcbhbjcdcichcjcgcedediefeiegfgfighgigjhihj;aiahagajbcbdbebibjcdcjcedeefeiejfgfifjghgigjhiij;aiahafaeajbcbdbibjcdcjdedidjefeiejfgfifhghgihiij;aiahajbcbdbebfbibjcdcjcedeefejfgfifjghgigjhihjij;aiagahajbcbdbebibjcdcjcedeefeiejfgfifjghgigjhjij;aiahajbcbdbebibjcdcjcedeefeiejfgfhfifjghgjhihjij;aiahajbcbdbebibjcdcjcedeefeiejfgfifjghgigjhihjij;aiahafajbcbdbebibjcdcjdedjefeiejfgfifjfhghgihiij;aiahagafajbcbdbebibjcdcjdedjefeiejfgfifjghgihiij;aiahajbcbdbibjcdcjdedidjefegeiejehfgfhghgihihjij;aiahajbcbdbibjcdcjdedidjefeiejehfgfifhghgihihjij;aiahajbcbdbibjcdcjdedidjefeiejehegfgfighgihihjij;abahajbcbhbjcdcicgchcjdedidjdfefeifgfifjghgigjhj;aiahagajbcbdbebibjcdcjdedjefeiejegfgfighgigjhiij;abahajadacbcbhcdchdedidhdjefeiejfgfifjghgigjhihj;abahajbcbhbjcdcicgchcjdedidjefeiejegfgfighgigjhj;aiahajbcbdbebibjcdcjdedjefeiejehfgfifhghgihihjij;aiahagajbcbdbibjcdcjdedfdidjefejfgfifjghgigjhiij;abahajbcbhbjcdcicgchcjcedediefeiejfgfifjghgigjhj;abahajacbcbhcdchcjdedidhdjefeiejfgfifjghgigjhihj;abahajbcbhbjcdcecichcjdedjefeiejehegfgfighgihihj;aiagahajbcbdbibjcdcjcfdedidfefeifgfifjghgigjhjij;aiahajbcbdbebibjcdcjcedeefeiejegfgfighgigjhihjij;aiahagajbcbdbebibjcdcjdedjefeiejfgfifjghgigjhiij;aiahafajbcbdbibjcdcjdedidjefeiejfgfifjfhghgihiij;abahajbcbhbjcdcgchcjdedidgdjefeiejfgfifjghgigjhj;aiahajbcbebfbibjcdcecjdedjefejfgfifjfhghgihihjij;aiahajbcbdbebibjcdcjdedjefeiejfgfifjfhghgihihjij;aiagahajbcbdbibjcdcjdedidjdfefeifgfifjghgigjhjij;aiahagajbcbdbebibjcdcjdedjefegeiejfgfjghgigjhiij;aiahajbcbdbibjcdcjdedidjefeiejegfgfighgigjhihjij;aiahajbcbdbibjcdcjdedidjefegeiejfgfjfhghgihihjij;aiahajbcbdbibjcdcjdedidjefehegeiejfjfhghgihihjij;aiahajbcbdbibjcdcjdedidjefeiejfgfifjfhghgihihjij;abahajbcbhbjcdcicgchcjdedidjefeiejfgfifjghgigjhj;abahajbcbhbjcdcicgchcjdedfdidjefejfgfifjghgigjhj;abahajbcbhbjcdcicgchcjdedidjefegeiejfgfjghgigjhj;aiagahajbcbdbebibjcdcjdedjefeiejegfgfighgigjhjij;aiahajbcbdbebibjcdcjdedjefeiejegfgfighgigjhihjij;aiagahajbcbdbibjcdcjcedediefeiejfgfifjghgigjhjij;aiagahajbcbebdbibjcjcedediefeiejfgfifjghgigjhjij;aiahagajbcbdbibjcdcjdedidjdfefeifgfifjghgigjhiij;aiahagajbcbdbibjcdcjdedidjefeiejfgfifjghgigjhiij;aiahajbcbebfbibjcdcecjdedjefejfgfifjghgigjhihjij;aiafagahajbcbdbebibjcdcjdedjefeiejfgfifjghgjhjij;aiahajbcbdbebibjcdcjdedjefeiejfgfhfifjghgjhihjij;aiagahajbcbdbebibjcdcjdedjefeiejfgfifjghgigjhjij;aiahajbcbdbebibjcdcjdedjefeiejfgfifjghgigjhihjij;aiafahajbcbdbibjcdcjdedidjefeiejfgfhfifjghgjhjij;aiagahajbcbdbibjcdcjdedfdidjefejfgfifjghgigjhjij;aiagahajbcbdbibjcdcjdedidjefeiejfgfifjghgigjhjij;aiahajbcbdbibjcdcjdedidjefeheiejfgfhfjghgjhihjij;aiahajbcbdbebibjcdcjdedjefegeiejfgfjghgigjhihjij;aiahajbcbdbibjcdcjdedidjefeiejfgfhfifjghgjhihjij;aiahajbcbdbibjcdcjdedidjefegeiejfgfjghgigjhihjij;aiahajbcbdbibjcdcjdedidjefeiejfgfifjghgigjhihjij;aiahafajbcbdbibjcdcjdedfdidjefejfgfifjfhghgihiij;aiahajbcbdbibjcdcjdedfdidjefejfgfifjfhghgihihjij;abahajbcbhbjcdcicfchcjdedidjefeiejfgfhfifjghgjhj;aiahajbcbibjcdcecfcicjdedjefejfgfifjfhghgihihjij;aiahajbcbibjcdcecfcicjdedjefejfgfifjghgigjhihjij;aiahajbcbdbibjcdcjdedfdidjefejfgfhfifjghgjhihjij;aiahajbcbdbibjcdcjdedfdidjefejfgfifjghgigjhihjij;abahajbcbhbjcdcichcjdedidjdgefeiegfgfighgigjhihj;abahajbcbhbjcdcichcjdedidjdgdfefeifgfighgigjhihj;aiahajbcbibjcdcecfcicjdedjdfeffgfifjghgigjhihjij;abahajacbcbhcdcichcjdedidjdfefeifgfifjghgigjhihj;abahajbcbhbjcdcichcjcedediefeiejegfgfighgigjhihj;abahajacbcbhcdcichcjdedfdidjefejegfgfighgigjhihj;abahajbcbhbjcdcichcjcfdedidfefeifgfifjghgigjhihj;aiahajbcbibjcdcicjdedfdgdidjefejegfgghgigjhihjij;abahajacbcbhcdcichcjdedfdidjefejfgfifjghgigjhihj;abahajacbcbhcdcichcjdedidjefeiejfgfifjghgigjhihj;abahajbcbhbjcdcichcjcfcedediefeifgfifjghgigjhihj;aiahafajbcbebibjcdcecjdedjefeiejfgfifjfhghgihiij;aiahajbcbdbibjcdcjdedidjdgefeiegfgfighgigjhihjij;aiahajbcbibjcdcicjdedfdgdidjefejfgfjghgigjhihjij;aiahajbcbdbibjcdcjdedgdidjefegejfgfjghgigjhihjij;abahajbcbhbjcdcichcjdedidjefeiejegfgfighgigjhihj;abahajbcbhbjcdcichcjdedfdidjefejegfgfighgigjhihj;abahajbcbhbjcdcichcjdedidjdfefeifgfifjfhghgihihj;abahajbcbhbjcdcichcjdedidjdfefeifgfifjghgigjhihj;aiahajbcbdbibjcdcjdedfdidjdgefegfgfighgigjhihjij;abahajbcbhbjcdcecichcjdedjefeiejegfgfighgigjhihj;abahajacbcbhcdcecichcjdedjefeiejfgfifjghgigjhihj;aiahajbcbdbibjcdcjdedfdidjefejehfgfifhghgihihjij;aiahajbcbdbibjcdcjdedidjdfefeifgfifjfhghgihihjij;abahajbcbhbjcdcicgchcjdedidjefeiejfgfifjfhghgihj;abahajacbcbhcdcichcjcedediefeiejfgfifjghgigjhihj;abahajbcbhbjcdcecichcjdedjdfefeifgfifjghgigjhihj;abahajbcbhbjcdcichcjcedediefegeiejfgfjghgigjhihj;abahajbcbhbjcdcichcjcedediefeiejfgfifjghgigjhihj;aiahagajbcbdbibjcdcjcedediefegeiejfgfjghgigjhiij;aiahajbcbibjcdcecfcicjdedjdfeffgfifjfhghgihihjij;aiahagajbcbdbibjcdcjdedfdidjefejegfgfighgigjhiij;aiahajbcbebibjcdcecjdedjefeiejfgfifjfhghgihihjij;abahajbcbhbjcdchcjdedidgdhdjefeiejfgfifjghgigjhj;aiahajbcbdbebfbibjcdcjdedjdfeffgfifjghgigjhihjij;aiahajbcbibjcdcfcicjdedfdjefejfgfifjghgigjhihjij;abahajbcbhbjcdcichcjdedfdgdidjefejfgfjghgigjhihj;abahajbcbhbjcdcichcjdedgdidjefegejfgfjghgigjhihj;abahajbcbhbjcdcichcjdedfdidjefejfgfifjghgigjhihj;abahajbcbhbjcdcichcjdedidjefegeiejfgfjghgigjhihj;abahajbcbhbjcdcichcjdedidjefeiejfgfifjghgigjhihj;aiahajbcbdbfbebibjcdcjdjdfefeifgfifjghgigjhihjij;abahajbcbhbjcdcfcichcjdedfdjefejfgfifjghgigjhihj;abahajbcbhbjcdcecichcjdedjefegeiejfgfjghgigjhihj;abahajbcbhbjcdcecichcjdedjefeiejfgfifjghgigjhihj;aiahajbcbdbibjcdcjdedidjdfefeifgfhfifjghgjhihjij;aiahajbcbdbibjcdcjdedfdidjefejegfgfighgigjhihjij;aiahajbcbdbibjcdcjdedidjdfefeifgfifjghgigjhihjij;aiahajbcbdbebfbibjcdcjdedjefejfgfifjghgigjhihjij;aiahajbcbdbfbibjcdcjdedfdjefejfgfifjghgigjhihjij;aiahajbcbebibjcdcecjdedjefeiejfgfifjghgigjhihjij;aiahajbcbdbibjcdcjdedidjdgdfefeifgfighgigjhihjij;abahajbcbhbjcdcichcjdedidjdfefeifgfhfifjghgjhihj;aiahagajbcbdbibjcdcjdedgdfdidjejegfgfighgigjhiij;aiahajbcbibjcdcecfcicjdedjdgefegfgfighgigjhihjij;abahajbcbhbjcdcichcjcedediefeiejfgfhfifjghgjhihj;aiahajbcbibjcdcecicjdedjefegeiejfgfjghgigjhihjij;aiahajbcbibjcdcecfcicjdedjefejegfgfighgigjhihjij;abahajbcbhbjcdcichcjdedidjefeiejfgfhfifjghgjhihj;aiahajbcbibjcdcecgcfcicjdedjejegfgfighgigjhihjij;aiahajbcbibjcdcecicjdedjdgefeiegfgfighgigjhihjij;aiahajbcbdbibjcdcjdedgdfdidjejegfgfighgigjhihjij;abahajbcbhbjcdchcjdedidhdjefeiejegfgfighgigjhihj;aiahajbcbdbebibjcdcjcfdedfefeifgfifjghgigjhihjij;abahajbcbhbjcdchcjdedidhdjdfefeifgfifjghgigjhihj;aiahajbcbdbibjcdcjcedediefegeiejfgfjghgigjhihjij;aiahajbcbibjcdcecicjdedjefeiejehegfgfighgihihjij;abahajbcbhbjcdcichcjdedidjefeiejfgfifjfhghgihihj;abahajbcbhbjcdchcjcededidhefeiejfgfifjghgigjhihj;abahajbcbhbjcdcichcjdedfdidjefejfgfifjfhghgihihj;abahajbcbhbjcdcecichcjdedjefeiejfgfifjfhghgihihj;abahajbhbjbdcdcichdedidhdjefeiejfgfifjghgigjhihj;abahajbcbhbjcdcfcichcjdedfdjefejfgfifjfhghgihihj;aiahajbcbdbibjcdcjdedidjdgdfefeifgfhfighgjhihjij;aiahajbcbdbebibjcdcjdedjdfefeifgfifjghgigjhihjij;abahajbcbhbjcdchcjdedidhdjefeiejfgfifjghgigjhihj;aiahajbcbdbibjcdcjcfdedidfefeifgfifjghgigjhihjij;aiahajbcbebibjcdcecjdedjefeiejegfgfighgigjhihjij;aiahajbcbibjcdcecicjdedjefeiejegfgfighgigjhihjij;aiahajbcbibjcdcicjdedfdidjefejfgfifjghgigjhihjij;aiahajbcbibjcdcicjdedfdidjefejegfgfighgigjhihjij;aiahajbcbibjcdcicjdedgdfdidjejegfgfighgigjhihjij;aiahajbcbibjcdcecicjdedjdfefeifgfifjghgigjhihjij;aiahajbcbibjcdcfcecicjdjdfefeifgfifjghgigjhihjij;aiahajbcbibjcdcecicjdedjefeiejfgfifjghgigjhihjij;aiahajbcbdbibjcdcjcedediefeiejfgfifjghgigjhihjij;aiahajbcbebdbibjcjcedediefeiejfgfifjghgigjhihjij;aiahajbcbibjcdcicjdedidjefeiejfgfifjghgigjhihjij;aiahajbcbebdbibjcjcedediefeiejfgfhfifjghgjhihjij;abahajbcbhbjbdcdchdedidgdhdjefeiejfgfifjghgigjhj;abahajbcbdbhbjcdcjdedidhdjdfefeifgfifjfhghgihihj;abahajbcbdbhbjcdcjdedidhdjefeiejegfgfighgigjhihj;abahajbcbhbjbdcdchdedidhdjefeiejfgfifjghgigjhihj;abahajbcbdbhbjcdcjdedidhdjdfefeifgfifjghgigjhihj;aiahajbcbdbibjcdcjcfdedidfefeifgfhfifjghgjhihjij;aiahajbcbdbibjcdcjcedediefeiejfgfhfifjghgjhihjij;aiahajbcbibjcdcecicjdedjefeiejfgfifjfhghgihihjij;aiahajbcbibjcdcecicjdedjdfefeifgfhfifjghgjhihjij;aiahajbcbibjcdcfcecicjdjdfefeifgfhfifjghgjhihjij;abahajbcbdbhbjcdcjdedidhdjefeiejfgfifjghgigjhihj;abahajbcbdbhbjcdcjdedidhdjefegeiejfgfjghgigjhihj;aiahajbcbibjcdcecicjdedjefeiejfgfhfifjghgjhihjij;abahagajbcbhbjcdcicgchcjdedidjdfefeifgfifjghgigj;abahajadacbcbhcdcichdedidjefegeiejfgfjghgigjhihj;abahajbcbdbibhbjcdcjdedidjefeiejegfgfighgigjhihj;abahagajbcbhbjcdcichcjdedidjdfefeifgfifjghgigjhi;abahajbcbhbjbdcdcichdedidjefeiejegfgfighgigjhihj;abahajadacbcbhcdcichdedidjefeiejfgfifjghgigjhihj;abahajbcbibhbjcdcicjcedediefeiejfgfifjghgigjhihj;abahajacbcbibhcdcicjdedfdidjefejfgfifjghgigjhihj;ahajacbcbibhcdcichcjdedfdidjefejfgfifjghgigjhihj;abahajbcbibhbjcdcicjdedidjdfefeifgfifjghgigjhihj;abahajbcbibhbjbdcdcidedidjefegeiejfgfjghgigjhihj;abahajbcbhbjbdcdcichdedidjefegeiejfgfjghgigjhihj;abahajbcbhbjbdcdcicgchdedidjefeiejfgfifjghgigjhj;abahajbcbhbjbdcdcgchdedidgdjefeiejfgfifjghgigjhj;abahajbcbibhbjcdcicjdedfdidjefejfgfifjghgigjhihj;abahajbcbibhbjcdcecicjdedjefeiejfgfifjghgigjhihj;abahajbcbibhbjcdcicjdedidjefeiejfgfifjghgigjhihj;abahajbcbdbibhbjcdcjdedidjefegeiejfgfjghgigjhihj;abahajbcbdbibhbjcdcjdedidjdfefeifgfifjghgigjhihj;aiahajbcbibjcdcecfcicjdedjefejehfgfifhghgihihjij;abahajacbcbibhcdcecicjdedjefegeiejfgfjghgigjhihj;abahajbcbdbibhbjcdcjdedfdidjefejfgfifjghgigjhihj;abahajbcbdbibhbjcdcjdedidjefeiejfgfifjghgigjhihj;abahagajbcbhbjcdcichcjcedediefeiejfgfifjghgigjhi;abahajbcbhbjbdcdcichdedidjdfefeifgfifjghgigjhihj;abahajbcbhbjbecdcichcedediefeiejfgfifjghgigjhihj;abahajacbcbibhcdcecicjdedjefeiejegfgfighgigjhihj;abahajbcbdbibhbjcdcjdedfdidjefejfgfifjfhghgihihj;abahajbcbhbjbebdcdcicgchdediefeiejfgfifjghgigjhj;abahajbcbhbjbdcdcecichdedjdfefeifgfifjghgigjhihj;abahajbcbhbjbdcdcichdedfdidjefejfgfifjghgigjhihj;abahajbcbhbjbdcdcecichdedjefeiejfgfifjghgigjhihj;abahajbcbibhbjbdcdcidedfdidjefejfgfifjghgigjhihj;abahajacbcbibhcdcecicjdedjefeiejfgfifjghgigjhihj;abahajbcbibhbjbdcdcidedidjefeiejfgfifjghgigjhihj;abahajbcbhbjbdcdcichdedidjefeiejfgfifjghgigjhihj;abahajacbcbibhcdcecicjdedjefeiejfgfhfifjghgjhihj;abahajbcbhbjbdcdcichdedidjefeiejfgfhfifjghgjhihj;ahajacbcbibhcdcecichcjdedjefeiejfgfifjghgigjhihj;ahajacbcbibhcdcecichcjdedjefeiejfgfhfifjghgjhihj;aiahajbcbdbibjcdcjcedediefegeiejfgfjfhghgihihjij;abahajbcbdbibhbjcdcjdedidjdfefeifgfifjfhghgihihj;abahagajbcbhbjcdcichcjcedediefeiejegfgfighgigjhi;ahajacbcbibhcdcichcjdedidjefeiejfgfifjghgigjhihj;abahajbcbhbjbdbececichdedjefeiejfgfifjghgigjhihj;aiahajbcbdbibjcdcjcedediefehegeiejfjfhghgihihjij;abahajbcbdbibhbjcdcjdedfdidjefejfgfhfifjghgjhihj;abahajbcbhbjbebdcdcichdediefeiejfgfifjghgigjhihj;abahajbcbhbjbebdcdcichdedfdiefejfgfifjghgigjhihj;abahajbcbibhbjbdcdcidedfdidjefejfgfifjfhghgihihj;aiahagajbcbdbibjcdcjcedediefeiejfgfhfifjghgjhiij;abahagajbcbhbjcdcicgchcjdedidjefeiejfgfifjghgigj;abahajadbcbhbdcdcecichdedjefeiejfgfifjghgigjhihj;abahagajbcbhbjcdcichcjdedidjefeiejfgfifjghgigjhi;abahajacbcbibhcdcicjdedfdidjefejegfgfighgigjhihj;abahajacbcbibhcdcecicjdedjdfefeifgfifjghgigjhihj;abahajacbcbibhcdcicjdedidjefeiejfgfifjghgigjhihj;abahajadbcbhbdcdcichdedidjefeiejfgfifjghgigjhihj;abahagajbcbhbjbdcdcichdedidjefeiejfgfifjghgigjhi;abaiahajbcbibjcdcicjdedidjefeiejfgfifjghgigjhihj;abahagajadbcbhbdcdcecichdedjefeiejfgfifjghgigjhi;abahagajbcbhbjbdcdcecichdedjefeiejfgfifjghgigjhi"

def decode (s : String) : List (List (Nat × Nat)) :=
  (s.splitOn ";").map fun m =>
    let cs := m.toList.map (fun c => c.toNat - 97)
    let rec pairs : List Nat → List (Nat × Nat)
      | a :: b :: r => (a, b) :: pairs r
      | _ => []
    pairs cs

def hset (adj : Array Nat) (n : Nat) : List Nat :=
  ((allVerts adj n).map (·.2)).eraseDups

def fullSet (n : Nat) : List Nat := 0 :: (List.range (n / 2 - 2)).map (fun t => 2 * t + 6)

def sameSet (a b : List Nat) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

def mapOK (n : Nat) (es : List (Nat × Nat)) : Bool :=
  let adj := mkAdj n es
  let sh := strictHall adj n
  let hs := hset adj n
  es.length == 3 * n - 6 &&
  sh == hs.contains n && sh == sameSet hs (fullSet n) &&
  (sh || sameSet hs [0]) && hs.contains 0

def census (n : Nat) (d : String) : Nat × Nat × Bool :=
  let ms := decode d
  (ms.length, (ms.filter (fun es => strictHall (mkAdj n es) n)).length, ms.all (mapOK n))

theorem census8 : census 8 data8 = (14, 13, true) := by native_decide
theorem census10 : census 10 data10 = (233, 230, true) := by native_decide

def triakisEdges : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(4,1),(4,2),(4,3),(5,0),(5,2),(5,3),
   (6,0),(6,1),(6,3),(7,0),(7,1),(7,2)]

theorem triakis :
    allVerts (mkAdj 8 triakisEdges) 8 = List.replicate 9 (0, 0) ∧
    strictHall (mkAdj 8 triakisEdges) 8 = false := by native_decide

/-- Reducible edges uv: deg u = deg v = 4, exactly two common neighbours p, q, and the
remaining neighbours a ≠ b.  Returns (u, v, a, b). -/
def reducibles (adj : Array Nat) (n : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range n).foldr (fun u acc => (List.range n).foldr (fun v acc2 =>
    if u < v && bit adj[u]! v && popcount adj[u]! == 4 && popcount adj[v]! == 4 then
      let common := adj[u]! &&& adj[v]!
      if popcount common != 2 then acc2 else
      let ra := clearBits adj[u]! (common ||| (1 <<< v))
      let rb := clearBits adj[v]! (common ||| (1 <<< u))
      if popcount ra == 1 && popcount rb == 1 && ra != rb then
        (u, v, lowbit ra, lowbit rb) :: acc2 else acc2
    else acc2) acc) []

def reduceAdj (adj : Array Nat) (u v a b : Nat) : Array Nat :=
  let clr := (1 <<< u) ||| (1 <<< v)
  let adj1 := (adj.map (clearBits · clr)).set! u 0 |>.set! v 0
  (adj1.modify a (· ||| (1 <<< b))).modify b (· ||| (1 <<< a))

def liftOK (n : Nat) (es : List (Nat × Nat)) : Bool :=
  let adj := mkAdj n es
  let full := strictHall adj n
  (reducibles adj n).all fun (u, v, a, b) =>
    let S := (2 ^ n - 1) ^^^ ((1 <<< u) ||| (1 <<< v))
    !strictHallOn (reduceAdj adj u v a b) n S || full

theorem reduction_lifts :
    (decode data8).all (liftOK 8) = true ∧ (decode data10).all (liftOK 10) = true := by
  native_decide
