import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210798 : CertTree := (.conflictDup 4 6 8 10)
theorem t210798_ok : checkTreeNode 12 85 17 [1,7,6,12,10,9,11,4,16,3,2] [] [] t210798 = true := by
  decide +kernel
def t210797 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210797_ok : checkTreeNode 12 85 17 [1,7,6,12,10,9,11,4,0,3,2] [16] [] t210797 = true := by
  decide +kernel
def t209916 : CertTree := (.branch false t210797 [(8,t210798)])
theorem t209916_ok : checkTreeNode 12 85 16 [1,7,6,12,10,9,11,4,0,3,2] [] [] t209916 = true := by
  dsimp only [t209916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210797_ok,t210798_ok]
  decide +kernel
def t206988 : CertTree := (.conflictDup 0 4 7 11)
theorem t206988_ok : checkTreeNode 12 85 15 [1,9,6,7,11,0,8,4,14,3,2] [] [] t206988 = true := by
  decide +kernel
def t206987 : CertTree := (.conflictDup 1 4 5 7)
theorem t206987_ok : checkTreeNode 12 85 15 [1,9,6,7,11,14,8,4,0,3,2] [] [] t206987 = true := by
  decide +kernel
def t206986 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t206986_ok : checkTreeNode 12 85 15 [1,9,6,7,11,0,8,4,0,3,2] [14] [] t206986 = true := by
  decide +kernel
def t206985 : CertTree := (.advance 6 8 t209916)
theorem t206985_ok : checkTreeNode 12 85 15 [1,7,6,12,10,9,11,4,0,3,2] [] [] t206985 = true := by
  dsimp only [t206985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209916_ok]
  decide +kernel
def t198382 : CertTree := (.branch false t206986 [(5,t206987),(8,t206988)])
theorem t198382_ok : checkTreeNode 12 85 14 [1,9,6,7,11,0,8,4,0,3,2] [] [] t198382 = true := by
  dsimp only [t198382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206986_ok,t206987_ok,t206988_ok]
  decide +kernel
def t198381 : CertTree := (.advance 0 3 t206985)
theorem t198381_ok : checkTreeNode 12 85 14 [1,7,6,12,10,9,11,4,0,3,2] [] [] t198381 = true := by
  dsimp only [t198381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206985_ok]
  decide +kernel
def t198292 : CertTree := (.conflictDup 3 5 8 10)
theorem t198292_ok : checkTreeNode 12 85 14 [1,11,8,9,7,0,4,6,13,3,2] [] [] t198292 = true := by
  decide +kernel
def t198291 : CertTree := (.conflictDup 2 4 5 7)
theorem t198291_ok : checkTreeNode 12 85 14 [1,11,8,9,7,13,4,6,0,3,2] [] [] t198291 = true := by
  decide +kernel
def t198290 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198290_ok : checkTreeNode 12 85 14 [1,11,8,9,7,0,4,6,0,3,2] [13] [] t198290 = true := by
  decide +kernel
def t198289 : CertTree := (.conflictDup 4 6 8 11)
theorem t198289_ok : checkTreeNode 12 85 14 [1,8,0,12,7,11,4,6,13,3,2] [] [] t198289 = true := by
  decide +kernel
def t198288 : CertTree := (.conflictDup 1 3 5 8)
theorem t198288_ok : checkTreeNode 12 85 14 [1,8,13,12,7,11,4,6,0,3,2] [] [] t198288 = true := by
  decide +kernel
def t198287 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198287_ok : checkTreeNode 12 85 14 [1,8,0,12,7,11,4,6,0,3,2] [13] [] t198287 = true := by
  decide +kernel
def t198286 : CertTree := (.conflictDup 3 5 8 11)
theorem t198286_ok : checkTreeNode 12 85 14 [1,8,0,11,7,12,4,6,13,3,2] [] [] t198286 = true := by
  decide +kernel
def t198285 : CertTree := (.conflictDup 0 3 5 8)
theorem t198285_ok : checkTreeNode 12 85 14 [1,8,13,11,7,12,4,6,0,3,2] [] [] t198285 = true := by
  decide +kernel
def t198284 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198284_ok : checkTreeNode 12 85 14 [1,8,0,11,7,12,4,6,0,3,2] [13] [] t198284 = true := by
  decide +kernel
def t198283 : CertTree := (.conflictDup 3 5 8 11)
theorem t198283_ok : checkTreeNode 12 85 14 [1,8,12,11,7,0,4,6,13,3,2] [] [] t198283 = true := by
  decide +kernel
def t198282 : CertTree := (.conflictDup 2 4 5 8)
theorem t198282_ok : checkTreeNode 12 85 14 [1,8,12,11,7,13,4,6,0,3,2] [] [] t198282 = true := by
  decide +kernel
def t198281 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198281_ok : checkTreeNode 12 85 14 [1,8,12,11,7,0,4,6,0,3,2] [13] [] t198281 = true := by
  decide +kernel
def t198280 : CertTree := (.conflictDup 3 5 8 10)
theorem t198280_ok : checkTreeNode 12 85 14 [1,11,8,7,9,0,4,6,13,3,2] [] [] t198280 = true := by
  decide +kernel
def t198279 : CertTree := (.conflictDup 1 4 4 7)
theorem t198279_ok : checkTreeNode 12 85 14 [1,11,8,7,9,13,4,6,0,3,2] [] [] t198279 = true := by
  decide +kernel
def t198278 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198278_ok : checkTreeNode 12 85 14 [1,11,8,7,9,0,4,6,0,3,2] [13] [] t198278 = true := by
  decide +kernel
def t198277 : CertTree := (.conflictDup 3 5 7 9)
theorem t198277_ok : checkTreeNode 12 85 14 [1,8,0,7,12,11,4,6,13,3,2] [] [] t198277 = true := by
  decide +kernel
def t198276 : CertTree := (.conflictDup 1 3 5 8)
theorem t198276_ok : checkTreeNode 12 85 14 [1,8,13,7,12,11,4,6,0,3,2] [] [] t198276 = true := by
  decide +kernel
def t198275 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198275_ok : checkTreeNode 12 85 14 [1,8,0,7,12,11,4,6,0,3,2] [13] [] t198275 = true := by
  decide +kernel
def t198274 : CertTree := (.conflictDup 3 5 8 11)
theorem t198274_ok : checkTreeNode 12 85 14 [1,8,0,7,11,12,4,6,13,3,2] [] [] t198274 = true := by
  decide +kernel
def t198273 : CertTree := (.conflictDup 0 3 5 8)
theorem t198273_ok : checkTreeNode 12 85 14 [1,8,13,7,11,12,4,6,0,3,2] [] [] t198273 = true := by
  decide +kernel
def t198272 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198272_ok : checkTreeNode 12 85 14 [1,8,0,7,11,12,4,6,0,3,2] [13] [] t198272 = true := by
  decide +kernel
def t198271 : CertTree := (.conflictDup 3 5 8 11)
theorem t198271_ok : checkTreeNode 12 85 14 [1,8,12,7,11,0,4,6,13,3,2] [] [] t198271 = true := by
  decide +kernel
def t198270 : CertTree := (.conflictDup 0 4 4 7)
theorem t198270_ok : checkTreeNode 12 85 14 [1,8,12,7,11,13,4,6,0,3,2] [] [] t198270 = true := by
  decide +kernel
def t198269 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198269_ok : checkTreeNode 12 85 14 [1,8,12,7,11,0,4,6,0,3,2] [13] [] t198269 = true := by
  decide +kernel
def t198268 : CertTree := (.conflictDup 2 4 8 11)
theorem t198268_ok : checkTreeNode 12 85 14 [1,8,11,7,0,12,4,6,13,3,2] [] [] t198268 = true := by
  decide +kernel
def t198267 : CertTree := (.conflictDup 0 3 3 5)
theorem t198267_ok : checkTreeNode 12 85 14 [1,8,11,7,13,12,4,6,0,3,2] [] [] t198267 = true := by
  decide +kernel
def t198266 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t198266_ok : checkTreeNode 12 85 14 [1,8,11,7,0,12,4,6,0,3,2] [13] [] t198266 = true := by
  decide +kernel
def t179217 : CertTree := (.advance 2 4 t198382)
theorem t179217_ok : checkTreeNode 12 85 13 [1,9,6,7,11,0,8,4,0,3,2] [] [] t179217 = true := by
  dsimp only [t179217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198382_ok]
  decide +kernel
def t179216 : CertTree := (.conflictDup 1 3 8 10)
theorem t179216_ok : checkTreeNode 12 85 13 [1,9,6,7,11,8,0,4,12,3,2] [] [] t179216 = true := by
  decide +kernel
def t179215 : CertTree := (.conflictDup 0 3 6 8)
theorem t179215_ok : checkTreeNode 12 85 13 [1,9,6,7,11,8,12,4,0,3,2] [] [] t179215 = true := by
  decide +kernel
def t179214 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179214_ok : checkTreeNode 12 85 13 [1,9,6,7,11,8,0,4,0,3,2] [12] [] t179214 = true := by
  decide +kernel
def t179213 : CertTree := (.conflictDup 6 8 8 10)
theorem t179213_ok : checkTreeNode 12 85 13 [1,7,6,0,10,9,11,4,12,3,2] [] [] t179213 = true := by
  decide +kernel
def t179212 : CertTree := (.advance 1 3 t198381)
theorem t179212_ok : checkTreeNode 12 85 13 [1,7,6,12,10,9,11,4,0,3,2] [] [] t179212 = true := by
  dsimp only [t179212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198381_ok]
  decide +kernel
def t179211 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t179211_ok : checkTreeNode 12 85 13 [1,7,6,0,10,9,11,4,0,3,2] [12] [] t179211 = true := by
  decide +kernel
def t179210 : CertTree := (.conflictDup 2 4 8 11)
theorem t179210_ok : checkTreeNode 12 85 13 [1,7,6,11,10,9,0,4,12,3,2] [] [] t179210 = true := by
  decide +kernel
def t179209 : CertTree := (.conflictDup 0 4 5 8)
theorem t179209_ok : checkTreeNode 12 85 13 [1,7,6,11,10,9,12,4,0,3,2] [] [] t179209 = true := by
  decide +kernel
def t179208 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179208_ok : checkTreeNode 12 85 13 [1,7,6,11,10,9,0,4,0,3,2] [12] [] t179208 = true := by
  decide +kernel
def t179207 : CertTree := (.conflictDup 3 5 7 11)
theorem t179207_ok : checkTreeNode 12 85 13 [1,7,6,10,11,9,0,4,12,3,2] [] [] t179207 = true := by
  decide +kernel
def t179206 : CertTree := (.conflictDup 2 4 6 8)
theorem t179206_ok : checkTreeNode 12 85 13 [1,7,6,10,11,9,12,4,0,3,2] [] [] t179206 = true := by
  decide +kernel
def t179205 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179205_ok : checkTreeNode 12 85 13 [1,7,6,10,11,9,0,4,0,3,2] [12] [] t179205 = true := by
  decide +kernel
def t179204 : CertTree := (.conflictDup 6 8 8 10)
theorem t179204_ok : checkTreeNode 12 85 13 [1,7,6,0,9,10,11,4,12,3,2] [] [] t179204 = true := by
  decide +kernel
def t179203 : CertTree := (.conflictDup 1 4 5 8)
theorem t179203_ok : checkTreeNode 12 85 13 [1,7,6,12,9,10,11,4,0,3,2] [] [] t179203 = true := by
  decide +kernel
def t179202 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t179202_ok : checkTreeNode 12 85 13 [1,7,6,0,9,10,11,4,0,3,2] [12] [] t179202 = true := by
  decide +kernel
def t179201 : CertTree := (.conflictDup 2 4 8 11)
theorem t179201_ok : checkTreeNode 12 85 13 [1,7,6,11,9,10,0,4,12,3,2] [] [] t179201 = true := by
  decide +kernel
def t179200 : CertTree := (.conflictDup 2 5 5 8)
theorem t179200_ok : checkTreeNode 12 85 13 [1,7,6,11,9,10,12,4,0,3,2] [] [] t179200 = true := by
  decide +kernel
def t179199 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179199_ok : checkTreeNode 12 85 13 [1,7,6,11,9,10,0,4,0,3,2] [12] [] t179199 = true := by
  decide +kernel
def t179198 : CertTree := (.conflictDup 6 8 8 10)
theorem t179198_ok : checkTreeNode 12 85 13 [1,7,6,10,9,0,11,4,12,3,2] [] [] t179198 = true := by
  decide +kernel
def t179197 : CertTree := (.conflictDup 1 4 5 7)
theorem t179197_ok : checkTreeNode 12 85 13 [1,7,6,10,9,12,11,4,0,3,2] [] [] t179197 = true := by
  decide +kernel
def t179196 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t179196_ok : checkTreeNode 12 85 13 [1,7,6,10,9,0,11,4,0,3,2] [12] [] t179196 = true := by
  decide +kernel
def t179195 : CertTree := (.conflictDup 3 5 7 10)
theorem t179195_ok : checkTreeNode 12 85 13 [1,7,6,10,9,11,0,4,12,3,2] [] [] t179195 = true := by
  decide +kernel
def t179194 : CertTree := (.conflictDup 2 4 6 8)
theorem t179194_ok : checkTreeNode 12 85 13 [1,7,6,10,9,11,12,4,0,3,2] [] [] t179194 = true := by
  decide +kernel
def t179193 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179193_ok : checkTreeNode 12 85 13 [1,7,6,10,9,11,0,4,0,3,2] [12] [] t179193 = true := by
  decide +kernel
def t179192 : CertTree := (.conflictDup 2 4 8 10)
theorem t179192_ok : checkTreeNode 12 85 13 [1,7,6,9,11,10,0,4,12,3,2] [] [] t179192 = true := by
  decide +kernel
def t179191 : CertTree := (.conflictDup 2 5 5 8)
theorem t179191_ok : checkTreeNode 12 85 13 [1,7,6,9,11,10,12,4,0,3,2] [] [] t179191 = true := by
  decide +kernel
def t179190 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179190_ok : checkTreeNode 12 85 13 [1,7,6,9,11,10,0,4,0,3,2] [12] [] t179190 = true := by
  decide +kernel
def t179189 : CertTree := (.conflictDup 2 4 8 10)
theorem t179189_ok : checkTreeNode 12 85 13 [1,7,6,9,10,11,0,4,12,3,2] [] [] t179189 = true := by
  decide +kernel
def t179188 : CertTree := (.conflictDup 0 4 5 7)
theorem t179188_ok : checkTreeNode 12 85 13 [1,7,6,9,10,11,12,4,0,3,2] [] [] t179188 = true := by
  decide +kernel
def t179187 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179187_ok : checkTreeNode 12 85 13 [1,7,6,9,10,11,0,4,0,3,2] [12] [] t179187 = true := by
  decide +kernel
def t179026 : CertTree := (.branch false t198290 [(5,t198291),(8,t198292)])
theorem t179026_ok : checkTreeNode 12 85 13 [1,11,8,9,7,0,4,6,0,3,2] [] [] t179026 = true := by
  dsimp only [t179026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198290_ok,t198291_ok,t198292_ok]
  decide +kernel
def t179025 : CertTree := (.conflictDup 5 7 8 10)
theorem t179025_ok : checkTreeNode 12 85 13 [1,8,0,0,7,11,4,6,12,3,2] [] [] t179025 = true := by
  decide +kernel
def t179024 : CertTree := (.branch false t198287 [(2,t198288),(8,t198289)])
theorem t179024_ok : checkTreeNode 12 85 13 [1,8,0,12,7,11,4,6,0,3,2] [] [] t179024 = true := by
  dsimp only [t179024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198287_ok,t198288_ok,t198289_ok]
  decide +kernel
def t179023 : CertTree := (.conflictDup 0 3 5 8)
theorem t179023_ok : checkTreeNode 12 85 13 [1,8,12,0,7,11,4,6,0,3,2] [] [] t179023 = true := by
  decide +kernel
def t179022 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t179022_ok : checkTreeNode 12 85 13 [1,8,0,0,7,11,4,6,0,3,2] [12] [] t179022 = true := by
  decide +kernel
def t179021 : CertTree := (.conflictDup 3 5 7 9)
theorem t179021_ok : checkTreeNode 12 85 13 [1,8,0,11,7,0,4,6,12,3,2] [] [] t179021 = true := by
  decide +kernel
def t179020 : CertTree := (.branch false t198284 [(2,t198285),(8,t198286)])
theorem t179020_ok : checkTreeNode 12 85 13 [1,8,0,11,7,12,4,6,0,3,2] [] [] t179020 = true := by
  dsimp only [t179020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198284_ok,t198285_ok,t198286_ok]
  decide +kernel
def t179019 : CertTree := (.branch false t198281 [(5,t198282),(8,t198283)])
theorem t179019_ok : checkTreeNode 12 85 13 [1,8,12,11,7,0,4,6,0,3,2] [] [] t179019 = true := by
  dsimp only [t179019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198281_ok,t198282_ok,t198283_ok]
  decide +kernel
def t179018 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t179018_ok : checkTreeNode 12 85 13 [1,8,0,11,7,0,4,6,0,3,2] [12] [] t179018 = true := by
  decide +kernel
def t179017 : CertTree := (.dual 10000 [(1333,p 0x44731458a41842082102),(667,p 0x111cc5162106)] [])
theorem t179017_ok : checkTreeNode 12 85 13 [1,8,11,0,7,0,4,6,12,3,2] [] [] t179017 = true := by
  decide +kernel
def t179016 : CertTree := (.conflictDup 1 3 4 6)
theorem t179016_ok : checkTreeNode 12 85 13 [1,8,11,0,7,12,4,6,0,3,2] [] [] t179016 = true := by
  decide +kernel
def t179015 : CertTree := (.conflictDup 1 3 3 5)
theorem t179015_ok : checkTreeNode 12 85 13 [1,8,11,12,7,0,4,6,0,3,2] [] [] t179015 = true := by
  decide +kernel
def t179014 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t179014_ok : checkTreeNode 12 85 13 [1,8,11,0,7,0,4,6,0,3,2] [12] [] t179014 = true := by
  decide +kernel
def t179013 : CertTree := (.branch false t198278 [(5,t198279),(8,t198280)])
theorem t179013_ok : checkTreeNode 12 85 13 [1,11,8,7,9,0,4,6,0,3,2] [] [] t179013 = true := by
  dsimp only [t179013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198278_ok,t198279_ok,t198280_ok]
  decide +kernel
def t179012 : CertTree := (.conflictDup 5 7 8 10)
theorem t179012_ok : checkTreeNode 12 85 13 [1,8,0,7,0,11,4,6,12,3,2] [] [] t179012 = true := by
  decide +kernel
def t179011 : CertTree := (.branch false t198275 [(2,t198276),(8,t198277)])
theorem t179011_ok : checkTreeNode 12 85 13 [1,8,0,7,12,11,4,6,0,3,2] [] [] t179011 = true := by
  dsimp only [t179011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198275_ok,t198276_ok,t198277_ok]
  decide +kernel
def t179010 : CertTree := (.conflictDup 0 3 5 8)
theorem t179010_ok : checkTreeNode 12 85 13 [1,8,12,7,0,11,4,6,0,3,2] [] [] t179010 = true := by
  decide +kernel
def t179009 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t179009_ok : checkTreeNode 12 85 13 [1,8,0,7,0,11,4,6,0,3,2] [12] [] t179009 = true := by
  decide +kernel
def t179008 : CertTree := (.conflictDup 3 5 7 9)
theorem t179008_ok : checkTreeNode 12 85 13 [1,8,0,7,11,0,4,6,12,3,2] [] [] t179008 = true := by
  decide +kernel
def t179007 : CertTree := (.branch false t198272 [(2,t198273),(8,t198274)])
theorem t179007_ok : checkTreeNode 12 85 13 [1,8,0,7,11,12,4,6,0,3,2] [] [] t179007 = true := by
  dsimp only [t179007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198272_ok,t198273_ok,t198274_ok]
  decide +kernel
def t179006 : CertTree := (.branch false t198269 [(5,t198270),(8,t198271)])
theorem t179006_ok : checkTreeNode 12 85 13 [1,8,12,7,11,0,4,6,0,3,2] [] [] t179006 = true := by
  dsimp only [t179006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198269_ok,t198270_ok,t198271_ok]
  decide +kernel
def t179005 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t179005_ok : checkTreeNode 12 85 13 [1,8,0,7,11,0,4,6,0,3,2] [12] [] t179005 = true := by
  decide +kernel
def t179004 : CertTree := (.conflictDup 2 4 7 9)
theorem t179004_ok : checkTreeNode 12 85 13 [1,8,11,7,0,0,4,6,12,3,2] [] [] t179004 = true := by
  decide +kernel
def t179003 : CertTree := (.branch false t198266 [(4,t198267),(8,t198268)])
theorem t179003_ok : checkTreeNode 12 85 13 [1,8,11,7,0,12,4,6,0,3,2] [] [] t179003 = true := by
  dsimp only [t179003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198266_ok,t198267_ok,t198268_ok]
  decide +kernel
def t179002 : CertTree := (.conflictDup 1 3 3 5)
theorem t179002_ok : checkTreeNode 12 85 13 [1,8,11,7,12,0,4,6,0,3,2] [] [] t179002 = true := by
  decide +kernel
def t179001 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t179001_ok : checkTreeNode 12 85 13 [1,8,11,7,0,0,4,6,0,3,2] [12] [] t179001 = true := by
  decide +kernel
def t146709 : CertTree := (.conflictDup 0 3 8 11)
theorem t146709_ok : checkTreeNode 12 85 12 [1,9,6,7,0,0,8,4,11,3,2] [] [] t146709 = true := by
  decide +kernel
def t146708 : CertTree := (.conflictDup 0 4 5 8)
theorem t146708_ok : checkTreeNode 12 85 12 [1,9,6,7,0,11,8,4,0,3,2] [] [] t146708 = true := by
  decide +kernel
def t146707 : CertTree := (.advance 6 8 t179217)
theorem t146707_ok : checkTreeNode 12 85 12 [1,9,6,7,11,0,8,4,0,3,2] [] [] t146707 = true := by
  dsimp only [t146707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179217_ok]
  decide +kernel
def t146706 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t146706_ok : checkTreeNode 12 85 12 [1,9,6,7,0,0,8,4,0,3,2] [11] [] t146706 = true := by
  decide +kernel
def t146705 : CertTree := (.conflictDup 0 3 8 11)
theorem t146705_ok : checkTreeNode 12 85 12 [1,9,6,7,0,8,0,4,11,3,2] [] [] t146705 = true := by
  decide +kernel
def t146704 : CertTree := (.conflictDup 1 3 6 8)
theorem t146704_ok : checkTreeNode 12 85 12 [1,9,6,7,0,8,11,4,0,3,2] [] [] t146704 = true := by
  decide +kernel
def t146703 : CertTree := (.branch false t179214 [(6,t179215),(8,t179216)])
theorem t146703_ok : checkTreeNode 12 85 12 [1,9,6,7,11,8,0,4,0,3,2] [] [] t146703 = true := by
  dsimp only [t146703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179214_ok,t179215_ok,t179216_ok]
  decide +kernel
def t146702 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t146702_ok : checkTreeNode 12 85 12 [1,9,6,7,0,8,0,4,0,3,2] [11] [] t146702 = true := by
  decide +kernel
def t146701 : CertTree := (.conflictDup 1 3 8 10)
theorem t146701_ok : checkTreeNode 12 85 12 [1,8,6,7,0,10,0,4,11,3,2] [] [] t146701 = true := by
  decide +kernel
def t146700 : CertTree := (.conflictDup 0 3 6 8)
theorem t146700_ok : checkTreeNode 12 85 12 [1,8,6,7,0,10,11,4,0,3,2] [] [] t146700 = true := by
  decide +kernel
def t146699 : CertTree := (.conflictDup 1 4 4 6)
theorem t146699_ok : checkTreeNode 12 85 12 [1,8,6,7,11,10,0,4,0,3,2] [] [] t146699 = true := by
  decide +kernel
def t146698 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t146698_ok : checkTreeNode 12 85 12 [1,8,6,7,0,10,0,4,0,3,2] [11] [] t146698 = true := by
  decide +kernel
def t146697 : CertTree := (.conflictDup 1 3 8 10)
theorem t146697_ok : checkTreeNode 12 85 12 [1,8,6,7,10,0,0,4,11,3,2] [] [] t146697 = true := by
  decide +kernel
def t146696 : CertTree := (.conflictDup 0 3 6 8)
theorem t146696_ok : checkTreeNode 12 85 12 [1,8,6,7,10,0,11,4,0,3,2] [] [] t146696 = true := by
  decide +kernel
def t146695 : CertTree := (.conflictDup 1 4 4 6)
theorem t146695_ok : checkTreeNode 12 85 12 [1,8,6,7,10,11,0,4,0,3,2] [] [] t146695 = true := by
  decide +kernel
def t146694 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t146694_ok : checkTreeNode 12 85 12 [1,8,6,7,10,0,0,4,0,3,2] [11] [] t146694 = true := by
  decide +kernel
def t146693 : CertTree := (.conflictDup 0 3 8 10)
theorem t146693_ok : checkTreeNode 12 85 12 [1,7,6,0,10,9,0,4,11,3,2] [] [] t146693 = true := by
  decide +kernel
def t146692 : CertTree := (.branch false t179211 [(3,t179212),(8,t179213)])
theorem t146692_ok : checkTreeNode 12 85 12 [1,7,6,0,10,9,11,4,0,3,2] [] [] t146692 = true := by
  dsimp only [t146692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179211_ok,t179212_ok,t179213_ok]
  decide +kernel
def t146691 : CertTree := (.branch false t179208 [(6,t179209),(8,t179210)])
theorem t146691_ok : checkTreeNode 12 85 12 [1,7,6,11,10,9,0,4,0,3,2] [] [] t146691 = true := by
  dsimp only [t146691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179208_ok,t179209_ok,t179210_ok]
  decide +kernel
def t146690 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t146690_ok : checkTreeNode 12 85 12 [1,7,6,0,10,9,0,4,0,3,2] [11] [] t146690 = true := by
  decide +kernel
def t146689 : CertTree := (.conflictDup 2 4 8 11)
theorem t146689_ok : checkTreeNode 12 85 12 [1,7,6,10,0,9,0,4,11,3,2] [] [] t146689 = true := by
  decide +kernel
def t146688 : CertTree := (.conflictDup 0 4 5 8)
theorem t146688_ok : checkTreeNode 12 85 12 [1,7,6,10,0,9,11,4,0,3,2] [] [] t146688 = true := by
  decide +kernel
def t146687 : CertTree := (.branch false t179205 [(6,t179206),(8,t179207)])
theorem t146687_ok : checkTreeNode 12 85 12 [1,7,6,10,11,9,0,4,0,3,2] [] [] t146687 = true := by
  dsimp only [t146687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179205_ok,t179206_ok,t179207_ok]
  decide +kernel
def t146686 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t146686_ok : checkTreeNode 12 85 12 [1,7,6,10,0,9,0,4,0,3,2] [11] [] t146686 = true := by
  decide +kernel
def t146685 : CertTree := (.conflictDup 0 3 8 10)
theorem t146685_ok : checkTreeNode 12 85 12 [1,7,6,0,9,10,0,4,11,3,2] [] [] t146685 = true := by
  decide +kernel
def t146684 : CertTree := (.branch false t179202 [(3,t179203),(8,t179204)])
theorem t146684_ok : checkTreeNode 12 85 12 [1,7,6,0,9,10,11,4,0,3,2] [] [] t146684 = true := by
  dsimp only [t146684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179202_ok,t179203_ok,t179204_ok]
  decide +kernel
def t146683 : CertTree := (.branch false t179199 [(6,t179200),(8,t179201)])
theorem t146683_ok : checkTreeNode 12 85 12 [1,7,6,11,9,10,0,4,0,3,2] [] [] t146683 = true := by
  dsimp only [t146683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179199_ok,t179200_ok,t179201_ok]
  decide +kernel
def t146682 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t146682_ok : checkTreeNode 12 85 12 [1,7,6,0,9,10,0,4,0,3,2] [11] [] t146682 = true := by
  decide +kernel
def t146681 : CertTree := (.conflictDup 2 4 8 11)
theorem t146681_ok : checkTreeNode 12 85 12 [1,7,6,10,9,0,0,4,11,3,2] [] [] t146681 = true := by
  decide +kernel
def t146680 : CertTree := (.branch false t179196 [(5,t179197),(8,t179198)])
theorem t146680_ok : checkTreeNode 12 85 12 [1,7,6,10,9,0,11,4,0,3,2] [] [] t146680 = true := by
  dsimp only [t146680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179196_ok,t179197_ok,t179198_ok]
  decide +kernel
def t146679 : CertTree := (.branch false t179193 [(6,t179194),(8,t179195)])
theorem t146679_ok : checkTreeNode 12 85 12 [1,7,6,10,9,11,0,4,0,3,2] [] [] t146679 = true := by
  dsimp only [t146679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179193_ok,t179194_ok,t179195_ok]
  decide +kernel
def t146678 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t146678_ok : checkTreeNode 12 85 12 [1,7,6,10,9,0,0,4,0,3,2] [11] [] t146678 = true := by
  decide +kernel
def t146677 : CertTree := (.conflictDup 0 3 8 10)
theorem t146677_ok : checkTreeNode 12 85 12 [1,7,6,9,0,10,0,4,11,3,2] [] [] t146677 = true := by
  decide +kernel
def t146676 : CertTree := (.conflictDup 2 4 6 8)
theorem t146676_ok : checkTreeNode 12 85 12 [1,7,6,9,0,10,11,4,0,3,2] [] [] t146676 = true := by
  decide +kernel
def t146675 : CertTree := (.branch false t179190 [(6,t179191),(8,t179192)])
theorem t146675_ok : checkTreeNode 12 85 12 [1,7,6,9,11,10,0,4,0,3,2] [] [] t146675 = true := by
  dsimp only [t146675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179190_ok,t179191_ok,t179192_ok]
  decide +kernel
def t146674 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t146674_ok : checkTreeNode 12 85 12 [1,7,6,9,0,10,0,4,0,3,2] [11] [] t146674 = true := by
  decide +kernel
def t146673 : CertTree := (.conflictDup 0 3 8 10)
theorem t146673_ok : checkTreeNode 12 85 12 [1,7,6,9,10,0,0,4,11,3,2] [] [] t146673 = true := by
  decide +kernel
def t146672 : CertTree := (.conflictDup 2 4 6 8)
theorem t146672_ok : checkTreeNode 12 85 12 [1,7,6,9,10,0,11,4,0,3,2] [] [] t146672 = true := by
  decide +kernel
def t146671 : CertTree := (.branch false t179187 [(6,t179188),(8,t179189)])
theorem t146671_ok : checkTreeNode 12 85 12 [1,7,6,9,10,11,0,4,0,3,2] [] [] t146671 = true := by
  dsimp only [t146671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179187_ok,t179188_ok,t179189_ok]
  decide +kernel
def t146670 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t146670_ok : checkTreeNode 12 85 12 [1,7,6,9,10,0,0,4,0,3,2] [11] [] t146670 = true := by
  decide +kernel
def t146452 : CertTree := (.conflictDup 4 6 8 11)
theorem t146452_ok : checkTreeNode 12 85 12 [1,0,8,0,7,9,4,6,11,3,2] [] [] t146452 = true := by
  decide +kernel
def t146451 : CertTree := (.conflictDup 2 4 5 8)
theorem t146451_ok : checkTreeNode 12 85 12 [1,0,8,11,7,9,4,6,0,3,2] [] [] t146451 = true := by
  decide +kernel
def t146450 : CertTree := (.conflictDup 1 3 5 8)
theorem t146450_ok : checkTreeNode 12 85 12 [1,11,8,0,7,9,4,6,0,3,2] [] [] t146450 = true := by
  decide +kernel
def t146449 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t146449_ok : checkTreeNode 12 85 12 [1,0,8,0,7,9,4,6,0,3,2] [11] [] t146449 = true := by
  decide +kernel
def t146448 : CertTree := (.conflictDup 3 5 8 11)
theorem t146448_ok : checkTreeNode 12 85 12 [1,0,8,9,7,0,4,6,11,3,2] [] [] t146448 = true := by
  decide +kernel
def t146447 : CertTree := (.dual 8 [(1,p 0x2e5a502927162882)] [])
theorem t146447_ok : checkTreeNode 12 85 12 [1,0,8,9,7,11,4,6,0,3,2] [] [] t146447 = true := by
  decide +kernel
def t146446 : CertTree := (.advance 0 2 t179026)
theorem t146446_ok : checkTreeNode 12 85 12 [1,11,8,9,7,0,4,6,0,3,2] [] [] t146446 = true := by
  dsimp only [t146446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179026_ok]
  decide +kernel
def t146445 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t146445_ok : checkTreeNode 12 85 12 [1,0,8,9,7,0,4,6,0,3,2] [11] [] t146445 = true := by
  decide +kernel
def t146444 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2),(1,p 0x2108)] [])
theorem t146444_ok : checkTreeNode 12 85 12 [1,8,0,0,7,0,4,6,11,3,2] [] [] t146444 = true := by
  decide +kernel
def t146443 : CertTree := (.branch false t179022 [(2,t179023),(3,t179024),(8,t179025)])
theorem t146443_ok : checkTreeNode 12 85 12 [1,8,0,0,7,11,4,6,0,3,2] [] [] t146443 = true := by
  dsimp only [t146443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179022_ok,t179023_ok,t179024_ok,t179025_ok]
  decide +kernel
def t146442 : CertTree := (.branch false t179018 [(2,t179019),(5,t179020),(8,t179021)])
theorem t146442_ok : checkTreeNode 12 85 12 [1,8,0,11,7,0,4,6,0,3,2] [] [] t146442 = true := by
  dsimp only [t146442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179018_ok,t179019_ok,t179020_ok,t179021_ok]
  decide +kernel
def t146441 : CertTree := (.branch false t179014 [(3,t179015),(5,t179016),(8,t179017)])
theorem t146441_ok : checkTreeNode 12 85 12 [1,8,11,0,7,0,4,6,0,3,2] [] [] t146441 = true := by
  dsimp only [t146441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179014_ok,t179015_ok,t179016_ok,t179017_ok]
  decide +kernel
def t146440 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t146440_ok : checkTreeNode 12 85 12 [1,8,0,0,7,0,4,6,0,3,2] [11] [] t146440 = true := by
  decide +kernel
def t146439 : CertTree := (.conflictDup 2 4 8 11)
theorem t146439_ok : checkTreeNode 12 85 12 [1,0,9,7,0,8,4,6,11,3,2] [] [] t146439 = true := by
  decide +kernel
def t146438 : CertTree := (.conflictDup 3 5 5 8)
theorem t146438_ok : checkTreeNode 12 85 12 [1,0,9,7,11,8,4,6,0,3,2] [] [] t146438 = true := by
  decide +kernel
def t146437 : CertTree := (.conflictDup 0 2 5 7)
theorem t146437_ok : checkTreeNode 12 85 12 [1,11,9,7,0,8,4,6,0,3,2] [] [] t146437 = true := by
  decide +kernel
def t146436 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146436_ok : checkTreeNode 12 85 12 [1,0,9,7,0,8,4,6,0,3,2] [11] [] t146436 = true := by
  decide +kernel
def t146435 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146435_ok : checkTreeNode 12 85 12 [1,0,8,7,0,9,4,6,11,3,2] [] [] t146435 = true := by
  decide +kernel
def t146434 : CertTree := (.dual 12 [(1,p 0x5cb4a05a4e2d261a3082)] [])
theorem t146434_ok : checkTreeNode 12 85 12 [1,0,8,7,11,9,4,6,0,3,2] [] [] t146434 = true := by
  decide +kernel
def t146433 : CertTree := (.conflictDup 1 3 5 8)
theorem t146433_ok : checkTreeNode 12 85 12 [1,11,8,7,0,9,4,6,0,3,2] [] [] t146433 = true := by
  decide +kernel
def t146432 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146432_ok : checkTreeNode 12 85 12 [1,0,8,7,0,9,4,6,0,3,2] [11] [] t146432 = true := by
  decide +kernel
def t146431 : CertTree := (.conflictDup 3 5 8 11)
theorem t146431_ok : checkTreeNode 12 85 12 [1,0,8,7,9,0,4,6,11,3,2] [] [] t146431 = true := by
  decide +kernel
def t146430 : CertTree := (.conflictDup 2 4 5 7)
theorem t146430_ok : checkTreeNode 12 85 12 [1,0,8,7,9,11,4,6,0,3,2] [] [] t146430 = true := by
  decide +kernel
def t146429 : CertTree := (.advance 0 2 t179013)
theorem t146429_ok : checkTreeNode 12 85 12 [1,11,8,7,9,0,4,6,0,3,2] [] [] t146429 = true := by
  dsimp only [t146429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179013_ok]
  decide +kernel
def t146428 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t146428_ok : checkTreeNode 12 85 12 [1,0,8,7,9,0,4,6,0,3,2] [11] [] t146428 = true := by
  decide +kernel
def t146427 : CertTree := (.dual 10000 [(526,p 0x9a239482c418820c2),(1053,p 0x89e294824418820c2)] [])
theorem t146427_ok : checkTreeNode 12 85 12 [1,8,0,7,0,0,4,6,11,3,2] [] [] t146427 = true := by
  decide +kernel
def t146426 : CertTree := (.branch false t179009 [(2,t179010),(4,t179011),(8,t179012)])
theorem t146426_ok : checkTreeNode 12 85 12 [1,8,0,7,0,11,4,6,0,3,2] [] [] t146426 = true := by
  dsimp only [t146426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179009_ok,t179010_ok,t179011_ok,t179012_ok]
  decide +kernel
def t146425 : CertTree := (.branch false t179005 [(2,t179006),(5,t179007),(8,t179008)])
theorem t146425_ok : checkTreeNode 12 85 12 [1,8,0,7,11,0,4,6,0,3,2] [] [] t146425 = true := by
  dsimp only [t146425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179005_ok,t179006_ok,t179007_ok,t179008_ok]
  decide +kernel
def t146424 : CertTree := (.branch false t179001 [(4,t179002),(5,t179003),(8,t179004)])
theorem t146424_ok : checkTreeNode 12 85 12 [1,8,11,7,0,0,4,6,0,3,2] [] [] t146424 = true := by
  dsimp only [t146424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179001_ok,t179002_ok,t179003_ok,t179004_ok]
  decide +kernel
def t146423 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t146423_ok : checkTreeNode 12 85 12 [1,8,0,7,0,0,4,6,0,3,2] [11] [] t146423 = true := by
  decide +kernel
def t106846 : CertTree := (.conflictDup 2 4 8 10)
theorem t106846_ok : checkTreeNode 12 85 11 [1,0,6,7,0,9,8,4,10,3,2] [] [] t106846 = true := by
  decide +kernel
def t106845 : CertTree := (.conflictDup 3 5 5 7)
theorem t106845_ok : checkTreeNode 12 85 11 [1,0,6,7,10,9,8,4,0,3,2] [] [] t106845 = true := by
  decide +kernel
def t106844 : CertTree := (.conflictDup 0 3 5 7)
theorem t106844_ok : checkTreeNode 12 85 11 [1,10,6,7,0,9,8,4,0,3,2] [] [] t106844 = true := by
  decide +kernel
def t106843 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106843_ok : checkTreeNode 12 85 11 [1,0,6,7,0,9,8,4,0,3,2] [10] [] t106843 = true := by
  decide +kernel
def t106842 : CertTree := (.conflictDup 2 4 8 10)
theorem t106842_ok : checkTreeNode 12 85 11 [1,0,6,7,9,0,8,4,10,3,2] [] [] t106842 = true := by
  decide +kernel
def t106841 : CertTree := (.conflictDup 2 5 5 8)
theorem t106841_ok : checkTreeNode 12 85 11 [1,0,6,7,9,10,8,4,0,3,2] [] [] t106841 = true := by
  decide +kernel
def t106840 : CertTree := (.conflictDup 1 3 3 5)
theorem t106840_ok : checkTreeNode 12 85 11 [1,10,6,7,9,0,8,4,0,3,2] [] [] t106840 = true := by
  decide +kernel
def t106839 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t106839_ok : checkTreeNode 12 85 11 [1,0,6,7,9,0,8,4,0,3,2] [10] [] t106839 = true := by
  decide +kernel
def t106838 : CertTree := (.branch false t146706 [(4,t146707),(5,t146708),(8,t146709)])
theorem t106838_ok : checkTreeNode 12 85 11 [1,9,6,7,0,0,8,4,0,3,2] [] [] t106838 = true := by
  dsimp only [t106838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146706_ok,t146707_ok,t146708_ok,t146709_ok]
  decide +kernel
def t106837 : CertTree := (.conflictDup 2 4 8 10)
theorem t106837_ok : checkTreeNode 12 85 11 [1,0,6,7,9,8,0,4,10,3,2] [] [] t106837 = true := by
  decide +kernel
def t106836 : CertTree := (.conflictDup 2 5 5 8)
theorem t106836_ok : checkTreeNode 12 85 11 [1,0,6,7,9,8,10,4,0,3,2] [] [] t106836 = true := by
  decide +kernel
def t106835 : CertTree := (.conflictDup 0 3 4 6)
theorem t106835_ok : checkTreeNode 12 85 11 [1,10,6,7,9,8,0,4,0,3,2] [] [] t106835 = true := by
  decide +kernel
def t106834 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t106834_ok : checkTreeNode 12 85 11 [1,0,6,7,9,8,0,4,0,3,2] [10] [] t106834 = true := by
  decide +kernel
def t106833 : CertTree := (.branch false t146702 [(4,t146703),(6,t146704),(8,t146705)])
theorem t106833_ok : checkTreeNode 12 85 11 [1,9,6,7,0,8,0,4,0,3,2] [] [] t106833 = true := by
  dsimp only [t106833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146702_ok,t146703_ok,t146704_ok,t146705_ok]
  decide +kernel
def t106832 : CertTree := (.conflictDup 3 5 8 11)
theorem t106832_ok : checkTreeNode 12 85 11 [1,0,6,7,8,9,0,4,10,3,2] [] [] t106832 = true := by
  decide +kernel
def t106831 : CertTree := (.dual 10001 [(556,p 0x5cb4a05a4e29261a3082),(555,p 0x2e5a502527162882)] [])
theorem t106831_ok : checkTreeNode 12 85 11 [1,0,6,7,8,9,10,4,0,3,2] [] [] t106831 = true := by
  decide +kernel
def t106830 : CertTree := (.conflictDup 0 3 4 6)
theorem t106830_ok : checkTreeNode 12 85 11 [1,10,6,7,8,9,0,4,0,3,2] [] [] t106830 = true := by
  decide +kernel
def t106829 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t106829_ok : checkTreeNode 12 85 11 [1,0,6,7,8,9,0,4,0,3,2] [10] [] t106829 = true := by
  decide +kernel
def t106828 : CertTree := (.conflictDup 0 3 8 11)
theorem t106828_ok : checkTreeNode 12 85 11 [1,8,6,7,0,0,0,4,10,3,2] [] [] t106828 = true := by
  decide +kernel
def t106827 : CertTree := (.conflictDup 1 3 6 8)
theorem t106827_ok : checkTreeNode 12 85 11 [1,8,6,7,0,0,10,4,0,3,2] [] [] t106827 = true := by
  decide +kernel
def t106826 : CertTree := (.branch false t146698 [(4,t146699),(6,t146700),(8,t146701)])
theorem t106826_ok : checkTreeNode 12 85 11 [1,8,6,7,0,10,0,4,0,3,2] [] [] t106826 = true := by
  dsimp only [t106826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146698_ok,t146699_ok,t146700_ok,t146701_ok]
  decide +kernel
def t106825 : CertTree := (.branch false t146694 [(5,t146695),(6,t146696),(8,t146697)])
theorem t106825_ok : checkTreeNode 12 85 11 [1,8,6,7,10,0,0,4,0,3,2] [] [] t106825 = true := by
  dsimp only [t106825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146694_ok,t146695_ok,t146696_ok,t146697_ok]
  decide +kernel
def t106824 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t106824_ok : checkTreeNode 12 85 11 [1,8,6,7,0,0,0,4,0,3,2] [10] [] t106824 = true := by
  decide +kernel
def t106823 : CertTree := (.conflictDup 1 3 8 10)
theorem t106823_ok : checkTreeNode 12 85 11 [1,7,6,0,0,9,0,4,10,3,2] [] [] t106823 = true := by
  decide +kernel
def t106822 : CertTree := (.conflictDup 0 3 6 8)
theorem t106822_ok : checkTreeNode 12 85 11 [1,7,6,0,0,9,10,4,0,3,2] [] [] t106822 = true := by
  decide +kernel
def t106821 : CertTree := (.branch false t146690 [(3,t146691),(6,t146692),(8,t146693)])
theorem t106821_ok : checkTreeNode 12 85 11 [1,7,6,0,10,9,0,4,0,3,2] [] [] t106821 = true := by
  dsimp only [t106821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146690_ok,t146691_ok,t146692_ok,t146693_ok]
  decide +kernel
def t106820 : CertTree := (.branch false t146686 [(4,t146687),(6,t146688),(8,t146689)])
theorem t106820_ok : checkTreeNode 12 85 11 [1,7,6,10,0,9,0,4,0,3,2] [] [] t106820 = true := by
  dsimp only [t106820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146686_ok,t146687_ok,t146688_ok,t146689_ok]
  decide +kernel
def t106819 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t106819_ok : checkTreeNode 12 85 11 [1,7,6,0,0,9,0,4,0,3,2] [10] [] t106819 = true := by
  decide +kernel
def t106818 : CertTree := (.conflictDup 1 3 8 10)
theorem t106818_ok : checkTreeNode 12 85 11 [1,7,6,0,9,0,0,4,10,3,2] [] [] t106818 = true := by
  decide +kernel
def t106817 : CertTree := (.conflictDup 0 3 6 8)
theorem t106817_ok : checkTreeNode 12 85 11 [1,7,6,0,9,0,10,4,0,3,2] [] [] t106817 = true := by
  decide +kernel
def t106816 : CertTree := (.branch false t146682 [(3,t146683),(6,t146684),(8,t146685)])
theorem t106816_ok : checkTreeNode 12 85 11 [1,7,6,0,9,10,0,4,0,3,2] [] [] t106816 = true := by
  dsimp only [t106816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146682_ok,t146683_ok,t146684_ok,t146685_ok]
  decide +kernel
def t106815 : CertTree := (.branch false t146678 [(5,t146679),(6,t146680),(8,t146681)])
theorem t106815_ok : checkTreeNode 12 85 11 [1,7,6,10,9,0,0,4,0,3,2] [] [] t106815 = true := by
  dsimp only [t106815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146678_ok,t146679_ok,t146680_ok,t146681_ok]
  decide +kernel
def t106814 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t106814_ok : checkTreeNode 12 85 11 [1,7,6,0,9,0,0,4,0,3,2] [10] [] t106814 = true := by
  decide +kernel
def t106813 : CertTree := (.conflictDup 2 4 8 11)
theorem t106813_ok : checkTreeNode 12 85 11 [1,7,6,9,0,0,0,4,10,3,2] [] [] t106813 = true := by
  decide +kernel
def t106812 : CertTree := (.conflictDup 0 3 6 8)
theorem t106812_ok : checkTreeNode 12 85 11 [1,7,6,9,0,0,10,4,0,3,2] [] [] t106812 = true := by
  decide +kernel
def t106811 : CertTree := (.branch false t146674 [(4,t146675),(6,t146676),(8,t146677)])
theorem t106811_ok : checkTreeNode 12 85 11 [1,7,6,9,0,10,0,4,0,3,2] [] [] t106811 = true := by
  dsimp only [t106811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146674_ok,t146675_ok,t146676_ok,t146677_ok]
  decide +kernel
def t106810 : CertTree := (.branch false t146670 [(5,t146671),(6,t146672),(8,t146673)])
theorem t106810_ok : checkTreeNode 12 85 11 [1,7,6,9,10,0,0,4,0,3,2] [] [] t106810 = true := by
  dsimp only [t106810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146670_ok,t146671_ok,t146672_ok,t146673_ok]
  decide +kernel
def t106809 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t106809_ok : checkTreeNode 12 85 11 [1,7,6,9,0,0,0,4,0,3,2] [10] [] t106809 = true := by
  decide +kernel
def t106673 : CertTree := (.branch false t146449 [(1,t146450),(3,t146451),(8,t146452)])
theorem t106673_ok : checkTreeNode 12 85 11 [1,0,8,0,7,9,4,6,0,3,2] [] [] t106673 = true := by
  dsimp only [t106673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146449_ok,t146450_ok,t146451_ok,t146452_ok]
  decide +kernel
def t106672 : CertTree := (.branch false t146445 [(1,t146446),(5,t146447),(8,t146448)])
theorem t106672_ok : checkTreeNode 12 85 11 [1,0,8,9,7,0,4,6,0,3,2] [] [] t106672 = true := by
  dsimp only [t106672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146445_ok,t146446_ok,t146447_ok,t146448_ok]
  decide +kernel
def t106671 : CertTree := (.branch false t146440 [(2,t146441),(3,t146442),(5,t146443),(8,t146444)])
theorem t106671_ok : checkTreeNode 12 85 11 [1,8,0,0,7,0,4,6,0,3,2] [] [] t106671 = true := by
  dsimp only [t106671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146440_ok,t146441_ok,t146442_ok,t146443_ok,t146444_ok]
  decide +kernel
def t106670 : CertTree := (.branch false t146436 [(1,t146437),(4,t146438),(8,t146439)])
theorem t106670_ok : checkTreeNode 12 85 11 [1,0,9,7,0,8,4,6,0,3,2] [] [] t106670 = true := by
  dsimp only [t106670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146436_ok,t146437_ok,t146438_ok,t146439_ok]
  decide +kernel
def t106669 : CertTree := (.branch false t146432 [(1,t146433),(4,t146434),(8,t146435)])
theorem t106669_ok : checkTreeNode 12 85 11 [1,0,8,7,0,9,4,6,0,3,2] [] [] t106669 = true := by
  dsimp only [t106669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146432_ok,t146433_ok,t146434_ok,t146435_ok]
  decide +kernel
def t106668 : CertTree := (.branch false t146428 [(1,t146429),(5,t146430),(8,t146431)])
theorem t106668_ok : checkTreeNode 12 85 11 [1,0,8,7,9,0,4,6,0,3,2] [] [] t106668 = true := by
  dsimp only [t106668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146428_ok,t146429_ok,t146430_ok,t146431_ok]
  decide +kernel
def t106667 : CertTree := (.branch false t146423 [(2,t146424),(4,t146425),(5,t146426),(8,t146427)])
theorem t106667_ok : checkTreeNode 12 85 11 [1,8,0,7,0,0,4,6,0,3,2] [] [] t106667 = true := by
  dsimp only [t106667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146423_ok,t146424_ok,t146425_ok,t146426_ok,t146427_ok]
  decide +kernel
def t68778 : CertTree := (.conflictDup 6 8 8 10)
theorem t68778_ok : checkTreeNode 12 85 10 [1,0,6,7,0,0,8,4,9,3,2] [] [] t68778 = true := by
  decide +kernel
def t68777 : CertTree := (.branch false t106843 [(1,t106844),(4,t106845),(8,t106846)])
theorem t68777_ok : checkTreeNode 12 85 10 [1,0,6,7,0,9,8,4,0,3,2] [] [] t68777 = true := by
  dsimp only [t68777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106843_ok,t106844_ok,t106845_ok,t106846_ok]
  decide +kernel
def t68776 : CertTree := (.branch false t106839 [(1,t106840),(5,t106841),(8,t106842)])
theorem t68776_ok : checkTreeNode 12 85 10 [1,0,6,7,9,0,8,4,0,3,2] [] [] t68776 = true := by
  dsimp only [t68776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106839_ok,t106840_ok,t106841_ok,t106842_ok]
  decide +kernel
def t68775 : CertTree := (.advance 0 2 t106838)
theorem t68775_ok : checkTreeNode 12 85 10 [1,9,6,7,0,0,8,4,0,3,2] [] [] t68775 = true := by
  dsimp only [t68775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106838_ok]
  decide +kernel
def t68774 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t68774_ok : checkTreeNode 12 85 10 [1,0,6,7,0,0,8,4,0,3,2] [9] [] t68774 = true := by
  decide +kernel
def t68773 : CertTree := (.conflictDup 2 4 7 9)
theorem t68773_ok : checkTreeNode 12 85 10 [1,0,6,7,0,8,0,4,9,3,2] [] [] t68773 = true := by
  decide +kernel
def t68772 : CertTree := (.conflictDup 2 4 6 8)
theorem t68772_ok : checkTreeNode 12 85 10 [1,0,6,7,0,8,9,4,0,3,2] [] [] t68772 = true := by
  decide +kernel
def t68771 : CertTree := (.branch false t106834 [(1,t106835),(6,t106836),(8,t106837)])
theorem t68771_ok : checkTreeNode 12 85 10 [1,0,6,7,9,8,0,4,0,3,2] [] [] t68771 = true := by
  dsimp only [t68771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106834_ok,t106835_ok,t106836_ok,t106837_ok]
  decide +kernel
def t68770 : CertTree := (.advance 0 2 t106833)
theorem t68770_ok : checkTreeNode 12 85 10 [1,9,6,7,0,8,0,4,0,3,2] [] [] t68770 = true := by
  dsimp only [t68770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106833_ok]
  decide +kernel
def t68769 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t68769_ok : checkTreeNode 12 85 10 [1,0,6,7,0,8,0,4,0,3,2] [9] [] t68769 = true := by
  decide +kernel
def t68768 : CertTree := (.conflictDup 2 4 7 9)
theorem t68768_ok : checkTreeNode 12 85 10 [1,0,6,7,8,0,0,4,9,3,2] [] [] t68768 = true := by
  decide +kernel
def t68767 : CertTree := (.conflictDup 2 4 6 8)
theorem t68767_ok : checkTreeNode 12 85 10 [1,0,6,7,8,0,9,4,0,3,2] [] [] t68767 = true := by
  decide +kernel
def t68766 : CertTree := (.branch false t106829 [(1,t106830),(6,t106831),(8,t106832)])
theorem t68766_ok : checkTreeNode 12 85 10 [1,0,6,7,8,9,0,4,0,3,2] [] [] t68766 = true := by
  dsimp only [t68766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106829_ok,t106830_ok,t106831_ok,t106832_ok]
  decide +kernel
def t68765 : CertTree := (.conflictDup 1 3 3 5)
theorem t68765_ok : checkTreeNode 12 85 10 [1,9,6,7,8,0,0,4,0,3,2] [] [] t68765 = true := by
  decide +kernel
def t68764 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t68764_ok : checkTreeNode 12 85 10 [1,0,6,7,8,0,0,4,0,3,2] [9] [] t68764 = true := by
  decide +kernel
def t68763 : CertTree := (.branch false t106824 [(4,t106825),(5,t106826),(6,t106827),(8,t106828)])
theorem t68763_ok : checkTreeNode 12 85 10 [1,8,6,7,0,0,0,4,0,3,2] [] [] t68763 = true := by
  dsimp only [t68763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106824_ok,t106825_ok,t106826_ok,t106827_ok,t106828_ok]
  decide +kernel
def t68762 : CertTree := (.conflictDup 0 3 8 11)
theorem t68762_ok : checkTreeNode 12 85 10 [1,7,6,0,0,0,0,4,9,3,2] [] [] t68762 = true := by
  decide +kernel
def t68761 : CertTree := (.conflictDup 1 3 6 8)
theorem t68761_ok : checkTreeNode 12 85 10 [1,7,6,0,0,0,9,4,0,3,2] [] [] t68761 = true := by
  decide +kernel
def t68760 : CertTree := (.branch false t106819 [(3,t106820),(4,t106821),(6,t106822),(8,t106823)])
theorem t68760_ok : checkTreeNode 12 85 10 [1,7,6,0,0,9,0,4,0,3,2] [] [] t68760 = true := by
  dsimp only [t68760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106819_ok,t106820_ok,t106821_ok,t106822_ok,t106823_ok]
  decide +kernel
def t68759 : CertTree := (.branch false t106814 [(3,t106815),(5,t106816),(6,t106817),(8,t106818)])
theorem t68759_ok : checkTreeNode 12 85 10 [1,7,6,0,9,0,0,4,0,3,2] [] [] t68759 = true := by
  dsimp only [t68759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106814_ok,t106815_ok,t106816_ok,t106817_ok,t106818_ok]
  decide +kernel
def t68758 : CertTree := (.branch false t106809 [(4,t106810),(5,t106811),(6,t106812),(8,t106813)])
theorem t68758_ok : checkTreeNode 12 85 10 [1,7,6,9,0,0,0,4,0,3,2] [] [] t68758 = true := by
  dsimp only [t68758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106809_ok,t106810_ok,t106811_ok,t106812_ok,t106813_ok]
  decide +kernel
def t68757 : CertTree := (.dual 48 [(2,p 0x172d282e9a278c41852082902),(1,p 0x172d282689e68a41842082102),(2,p 0x172d282289e68841842082102),(3,p 0x2d292279a2908),(1,p 0x1e6962108)] [])
theorem t68757_ok : checkTreeNode 12 85 10 [1,7,6,0,0,0,0,4,0,3,2] [9] [] t68757 = true := by
  decide +kernel
def t68719 : CertTree := (.conflictDup 3 5 7 9)
theorem t68719_ok : checkTreeNode 12 85 10 [1,0,0,8,7,0,4,6,9,3,2] [] [] t68719 = true := by
  decide +kernel
def t68718 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t68718_ok : checkTreeNode 12 85 10 [1,0,0,8,7,9,4,6,0,3,2] [] [] t68718 = true := by
  decide +kernel
def t68717 : CertTree := (.dual 10000 [(370,p 0x5cb4a05a4e44831441881cc3162882),(741,p 0x2e5a502d2722418a1cc4162882),(556,p 0xa1082)] [])
theorem t68717_ok : checkTreeNode 12 85 10 [1,0,9,8,7,0,4,6,0,3,2] [] [] t68717 = true := by
  decide +kernel
def t68716 : CertTree := (.conflictDup 0 2 6 8)
theorem t68716_ok : checkTreeNode 12 85 10 [1,9,0,8,7,0,4,6,0,3,2] [] [] t68716 = true := by
  decide +kernel
def t68715 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t68715_ok : checkTreeNode 12 85 10 [1,0,0,8,7,0,4,6,0,3,2] [9] [] t68715 = true := by
  decide +kernel
def t68714 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t68714_ok : checkTreeNode 12 85 10 [1,0,8,0,7,0,4,6,9,3,2] [] [] t68714 = true := by
  decide +kernel
def t68713 : CertTree := (.advance 6 8 t106673)
theorem t68713_ok : checkTreeNode 12 85 10 [1,0,8,0,7,9,4,6,0,3,2] [] [] t68713 = true := by
  dsimp only [t68713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106673_ok]
  decide +kernel
def t68712 : CertTree := (.advance 6 8 t106672)
theorem t68712_ok : checkTreeNode 12 85 10 [1,0,8,9,7,0,4,6,0,3,2] [] [] t68712 = true := by
  dsimp only [t68712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106672_ok]
  decide +kernel
def t68711 : CertTree := (.conflictDup 0 2 6 8)
theorem t68711_ok : checkTreeNode 12 85 10 [1,9,8,0,7,0,4,6,0,3,2] [] [] t68711 = true := by
  decide +kernel
def t68710 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t68710_ok : checkTreeNode 12 85 10 [1,0,8,0,7,0,4,6,0,3,2] [9] [] t68710 = true := by
  decide +kernel
def t68709 : CertTree := (.advance 6 8 t106671)
theorem t68709_ok : checkTreeNode 12 85 10 [1,8,0,0,7,0,4,6,0,3,2] [] [] t68709 = true := by
  dsimp only [t68709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106671_ok]
  decide +kernel
def t68708 : CertTree := (.conflictDup 5 7 8 10)
theorem t68708_ok : checkTreeNode 12 85 10 [1,0,0,7,0,8,4,6,9,3,2] [] [] t68708 = true := by
  decide +kernel
def t68707 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t68707_ok : checkTreeNode 12 85 10 [1,0,0,7,9,8,4,6,0,3,2] [] [] t68707 = true := by
  decide +kernel
def t68706 : CertTree := (.advance 6 8 t106670)
theorem t68706_ok : checkTreeNode 12 85 10 [1,0,9,7,0,8,4,6,0,3,2] [] [] t68706 = true := by
  dsimp only [t68706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106670_ok]
  decide +kernel
def t68705 : CertTree := (.conflictDup 0 2 6 8)
theorem t68705_ok : checkTreeNode 12 85 10 [1,9,0,7,0,8,4,6,0,3,2] [] [] t68705 = true := by
  decide +kernel
def t68704 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t68704_ok : checkTreeNode 12 85 10 [1,0,0,7,0,8,4,6,0,3,2] [9] [] t68704 = true := by
  decide +kernel
def t68703 : CertTree := (.conflictDup 3 5 7 9)
theorem t68703_ok : checkTreeNode 12 85 10 [1,0,0,7,8,0,4,6,9,3,2] [] [] t68703 = true := by
  decide +kernel
def t68702 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t68702_ok : checkTreeNode 12 85 10 [1,0,0,7,8,9,4,6,0,3,2] [] [] t68702 = true := by
  decide +kernel
def t68701 : CertTree := (.dual 10000 [(370,p 0x5cb4a05a4e44831441881cc3162882),(741,p 0x2e5a502d2722418a1cc4162882),(556,p 0xa1082)] [])
theorem t68701_ok : checkTreeNode 12 85 10 [1,0,9,7,8,0,4,6,0,3,2] [] [] t68701 = true := by
  decide +kernel
def t68700 : CertTree := (.conflictDup 0 2 6 8)
theorem t68700_ok : checkTreeNode 12 85 10 [1,9,0,7,8,0,4,6,0,3,2] [] [] t68700 = true := by
  decide +kernel
def t68699 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t68699_ok : checkTreeNode 12 85 10 [1,0,0,7,8,0,4,6,0,3,2] [9] [] t68699 = true := by
  decide +kernel
def t68698 : CertTree := (.conflictDup 2 4 7 9)
theorem t68698_ok : checkTreeNode 12 85 10 [1,0,8,7,0,0,4,6,9,3,2] [] [] t68698 = true := by
  decide +kernel
def t68697 : CertTree := (.advance 6 8 t106669)
theorem t68697_ok : checkTreeNode 12 85 10 [1,0,8,7,0,9,4,6,0,3,2] [] [] t68697 = true := by
  dsimp only [t68697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106669_ok]
  decide +kernel
def t68696 : CertTree := (.advance 6 8 t106668)
theorem t68696_ok : checkTreeNode 12 85 10 [1,0,8,7,9,0,4,6,0,3,2] [] [] t68696 = true := by
  dsimp only [t68696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106668_ok]
  decide +kernel
def t68695 : CertTree := (.conflictDup 0 2 6 8)
theorem t68695_ok : checkTreeNode 12 85 10 [1,9,8,7,0,0,4,6,0,3,2] [] [] t68695 = true := by
  decide +kernel
def t68694 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t68694_ok : checkTreeNode 12 85 10 [1,0,8,7,0,0,4,6,0,3,2] [9] [] t68694 = true := by
  decide +kernel
def t68693 : CertTree := (.advance 6 8 t106667)
theorem t68693_ok : checkTreeNode 12 85 10 [1,8,0,7,0,0,4,6,0,3,2] [] [] t68693 = true := by
  dsimp only [t68693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106667_ok]
  decide +kernel
def t36863 : CertTree := (.conflictDup 2 4 8 11)
theorem t36863_ok : checkTreeNode 12 85 9 [1,0,6,7,0,0,0,4,8,3,2] [] [] t36863 = true := by
  decide +kernel
def t36862 : CertTree := (.branch false t68774 [(1,t68775),(4,t68776),(5,t68777),(8,t68778)])
theorem t36862_ok : checkTreeNode 12 85 9 [1,0,6,7,0,0,8,4,0,3,2] [] [] t36862 = true := by
  dsimp only [t36862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68774_ok,t68775_ok,t68776_ok,t68777_ok,t68778_ok]
  decide +kernel
def t36861 : CertTree := (.branch false t68769 [(1,t68770),(4,t68771),(6,t68772),(8,t68773)])
theorem t36861_ok : checkTreeNode 12 85 9 [1,0,6,7,0,8,0,4,0,3,2] [] [] t36861 = true := by
  dsimp only [t36861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68769_ok,t68770_ok,t68771_ok,t68772_ok,t68773_ok]
  decide +kernel
def t36860 : CertTree := (.branch false t68764 [(1,t68765),(5,t68766),(6,t68767),(8,t68768)])
theorem t36860_ok : checkTreeNode 12 85 9 [1,0,6,7,8,0,0,4,0,3,2] [] [] t36860 = true := by
  dsimp only [t36860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68764_ok,t68765_ok,t68766_ok,t68767_ok,t68768_ok]
  decide +kernel
def t36859 : CertTree := (.advance 0 2 t68763)
theorem t36859_ok : checkTreeNode 12 85 9 [1,8,6,7,0,0,0,4,0,3,2] [] [] t36859 = true := by
  dsimp only [t36859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68763_ok]
  decide +kernel
def t36858 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t36858_ok : checkTreeNode 12 85 9 [1,0,6,7,0,0,0,4,0,3,2] [8] [] t36858 = true := by
  decide +kernel
def t36857 : CertTree := (.branch false t68757 [(3,t68758),(4,t68759),(5,t68760),(6,t68761),(8,t68762)])
theorem t36857_ok : checkTreeNode 12 85 9 [1,7,6,0,0,0,0,4,0,3,2] [] [] t36857 = true := by
  dsimp only [t36857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68757_ok,t68758_ok,t68759_ok,t68760_ok,t68761_ok,t68762_ok]
  decide +kernel
def t36831 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t36831_ok : checkTreeNode 12 85 9 [1,0,0,0,7,0,4,6,8,3,2] [] [] t36831 = true := by
  decide +kernel
def t36830 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d25227962882),(1333,p 0x1238a1082),(1000,p 0x38a1082)] [])
theorem t36830_ok : checkTreeNode 12 85 9 [1,0,0,0,7,8,4,6,0,3,2] [] [] t36830 = true := by
  decide +kernel
def t36829 : CertTree := (.branch false t68715 [(1,t68716),(2,t68717),(5,t68718),(8,t68719)])
theorem t36829_ok : checkTreeNode 12 85 9 [1,0,0,8,7,0,4,6,0,3,2] [] [] t36829 = true := by
  dsimp only [t36829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68715_ok,t68716_ok,t68717_ok,t68718_ok,t68719_ok]
  decide +kernel
def t36828 : CertTree := (.branch false t68710 [(1,t68711),(3,t68712),(5,t68713),(8,t68714)])
theorem t36828_ok : checkTreeNode 12 85 9 [1,0,8,0,7,0,4,6,0,3,2] [] [] t36828 = true := by
  dsimp only [t36828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68710_ok,t68711_ok,t68712_ok,t68713_ok,t68714_ok]
  decide +kernel
def t36827 : CertTree := (.advance 0 2 t68709)
theorem t36827_ok : checkTreeNode 12 85 9 [1,8,0,0,7,0,4,6,0,3,2] [] [] t36827 = true := by
  dsimp only [t36827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68709_ok]
  decide +kernel
def t36826 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t36826_ok : checkTreeNode 12 85 9 [1,0,0,0,7,0,4,6,0,3,2] [8] [] t36826 = true := by
  decide +kernel
def t36825 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t36825_ok : checkTreeNode 12 85 9 [1,0,0,7,0,0,4,6,8,3,2] [] [] t36825 = true := by
  decide +kernel
def t36824 : CertTree := (.branch false t68704 [(1,t68705),(2,t68706),(4,t68707),(8,t68708)])
theorem t36824_ok : checkTreeNode 12 85 9 [1,0,0,7,0,8,4,6,0,3,2] [] [] t36824 = true := by
  dsimp only [t36824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68704_ok,t68705_ok,t68706_ok,t68707_ok,t68708_ok]
  decide +kernel
def t36823 : CertTree := (.branch false t68699 [(1,t68700),(2,t68701),(5,t68702),(8,t68703)])
theorem t36823_ok : checkTreeNode 12 85 9 [1,0,0,7,8,0,4,6,0,3,2] [] [] t36823 = true := by
  dsimp only [t36823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68699_ok,t68700_ok,t68701_ok,t68702_ok,t68703_ok]
  decide +kernel
def t36822 : CertTree := (.branch false t68694 [(1,t68695),(4,t68696),(5,t68697),(8,t68698)])
theorem t36822_ok : checkTreeNode 12 85 9 [1,0,8,7,0,0,4,6,0,3,2] [] [] t36822 = true := by
  dsimp only [t36822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68694_ok,t68695_ok,t68696_ok,t68697_ok,t68698_ok]
  decide +kernel
def t36821 : CertTree := (.advance 0 2 t68693)
theorem t36821_ok : checkTreeNode 12 85 9 [1,8,0,7,0,0,4,6,0,3,2] [] [] t36821 = true := by
  dsimp only [t36821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68693_ok]
  decide +kernel
def t36820 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t36820_ok : checkTreeNode 12 85 9 [1,0,0,7,0,0,4,6,0,3,2] [8] [] t36820 = true := by
  decide +kernel
def t18583 : CertTree := (.branch false t36858 [(1,t36859),(4,t36860),(5,t36861),(6,t36862),(8,t36863)])
theorem t18583_ok : checkTreeNode 12 85 8 [1,0,6,7,0,0,0,4,0,3,2] [] [] t18583 = true := by
  dsimp only [t18583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36858_ok,t36859_ok,t36860_ok,t36861_ok,t36862_ok,t36863_ok]
  decide +kernel
def t18582 : CertTree := (.advance 0 2 t36857)
theorem t18582_ok : checkTreeNode 12 85 8 [1,7,6,0,0,0,0,4,0,3,2] [] [] t18582 = true := by
  dsimp only [t18582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36857_ok]
  decide +kernel
def t18581 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t18581_ok : checkTreeNode 12 85 8 [1,0,6,0,0,0,0,4,0,3,2] [7] [] t18581 = true := by
  decide +kernel
def t18572 : CertTree := (.conflictDup 6 8 8 10)
theorem t18572_ok : checkTreeNode 12 85 8 [1,0,0,0,0,0,4,6,7,3,2] [] [] t18572 = true := by
  decide +kernel
def t18571 : CertTree := (.dual 10000 [(455,p 0x172d2816938a49889e6922082),(454,p 0x172d2816938a49889e5922082),(2273,p 0x59238a1082)] [])
theorem t18571_ok : checkTreeNode 12 85 8 [1,0,0,0,0,7,4,6,0,3,2] [] [] t18571 = true := by
  decide +kernel
def t18570 : CertTree := (.branch false t36826 [(1,t36827),(2,t36828),(3,t36829),(5,t36830),(8,t36831)])
theorem t18570_ok : checkTreeNode 12 85 8 [1,0,0,0,7,0,4,6,0,3,2] [] [] t18570 = true := by
  dsimp only [t18570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36826_ok,t36827_ok,t36828_ok,t36829_ok,t36830_ok,t36831_ok]
  decide +kernel
def t18569 : CertTree := (.branch false t36820 [(1,t36821),(2,t36822),(4,t36823),(5,t36824),(8,t36825)])
theorem t18569_ok : checkTreeNode 12 85 8 [1,0,0,7,0,0,4,6,0,3,2] [] [] t18569 = true := by
  dsimp only [t18569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36820_ok,t36821_ok,t36822_ok,t36823_ok,t36824_ok,t36825_ok]
  decide +kernel
end Pure12L85
