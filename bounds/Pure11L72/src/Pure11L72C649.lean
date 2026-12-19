import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t220574 : CertTree := (.conflictDup 0 3 7 10)
theorem t220574_ok : checkTreeNode 11 72 15 [1,3,14,2,8,11,9,6,7,5] [] [] t220574 = true := by
  decide +kernel
def t220573 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t220573_ok : checkTreeNode 11 72 15 [1,3,0,2,8,11,9,6,7,5] [14] [] t220573 = true := by
  decide +kernel
def t208285 : CertTree := (.branch false t220573 [(2,t220574)])
theorem t208285_ok : checkTreeNode 11 72 14 [1,3,0,2,8,11,9,6,7,5] [] [] t208285 = true := by
  dsimp only [t208285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220573_ok,t220574_ok]
  decide +kernel
def t185066 : CertTree := (.advance 7 9 t208285)
theorem t185066_ok : checkTreeNode 11 72 13 [1,3,0,2,8,11,9,6,7,5] [] [] t185066 = true := by
  dsimp only [t185066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208285_ok]
  decide +kernel
def t185065 : CertTree := (.conflictDup 2 4 8 10)
theorem t185065_ok : checkTreeNode 11 72 13 [1,3,12,2,8,11,7,6,9,5] [] [] t185065 = true := by
  decide +kernel
def t185064 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t185064_ok : checkTreeNode 11 72 13 [1,3,0,2,8,11,7,6,9,5] [12] [] t185064 = true := by
  decide +kernel
def t185063 : CertTree := (.conflictDup 2 4 7 9)
theorem t185063_ok : checkTreeNode 11 72 13 [1,3,12,2,7,11,10,6,8,5] [] [] t185063 = true := by
  decide +kernel
def t185062 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t185062_ok : checkTreeNode 11 72 13 [1,3,0,2,7,11,10,6,8,5] [12] [] t185062 = true := by
  decide +kernel
def t185061 : CertTree := (.conflictDup 1 3 8 10)
theorem t185061_ok : checkTreeNode 11 72 13 [1,3,12,2,7,11,8,6,10,5] [] [] t185061 = true := by
  decide +kernel
def t185060 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t185060_ok : checkTreeNode 11 72 13 [1,3,0,2,7,11,8,6,10,5] [12] [] t185060 = true := by
  decide +kernel
def t153243 : CertTree := (.advance 8 10 t185066)
theorem t153243_ok : checkTreeNode 11 72 12 [1,3,0,2,8,11,9,6,7,5] [] [] t153243 = true := by
  dsimp only [t153243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185066_ok]
  decide +kernel
def t153242 : CertTree := (.conflictDup 2 4 7 9)
theorem t153242_ok : checkTreeNode 11 72 12 [1,3,11,2,8,0,9,6,7,5] [] [] t153242 = true := by
  decide +kernel
def t153241 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t153241_ok : checkTreeNode 11 72 12 [1,3,0,2,8,0,9,6,7,5] [11] [] t153241 = true := by
  decide +kernel
def t153240 : CertTree := (.conflictDup 4 6 6 8)
theorem t153240_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,11,6,7,5] [] [] t153240 = true := by
  decide +kernel
def t153239 : CertTree := (.conflictDup 2 4 7 9)
theorem t153239_ok : checkTreeNode 11 72 12 [1,3,11,2,8,9,0,6,7,5] [] [] t153239 = true := by
  decide +kernel
def t153238 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t153238_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,0,6,7,5] [11] [] t153238 = true := by
  decide +kernel
def t153237 : CertTree := (.branch false t185064 [(2,t185065)])
theorem t153237_ok : checkTreeNode 11 72 12 [1,3,0,2,8,11,7,6,9,5] [] [] t153237 = true := by
  dsimp only [t153237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185064_ok,t185065_ok]
  decide +kernel
def t153236 : CertTree := (.conflictDup 1 3 8 10)
theorem t153236_ok : checkTreeNode 11 72 12 [1,3,11,2,8,0,7,6,9,5] [] [] t153236 = true := by
  decide +kernel
def t153235 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153235_ok : checkTreeNode 11 72 12 [1,3,0,2,8,0,7,6,9,5] [11] [] t153235 = true := by
  decide +kernel
def t153234 : CertTree := (.conflictDup 5 7 8 10)
theorem t153234_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,7,6,11,5] [] [] t153234 = true := by
  decide +kernel
def t153233 : CertTree := (.conflictDup 2 4 6 8)
theorem t153233_ok : checkTreeNode 11 72 12 [1,3,11,2,8,9,7,6,0,5] [] [] t153233 = true := by
  decide +kernel
def t153232 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t153232_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,7,6,0,5] [11] [] t153232 = true := by
  decide +kernel
def t153231 : CertTree := (.branch false t185062 [(2,t185063)])
theorem t153231_ok : checkTreeNode 11 72 12 [1,3,0,2,7,11,10,6,8,5] [] [] t153231 = true := by
  dsimp only [t153231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185062_ok,t185063_ok]
  decide +kernel
def t153230 : CertTree := (.conflictDup 2 4 8 10)
theorem t153230_ok : checkTreeNode 11 72 12 [1,3,11,2,7,0,10,6,8,5] [] [] t153230 = true := by
  decide +kernel
def t153229 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t153229_ok : checkTreeNode 11 72 12 [1,3,0,2,7,0,10,6,8,5] [11] [] t153229 = true := by
  decide +kernel
def t153228 : CertTree := (.branch false t185060 [(2,t185061)])
theorem t153228_ok : checkTreeNode 11 72 12 [1,3,0,2,7,11,8,6,10,5] [] [] t153228 = true := by
  dsimp only [t153228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185060_ok,t185061_ok]
  decide +kernel
def t153227 : CertTree := (.conflictDup 0 3 8 10)
theorem t153227_ok : checkTreeNode 11 72 12 [1,3,11,2,7,0,8,6,10,5] [] [] t153227 = true := by
  decide +kernel
def t153226 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153226_ok : checkTreeNode 11 72 12 [1,3,0,2,7,0,8,6,10,5] [11] [] t153226 = true := by
  decide +kernel
def t153225 : CertTree := (.conflictDup 4 6 7 9)
theorem t153225_ok : checkTreeNode 11 72 12 [1,3,0,2,7,10,8,6,11,5] [] [] t153225 = true := by
  decide +kernel
def t153224 : CertTree := (.conflictDup 1 3 6 8)
theorem t153224_ok : checkTreeNode 11 72 12 [1,3,11,2,7,10,8,6,0,5] [] [] t153224 = true := by
  decide +kernel
def t153223 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t153223_ok : checkTreeNode 11 72 12 [1,3,0,2,7,10,8,6,0,5] [11] [] t153223 = true := by
  decide +kernel
def t153222 : CertTree := (.conflictDup 6 8 8 10)
theorem t153222_ok : checkTreeNode 11 72 12 [1,3,0,2,7,8,10,6,11,5] [] [] t153222 = true := by
  decide +kernel
def t153221 : CertTree := (.conflictDup 1 4 6 8)
theorem t153221_ok : checkTreeNode 11 72 12 [1,3,11,2,7,8,10,6,0,5] [] [] t153221 = true := by
  decide +kernel
def t153220 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t153220_ok : checkTreeNode 11 72 12 [1,3,0,2,7,8,10,6,0,5] [11] [] t153220 = true := by
  decide +kernel
def t153219 : CertTree := (.conflictDup 3 6 7 10)
theorem t153219_ok : checkTreeNode 11 72 12 [1,3,0,2,8,11,6,9,7,5] [] [] t153219 = true := by
  decide +kernel
def t153218 : CertTree := (.conflictDup 2 5 7 10)
theorem t153218_ok : checkTreeNode 11 72 12 [1,3,11,2,8,0,6,9,7,5] [] [] t153218 = true := by
  decide +kernel
def t153217 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t153217_ok : checkTreeNode 11 72 12 [1,3,0,2,8,0,6,9,7,5] [11] [] t153217 = true := by
  decide +kernel
def t153216 : CertTree := (.conflictDup 4 7 7 10)
theorem t153216_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,6,11,7,5] [] [] t153216 = true := by
  decide +kernel
def t153215 : CertTree := (.conflictDup 0 3 5 7)
theorem t153215_ok : checkTreeNode 11 72 12 [1,3,11,2,8,9,6,0,7,5] [] [] t153215 = true := by
  decide +kernel
def t153214 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2),(2,p 0x4210)] [])
theorem t153214_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,6,0,7,5] [11] [] t153214 = true := by
  decide +kernel
def t153213 : CertTree := (.conflictDup 3 6 7 10)
theorem t153213_ok : checkTreeNode 11 72 12 [1,3,0,2,8,11,6,7,9,5] [] [] t153213 = true := by
  decide +kernel
def t153212 : CertTree := (.conflictDup 1 3 8 10)
theorem t153212_ok : checkTreeNode 11 72 12 [1,3,11,2,8,0,6,7,9,5] [] [] t153212 = true := by
  decide +kernel
def t153211 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153211_ok : checkTreeNode 11 72 12 [1,3,0,2,8,0,6,7,9,5] [11] [] t153211 = true := by
  decide +kernel
def t153210 : CertTree := (.conflictDup 4 7 7 10)
theorem t153210_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,6,7,11,5] [] [] t153210 = true := by
  decide +kernel
def t153209 : CertTree := (.conflictDup 2 4 6 8)
theorem t153209_ok : checkTreeNode 11 72 12 [1,3,11,2,8,9,6,7,0,5] [] [] t153209 = true := by
  decide +kernel
def t153208 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t153208_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,6,7,0,5] [11] [] t153208 = true := by
  decide +kernel
def t153207 : CertTree := (.conflictDup 3 6 6 8)
theorem t153207_ok : checkTreeNode 11 72 12 [1,3,0,2,8,7,6,11,9,5] [] [] t153207 = true := by
  decide +kernel
def t153206 : CertTree := (.conflictDup 1 3 8 10)
theorem t153206_ok : checkTreeNode 11 72 12 [1,3,11,2,8,7,6,0,9,5] [] [] t153206 = true := by
  decide +kernel
def t153205 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t153205_ok : checkTreeNode 11 72 12 [1,3,0,2,8,7,6,0,9,5] [11] [] t153205 = true := by
  decide +kernel
def t153204 : CertTree := (.conflictDup 4 6 7 9)
theorem t153204_ok : checkTreeNode 11 72 12 [1,3,0,2,7,11,6,10,8,5] [] [] t153204 = true := by
  decide +kernel
def t153203 : CertTree := (.conflictDup 2 4 8 10)
theorem t153203_ok : checkTreeNode 11 72 12 [1,3,11,2,7,0,6,10,8,5] [] [] t153203 = true := by
  decide +kernel
def t153202 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t153202_ok : checkTreeNode 11 72 12 [1,3,0,2,7,0,6,10,8,5] [11] [] t153202 = true := by
  decide +kernel
def t153201 : CertTree := (.conflictDup 3 6 7 9)
theorem t153201_ok : checkTreeNode 11 72 12 [1,3,0,2,7,10,6,11,8,5] [] [] t153201 = true := by
  decide +kernel
def t153200 : CertTree := (.conflictDup 2 4 8 10)
theorem t153200_ok : checkTreeNode 11 72 12 [1,3,11,2,7,10,6,0,8,5] [] [] t153200 = true := by
  decide +kernel
def t153199 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2),(2,p 0x4210)] [])
theorem t153199_ok : checkTreeNode 11 72 12 [1,3,0,2,7,10,6,0,8,5] [11] [] t153199 = true := by
  decide +kernel
def t153198 : CertTree := (.conflictDup 4 6 7 9)
theorem t153198_ok : checkTreeNode 11 72 12 [1,3,0,2,7,11,6,8,10,5] [] [] t153198 = true := by
  decide +kernel
def t153197 : CertTree := (.conflictDup 0 3 8 10)
theorem t153197_ok : checkTreeNode 11 72 12 [1,3,11,2,7,0,6,8,10,5] [] [] t153197 = true := by
  decide +kernel
def t153196 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153196_ok : checkTreeNode 11 72 12 [1,3,0,2,7,0,6,8,10,5] [11] [] t153196 = true := by
  decide +kernel
def t153195 : CertTree := (.conflictDup 5 7 8 10)
theorem t153195_ok : checkTreeNode 11 72 12 [1,3,0,2,7,10,6,8,11,5] [] [] t153195 = true := by
  decide +kernel
def t153194 : CertTree := (.conflictDup 1 3 6 8)
theorem t153194_ok : checkTreeNode 11 72 12 [1,3,11,2,7,10,6,8,0,5] [] [] t153194 = true := by
  decide +kernel
def t153193 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t153193_ok : checkTreeNode 11 72 12 [1,3,0,2,7,10,6,8,0,5] [11] [] t153193 = true := by
  decide +kernel
def t153192 : CertTree := (.conflictDup 6 8 8 10)
theorem t153192_ok : checkTreeNode 11 72 12 [1,3,0,2,7,8,6,10,11,5] [] [] t153192 = true := by
  decide +kernel
def t153191 : CertTree := (.conflictDup 1 4 6 8)
theorem t153191_ok : checkTreeNode 11 72 12 [1,3,11,2,7,8,6,10,0,5] [] [] t153191 = true := by
  decide +kernel
def t153190 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t153190_ok : checkTreeNode 11 72 12 [1,3,0,2,7,8,6,10,0,5] [11] [] t153190 = true := by
  decide +kernel
def t115354 : CertTree := (.conflictDup 3 5 8 10)
theorem t115354_ok : checkTreeNode 11 72 11 [1,3,0,2,10,9,8,6,7,5] [] [] t115354 = true := by
  decide +kernel
def t115353 : CertTree := (.conflictDup 2 4 8 10)
theorem t115353_ok : checkTreeNode 11 72 11 [1,3,10,2,0,9,8,6,7,5] [] [] t115353 = true := by
  decide +kernel
def t115352 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115352_ok : checkTreeNode 11 72 11 [1,3,0,2,0,9,8,6,7,5] [10] [] t115352 = true := by
  decide +kernel
def t115351 : CertTree := (.conflictDup 5 7 7 10)
theorem t115351_ok : checkTreeNode 11 72 11 [1,3,0,2,9,10,8,6,7,5] [] [] t115351 = true := by
  decide +kernel
def t115350 : CertTree := (.conflictDup 2 4 8 10)
theorem t115350_ok : checkTreeNode 11 72 11 [1,3,10,2,9,0,8,6,7,5] [] [] t115350 = true := by
  decide +kernel
def t115349 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t115349_ok : checkTreeNode 11 72 11 [1,3,0,2,9,0,8,6,7,5] [10] [] t115349 = true := by
  decide +kernel
def t115348 : CertTree := (.conflictDup 3 5 8 10)
theorem t115348_ok : checkTreeNode 11 72 11 [1,3,0,2,10,8,9,6,7,5] [] [] t115348 = true := by
  decide +kernel
def t115347 : CertTree := (.conflictDup 2 4 8 10)
theorem t115347_ok : checkTreeNode 11 72 11 [1,3,10,2,0,8,9,6,7,5] [] [] t115347 = true := by
  decide +kernel
def t115346 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115346_ok : checkTreeNode 11 72 11 [1,3,0,2,0,8,9,6,7,5] [10] [] t115346 = true := by
  decide +kernel
def t115345 : CertTree := (.conflictDup 5 7 7 10)
theorem t115345_ok : checkTreeNode 11 72 11 [1,3,0,2,9,8,10,6,7,5] [] [] t115345 = true := by
  decide +kernel
def t115344 : CertTree := (.conflictDup 2 4 8 10)
theorem t115344_ok : checkTreeNode 11 72 11 [1,3,10,2,9,8,0,6,7,5] [] [] t115344 = true := by
  decide +kernel
def t115343 : CertTree := (.dual 10002 [(1667,p 0x2641cc24418820c2),(1666,p 0x39ce)] [])
theorem t115343_ok : checkTreeNode 11 72 11 [1,3,0,2,9,8,0,6,7,5] [10] [] t115343 = true := by
  decide +kernel
def t115342 : CertTree := (.branch false t153241 [(2,t153242),(5,t153243)])
theorem t115342_ok : checkTreeNode 11 72 11 [1,3,0,2,8,0,9,6,7,5] [] [] t115342 = true := by
  dsimp only [t115342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153241_ok,t153242_ok,t153243_ok]
  decide +kernel
def t115341 : CertTree := (.branch false t153238 [(2,t153239),(6,t153240)])
theorem t115341_ok : checkTreeNode 11 72 11 [1,3,0,2,8,9,0,6,7,5] [] [] t115341 = true := by
  dsimp only [t115341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153238_ok,t153239_ok,t153240_ok]
  decide +kernel
def t115340 : CertTree := (.conflictDup 5 7 8 10)
theorem t115340_ok : checkTreeNode 11 72 11 [1,3,0,2,9,8,7,6,10,5] [] [] t115340 = true := by
  decide +kernel
def t115339 : CertTree := (.conflictDup 1 3 6 8)
theorem t115339_ok : checkTreeNode 11 72 11 [1,3,10,2,9,8,7,6,0,5] [] [] t115339 = true := by
  decide +kernel
def t115338 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t115338_ok : checkTreeNode 11 72 11 [1,3,0,2,9,8,7,6,0,5] [10] [] t115338 = true := by
  decide +kernel
def t115337 : CertTree := (.branch false t153235 [(2,t153236),(5,t153237)])
theorem t115337_ok : checkTreeNode 11 72 11 [1,3,0,2,8,0,7,6,9,5] [] [] t115337 = true := by
  dsimp only [t115337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153235_ok,t153236_ok,t153237_ok]
  decide +kernel
def t115336 : CertTree := (.branch false t153232 [(2,t153233),(8,t153234)])
theorem t115336_ok : checkTreeNode 11 72 11 [1,3,0,2,8,9,7,6,0,5] [] [] t115336 = true := by
  dsimp only [t115336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153232_ok,t153233_ok,t153234_ok]
  decide +kernel
def t115335 : CertTree := (.conflictDup 3 6 7 10)
theorem t115335_ok : checkTreeNode 11 72 11 [1,3,0,2,10,7,9,6,8,5] [] [] t115335 = true := by
  decide +kernel
def t115334 : CertTree := (.conflictDup 1 3 8 10)
theorem t115334_ok : checkTreeNode 11 72 11 [1,3,10,2,0,7,9,6,8,5] [] [] t115334 = true := by
  decide +kernel
def t115333 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115333_ok : checkTreeNode 11 72 11 [1,3,0,2,0,7,9,6,8,5] [10] [] t115333 = true := by
  decide +kernel
def t115332 : CertTree := (.conflictDup 4 6 6 8)
theorem t115332_ok : checkTreeNode 11 72 11 [1,3,0,2,9,7,10,6,8,5] [] [] t115332 = true := by
  decide +kernel
def t115331 : CertTree := (.conflictDup 1 3 8 10)
theorem t115331_ok : checkTreeNode 11 72 11 [1,3,10,2,9,7,0,6,8,5] [] [] t115331 = true := by
  decide +kernel
def t115330 : CertTree := (.dual 10002 [(1667,p 0x2641cc24418820c2),(1666,p 0x39ce)] [])
theorem t115330_ok : checkTreeNode 11 72 11 [1,3,0,2,9,7,0,6,8,5] [10] [] t115330 = true := by
  decide +kernel
def t115329 : CertTree := (.conflictDup 5 7 8 10)
theorem t115329_ok : checkTreeNode 11 72 11 [1,3,0,2,9,7,8,6,10,5] [] [] t115329 = true := by
  decide +kernel
def t115328 : CertTree := (.conflictDup 0 3 6 8)
theorem t115328_ok : checkTreeNode 11 72 11 [1,3,10,2,9,7,8,6,0,5] [] [] t115328 = true := by
  decide +kernel
def t115327 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t115327_ok : checkTreeNode 11 72 11 [1,3,0,2,9,7,8,6,0,5] [10] [] t115327 = true := by
  decide +kernel
def t115326 : CertTree := (.branch false t153229 [(2,t153230),(5,t153231)])
theorem t115326_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,10,6,8,5] [] [] t115326 = true := by
  dsimp only [t115326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153229_ok,t153230_ok,t153231_ok]
  decide +kernel
def t115325 : CertTree := (.conflictDup 3 6 7 10)
theorem t115325_ok : checkTreeNode 11 72 11 [1,3,0,2,7,10,0,6,8,5] [] [] t115325 = true := by
  decide +kernel
def t115324 : CertTree := (.conflictDup 1 3 8 10)
theorem t115324_ok : checkTreeNode 11 72 11 [1,3,10,2,7,0,0,6,8,5] [] [] t115324 = true := by
  decide +kernel
def t115323 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t115323_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,0,6,8,5] [10] [] t115323 = true := by
  decide +kernel
def t115322 : CertTree := (.branch false t153226 [(2,t153227),(5,t153228)])
theorem t115322_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,8,6,10,5] [] [] t115322 = true := by
  dsimp only [t115322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153226_ok,t153227_ok,t153228_ok]
  decide +kernel
def t115321 : CertTree := (.branch false t153223 [(2,t153224),(8,t153225)])
theorem t115321_ok : checkTreeNode 11 72 11 [1,3,0,2,7,10,8,6,0,5] [] [] t115321 = true := by
  dsimp only [t115321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153223_ok,t153224_ok,t153225_ok]
  decide +kernel
def t115320 : CertTree := (.conflictDup 0 3 6 8)
theorem t115320_ok : checkTreeNode 11 72 11 [1,3,10,2,7,0,8,6,0,5] [] [] t115320 = true := by
  decide +kernel
def t115319 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t115319_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,8,6,0,5] [10] [] t115319 = true := by
  decide +kernel
def t115318 : CertTree := (.conflictDup 4 6 8 10)
theorem t115318_ok : checkTreeNode 11 72 11 [1,3,0,2,7,8,0,6,10,5] [] [] t115318 = true := by
  decide +kernel
def t115317 : CertTree := (.branch false t153220 [(2,t153221),(8,t153222)])
theorem t115317_ok : checkTreeNode 11 72 11 [1,3,0,2,7,8,10,6,0,5] [] [] t115317 = true := by
  dsimp only [t115317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153220_ok,t153221_ok,t153222_ok]
  decide +kernel
def t115316 : CertTree := (.conflictDup 1 4 4 6)
theorem t115316_ok : checkTreeNode 11 72 11 [1,3,10,2,7,8,0,6,0,5] [] [] t115316 = true := by
  decide +kernel
def t115315 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t115315_ok : checkTreeNode 11 72 11 [1,3,0,2,7,8,0,6,0,5] [10] [] t115315 = true := by
  decide +kernel
def t115314 : CertTree := (.conflictDup 3 6 6 9)
theorem t115314_ok : checkTreeNode 11 72 11 [1,3,0,2,9,10,6,8,7,5] [] [] t115314 = true := by
  decide +kernel
def t115313 : CertTree := (.conflictDup 2 4 8 10)
theorem t115313_ok : checkTreeNode 11 72 11 [1,3,10,2,9,0,6,8,7,5] [] [] t115313 = true := by
  decide +kernel
def t115312 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t115312_ok : checkTreeNode 11 72 11 [1,3,0,2,9,0,6,8,7,5] [10] [] t115312 = true := by
  decide +kernel
def t115311 : CertTree := (.conflictDup 3 5 8 10)
theorem t115311_ok : checkTreeNode 11 72 11 [1,3,0,2,10,8,6,9,7,5] [] [] t115311 = true := by
  decide +kernel
def t115310 : CertTree := (.conflictDup 2 4 8 10)
theorem t115310_ok : checkTreeNode 11 72 11 [1,3,10,2,0,8,6,9,7,5] [] [] t115310 = true := by
  decide +kernel
def t115309 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(1666,p 0x294a)] [])
theorem t115309_ok : checkTreeNode 11 72 11 [1,3,0,2,0,8,6,9,7,5] [10] [] t115309 = true := by
  decide +kernel
def t115308 : CertTree := (.conflictDup 4 6 7 9)
theorem t115308_ok : checkTreeNode 11 72 11 [1,3,0,2,9,8,6,10,7,5] [] [] t115308 = true := by
  decide +kernel
def t115307 : CertTree := (.conflictDup 2 4 8 10)
theorem t115307_ok : checkTreeNode 11 72 11 [1,3,10,2,9,8,6,0,7,5] [] [] t115307 = true := by
  decide +kernel
def t115306 : CertTree := (.dual 9 [(1,p 0x54941c420c2c518828c2)] [])
theorem t115306_ok : checkTreeNode 11 72 11 [1,3,0,2,9,8,6,0,7,5] [10] [] t115306 = true := by
  decide +kernel
def t115305 : CertTree := (.branch false t153217 [(2,t153218),(5,t153219)])
theorem t115305_ok : checkTreeNode 11 72 11 [1,3,0,2,8,0,6,9,7,5] [] [] t115305 = true := by
  dsimp only [t115305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153217_ok,t153218_ok,t153219_ok]
  decide +kernel
def t115304 : CertTree := (.branch false t153214 [(2,t153215),(7,t153216)])
theorem t115304_ok : checkTreeNode 11 72 11 [1,3,0,2,8,9,6,0,7,5] [] [] t115304 = true := by
  dsimp only [t115304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153214_ok,t153215_ok,t153216_ok]
  decide +kernel
def t115303 : CertTree := (.conflictDup 4 6 7 9)
theorem t115303_ok : checkTreeNode 11 72 11 [1,3,0,2,9,8,6,7,10,5] [] [] t115303 = true := by
  decide +kernel
def t115302 : CertTree := (.conflictDup 1 3 6 8)
theorem t115302_ok : checkTreeNode 11 72 11 [1,3,10,2,9,8,6,7,0,5] [] [] t115302 = true := by
  decide +kernel
def t115301 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t115301_ok : checkTreeNode 11 72 11 [1,3,0,2,9,8,6,7,0,5] [10] [] t115301 = true := by
  decide +kernel
def t115300 : CertTree := (.branch false t153211 [(2,t153212),(5,t153213)])
theorem t115300_ok : checkTreeNode 11 72 11 [1,3,0,2,8,0,6,7,9,5] [] [] t115300 = true := by
  dsimp only [t115300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153211_ok,t153212_ok,t153213_ok]
  decide +kernel
def t115299 : CertTree := (.branch false t153208 [(2,t153209),(8,t153210)])
theorem t115299_ok : checkTreeNode 11 72 11 [1,3,0,2,8,9,6,7,0,5] [] [] t115299 = true := by
  dsimp only [t115299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153208_ok,t153209_ok,t153210_ok]
  decide +kernel
def t115298 : CertTree := (.conflictDup 3 6 7 9)
theorem t115298_ok : checkTreeNode 11 72 11 [1,3,0,2,9,7,6,8,10,5] [] [] t115298 = true := by
  decide +kernel
def t115297 : CertTree := (.conflictDup 0 3 6 8)
theorem t115297_ok : checkTreeNode 11 72 11 [1,3,10,2,9,7,6,8,0,5] [] [] t115297 = true := by
  decide +kernel
def t115296 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t115296_ok : checkTreeNode 11 72 11 [1,3,0,2,9,7,6,8,0,5] [10] [] t115296 = true := by
  decide +kernel
def t115295 : CertTree := (.branch false t153205 [(2,t153206),(7,t153207)])
theorem t115295_ok : checkTreeNode 11 72 11 [1,3,0,2,8,7,6,0,9,5] [] [] t115295 = true := by
  dsimp only [t115295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153205_ok,t153206_ok,t153207_ok]
  decide +kernel
def t115294 : CertTree := (.branch false t153202 [(2,t153203),(5,t153204)])
theorem t115294_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,6,10,8,5] [] [] t115294 = true := by
  dsimp only [t115294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153202_ok,t153203_ok,t153204_ok]
  decide +kernel
def t115293 : CertTree := (.branch false t153199 [(2,t153200),(7,t153201)])
theorem t115293_ok : checkTreeNode 11 72 11 [1,3,0,2,7,10,6,0,8,5] [] [] t115293 = true := by
  dsimp only [t115293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153199_ok,t153200_ok,t153201_ok]
  decide +kernel
def t115292 : CertTree := (.conflictDup 1 3 8 10)
theorem t115292_ok : checkTreeNode 11 72 11 [1,3,10,2,7,0,6,0,8,5] [] [] t115292 = true := by
  decide +kernel
def t115291 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t115291_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,6,0,8,5] [10] [] t115291 = true := by
  decide +kernel
def t115290 : CertTree := (.branch false t153196 [(2,t153197),(5,t153198)])
theorem t115290_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,6,8,10,5] [] [] t115290 = true := by
  dsimp only [t115290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153196_ok,t153197_ok,t153198_ok]
  decide +kernel
def t115289 : CertTree := (.branch false t153193 [(2,t153194),(8,t153195)])
theorem t115289_ok : checkTreeNode 11 72 11 [1,3,0,2,7,10,6,8,0,5] [] [] t115289 = true := by
  dsimp only [t115289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153193_ok,t153194_ok,t153195_ok]
  decide +kernel
def t115288 : CertTree := (.conflictDup 0 3 6 8)
theorem t115288_ok : checkTreeNode 11 72 11 [1,3,10,2,7,0,6,8,0,5] [] [] t115288 = true := by
  decide +kernel
def t115287 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t115287_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,6,8,0,5] [10] [] t115287 = true := by
  decide +kernel
def t115286 : CertTree := (.conflictDup 4 6 8 10)
theorem t115286_ok : checkTreeNode 11 72 11 [1,3,0,2,7,8,6,0,10,5] [] [] t115286 = true := by
  decide +kernel
def t115285 : CertTree := (.branch false t153190 [(2,t153191),(8,t153192)])
theorem t115285_ok : checkTreeNode 11 72 11 [1,3,0,2,7,8,6,10,0,5] [] [] t115285 = true := by
  dsimp only [t115285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153190_ok,t153191_ok,t153192_ok]
  decide +kernel
def t115284 : CertTree := (.conflictDup 0 3 5 7)
theorem t115284_ok : checkTreeNode 11 72 11 [1,3,10,2,7,8,6,0,0,5] [] [] t115284 = true := by
  decide +kernel
def t115283 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t115283_ok : checkTreeNode 11 72 11 [1,3,0,2,7,8,6,0,0,5] [10] [] t115283 = true := by
  decide +kernel
def t76761 : CertTree := (.branch false t115352 [(2,t115353),(4,t115354)])
theorem t76761_ok : checkTreeNode 11 72 10 [1,3,0,2,0,9,8,6,7,5] [] [] t76761 = true := by
  dsimp only [t76761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115352_ok,t115353_ok,t115354_ok]
  decide +kernel
def t76760 : CertTree := (.branch false t115349 [(2,t115350),(5,t115351)])
theorem t76760_ok : checkTreeNode 11 72 10 [1,3,0,2,9,0,8,6,7,5] [] [] t76760 = true := by
  dsimp only [t76760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115349_ok,t115350_ok,t115351_ok]
  decide +kernel
def t76759 : CertTree := (.conflictDup 1 3 8 10)
theorem t76759_ok : checkTreeNode 11 72 10 [1,3,9,2,0,0,8,6,7,5] [] [] t76759 = true := by
  decide +kernel
def t76758 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t76758_ok : checkTreeNode 11 72 10 [1,3,0,2,0,0,8,6,7,5] [9] [] t76758 = true := by
  decide +kernel
def t76757 : CertTree := (.branch false t115346 [(2,t115347),(4,t115348)])
theorem t76757_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,9,6,7,5] [] [] t76757 = true := by
  dsimp only [t76757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115346_ok,t115347_ok,t115348_ok]
  decide +kernel
def t76756 : CertTree := (.branch false t115343 [(2,t115344),(6,t115345)])
theorem t76756_ok : checkTreeNode 11 72 10 [1,3,0,2,9,8,0,6,7,5] [] [] t76756 = true := by
  dsimp only [t76756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115343_ok,t115344_ok,t115345_ok]
  decide +kernel
def t76755 : CertTree := (.conflictDup 1 3 8 10)
theorem t76755_ok : checkTreeNode 11 72 10 [1,3,9,2,0,8,0,6,7,5] [] [] t76755 = true := by
  decide +kernel
def t76754 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t76754_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,0,6,7,5] [9] [] t76754 = true := by
  decide +kernel
def t76753 : CertTree := (.advance 3 5 t115342)
theorem t76753_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,9,6,7,5] [] [] t76753 = true := by
  dsimp only [t76753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115342_ok]
  decide +kernel
def t76752 : CertTree := (.advance 3 5 t115341)
theorem t76752_ok : checkTreeNode 11 72 10 [1,3,0,2,8,9,0,6,7,5] [] [] t76752 = true := by
  dsimp only [t76752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115341_ok]
  decide +kernel
def t76751 : CertTree := (.conflictDup 1 3 8 10)
theorem t76751_ok : checkTreeNode 11 72 10 [1,3,9,2,8,0,0,6,7,5] [] [] t76751 = true := by
  decide +kernel
def t76750 : CertTree := (.dual 16 [(1,p 0x1544731431882c518828c2),(1,p 0x113c631431882c418820c2),(6,p 0x1e318c)] [])
theorem t76750_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,0,6,7,5] [9] [] t76750 = true := by
  decide +kernel
def t76749 : CertTree := (.conflictDup 5 7 7 9)
theorem t76749_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,7,6,9,5] [] [] t76749 = true := by
  decide +kernel
def t76748 : CertTree := (.branch false t115338 [(2,t115339),(8,t115340)])
theorem t76748_ok : checkTreeNode 11 72 10 [1,3,0,2,9,8,7,6,0,5] [] [] t76748 = true := by
  dsimp only [t76748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115338_ok,t115339_ok,t115340_ok]
  decide +kernel
def t76747 : CertTree := (.conflictDup 0 3 6 8)
theorem t76747_ok : checkTreeNode 11 72 10 [1,3,9,2,0,8,7,6,0,5] [] [] t76747 = true := by
  decide +kernel
def t76746 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t76746_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,7,6,0,5] [9] [] t76746 = true := by
  decide +kernel
def t76745 : CertTree := (.advance 3 5 t115337)
theorem t76745_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,7,6,9,5] [] [] t76745 = true := by
  dsimp only [t76745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115337_ok]
  decide +kernel
def t76744 : CertTree := (.advance 3 5 t115336)
theorem t76744_ok : checkTreeNode 11 72 10 [1,3,0,2,8,9,7,6,0,5] [] [] t76744 = true := by
  dsimp only [t76744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115336_ok]
  decide +kernel
def t76743 : CertTree := (.conflictDup 0 3 6 8)
theorem t76743_ok : checkTreeNode 11 72 10 [1,3,9,2,8,0,7,6,0,5] [] [] t76743 = true := by
  decide +kernel
def t76742 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t76742_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,7,6,0,5] [9] [] t76742 = true := by
  decide +kernel
def t76741 : CertTree := (.branch false t115333 [(2,t115334),(4,t115335)])
theorem t76741_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,9,6,8,5] [] [] t76741 = true := by
  dsimp only [t76741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115333_ok,t115334_ok,t115335_ok]
  decide +kernel
def t76740 : CertTree := (.branch false t115330 [(2,t115331),(6,t115332)])
theorem t76740_ok : checkTreeNode 11 72 10 [1,3,0,2,9,7,0,6,8,5] [] [] t76740 = true := by
  dsimp only [t76740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115330_ok,t115331_ok,t115332_ok]
  decide +kernel
def t76739 : CertTree := (.conflictDup 0 3 8 10)
theorem t76739_ok : checkTreeNode 11 72 10 [1,3,9,2,0,7,0,6,8,5] [] [] t76739 = true := by
  decide +kernel
def t76738 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t76738_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,0,6,8,5] [9] [] t76738 = true := by
  decide +kernel
def t76737 : CertTree := (.conflictDup 6 8 8 10)
theorem t76737_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,8,6,9,5] [] [] t76737 = true := by
  decide +kernel
def t76736 : CertTree := (.branch false t115327 [(2,t115328),(8,t115329)])
theorem t76736_ok : checkTreeNode 11 72 10 [1,3,0,2,9,7,8,6,0,5] [] [] t76736 = true := by
  dsimp only [t76736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115327_ok,t115328_ok,t115329_ok]
  decide +kernel
def t76735 : CertTree := (.conflictDup 1 4 6 8)
theorem t76735_ok : checkTreeNode 11 72 10 [1,3,9,2,0,7,8,6,0,5] [] [] t76735 = true := by
  decide +kernel
def t76734 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t76734_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,8,6,0,5] [9] [] t76734 = true := by
  decide +kernel
def t76733 : CertTree := (.conflictDup 4 6 7 9)
theorem t76733_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,0,6,9,5] [] [] t76733 = true := by
  decide +kernel
def t76732 : CertTree := (.conflictDup 4 6 6 8)
theorem t76732_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,9,6,0,5] [] [] t76732 = true := by
  decide +kernel
def t76731 : CertTree := (.conflictDup 0 4 4 6)
theorem t76731_ok : checkTreeNode 11 72 10 [1,3,9,2,8,7,0,6,0,5] [] [] t76731 = true := by
  decide +kernel
def t76730 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t76730_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,0,6,0,5] [9] [] t76730 = true := by
  decide +kernel
def t76729 : CertTree := (.branch false t115323 [(2,t115324),(5,t115325),(6,t115326)])
theorem t76729_ok : checkTreeNode 11 72 10 [1,3,0,2,7,0,0,6,8,5] [] [] t76729 = true := by
  dsimp only [t76729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115323_ok,t115324_ok,t115325_ok,t115326_ok]
  decide +kernel
def t76728 : CertTree := (.branch false t115319 [(2,t115320),(5,t115321),(8,t115322)])
theorem t76728_ok : checkTreeNode 11 72 10 [1,3,0,2,7,0,8,6,0,5] [] [] t76728 = true := by
  dsimp only [t76728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115319_ok,t115320_ok,t115321_ok,t115322_ok]
  decide +kernel
def t76727 : CertTree := (.branch false t115315 [(2,t115316),(6,t115317),(8,t115318)])
theorem t76727_ok : checkTreeNode 11 72 10 [1,3,0,2,7,8,0,6,0,5] [] [] t76727 = true := by
  dsimp only [t76727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115315_ok,t115316_ok,t115317_ok,t115318_ok]
  decide +kernel
def t76726 : CertTree := (.conflictDup 5 7 7 9)
theorem t76726_ok : checkTreeNode 11 72 10 [1,3,0,2,0,9,6,8,7,5] [] [] t76726 = true := by
  decide +kernel
def t76725 : CertTree := (.branch false t115312 [(2,t115313),(5,t115314)])
theorem t76725_ok : checkTreeNode 11 72 10 [1,3,0,2,9,0,6,8,7,5] [] [] t76725 = true := by
  dsimp only [t76725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115312_ok,t115313_ok,t115314_ok]
  decide +kernel
def t76724 : CertTree := (.conflictDup 1 3 8 10)
theorem t76724_ok : checkTreeNode 11 72 10 [1,3,9,2,0,0,6,8,7,5] [] [] t76724 = true := by
  decide +kernel
def t76723 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t76723_ok : checkTreeNode 11 72 10 [1,3,0,2,0,0,6,8,7,5] [9] [] t76723 = true := by
  decide +kernel
def t76722 : CertTree := (.branch false t115309 [(2,t115310),(4,t115311)])
theorem t76722_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,6,9,7,5] [] [] t76722 = true := by
  dsimp only [t76722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115309_ok,t115310_ok,t115311_ok]
  decide +kernel
def t76721 : CertTree := (.branch false t115306 [(2,t115307),(7,t115308)])
theorem t76721_ok : checkTreeNode 11 72 10 [1,3,0,2,9,8,6,0,7,5] [] [] t76721 = true := by
  dsimp only [t76721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115306_ok,t115307_ok,t115308_ok]
  decide +kernel
def t76720 : CertTree := (.conflictDup 1 3 8 10)
theorem t76720_ok : checkTreeNode 11 72 10 [1,3,9,2,0,8,6,0,7,5] [] [] t76720 = true := by
  decide +kernel
def t76719 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t76719_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,6,0,7,5] [9] [] t76719 = true := by
  decide +kernel
def t76718 : CertTree := (.advance 3 5 t115305)
theorem t76718_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,6,9,7,5] [] [] t76718 = true := by
  dsimp only [t76718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115305_ok]
  decide +kernel
def t76717 : CertTree := (.advance 3 5 t115304)
theorem t76717_ok : checkTreeNode 11 72 10 [1,3,0,2,8,9,6,0,7,5] [] [] t76717 = true := by
  dsimp only [t76717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115304_ok]
  decide +kernel
def t76716 : CertTree := (.conflictDup 1 3 8 10)
theorem t76716_ok : checkTreeNode 11 72 10 [1,3,9,2,8,0,6,0,7,5] [] [] t76716 = true := by
  decide +kernel
def t76715 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t76715_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,6,0,7,5] [9] [] t76715 = true := by
  decide +kernel
def t76714 : CertTree := (.conflictDup 5 7 8 10)
theorem t76714_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,6,7,9,5] [] [] t76714 = true := by
  decide +kernel
def t76713 : CertTree := (.branch false t115301 [(2,t115302),(8,t115303)])
theorem t76713_ok : checkTreeNode 11 72 10 [1,3,0,2,9,8,6,7,0,5] [] [] t76713 = true := by
  dsimp only [t76713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115301_ok,t115302_ok,t115303_ok]
  decide +kernel
def t76712 : CertTree := (.conflictDup 0 3 6 8)
theorem t76712_ok : checkTreeNode 11 72 10 [1,3,9,2,0,8,6,7,0,5] [] [] t76712 = true := by
  decide +kernel
def t76711 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t76711_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,6,7,0,5] [9] [] t76711 = true := by
  decide +kernel
def t76710 : CertTree := (.advance 3 5 t115300)
theorem t76710_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,6,7,9,5] [] [] t76710 = true := by
  dsimp only [t76710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115300_ok]
  decide +kernel
def t76709 : CertTree := (.advance 3 5 t115299)
theorem t76709_ok : checkTreeNode 11 72 10 [1,3,0,2,8,9,6,7,0,5] [] [] t76709 = true := by
  dsimp only [t76709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115299_ok]
  decide +kernel
def t76708 : CertTree := (.conflictDup 0 3 6 8)
theorem t76708_ok : checkTreeNode 11 72 10 [1,3,9,2,8,0,6,7,0,5] [] [] t76708 = true := by
  decide +kernel
def t76707 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t76707_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,6,7,0,5] [9] [] t76707 = true := by
  decide +kernel
def t76706 : CertTree := (.conflictDup 6 8 8 10)
theorem t76706_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,6,8,9,5] [] [] t76706 = true := by
  decide +kernel
def t76705 : CertTree := (.branch false t115296 [(2,t115297),(8,t115298)])
theorem t76705_ok : checkTreeNode 11 72 10 [1,3,0,2,9,7,6,8,0,5] [] [] t76705 = true := by
  dsimp only [t76705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115296_ok,t115297_ok,t115298_ok]
  decide +kernel
def t76704 : CertTree := (.conflictDup 1 4 6 8)
theorem t76704_ok : checkTreeNode 11 72 10 [1,3,9,2,0,7,6,8,0,5] [] [] t76704 = true := by
  decide +kernel
def t76703 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t76703_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,6,8,0,5] [9] [] t76703 = true := by
  decide +kernel
def t76702 : CertTree := (.advance 3 5 t115295)
theorem t76702_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,6,0,9,5] [] [] t76702 = true := by
  dsimp only [t76702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115295_ok]
  decide +kernel
def t76701 : CertTree := (.conflictDup 4 6 6 8)
theorem t76701_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,6,9,0,5] [] [] t76701 = true := by
  decide +kernel
def t76700 : CertTree := (.conflictDup 0 3 5 7)
theorem t76700_ok : checkTreeNode 11 72 10 [1,3,9,2,8,7,6,0,0,5] [] [] t76700 = true := by
  decide +kernel
def t76699 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t76699_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,6,0,0,5] [9] [] t76699 = true := by
  decide +kernel
def t76698 : CertTree := (.branch false t115291 [(2,t115292),(5,t115293),(7,t115294)])
theorem t76698_ok : checkTreeNode 11 72 10 [1,3,0,2,7,0,6,0,8,5] [] [] t76698 = true := by
  dsimp only [t76698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115291_ok,t115292_ok,t115293_ok,t115294_ok]
  decide +kernel
def t76697 : CertTree := (.branch false t115287 [(2,t115288),(5,t115289),(8,t115290)])
theorem t76697_ok : checkTreeNode 11 72 10 [1,3,0,2,7,0,6,8,0,5] [] [] t76697 = true := by
  dsimp only [t76697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115287_ok,t115288_ok,t115289_ok,t115290_ok]
  decide +kernel
def t76696 : CertTree := (.branch false t115283 [(2,t115284),(7,t115285),(8,t115286)])
theorem t76696_ok : checkTreeNode 11 72 10 [1,3,0,2,7,8,6,0,0,5] [] [] t76696 = true := by
  dsimp only [t76696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115283_ok,t115284_ok,t115285_ok,t115286_ok]
  decide +kernel
def t43671 : CertTree := (.branch false t76758 [(2,t76759),(4,t76760),(5,t76761)])
theorem t43671_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,8,6,7,5] [] [] t43671 = true := by
  dsimp only [t43671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76758_ok,t76759_ok,t76760_ok,t76761_ok]
  decide +kernel
def t43670 : CertTree := (.branch false t76754 [(2,t76755),(4,t76756),(6,t76757)])
theorem t43670_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,0,6,7,5] [] [] t43670 = true := by
  dsimp only [t43670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76754_ok,t76755_ok,t76756_ok,t76757_ok]
  decide +kernel
def t43669 : CertTree := (.branch false t76750 [(2,t76751),(5,t76752),(6,t76753)])
theorem t43669_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,0,6,7,5] [] [] t43669 = true := by
  dsimp only [t43669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76750_ok,t76751_ok,t76752_ok,t76753_ok]
  decide +kernel
def t43668 : CertTree := (.conflictDup 0 3 8 10)
theorem t43668_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,0,6,7,5] [] [] t43668 = true := by
  decide +kernel
def t43667 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t43667_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,0,6,7,5] [8] [] t43667 = true := by
  decide +kernel
def t43666 : CertTree := (.conflictDup 6 8 8 10)
theorem t43666_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,7,6,8,5] [] [] t43666 = true := by
  decide +kernel
def t43665 : CertTree := (.branch false t76746 [(2,t76747),(4,t76748),(8,t76749)])
theorem t43665_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,7,6,0,5] [] [] t43665 = true := by
  dsimp only [t43665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76746_ok,t76747_ok,t76748_ok,t76749_ok]
  decide +kernel
def t43664 : CertTree := (.branch false t76742 [(2,t76743),(5,t76744),(8,t76745)])
theorem t43664_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,7,6,0,5] [] [] t43664 = true := by
  dsimp only [t43664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76742_ok,t76743_ok,t76744_ok,t76745_ok]
  decide +kernel
def t43663 : CertTree := (.conflictDup 1 4 6 8)
theorem t43663_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,7,6,0,5] [] [] t43663 = true := by
  decide +kernel
def t43662 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t43662_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,7,6,0,5] [8] [] t43662 = true := by
  decide +kernel
def t43661 : CertTree := (.branch false t76738 [(2,t76739),(4,t76740),(6,t76741)])
theorem t43661_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,0,6,8,5] [] [] t43661 = true := by
  dsimp only [t43661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76738_ok,t76739_ok,t76740_ok,t76741_ok]
  decide +kernel
def t43660 : CertTree := (.branch false t76734 [(2,t76735),(4,t76736),(8,t76737)])
theorem t43660_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,8,6,0,5] [] [] t43660 = true := by
  dsimp only [t43660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76734_ok,t76735_ok,t76736_ok,t76737_ok]
  decide +kernel
def t43659 : CertTree := (.branch false t76730 [(2,t76731),(6,t76732),(8,t76733)])
theorem t43659_ok : checkTreeNode 11 72 9 [1,3,0,2,8,7,0,6,0,5] [] [] t43659 = true := by
  dsimp only [t43659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76730_ok,t76731_ok,t76732_ok,t76733_ok]
  decide +kernel
def t43658 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t43658_ok : checkTreeNode 11 72 9 [1,3,8,2,0,7,0,6,0,5] [] [] t43658 = true := by
  decide +kernel
def t43657 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t43657_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,0,6,0,5] [8] [] t43657 = true := by
  decide +kernel
def t43656 : CertTree := (.advance 3 5 t76729)
theorem t43656_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,0,6,8,5] [] [] t43656 = true := by
  dsimp only [t43656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76729_ok]
  decide +kernel
def t43655 : CertTree := (.advance 3 5 t76728)
theorem t43655_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,8,6,0,5] [] [] t43655 = true := by
  dsimp only [t43655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76728_ok]
  decide +kernel
def t43654 : CertTree := (.advance 3 5 t76727)
theorem t43654_ok : checkTreeNode 11 72 9 [1,3,0,2,7,8,0,6,0,5] [] [] t43654 = true := by
  dsimp only [t43654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76727_ok]
  decide +kernel
def t43653 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t43653_ok : checkTreeNode 11 72 9 [1,3,8,2,7,0,0,6,0,5] [] [] t43653 = true := by
  decide +kernel
def t43652 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t43652_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,0,6,0,5] [8] [] t43652 = true := by
  decide +kernel
def t43651 : CertTree := (.branch false t76723 [(2,t76724),(4,t76725),(5,t76726)])
theorem t43651_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,6,8,7,5] [] [] t43651 = true := by
  dsimp only [t43651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76723_ok,t76724_ok,t76725_ok,t76726_ok]
  decide +kernel
def t43650 : CertTree := (.branch false t76719 [(2,t76720),(4,t76721),(7,t76722)])
theorem t43650_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,6,0,7,5] [] [] t43650 = true := by
  dsimp only [t43650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76719_ok,t76720_ok,t76721_ok,t76722_ok]
  decide +kernel
def t43649 : CertTree := (.branch false t76715 [(2,t76716),(5,t76717),(7,t76718)])
theorem t43649_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,6,0,7,5] [] [] t43649 = true := by
  dsimp only [t43649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76715_ok,t76716_ok,t76717_ok,t76718_ok]
  decide +kernel
def t43648 : CertTree := (.conflictDup 0 3 8 10)
theorem t43648_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,6,0,7,5] [] [] t43648 = true := by
  decide +kernel
def t43647 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t43647_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,6,0,7,5] [8] [] t43647 = true := by
  decide +kernel
def t43646 : CertTree := (.conflictDup 6 8 8 10)
theorem t43646_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,6,7,8,5] [] [] t43646 = true := by
  decide +kernel
def t43645 : CertTree := (.branch false t76711 [(2,t76712),(4,t76713),(8,t76714)])
theorem t43645_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,6,7,0,5] [] [] t43645 = true := by
  dsimp only [t43645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76711_ok,t76712_ok,t76713_ok,t76714_ok]
  decide +kernel
def t43644 : CertTree := (.branch false t76707 [(2,t76708),(5,t76709),(8,t76710)])
theorem t43644_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,6,7,0,5] [] [] t43644 = true := by
  dsimp only [t43644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76707_ok,t76708_ok,t76709_ok,t76710_ok]
  decide +kernel
def t43643 : CertTree := (.conflictDup 1 4 6 8)
theorem t43643_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,6,7,0,5] [] [] t43643 = true := by
  decide +kernel
def t43642 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t43642_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,6,7,0,5] [8] [] t43642 = true := by
  decide +kernel
def t43641 : CertTree := (.conflictDup 5 7 8 10)
theorem t43641_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,6,0,8,5] [] [] t43641 = true := by
  decide +kernel
def t43640 : CertTree := (.branch false t76703 [(2,t76704),(4,t76705),(8,t76706)])
theorem t43640_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,6,8,0,5] [] [] t43640 = true := by
  dsimp only [t43640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76703_ok,t76704_ok,t76705_ok,t76706_ok]
  decide +kernel
def t43639 : CertTree := (.branch false t76699 [(2,t76700),(7,t76701),(8,t76702)])
theorem t43639_ok : checkTreeNode 11 72 9 [1,3,0,2,8,7,6,0,0,5] [] [] t43639 = true := by
  dsimp only [t43639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76699_ok,t76700_ok,t76701_ok,t76702_ok]
  decide +kernel
def t43638 : CertTree := (.conflictDup 1 4 5 7)
theorem t43638_ok : checkTreeNode 11 72 9 [1,3,8,2,0,7,6,0,0,5] [] [] t43638 = true := by
  decide +kernel
def t43637 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t43637_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,6,0,0,5] [8] [] t43637 = true := by
  decide +kernel
def t43636 : CertTree := (.advance 3 5 t76698)
theorem t43636_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,6,0,8,5] [] [] t43636 = true := by
  dsimp only [t43636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76698_ok]
  decide +kernel
def t43635 : CertTree := (.advance 3 5 t76697)
theorem t43635_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,6,8,0,5] [] [] t43635 = true := by
  dsimp only [t43635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76697_ok]
  decide +kernel
def t43634 : CertTree := (.advance 3 5 t76696)
theorem t43634_ok : checkTreeNode 11 72 9 [1,3,0,2,7,8,6,0,0,5] [] [] t43634 = true := by
  dsimp only [t43634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76696_ok]
  decide +kernel
def t43633 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t43633_ok : checkTreeNode 11 72 9 [1,3,8,2,7,0,6,0,0,5] [] [] t43633 = true := by
  decide +kernel
def t43632 : CertTree := (.dual 9 [(1,p 0xaaa4a0e44731439882c518828c2),(2,p 0x4c8420318c)] [])
theorem t43632_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,6,0,0,5] [8] [] t43632 = true := by
  decide +kernel
def t21285 : CertTree := (.branch false t43667 [(2,t43668),(4,t43669),(5,t43670),(6,t43671)])
theorem t21285_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,0,6,7,5] [] [] t21285 = true := by
  dsimp only [t21285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43667_ok,t43668_ok,t43669_ok,t43670_ok,t43671_ok]
  decide +kernel
def t21284 : CertTree := (.branch false t43662 [(2,t43663),(4,t43664),(5,t43665),(8,t43666)])
theorem t21284_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,7,6,0,5] [] [] t21284 = true := by
  dsimp only [t21284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43662_ok,t43663_ok,t43664_ok,t43665_ok,t43666_ok]
  decide +kernel
def t21283 : CertTree := (.branch false t43657 [(2,t43658),(4,t43659),(6,t43660),(8,t43661)])
theorem t21283_ok : checkTreeNode 11 72 8 [1,3,0,2,0,7,0,6,0,5] [] [] t21283 = true := by
  dsimp only [t21283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43657_ok,t43658_ok,t43659_ok,t43660_ok,t43661_ok]
  decide +kernel
def t21282 : CertTree := (.branch false t43652 [(2,t43653),(5,t43654),(6,t43655),(8,t43656)])
theorem t21282_ok : checkTreeNode 11 72 8 [1,3,0,2,7,0,0,6,0,5] [] [] t21282 = true := by
  dsimp only [t21282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43652_ok,t43653_ok,t43654_ok,t43655_ok,t43656_ok]
  decide +kernel
def t21281 : CertTree := (.dual 10003 [(541,p 0xa94941144f18a40a51852882942),(1081,p 0x1529282289a2948),(270,p 0x1529282279a2948),(540,p 0x152528227962948),(271,p 0x1525281e7962948)] [])
theorem t21281_ok : checkTreeNode 11 72 8 [1,3,7,2,0,0,0,6,0,5] [] [] t21281 = true := by
  decide +kernel
def t21280 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t21280_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,0,6,0,5] [7] [] t21280 = true := by
  decide +kernel
def t21279 : CertTree := (.branch false t43647 [(2,t43648),(4,t43649),(5,t43650),(7,t43651)])
theorem t21279_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,6,0,7,5] [] [] t21279 = true := by
  dsimp only [t21279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43647_ok,t43648_ok,t43649_ok,t43650_ok,t43651_ok]
  decide +kernel
def t21278 : CertTree := (.branch false t43642 [(2,t43643),(4,t43644),(5,t43645),(8,t43646)])
theorem t21278_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,6,7,0,5] [] [] t21278 = true := by
  dsimp only [t21278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43642_ok,t43643_ok,t43644_ok,t43645_ok,t43646_ok]
  decide +kernel
def t21277 : CertTree := (.branch false t43637 [(2,t43638),(4,t43639),(7,t43640),(8,t43641)])
theorem t21277_ok : checkTreeNode 11 72 8 [1,3,0,2,0,7,6,0,0,5] [] [] t21277 = true := by
  dsimp only [t21277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43637_ok,t43638_ok,t43639_ok,t43640_ok,t43641_ok]
  decide +kernel
def t21276 : CertTree := (.branch false t43632 [(2,t43633),(5,t43634),(7,t43635),(8,t43636)])
theorem t21276_ok : checkTreeNode 11 72 8 [1,3,0,2,7,0,6,0,0,5] [] [] t21276 = true := by
  dsimp only [t21276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43632_ok,t43633_ok,t43634_ok,t43635_ok,t43636_ok]
  decide +kernel
def t21275 : CertTree := (.dual 10001 [(1429,p 0x154c841c79a2948),(1428,p 0x1544841c79a2948),(714,p 0x1544841c7962948),(715,p 0xaa2420e)] [])
theorem t21275_ok : checkTreeNode 11 72 8 [1,3,7,2,0,0,6,0,0,5] [] [] t21275 = true := by
  decide +kernel
def t21274 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t21274_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,6,0,0,5] [7] [] t21274 = true := by
  decide +kernel
def t7876 : CertTree := (.branch false t21280 [(2,t21281),(4,t21282),(5,t21283),(6,t21284),(8,t21285)])
theorem t7876_ok : checkTreeNode 11 72 7 [1,3,0,2,0,0,0,6,0,5] [] [] t7876 = true := by
  dsimp only [t7876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21280_ok,t21281_ok,t21282_ok,t21283_ok,t21284_ok,t21285_ok]
  decide +kernel
def t7875 : CertTree := (.branch false t21274 [(2,t21275),(4,t21276),(5,t21277),(7,t21278),(8,t21279)])
theorem t7875_ok : checkTreeNode 11 72 7 [1,3,0,2,0,0,6,0,0,5] [] [] t7875 = true := by
  dsimp only [t7875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21274_ok,t21275_ok,t21276_ok,t21277_ok,t21278_ok,t21279_ok]
  decide +kernel
end Pure11L72
