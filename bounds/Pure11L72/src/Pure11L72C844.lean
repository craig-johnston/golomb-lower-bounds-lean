import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227679 : CertTree := (.conflictDup 0 3 7 10)
theorem t227679_ok : checkTreeNode 11 72 16 [3,1,15,5,7,6,14,9,2,8] [] [] t227679 = true := by
  decide +kernel
def t227678 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227678_ok : checkTreeNode 11 72 16 [3,1,0,5,7,6,14,9,2,8] [15] [] t227678 = true := by
  decide +kernel
def t227677 : CertTree := (.conflictDup 0 3 7 10)
theorem t227677_ok : checkTreeNode 11 72 16 [3,1,15,5,7,6,14,8,2,9] [] [] t227677 = true := by
  decide +kernel
def t227676 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227676_ok : checkTreeNode 11 72 16 [3,1,0,5,7,6,14,8,2,9] [15] [] t227676 = true := by
  decide +kernel
def t224283 : CertTree := (.conflictDup 1 5 6 10)
theorem t224283_ok : checkTreeNode 11 72 15 [3,1,14,5,7,13,10,6,2,9] [] [] t224283 = true := by
  decide +kernel
def t224282 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224282_ok : checkTreeNode 11 72 15 [3,1,0,5,7,13,10,6,2,9] [14] [] t224282 = true := by
  decide +kernel
def t224281 : CertTree := (.branch false t227678 [(2,t227679)])
theorem t224281_ok : checkTreeNode 11 72 15 [3,1,0,5,7,6,14,9,2,8] [] [] t224281 = true := by
  dsimp only [t224281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227678_ok,t227679_ok]
  decide +kernel
def t224280 : CertTree := (.conflictDup 2 4 7 10)
theorem t224280_ok : checkTreeNode 11 72 15 [3,1,14,5,7,6,0,9,2,8] [] [] t224280 = true := by
  decide +kernel
def t224279 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t224279_ok : checkTreeNode 11 72 15 [3,1,0,5,7,6,0,9,2,8] [14] [] t224279 = true := by
  decide +kernel
def t224278 : CertTree := (.branch false t227676 [(2,t227677)])
theorem t224278_ok : checkTreeNode 11 72 15 [3,1,0,5,7,6,14,8,2,9] [] [] t224278 = true := by
  dsimp only [t224278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227676_ok,t227677_ok]
  decide +kernel
def t224277 : CertTree := (.conflictDup 2 4 7 10)
theorem t224277_ok : checkTreeNode 11 72 15 [3,1,14,5,7,6,0,8,2,9] [] [] t224277 = true := by
  decide +kernel
def t224276 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t224276_ok : checkTreeNode 11 72 15 [3,1,0,5,7,6,0,8,2,9] [14] [] t224276 = true := by
  decide +kernel
def t224275 : CertTree := (.conflictDup 0 5 6 10)
theorem t224275_ok : checkTreeNode 11 72 15 [3,1,14,5,6,13,12,8,2,7] [] [] t224275 = true := by
  decide +kernel
def t224274 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224274_ok : checkTreeNode 11 72 15 [3,1,0,5,6,13,12,8,2,7] [14] [] t224274 = true := by
  decide +kernel
def t216438 : CertTree := (.branch false t224282 [(2,t224283)])
theorem t216438_ok : checkTreeNode 11 72 14 [3,1,0,5,7,13,10,6,2,9] [] [] t216438 = true := by
  dsimp only [t216438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224282_ok,t224283_ok]
  decide +kernel
def t216437 : CertTree := (.conflictDup 0 3 7 10)
theorem t216437_ok : checkTreeNode 11 72 14 [3,1,13,5,7,0,10,6,2,9] [] [] t216437 = true := by
  decide +kernel
def t216436 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216436_ok : checkTreeNode 11 72 14 [3,1,0,5,7,0,10,6,2,9] [13] [] t216436 = true := by
  decide +kernel
def t216435 : CertTree := (.conflictDup 5 7 7 10)
theorem t216435_ok : checkTreeNode 11 72 14 [3,1,0,5,7,13,6,9,2,8] [] [] t216435 = true := by
  decide +kernel
def t216434 : CertTree := (.conflictDup 1 4 7 10)
theorem t216434_ok : checkTreeNode 11 72 14 [3,1,13,5,7,0,6,9,2,8] [] [] t216434 = true := by
  decide +kernel
def t216433 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216433_ok : checkTreeNode 11 72 14 [3,1,0,5,7,0,6,9,2,8] [13] [] t216433 = true := by
  decide +kernel
def t216432 : CertTree := (.conflictDup 5 7 7 10)
theorem t216432_ok : checkTreeNode 11 72 14 [3,1,0,5,7,13,6,8,2,9] [] [] t216432 = true := by
  decide +kernel
def t216431 : CertTree := (.conflictDup 1 4 7 10)
theorem t216431_ok : checkTreeNode 11 72 14 [3,1,13,5,7,0,6,8,2,9] [] [] t216431 = true := by
  decide +kernel
def t216430 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216430_ok : checkTreeNode 11 72 14 [3,1,0,5,7,0,6,8,2,9] [13] [] t216430 = true := by
  decide +kernel
def t216429 : CertTree := (.conflictDup 1 4 7 10)
theorem t216429_ok : checkTreeNode 11 72 14 [3,1,13,5,11,6,8,10,2,7] [] [] t216429 = true := by
  decide +kernel
def t216428 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216428_ok : checkTreeNode 11 72 14 [3,1,0,5,11,6,8,10,2,7] [13] [] t216428 = true := by
  decide +kernel
def t216427 : CertTree := (.branch false t224279 [(2,t224280),(6,t224281)])
theorem t216427_ok : checkTreeNode 11 72 14 [3,1,0,5,7,6,0,9,2,8] [] [] t216427 = true := by
  dsimp only [t216427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224279_ok,t224280_ok,t224281_ok]
  decide +kernel
def t216426 : CertTree := (.branch false t224276 [(2,t224277),(6,t224278)])
theorem t216426_ok : checkTreeNode 11 72 14 [3,1,0,5,7,6,0,8,2,9] [] [] t216426 = true := by
  dsimp only [t216426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224276_ok,t224277_ok,t224278_ok]
  decide +kernel
def t216425 : CertTree := (.branch false t224274 [(2,t224275)])
theorem t216425_ok : checkTreeNode 11 72 14 [3,1,0,5,6,13,12,8,2,7] [] [] t216425 = true := by
  dsimp only [t216425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224274_ok,t224275_ok]
  decide +kernel
def t216424 : CertTree := (.conflictDup 0 3 7 10)
theorem t216424_ok : checkTreeNode 11 72 14 [3,1,13,5,6,0,12,8,2,7] [] [] t216424 = true := by
  decide +kernel
def t216423 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216423_ok : checkTreeNode 11 72 14 [3,1,0,5,6,0,12,8,2,7] [13] [] t216423 = true := by
  decide +kernel
def t216422 : CertTree := (.conflictDup 3 6 6 9)
theorem t216422_ok : checkTreeNode 11 72 14 [3,1,0,5,6,12,13,8,2,7] [] [] t216422 = true := by
  decide +kernel
def t216421 : CertTree := (.conflictDup 0 3 7 10)
theorem t216421_ok : checkTreeNode 11 72 14 [3,1,13,5,6,12,0,8,2,7] [] [] t216421 = true := by
  decide +kernel
def t216420 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t216420_ok : checkTreeNode 11 72 14 [3,1,0,5,6,12,0,8,2,7] [13] [] t216420 = true := by
  decide +kernel
def t216419 : CertTree := (.conflictDup 4 6 7 10)
theorem t216419_ok : checkTreeNode 11 72 14 [3,1,0,5,6,13,8,10,2,7] [] [] t216419 = true := by
  decide +kernel
def t216418 : CertTree := (.conflictDup 1 4 7 10)
theorem t216418_ok : checkTreeNode 11 72 14 [3,1,13,5,6,0,8,10,2,7] [] [] t216418 = true := by
  decide +kernel
def t216417 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216417_ok : checkTreeNode 11 72 14 [3,1,0,5,6,0,8,10,2,7] [13] [] t216417 = true := by
  decide +kernel
def t200263 : CertTree := (.branch false t216436 [(2,t216437),(5,t216438)])
theorem t200263_ok : checkTreeNode 11 72 13 [3,1,0,5,7,0,10,6,2,9] [] [] t200263 = true := by
  dsimp only [t200263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216436_ok,t216437_ok,t216438_ok]
  decide +kernel
def t200262 : CertTree := (.conflictDup 1 3 7 9)
theorem t200262_ok : checkTreeNode 11 72 13 [3,1,12,5,10,8,6,11,2,7] [] [] t200262 = true := by
  decide +kernel
def t200261 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t200261_ok : checkTreeNode 11 72 13 [3,1,0,5,10,8,6,11,2,7] [12] [] t200261 = true := by
  decide +kernel
def t200260 : CertTree := (.branch false t216433 [(2,t216434),(5,t216435)])
theorem t200260_ok : checkTreeNode 11 72 13 [3,1,0,5,7,0,6,9,2,8] [] [] t200260 = true := by
  dsimp only [t200260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216433_ok,t216434_ok,t216435_ok]
  decide +kernel
def t200259 : CertTree := (.branch false t216430 [(2,t216431),(5,t216432)])
theorem t200259_ok : checkTreeNode 11 72 13 [3,1,0,5,7,0,6,8,2,9] [] [] t200259 = true := by
  dsimp only [t200259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216430_ok,t216431_ok,t216432_ok]
  decide +kernel
def t200258 : CertTree := (.branch false t216428 [(2,t216429)])
theorem t200258_ok : checkTreeNode 11 72 13 [3,1,0,5,11,6,8,10,2,7] [] [] t200258 = true := by
  dsimp only [t200258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216428_ok,t216429_ok]
  decide +kernel
def t200257 : CertTree := (.advance 4 6 t216427)
theorem t200257_ok : checkTreeNode 11 72 13 [3,1,0,5,7,6,0,9,2,8] [] [] t200257 = true := by
  dsimp only [t200257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216427_ok]
  decide +kernel
def t200256 : CertTree := (.advance 4 6 t216426)
theorem t200256_ok : checkTreeNode 11 72 13 [3,1,0,5,7,6,0,8,2,9] [] [] t200256 = true := by
  dsimp only [t200256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216426_ok]
  decide +kernel
def t200255 : CertTree := (.branch false t216423 [(2,t216424),(5,t216425)])
theorem t200255_ok : checkTreeNode 11 72 13 [3,1,0,5,6,0,12,8,2,7] [] [] t200255 = true := by
  dsimp only [t200255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216423_ok,t216424_ok,t216425_ok]
  decide +kernel
def t200254 : CertTree := (.branch false t216420 [(2,t216421),(6,t216422)])
theorem t200254_ok : checkTreeNode 11 72 13 [3,1,0,5,6,12,0,8,2,7] [] [] t200254 = true := by
  dsimp only [t200254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216420_ok,t216421_ok,t216422_ok]
  decide +kernel
def t200253 : CertTree := (.conflictDup 2 4 7 10)
theorem t200253_ok : checkTreeNode 11 72 13 [3,1,12,5,6,0,0,8,2,7] [] [] t200253 = true := by
  decide +kernel
def t200252 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t200252_ok : checkTreeNode 11 72 13 [3,1,0,5,6,0,0,8,2,7] [12] [] t200252 = true := by
  decide +kernel
def t200251 : CertTree := (.branch false t216417 [(2,t216418),(5,t216419)])
theorem t200251_ok : checkTreeNode 11 72 13 [3,1,0,5,6,0,8,10,2,7] [] [] t200251 = true := by
  dsimp only [t200251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216417_ok,t216418_ok,t216419_ok]
  decide +kernel
def t200250 : CertTree := (.conflictDup 3 6 7 10)
theorem t200250_ok : checkTreeNode 11 72 13 [3,1,0,5,6,10,8,12,2,7] [] [] t200250 = true := by
  decide +kernel
def t200249 : CertTree := (.conflictDup 1 4 5 7)
theorem t200249_ok : checkTreeNode 11 72 13 [3,1,12,5,6,10,8,0,2,7] [] [] t200249 = true := by
  decide +kernel
def t200248 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200248_ok : checkTreeNode 11 72 13 [3,1,0,5,6,10,8,0,2,7] [12] [] t200248 = true := by
  decide +kernel
def t200247 : CertTree := (.conflictDup 4 6 7 9)
theorem t200247_ok : checkTreeNode 11 72 13 [3,1,0,5,6,8,10,12,2,7] [] [] t200247 = true := by
  decide +kernel
def t200246 : CertTree := (.conflictDup 1 4 5 7)
theorem t200246_ok : checkTreeNode 11 72 13 [3,1,12,5,6,8,10,0,2,7] [] [] t200246 = true := by
  decide +kernel
def t200245 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200245_ok : checkTreeNode 11 72 13 [3,1,0,5,6,8,10,0,2,7] [12] [] t200245 = true := by
  decide +kernel
def t200244 : CertTree := (.conflictDup 4 7 7 10)
theorem t200244_ok : checkTreeNode 11 72 13 [3,1,0,5,6,9,7,12,2,8] [] [] t200244 = true := by
  decide +kernel
def t200243 : CertTree := (.conflictDup 0 3 5 7)
theorem t200243_ok : checkTreeNode 11 72 13 [3,1,12,5,6,9,7,0,2,8] [] [] t200243 = true := by
  decide +kernel
def t200242 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200242_ok : checkTreeNode 11 72 13 [3,1,0,5,6,9,7,0,2,8] [12] [] t200242 = true := by
  decide +kernel
def t200241 : CertTree := (.conflictDup 4 7 7 10)
theorem t200241_ok : checkTreeNode 11 72 13 [3,1,0,5,6,7,9,12,2,8] [] [] t200241 = true := by
  decide +kernel
def t200240 : CertTree := (.conflictDup 0 3 5 7)
theorem t200240_ok : checkTreeNode 11 72 13 [3,1,12,5,6,7,9,0,2,8] [] [] t200240 = true := by
  decide +kernel
def t200239 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200239_ok : checkTreeNode 11 72 13 [3,1,0,5,6,7,9,0,2,8] [12] [] t200239 = true := by
  decide +kernel
def t173260 : CertTree := (.conflictDup 5 7 7 10)
theorem t173260_ok : checkTreeNode 11 72 12 [3,1,0,5,9,7,11,6,2,10] [] [] t173260 = true := by
  decide +kernel
def t173259 : CertTree := (.conflictDup 1 3 8 10)
theorem t173259_ok : checkTreeNode 11 72 12 [3,1,11,5,9,7,0,6,2,10] [] [] t173259 = true := by
  decide +kernel
def t173258 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t173258_ok : checkTreeNode 11 72 12 [3,1,0,5,9,7,0,6,2,10] [11] [] t173258 = true := by
  decide +kernel
def t173257 : CertTree := (.advance 3 5 t200263)
theorem t173257_ok : checkTreeNode 11 72 12 [3,1,0,5,7,0,10,6,2,9] [] [] t173257 = true := by
  dsimp only [t173257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200263_ok]
  decide +kernel
def t173256 : CertTree := (.conflictDup 5 7 7 10)
theorem t173256_ok : checkTreeNode 11 72 12 [3,1,0,5,0,11,6,8,2,7] [] [] t173256 = true := by
  decide +kernel
def t173255 : CertTree := (.conflictDup 3 5 6 9)
theorem t173255_ok : checkTreeNode 11 72 12 [3,1,0,5,11,0,6,8,2,7] [] [] t173255 = true := by
  decide +kernel
def t173254 : CertTree := (.conflictDup 1 4 7 10)
theorem t173254_ok : checkTreeNode 11 72 12 [3,1,11,5,0,0,6,8,2,7] [] [] t173254 = true := by
  decide +kernel
def t173253 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t173253_ok : checkTreeNode 11 72 12 [3,1,0,5,0,0,6,8,2,7] [11] [] t173253 = true := by
  decide +kernel
def t173252 : CertTree := (.conflictDup 4 6 7 10)
theorem t173252_ok : checkTreeNode 11 72 12 [3,1,0,5,11,8,6,10,2,7] [] [] t173252 = true := by
  decide +kernel
def t173251 : CertTree := (.conflictDup 1 3 7 9)
theorem t173251_ok : checkTreeNode 11 72 12 [3,1,11,5,0,8,6,10,2,7] [] [] t173251 = true := by
  decide +kernel
def t173250 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173250_ok : checkTreeNode 11 72 12 [3,1,0,5,0,8,6,10,2,7] [11] [] t173250 = true := by
  decide +kernel
def t173249 : CertTree := (.branch false t200261 [(2,t200262)])
theorem t173249_ok : checkTreeNode 11 72 12 [3,1,0,5,10,8,6,11,2,7] [] [] t173249 = true := by
  dsimp only [t173249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200261_ok,t200262_ok]
  decide +kernel
def t173248 : CertTree := (.conflictDup 0 3 3 5)
theorem t173248_ok : checkTreeNode 11 72 12 [3,1,11,5,10,8,6,0,2,7] [] [] t173248 = true := by
  decide +kernel
def t173247 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173247_ok : checkTreeNode 11 72 12 [3,1,0,5,10,8,6,0,2,7] [11] [] t173247 = true := by
  decide +kernel
def t173246 : CertTree := (.conflictDup 4 6 7 10)
theorem t173246_ok : checkTreeNode 11 72 12 [3,1,0,5,8,11,6,10,2,7] [] [] t173246 = true := by
  decide +kernel
def t173245 : CertTree := (.conflictDup 1 3 7 9)
theorem t173245_ok : checkTreeNode 11 72 12 [3,1,11,5,8,0,6,10,2,7] [] [] t173245 = true := by
  decide +kernel
def t173244 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173244_ok : checkTreeNode 11 72 12 [3,1,0,5,8,0,6,10,2,7] [11] [] t173244 = true := by
  decide +kernel
def t173243 : CertTree := (.conflictDup 3 5 7 9)
theorem t173243_ok : checkTreeNode 11 72 12 [3,1,0,5,8,10,6,11,2,7] [] [] t173243 = true := by
  decide +kernel
def t173242 : CertTree := (.conflictDup 2 4 5 7)
theorem t173242_ok : checkTreeNode 11 72 12 [3,1,11,5,8,10,6,0,2,7] [] [] t173242 = true := by
  decide +kernel
def t173241 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173241_ok : checkTreeNode 11 72 12 [3,1,0,5,8,10,6,0,2,7] [11] [] t173241 = true := by
  decide +kernel
def t173240 : CertTree := (.conflictDup 3 6 7 10)
theorem t173240_ok : checkTreeNode 11 72 12 [3,1,0,5,9,7,6,11,2,8] [] [] t173240 = true := by
  decide +kernel
def t173239 : CertTree := (.conflictDup 2 4 4 6)
theorem t173239_ok : checkTreeNode 11 72 12 [3,1,11,5,9,7,6,0,2,8] [] [] t173239 = true := by
  decide +kernel
def t173238 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173238_ok : checkTreeNode 11 72 12 [3,1,0,5,9,7,6,0,2,8] [11] [] t173238 = true := by
  decide +kernel
def t173237 : CertTree := (.advance 3 5 t200260)
theorem t173237_ok : checkTreeNode 11 72 12 [3,1,0,5,7,0,6,9,2,8] [] [] t173237 = true := by
  dsimp only [t173237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200260_ok]
  decide +kernel
def t173236 : CertTree := (.conflictDup 3 6 7 10)
theorem t173236_ok : checkTreeNode 11 72 12 [3,1,0,5,7,9,6,11,2,8] [] [] t173236 = true := by
  decide +kernel
def t173235 : CertTree := (.conflictDup 0 3 5 7)
theorem t173235_ok : checkTreeNode 11 72 12 [3,1,11,5,7,9,6,0,2,8] [] [] t173235 = true := by
  decide +kernel
def t173234 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173234_ok : checkTreeNode 11 72 12 [3,1,0,5,7,9,6,0,2,8] [11] [] t173234 = true := by
  decide +kernel
def t173233 : CertTree := (.advance 3 5 t200259)
theorem t173233_ok : checkTreeNode 11 72 12 [3,1,0,5,7,0,6,8,2,9] [] [] t173233 = true := by
  dsimp only [t173233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200259_ok]
  decide +kernel
def t173232 : CertTree := (.conflictDup 5 7 7 10)
theorem t173232_ok : checkTreeNode 11 72 12 [3,1,0,5,0,6,11,8,2,7] [] [] t173232 = true := by
  decide +kernel
def t173231 : CertTree := (.conflictDup 4 6 7 10)
theorem t173231_ok : checkTreeNode 11 72 12 [3,1,0,5,11,6,0,8,2,7] [] [] t173231 = true := by
  decide +kernel
def t173230 : CertTree := (.conflictDup 1 4 7 10)
theorem t173230_ok : checkTreeNode 11 72 12 [3,1,11,5,0,6,0,8,2,7] [] [] t173230 = true := by
  decide +kernel
def t173229 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173229_ok : checkTreeNode 11 72 12 [3,1,0,5,0,6,0,8,2,7] [11] [] t173229 = true := by
  decide +kernel
def t173228 : CertTree := (.advance 7 9 t200258)
theorem t173228_ok : checkTreeNode 11 72 12 [3,1,0,5,11,6,8,10,2,7] [] [] t173228 = true := by
  dsimp only [t173228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200258_ok]
  decide +kernel
def t173227 : CertTree := (.conflictDup 1 3 7 9)
theorem t173227_ok : checkTreeNode 11 72 12 [3,1,11,5,0,6,8,10,2,7] [] [] t173227 = true := by
  decide +kernel
def t173226 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173226_ok : checkTreeNode 11 72 12 [3,1,0,5,0,6,8,10,2,7] [11] [] t173226 = true := by
  decide +kernel
def t173225 : CertTree := (.conflictDup 3 6 6 9)
theorem t173225_ok : checkTreeNode 11 72 12 [3,1,0,5,10,6,8,11,2,7] [] [] t173225 = true := by
  decide +kernel
def t173224 : CertTree := (.conflictDup 2 4 4 6)
theorem t173224_ok : checkTreeNode 11 72 12 [3,1,11,5,10,6,8,0,2,7] [] [] t173224 = true := by
  decide +kernel
def t173223 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173223_ok : checkTreeNode 11 72 12 [3,1,0,5,10,6,8,0,2,7] [11] [] t173223 = true := by
  decide +kernel
def t173222 : CertTree := (.conflictDup 3 5 7 9)
theorem t173222_ok : checkTreeNode 11 72 12 [3,1,0,5,8,6,10,11,2,7] [] [] t173222 = true := by
  decide +kernel
def t173221 : CertTree := (.conflictDup 2 4 5 7)
theorem t173221_ok : checkTreeNode 11 72 12 [3,1,11,5,8,6,10,0,2,7] [] [] t173221 = true := by
  decide +kernel
def t173220 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173220_ok : checkTreeNode 11 72 12 [3,1,0,5,8,6,10,0,2,7] [11] [] t173220 = true := by
  decide +kernel
def t173219 : CertTree := (.conflictDup 5 7 7 10)
theorem t173219_ok : checkTreeNode 11 72 12 [3,1,0,5,0,6,11,7,2,8] [] [] t173219 = true := by
  decide +kernel
def t173218 : CertTree := (.conflictDup 4 6 7 10)
theorem t173218_ok : checkTreeNode 11 72 12 [3,1,0,5,11,6,0,7,2,8] [] [] t173218 = true := by
  decide +kernel
def t173217 : CertTree := (.conflictDup 1 4 7 10)
theorem t173217_ok : checkTreeNode 11 72 12 [3,1,11,5,0,6,0,7,2,8] [] [] t173217 = true := by
  decide +kernel
def t173216 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173216_ok : checkTreeNode 11 72 12 [3,1,0,5,0,6,0,7,2,8] [11] [] t173216 = true := by
  decide +kernel
def t173215 : CertTree := (.conflictDup 5 7 7 9)
theorem t173215_ok : checkTreeNode 11 72 12 [3,1,0,5,9,6,7,11,2,8] [] [] t173215 = true := by
  decide +kernel
def t173214 : CertTree := (.conflictDup 0 3 4 6)
theorem t173214_ok : checkTreeNode 11 72 12 [3,1,11,5,9,6,7,0,2,8] [] [] t173214 = true := by
  decide +kernel
def t173213 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173213_ok : checkTreeNode 11 72 12 [3,1,0,5,9,6,7,0,2,8] [11] [] t173213 = true := by
  decide +kernel
def t173212 : CertTree := (.advance 3 5 t200257)
theorem t173212_ok : checkTreeNode 11 72 12 [3,1,0,5,7,6,0,9,2,8] [] [] t173212 = true := by
  dsimp only [t173212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200257_ok]
  decide +kernel
def t173211 : CertTree := (.conflictDup 4 6 7 9)
theorem t173211_ok : checkTreeNode 11 72 12 [3,1,0,5,7,6,9,11,2,8] [] [] t173211 = true := by
  decide +kernel
def t173210 : CertTree := (.conflictDup 0 3 5 7)
theorem t173210_ok : checkTreeNode 11 72 12 [3,1,11,5,7,6,9,0,2,8] [] [] t173210 = true := by
  decide +kernel
def t173209 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173209_ok : checkTreeNode 11 72 12 [3,1,0,5,7,6,9,0,2,8] [11] [] t173209 = true := by
  decide +kernel
def t173208 : CertTree := (.advance 3 5 t200256)
theorem t173208_ok : checkTreeNode 11 72 12 [3,1,0,5,7,6,0,8,2,9] [] [] t173208 = true := by
  dsimp only [t173208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200256_ok]
  decide +kernel
def t173207 : CertTree := (.branch false t200252 [(2,t200253),(5,t200254),(6,t200255)])
theorem t173207_ok : checkTreeNode 11 72 12 [3,1,0,5,6,0,0,8,2,7] [] [] t173207 = true := by
  dsimp only [t173207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200252_ok,t200253_ok,t200254_ok,t200255_ok]
  decide +kernel
def t173206 : CertTree := (.advance 7 9 t200251)
theorem t173206_ok : checkTreeNode 11 72 12 [3,1,0,5,6,0,8,10,2,7] [] [] t173206 = true := by
  dsimp only [t173206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200251_ok]
  decide +kernel
def t173205 : CertTree := (.branch false t200248 [(2,t200249),(7,t200250)])
theorem t173205_ok : checkTreeNode 11 72 12 [3,1,0,5,6,10,8,0,2,7] [] [] t173205 = true := by
  dsimp only [t173205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200248_ok,t200249_ok,t200250_ok]
  decide +kernel
def t173204 : CertTree := (.branch false t200245 [(2,t200246),(7,t200247)])
theorem t173204_ok : checkTreeNode 11 72 12 [3,1,0,5,6,8,10,0,2,7] [] [] t173204 = true := by
  dsimp only [t173204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200245_ok,t200246_ok,t200247_ok]
  decide +kernel
def t173203 : CertTree := (.branch false t200242 [(2,t200243),(7,t200244)])
theorem t173203_ok : checkTreeNode 11 72 12 [3,1,0,5,6,9,7,0,2,8] [] [] t173203 = true := by
  dsimp only [t173203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200242_ok,t200243_ok,t200244_ok]
  decide +kernel
def t173202 : CertTree := (.branch false t200239 [(2,t200240),(7,t200241)])
theorem t173202_ok : checkTreeNode 11 72 12 [3,1,0,5,6,7,9,0,2,8] [] [] t173202 = true := by
  dsimp only [t173202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200239_ok,t200240_ok,t200241_ok]
  decide +kernel
def t138500 : CertTree := (.conflictDup 5 7 7 10)
theorem t138500_ok : checkTreeNode 11 72 11 [3,1,0,5,0,7,10,6,2,9] [] [] t138500 = true := by
  decide +kernel
def t138499 : CertTree := (.conflictDup 4 6 7 10)
theorem t138499_ok : checkTreeNode 11 72 11 [3,1,0,5,10,7,0,6,2,9] [] [] t138499 = true := by
  decide +kernel
def t138498 : CertTree := (.conflictDup 1 3 8 10)
theorem t138498_ok : checkTreeNode 11 72 11 [3,1,10,5,0,7,0,6,2,9] [] [] t138498 = true := by
  decide +kernel
def t138497 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138497_ok : checkTreeNode 11 72 11 [3,1,0,5,0,7,0,6,2,9] [10] [] t138497 = true := by
  decide +kernel
def t138496 : CertTree := (.branch false t173258 [(2,t173259),(6,t173260)])
theorem t138496_ok : checkTreeNode 11 72 11 [3,1,0,5,9,7,0,6,2,10] [] [] t138496 = true := by
  dsimp only [t138496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173258_ok,t173259_ok,t173260_ok]
  decide +kernel
def t138495 : CertTree := (.conflictDup 4 6 6 8)
theorem t138495_ok : checkTreeNode 11 72 11 [3,1,0,5,9,7,10,6,2,0] [] [] t138495 = true := by
  decide +kernel
def t138494 : CertTree := (.conflictDup 1 4 4 6)
theorem t138494_ok : checkTreeNode 11 72 11 [3,1,10,5,9,7,0,6,2,0] [] [] t138494 = true := by
  decide +kernel
def t138493 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t138493_ok : checkTreeNode 11 72 11 [3,1,0,5,9,7,0,6,2,0] [10] [] t138493 = true := by
  decide +kernel
def t138492 : CertTree := (.advance 8 10 t173257)
theorem t138492_ok : checkTreeNode 11 72 11 [3,1,0,5,7,0,10,6,2,9] [] [] t138492 = true := by
  dsimp only [t138492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173257_ok]
  decide +kernel
def t138491 : CertTree := (.conflictDup 4 6 7 10)
theorem t138491_ok : checkTreeNode 11 72 11 [3,1,0,5,7,10,0,6,2,9] [] [] t138491 = true := by
  decide +kernel
def t138490 : CertTree := (.conflictDup 1 3 8 10)
theorem t138490_ok : checkTreeNode 11 72 11 [3,1,10,5,7,0,0,6,2,9] [] [] t138490 = true := by
  decide +kernel
def t138489 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138489_ok : checkTreeNode 11 72 11 [3,1,0,5,7,0,0,6,2,9] [10] [] t138489 = true := by
  decide +kernel
def t138488 : CertTree := (.conflictDup 3 5 8 10)
theorem t138488_ok : checkTreeNode 11 72 11 [3,1,0,5,7,9,0,6,2,10] [] [] t138488 = true := by
  decide +kernel
def t138487 : CertTree := (.conflictDup 4 6 6 8)
theorem t138487_ok : checkTreeNode 11 72 11 [3,1,0,5,7,9,10,6,2,0] [] [] t138487 = true := by
  decide +kernel
def t138486 : CertTree := (.conflictDup 1 4 4 6)
theorem t138486_ok : checkTreeNode 11 72 11 [3,1,10,5,7,9,0,6,2,0] [] [] t138486 = true := by
  decide +kernel
def t138485 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t138485_ok : checkTreeNode 11 72 11 [3,1,0,5,7,9,0,6,2,0] [10] [] t138485 = true := by
  decide +kernel
def t138484 : CertTree := (.branch false t173253 [(2,t173254),(4,t173255),(5,t173256)])
theorem t138484_ok : checkTreeNode 11 72 11 [3,1,0,5,0,0,6,8,2,7] [] [] t138484 = true := by
  dsimp only [t138484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173253_ok,t173254_ok,t173255_ok,t173256_ok]
  decide +kernel
def t138483 : CertTree := (.branch false t173250 [(2,t173251),(4,t173252)])
theorem t138483_ok : checkTreeNode 11 72 11 [3,1,0,5,0,8,6,10,2,7] [] [] t138483 = true := by
  dsimp only [t138483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173250_ok,t173251_ok,t173252_ok]
  decide +kernel
def t138482 : CertTree := (.branch false t173247 [(2,t173248),(7,t173249)])
theorem t138482_ok : checkTreeNode 11 72 11 [3,1,0,5,10,8,6,0,2,7] [] [] t138482 = true := by
  dsimp only [t138482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173247_ok,t173248_ok,t173249_ok]
  decide +kernel
def t138481 : CertTree := (.conflictDup 0 3 5 7)
theorem t138481_ok : checkTreeNode 11 72 11 [3,1,10,5,0,8,6,0,2,7] [] [] t138481 = true := by
  decide +kernel
def t138480 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t138480_ok : checkTreeNode 11 72 11 [3,1,0,5,0,8,6,0,2,7] [10] [] t138480 = true := by
  decide +kernel
def t138479 : CertTree := (.branch false t173244 [(2,t173245),(5,t173246)])
theorem t138479_ok : checkTreeNode 11 72 11 [3,1,0,5,8,0,6,10,2,7] [] [] t138479 = true := by
  dsimp only [t138479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173244_ok,t173245_ok,t173246_ok]
  decide +kernel
def t138478 : CertTree := (.branch false t173241 [(2,t173242),(7,t173243)])
theorem t138478_ok : checkTreeNode 11 72 11 [3,1,0,5,8,10,6,0,2,7] [] [] t138478 = true := by
  dsimp only [t138478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173241_ok,t173242_ok,t173243_ok]
  decide +kernel
def t138477 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t138477_ok : checkTreeNode 11 72 11 [3,1,10,5,8,0,6,0,2,7] [] [] t138477 = true := by
  decide +kernel
def t138476 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t138476_ok : checkTreeNode 11 72 11 [3,1,0,5,8,0,6,0,2,7] [10] [] t138476 = true := by
  decide +kernel
def t138475 : CertTree := (.branch false t173238 [(2,t173239),(7,t173240)])
theorem t138475_ok : checkTreeNode 11 72 11 [3,1,0,5,9,7,6,0,2,8] [] [] t138475 = true := by
  dsimp only [t138475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173238_ok,t173239_ok,t173240_ok]
  decide +kernel
def t138474 : CertTree := (.advance 7 9 t173237)
theorem t138474_ok : checkTreeNode 11 72 11 [3,1,0,5,7,0,6,9,2,8] [] [] t138474 = true := by
  dsimp only [t138474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173237_ok]
  decide +kernel
def t138473 : CertTree := (.branch false t173234 [(2,t173235),(7,t173236)])
theorem t138473_ok : checkTreeNode 11 72 11 [3,1,0,5,7,9,6,0,2,8] [] [] t138473 = true := by
  dsimp only [t138473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173234_ok,t173235_ok,t173236_ok]
  decide +kernel
def t138472 : CertTree := (.advance 8 10 t173233)
theorem t138472_ok : checkTreeNode 11 72 11 [3,1,0,5,7,0,6,8,2,9] [] [] t138472 = true := by
  dsimp only [t138472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173233_ok]
  decide +kernel
def t138471 : CertTree := (.conflictDup 4 7 7 10)
theorem t138471_ok : checkTreeNode 11 72 11 [3,1,0,5,7,8,6,10,2,9] [] [] t138471 = true := by
  decide +kernel
def t138470 : CertTree := (.conflictDup 1 3 8 10)
theorem t138470_ok : checkTreeNode 11 72 11 [3,1,10,5,7,8,6,0,2,9] [] [] t138470 = true := by
  decide +kernel
def t138469 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t138469_ok : checkTreeNode 11 72 11 [3,1,0,5,7,8,6,0,2,9] [10] [] t138469 = true := by
  decide +kernel
def t138468 : CertTree := (.branch false t173229 [(2,t173230),(4,t173231),(6,t173232)])
theorem t138468_ok : checkTreeNode 11 72 11 [3,1,0,5,0,6,0,8,2,7] [] [] t138468 = true := by
  dsimp only [t138468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173229_ok,t173230_ok,t173231_ok,t173232_ok]
  decide +kernel
def t138467 : CertTree := (.branch false t173226 [(2,t173227),(4,t173228)])
theorem t138467_ok : checkTreeNode 11 72 11 [3,1,0,5,0,6,8,10,2,7] [] [] t138467 = true := by
  dsimp only [t138467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173226_ok,t173227_ok,t173228_ok]
  decide +kernel
def t138466 : CertTree := (.branch false t173223 [(2,t173224),(7,t173225)])
theorem t138466_ok : checkTreeNode 11 72 11 [3,1,0,5,10,6,8,0,2,7] [] [] t138466 = true := by
  dsimp only [t138466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173223_ok,t173224_ok,t173225_ok]
  decide +kernel
def t138465 : CertTree := (.conflictDup 0 3 5 7)
theorem t138465_ok : checkTreeNode 11 72 11 [3,1,10,5,0,6,8,0,2,7] [] [] t138465 = true := by
  decide +kernel
def t138464 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t138464_ok : checkTreeNode 11 72 11 [3,1,0,5,0,6,8,0,2,7] [10] [] t138464 = true := by
  decide +kernel
def t138463 : CertTree := (.conflictDup 3 6 7 10)
theorem t138463_ok : checkTreeNode 11 72 11 [3,1,0,5,8,6,0,10,2,7] [] [] t138463 = true := by
  decide +kernel
def t138462 : CertTree := (.branch false t173220 [(2,t173221),(7,t173222)])
theorem t138462_ok : checkTreeNode 11 72 11 [3,1,0,5,8,6,10,0,2,7] [] [] t138462 = true := by
  dsimp only [t138462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173220_ok,t173221_ok,t173222_ok]
  decide +kernel
def t138461 : CertTree := (.conflictDup 0 3 4 6)
theorem t138461_ok : checkTreeNode 11 72 11 [3,1,10,5,8,6,0,0,2,7] [] [] t138461 = true := by
  decide +kernel
def t138460 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138460_ok : checkTreeNode 11 72 11 [3,1,0,5,8,6,0,0,2,7] [10] [] t138460 = true := by
  decide +kernel
def t138459 : CertTree := (.branch false t173216 [(2,t173217),(4,t173218),(6,t173219)])
theorem t138459_ok : checkTreeNode 11 72 11 [3,1,0,5,0,6,0,7,2,8] [] [] t138459 = true := by
  dsimp only [t138459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173216_ok,t173217_ok,t173218_ok,t173219_ok]
  decide +kernel
def t138458 : CertTree := (.conflictDup 3 6 7 10)
theorem t138458_ok : checkTreeNode 11 72 11 [3,1,0,5,8,6,0,7,2,10] [] [] t138458 = true := by
  decide +kernel
def t138457 : CertTree := (.conflictDup 3 6 6 9)
theorem t138457_ok : checkTreeNode 11 72 11 [3,1,0,5,8,6,10,7,2,0] [] [] t138457 = true := by
  decide +kernel
def t138456 : CertTree := (.conflictDup 0 3 4 6)
theorem t138456_ok : checkTreeNode 11 72 11 [3,1,10,5,8,6,0,7,2,0] [] [] t138456 = true := by
  decide +kernel
def t138455 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t138455_ok : checkTreeNode 11 72 11 [3,1,0,5,8,6,0,7,2,0] [10] [] t138455 = true := by
  decide +kernel
def t138454 : CertTree := (.branch false t173213 [(2,t173214),(7,t173215)])
theorem t138454_ok : checkTreeNode 11 72 11 [3,1,0,5,9,6,7,0,2,8] [] [] t138454 = true := by
  dsimp only [t138454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173213_ok,t173214_ok,t173215_ok]
  decide +kernel
def t138453 : CertTree := (.advance 7 9 t173212)
theorem t138453_ok : checkTreeNode 11 72 11 [3,1,0,5,7,6,0,9,2,8] [] [] t138453 = true := by
  dsimp only [t138453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173212_ok]
  decide +kernel
def t138452 : CertTree := (.branch false t173209 [(2,t173210),(7,t173211)])
theorem t138452_ok : checkTreeNode 11 72 11 [3,1,0,5,7,6,9,0,2,8] [] [] t138452 = true := by
  dsimp only [t138452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173209_ok,t173210_ok,t173211_ok]
  decide +kernel
def t138451 : CertTree := (.advance 8 10 t173208)
theorem t138451_ok : checkTreeNode 11 72 11 [3,1,0,5,7,6,0,8,2,9] [] [] t138451 = true := by
  dsimp only [t138451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173208_ok]
  decide +kernel
def t138450 : CertTree := (.conflictDup 4 7 7 10)
theorem t138450_ok : checkTreeNode 11 72 11 [3,1,0,5,7,6,8,10,2,9] [] [] t138450 = true := by
  decide +kernel
def t138449 : CertTree := (.conflictDup 1 3 8 10)
theorem t138449_ok : checkTreeNode 11 72 11 [3,1,10,5,7,6,8,0,2,9] [] [] t138449 = true := by
  decide +kernel
def t138448 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t138448_ok : checkTreeNode 11 72 11 [3,1,0,5,7,6,8,0,2,9] [10] [] t138448 = true := by
  decide +kernel
def t138447 : CertTree := (.advance 3 5 t173207)
theorem t138447_ok : checkTreeNode 11 72 11 [3,1,0,5,6,0,0,8,2,7] [] [] t138447 = true := by
  dsimp only [t138447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173207_ok]
  decide +kernel
def t138446 : CertTree := (.advance 3 5 t173206)
theorem t138446_ok : checkTreeNode 11 72 11 [3,1,0,5,6,0,8,10,2,7] [] [] t138446 = true := by
  dsimp only [t138446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173206_ok]
  decide +kernel
def t138445 : CertTree := (.advance 3 5 t173205)
theorem t138445_ok : checkTreeNode 11 72 11 [3,1,0,5,6,10,8,0,2,7] [] [] t138445 = true := by
  dsimp only [t138445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173205_ok]
  decide +kernel
def t138444 : CertTree := (.conflictDup 1 3 3 5)
theorem t138444_ok : checkTreeNode 11 72 11 [3,1,10,5,6,0,8,0,2,7] [] [] t138444 = true := by
  decide +kernel
def t138443 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t138443_ok : checkTreeNode 11 72 11 [3,1,0,5,6,0,8,0,2,7] [10] [] t138443 = true := by
  decide +kernel
def t138442 : CertTree := (.conflictDup 3 6 7 10)
theorem t138442_ok : checkTreeNode 11 72 11 [3,1,0,5,6,8,0,10,2,7] [] [] t138442 = true := by
  decide +kernel
def t138441 : CertTree := (.advance 3 5 t173204)
theorem t138441_ok : checkTreeNode 11 72 11 [3,1,0,5,6,8,10,0,2,7] [] [] t138441 = true := by
  dsimp only [t138441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173204_ok]
  decide +kernel
def t138440 : CertTree := (.conflictDup 0 3 4 6)
theorem t138440_ok : checkTreeNode 11 72 11 [3,1,10,5,6,8,0,0,2,7] [] [] t138440 = true := by
  decide +kernel
def t138439 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138439_ok : checkTreeNode 11 72 11 [3,1,0,5,6,8,0,0,2,7] [10] [] t138439 = true := by
  decide +kernel
def t138438 : CertTree := (.conflictDup 3 6 7 10)
theorem t138438_ok : checkTreeNode 11 72 11 [3,1,0,5,6,8,0,7,2,10] [] [] t138438 = true := by
  decide +kernel
def t138437 : CertTree := (.conflictDup 3 6 6 9)
theorem t138437_ok : checkTreeNode 11 72 11 [3,1,0,5,6,8,10,7,2,0] [] [] t138437 = true := by
  decide +kernel
def t138436 : CertTree := (.conflictDup 0 3 4 6)
theorem t138436_ok : checkTreeNode 11 72 11 [3,1,10,5,6,8,0,7,2,0] [] [] t138436 = true := by
  decide +kernel
def t138435 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t138435_ok : checkTreeNode 11 72 11 [3,1,0,5,6,8,0,7,2,0] [10] [] t138435 = true := by
  decide +kernel
def t138434 : CertTree := (.advance 3 5 t173203)
theorem t138434_ok : checkTreeNode 11 72 11 [3,1,0,5,6,9,7,0,2,8] [] [] t138434 = true := by
  dsimp only [t138434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173203_ok]
  decide +kernel
def t138433 : CertTree := (.advance 3 5 t173202)
theorem t138433_ok : checkTreeNode 11 72 11 [3,1,0,5,6,7,9,0,2,8] [] [] t138433 = true := by
  dsimp only [t138433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173202_ok]
  decide +kernel
def t99752 : CertTree := (.branch false t138497 [(2,t138498),(4,t138499),(6,t138500)])
theorem t99752_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,0,6,2,9] [] [] t99752 = true := by
  dsimp only [t99752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138497_ok,t138498_ok,t138499_ok,t138500_ok]
  decide +kernel
def t99751 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t99751_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,9,6,2,0] [] [] t99751 = true := by
  decide +kernel
def t99750 : CertTree := (.branch false t138493 [(2,t138494),(6,t138495),(9,t138496)])
theorem t99750_ok : checkTreeNode 11 72 10 [3,1,0,5,9,7,0,6,2,0] [] [] t99750 = true := by
  dsimp only [t99750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138493_ok,t138494_ok,t138495_ok,t138496_ok]
  decide +kernel
def t99749 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t99749_ok : checkTreeNode 11 72 10 [3,1,9,5,0,7,0,6,2,0] [] [] t99749 = true := by
  decide +kernel
def t99748 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t99748_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,0,6,2,0] [9] [] t99748 = true := by
  decide +kernel
def t99747 : CertTree := (.branch false t138489 [(2,t138490),(5,t138491),(6,t138492)])
theorem t99747_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,0,6,2,9] [] [] t99747 = true := by
  dsimp only [t99747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138489_ok,t138490_ok,t138491_ok,t138492_ok]
  decide +kernel
def t99746 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c731439882c518828c2),(1,p 0x54a524318c)] [])
theorem t99746_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,9,6,2,0] [] [] t99746 = true := by
  decide +kernel
def t99745 : CertTree := (.branch false t138485 [(2,t138486),(6,t138487),(9,t138488)])
theorem t99745_ok : checkTreeNode 11 72 10 [3,1,0,5,7,9,0,6,2,0] [] [] t99745 = true := by
  dsimp only [t99745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138485_ok,t138486_ok,t138487_ok,t138488_ok]
  decide +kernel
def t99744 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t99744_ok : checkTreeNode 11 72 10 [3,1,9,5,7,0,0,6,2,0] [] [] t99744 = true := by
  decide +kernel
def t99743 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t99743_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,0,6,2,0] [9] [] t99743 = true := by
  decide +kernel
def t99742 : CertTree := (.advance 7 9 t138484)
theorem t99742_ok : checkTreeNode 11 72 10 [3,1,0,5,0,0,6,8,2,7] [] [] t99742 = true := by
  dsimp only [t99742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138484_ok]
  decide +kernel
def t99741 : CertTree := (.branch false t138480 [(2,t138481),(4,t138482),(7,t138483)])
theorem t99741_ok : checkTreeNode 11 72 10 [3,1,0,5,0,8,6,0,2,7] [] [] t99741 = true := by
  dsimp only [t99741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138480_ok,t138481_ok,t138482_ok,t138483_ok]
  decide +kernel
def t99740 : CertTree := (.branch false t138476 [(2,t138477),(5,t138478),(7,t138479)])
theorem t99740_ok : checkTreeNode 11 72 10 [3,1,0,5,8,0,6,0,2,7] [] [] t99740 = true := by
  dsimp only [t99740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138476_ok,t138477_ok,t138478_ok,t138479_ok]
  decide +kernel
def t99739 : CertTree := (.dual 11 [(1,p 0x22314824418820c2),(1,p 0x1e314824418818c2)] [])
theorem t99739_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,6,9,2,8] [] [] t99739 = true := by
  decide +kernel
def t99738 : CertTree := (.advance 8 10 t138475)
theorem t99738_ok : checkTreeNode 11 72 10 [3,1,0,5,9,7,6,0,2,8] [] [] t99738 = true := by
  dsimp only [t99738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138475_ok]
  decide +kernel
def t99737 : CertTree := (.conflictDup 1 3 8 10)
theorem t99737_ok : checkTreeNode 11 72 10 [3,1,9,5,0,7,6,0,2,8] [] [] t99737 = true := by
  decide +kernel
def t99736 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t99736_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,6,0,2,8] [9] [] t99736 = true := by
  decide +kernel
def t99735 : CertTree := (.advance 8 10 t138474)
theorem t99735_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,6,9,2,8] [] [] t99735 = true := by
  dsimp only [t99735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138474_ok]
  decide +kernel
def t99734 : CertTree := (.advance 8 10 t138473)
theorem t99734_ok : checkTreeNode 11 72 10 [3,1,0,5,7,9,6,0,2,8] [] [] t99734 = true := by
  dsimp only [t99734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138473_ok]
  decide +kernel
def t99733 : CertTree := (.conflictDup 1 3 8 10)
theorem t99733_ok : checkTreeNode 11 72 10 [3,1,9,5,7,0,6,0,2,8] [] [] t99733 = true := by
  decide +kernel
def t99732 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t99732_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,6,0,2,8] [9] [] t99732 = true := by
  decide +kernel
def t99731 : CertTree := (.advance 7 9 t138472)
theorem t99731_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,6,8,2,9] [] [] t99731 = true := by
  dsimp only [t99731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138472_ok]
  decide +kernel
def t99730 : CertTree := (.conflictDup 4 6 6 9)
theorem t99730_ok : checkTreeNode 11 72 10 [3,1,0,5,7,9,6,8,2,0] [] [] t99730 = true := by
  decide +kernel
def t99729 : CertTree := (.conflictDup 1 3 7 9)
theorem t99729_ok : checkTreeNode 11 72 10 [3,1,9,5,7,0,6,8,2,0] [] [] t99729 = true := by
  decide +kernel
def t99728 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t99728_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,6,8,2,0] [9] [] t99728 = true := by
  decide +kernel
def t99727 : CertTree := (.branch false t138469 [(2,t138470),(7,t138471)])
theorem t99727_ok : checkTreeNode 11 72 10 [3,1,0,5,7,8,6,0,2,9] [] [] t99727 = true := by
  dsimp only [t99727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138469_ok,t138470_ok,t138471_ok]
  decide +kernel
def t99726 : CertTree := (.conflictDup 4 6 6 8)
theorem t99726_ok : checkTreeNode 11 72 10 [3,1,0,5,7,8,6,9,2,0] [] [] t99726 = true := by
  decide +kernel
def t99725 : CertTree := (.conflictDup 2 4 5 7)
theorem t99725_ok : checkTreeNode 11 72 10 [3,1,9,5,7,8,6,0,2,0] [] [] t99725 = true := by
  decide +kernel
def t99724 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t99724_ok : checkTreeNode 11 72 10 [3,1,0,5,7,8,6,0,2,0] [9] [] t99724 = true := by
  decide +kernel
def t99723 : CertTree := (.advance 7 9 t138468)
theorem t99723_ok : checkTreeNode 11 72 10 [3,1,0,5,0,6,0,8,2,7] [] [] t99723 = true := by
  dsimp only [t99723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138468_ok]
  decide +kernel
def t99722 : CertTree := (.branch false t138464 [(2,t138465),(4,t138466),(7,t138467)])
theorem t99722_ok : checkTreeNode 11 72 10 [3,1,0,5,0,6,8,0,2,7] [] [] t99722 = true := by
  dsimp only [t99722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138464_ok,t138465_ok,t138466_ok,t138467_ok]
  decide +kernel
def t99721 : CertTree := (.branch false t138460 [(2,t138461),(6,t138462),(7,t138463)])
theorem t99721_ok : checkTreeNode 11 72 10 [3,1,0,5,8,6,0,0,2,7] [] [] t99721 = true := by
  dsimp only [t99721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138460_ok,t138461_ok,t138462_ok,t138463_ok]
  decide +kernel
def t99720 : CertTree := (.advance 8 10 t138459)
theorem t99720_ok : checkTreeNode 11 72 10 [3,1,0,5,0,6,0,7,2,8] [] [] t99720 = true := by
  dsimp only [t99720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138459_ok]
  decide +kernel
def t99719 : CertTree := (.branch false t138455 [(2,t138456),(6,t138457),(9,t138458)])
theorem t99719_ok : checkTreeNode 11 72 10 [3,1,0,5,8,6,0,7,2,0] [] [] t99719 = true := by
  dsimp only [t99719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138455_ok,t138456_ok,t138457_ok,t138458_ok]
  decide +kernel
def t99718 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t99718_ok : checkTreeNode 11 72 10 [3,1,0,5,0,6,7,9,2,8] [] [] t99718 = true := by
  decide +kernel
def t99717 : CertTree := (.advance 8 10 t138454)
theorem t99717_ok : checkTreeNode 11 72 10 [3,1,0,5,9,6,7,0,2,8] [] [] t99717 = true := by
  dsimp only [t99717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138454_ok]
  decide +kernel
def t99716 : CertTree := (.conflictDup 1 3 8 10)
theorem t99716_ok : checkTreeNode 11 72 10 [3,1,9,5,0,6,7,0,2,8] [] [] t99716 = true := by
  decide +kernel
def t99715 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t99715_ok : checkTreeNode 11 72 10 [3,1,0,5,0,6,7,0,2,8] [9] [] t99715 = true := by
  decide +kernel
def t99714 : CertTree := (.advance 8 10 t138453)
theorem t99714_ok : checkTreeNode 11 72 10 [3,1,0,5,7,6,0,9,2,8] [] [] t99714 = true := by
  dsimp only [t99714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138453_ok]
  decide +kernel
def t99713 : CertTree := (.advance 8 10 t138452)
theorem t99713_ok : checkTreeNode 11 72 10 [3,1,0,5,7,6,9,0,2,8] [] [] t99713 = true := by
  dsimp only [t99713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138452_ok]
  decide +kernel
def t99712 : CertTree := (.conflictDup 1 3 8 10)
theorem t99712_ok : checkTreeNode 11 72 10 [3,1,9,5,7,6,0,0,2,8] [] [] t99712 = true := by
  decide +kernel
def t99711 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t99711_ok : checkTreeNode 11 72 10 [3,1,0,5,7,6,0,0,2,8] [9] [] t99711 = true := by
  decide +kernel
def t99710 : CertTree := (.advance 7 9 t138451)
theorem t99710_ok : checkTreeNode 11 72 10 [3,1,0,5,7,6,0,8,2,9] [] [] t99710 = true := by
  dsimp only [t99710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138451_ok]
  decide +kernel
def t99709 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t99709_ok : checkTreeNode 11 72 10 [3,1,0,5,7,6,9,8,2,0] [] [] t99709 = true := by
  decide +kernel
def t99708 : CertTree := (.conflictDup 1 3 7 9)
theorem t99708_ok : checkTreeNode 11 72 10 [3,1,9,5,7,6,0,8,2,0] [] [] t99708 = true := by
  decide +kernel
def t99707 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t99707_ok : checkTreeNode 11 72 10 [3,1,0,5,7,6,0,8,2,0] [9] [] t99707 = true := by
  decide +kernel
def t99706 : CertTree := (.branch false t138448 [(2,t138449),(7,t138450)])
theorem t99706_ok : checkTreeNode 11 72 10 [3,1,0,5,7,6,8,0,2,9] [] [] t99706 = true := by
  dsimp only [t99706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138448_ok,t138449_ok,t138450_ok]
  decide +kernel
def t99705 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t99705_ok : checkTreeNode 11 72 10 [3,1,0,5,7,6,8,9,2,0] [] [] t99705 = true := by
  decide +kernel
def t99704 : CertTree := (.conflictDup 2 4 5 7)
theorem t99704_ok : checkTreeNode 11 72 10 [3,1,9,5,7,6,8,0,2,0] [] [] t99704 = true := by
  decide +kernel
def t99703 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t99703_ok : checkTreeNode 11 72 10 [3,1,0,5,7,6,8,0,2,0] [9] [] t99703 = true := by
  decide +kernel
def t99702 : CertTree := (.advance 7 9 t138447)
theorem t99702_ok : checkTreeNode 11 72 10 [3,1,0,5,6,0,0,8,2,7] [] [] t99702 = true := by
  dsimp only [t99702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138447_ok]
  decide +kernel
def t99701 : CertTree := (.branch false t138443 [(2,t138444),(5,t138445),(7,t138446)])
theorem t99701_ok : checkTreeNode 11 72 10 [3,1,0,5,6,0,8,0,2,7] [] [] t99701 = true := by
  dsimp only [t99701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138443_ok,t138444_ok,t138445_ok,t138446_ok]
  decide +kernel
def t99700 : CertTree := (.branch false t138439 [(2,t138440),(6,t138441),(7,t138442)])
theorem t99700_ok : checkTreeNode 11 72 10 [3,1,0,5,6,8,0,0,2,7] [] [] t99700 = true := by
  dsimp only [t99700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138439_ok,t138440_ok,t138441_ok,t138442_ok]
  decide +kernel
def t99699 : CertTree := (.branch false t138435 [(2,t138436),(6,t138437),(9,t138438)])
theorem t99699_ok : checkTreeNode 11 72 10 [3,1,0,5,6,8,0,7,2,0] [] [] t99699 = true := by
  dsimp only [t99699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138435_ok,t138436_ok,t138437_ok,t138438_ok]
  decide +kernel
def t99698 : CertTree := (.conflictDup 3 5 7 9)
theorem t99698_ok : checkTreeNode 11 72 10 [3,1,0,5,6,0,7,9,2,8] [] [] t99698 = true := by
  decide +kernel
def t99697 : CertTree := (.advance 8 10 t138434)
theorem t99697_ok : checkTreeNode 11 72 10 [3,1,0,5,6,9,7,0,2,8] [] [] t99697 = true := by
  dsimp only [t99697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138434_ok]
  decide +kernel
def t99696 : CertTree := (.conflictDup 1 3 8 10)
theorem t99696_ok : checkTreeNode 11 72 10 [3,1,9,5,6,0,7,0,2,8] [] [] t99696 = true := by
  decide +kernel
def t99695 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t99695_ok : checkTreeNode 11 72 10 [3,1,0,5,6,0,7,0,2,8] [9] [] t99695 = true := by
  decide +kernel
def t99694 : CertTree := (.conflictDup 3 5 8 10)
theorem t99694_ok : checkTreeNode 11 72 10 [3,1,0,5,6,8,7,0,2,9] [] [] t99694 = true := by
  decide +kernel
def t99693 : CertTree := (.conflictDup 3 5 7 9)
theorem t99693_ok : checkTreeNode 11 72 10 [3,1,0,5,6,8,7,9,2,0] [] [] t99693 = true := by
  decide +kernel
def t99692 : CertTree := (.conflictDup 1 4 5 7)
theorem t99692_ok : checkTreeNode 11 72 10 [3,1,9,5,6,8,7,0,2,0] [] [] t99692 = true := by
  decide +kernel
def t99691 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t99691_ok : checkTreeNode 11 72 10 [3,1,0,5,6,8,7,0,2,0] [9] [] t99691 = true := by
  decide +kernel
def t99690 : CertTree := (.conflictDup 3 5 7 9)
theorem t99690_ok : checkTreeNode 11 72 10 [3,1,0,5,6,7,0,9,2,8] [] [] t99690 = true := by
  decide +kernel
def t99689 : CertTree := (.advance 8 10 t138433)
theorem t99689_ok : checkTreeNode 11 72 10 [3,1,0,5,6,7,9,0,2,8] [] [] t99689 = true := by
  dsimp only [t99689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138433_ok]
  decide +kernel
def t99688 : CertTree := (.conflictDup 1 3 8 10)
theorem t99688_ok : checkTreeNode 11 72 10 [3,1,9,5,6,7,0,0,2,8] [] [] t99688 = true := by
  decide +kernel
def t99687 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t99687_ok : checkTreeNode 11 72 10 [3,1,0,5,6,7,0,0,2,8] [9] [] t99687 = true := by
  decide +kernel
def t99686 : CertTree := (.conflictDup 3 5 8 10)
theorem t99686_ok : checkTreeNode 11 72 10 [3,1,0,5,6,7,0,8,2,9] [] [] t99686 = true := by
  decide +kernel
def t99685 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t99685_ok : checkTreeNode 11 72 10 [3,1,0,5,6,7,9,8,2,0] [] [] t99685 = true := by
  decide +kernel
def t99684 : CertTree := (.conflictDup 1 3 7 9)
theorem t99684_ok : checkTreeNode 11 72 10 [3,1,9,5,6,7,0,8,2,0] [] [] t99684 = true := by
  decide +kernel
def t99683 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t99683_ok : checkTreeNode 11 72 10 [3,1,0,5,6,7,0,8,2,0] [9] [] t99683 = true := by
  decide +kernel
def t99682 : CertTree := (.conflictDup 3 5 8 10)
theorem t99682_ok : checkTreeNode 11 72 10 [3,1,0,5,6,7,8,0,2,9] [] [] t99682 = true := by
  decide +kernel
def t99681 : CertTree := (.conflictDup 3 5 7 9)
theorem t99681_ok : checkTreeNode 11 72 10 [3,1,0,5,6,7,8,9,2,0] [] [] t99681 = true := by
  decide +kernel
def t99680 : CertTree := (.conflictDup 1 4 5 7)
theorem t99680_ok : checkTreeNode 11 72 10 [3,1,9,5,6,7,8,0,2,0] [] [] t99680 = true := by
  decide +kernel
def t99679 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t99679_ok : checkTreeNode 11 72 10 [3,1,0,5,6,7,8,0,2,0] [9] [] t99679 = true := by
  decide +kernel
def t61516 : CertTree := (.branch false t99748 [(2,t99749),(4,t99750),(6,t99751),(9,t99752)])
theorem t61516_ok : checkTreeNode 11 72 9 [3,1,0,5,0,7,0,6,2,0] [] [] t61516 = true := by
  dsimp only [t61516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99748_ok,t99749_ok,t99750_ok,t99751_ok,t99752_ok]
  decide +kernel
def t61515 : CertTree := (.branch false t99743 [(2,t99744),(5,t99745),(6,t99746),(9,t99747)])
theorem t61515_ok : checkTreeNode 11 72 9 [3,1,0,5,7,0,0,6,2,0] [] [] t61515 = true := by
  dsimp only [t61515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99743_ok,t99744_ok,t99745_ok,t99746_ok,t99747_ok]
  decide +kernel
def t61514 : CertTree := (.advance 8 10 t99742)
theorem t61514_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,6,8,2,7] [] [] t61514 = true := by
  dsimp only [t61514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99742_ok]
  decide +kernel
def t61513 : CertTree := (.advance 8 10 t99741)
theorem t61513_ok : checkTreeNode 11 72 9 [3,1,0,5,0,8,6,0,2,7] [] [] t61513 = true := by
  dsimp only [t61513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99741_ok]
  decide +kernel
def t61512 : CertTree := (.advance 8 10 t99740)
theorem t61512_ok : checkTreeNode 11 72 9 [3,1,0,5,8,0,6,0,2,7] [] [] t61512 = true := by
  dsimp only [t61512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99740_ok]
  decide +kernel
def t61511 : CertTree := (.conflictDup 1 3 8 10)
theorem t61511_ok : checkTreeNode 11 72 9 [3,1,8,5,0,0,6,0,2,7] [] [] t61511 = true := by
  decide +kernel
def t61510 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t61510_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,6,0,2,7] [8] [] t61510 = true := by
  decide +kernel
def t61509 : CertTree := (.branch false t99736 [(2,t99737),(4,t99738),(7,t99739)])
theorem t61509_ok : checkTreeNode 11 72 9 [3,1,0,5,0,7,6,0,2,8] [] [] t61509 = true := by
  dsimp only [t61509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99736_ok,t99737_ok,t99738_ok,t99739_ok]
  decide +kernel
def t61508 : CertTree := (.dual 10002 [(417,p 0x54a5245290294722314824418820c2),(1250,p 0x2a529229481a314824418820c2),(2500,p 0xa528294a)] [])
theorem t61508_ok : checkTreeNode 11 72 9 [3,1,0,5,0,7,6,8,2,0] [] [] t61508 = true := by
  decide +kernel
def t61507 : CertTree := (.conflictDup 3 5 5 7)
theorem t61507_ok : checkTreeNode 11 72 9 [3,1,0,5,8,7,6,0,2,0] [] [] t61507 = true := by
  decide +kernel
def t61506 : CertTree := (.conflictDup 2 4 5 7)
theorem t61506_ok : checkTreeNode 11 72 9 [3,1,8,5,0,7,6,0,2,0] [] [] t61506 = true := by
  decide +kernel
def t61505 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t61505_ok : checkTreeNode 11 72 9 [3,1,0,5,0,7,6,0,2,0] [8] [] t61505 = true := by
  decide +kernel
def t61504 : CertTree := (.branch false t99732 [(2,t99733),(5,t99734),(7,t99735)])
theorem t61504_ok : checkTreeNode 11 72 9 [3,1,0,5,7,0,6,0,2,8] [] [] t61504 = true := by
  dsimp only [t61504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99732_ok,t99733_ok,t99734_ok,t99735_ok]
  decide +kernel
def t61503 : CertTree := (.branch false t99728 [(2,t99729),(5,t99730),(9,t99731)])
theorem t61503_ok : checkTreeNode 11 72 9 [3,1,0,5,7,0,6,8,2,0] [] [] t61503 = true := by
  dsimp only [t61503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99728_ok,t99729_ok,t99730_ok,t99731_ok]
  decide +kernel
def t61502 : CertTree := (.branch false t99724 [(2,t99725),(7,t99726),(9,t99727)])
theorem t61502_ok : checkTreeNode 11 72 9 [3,1,0,5,7,8,6,0,2,0] [] [] t61502 = true := by
  dsimp only [t61502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99724_ok,t99725_ok,t99726_ok,t99727_ok]
  decide +kernel
def t61501 : CertTree := (.conflictDup 0 3 3 5)
theorem t61501_ok : checkTreeNode 11 72 9 [3,1,8,5,7,0,6,0,2,0] [] [] t61501 = true := by
  decide +kernel
def t61500 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t61500_ok : checkTreeNode 11 72 9 [3,1,0,5,7,0,6,0,2,0] [8] [] t61500 = true := by
  decide +kernel
def t61499 : CertTree := (.advance 8 10 t99723)
theorem t61499_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,0,8,2,7] [] [] t61499 = true := by
  dsimp only [t61499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99723_ok]
  decide +kernel
def t61498 : CertTree := (.advance 8 10 t99722)
theorem t61498_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,8,0,2,7] [] [] t61498 = true := by
  dsimp only [t61498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99722_ok]
  decide +kernel
def t61497 : CertTree := (.advance 8 10 t99721)
theorem t61497_ok : checkTreeNode 11 72 9 [3,1,0,5,8,6,0,0,2,7] [] [] t61497 = true := by
  dsimp only [t61497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99721_ok]
  decide +kernel
def t61496 : CertTree := (.conflictDup 1 3 8 10)
theorem t61496_ok : checkTreeNode 11 72 9 [3,1,8,5,0,6,0,0,2,7] [] [] t61496 = true := by
  decide +kernel
def t61495 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t61495_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,0,0,2,7] [8] [] t61495 = true := by
  decide +kernel
def t61494 : CertTree := (.advance 7 9 t99720)
theorem t61494_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,0,7,2,8] [] [] t61494 = true := by
  dsimp only [t61494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99720_ok]
  decide +kernel
def t61493 : CertTree := (.dual 10002 [(417,p 0x54a5245290294722314824418820c2),(1250,p 0x2a529229481a314824418820c2),(2500,p 0xa528294a)] [])
theorem t61493_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,8,7,2,0] [] [] t61493 = true := by
  decide +kernel
def t61492 : CertTree := (.advance 7 9 t99719)
theorem t61492_ok : checkTreeNode 11 72 9 [3,1,0,5,8,6,0,7,2,0] [] [] t61492 = true := by
  dsimp only [t61492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99719_ok]
  decide +kernel
def t61491 : CertTree := (.conflictDup 1 3 7 9)
theorem t61491_ok : checkTreeNode 11 72 9 [3,1,8,5,0,6,0,7,2,0] [] [] t61491 = true := by
  decide +kernel
def t61490 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t61490_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,0,7,2,0] [8] [] t61490 = true := by
  decide +kernel
def t61489 : CertTree := (.branch false t99715 [(2,t99716),(4,t99717),(7,t99718)])
theorem t61489_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,7,0,2,8] [] [] t61489 = true := by
  dsimp only [t61489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99715_ok,t99716_ok,t99717_ok,t99718_ok]
  decide +kernel
def t61488 : CertTree := (.dual 10002 [(417,p 0x54a5245290294722314824418820c2),(1250,p 0x2a529229481a314824418820c2),(2500,p 0xa528294a)] [])
theorem t61488_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,7,8,2,0] [] [] t61488 = true := by
  decide +kernel
def t61487 : CertTree := (.conflictDup 3 5 5 7)
theorem t61487_ok : checkTreeNode 11 72 9 [3,1,0,5,8,6,7,0,2,0] [] [] t61487 = true := by
  decide +kernel
def t61486 : CertTree := (.conflictDup 2 4 5 7)
theorem t61486_ok : checkTreeNode 11 72 9 [3,1,8,5,0,6,7,0,2,0] [] [] t61486 = true := by
  decide +kernel
def t61485 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t61485_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,7,0,2,0] [8] [] t61485 = true := by
  decide +kernel
def t61484 : CertTree := (.branch false t99711 [(2,t99712),(6,t99713),(7,t99714)])
theorem t61484_ok : checkTreeNode 11 72 9 [3,1,0,5,7,6,0,0,2,8] [] [] t61484 = true := by
  dsimp only [t61484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99711_ok,t99712_ok,t99713_ok,t99714_ok]
  decide +kernel
def t61483 : CertTree := (.branch false t99707 [(2,t99708),(6,t99709),(9,t99710)])
theorem t61483_ok : checkTreeNode 11 72 9 [3,1,0,5,7,6,0,8,2,0] [] [] t61483 = true := by
  dsimp only [t61483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99707_ok,t99708_ok,t99709_ok,t99710_ok]
  decide +kernel
def t61482 : CertTree := (.branch false t99703 [(2,t99704),(7,t99705),(9,t99706)])
theorem t61482_ok : checkTreeNode 11 72 9 [3,1,0,5,7,6,8,0,2,0] [] [] t61482 = true := by
  dsimp only [t61482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99703_ok,t99704_ok,t99705_ok,t99706_ok]
  decide +kernel
def t61481 : CertTree := (.conflictDup 2 4 4 6)
theorem t61481_ok : checkTreeNode 11 72 9 [3,1,8,5,7,6,0,0,2,0] [] [] t61481 = true := by
  decide +kernel
def t61480 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t61480_ok : checkTreeNode 11 72 9 [3,1,0,5,7,6,0,0,2,0] [8] [] t61480 = true := by
  decide +kernel
def t61479 : CertTree := (.advance 8 10 t99702)
theorem t61479_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,0,8,2,7] [] [] t61479 = true := by
  dsimp only [t61479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99702_ok]
  decide +kernel
def t61478 : CertTree := (.advance 8 10 t99701)
theorem t61478_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,8,0,2,7] [] [] t61478 = true := by
  dsimp only [t61478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99701_ok]
  decide +kernel
def t61477 : CertTree := (.advance 8 10 t99700)
theorem t61477_ok : checkTreeNode 11 72 9 [3,1,0,5,6,8,0,0,2,7] [] [] t61477 = true := by
  dsimp only [t61477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99700_ok]
  decide +kernel
def t61476 : CertTree := (.conflictDup 1 3 8 10)
theorem t61476_ok : checkTreeNode 11 72 9 [3,1,8,5,6,0,0,0,2,7] [] [] t61476 = true := by
  decide +kernel
def t61475 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t61475_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,0,0,2,7] [8] [] t61475 = true := by
  decide +kernel
def t61474 : CertTree := (.dual 10000 [(1111,p 0x133c631431882c518828c2),(5556,p 0x1e318c)] [])
theorem t61474_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,0,7,2,8] [] [] t61474 = true := by
  decide +kernel
def t61473 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c731439882c518828c2),(1111,p 0x54a524318c),(1667,p 0x2a5292)] [])
theorem t61473_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,8,7,2,0] [] [] t61473 = true := by
  decide +kernel
def t61472 : CertTree := (.advance 7 9 t99699)
theorem t61472_ok : checkTreeNode 11 72 9 [3,1,0,5,6,8,0,7,2,0] [] [] t61472 = true := by
  dsimp only [t61472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99699_ok]
  decide +kernel
def t61471 : CertTree := (.conflictDup 1 3 7 9)
theorem t61471_ok : checkTreeNode 11 72 9 [3,1,8,5,6,0,0,7,2,0] [] [] t61471 = true := by
  decide +kernel
def t61470 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t61470_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,0,7,2,0] [8] [] t61470 = true := by
  decide +kernel
def t61469 : CertTree := (.branch false t99695 [(2,t99696),(5,t99697),(7,t99698)])
theorem t61469_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,7,0,2,8] [] [] t61469 = true := by
  dsimp only [t61469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99695_ok,t99696_ok,t99697_ok,t99698_ok]
  decide +kernel
def t61468 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c731439882c518828c2),(1111,p 0x54a524318c),(1667,p 0x2a5292)] [])
theorem t61468_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,7,8,2,0] [] [] t61468 = true := by
  decide +kernel
def t61467 : CertTree := (.branch false t99691 [(2,t99692),(7,t99693),(9,t99694)])
theorem t61467_ok : checkTreeNode 11 72 9 [3,1,0,5,6,8,7,0,2,0] [] [] t61467 = true := by
  dsimp only [t61467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99691_ok,t99692_ok,t99693_ok,t99694_ok]
  decide +kernel
def t61466 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t61466_ok : checkTreeNode 11 72 9 [3,1,8,5,6,0,7,0,2,0] [] [] t61466 = true := by
  decide +kernel
def t61465 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t61465_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,7,0,2,0] [8] [] t61465 = true := by
  decide +kernel
def t61464 : CertTree := (.branch false t99687 [(2,t99688),(6,t99689),(7,t99690)])
theorem t61464_ok : checkTreeNode 11 72 9 [3,1,0,5,6,7,0,0,2,8] [] [] t61464 = true := by
  dsimp only [t61464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99687_ok,t99688_ok,t99689_ok,t99690_ok]
  decide +kernel
def t61463 : CertTree := (.branch false t99683 [(2,t99684),(6,t99685),(9,t99686)])
theorem t61463_ok : checkTreeNode 11 72 9 [3,1,0,5,6,7,0,8,2,0] [] [] t61463 = true := by
  dsimp only [t61463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99683_ok,t99684_ok,t99685_ok,t99686_ok]
  decide +kernel
def t61462 : CertTree := (.branch false t99679 [(2,t99680),(7,t99681),(9,t99682)])
theorem t61462_ok : checkTreeNode 11 72 9 [3,1,0,5,6,7,8,0,2,0] [] [] t61462 = true := by
  dsimp only [t61462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99679_ok,t99680_ok,t99681_ok,t99682_ok]
  decide +kernel
def t61461 : CertTree := (.conflictDup 2 4 4 6)
theorem t61461_ok : checkTreeNode 11 72 9 [3,1,8,5,6,7,0,0,2,0] [] [] t61461 = true := by
  decide +kernel
def t61460 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t61460_ok : checkTreeNode 11 72 9 [3,1,0,5,6,7,0,0,2,0] [8] [] t61460 = true := by
  decide +kernel
def t31373 : CertTree := (.dual 10002 [(1667,p 0x2679a294824418820c2),(3333,p 0x79a294a),(1667,p 0x1a294a)] [])
theorem t31373_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,0,6,2,7] [] [] t31373 = true := by
  decide +kernel
def t31372 : CertTree := (.dual 10002 [(1000,p 0x15294914a40a51c99e314824418820c2),(667,p 0x15294914a40a51c89a294824418820c2),(333,p 0x1529491a294a),(2667,p 0xa528294a)] [])
theorem t31372_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,7,6,2,0] [] [] t31372 = true := by
  decide +kernel
def t31371 : CertTree := (.advance 7 9 t61516)
theorem t31371_ok : checkTreeNode 11 72 8 [3,1,0,5,0,7,0,6,2,0] [] [] t31371 = true := by
  dsimp only [t31371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61516_ok]
  decide +kernel
def t31370 : CertTree := (.advance 7 9 t61515)
theorem t31370_ok : checkTreeNode 11 72 8 [3,1,0,5,7,0,0,6,2,0] [] [] t31370 = true := by
  dsimp only [t31370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61515_ok]
  decide +kernel
def t31369 : CertTree := (.conflictDup 1 3 7 9)
theorem t31369_ok : checkTreeNode 11 72 8 [3,1,7,5,0,0,0,6,2,0] [] [] t31369 = true := by
  decide +kernel
def t31368 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t31368_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,0,6,2,0] [7] [] t31368 = true := by
  decide +kernel
def t31367 : CertTree := (.branch false t61510 [(2,t61511),(4,t61512),(5,t61513),(7,t61514)])
theorem t31367_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,6,0,2,7] [] [] t31367 = true := by
  dsimp only [t31367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61510_ok,t61511_ok,t61512_ok,t61513_ok,t61514_ok]
  decide +kernel
def t31366 : CertTree := (.dual 10002 [(1000,p 0x15294914a40a51c99e314824418820c2),(667,p 0x15294914a40a51c89a294824418820c2),(333,p 0x1529491a294a),(2667,p 0xa528294a)] [])
theorem t31366_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,6,7,2,0] [] [] t31366 = true := by
  decide +kernel
def t31365 : CertTree := (.branch false t61505 [(2,t61506),(4,t61507),(7,t61508),(9,t61509)])
theorem t31365_ok : checkTreeNode 11 72 8 [3,1,0,5,0,7,6,0,2,0] [] [] t31365 = true := by
  dsimp only [t31365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61505_ok,t61506_ok,t61507_ok,t61508_ok,t61509_ok]
  decide +kernel
def t31364 : CertTree := (.branch false t61500 [(2,t61501),(5,t61502),(7,t61503),(9,t61504)])
theorem t31364_ok : checkTreeNode 11 72 8 [3,1,0,5,7,0,6,0,2,0] [] [] t31364 = true := by
  dsimp only [t31364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61500_ok,t61501_ok,t61502_ok,t61503_ok,t61504_ok]
  decide +kernel
def t31363 : CertTree := (.dual 30 [(1,p 0x1529492a520e5511ca40c51852882942),(2,p 0x54a524a9483913c62902946),(2,p 0xa94a48a42079a2948),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t31363_ok : checkTreeNode 11 72 8 [3,1,7,5,0,0,6,0,2,0] [] [] t31363 = true := by
  decide +kernel
def t31362 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t31362_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,6,0,2,0] [7] [] t31362 = true := by
  decide +kernel
def t31361 : CertTree := (.branch false t61495 [(2,t61496),(4,t61497),(6,t61498),(7,t61499)])
theorem t31361_ok : checkTreeNode 11 72 8 [3,1,0,5,0,6,0,0,2,7] [] [] t31361 = true := by
  dsimp only [t31361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61495_ok,t61496_ok,t61497_ok,t61498_ok,t61499_ok]
  decide +kernel
def t31360 : CertTree := (.branch false t61490 [(2,t61491),(4,t61492),(6,t61493),(9,t61494)])
theorem t31360_ok : checkTreeNode 11 72 8 [3,1,0,5,0,6,0,7,2,0] [] [] t31360 = true := by
  dsimp only [t31360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61490_ok,t61491_ok,t61492_ok,t61493_ok,t61494_ok]
  decide +kernel
def t31359 : CertTree := (.branch false t61485 [(2,t61486),(4,t61487),(7,t61488),(9,t61489)])
theorem t31359_ok : checkTreeNode 11 72 8 [3,1,0,5,0,6,7,0,2,0] [] [] t31359 = true := by
  dsimp only [t31359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61485_ok,t61486_ok,t61487_ok,t61488_ok,t61489_ok]
  decide +kernel
def t31358 : CertTree := (.branch false t61480 [(2,t61481),(6,t61482),(7,t61483),(9,t61484)])
theorem t31358_ok : checkTreeNode 11 72 8 [3,1,0,5,7,6,0,0,2,0] [] [] t31358 = true := by
  dsimp only [t31358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61480_ok,t61481_ok,t61482_ok,t61483_ok,t61484_ok]
  decide +kernel
def t31357 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t31357_ok : checkTreeNode 11 72 8 [3,1,7,5,0,6,0,0,2,0] [] [] t31357 = true := by
  decide +kernel
def t31356 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t31356_ok : checkTreeNode 11 72 8 [3,1,0,5,0,6,0,0,2,0] [7] [] t31356 = true := by
  decide +kernel
def t31355 : CertTree := (.branch false t61475 [(2,t61476),(5,t61477),(6,t61478),(7,t61479)])
theorem t31355_ok : checkTreeNode 11 72 8 [3,1,0,5,6,0,0,0,2,7] [] [] t31355 = true := by
  dsimp only [t31355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61475_ok,t61476_ok,t61477_ok,t61478_ok,t61479_ok]
  decide +kernel
def t31354 : CertTree := (.branch false t61470 [(2,t61471),(5,t61472),(6,t61473),(9,t61474)])
theorem t31354_ok : checkTreeNode 11 72 8 [3,1,0,5,6,0,0,7,2,0] [] [] t31354 = true := by
  dsimp only [t31354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61470_ok,t61471_ok,t61472_ok,t61473_ok,t61474_ok]
  decide +kernel
def t31353 : CertTree := (.branch false t61465 [(2,t61466),(5,t61467),(7,t61468),(9,t61469)])
theorem t31353_ok : checkTreeNode 11 72 8 [3,1,0,5,6,0,7,0,2,0] [] [] t31353 = true := by
  dsimp only [t31353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61465_ok,t61466_ok,t61467_ok,t61468_ok,t61469_ok]
  decide +kernel
def t31352 : CertTree := (.branch false t61460 [(2,t61461),(6,t61462),(7,t61463),(9,t61464)])
theorem t31352_ok : checkTreeNode 11 72 8 [3,1,0,5,6,7,0,0,2,0] [] [] t31352 = true := by
  dsimp only [t31352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61460_ok,t61461_ok,t61462_ok,t61463_ok,t61464_ok]
  decide +kernel
def t31351 : CertTree := (.conflictDup 0 3 3 5)
theorem t31351_ok : checkTreeNode 11 72 8 [3,1,7,5,6,0,0,0,2,0] [] [] t31351 = true := by
  decide +kernel
def t31350 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t31350_ok : checkTreeNode 11 72 8 [3,1,0,5,6,0,0,0,2,0] [7] [] t31350 = true := by
  decide +kernel
def t13184 : CertTree := (.branch false t31368 [(2,t31369),(4,t31370),(5,t31371),(6,t31372),(9,t31373)])
theorem t13184_ok : checkTreeNode 11 72 7 [3,1,0,5,0,0,0,6,2,0] [] [] t13184 = true := by
  dsimp only [t13184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31368_ok,t31369_ok,t31370_ok,t31371_ok,t31372_ok,t31373_ok]
  decide +kernel
def t13183 : CertTree := (.branch false t31362 [(2,t31363),(4,t31364),(5,t31365),(7,t31366),(9,t31367)])
theorem t13183_ok : checkTreeNode 11 72 7 [3,1,0,5,0,0,6,0,2,0] [] [] t13183 = true := by
  dsimp only [t13183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31362_ok,t31363_ok,t31364_ok,t31365_ok,t31366_ok,t31367_ok]
  decide +kernel
def t13182 : CertTree := (.branch false t31356 [(2,t31357),(4,t31358),(6,t31359),(7,t31360),(9,t31361)])
theorem t13182_ok : checkTreeNode 11 72 7 [3,1,0,5,0,6,0,0,2,0] [] [] t13182 = true := by
  dsimp only [t13182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31356_ok,t31357_ok,t31358_ok,t31359_ok,t31360_ok,t31361_ok]
  decide +kernel
def t13181 : CertTree := (.branch false t31350 [(2,t31351),(5,t31352),(6,t31353),(7,t31354),(9,t31355)])
theorem t13181_ok : checkTreeNode 11 72 7 [3,1,0,5,6,0,0,0,2,0] [] [] t13181 = true := by
  dsimp only [t13181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31350_ok,t31351_ok,t31352_ok,t31353_ok,t31354_ok,t31355_ok]
  decide +kernel
end Pure11L72
