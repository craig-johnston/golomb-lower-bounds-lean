import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207608 : CertTree := (.conflictDup 0 3 7 9)
theorem t207608_ok : checkTreeNode 11 72 14 [1,2,13,4,6,8,11,9,7,5] [] [] t207608 = true := by
  decide +kernel
def t207607 : CertTree := (.dual 11 [(1,p 0x34618828c2)] [])
theorem t207607_ok : checkTreeNode 11 72 14 [1,2,0,4,6,8,11,9,7,5] [13] [] t207607 = true := by
  decide +kernel
def t207606 : CertTree := (.conflictDup 0 4 6 9)
theorem t207606_ok : checkTreeNode 11 72 14 [1,2,13,4,10,9,8,7,5,6] [] [] t207606 = true := by
  decide +kernel
def t207605 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207605_ok : checkTreeNode 11 72 14 [1,2,0,4,10,9,8,7,5,6] [13] [] t207605 = true := by
  decide +kernel
def t207604 : CertTree := (.conflictDup 0 4 7 10)
theorem t207604_ok : checkTreeNode 11 72 14 [1,2,13,4,8,10,7,9,5,6] [] [] t207604 = true := by
  decide +kernel
def t207603 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t207603_ok : checkTreeNode 11 72 14 [1,2,0,4,8,10,7,9,5,6] [13] [] t207603 = true := by
  decide +kernel
def t183241 : CertTree := (.branch false t207607 [(2,t207608)])
theorem t183241_ok : checkTreeNode 11 72 13 [1,2,0,4,6,8,11,9,7,5] [] [] t183241 = true := by
  dsimp only [t183241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207607_ok,t207608_ok]
  decide +kernel
def t183240 : CertTree := (.branch false t207605 [(2,t207606)])
theorem t183240_ok : checkTreeNode 11 72 13 [1,2,0,4,10,9,8,7,5,6] [] [] t183240 = true := by
  dsimp only [t183240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207605_ok,t207606_ok]
  decide +kernel
def t183239 : CertTree := (.branch false t207603 [(2,t207604)])
theorem t183239_ok : checkTreeNode 11 72 13 [1,2,0,4,8,10,7,9,5,6] [] [] t183239 = true := by
  dsimp only [t183239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207603_ok,t207604_ok]
  decide +kernel
def t150483 : CertTree := (.conflictDup 1 4 7 9)
theorem t150483_ok : checkTreeNode 11 72 12 [1,2,11,4,9,6,8,10,7,5] [] [] t150483 = true := by
  decide +kernel
def t150482 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t150482_ok : checkTreeNode 11 72 12 [1,2,0,4,9,6,8,10,7,5] [11] [] t150482 = true := by
  decide +kernel
def t150481 : CertTree := (.conflictDup 2 4 8 10)
theorem t150481_ok : checkTreeNode 11 72 12 [1,2,11,4,8,6,7,9,10,5] [] [] t150481 = true := by
  decide +kernel
def t150480 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t150480_ok : checkTreeNode 11 72 12 [1,2,0,4,8,6,7,9,10,5] [11] [] t150480 = true := by
  decide +kernel
def t150479 : CertTree := (.conflictDup 5 7 7 10)
theorem t150479_ok : checkTreeNode 11 72 12 [1,2,0,4,6,11,9,8,7,5] [] [] t150479 = true := by
  decide +kernel
def t150478 : CertTree := (.conflictDup 2 4 7 9)
theorem t150478_ok : checkTreeNode 11 72 12 [1,2,11,4,6,0,9,8,7,5] [] [] t150478 = true := by
  decide +kernel
def t150477 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t150477_ok : checkTreeNode 11 72 12 [1,2,0,4,6,0,9,8,7,5] [11] [] t150477 = true := by
  decide +kernel
def t150476 : CertTree := (.conflictDup 3 6 7 10)
theorem t150476_ok : checkTreeNode 11 72 12 [1,2,0,4,6,11,8,9,7,5] [] [] t150476 = true := by
  decide +kernel
def t150475 : CertTree := (.conflictDup 2 5 7 10)
theorem t150475_ok : checkTreeNode 11 72 12 [1,2,11,4,6,0,8,9,7,5] [] [] t150475 = true := by
  decide +kernel
def t150474 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t150474_ok : checkTreeNode 11 72 12 [1,2,0,4,6,0,8,9,7,5] [11] [] t150474 = true := by
  decide +kernel
def t150473 : CertTree := (.conflictDup 4 7 7 10)
theorem t150473_ok : checkTreeNode 11 72 12 [1,2,0,4,6,9,8,11,7,5] [] [] t150473 = true := by
  decide +kernel
def t150472 : CertTree := (.conflictDup 1 4 5 7)
theorem t150472_ok : checkTreeNode 11 72 12 [1,2,11,4,6,9,8,0,7,5] [] [] t150472 = true := by
  decide +kernel
def t150471 : CertTree := (.dual 10 [(1,p 0x152907108308414420834518828c2),(1,p 0x4210)] [])
theorem t150471_ok : checkTreeNode 11 72 12 [1,2,0,4,6,9,8,0,7,5] [11] [] t150471 = true := by
  decide +kernel
def t150470 : CertTree := (.advance 8 10 t183241)
theorem t150470_ok : checkTreeNode 11 72 12 [1,2,0,4,6,8,11,9,7,5] [] [] t150470 = true := by
  dsimp only [t150470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183241_ok]
  decide +kernel
def t150469 : CertTree := (.conflictDup 2 5 7 10)
theorem t150469_ok : checkTreeNode 11 72 12 [1,2,11,4,6,8,0,9,7,5] [] [] t150469 = true := by
  decide +kernel
def t150468 : CertTree := (.dual 10 [(1,p 0x4c739839ca34518828c2),(5,p 0x39ce)] [])
theorem t150468_ok : checkTreeNode 11 72 12 [1,2,0,4,6,8,0,9,7,5] [11] [] t150468 = true := by
  decide +kernel
def t150467 : CertTree := (.conflictDup 4 7 7 10)
theorem t150467_ok : checkTreeNode 11 72 12 [1,2,0,4,6,8,9,11,7,5] [] [] t150467 = true := by
  decide +kernel
def t150466 : CertTree := (.conflictDup 1 4 5 7)
theorem t150466_ok : checkTreeNode 11 72 12 [1,2,11,4,6,8,9,0,7,5] [] [] t150466 = true := by
  decide +kernel
def t150465 : CertTree := (.dual 10 [(1,p 0x152907108308414420834518828c2),(1,p 0x4210)] [])
theorem t150465_ok : checkTreeNode 11 72 12 [1,2,0,4,6,8,9,0,7,5] [11] [] t150465 = true := by
  decide +kernel
def t150464 : CertTree := (.conflictDup 5 7 7 10)
theorem t150464_ok : checkTreeNode 11 72 12 [1,2,0,4,6,11,9,7,8,5] [] [] t150464 = true := by
  decide +kernel
def t150463 : CertTree := (.conflictDup 1 3 8 10)
theorem t150463_ok : checkTreeNode 11 72 12 [1,2,11,4,6,0,9,7,8,5] [] [] t150463 = true := by
  decide +kernel
def t150462 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t150462_ok : checkTreeNode 11 72 12 [1,2,0,4,6,0,9,7,8,5] [11] [] t150462 = true := by
  decide +kernel
def t150461 : CertTree := (.conflictDup 3 6 7 10)
theorem t150461_ok : checkTreeNode 11 72 12 [1,2,0,4,6,11,8,7,9,5] [] [] t150461 = true := by
  decide +kernel
def t150460 : CertTree := (.conflictDup 0 3 8 10)
theorem t150460_ok : checkTreeNode 11 72 12 [1,2,11,4,6,0,8,7,9,5] [] [] t150460 = true := by
  decide +kernel
def t150459 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t150459_ok : checkTreeNode 11 72 12 [1,2,0,4,6,0,8,7,9,5] [11] [] t150459 = true := by
  decide +kernel
def t150458 : CertTree := (.conflictDup 6 8 8 10)
theorem t150458_ok : checkTreeNode 11 72 12 [1,2,0,4,6,8,9,7,11,5] [] [] t150458 = true := by
  decide +kernel
def t150457 : CertTree := (.conflictDup 0 5 5 8)
theorem t150457_ok : checkTreeNode 11 72 12 [1,2,11,4,6,8,9,7,0,5] [] [] t150457 = true := by
  decide +kernel
def t150456 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t150456_ok : checkTreeNode 11 72 12 [1,2,0,4,6,8,9,7,0,5] [11] [] t150456 = true := by
  decide +kernel
def t150455 : CertTree := (.conflictDup 4 6 7 9)
theorem t150455_ok : checkTreeNode 11 72 12 [1,2,0,4,6,11,7,9,8,5] [] [] t150455 = true := by
  decide +kernel
def t150454 : CertTree := (.conflictDup 1 3 8 10)
theorem t150454_ok : checkTreeNode 11 72 12 [1,2,11,4,6,0,7,9,8,5] [] [] t150454 = true := by
  decide +kernel
def t150453 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t150453_ok : checkTreeNode 11 72 12 [1,2,0,4,6,0,7,9,8,5] [11] [] t150453 = true := by
  decide +kernel
def t150452 : CertTree := (.conflictDup 3 6 7 9)
theorem t150452_ok : checkTreeNode 11 72 12 [1,2,0,4,6,9,7,11,8,5] [] [] t150452 = true := by
  decide +kernel
def t150451 : CertTree := (.conflictDup 1 3 8 10)
theorem t150451_ok : checkTreeNode 11 72 12 [1,2,11,4,6,9,7,0,8,5] [] [] t150451 = true := by
  decide +kernel
def t150450 : CertTree := (.dual 33 [(1,p 0x15290714830a41452083c618830c2),(2,p 0x152907108308414420834518828c2)] [])
theorem t150450_ok : checkTreeNode 11 72 12 [1,2,0,4,6,9,7,0,8,5] [11] [] t150450 = true := by
  decide +kernel
def t150449 : CertTree := (.conflictDup 4 6 7 9)
theorem t150449_ok : checkTreeNode 11 72 12 [1,2,0,4,6,11,7,8,9,5] [] [] t150449 = true := by
  decide +kernel
def t150448 : CertTree := (.conflictDup 0 3 8 10)
theorem t150448_ok : checkTreeNode 11 72 12 [1,2,11,4,6,0,7,8,9,5] [] [] t150448 = true := by
  decide +kernel
def t150447 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t150447_ok : checkTreeNode 11 72 12 [1,2,0,4,6,0,7,8,9,5] [11] [] t150447 = true := by
  decide +kernel
def t150446 : CertTree := (.conflictDup 6 8 8 10)
theorem t150446_ok : checkTreeNode 11 72 12 [1,2,0,4,6,8,7,9,11,5] [] [] t150446 = true := by
  decide +kernel
def t150445 : CertTree := (.conflictDup 0 5 5 8)
theorem t150445_ok : checkTreeNode 11 72 12 [1,2,11,4,6,8,7,9,0,5] [] [] t150445 = true := by
  decide +kernel
def t150444 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t150444_ok : checkTreeNode 11 72 12 [1,2,0,4,6,8,7,9,0,5] [11] [] t150444 = true := by
  decide +kernel
def t150443 : CertTree := (.conflictDup 3 7 7 10)
theorem t150443_ok : checkTreeNode 11 72 12 [1,2,0,4,6,7,8,11,9,5] [] [] t150443 = true := by
  decide +kernel
def t150442 : CertTree := (.conflictDup 0 3 8 10)
theorem t150442_ok : checkTreeNode 11 72 12 [1,2,11,4,6,7,8,0,9,5] [] [] t150442 = true := by
  decide +kernel
def t150441 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150441_ok : checkTreeNode 11 72 12 [1,2,0,4,6,7,8,0,9,5] [11] [] t150441 = true := by
  decide +kernel
def t150440 : CertTree := (.advance 7 9 t183240)
theorem t150440_ok : checkTreeNode 11 72 12 [1,2,0,4,10,9,8,7,5,6] [] [] t150440 = true := by
  dsimp only [t150440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183240_ok]
  decide +kernel
def t150439 : CertTree := (.advance 3 5 t183239)
theorem t150439_ok : checkTreeNode 11 72 12 [1,2,0,4,8,10,7,9,5,6] [] [] t150439 = true := by
  dsimp only [t150439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183239_ok]
  decide +kernel
def t111497 : CertTree := (.conflictDup 4 6 7 9)
theorem t111497_ok : checkTreeNode 11 72 11 [1,2,0,4,10,6,8,9,7,5] [] [] t111497 = true := by
  decide +kernel
def t111496 : CertTree := (.conflictDup 1 3 8 10)
theorem t111496_ok : checkTreeNode 11 72 11 [1,2,10,4,0,6,8,9,7,5] [] [] t111496 = true := by
  decide +kernel
def t111495 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t111495_ok : checkTreeNode 11 72 11 [1,2,0,4,0,6,8,9,7,5] [10] [] t111495 = true := by
  decide +kernel
def t111494 : CertTree := (.branch false t150482 [(2,t150483)])
theorem t111494_ok : checkTreeNode 11 72 11 [1,2,0,4,9,6,8,10,7,5] [] [] t111494 = true := by
  dsimp only [t111494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150482_ok,t150483_ok]
  decide +kernel
def t111493 : CertTree := (.conflictDup 1 3 8 10)
theorem t111493_ok : checkTreeNode 11 72 11 [1,2,10,4,9,6,8,0,7,5] [] [] t111493 = true := by
  decide +kernel
def t111492 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t111492_ok : checkTreeNode 11 72 11 [1,2,0,4,9,6,8,0,7,5] [10] [] t111492 = true := by
  decide +kernel
def t111491 : CertTree := (.conflictDup 5 7 8 10)
theorem t111491_ok : checkTreeNode 11 72 11 [1,2,0,4,8,6,9,7,10,5] [] [] t111491 = true := by
  decide +kernel
def t111490 : CertTree := (.conflictDup 1 4 6 8)
theorem t111490_ok : checkTreeNode 11 72 11 [1,2,10,4,8,6,9,7,0,5] [] [] t111490 = true := by
  decide +kernel
def t111489 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111489_ok : checkTreeNode 11 72 11 [1,2,0,4,8,6,9,7,0,5] [10] [] t111489 = true := by
  decide +kernel
def t111488 : CertTree := (.conflictDup 3 5 8 10)
theorem t111488_ok : checkTreeNode 11 72 11 [1,2,0,4,10,6,7,8,9,5] [] [] t111488 = true := by
  decide +kernel
def t111487 : CertTree := (.conflictDup 2 4 8 10)
theorem t111487_ok : checkTreeNode 11 72 11 [1,2,10,4,0,6,7,8,9,5] [] [] t111487 = true := by
  decide +kernel
def t111486 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111486_ok : checkTreeNode 11 72 11 [1,2,0,4,0,6,7,8,9,5] [10] [] t111486 = true := by
  decide +kernel
def t111485 : CertTree := (.branch false t150480 [(2,t150481)])
theorem t111485_ok : checkTreeNode 11 72 11 [1,2,0,4,8,6,7,9,10,5] [] [] t111485 = true := by
  dsimp only [t111485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150480_ok,t150481_ok]
  decide +kernel
def t111484 : CertTree := (.conflictDup 1 4 6 8)
theorem t111484_ok : checkTreeNode 11 72 11 [1,2,10,4,8,6,7,9,0,5] [] [] t111484 = true := by
  decide +kernel
def t111483 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111483_ok : checkTreeNode 11 72 11 [1,2,0,4,8,6,7,9,0,5] [10] [] t111483 = true := by
  decide +kernel
def t111482 : CertTree := (.branch false t150477 [(2,t150478),(5,t150479)])
theorem t111482_ok : checkTreeNode 11 72 11 [1,2,0,4,6,0,9,8,7,5] [] [] t111482 = true := by
  dsimp only [t111482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150477_ok,t150478_ok,t150479_ok]
  decide +kernel
def t111481 : CertTree := (.branch false t150474 [(2,t150475),(5,t150476)])
theorem t111481_ok : checkTreeNode 11 72 11 [1,2,0,4,6,0,8,9,7,5] [] [] t111481 = true := by
  dsimp only [t111481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150474_ok,t150475_ok,t150476_ok]
  decide +kernel
def t111480 : CertTree := (.branch false t150471 [(2,t150472),(7,t150473)])
theorem t111480_ok : checkTreeNode 11 72 11 [1,2,0,4,6,9,8,0,7,5] [] [] t111480 = true := by
  dsimp only [t111480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150471_ok,t150472_ok,t150473_ok]
  decide +kernel
def t111479 : CertTree := (.branch false t150468 [(2,t150469),(6,t150470)])
theorem t111479_ok : checkTreeNode 11 72 11 [1,2,0,4,6,8,0,9,7,5] [] [] t111479 = true := by
  dsimp only [t111479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150468_ok,t150469_ok,t150470_ok]
  decide +kernel
def t111478 : CertTree := (.branch false t150465 [(2,t150466),(7,t150467)])
theorem t111478_ok : checkTreeNode 11 72 11 [1,2,0,4,6,8,9,0,7,5] [] [] t111478 = true := by
  dsimp only [t111478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150465_ok,t150466_ok,t150467_ok]
  decide +kernel
def t111477 : CertTree := (.branch false t150462 [(2,t150463),(5,t150464)])
theorem t111477_ok : checkTreeNode 11 72 11 [1,2,0,4,6,0,9,7,8,5] [] [] t111477 = true := by
  dsimp only [t111477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150462_ok,t150463_ok,t150464_ok]
  decide +kernel
def t111476 : CertTree := (.branch false t150459 [(2,t150460),(5,t150461)])
theorem t111476_ok : checkTreeNode 11 72 11 [1,2,0,4,6,0,8,7,9,5] [] [] t111476 = true := by
  dsimp only [t111476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150459_ok,t150460_ok,t150461_ok]
  decide +kernel
def t111475 : CertTree := (.branch false t150456 [(2,t150457),(8,t150458)])
theorem t111475_ok : checkTreeNode 11 72 11 [1,2,0,4,6,8,9,7,0,5] [] [] t111475 = true := by
  dsimp only [t111475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150456_ok,t150457_ok,t150458_ok]
  decide +kernel
def t111474 : CertTree := (.branch false t150453 [(2,t150454),(5,t150455)])
theorem t111474_ok : checkTreeNode 11 72 11 [1,2,0,4,6,0,7,9,8,5] [] [] t111474 = true := by
  dsimp only [t111474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150453_ok,t150454_ok,t150455_ok]
  decide +kernel
def t111473 : CertTree := (.branch false t150450 [(2,t150451),(7,t150452)])
theorem t111473_ok : checkTreeNode 11 72 11 [1,2,0,4,6,9,7,0,8,5] [] [] t111473 = true := by
  dsimp only [t111473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150450_ok,t150451_ok,t150452_ok]
  decide +kernel
def t111472 : CertTree := (.branch false t150447 [(2,t150448),(5,t150449)])
theorem t111472_ok : checkTreeNode 11 72 11 [1,2,0,4,6,0,7,8,9,5] [] [] t111472 = true := by
  dsimp only [t111472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150447_ok,t150448_ok,t150449_ok]
  decide +kernel
def t111471 : CertTree := (.branch false t150444 [(2,t150445),(8,t150446)])
theorem t111471_ok : checkTreeNode 11 72 11 [1,2,0,4,6,8,7,9,0,5] [] [] t111471 = true := by
  dsimp only [t111471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150444_ok,t150445_ok,t150446_ok]
  decide +kernel
def t111470 : CertTree := (.branch false t150441 [(2,t150442),(7,t150443)])
theorem t111470_ok : checkTreeNode 11 72 11 [1,2,0,4,6,7,8,0,9,5] [] [] t111470 = true := by
  dsimp only [t111470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150441_ok,t150442_ok,t150443_ok]
  decide +kernel
def t111469 : CertTree := (.advance 8 10 t150440)
theorem t111469_ok : checkTreeNode 11 72 11 [1,2,0,4,10,9,8,7,5,6] [] [] t111469 = true := by
  dsimp only [t111469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150440_ok]
  decide +kernel
def t111468 : CertTree := (.conflictDup 1 3 7 9)
theorem t111468_ok : checkTreeNode 11 72 11 [1,2,10,4,0,9,8,7,5,6] [] [] t111468 = true := by
  decide +kernel
def t111467 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111467_ok : checkTreeNode 11 72 11 [1,2,0,4,0,9,8,7,5,6] [10] [] t111467 = true := by
  decide +kernel
def t111466 : CertTree := (.conflictDup 5 7 7 10)
theorem t111466_ok : checkTreeNode 11 72 11 [1,2,0,4,9,10,8,7,5,6] [] [] t111466 = true := by
  decide +kernel
def t111465 : CertTree := (.conflictDup 1 3 7 9)
theorem t111465_ok : checkTreeNode 11 72 11 [1,2,10,4,9,0,8,7,5,6] [] [] t111465 = true := by
  decide +kernel
def t111464 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111464_ok : checkTreeNode 11 72 11 [1,2,0,4,9,0,8,7,5,6] [10] [] t111464 = true := by
  decide +kernel
def t111463 : CertTree := (.conflictDup 4 6 7 10)
theorem t111463_ok : checkTreeNode 11 72 11 [1,2,0,4,10,8,9,7,5,6] [] [] t111463 = true := by
  decide +kernel
def t111462 : CertTree := (.conflictDup 1 3 7 9)
theorem t111462_ok : checkTreeNode 11 72 11 [1,2,10,4,0,8,9,7,5,6] [] [] t111462 = true := by
  decide +kernel
def t111461 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111461_ok : checkTreeNode 11 72 11 [1,2,0,4,0,8,9,7,5,6] [10] [] t111461 = true := by
  decide +kernel
def t111460 : CertTree := (.conflictDup 5 7 7 10)
theorem t111460_ok : checkTreeNode 11 72 11 [1,2,0,4,9,8,10,7,5,6] [] [] t111460 = true := by
  decide +kernel
def t111459 : CertTree := (.conflictDup 1 3 7 9)
theorem t111459_ok : checkTreeNode 11 72 11 [1,2,10,4,9,8,0,7,5,6] [] [] t111459 = true := by
  decide +kernel
def t111458 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2),(2,p 0x39ce)] [])
theorem t111458_ok : checkTreeNode 11 72 11 [1,2,0,4,9,8,0,7,5,6] [10] [] t111458 = true := by
  decide +kernel
def t111457 : CertTree := (.conflictDup 4 6 7 10)
theorem t111457_ok : checkTreeNode 11 72 11 [1,2,0,4,10,9,7,8,5,6] [] [] t111457 = true := by
  decide +kernel
def t111456 : CertTree := (.conflictDup 0 3 7 9)
theorem t111456_ok : checkTreeNode 11 72 11 [1,2,10,4,0,9,7,8,5,6] [] [] t111456 = true := by
  decide +kernel
def t111455 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111455_ok : checkTreeNode 11 72 11 [1,2,0,4,0,9,7,8,5,6] [10] [] t111455 = true := by
  decide +kernel
def t111454 : CertTree := (.conflictDup 3 5 7 9)
theorem t111454_ok : checkTreeNode 11 72 11 [1,2,0,4,10,8,7,9,5,6] [] [] t111454 = true := by
  decide +kernel
def t111453 : CertTree := (.conflictDup 2 4 7 9)
theorem t111453_ok : checkTreeNode 11 72 11 [1,2,10,4,0,8,7,9,5,6] [] [] t111453 = true := by
  decide +kernel
def t111452 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111452_ok : checkTreeNode 11 72 11 [1,2,0,4,0,8,7,9,5,6] [10] [] t111452 = true := by
  decide +kernel
def t111451 : CertTree := (.conflictDup 3 6 7 10)
theorem t111451_ok : checkTreeNode 11 72 11 [1,2,0,4,9,8,7,10,5,6] [] [] t111451 = true := by
  decide +kernel
def t111450 : CertTree := (.conflictDup 0 4 4 6)
theorem t111450_ok : checkTreeNode 11 72 11 [1,2,10,4,9,8,7,0,5,6] [] [] t111450 = true := by
  decide +kernel
def t111449 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t111449_ok : checkTreeNode 11 72 11 [1,2,0,4,9,8,7,0,5,6] [10] [] t111449 = true := by
  decide +kernel
def t111448 : CertTree := (.advance 8 10 t150439)
theorem t111448_ok : checkTreeNode 11 72 11 [1,2,0,4,8,10,7,9,5,6] [] [] t111448 = true := by
  dsimp only [t111448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150439_ok]
  decide +kernel
def t111447 : CertTree := (.conflictDup 2 4 7 9)
theorem t111447_ok : checkTreeNode 11 72 11 [1,2,10,4,8,0,7,9,5,6] [] [] t111447 = true := by
  decide +kernel
def t111446 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111446_ok : checkTreeNode 11 72 11 [1,2,0,4,8,0,7,9,5,6] [10] [] t111446 = true := by
  decide +kernel
def t111445 : CertTree := (.conflictDup 3 6 7 10)
theorem t111445_ok : checkTreeNode 11 72 11 [1,2,0,4,8,9,7,10,5,6] [] [] t111445 = true := by
  decide +kernel
def t111444 : CertTree := (.conflictDup 1 4 5 7)
theorem t111444_ok : checkTreeNode 11 72 11 [1,2,10,4,8,9,7,0,5,6] [] [] t111444 = true := by
  decide +kernel
def t111443 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t111443_ok : checkTreeNode 11 72 11 [1,2,0,4,8,9,7,0,5,6] [10] [] t111443 = true := by
  decide +kernel
def t111442 : CertTree := (.conflictDup 4 6 6 8)
theorem t111442_ok : checkTreeNode 11 72 11 [1,2,0,4,10,7,9,8,5,6] [] [] t111442 = true := by
  decide +kernel
def t111441 : CertTree := (.conflictDup 0 3 7 9)
theorem t111441_ok : checkTreeNode 11 72 11 [1,2,10,4,0,7,9,8,5,6] [] [] t111441 = true := by
  decide +kernel
def t111440 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111440_ok : checkTreeNode 11 72 11 [1,2,0,4,0,7,9,8,5,6] [10] [] t111440 = true := by
  decide +kernel
def t111439 : CertTree := (.conflictDup 3 5 7 9)
theorem t111439_ok : checkTreeNode 11 72 11 [1,2,0,4,10,7,8,9,5,6] [] [] t111439 = true := by
  decide +kernel
def t111438 : CertTree := (.conflictDup 2 4 7 9)
theorem t111438_ok : checkTreeNode 11 72 11 [1,2,10,4,0,7,8,9,5,6] [] [] t111438 = true := by
  decide +kernel
def t111437 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111437_ok : checkTreeNode 11 72 11 [1,2,0,4,0,7,8,9,5,6] [10] [] t111437 = true := by
  decide +kernel
def t111436 : CertTree := (.conflictDup 5 7 7 9)
theorem t111436_ok : checkTreeNode 11 72 11 [1,2,0,4,9,7,8,10,5,6] [] [] t111436 = true := by
  decide +kernel
def t111435 : CertTree := (.conflictDup 1 4 4 6)
theorem t111435_ok : checkTreeNode 11 72 11 [1,2,10,4,9,7,8,0,5,6] [] [] t111435 = true := by
  decide +kernel
def t111434 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t111434_ok : checkTreeNode 11 72 11 [1,2,0,4,9,7,8,0,5,6] [10] [] t111434 = true := by
  decide +kernel
def t111433 : CertTree := (.conflictDup 3 6 6 8)
theorem t111433_ok : checkTreeNode 11 72 11 [1,2,0,4,8,7,10,9,5,6] [] [] t111433 = true := by
  decide +kernel
def t111432 : CertTree := (.conflictDup 2 4 7 9)
theorem t111432_ok : checkTreeNode 11 72 11 [1,2,10,4,8,7,0,9,5,6] [] [] t111432 = true := by
  decide +kernel
def t111431 : CertTree := (.dual 11 [(1,p 0xa90730739439c834618828c2),(3,p 0x39ce)] [])
theorem t111431_ok : checkTreeNode 11 72 11 [1,2,0,4,8,7,0,9,5,6] [10] [] t111431 = true := by
  decide +kernel
def t111430 : CertTree := (.conflictDup 4 6 7 9)
theorem t111430_ok : checkTreeNode 11 72 11 [1,2,0,4,8,7,9,10,5,6] [] [] t111430 = true := by
  decide +kernel
def t111429 : CertTree := (.conflictDup 1 4 5 7)
theorem t111429_ok : checkTreeNode 11 72 11 [1,2,10,4,8,7,9,0,5,6] [] [] t111429 = true := by
  decide +kernel
def t111428 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t111428_ok : checkTreeNode 11 72 11 [1,2,0,4,8,7,9,0,5,6] [10] [] t111428 = true := by
  decide +kernel
def t71905 : CertTree := (.conflictDup 5 7 7 9)
theorem t71905_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,9,8,7,5] [] [] t71905 = true := by
  decide +kernel
def t71904 : CertTree := (.conflictDup 4 6 7 9)
theorem t71904_ok : checkTreeNode 11 72 10 [1,2,0,4,9,6,0,8,7,5] [] [] t71904 = true := by
  decide +kernel
def t71903 : CertTree := (.conflictDup 0 3 8 10)
theorem t71903_ok : checkTreeNode 11 72 10 [1,2,9,4,0,6,0,8,7,5] [] [] t71903 = true := by
  decide +kernel
def t71902 : CertTree := (.dual 10002 [(373,p 0x1528e622394834518828c2),(821,p 0x1520e61e31482c418820c2),(75,p 0xf1ce61a31482c418820c2),(298,p 0x162948)] [])
theorem t71902_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,0,8,7,5] [9] [] t71902 = true := by
  decide +kernel
def t71901 : CertTree := (.branch false t111495 [(2,t111496),(4,t111497)])
theorem t71901_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,8,9,7,5] [] [] t71901 = true := by
  dsimp only [t71901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111495_ok,t111496_ok,t111497_ok]
  decide +kernel
def t71900 : CertTree := (.branch false t111492 [(2,t111493),(7,t111494)])
theorem t71900_ok : checkTreeNode 11 72 10 [1,2,0,4,9,6,8,0,7,5] [] [] t71900 = true := by
  dsimp only [t71900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111492_ok,t111493_ok,t111494_ok]
  decide +kernel
def t71899 : CertTree := (.conflictDup 0 3 8 10)
theorem t71899_ok : checkTreeNode 11 72 10 [1,2,9,4,0,6,8,0,7,5] [] [] t71899 = true := by
  decide +kernel
def t71898 : CertTree := (.dual 10003 [(476,p 0x2a4a0e25061e394834518820c2),(953,p 0x2a4a0e25061e394824418820c2)] [])
theorem t71898_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,8,0,7,5] [9] [] t71898 = true := by
  decide +kernel
def t71897 : CertTree := (.conflictDup 5 7 7 9)
theorem t71897_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,9,7,8,5] [] [] t71897 = true := by
  decide +kernel
def t71896 : CertTree := (.conflictDup 3 5 8 10)
theorem t71896_ok : checkTreeNode 11 72 10 [1,2,0,4,9,6,0,7,8,5] [] [] t71896 = true := by
  decide +kernel
def t71895 : CertTree := (.conflictDup 2 4 8 10)
theorem t71895_ok : checkTreeNode 11 72 10 [1,2,9,4,0,6,0,7,8,5] [] [] t71895 = true := by
  decide +kernel
def t71894 : CertTree := (.dual 10002 [(373,p 0x1528e622394834518828c2),(821,p 0x1520e61e31482c418820c2),(75,p 0xf1ce61a31482c418820c2),(298,p 0x162948)] [])
theorem t71894_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,0,7,8,5] [9] [] t71894 = true := by
  decide +kernel
def t71893 : CertTree := (.conflictDup 5 7 8 10)
theorem t71893_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,8,7,9,5] [] [] t71893 = true := by
  decide +kernel
def t71892 : CertTree := (.conflictDup 4 6 6 8)
theorem t71892_ok : checkTreeNode 11 72 10 [1,2,0,4,9,6,8,7,0,5] [] [] t71892 = true := by
  decide +kernel
def t71891 : CertTree := (.conflictDup 1 4 6 8)
theorem t71891_ok : checkTreeNode 11 72 10 [1,2,9,4,0,6,8,7,0,5] [] [] t71891 = true := by
  decide +kernel
def t71890 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t71890_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,8,7,0,5] [9] [] t71890 = true := by
  decide +kernel
def t71889 : CertTree := (.conflictDup 4 6 8 10)
theorem t71889_ok : checkTreeNode 11 72 10 [1,2,0,4,8,6,0,7,9,5] [] [] t71889 = true := by
  decide +kernel
def t71888 : CertTree := (.branch false t111489 [(2,t111490),(8,t111491)])
theorem t71888_ok : checkTreeNode 11 72 10 [1,2,0,4,8,6,9,7,0,5] [] [] t71888 = true := by
  dsimp only [t71888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111489_ok,t111490_ok,t111491_ok]
  decide +kernel
def t71887 : CertTree := (.conflictDup 0 3 3 5)
theorem t71887_ok : checkTreeNode 11 72 10 [1,2,9,4,8,6,0,7,0,5] [] [] t71887 = true := by
  decide +kernel
def t71886 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t71886_ok : checkTreeNode 11 72 10 [1,2,0,4,8,6,0,7,0,5] [9] [] t71886 = true := by
  decide +kernel
def t71885 : CertTree := (.branch false t111486 [(2,t111487),(4,t111488)])
theorem t71885_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,7,8,9,5] [] [] t71885 = true := by
  dsimp only [t71885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111486_ok,t111487_ok,t111488_ok]
  decide +kernel
def t71884 : CertTree := (.conflictDup 4 6 6 8)
theorem t71884_ok : checkTreeNode 11 72 10 [1,2,0,4,9,6,7,8,0,5] [] [] t71884 = true := by
  decide +kernel
def t71883 : CertTree := (.conflictDup 1 4 6 8)
theorem t71883_ok : checkTreeNode 11 72 10 [1,2,9,4,0,6,7,8,0,5] [] [] t71883 = true := by
  decide +kernel
def t71882 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t71882_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,7,8,0,5] [9] [] t71882 = true := by
  decide +kernel
def t71881 : CertTree := (.conflictDup 4 6 8 10)
theorem t71881_ok : checkTreeNode 11 72 10 [1,2,0,4,8,6,7,0,9,5] [] [] t71881 = true := by
  decide +kernel
def t71880 : CertTree := (.branch false t111483 [(2,t111484),(8,t111485)])
theorem t71880_ok : checkTreeNode 11 72 10 [1,2,0,4,8,6,7,9,0,5] [] [] t71880 = true := by
  dsimp only [t71880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111483_ok,t111484_ok,t111485_ok]
  decide +kernel
def t71879 : CertTree := (.conflictDup 2 4 5 7)
theorem t71879_ok : checkTreeNode 11 72 10 [1,2,9,4,8,6,7,0,0,5] [] [] t71879 = true := by
  decide +kernel
def t71878 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t71878_ok : checkTreeNode 11 72 10 [1,2,0,4,8,6,7,0,0,5] [9] [] t71878 = true := by
  decide +kernel
def t71877 : CertTree := (.conflictDup 3 6 7 9)
theorem t71877_ok : checkTreeNode 11 72 10 [1,2,0,4,7,6,0,8,9,5] [] [] t71877 = true := by
  decide +kernel
def t71876 : CertTree := (.conflictDup 3 6 6 8)
theorem t71876_ok : checkTreeNode 11 72 10 [1,2,0,4,7,6,9,8,0,5] [] [] t71876 = true := by
  decide +kernel
def t71875 : CertTree := (.conflictDup 2 4 4 6)
theorem t71875_ok : checkTreeNode 11 72 10 [1,2,9,4,7,6,0,8,0,5] [] [] t71875 = true := by
  decide +kernel
def t71874 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t71874_ok : checkTreeNode 11 72 10 [1,2,0,4,7,6,0,8,0,5] [9] [] t71874 = true := by
  decide +kernel
def t71873 : CertTree := (.conflictDup 5 7 8 10)
theorem t71873_ok : checkTreeNode 11 72 10 [1,2,0,4,7,6,8,0,9,5] [] [] t71873 = true := by
  decide +kernel
def t71872 : CertTree := (.conflictDup 3 6 6 8)
theorem t71872_ok : checkTreeNode 11 72 10 [1,2,0,4,7,6,8,9,0,5] [] [] t71872 = true := by
  decide +kernel
def t71871 : CertTree := (.conflictDup 2 4 4 6)
theorem t71871_ok : checkTreeNode 11 72 10 [1,2,9,4,7,6,8,0,0,5] [] [] t71871 = true := by
  decide +kernel
def t71870 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t71870_ok : checkTreeNode 11 72 10 [1,2,0,4,7,6,8,0,0,5] [9] [] t71870 = true := by
  decide +kernel
def t71869 : CertTree := (.advance 3 5 t111482)
theorem t71869_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,9,8,7,5] [] [] t71869 = true := by
  dsimp only [t71869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111482_ok]
  decide +kernel
def t71868 : CertTree := (.conflictDup 4 6 7 9)
theorem t71868_ok : checkTreeNode 11 72 10 [1,2,0,4,6,9,0,8,7,5] [] [] t71868 = true := by
  decide +kernel
def t71867 : CertTree := (.conflictDup 0 3 8 10)
theorem t71867_ok : checkTreeNode 11 72 10 [1,2,9,4,6,0,0,8,7,5] [] [] t71867 = true := by
  decide +kernel
def t71866 : CertTree := (.dual 10002 [(645,p 0x154c9314418834618828c2),(323,p 0x133c731431882c518828c2),(645,p 0x39ce)] [])
theorem t71866_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,0,8,7,5] [9] [] t71866 = true := by
  decide +kernel
def t71865 : CertTree := (.advance 3 5 t111481)
theorem t71865_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,8,9,7,5] [] [] t71865 = true := by
  dsimp only [t71865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111481_ok]
  decide +kernel
def t71864 : CertTree := (.advance 3 5 t111480)
theorem t71864_ok : checkTreeNode 11 72 10 [1,2,0,4,6,9,8,0,7,5] [] [] t71864 = true := by
  dsimp only [t71864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111480_ok]
  decide +kernel
def t71863 : CertTree := (.conflictDup 0 3 8 10)
theorem t71863_ok : checkTreeNode 11 72 10 [1,2,9,4,6,0,8,0,7,5] [] [] t71863 = true := by
  decide +kernel
def t71862 : CertTree := (.dual 10000 [(833,p 0x2a520e44831439882c518828c2),(834,p 0x1521071e398a1c318818c2)] [])
theorem t71862_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,8,0,7,5] [9] [] t71862 = true := by
  decide +kernel
def t71861 : CertTree := (.advance 3 5 t111479)
theorem t71861_ok : checkTreeNode 11 72 10 [1,2,0,4,6,8,0,9,7,5] [] [] t71861 = true := by
  dsimp only [t71861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111479_ok]
  decide +kernel
def t71860 : CertTree := (.advance 3 5 t111478)
theorem t71860_ok : checkTreeNode 11 72 10 [1,2,0,4,6,8,9,0,7,5] [] [] t71860 = true := by
  dsimp only [t71860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111478_ok]
  decide +kernel
def t71859 : CertTree := (.conflictDup 0 3 8 10)
theorem t71859_ok : checkTreeNode 11 72 10 [1,2,9,4,6,8,0,0,7,5] [] [] t71859 = true := by
  decide +kernel
def t71858 : CertTree := (.dual 10004 [(667,p 0x2aa90730839441c834618830c2),(2000,p 0x44739c18c6),(1333,p 0x2239ce),(667,p 0x4210)] [])
theorem t71858_ok : checkTreeNode 11 72 10 [1,2,0,4,6,8,0,0,7,5] [9] [] t71858 = true := by
  decide +kernel
def t71857 : CertTree := (.advance 3 5 t111477)
theorem t71857_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,9,7,8,5] [] [] t71857 = true := by
  dsimp only [t71857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111477_ok]
  decide +kernel
def t71856 : CertTree := (.conflictDup 4 6 7 9)
theorem t71856_ok : checkTreeNode 11 72 10 [1,2,0,4,6,9,0,7,8,5] [] [] t71856 = true := by
  decide +kernel
def t71855 : CertTree := (.conflictDup 2 4 8 10)
theorem t71855_ok : checkTreeNode 11 72 10 [1,2,9,4,6,0,0,7,8,5] [] [] t71855 = true := by
  decide +kernel
def t71854 : CertTree := (.dual 10002 [(645,p 0x154c9314418834618828c2),(323,p 0x133c731431882c518828c2),(645,p 0x39ce)] [])
theorem t71854_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,0,7,8,5] [9] [] t71854 = true := by
  decide +kernel
def t71853 : CertTree := (.advance 3 5 t111476)
theorem t71853_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,8,7,9,5] [] [] t71853 = true := by
  dsimp only [t71853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111476_ok]
  decide +kernel
def t71852 : CertTree := (.conflictDup 4 6 6 8)
theorem t71852_ok : checkTreeNode 11 72 10 [1,2,0,4,6,9,8,7,0,5] [] [] t71852 = true := by
  decide +kernel
def t71851 : CertTree := (.conflictDup 1 4 6 8)
theorem t71851_ok : checkTreeNode 11 72 10 [1,2,9,4,6,0,8,7,0,5] [] [] t71851 = true := by
  decide +kernel
def t71850 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t71850_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,8,7,0,5] [9] [] t71850 = true := by
  decide +kernel
def t71849 : CertTree := (.conflictDup 4 6 8 10)
theorem t71849_ok : checkTreeNode 11 72 10 [1,2,0,4,6,8,0,7,9,5] [] [] t71849 = true := by
  decide +kernel
def t71848 : CertTree := (.advance 3 5 t111475)
theorem t71848_ok : checkTreeNode 11 72 10 [1,2,0,4,6,8,9,7,0,5] [] [] t71848 = true := by
  dsimp only [t71848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111475_ok]
  decide +kernel
def t71847 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t71847_ok : checkTreeNode 11 72 10 [1,2,9,4,6,8,0,7,0,5] [] [] t71847 = true := by
  decide +kernel
def t71846 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t71846_ok : checkTreeNode 11 72 10 [1,2,0,4,6,8,0,7,0,5] [9] [] t71846 = true := by
  decide +kernel
def t71845 : CertTree := (.advance 3 5 t111474)
theorem t71845_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,7,9,8,5] [] [] t71845 = true := by
  dsimp only [t71845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111474_ok]
  decide +kernel
def t71844 : CertTree := (.advance 3 5 t111473)
theorem t71844_ok : checkTreeNode 11 72 10 [1,2,0,4,6,9,7,0,8,5] [] [] t71844 = true := by
  dsimp only [t71844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111473_ok]
  decide +kernel
def t71843 : CertTree := (.conflictDup 2 4 8 10)
theorem t71843_ok : checkTreeNode 11 72 10 [1,2,9,4,6,0,7,0,8,5] [] [] t71843 = true := by
  decide +kernel
def t71842 : CertTree := (.dual 10000 [(833,p 0x2a520e44831439882c518828c2),(834,p 0x1521071e398a1c318818c2)] [])
theorem t71842_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,7,0,8,5] [9] [] t71842 = true := by
  decide +kernel
def t71841 : CertTree := (.advance 3 5 t111472)
theorem t71841_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,7,8,9,5] [] [] t71841 = true := by
  dsimp only [t71841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111472_ok]
  decide +kernel
def t71840 : CertTree := (.conflictDup 4 6 6 8)
theorem t71840_ok : checkTreeNode 11 72 10 [1,2,0,4,6,9,7,8,0,5] [] [] t71840 = true := by
  decide +kernel
def t71839 : CertTree := (.conflictDup 1 4 6 8)
theorem t71839_ok : checkTreeNode 11 72 10 [1,2,9,4,6,0,7,8,0,5] [] [] t71839 = true := by
  decide +kernel
def t71838 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t71838_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,7,8,0,5] [9] [] t71838 = true := by
  decide +kernel
def t71837 : CertTree := (.conflictDup 4 6 8 10)
theorem t71837_ok : checkTreeNode 11 72 10 [1,2,0,4,6,8,7,0,9,5] [] [] t71837 = true := by
  decide +kernel
def t71836 : CertTree := (.advance 3 5 t111471)
theorem t71836_ok : checkTreeNode 11 72 10 [1,2,0,4,6,8,7,9,0,5] [] [] t71836 = true := by
  dsimp only [t71836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111471_ok]
  decide +kernel
def t71835 : CertTree := (.conflictDup 1 4 5 7)
theorem t71835_ok : checkTreeNode 11 72 10 [1,2,9,4,6,8,7,0,0,5] [] [] t71835 = true := by
  decide +kernel
def t71834 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t71834_ok : checkTreeNode 11 72 10 [1,2,0,4,6,8,7,0,0,5] [9] [] t71834 = true := by
  decide +kernel
def t71833 : CertTree := (.conflictDup 3 6 7 9)
theorem t71833_ok : checkTreeNode 11 72 10 [1,2,0,4,6,7,0,8,9,5] [] [] t71833 = true := by
  decide +kernel
def t71832 : CertTree := (.conflictDup 3 6 6 8)
theorem t71832_ok : checkTreeNode 11 72 10 [1,2,0,4,6,7,9,8,0,5] [] [] t71832 = true := by
  decide +kernel
def t71831 : CertTree := (.conflictDup 2 4 4 6)
theorem t71831_ok : checkTreeNode 11 72 10 [1,2,9,4,6,7,0,8,0,5] [] [] t71831 = true := by
  decide +kernel
def t71830 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t71830_ok : checkTreeNode 11 72 10 [1,2,0,4,6,7,0,8,0,5] [9] [] t71830 = true := by
  decide +kernel
def t71829 : CertTree := (.advance 3 5 t111470)
theorem t71829_ok : checkTreeNode 11 72 10 [1,2,0,4,6,7,8,0,9,5] [] [] t71829 = true := by
  dsimp only [t71829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111470_ok]
  decide +kernel
def t71828 : CertTree := (.conflictDup 3 6 6 8)
theorem t71828_ok : checkTreeNode 11 72 10 [1,2,0,4,6,7,8,9,0,5] [] [] t71828 = true := by
  decide +kernel
def t71827 : CertTree := (.conflictDup 1 4 5 7)
theorem t71827_ok : checkTreeNode 11 72 10 [1,2,9,4,6,7,8,0,0,5] [] [] t71827 = true := by
  decide +kernel
def t71826 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t71826_ok : checkTreeNode 11 72 10 [1,2,0,4,6,7,8,0,0,5] [9] [] t71826 = true := by
  decide +kernel
def t71825 : CertTree := (.branch false t111467 [(2,t111468),(4,t111469)])
theorem t71825_ok : checkTreeNode 11 72 10 [1,2,0,4,0,9,8,7,5,6] [] [] t71825 = true := by
  dsimp only [t71825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111467_ok,t111468_ok,t111469_ok]
  decide +kernel
def t71824 : CertTree := (.branch false t111464 [(2,t111465),(5,t111466)])
theorem t71824_ok : checkTreeNode 11 72 10 [1,2,0,4,9,0,8,7,5,6] [] [] t71824 = true := by
  dsimp only [t71824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111464_ok,t111465_ok,t111466_ok]
  decide +kernel
def t71823 : CertTree := (.conflictDup 1 3 8 10)
theorem t71823_ok : checkTreeNode 11 72 10 [1,2,9,4,0,0,8,7,5,6] [] [] t71823 = true := by
  decide +kernel
def t71822 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t71822_ok : checkTreeNode 11 72 10 [1,2,0,4,0,0,8,7,5,6] [9] [] t71822 = true := by
  decide +kernel
def t71821 : CertTree := (.branch false t111461 [(2,t111462),(4,t111463)])
theorem t71821_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,9,7,5,6] [] [] t71821 = true := by
  dsimp only [t71821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111461_ok,t111462_ok,t111463_ok]
  decide +kernel
def t71820 : CertTree := (.branch false t111458 [(2,t111459),(6,t111460)])
theorem t71820_ok : checkTreeNode 11 72 10 [1,2,0,4,9,8,0,7,5,6] [] [] t71820 = true := by
  dsimp only [t71820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111458_ok,t111459_ok,t111460_ok]
  decide +kernel
def t71819 : CertTree := (.conflictDup 1 3 8 10)
theorem t71819_ok : checkTreeNode 11 72 10 [1,2,9,4,0,8,0,7,5,6] [] [] t71819 = true := by
  decide +kernel
def t71818 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71818_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,0,7,5,6] [9] [] t71818 = true := by
  decide +kernel
def t71817 : CertTree := (.branch false t111455 [(2,t111456),(4,t111457)])
theorem t71817_ok : checkTreeNode 11 72 10 [1,2,0,4,0,9,7,8,5,6] [] [] t71817 = true := by
  dsimp only [t71817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111455_ok,t111456_ok,t111457_ok]
  decide +kernel
def t71816 : CertTree := (.conflictDup 3 5 7 9)
theorem t71816_ok : checkTreeNode 11 72 10 [1,2,0,4,9,0,7,8,5,6] [] [] t71816 = true := by
  decide +kernel
def t71815 : CertTree := (.conflictDup 1 3 8 10)
theorem t71815_ok : checkTreeNode 11 72 10 [1,2,9,4,0,0,7,8,5,6] [] [] t71815 = true := by
  decide +kernel
def t71814 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t71814_ok : checkTreeNode 11 72 10 [1,2,0,4,0,0,7,8,5,6] [9] [] t71814 = true := by
  decide +kernel
def t71813 : CertTree := (.branch false t111452 [(2,t111453),(4,t111454)])
theorem t71813_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,7,9,5,6] [] [] t71813 = true := by
  dsimp only [t71813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111452_ok,t111453_ok,t111454_ok]
  decide +kernel
def t71812 : CertTree := (.branch false t111449 [(2,t111450),(7,t111451)])
theorem t71812_ok : checkTreeNode 11 72 10 [1,2,0,4,9,8,7,0,5,6] [] [] t71812 = true := by
  dsimp only [t71812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111449_ok,t111450_ok,t111451_ok]
  decide +kernel
def t71811 : CertTree := (.conflictDup 1 3 8 10)
theorem t71811_ok : checkTreeNode 11 72 10 [1,2,9,4,0,8,7,0,5,6] [] [] t71811 = true := by
  decide +kernel
def t71810 : CertTree := (.dual 10003 [(476,p 0x2a4a0e25061e394834518820c2),(953,p 0x2a4a0e25061e394824418820c2)] [])
theorem t71810_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,7,0,5,6] [9] [] t71810 = true := by
  decide +kernel
def t71809 : CertTree := (.branch false t111446 [(2,t111447),(5,t111448)])
theorem t71809_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,7,9,5,6] [] [] t71809 = true := by
  dsimp only [t71809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111446_ok,t111447_ok,t111448_ok]
  decide +kernel
def t71808 : CertTree := (.branch false t111443 [(2,t111444),(7,t111445)])
theorem t71808_ok : checkTreeNode 11 72 10 [1,2,0,4,8,9,7,0,5,6] [] [] t71808 = true := by
  dsimp only [t71808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111443_ok,t111444_ok,t111445_ok]
  decide +kernel
def t71807 : CertTree := (.conflictDup 1 3 8 10)
theorem t71807_ok : checkTreeNode 11 72 10 [1,2,9,4,8,0,7,0,5,6] [] [] t71807 = true := by
  decide +kernel
def t71806 : CertTree := (.dual 20 [(1,p 0x2a520e548314398834518828c2),(1,p 0x2a520e44731431882c418820c2),(1,p 0x29081e318a1c318818c2)] [])
theorem t71806_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,7,0,5,6] [9] [] t71806 = true := by
  decide +kernel
def t71805 : CertTree := (.branch false t111440 [(2,t111441),(4,t111442)])
theorem t71805_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,9,8,5,6] [] [] t71805 = true := by
  dsimp only [t71805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111440_ok,t111441_ok,t111442_ok]
  decide +kernel
def t71804 : CertTree := (.conflictDup 3 5 7 9)
theorem t71804_ok : checkTreeNode 11 72 10 [1,2,0,4,9,7,0,8,5,6] [] [] t71804 = true := by
  decide +kernel
def t71803 : CertTree := (.conflictDup 1 3 8 10)
theorem t71803_ok : checkTreeNode 11 72 10 [1,2,9,4,0,7,0,8,5,6] [] [] t71803 = true := by
  decide +kernel
def t71802 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71802_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,0,8,5,6] [9] [] t71802 = true := by
  decide +kernel
def t71801 : CertTree := (.branch false t111437 [(2,t111438),(4,t111439)])
theorem t71801_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,8,9,5,6] [] [] t71801 = true := by
  dsimp only [t71801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111437_ok,t111438_ok,t111439_ok]
  decide +kernel
def t71800 : CertTree := (.branch false t111434 [(2,t111435),(7,t111436)])
theorem t71800_ok : checkTreeNode 11 72 10 [1,2,0,4,9,7,8,0,5,6] [] [] t71800 = true := by
  dsimp only [t71800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111434_ok,t111435_ok,t111436_ok]
  decide +kernel
def t71799 : CertTree := (.conflictDup 1 3 8 10)
theorem t71799_ok : checkTreeNode 11 72 10 [1,2,9,4,0,7,8,0,5,6] [] [] t71799 = true := by
  decide +kernel
def t71798 : CertTree := (.dual 10003 [(476,p 0x2a4a0e25061e394834518820c2),(953,p 0x2a4a0e25061e394824418820c2)] [])
theorem t71798_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,8,0,5,6] [9] [] t71798 = true := by
  decide +kernel
def t71797 : CertTree := (.branch false t111431 [(2,t111432),(6,t111433)])
theorem t71797_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,0,9,5,6] [] [] t71797 = true := by
  dsimp only [t71797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111431_ok,t111432_ok,t111433_ok]
  decide +kernel
def t71796 : CertTree := (.branch false t111428 [(2,t111429),(7,t111430)])
theorem t71796_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,9,0,5,6] [] [] t71796 = true := by
  dsimp only [t71796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111428_ok,t111429_ok,t111430_ok]
  decide +kernel
def t71795 : CertTree := (.conflictDup 1 3 8 10)
theorem t71795_ok : checkTreeNode 11 72 10 [1,2,9,4,8,7,0,0,5,6] [] [] t71795 = true := by
  decide +kernel
def t71794 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t71794_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,0,0,5,6] [9] [] t71794 = true := by
  decide +kernel
def t39733 : CertTree := (.branch false t71902 [(2,t71903),(4,t71904),(6,t71905)])
theorem t39733_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,0,8,7,5] [] [] t39733 = true := by
  dsimp only [t39733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71902_ok,t71903_ok,t71904_ok,t71905_ok]
  decide +kernel
def t39732 : CertTree := (.branch false t71898 [(2,t71899),(4,t71900),(7,t71901)])
theorem t39732_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,8,0,7,5] [] [] t39732 = true := by
  dsimp only [t39732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71898_ok,t71899_ok,t71900_ok,t71901_ok]
  decide +kernel
def t39731 : CertTree := (.conflictDup 3 5 8 10)
theorem t39731_ok : checkTreeNode 11 72 9 [1,2,0,4,8,6,0,0,7,5] [] [] t39731 = true := by
  decide +kernel
def t39730 : CertTree := (.conflictDup 2 4 8 10)
theorem t39730_ok : checkTreeNode 11 72 9 [1,2,8,4,0,6,0,0,7,5] [] [] t39730 = true := by
  decide +kernel
def t39729 : CertTree := (.dual 7 [(1,p 0x55520e61e31482c418820c2)] [])
theorem t39729_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,0,0,7,5] [8] [] t39729 = true := by
  decide +kernel
def t39728 : CertTree := (.branch false t71894 [(2,t71895),(4,t71896),(6,t71897)])
theorem t39728_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,0,7,8,5] [] [] t39728 = true := by
  dsimp only [t39728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71894_ok,t71895_ok,t71896_ok,t71897_ok]
  decide +kernel
def t39727 : CertTree := (.branch false t71890 [(2,t71891),(4,t71892),(8,t71893)])
theorem t39727_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,8,7,0,5] [] [] t39727 = true := by
  dsimp only [t39727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71890_ok,t71891_ok,t71892_ok,t71893_ok]
  decide +kernel
def t39726 : CertTree := (.branch false t71886 [(2,t71887),(6,t71888),(8,t71889)])
theorem t39726_ok : checkTreeNode 11 72 9 [1,2,0,4,8,6,0,7,0,5] [] [] t39726 = true := by
  dsimp only [t39726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71886_ok,t71887_ok,t71888_ok,t71889_ok]
  decide +kernel
def t39725 : CertTree := (.dual 10000 [(833,p 0x1529282241cc3462903146),(834,p 0xa94941120e6162948),(1666,p 0x14948f1ce6162948)] [])
theorem t39725_ok : checkTreeNode 11 72 9 [1,2,8,4,0,6,0,7,0,5] [] [] t39725 = true := by
  decide +kernel
def t39724 : CertTree := (.dual 20 [(1,p 0xa94941528e622394834518828c2),(1,p 0xa94941520e61e31482c418820c2),(1,p 0xa94940f1ce61a29481c318818c2)] [])
theorem t39724_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,0,7,0,5] [8] [] t39724 = true := by
  decide +kernel
def t39723 : CertTree := (.conflictDup 5 7 8 10)
theorem t39723_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,7,0,8,5] [] [] t39723 = true := by
  decide +kernel
def t39722 : CertTree := (.branch false t71882 [(2,t71883),(4,t71884),(8,t71885)])
theorem t39722_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,7,8,0,5] [] [] t39722 = true := by
  dsimp only [t39722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71882_ok,t71883_ok,t71884_ok,t71885_ok]
  decide +kernel
def t39721 : CertTree := (.branch false t71878 [(2,t71879),(7,t71880),(8,t71881)])
theorem t39721_ok : checkTreeNode 11 72 9 [1,2,0,4,8,6,7,0,0,5] [] [] t39721 = true := by
  dsimp only [t39721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71878_ok,t71879_ok,t71880_ok,t71881_ok]
  decide +kernel
def t39720 : CertTree := (.dual 10001 [(833,p 0x1554841c420c3462903146),(834,p 0xaaa420e2106162948),(1666,p 0x152108162948)] [])
theorem t39720_ok : checkTreeNode 11 72 9 [1,2,8,4,0,6,7,0,0,5] [] [] t39720 = true := by
  decide +kernel
def t39719 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t39719_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,7,0,0,5] [8] [] t39719 = true := by
  decide +kernel
def t39718 : CertTree := (.conflictDup 4 6 8 10)
theorem t39718_ok : checkTreeNode 11 72 9 [1,2,0,4,7,6,0,0,8,5] [] [] t39718 = true := by
  decide +kernel
def t39717 : CertTree := (.branch false t71874 [(2,t71875),(6,t71876),(8,t71877)])
theorem t39717_ok : checkTreeNode 11 72 9 [1,2,0,4,7,6,0,8,0,5] [] [] t39717 = true := by
  dsimp only [t39717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71874_ok,t71875_ok,t71876_ok,t71877_ok]
  decide +kernel
def t39716 : CertTree := (.branch false t71870 [(2,t71871),(7,t71872),(8,t71873)])
theorem t39716_ok : checkTreeNode 11 72 9 [1,2,0,4,7,6,8,0,0,5] [] [] t39716 = true := by
  dsimp only [t39716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71870_ok,t71871_ok,t71872_ok,t71873_ok]
  decide +kernel
def t39715 : CertTree := (.conflictDup 0 3 3 5)
theorem t39715_ok : checkTreeNode 11 72 9 [1,2,8,4,7,6,0,0,0,5] [] [] t39715 = true := by
  decide +kernel
def t39714 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t39714_ok : checkTreeNode 11 72 9 [1,2,0,4,7,6,0,0,0,5] [8] [] t39714 = true := by
  decide +kernel
def t39713 : CertTree := (.branch false t71866 [(2,t71867),(5,t71868),(6,t71869)])
theorem t39713_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,0,8,7,5] [] [] t39713 = true := by
  dsimp only [t39713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71866_ok,t71867_ok,t71868_ok,t71869_ok]
  decide +kernel
def t39712 : CertTree := (.branch false t71862 [(2,t71863),(5,t71864),(7,t71865)])
theorem t39712_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,8,0,7,5] [] [] t39712 = true := by
  dsimp only [t39712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71862_ok,t71863_ok,t71864_ok,t71865_ok]
  decide +kernel
def t39711 : CertTree := (.branch false t71858 [(2,t71859),(6,t71860),(7,t71861)])
theorem t39711_ok : checkTreeNode 11 72 9 [1,2,0,4,6,8,0,0,7,5] [] [] t39711 = true := by
  dsimp only [t39711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71858_ok,t71859_ok,t71860_ok,t71861_ok]
  decide +kernel
def t39710 : CertTree := (.conflictDup 2 4 8 10)
theorem t39710_ok : checkTreeNode 11 72 9 [1,2,8,4,6,0,0,0,7,5] [] [] t39710 = true := by
  decide +kernel
def t39709 : CertTree := (.dual 10002 [(370,p 0x5554c8314418834618830c2),(618,p 0x55544731439882c518828c2),(61,p 0x4cf3463143188),(247,p 0x99e318c),(432,p 0x89e318c),(247,p 0x2239ce),(679,p 0x4210)] [])
theorem t39709_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,0,0,7,5] [8] [] t39709 = true := by
  decide +kernel
def t39708 : CertTree := (.branch false t71854 [(2,t71855),(5,t71856),(6,t71857)])
theorem t39708_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,0,7,8,5] [] [] t39708 = true := by
  dsimp only [t39708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71854_ok,t71855_ok,t71856_ok,t71857_ok]
  decide +kernel
def t39707 : CertTree := (.branch false t71850 [(2,t71851),(5,t71852),(8,t71853)])
theorem t39707_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,8,7,0,5] [] [] t39707 = true := by
  dsimp only [t39707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71850_ok,t71851_ok,t71852_ok,t71853_ok]
  decide +kernel
def t39706 : CertTree := (.branch false t71846 [(2,t71847),(6,t71848),(8,t71849)])
theorem t39706_ok : checkTreeNode 11 72 9 [1,2,0,4,6,8,0,7,0,5] [] [] t39706 = true := by
  dsimp only [t39706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71846_ok,t71847_ok,t71848_ok,t71849_ok]
  decide +kernel
def t39705 : CertTree := (.conflictDup 1 3 3 5)
theorem t39705_ok : checkTreeNode 11 72 9 [1,2,8,4,6,0,0,7,0,5] [] [] t39705 = true := by
  decide +kernel
def t39704 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t39704_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,0,7,0,5] [8] [] t39704 = true := by
  decide +kernel
def t39703 : CertTree := (.branch false t71842 [(2,t71843),(5,t71844),(7,t71845)])
theorem t39703_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,7,0,8,5] [] [] t39703 = true := by
  dsimp only [t39703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71842_ok,t71843_ok,t71844_ok,t71845_ok]
  decide +kernel
def t39702 : CertTree := (.branch false t71838 [(2,t71839),(5,t71840),(8,t71841)])
theorem t39702_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,7,8,0,5] [] [] t39702 = true := by
  dsimp only [t39702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71838_ok,t71839_ok,t71840_ok,t71841_ok]
  decide +kernel
def t39701 : CertTree := (.branch false t71834 [(2,t71835),(7,t71836),(8,t71837)])
theorem t39701_ok : checkTreeNode 11 72 9 [1,2,0,4,6,8,7,0,0,5] [] [] t39701 = true := by
  dsimp only [t39701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71834_ok,t71835_ok,t71836_ok,t71837_ok]
  decide +kernel
def t39700 : CertTree := (.conflictDup 1 3 3 5)
theorem t39700_ok : checkTreeNode 11 72 9 [1,2,8,4,6,0,7,0,0,5] [] [] t39700 = true := by
  decide +kernel
def t39699 : CertTree := (.dual 10000 [(1111,p 0xaaa520e44831439882c518828c2),(556,p 0x1521081a318a),(555,p 0x2a4210)] [])
theorem t39699_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,7,0,0,5] [8] [] t39699 = true := by
  decide +kernel
def t39698 : CertTree := (.conflictDup 4 6 8 10)
theorem t39698_ok : checkTreeNode 11 72 9 [1,2,0,4,6,7,0,0,8,5] [] [] t39698 = true := by
  decide +kernel
def t39697 : CertTree := (.branch false t71830 [(2,t71831),(6,t71832),(8,t71833)])
theorem t39697_ok : checkTreeNode 11 72 9 [1,2,0,4,6,7,0,8,0,5] [] [] t39697 = true := by
  dsimp only [t39697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71830_ok,t71831_ok,t71832_ok,t71833_ok]
  decide +kernel
def t39696 : CertTree := (.branch false t71826 [(2,t71827),(7,t71828),(8,t71829)])
theorem t39696_ok : checkTreeNode 11 72 9 [1,2,0,4,6,7,8,0,0,5] [] [] t39696 = true := by
  dsimp only [t39696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71826_ok,t71827_ok,t71828_ok,t71829_ok]
  decide +kernel
def t39695 : CertTree := (.conflictDup 1 3 3 5)
theorem t39695_ok : checkTreeNode 11 72 9 [1,2,8,4,6,7,0,0,0,5] [] [] t39695 = true := by
  decide +kernel
def t39694 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t39694_ok : checkTreeNode 11 72 9 [1,2,0,4,6,7,0,0,0,5] [8] [] t39694 = true := by
  decide +kernel
def t39693 : CertTree := (.branch false t71822 [(2,t71823),(4,t71824),(5,t71825)])
theorem t39693_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,8,7,5,6] [] [] t39693 = true := by
  dsimp only [t39693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71822_ok,t71823_ok,t71824_ok,t71825_ok]
  decide +kernel
def t39692 : CertTree := (.branch false t71818 [(2,t71819),(4,t71820),(6,t71821)])
theorem t39692_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,0,7,5,6] [] [] t39692 = true := by
  dsimp only [t39692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71818_ok,t71819_ok,t71820_ok,t71821_ok]
  decide +kernel
def t39691 : CertTree := (.conflictDup 3 5 7 9)
theorem t39691_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,0,7,5,6] [] [] t39691 = true := by
  decide +kernel
def t39690 : CertTree := (.conflictDup 0 3 8 10)
theorem t39690_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,0,7,5,6] [] [] t39690 = true := by
  decide +kernel
def t39689 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t39689_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,0,7,5,6] [8] [] t39689 = true := by
  decide +kernel
def t39688 : CertTree := (.branch false t71814 [(2,t71815),(4,t71816),(5,t71817)])
theorem t39688_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,7,8,5,6] [] [] t39688 = true := by
  dsimp only [t39688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71814_ok,t71815_ok,t71816_ok,t71817_ok]
  decide +kernel
def t39687 : CertTree := (.branch false t71810 [(2,t71811),(4,t71812),(7,t71813)])
theorem t39687_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,7,0,5,6] [] [] t39687 = true := by
  dsimp only [t39687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71810_ok,t71811_ok,t71812_ok,t71813_ok]
  decide +kernel
def t39686 : CertTree := (.branch false t71806 [(2,t71807),(5,t71808),(7,t71809)])
theorem t39686_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,7,0,5,6] [] [] t39686 = true := by
  dsimp only [t39686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71806_ok,t71807_ok,t71808_ok,t71809_ok]
  decide +kernel
def t39685 : CertTree := (.conflictDup 0 3 8 10)
theorem t39685_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,7,0,5,6] [] [] t39685 = true := by
  decide +kernel
def t39684 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t39684_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,7,0,5,6] [8] [] t39684 = true := by
  decide +kernel
def t39683 : CertTree := (.branch false t71802 [(2,t71803),(4,t71804),(6,t71805)])
theorem t39683_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,0,8,5,6] [] [] t39683 = true := by
  dsimp only [t39683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71802_ok,t71803_ok,t71804_ok,t71805_ok]
  decide +kernel
def t39682 : CertTree := (.branch false t71798 [(2,t71799),(4,t71800),(7,t71801)])
theorem t39682_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,8,0,5,6] [] [] t39682 = true := by
  dsimp only [t39682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71798_ok,t71799_ok,t71800_ok,t71801_ok]
  decide +kernel
def t39681 : CertTree := (.branch false t71794 [(2,t71795),(6,t71796),(7,t71797)])
theorem t39681_ok : checkTreeNode 11 72 9 [1,2,0,4,8,7,0,0,5,6] [] [] t39681 = true := by
  dsimp only [t39681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71794_ok,t71795_ok,t71796_ok,t71797_ok]
  decide +kernel
def t39680 : CertTree := (.conflictDup 0 3 8 10)
theorem t39680_ok : checkTreeNode 11 72 9 [1,2,8,4,0,7,0,0,5,6] [] [] t39680 = true := by
  decide +kernel
def t39679 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t39679_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,0,0,5,6] [8] [] t39679 = true := by
  decide +kernel
def t19145 : CertTree := (.branch false t39729 [(2,t39730),(4,t39731),(6,t39732),(7,t39733)])
theorem t19145_ok : checkTreeNode 11 72 8 [1,2,0,4,0,6,0,0,7,5] [] [] t19145 = true := by
  dsimp only [t19145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39729_ok,t39730_ok,t39731_ok,t39732_ok,t39733_ok]
  decide +kernel
def t19144 : CertTree := (.branch false t39724 [(2,t39725),(4,t39726),(6,t39727),(8,t39728)])
theorem t19144_ok : checkTreeNode 11 72 8 [1,2,0,4,0,6,0,7,0,5] [] [] t19144 = true := by
  dsimp only [t19144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39724_ok,t39725_ok,t39726_ok,t39727_ok,t39728_ok]
  decide +kernel
def t19143 : CertTree := (.branch false t39719 [(2,t39720),(4,t39721),(7,t39722),(8,t39723)])
theorem t19143_ok : checkTreeNode 11 72 8 [1,2,0,4,0,6,7,0,0,5] [] [] t19143 = true := by
  dsimp only [t19143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39719_ok,t39720_ok,t39721_ok,t39722_ok,t39723_ok]
  decide +kernel
def t19142 : CertTree := (.branch false t39714 [(2,t39715),(6,t39716),(7,t39717),(8,t39718)])
theorem t19142_ok : checkTreeNode 11 72 8 [1,2,0,4,7,6,0,0,0,5] [] [] t19142 = true := by
  dsimp only [t19142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39714_ok,t39715_ok,t39716_ok,t39717_ok,t39718_ok]
  decide +kernel
def t19141 : CertTree := (.dual 10000 [(227,p 0x2aaa241cc3c72903146),(909,p 0x1555120e61a3148),(455,p 0x154d120e61a3148),(909,p 0x154cf1ce61a2948),(682,p 0x2a89e39cc)] [])
theorem t19141_ok : checkTreeNode 11 72 8 [1,2,7,4,0,6,0,0,0,5] [] [] t19141 = true := by
  decide +kernel
def t19140 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t19140_ok : checkTreeNode 11 72 8 [1,2,0,4,0,6,0,0,0,5] [7] [] t19140 = true := by
  decide +kernel
def t19139 : CertTree := (.branch false t39709 [(2,t39710),(5,t39711),(6,t39712),(7,t39713)])
theorem t19139_ok : checkTreeNode 11 72 8 [1,2,0,4,6,0,0,0,7,5] [] [] t19139 = true := by
  dsimp only [t19139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39709_ok,t39710_ok,t39711_ok,t39712_ok,t39713_ok]
  decide +kernel
def t19138 : CertTree := (.branch false t39704 [(2,t39705),(5,t39706),(6,t39707),(8,t39708)])
theorem t19138_ok : checkTreeNode 11 72 8 [1,2,0,4,6,0,0,7,0,5] [] [] t19138 = true := by
  dsimp only [t19138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39704_ok,t39705_ok,t39706_ok,t39707_ok,t39708_ok]
  decide +kernel
def t19137 : CertTree := (.branch false t39699 [(2,t39700),(5,t39701),(7,t39702),(8,t39703)])
theorem t19137_ok : checkTreeNode 11 72 8 [1,2,0,4,6,0,7,0,0,5] [] [] t19137 = true := by
  dsimp only [t19137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39699_ok,t39700_ok,t39701_ok,t39702_ok,t39703_ok]
  decide +kernel
def t19136 : CertTree := (.branch false t39694 [(2,t39695),(6,t39696),(7,t39697),(8,t39698)])
theorem t19136_ok : checkTreeNode 11 72 8 [1,2,0,4,6,7,0,0,0,5] [] [] t19136 = true := by
  dsimp only [t19136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39694_ok,t39695_ok,t39696_ok,t39697_ok,t39698_ok]
  decide +kernel
def t19135 : CertTree := (.conflictDup 0 3 3 5)
theorem t19135_ok : checkTreeNode 11 72 8 [1,2,7,4,6,0,0,0,0,5] [] [] t19135 = true := by
  decide +kernel
def t19134 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t19134_ok : checkTreeNode 11 72 8 [1,2,0,4,6,0,0,0,0,5] [7] [] t19134 = true := by
  decide +kernel
def t19133 : CertTree := (.branch false t39689 [(2,t39690),(4,t39691),(5,t39692),(6,t39693)])
theorem t19133_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,0,7,5,6] [] [] t19133 = true := by
  dsimp only [t19133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39689_ok,t39690_ok,t39691_ok,t39692_ok,t39693_ok]
  decide +kernel
def t19132 : CertTree := (.branch false t39684 [(2,t39685),(4,t39686),(5,t39687),(7,t39688)])
theorem t19132_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,7,0,5,6] [] [] t19132 = true := by
  dsimp only [t19132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39684_ok,t39685_ok,t39686_ok,t39687_ok,t39688_ok]
  decide +kernel
def t19131 : CertTree := (.branch false t39679 [(2,t39680),(4,t39681),(6,t39682),(7,t39683)])
theorem t19131_ok : checkTreeNode 11 72 8 [1,2,0,4,0,7,0,0,5,6] [] [] t19131 = true := by
  dsimp only [t19131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39679_ok,t39680_ok,t39681_ok,t39682_ok,t39683_ok]
  decide +kernel
def t19130 : CertTree := (.conflictDup 3 5 8 10)
theorem t19130_ok : checkTreeNode 11 72 8 [1,2,0,4,7,0,0,0,5,6] [] [] t19130 = true := by
  decide +kernel
def t19129 : CertTree := (.conflictDup 2 4 8 10)
theorem t19129_ok : checkTreeNode 11 72 8 [1,2,7,4,0,0,0,0,5,6] [] [] t19129 = true := by
  decide +kernel
def t19128 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t19128_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,0,0,5,6] [7] [] t19128 = true := by
  decide +kernel
def t6957 : CertTree := (.branch false t19140 [(2,t19141),(4,t19142),(6,t19143),(7,t19144),(8,t19145)])
theorem t6957_ok : checkTreeNode 11 72 7 [1,2,0,4,0,6,0,0,0,5] [] [] t6957 = true := by
  dsimp only [t6957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19140_ok,t19141_ok,t19142_ok,t19143_ok,t19144_ok,t19145_ok]
  decide +kernel
def t6956 : CertTree := (.branch false t19134 [(2,t19135),(5,t19136),(6,t19137),(7,t19138),(8,t19139)])
theorem t6956_ok : checkTreeNode 11 72 7 [1,2,0,4,6,0,0,0,0,5] [] [] t6956 = true := by
  dsimp only [t6956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19134_ok,t19135_ok,t19136_ok,t19137_ok,t19138_ok,t19139_ok]
  decide +kernel
def t6955 : CertTree := (.dual 8 [(1,p 0x55544f3452902946),(1,p 0xaa289e314a),(2,p 0x9a279a294a)] [])
theorem t6955_ok : checkTreeNode 11 72 7 [1,2,6,4,0,0,0,0,0,5] [] [] t6955 = true := by
  decide +kernel
def t6954 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394834518828c2),(2,p 0x2aaaa89e31482c418820c2),(2,p 0x2aa9e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t6954_ok : checkTreeNode 11 72 7 [1,2,0,4,0,0,0,0,0,5] [6] [] t6954 = true := by
  decide +kernel
def t6953 : CertTree := (.branch false t19128 [(2,t19129),(4,t19130),(5,t19131),(6,t19132),(7,t19133)])
theorem t6953_ok : checkTreeNode 11 72 7 [1,2,0,4,0,0,0,0,5,6] [] [] t6953 = true := by
  dsimp only [t6953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19128_ok,t19129_ok,t19130_ok,t19131_ok,t19132_ok,t19133_ok]
  decide +kernel
end Pure11L72
