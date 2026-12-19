import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t223939 : CertTree := (.conflictDup 0 3 7 10)
theorem t223939_ok : checkTreeNode 11 72 15 [2,1,14,5,8,12,9,6,4,7] [] [] t223939 = true := by
  decide +kernel
def t223938 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223938_ok : checkTreeNode 11 72 15 [2,1,0,5,8,12,9,6,4,7] [14] [] t223938 = true := by
  decide +kernel
def t215499 : CertTree := (.branch false t223938 [(2,t223939)])
theorem t215499_ok : checkTreeNode 11 72 14 [2,1,0,5,8,12,9,6,4,7] [] [] t215499 = true := by
  dsimp only [t215499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223938_ok,t223939_ok]
  decide +kernel
def t215498 : CertTree := (.conflictDup 1 4 7 10)
theorem t215498_ok : checkTreeNode 11 72 14 [2,1,13,5,9,6,10,8,4,7] [] [] t215498 = true := by
  decide +kernel
def t215497 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215497_ok : checkTreeNode 11 72 14 [2,1,0,5,9,6,10,8,4,7] [13] [] t215497 = true := by
  decide +kernel
def t215496 : CertTree := (.conflictDup 1 4 7 10)
theorem t215496_ok : checkTreeNode 11 72 14 [2,1,13,5,9,6,10,7,4,8] [] [] t215496 = true := by
  decide +kernel
def t215495 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215495_ok : checkTreeNode 11 72 14 [2,1,0,5,9,6,10,7,4,8] [13] [] t215495 = true := by
  decide +kernel
def t198214 : CertTree := (.advance 3 5 t215499)
theorem t198214_ok : checkTreeNode 11 72 13 [2,1,0,5,8,12,9,6,4,7] [] [] t198214 = true := by
  dsimp only [t198214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215499_ok]
  decide +kernel
def t198213 : CertTree := (.conflictDup 2 4 7 10)
theorem t198213_ok : checkTreeNode 11 72 13 [2,1,12,5,8,0,9,6,4,7] [] [] t198213 = true := by
  decide +kernel
def t198212 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198212_ok : checkTreeNode 11 72 13 [2,1,0,5,8,0,9,6,4,7] [12] [] t198212 = true := by
  decide +kernel
def t198211 : CertTree := (.conflictDup 0 4 6 9)
theorem t198211_ok : checkTreeNode 11 72 13 [2,1,12,5,8,9,6,10,4,7] [] [] t198211 = true := by
  decide +kernel
def t198210 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t198210_ok : checkTreeNode 11 72 13 [2,1,0,5,8,9,6,10,4,7] [12] [] t198210 = true := by
  decide +kernel
def t198209 : CertTree := (.branch false t215497 [(2,t215498)])
theorem t198209_ok : checkTreeNode 11 72 13 [2,1,0,5,9,6,10,8,4,7] [] [] t198209 = true := by
  dsimp only [t198209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215497_ok,t215498_ok]
  decide +kernel
def t198208 : CertTree := (.branch false t215495 [(2,t215496)])
theorem t198208_ok : checkTreeNode 11 72 13 [2,1,0,5,9,6,10,7,4,8] [] [] t198208 = true := by
  dsimp only [t198208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215495_ok,t215496_ok]
  decide +kernel
def t170463 : CertTree := (.branch false t198212 [(2,t198213),(5,t198214)])
theorem t170463_ok : checkTreeNode 11 72 12 [2,1,0,5,8,0,9,6,4,7] [] [] t170463 = true := by
  dsimp only [t170463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198212_ok,t198213_ok,t198214_ok]
  decide +kernel
def t170462 : CertTree := (.conflictDup 5 7 7 10)
theorem t170462_ok : checkTreeNode 11 72 12 [2,1,0,5,9,11,7,6,4,8] [] [] t170462 = true := by
  decide +kernel
def t170461 : CertTree := (.conflictDup 1 3 8 10)
theorem t170461_ok : checkTreeNode 11 72 12 [2,1,11,5,9,0,7,6,4,8] [] [] t170461 = true := by
  decide +kernel
def t170460 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170460_ok : checkTreeNode 11 72 12 [2,1,0,5,9,0,7,6,4,8] [11] [] t170460 = true := by
  decide +kernel
def t170459 : CertTree := (.conflictDup 4 6 7 10)
theorem t170459_ok : checkTreeNode 11 72 12 [2,1,0,5,11,7,9,6,4,8] [] [] t170459 = true := by
  decide +kernel
def t170458 : CertTree := (.conflictDup 1 3 8 10)
theorem t170458_ok : checkTreeNode 11 72 12 [2,1,11,5,0,7,9,6,4,8] [] [] t170458 = true := by
  decide +kernel
def t170457 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170457_ok : checkTreeNode 11 72 12 [2,1,0,5,0,7,9,6,4,8] [11] [] t170457 = true := by
  decide +kernel
def t170456 : CertTree := (.conflictDup 5 7 7 10)
theorem t170456_ok : checkTreeNode 11 72 12 [2,1,0,5,9,7,11,6,4,8] [] [] t170456 = true := by
  decide +kernel
def t170455 : CertTree := (.conflictDup 1 3 8 10)
theorem t170455_ok : checkTreeNode 11 72 12 [2,1,11,5,9,7,0,6,4,8] [] [] t170455 = true := by
  decide +kernel
def t170454 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170454_ok : checkTreeNode 11 72 12 [2,1,0,5,9,7,0,6,4,8] [11] [] t170454 = true := by
  decide +kernel
def t170453 : CertTree := (.conflictDup 5 7 7 10)
theorem t170453_ok : checkTreeNode 11 72 12 [2,1,0,5,7,11,8,6,4,9] [] [] t170453 = true := by
  decide +kernel
def t170452 : CertTree := (.conflictDup 0 4 7 10)
theorem t170452_ok : checkTreeNode 11 72 12 [2,1,11,5,7,0,8,6,4,9] [] [] t170452 = true := by
  decide +kernel
def t170451 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170451_ok : checkTreeNode 11 72 12 [2,1,0,5,7,0,8,6,4,9] [11] [] t170451 = true := by
  decide +kernel
def t170450 : CertTree := (.conflictDup 5 7 7 10)
theorem t170450_ok : checkTreeNode 11 72 12 [2,1,0,5,7,8,11,6,4,9] [] [] t170450 = true := by
  decide +kernel
def t170449 : CertTree := (.conflictDup 0 4 7 10)
theorem t170449_ok : checkTreeNode 11 72 12 [2,1,11,5,7,8,0,6,4,9] [] [] t170449 = true := by
  decide +kernel
def t170448 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170448_ok : checkTreeNode 11 72 12 [2,1,0,5,7,8,0,6,4,9] [11] [] t170448 = true := by
  decide +kernel
def t170447 : CertTree := (.branch false t198210 [(2,t198211)])
theorem t170447_ok : checkTreeNode 11 72 12 [2,1,0,5,8,9,6,10,4,7] [] [] t170447 = true := by
  dsimp only [t170447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198210_ok,t198211_ok]
  decide +kernel
def t170446 : CertTree := (.advance 7 9 t198209)
theorem t170446_ok : checkTreeNode 11 72 12 [2,1,0,5,9,6,10,8,4,7] [] [] t170446 = true := by
  dsimp only [t170446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198209_ok]
  decide +kernel
def t170445 : CertTree := (.advance 8 10 t198208)
theorem t170445_ok : checkTreeNode 11 72 12 [2,1,0,5,9,6,10,7,4,8] [] [] t170445 = true := by
  dsimp only [t170445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198208_ok]
  decide +kernel
def t134471 : CertTree := (.advance 8 10 t170463)
theorem t134471_ok : checkTreeNode 11 72 11 [2,1,0,5,8,0,9,6,4,7] [] [] t134471 = true := by
  dsimp only [t134471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170463_ok]
  decide +kernel
def t134470 : CertTree := (.branch false t170460 [(2,t170461),(5,t170462)])
theorem t134470_ok : checkTreeNode 11 72 11 [2,1,0,5,9,0,7,6,4,8] [] [] t134470 = true := by
  dsimp only [t134470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170460_ok,t170461_ok,t170462_ok]
  decide +kernel
def t134469 : CertTree := (.branch false t170457 [(2,t170458),(4,t170459)])
theorem t134469_ok : checkTreeNode 11 72 11 [2,1,0,5,0,7,9,6,4,8] [] [] t134469 = true := by
  dsimp only [t134469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170457_ok,t170458_ok,t170459_ok]
  decide +kernel
def t134468 : CertTree := (.branch false t170454 [(2,t170455),(6,t170456)])
theorem t134468_ok : checkTreeNode 11 72 11 [2,1,0,5,9,7,0,6,4,8] [] [] t134468 = true := by
  dsimp only [t134468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170454_ok,t170455_ok,t170456_ok]
  decide +kernel
def t134467 : CertTree := (.branch false t170451 [(2,t170452),(5,t170453)])
theorem t134467_ok : checkTreeNode 11 72 11 [2,1,0,5,7,0,8,6,4,9] [] [] t134467 = true := by
  dsimp only [t134467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170451_ok,t170452_ok,t170453_ok]
  decide +kernel
def t134466 : CertTree := (.branch false t170448 [(2,t170449),(6,t170450)])
theorem t134466_ok : checkTreeNode 11 72 11 [2,1,0,5,7,8,0,6,4,9] [] [] t134466 = true := by
  dsimp only [t134466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170448_ok,t170449_ok,t170450_ok]
  decide +kernel
def t134465 : CertTree := (.conflictDup 4 6 7 10)
theorem t134465_ok : checkTreeNode 11 72 11 [2,1,0,5,10,9,6,8,4,7] [] [] t134465 = true := by
  decide +kernel
def t134464 : CertTree := (.conflictDup 1 3 8 10)
theorem t134464_ok : checkTreeNode 11 72 11 [2,1,10,5,0,9,6,8,4,7] [] [] t134464 = true := by
  decide +kernel
def t134463 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134463_ok : checkTreeNode 11 72 11 [2,1,0,5,0,9,6,8,4,7] [10] [] t134463 = true := by
  decide +kernel
def t134462 : CertTree := (.conflictDup 3 5 6 8)
theorem t134462_ok : checkTreeNode 11 72 11 [2,1,0,5,10,8,6,9,4,7] [] [] t134462 = true := by
  decide +kernel
def t134461 : CertTree := (.conflictDup 1 3 8 10)
theorem t134461_ok : checkTreeNode 11 72 11 [2,1,10,5,0,8,6,9,4,7] [] [] t134461 = true := by
  decide +kernel
def t134460 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134460_ok : checkTreeNode 11 72 11 [2,1,0,5,0,8,6,9,4,7] [10] [] t134460 = true := by
  decide +kernel
def t134459 : CertTree := (.advance 8 10 t170447)
theorem t134459_ok : checkTreeNode 11 72 11 [2,1,0,5,8,9,6,10,4,7] [] [] t134459 = true := by
  dsimp only [t134459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170447_ok]
  decide +kernel
def t134458 : CertTree := (.conflictDup 1 3 8 10)
theorem t134458_ok : checkTreeNode 11 72 11 [2,1,10,5,8,9,6,0,4,7] [] [] t134458 = true := by
  decide +kernel
def t134457 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134457_ok : checkTreeNode 11 72 11 [2,1,0,5,8,9,6,0,4,7] [10] [] t134457 = true := by
  decide +kernel
def t134456 : CertTree := (.conflictDup 4 6 7 10)
theorem t134456_ok : checkTreeNode 11 72 11 [2,1,0,5,10,9,6,7,4,8] [] [] t134456 = true := by
  decide +kernel
def t134455 : CertTree := (.conflictDup 1 3 7 9)
theorem t134455_ok : checkTreeNode 11 72 11 [2,1,10,5,0,9,6,7,4,8] [] [] t134455 = true := by
  decide +kernel
def t134454 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134454_ok : checkTreeNode 11 72 11 [2,1,0,5,0,9,6,7,4,8] [10] [] t134454 = true := by
  decide +kernel
def t134453 : CertTree := (.conflictDup 4 6 7 10)
theorem t134453_ok : checkTreeNode 11 72 11 [2,1,0,5,9,10,6,7,4,8] [] [] t134453 = true := by
  decide +kernel
def t134452 : CertTree := (.conflictDup 1 3 7 9)
theorem t134452_ok : checkTreeNode 11 72 11 [2,1,10,5,9,0,6,7,4,8] [] [] t134452 = true := by
  decide +kernel
def t134451 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134451_ok : checkTreeNode 11 72 11 [2,1,0,5,9,0,6,7,4,8] [10] [] t134451 = true := by
  decide +kernel
def t134450 : CertTree := (.conflictDup 4 7 7 10)
theorem t134450_ok : checkTreeNode 11 72 11 [2,1,0,5,9,7,6,10,4,8] [] [] t134450 = true := by
  decide +kernel
def t134449 : CertTree := (.conflictDup 0 3 5 7)
theorem t134449_ok : checkTreeNode 11 72 11 [2,1,10,5,9,7,6,0,4,8] [] [] t134449 = true := by
  decide +kernel
def t134448 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134448_ok : checkTreeNode 11 72 11 [2,1,0,5,9,7,6,0,4,8] [10] [] t134448 = true := by
  decide +kernel
def t134447 : CertTree := (.conflictDup 5 7 7 9)
theorem t134447_ok : checkTreeNode 11 72 11 [2,1,0,5,7,8,6,10,4,9] [] [] t134447 = true := by
  decide +kernel
def t134446 : CertTree := (.conflictDup 0 3 8 10)
theorem t134446_ok : checkTreeNode 11 72 11 [2,1,10,5,7,8,6,0,4,9] [] [] t134446 = true := by
  decide +kernel
def t134445 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134445_ok : checkTreeNode 11 72 11 [2,1,0,5,7,8,6,0,4,9] [10] [] t134445 = true := by
  decide +kernel
def t134444 : CertTree := (.conflictDup 3 6 6 9)
theorem t134444_ok : checkTreeNode 11 72 11 [2,1,0,5,10,6,9,8,4,7] [] [] t134444 = true := by
  decide +kernel
def t134443 : CertTree := (.conflictDup 1 3 8 10)
theorem t134443_ok : checkTreeNode 11 72 11 [2,1,10,5,0,6,9,8,4,7] [] [] t134443 = true := by
  decide +kernel
def t134442 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134442_ok : checkTreeNode 11 72 11 [2,1,0,5,0,6,9,8,4,7] [10] [] t134442 = true := by
  decide +kernel
def t134441 : CertTree := (.advance 8 10 t170446)
theorem t134441_ok : checkTreeNode 11 72 11 [2,1,0,5,9,6,10,8,4,7] [] [] t134441 = true := by
  dsimp only [t134441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170446_ok]
  decide +kernel
def t134440 : CertTree := (.conflictDup 1 3 8 10)
theorem t134440_ok : checkTreeNode 11 72 11 [2,1,10,5,9,6,0,8,4,7] [] [] t134440 = true := by
  decide +kernel
def t134439 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t134439_ok : checkTreeNode 11 72 11 [2,1,0,5,9,6,0,8,4,7] [10] [] t134439 = true := by
  decide +kernel
def t134438 : CertTree := (.conflictDup 3 6 6 9)
theorem t134438_ok : checkTreeNode 11 72 11 [2,1,0,5,10,6,8,9,4,7] [] [] t134438 = true := by
  decide +kernel
def t134437 : CertTree := (.conflictDup 1 3 8 10)
theorem t134437_ok : checkTreeNode 11 72 11 [2,1,10,5,0,6,8,9,4,7] [] [] t134437 = true := by
  decide +kernel
def t134436 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134436_ok : checkTreeNode 11 72 11 [2,1,0,5,0,6,8,9,4,7] [10] [] t134436 = true := by
  decide +kernel
def t134435 : CertTree := (.conflictDup 4 6 7 9)
theorem t134435_ok : checkTreeNode 11 72 11 [2,1,0,5,8,6,9,10,4,7] [] [] t134435 = true := by
  decide +kernel
def t134434 : CertTree := (.conflictDup 1 3 8 10)
theorem t134434_ok : checkTreeNode 11 72 11 [2,1,10,5,8,6,9,0,4,7] [] [] t134434 = true := by
  decide +kernel
def t134433 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134433_ok : checkTreeNode 11 72 11 [2,1,0,5,8,6,9,0,4,7] [10] [] t134433 = true := by
  decide +kernel
def t134432 : CertTree := (.conflictDup 4 6 6 8)
theorem t134432_ok : checkTreeNode 11 72 11 [2,1,0,5,10,6,9,7,4,8] [] [] t134432 = true := by
  decide +kernel
def t134431 : CertTree := (.conflictDup 1 3 7 9)
theorem t134431_ok : checkTreeNode 11 72 11 [2,1,10,5,0,6,9,7,4,8] [] [] t134431 = true := by
  decide +kernel
def t134430 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134430_ok : checkTreeNode 11 72 11 [2,1,0,5,0,6,9,7,4,8] [10] [] t134430 = true := by
  decide +kernel
def t134429 : CertTree := (.advance 7 9 t170445)
theorem t134429_ok : checkTreeNode 11 72 11 [2,1,0,5,9,6,10,7,4,8] [] [] t134429 = true := by
  dsimp only [t134429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170445_ok]
  decide +kernel
def t134428 : CertTree := (.conflictDup 1 3 7 9)
theorem t134428_ok : checkTreeNode 11 72 11 [2,1,10,5,9,6,0,7,4,8] [] [] t134428 = true := by
  decide +kernel
def t134427 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t134427_ok : checkTreeNode 11 72 11 [2,1,0,5,9,6,0,7,4,8] [10] [] t134427 = true := by
  decide +kernel
def t134426 : CertTree := (.conflictDup 4 7 7 10)
theorem t134426_ok : checkTreeNode 11 72 11 [2,1,0,5,9,6,7,10,4,8] [] [] t134426 = true := by
  decide +kernel
def t134425 : CertTree := (.conflictDup 0 3 5 7)
theorem t134425_ok : checkTreeNode 11 72 11 [2,1,10,5,9,6,7,0,4,8] [] [] t134425 = true := by
  decide +kernel
def t134424 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134424_ok : checkTreeNode 11 72 11 [2,1,0,5,9,6,7,0,4,8] [10] [] t134424 = true := by
  decide +kernel
def t134423 : CertTree := (.conflictDup 3 6 7 10)
theorem t134423_ok : checkTreeNode 11 72 11 [2,1,0,5,6,10,7,9,4,8] [] [] t134423 = true := by
  decide +kernel
def t134422 : CertTree := (.conflictDup 2 5 7 10)
theorem t134422_ok : checkTreeNode 11 72 11 [2,1,10,5,6,0,7,9,4,8] [] [] t134422 = true := by
  decide +kernel
def t134421 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134421_ok : checkTreeNode 11 72 11 [2,1,0,5,6,0,7,9,4,8] [10] [] t134421 = true := by
  decide +kernel
def t134420 : CertTree := (.conflictDup 4 7 7 10)
theorem t134420_ok : checkTreeNode 11 72 11 [2,1,0,5,6,9,7,10,4,8] [] [] t134420 = true := by
  decide +kernel
def t134419 : CertTree := (.conflictDup 1 4 5 7)
theorem t134419_ok : checkTreeNode 11 72 11 [2,1,10,5,6,9,7,0,4,8] [] [] t134419 = true := by
  decide +kernel
def t134418 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134418_ok : checkTreeNode 11 72 11 [2,1,0,5,6,9,7,0,4,8] [10] [] t134418 = true := by
  decide +kernel
def t134417 : CertTree := (.conflictDup 3 6 7 10)
theorem t134417_ok : checkTreeNode 11 72 11 [2,1,0,5,6,10,7,8,4,9] [] [] t134417 = true := by
  decide +kernel
def t134416 : CertTree := (.conflictDup 0 3 8 10)
theorem t134416_ok : checkTreeNode 11 72 11 [2,1,10,5,6,0,7,8,4,9] [] [] t134416 = true := by
  decide +kernel
def t134415 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134415_ok : checkTreeNode 11 72 11 [2,1,0,5,6,0,7,8,4,9] [10] [] t134415 = true := by
  decide +kernel
def t134414 : CertTree := (.conflictDup 4 6 7 9)
theorem t134414_ok : checkTreeNode 11 72 11 [2,1,0,5,6,8,7,10,4,9] [] [] t134414 = true := by
  decide +kernel
def t134413 : CertTree := (.conflictDup 0 3 8 10)
theorem t134413_ok : checkTreeNode 11 72 11 [2,1,10,5,6,8,7,0,4,9] [] [] t134413 = true := by
  decide +kernel
def t134412 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134412_ok : checkTreeNode 11 72 11 [2,1,0,5,6,8,7,0,4,9] [10] [] t134412 = true := by
  decide +kernel
def t134411 : CertTree := (.conflictDup 4 7 7 10)
theorem t134411_ok : checkTreeNode 11 72 11 [2,1,0,5,6,7,9,10,4,8] [] [] t134411 = true := by
  decide +kernel
def t134410 : CertTree := (.conflictDup 1 4 5 7)
theorem t134410_ok : checkTreeNode 11 72 11 [2,1,10,5,6,7,9,0,4,8] [] [] t134410 = true := by
  decide +kernel
def t134409 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134409_ok : checkTreeNode 11 72 11 [2,1,0,5,6,7,9,0,4,8] [10] [] t134409 = true := by
  decide +kernel
def t95396 : CertTree := (.conflictDup 5 7 7 10)
theorem t95396_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,8,6,4,7] [] [] t95396 = true := by
  decide +kernel
def t95395 : CertTree := (.conflictDup 3 5 6 8)
theorem t95395_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,8,6,4,7] [] [] t95395 = true := by
  decide +kernel
def t95394 : CertTree := (.conflictDup 0 4 7 10)
theorem t95394_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,8,6,4,7] [] [] t95394 = true := by
  decide +kernel
def t95393 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t95393_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,8,6,4,7] [9] [] t95393 = true := by
  decide +kernel
def t95392 : CertTree := (.conflictDup 5 7 7 10)
theorem t95392_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,9,6,4,7] [] [] t95392 = true := by
  decide +kernel
def t95391 : CertTree := (.conflictDup 4 6 7 10)
theorem t95391_ok : checkTreeNode 11 72 10 [2,1,0,5,9,8,0,6,4,7] [] [] t95391 = true := by
  decide +kernel
def t95390 : CertTree := (.conflictDup 0 4 7 10)
theorem t95390_ok : checkTreeNode 11 72 10 [2,1,9,5,0,8,0,6,4,7] [] [] t95390 = true := by
  decide +kernel
def t95389 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95389_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,0,6,4,7] [9] [] t95389 = true := by
  decide +kernel
def t95388 : CertTree := (.advance 7 9 t134471)
theorem t95388_ok : checkTreeNode 11 72 10 [2,1,0,5,8,0,9,6,4,7] [] [] t95388 = true := by
  dsimp only [t95388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134471_ok]
  decide +kernel
def t95387 : CertTree := (.conflictDup 4 6 7 10)
theorem t95387_ok : checkTreeNode 11 72 10 [2,1,0,5,8,9,0,6,4,7] [] [] t95387 = true := by
  decide +kernel
def t95386 : CertTree := (.conflictDup 0 4 7 10)
theorem t95386_ok : checkTreeNode 11 72 10 [2,1,9,5,8,0,0,6,4,7] [] [] t95386 = true := by
  decide +kernel
def t95385 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t95385_ok : checkTreeNode 11 72 10 [2,1,0,5,8,0,0,6,4,7] [9] [] t95385 = true := by
  decide +kernel
def t95384 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t95384_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,7,6,4,8] [] [] t95384 = true := by
  decide +kernel
def t95383 : CertTree := (.advance 7 9 t134470)
theorem t95383_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,7,6,4,8] [] [] t95383 = true := by
  dsimp only [t95383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134470_ok]
  decide +kernel
def t95382 : CertTree := (.conflictDup 0 3 8 10)
theorem t95382_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,7,6,4,8] [] [] t95382 = true := by
  decide +kernel
def t95381 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t95381_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,7,6,4,8] [9] [] t95381 = true := by
  decide +kernel
def t95380 : CertTree := (.advance 7 9 t134469)
theorem t95380_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,9,6,4,8] [] [] t95380 = true := by
  dsimp only [t95380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134469_ok]
  decide +kernel
def t95379 : CertTree := (.advance 7 9 t134468)
theorem t95379_ok : checkTreeNode 11 72 10 [2,1,0,5,9,7,0,6,4,8] [] [] t95379 = true := by
  dsimp only [t95379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134468_ok]
  decide +kernel
def t95378 : CertTree := (.conflictDup 0 3 8 10)
theorem t95378_ok : checkTreeNode 11 72 10 [2,1,9,5,0,7,0,6,4,8] [] [] t95378 = true := by
  decide +kernel
def t95377 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95377_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,0,6,4,8] [9] [] t95377 = true := by
  decide +kernel
def t95376 : CertTree := (.conflictDup 3 5 8 10)
theorem t95376_ok : checkTreeNode 11 72 10 [2,1,0,5,8,7,0,6,4,9] [] [] t95376 = true := by
  decide +kernel
def t95375 : CertTree := (.conflictDup 4 6 6 8)
theorem t95375_ok : checkTreeNode 11 72 10 [2,1,0,5,8,7,9,6,4,0] [] [] t95375 = true := by
  decide +kernel
def t95374 : CertTree := (.conflictDup 1 3 7 9)
theorem t95374_ok : checkTreeNode 11 72 10 [2,1,9,5,8,7,0,6,4,0] [] [] t95374 = true := by
  decide +kernel
def t95373 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t95373_ok : checkTreeNode 11 72 10 [2,1,0,5,8,7,0,6,4,0] [9] [] t95373 = true := by
  decide +kernel
def t95372 : CertTree := (.advance 7 9 t134467)
theorem t95372_ok : checkTreeNode 11 72 10 [2,1,0,5,7,0,8,6,4,9] [] [] t95372 = true := by
  dsimp only [t95372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134467_ok]
  decide +kernel
def t95371 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t95371_ok : checkTreeNode 11 72 10 [2,1,0,5,7,9,8,6,4,0] [] [] t95371 = true := by
  decide +kernel
def t95370 : CertTree := (.conflictDup 1 3 7 9)
theorem t95370_ok : checkTreeNode 11 72 10 [2,1,9,5,7,0,8,6,4,0] [] [] t95370 = true := by
  decide +kernel
def t95369 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t95369_ok : checkTreeNode 11 72 10 [2,1,0,5,7,0,8,6,4,0] [9] [] t95369 = true := by
  decide +kernel
def t95368 : CertTree := (.advance 7 9 t134466)
theorem t95368_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,0,6,4,9] [] [] t95368 = true := by
  dsimp only [t95368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134466_ok]
  decide +kernel
def t95367 : CertTree := (.conflictDup 4 6 6 8)
theorem t95367_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,9,6,4,0] [] [] t95367 = true := by
  decide +kernel
def t95366 : CertTree := (.conflictDup 1 3 7 9)
theorem t95366_ok : checkTreeNode 11 72 10 [2,1,9,5,7,8,0,6,4,0] [] [] t95366 = true := by
  decide +kernel
def t95365 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t95365_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,0,6,4,0] [9] [] t95365 = true := by
  decide +kernel
def t95364 : CertTree := (.branch false t134463 [(2,t134464),(4,t134465)])
theorem t95364_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,6,8,4,7] [] [] t95364 = true := by
  dsimp only [t95364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134463_ok,t134464_ok,t134465_ok]
  decide +kernel
def t95363 : CertTree := (.conflictDup 3 5 6 8)
theorem t95363_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,6,8,4,7] [] [] t95363 = true := by
  decide +kernel
def t95362 : CertTree := (.conflictDup 0 3 7 9)
theorem t95362_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,6,8,4,7] [] [] t95362 = true := by
  decide +kernel
def t95361 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t95361_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,6,8,4,7] [9] [] t95361 = true := by
  decide +kernel
def t95360 : CertTree := (.branch false t134460 [(2,t134461),(4,t134462)])
theorem t95360_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,6,9,4,7] [] [] t95360 = true := by
  dsimp only [t95360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134460_ok,t134461_ok,t134462_ok]
  decide +kernel
def t95359 : CertTree := (.conflictDup 3 5 5 7)
theorem t95359_ok : checkTreeNode 11 72 10 [2,1,0,5,9,8,6,0,4,7] [] [] t95359 = true := by
  decide +kernel
def t95358 : CertTree := (.conflictDup 2 4 5 7)
theorem t95358_ok : checkTreeNode 11 72 10 [2,1,9,5,0,8,6,0,4,7] [] [] t95358 = true := by
  decide +kernel
def t95357 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t95357_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,6,0,4,7] [9] [] t95357 = true := by
  decide +kernel
def t95356 : CertTree := (.conflictDup 3 5 7 9)
theorem t95356_ok : checkTreeNode 11 72 10 [2,1,0,5,8,0,6,9,4,7] [] [] t95356 = true := by
  decide +kernel
def t95355 : CertTree := (.branch false t134457 [(2,t134458),(7,t134459)])
theorem t95355_ok : checkTreeNode 11 72 10 [2,1,0,5,8,9,6,0,4,7] [] [] t95355 = true := by
  dsimp only [t95355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134457_ok,t134458_ok,t134459_ok]
  decide +kernel
def t95354 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t95354_ok : checkTreeNode 11 72 10 [2,1,9,5,8,0,6,0,4,7] [] [] t95354 = true := by
  decide +kernel
def t95353 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t95353_ok : checkTreeNode 11 72 10 [2,1,0,5,8,0,6,0,4,7] [9] [] t95353 = true := by
  decide +kernel
def t95352 : CertTree := (.branch false t134454 [(2,t134455),(4,t134456)])
theorem t95352_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,6,7,4,8] [] [] t95352 = true := by
  dsimp only [t95352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134454_ok,t134455_ok,t134456_ok]
  decide +kernel
def t95351 : CertTree := (.branch false t134451 [(2,t134452),(5,t134453)])
theorem t95351_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,6,7,4,8] [] [] t95351 = true := by
  dsimp only [t95351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134451_ok,t134452_ok,t134453_ok]
  decide +kernel
def t95350 : CertTree := (.conflictDup 0 3 8 10)
theorem t95350_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,6,7,4,8] [] [] t95350 = true := by
  decide +kernel
def t95349 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t95349_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,6,7,4,8] [9] [] t95349 = true := by
  decide +kernel
def t95348 : CertTree := (.conflictDup 5 7 7 9)
theorem t95348_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,6,9,4,8] [] [] t95348 = true := by
  decide +kernel
def t95347 : CertTree := (.branch false t134448 [(2,t134449),(7,t134450)])
theorem t95347_ok : checkTreeNode 11 72 10 [2,1,0,5,9,7,6,0,4,8] [] [] t95347 = true := by
  dsimp only [t95347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134448_ok,t134449_ok,t134450_ok]
  decide +kernel
def t95346 : CertTree := (.conflictDup 0 3 8 10)
theorem t95346_ok : checkTreeNode 11 72 10 [2,1,9,5,0,7,6,0,4,8] [] [] t95346 = true := by
  decide +kernel
def t95345 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t95345_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,6,0,4,8] [9] [] t95345 = true := by
  decide +kernel
def t95344 : CertTree := (.branch false t134445 [(2,t134446),(7,t134447)])
theorem t95344_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,6,0,4,9] [] [] t95344 = true := by
  dsimp only [t95344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134445_ok,t134446_ok,t134447_ok]
  decide +kernel
def t95343 : CertTree := (.conflictDup 4 6 6 8)
theorem t95343_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,6,9,4,0] [] [] t95343 = true := by
  decide +kernel
def t95342 : CertTree := (.conflictDup 2 4 5 7)
theorem t95342_ok : checkTreeNode 11 72 10 [2,1,9,5,7,8,6,0,4,0] [] [] t95342 = true := by
  decide +kernel
def t95341 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t95341_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,6,0,4,0] [9] [] t95341 = true := by
  decide +kernel
def t95340 : CertTree := (.branch false t134442 [(2,t134443),(4,t134444)])
theorem t95340_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,9,8,4,7] [] [] t95340 = true := by
  dsimp only [t95340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134442_ok,t134443_ok,t134444_ok]
  decide +kernel
def t95339 : CertTree := (.branch false t134439 [(2,t134440),(6,t134441)])
theorem t95339_ok : checkTreeNode 11 72 10 [2,1,0,5,9,6,0,8,4,7] [] [] t95339 = true := by
  dsimp only [t95339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134439_ok,t134440_ok,t134441_ok]
  decide +kernel
def t95338 : CertTree := (.conflictDup 0 3 7 9)
theorem t95338_ok : checkTreeNode 11 72 10 [2,1,9,5,0,6,0,8,4,7] [] [] t95338 = true := by
  decide +kernel
def t95337 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95337_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,0,8,4,7] [9] [] t95337 = true := by
  decide +kernel
def t95336 : CertTree := (.branch false t134436 [(2,t134437),(4,t134438)])
theorem t95336_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,8,9,4,7] [] [] t95336 = true := by
  dsimp only [t95336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134436_ok,t134437_ok,t134438_ok]
  decide +kernel
def t95335 : CertTree := (.conflictDup 3 5 5 7)
theorem t95335_ok : checkTreeNode 11 72 10 [2,1,0,5,9,6,8,0,4,7] [] [] t95335 = true := by
  decide +kernel
def t95334 : CertTree := (.conflictDup 2 4 5 7)
theorem t95334_ok : checkTreeNode 11 72 10 [2,1,9,5,0,6,8,0,4,7] [] [] t95334 = true := by
  decide +kernel
def t95333 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t95333_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,8,0,4,7] [9] [] t95333 = true := by
  decide +kernel
def t95332 : CertTree := (.conflictDup 3 5 7 9)
theorem t95332_ok : checkTreeNode 11 72 10 [2,1,0,5,8,6,0,9,4,7] [] [] t95332 = true := by
  decide +kernel
def t95331 : CertTree := (.branch false t134433 [(2,t134434),(7,t134435)])
theorem t95331_ok : checkTreeNode 11 72 10 [2,1,0,5,8,6,9,0,4,7] [] [] t95331 = true := by
  dsimp only [t95331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134433_ok,t134434_ok,t134435_ok]
  decide +kernel
def t95330 : CertTree := (.conflictDup 2 4 4 6)
theorem t95330_ok : checkTreeNode 11 72 10 [2,1,9,5,8,6,0,0,4,7] [] [] t95330 = true := by
  decide +kernel
def t95329 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t95329_ok : checkTreeNode 11 72 10 [2,1,0,5,8,6,0,0,4,7] [9] [] t95329 = true := by
  decide +kernel
def t95328 : CertTree := (.branch false t134430 [(2,t134431),(4,t134432)])
theorem t95328_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,9,7,4,8] [] [] t95328 = true := by
  dsimp only [t95328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134430_ok,t134431_ok,t134432_ok]
  decide +kernel
def t95327 : CertTree := (.branch false t134427 [(2,t134428),(6,t134429)])
theorem t95327_ok : checkTreeNode 11 72 10 [2,1,0,5,9,6,0,7,4,8] [] [] t95327 = true := by
  dsimp only [t95327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134427_ok,t134428_ok,t134429_ok]
  decide +kernel
def t95326 : CertTree := (.conflictDup 0 3 8 10)
theorem t95326_ok : checkTreeNode 11 72 10 [2,1,9,5,0,6,0,7,4,8] [] [] t95326 = true := by
  decide +kernel
def t95325 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95325_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,0,7,4,8] [9] [] t95325 = true := by
  decide +kernel
def t95324 : CertTree := (.conflictDup 3 5 8 10)
theorem t95324_ok : checkTreeNode 11 72 10 [2,1,0,5,8,6,0,7,4,9] [] [] t95324 = true := by
  decide +kernel
def t95323 : CertTree := (.dual 9999 [(667,p 0xa94a48a520528e2c518820c2),(666,p 0xa94a48a520528e2c418820c2),(4667,p 0x5294)] [])
theorem t95323_ok : checkTreeNode 11 72 10 [2,1,0,5,8,6,9,7,4,0] [] [] t95323 = true := by
  decide +kernel
def t95322 : CertTree := (.conflictDup 2 4 4 6)
theorem t95322_ok : checkTreeNode 11 72 10 [2,1,9,5,8,6,0,7,4,0] [] [] t95322 = true := by
  decide +kernel
def t95321 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t95321_ok : checkTreeNode 11 72 10 [2,1,0,5,8,6,0,7,4,0] [9] [] t95321 = true := by
  decide +kernel
def t95320 : CertTree := (.conflictDup 5 7 7 9)
theorem t95320_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,7,9,4,8] [] [] t95320 = true := by
  decide +kernel
def t95319 : CertTree := (.branch false t134424 [(2,t134425),(7,t134426)])
theorem t95319_ok : checkTreeNode 11 72 10 [2,1,0,5,9,6,7,0,4,8] [] [] t95319 = true := by
  dsimp only [t95319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134424_ok,t134425_ok,t134426_ok]
  decide +kernel
def t95318 : CertTree := (.conflictDup 0 3 8 10)
theorem t95318_ok : checkTreeNode 11 72 10 [2,1,9,5,0,6,7,0,4,8] [] [] t95318 = true := by
  decide +kernel
def t95317 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t95317_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,7,0,4,8] [9] [] t95317 = true := by
  decide +kernel
def t95316 : CertTree := (.conflictDup 4 6 8 10)
theorem t95316_ok : checkTreeNode 11 72 10 [2,1,0,5,7,6,8,0,4,9] [] [] t95316 = true := by
  decide +kernel
def t95315 : CertTree := (.conflictDup 4 6 7 9)
theorem t95315_ok : checkTreeNode 11 72 10 [2,1,0,5,7,6,8,9,4,0] [] [] t95315 = true := by
  decide +kernel
def t95314 : CertTree := (.conflictDup 2 4 5 7)
theorem t95314_ok : checkTreeNode 11 72 10 [2,1,9,5,7,6,8,0,4,0] [] [] t95314 = true := by
  decide +kernel
def t95313 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t95313_ok : checkTreeNode 11 72 10 [2,1,0,5,7,6,8,0,4,0] [9] [] t95313 = true := by
  decide +kernel
def t95312 : CertTree := (.branch false t134421 [(2,t134422),(5,t134423)])
theorem t95312_ok : checkTreeNode 11 72 10 [2,1,0,5,6,0,7,9,4,8] [] [] t95312 = true := by
  dsimp only [t95312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134421_ok,t134422_ok,t134423_ok]
  decide +kernel
def t95311 : CertTree := (.branch false t134418 [(2,t134419),(7,t134420)])
theorem t95311_ok : checkTreeNode 11 72 10 [2,1,0,5,6,9,7,0,4,8] [] [] t95311 = true := by
  dsimp only [t95311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134418_ok,t134419_ok,t134420_ok]
  decide +kernel
def t95310 : CertTree := (.conflictDup 0 3 8 10)
theorem t95310_ok : checkTreeNode 11 72 10 [2,1,9,5,6,0,7,0,4,8] [] [] t95310 = true := by
  decide +kernel
def t95309 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t95309_ok : checkTreeNode 11 72 10 [2,1,0,5,6,0,7,0,4,8] [9] [] t95309 = true := by
  decide +kernel
def t95308 : CertTree := (.branch false t134415 [(2,t134416),(5,t134417)])
theorem t95308_ok : checkTreeNode 11 72 10 [2,1,0,5,6,0,7,8,4,9] [] [] t95308 = true := by
  dsimp only [t95308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134415_ok,t134416_ok,t134417_ok]
  decide +kernel
def t95307 : CertTree := (.conflictDup 4 6 6 8)
theorem t95307_ok : checkTreeNode 11 72 10 [2,1,0,5,6,9,7,8,4,0] [] [] t95307 = true := by
  decide +kernel
def t95306 : CertTree := (.conflictDup 0 3 7 9)
theorem t95306_ok : checkTreeNode 11 72 10 [2,1,9,5,6,0,7,8,4,0] [] [] t95306 = true := by
  decide +kernel
def t95305 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t95305_ok : checkTreeNode 11 72 10 [2,1,0,5,6,0,7,8,4,0] [9] [] t95305 = true := by
  decide +kernel
def t95304 : CertTree := (.branch false t134412 [(2,t134413),(7,t134414)])
theorem t95304_ok : checkTreeNode 11 72 10 [2,1,0,5,6,8,7,0,4,9] [] [] t95304 = true := by
  dsimp only [t95304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134412_ok,t134413_ok,t134414_ok]
  decide +kernel
def t95303 : CertTree := (.dual 10000 [(833,p 0xa94a48a520528e34618830c2),(834,p 0x2a5292),(5000,p 0x5294)] [])
theorem t95303_ok : checkTreeNode 11 72 10 [2,1,0,5,6,8,7,9,4,0] [] [] t95303 = true := by
  decide +kernel
def t95302 : CertTree := (.conflictDup 1 4 5 7)
theorem t95302_ok : checkTreeNode 11 72 10 [2,1,9,5,6,8,7,0,4,0] [] [] t95302 = true := by
  decide +kernel
def t95301 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t95301_ok : checkTreeNode 11 72 10 [2,1,0,5,6,8,7,0,4,0] [9] [] t95301 = true := by
  decide +kernel
def t95300 : CertTree := (.conflictDup 4 6 7 9)
theorem t95300_ok : checkTreeNode 11 72 10 [2,1,0,5,6,7,0,9,4,8] [] [] t95300 = true := by
  decide +kernel
def t95299 : CertTree := (.branch false t134409 [(2,t134410),(7,t134411)])
theorem t95299_ok : checkTreeNode 11 72 10 [2,1,0,5,6,7,9,0,4,8] [] [] t95299 = true := by
  dsimp only [t95299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134409_ok,t134410_ok,t134411_ok]
  decide +kernel
def t95298 : CertTree := (.conflictDup 0 3 8 10)
theorem t95298_ok : checkTreeNode 11 72 10 [2,1,9,5,6,7,0,0,4,8] [] [] t95298 = true := by
  decide +kernel
def t95297 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t95297_ok : checkTreeNode 11 72 10 [2,1,0,5,6,7,0,0,4,8] [9] [] t95297 = true := by
  decide +kernel
def t95296 : CertTree := (.conflictDup 4 6 8 10)
theorem t95296_ok : checkTreeNode 11 72 10 [2,1,0,5,6,7,0,8,4,9] [] [] t95296 = true := by
  decide +kernel
def t95295 : CertTree := (.dual 10000 [(833,p 0xa94a48a520528e34618830c2),(834,p 0x2a5292),(5000,p 0x5294)] [])
theorem t95295_ok : checkTreeNode 11 72 10 [2,1,0,5,6,7,9,8,4,0] [] [] t95295 = true := by
  decide +kernel
def t95294 : CertTree := (.conflictDup 0 3 7 9)
theorem t95294_ok : checkTreeNode 11 72 10 [2,1,9,5,6,7,0,8,4,0] [] [] t95294 = true := by
  decide +kernel
def t95293 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t95293_ok : checkTreeNode 11 72 10 [2,1,0,5,6,7,0,8,4,0] [9] [] t95293 = true := by
  decide +kernel
def t95292 : CertTree := (.conflictDup 4 6 8 10)
theorem t95292_ok : checkTreeNode 11 72 10 [2,1,0,5,6,7,8,0,4,9] [] [] t95292 = true := by
  decide +kernel
def t95291 : CertTree := (.conflictDup 4 6 7 9)
theorem t95291_ok : checkTreeNode 11 72 10 [2,1,0,5,6,7,8,9,4,0] [] [] t95291 = true := by
  decide +kernel
def t95290 : CertTree := (.conflictDup 1 4 5 7)
theorem t95290_ok : checkTreeNode 11 72 10 [2,1,9,5,6,7,8,0,4,0] [] [] t95290 = true := by
  decide +kernel
def t95289 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t95289_ok : checkTreeNode 11 72 10 [2,1,0,5,6,7,8,0,4,0] [9] [] t95289 = true := by
  decide +kernel
def t58164 : CertTree := (.branch false t95393 [(2,t95394),(4,t95395),(5,t95396)])
theorem t58164_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,8,6,4,7] [] [] t58164 = true := by
  dsimp only [t58164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95393_ok,t95394_ok,t95395_ok,t95396_ok]
  decide +kernel
def t58163 : CertTree := (.branch false t95389 [(2,t95390),(4,t95391),(6,t95392)])
theorem t58163_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,0,6,4,7] [] [] t58163 = true := by
  dsimp only [t58163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95389_ok,t95390_ok,t95391_ok,t95392_ok]
  decide +kernel
def t58162 : CertTree := (.branch false t95385 [(2,t95386),(5,t95387),(6,t95388)])
theorem t58162_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,0,6,4,7] [] [] t58162 = true := by
  dsimp only [t58162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95385_ok,t95386_ok,t95387_ok,t95388_ok]
  decide +kernel
def t58161 : CertTree := (.conflictDup 0 3 8 10)
theorem t58161_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,0,6,4,7] [] [] t58161 = true := by
  decide +kernel
def t58160 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t58160_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,0,6,4,7] [8] [] t58160 = true := by
  decide +kernel
def t58159 : CertTree := (.branch false t95381 [(2,t95382),(4,t95383),(5,t95384)])
theorem t58159_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,7,6,4,8] [] [] t58159 = true := by
  dsimp only [t58159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95381_ok,t95382_ok,t95383_ok,t95384_ok]
  decide +kernel
def t58158 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t58158_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,7,6,4,0] [] [] t58158 = true := by
  decide +kernel
def t58157 : CertTree := (.conflictDup 3 5 6 8)
theorem t58157_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,7,6,4,0] [] [] t58157 = true := by
  decide +kernel
def t58156 : CertTree := (.conflictDup 2 4 6 8)
theorem t58156_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,7,6,4,0] [] [] t58156 = true := by
  decide +kernel
def t58155 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t58155_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,7,6,4,0] [8] [] t58155 = true := by
  decide +kernel
def t58154 : CertTree := (.branch false t95377 [(2,t95378),(4,t95379),(6,t95380)])
theorem t58154_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,0,6,4,8] [] [] t58154 = true := by
  dsimp only [t58154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95377_ok,t95378_ok,t95379_ok,t95380_ok]
  decide +kernel
def t58153 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t58153_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,8,6,4,0] [] [] t58153 = true := by
  decide +kernel
def t58152 : CertTree := (.branch false t95373 [(2,t95374),(6,t95375),(9,t95376)])
theorem t58152_ok : checkTreeNode 11 72 9 [2,1,0,5,8,7,0,6,4,0] [] [] t58152 = true := by
  dsimp only [t58152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95373_ok,t95374_ok,t95375_ok,t95376_ok]
  decide +kernel
def t58151 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t58151_ok : checkTreeNode 11 72 9 [2,1,8,5,0,7,0,6,4,0] [] [] t58151 = true := by
  decide +kernel
def t58150 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t58150_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,0,6,4,0] [8] [] t58150 = true := by
  decide +kernel
def t58149 : CertTree := (.conflictDup 3 5 8 10)
theorem t58149_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,0,6,4,8] [] [] t58149 = true := by
  decide +kernel
def t58148 : CertTree := (.branch false t95369 [(2,t95370),(5,t95371),(9,t95372)])
theorem t58148_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,8,6,4,0] [] [] t58148 = true := by
  dsimp only [t58148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95369_ok,t95370_ok,t95371_ok,t95372_ok]
  decide +kernel
def t58147 : CertTree := (.branch false t95365 [(2,t95366),(6,t95367),(9,t95368)])
theorem t58147_ok : checkTreeNode 11 72 9 [2,1,0,5,7,8,0,6,4,0] [] [] t58147 = true := by
  dsimp only [t58147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95365_ok,t95366_ok,t95367_ok,t95368_ok]
  decide +kernel
def t58146 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t58146_ok : checkTreeNode 11 72 9 [2,1,8,5,7,0,0,6,4,0] [] [] t58146 = true := by
  decide +kernel
def t58145 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t58145_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,0,6,4,0] [8] [] t58145 = true := by
  decide +kernel
def t58144 : CertTree := (.branch false t95361 [(2,t95362),(4,t95363),(5,t95364)])
theorem t58144_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,6,8,4,7] [] [] t58144 = true := by
  dsimp only [t58144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95361_ok,t95362_ok,t95363_ok,t95364_ok]
  decide +kernel
def t58143 : CertTree := (.branch false t95357 [(2,t95358),(4,t95359),(7,t95360)])
theorem t58143_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,6,0,4,7] [] [] t58143 = true := by
  dsimp only [t58143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95357_ok,t95358_ok,t95359_ok,t95360_ok]
  decide +kernel
def t58142 : CertTree := (.branch false t95353 [(2,t95354),(5,t95355),(7,t95356)])
theorem t58142_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,6,0,4,7] [] [] t58142 = true := by
  dsimp only [t58142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95353_ok,t95354_ok,t95355_ok,t95356_ok]
  decide +kernel
def t58141 : CertTree := (.conflictDup 0 3 8 10)
theorem t58141_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,6,0,4,7] [] [] t58141 = true := by
  decide +kernel
def t58140 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t58140_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,6,0,4,7] [8] [] t58140 = true := by
  decide +kernel
def t58139 : CertTree := (.branch false t95349 [(2,t95350),(4,t95351),(5,t95352)])
theorem t58139_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,6,7,4,8] [] [] t58139 = true := by
  dsimp only [t58139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95349_ok,t95350_ok,t95351_ok,t95352_ok]
  decide +kernel
def t58138 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t58138_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,6,7,4,0] [] [] t58138 = true := by
  decide +kernel
def t58137 : CertTree := (.conflictDup 3 5 6 8)
theorem t58137_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,6,7,4,0] [] [] t58137 = true := by
  decide +kernel
def t58136 : CertTree := (.conflictDup 0 3 7 9)
theorem t58136_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,6,7,4,0] [] [] t58136 = true := by
  decide +kernel
def t58135 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t58135_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,6,7,4,0] [8] [] t58135 = true := by
  decide +kernel
def t58134 : CertTree := (.branch false t95345 [(2,t95346),(4,t95347),(7,t95348)])
theorem t58134_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,6,0,4,8] [] [] t58134 = true := by
  dsimp only [t58134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95345_ok,t95346_ok,t95347_ok,t95348_ok]
  decide +kernel
def t58133 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t58133_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,6,8,4,0] [] [] t58133 = true := by
  decide +kernel
def t58132 : CertTree := (.conflictDup 3 5 5 7)
theorem t58132_ok : checkTreeNode 11 72 9 [2,1,0,5,8,7,6,0,4,0] [] [] t58132 = true := by
  decide +kernel
def t58131 : CertTree := (.conflictDup 2 4 5 7)
theorem t58131_ok : checkTreeNode 11 72 9 [2,1,8,5,0,7,6,0,4,0] [] [] t58131 = true := by
  decide +kernel
def t58130 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t58130_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,6,0,4,0] [8] [] t58130 = true := by
  decide +kernel
def t58129 : CertTree := (.conflictDup 3 5 8 10)
theorem t58129_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,6,0,4,8] [] [] t58129 = true := by
  decide +kernel
def t58128 : CertTree := (.conflictDup 3 5 7 9)
theorem t58128_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,6,8,4,0] [] [] t58128 = true := by
  decide +kernel
def t58127 : CertTree := (.branch false t95341 [(2,t95342),(7,t95343),(9,t95344)])
theorem t58127_ok : checkTreeNode 11 72 9 [2,1,0,5,7,8,6,0,4,0] [] [] t58127 = true := by
  dsimp only [t58127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95341_ok,t95342_ok,t95343_ok,t95344_ok]
  decide +kernel
def t58126 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t58126_ok : checkTreeNode 11 72 9 [2,1,8,5,7,0,6,0,4,0] [] [] t58126 = true := by
  decide +kernel
def t58125 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t58125_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,6,0,4,0] [8] [] t58125 = true := by
  decide +kernel
def t58124 : CertTree := (.branch false t95337 [(2,t95338),(4,t95339),(6,t95340)])
theorem t58124_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,0,8,4,7] [] [] t58124 = true := by
  dsimp only [t58124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95337_ok,t95338_ok,t95339_ok,t95340_ok]
  decide +kernel
def t58123 : CertTree := (.branch false t95333 [(2,t95334),(4,t95335),(7,t95336)])
theorem t58123_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,8,0,4,7] [] [] t58123 = true := by
  dsimp only [t58123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95333_ok,t95334_ok,t95335_ok,t95336_ok]
  decide +kernel
def t58122 : CertTree := (.branch false t95329 [(2,t95330),(6,t95331),(7,t95332)])
theorem t58122_ok : checkTreeNode 11 72 9 [2,1,0,5,8,6,0,0,4,7] [] [] t58122 = true := by
  dsimp only [t58122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95329_ok,t95330_ok,t95331_ok,t95332_ok]
  decide +kernel
def t58121 : CertTree := (.conflictDup 0 3 8 10)
theorem t58121_ok : checkTreeNode 11 72 9 [2,1,8,5,0,6,0,0,4,7] [] [] t58121 = true := by
  decide +kernel
def t58120 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t58120_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,0,0,4,7] [8] [] t58120 = true := by
  decide +kernel
def t58119 : CertTree := (.branch false t95325 [(2,t95326),(4,t95327),(6,t95328)])
theorem t58119_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,0,7,4,8] [] [] t58119 = true := by
  dsimp only [t58119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95325_ok,t95326_ok,t95327_ok,t95328_ok]
  decide +kernel
def t58118 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t58118_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,8,7,4,0] [] [] t58118 = true := by
  decide +kernel
def t58117 : CertTree := (.branch false t95321 [(2,t95322),(6,t95323),(9,t95324)])
theorem t58117_ok : checkTreeNode 11 72 9 [2,1,0,5,8,6,0,7,4,0] [] [] t58117 = true := by
  dsimp only [t58117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95321_ok,t95322_ok,t95323_ok,t95324_ok]
  decide +kernel
def t58116 : CertTree := (.conflictDup 0 3 7 9)
theorem t58116_ok : checkTreeNode 11 72 9 [2,1,8,5,0,6,0,7,4,0] [] [] t58116 = true := by
  decide +kernel
def t58115 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t58115_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,0,7,4,0] [8] [] t58115 = true := by
  decide +kernel
def t58114 : CertTree := (.branch false t95317 [(2,t95318),(4,t95319),(7,t95320)])
theorem t58114_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,7,0,4,8] [] [] t58114 = true := by
  dsimp only [t58114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95317_ok,t95318_ok,t95319_ok,t95320_ok]
  decide +kernel
def t58113 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t58113_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,7,8,4,0] [] [] t58113 = true := by
  decide +kernel
def t58112 : CertTree := (.conflictDup 3 5 5 7)
theorem t58112_ok : checkTreeNode 11 72 9 [2,1,0,5,8,6,7,0,4,0] [] [] t58112 = true := by
  decide +kernel
def t58111 : CertTree := (.conflictDup 2 4 5 7)
theorem t58111_ok : checkTreeNode 11 72 9 [2,1,8,5,0,6,7,0,4,0] [] [] t58111 = true := by
  decide +kernel
def t58110 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t58110_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,7,0,4,0] [8] [] t58110 = true := by
  decide +kernel
def t58109 : CertTree := (.conflictDup 3 5 8 10)
theorem t58109_ok : checkTreeNode 11 72 9 [2,1,0,5,7,6,0,0,4,8] [] [] t58109 = true := by
  decide +kernel
def t58108 : CertTree := (.conflictDup 3 5 7 9)
theorem t58108_ok : checkTreeNode 11 72 9 [2,1,0,5,7,6,0,8,4,0] [] [] t58108 = true := by
  decide +kernel
def t58107 : CertTree := (.branch false t95313 [(2,t95314),(7,t95315),(9,t95316)])
theorem t58107_ok : checkTreeNode 11 72 9 [2,1,0,5,7,6,8,0,4,0] [] [] t58107 = true := by
  dsimp only [t58107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95313_ok,t95314_ok,t95315_ok,t95316_ok]
  decide +kernel
def t58106 : CertTree := (.conflictDup 2 4 4 6)
theorem t58106_ok : checkTreeNode 11 72 9 [2,1,8,5,7,6,0,0,4,0] [] [] t58106 = true := by
  decide +kernel
def t58105 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t58105_ok : checkTreeNode 11 72 9 [2,1,0,5,7,6,0,0,4,0] [8] [] t58105 = true := by
  decide +kernel
def t58104 : CertTree := (.branch false t95309 [(2,t95310),(5,t95311),(7,t95312)])
theorem t58104_ok : checkTreeNode 11 72 9 [2,1,0,5,6,0,7,0,4,8] [] [] t58104 = true := by
  dsimp only [t58104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95309_ok,t95310_ok,t95311_ok,t95312_ok]
  decide +kernel
def t58103 : CertTree := (.branch false t95305 [(2,t95306),(5,t95307),(9,t95308)])
theorem t58103_ok : checkTreeNode 11 72 9 [2,1,0,5,6,0,7,8,4,0] [] [] t58103 = true := by
  dsimp only [t58103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95305_ok,t95306_ok,t95307_ok,t95308_ok]
  decide +kernel
def t58102 : CertTree := (.branch false t95301 [(2,t95302),(7,t95303),(9,t95304)])
theorem t58102_ok : checkTreeNode 11 72 9 [2,1,0,5,6,8,7,0,4,0] [] [] t58102 = true := by
  dsimp only [t58102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95301_ok,t95302_ok,t95303_ok,t95304_ok]
  decide +kernel
def t58101 : CertTree := (.conflictDup 0 3 3 5)
theorem t58101_ok : checkTreeNode 11 72 9 [2,1,8,5,6,0,7,0,4,0] [] [] t58101 = true := by
  decide +kernel
def t58100 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t58100_ok : checkTreeNode 11 72 9 [2,1,0,5,6,0,7,0,4,0] [8] [] t58100 = true := by
  decide +kernel
def t58099 : CertTree := (.branch false t95297 [(2,t95298),(6,t95299),(7,t95300)])
theorem t58099_ok : checkTreeNode 11 72 9 [2,1,0,5,6,7,0,0,4,8] [] [] t58099 = true := by
  dsimp only [t58099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95297_ok,t95298_ok,t95299_ok,t95300_ok]
  decide +kernel
def t58098 : CertTree := (.branch false t95293 [(2,t95294),(6,t95295),(9,t95296)])
theorem t58098_ok : checkTreeNode 11 72 9 [2,1,0,5,6,7,0,8,4,0] [] [] t58098 = true := by
  dsimp only [t58098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95293_ok,t95294_ok,t95295_ok,t95296_ok]
  decide +kernel
def t58097 : CertTree := (.branch false t95289 [(2,t95290),(7,t95291),(9,t95292)])
theorem t58097_ok : checkTreeNode 11 72 9 [2,1,0,5,6,7,8,0,4,0] [] [] t58097 = true := by
  dsimp only [t58097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95289_ok,t95290_ok,t95291_ok,t95292_ok]
  decide +kernel
def t58096 : CertTree := (.conflictDup 2 4 4 6)
theorem t58096_ok : checkTreeNode 11 72 9 [2,1,8,5,6,7,0,0,4,0] [] [] t58096 = true := by
  decide +kernel
def t58095 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t58095_ok : checkTreeNode 11 72 9 [2,1,0,5,6,7,0,0,4,0] [8] [] t58095 = true := by
  decide +kernel
def t29765 : CertTree := (.branch false t58160 [(2,t58161),(4,t58162),(5,t58163),(6,t58164)])
theorem t29765_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,0,6,4,7] [] [] t29765 = true := by
  dsimp only [t29765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58160_ok,t58161_ok,t58162_ok,t58163_ok,t58164_ok]
  decide +kernel
def t29764 : CertTree := (.branch false t58155 [(2,t58156),(4,t58157),(5,t58158),(9,t58159)])
theorem t29764_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,7,6,4,0] [] [] t29764 = true := by
  dsimp only [t29764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58155_ok,t58156_ok,t58157_ok,t58158_ok,t58159_ok]
  decide +kernel
def t29763 : CertTree := (.branch false t58150 [(2,t58151),(4,t58152),(6,t58153),(9,t58154)])
theorem t29763_ok : checkTreeNode 11 72 8 [2,1,0,5,0,7,0,6,4,0] [] [] t29763 = true := by
  dsimp only [t29763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58150_ok,t58151_ok,t58152_ok,t58153_ok,t58154_ok]
  decide +kernel
def t29762 : CertTree := (.branch false t58145 [(2,t58146),(5,t58147),(6,t58148),(9,t58149)])
theorem t29762_ok : checkTreeNode 11 72 8 [2,1,0,5,7,0,0,6,4,0] [] [] t29762 = true := by
  dsimp only [t29762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58145_ok,t58146_ok,t58147_ok,t58148_ok,t58149_ok]
  decide +kernel
def t29761 : CertTree := (.conflictDup 0 3 7 9)
theorem t29761_ok : checkTreeNode 11 72 8 [2,1,7,5,0,0,0,6,4,0] [] [] t29761 = true := by
  decide +kernel
def t29760 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t29760_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,0,6,4,0] [7] [] t29760 = true := by
  decide +kernel
def t29759 : CertTree := (.branch false t58140 [(2,t58141),(4,t58142),(5,t58143),(7,t58144)])
theorem t29759_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,6,0,4,7] [] [] t29759 = true := by
  dsimp only [t29759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58140_ok,t58141_ok,t58142_ok,t58143_ok,t58144_ok]
  decide +kernel
def t29758 : CertTree := (.branch false t58135 [(2,t58136),(4,t58137),(5,t58138),(9,t58139)])
theorem t29758_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,6,7,4,0] [] [] t29758 = true := by
  dsimp only [t29758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58135_ok,t58136_ok,t58137_ok,t58138_ok,t58139_ok]
  decide +kernel
def t29757 : CertTree := (.branch false t58130 [(2,t58131),(4,t58132),(7,t58133),(9,t58134)])
theorem t29757_ok : checkTreeNode 11 72 8 [2,1,0,5,0,7,6,0,4,0] [] [] t29757 = true := by
  dsimp only [t29757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58130_ok,t58131_ok,t58132_ok,t58133_ok,t58134_ok]
  decide +kernel
def t29756 : CertTree := (.branch false t58125 [(2,t58126),(5,t58127),(7,t58128),(9,t58129)])
theorem t29756_ok : checkTreeNode 11 72 8 [2,1,0,5,7,0,6,0,4,0] [] [] t29756 = true := by
  dsimp only [t29756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58125_ok,t58126_ok,t58127_ok,t58128_ok,t58129_ok]
  decide +kernel
def t29755 : CertTree := (.dual 30 [(1,p 0x1529492a520e5511ca40c51852882942),(2,p 0x54a524a9483913c62902946),(2,p 0xa94a48a42079a2948),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t29755_ok : checkTreeNode 11 72 8 [2,1,7,5,0,0,6,0,4,0] [] [] t29755 = true := by
  decide +kernel
def t29754 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t29754_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,6,0,4,0] [7] [] t29754 = true := by
  decide +kernel
def t29753 : CertTree := (.branch false t58120 [(2,t58121),(4,t58122),(6,t58123),(7,t58124)])
theorem t29753_ok : checkTreeNode 11 72 8 [2,1,0,5,0,6,0,0,4,7] [] [] t29753 = true := by
  dsimp only [t29753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58120_ok,t58121_ok,t58122_ok,t58123_ok,t58124_ok]
  decide +kernel
def t29752 : CertTree := (.branch false t58115 [(2,t58116),(4,t58117),(6,t58118),(9,t58119)])
theorem t29752_ok : checkTreeNode 11 72 8 [2,1,0,5,0,6,0,7,4,0] [] [] t29752 = true := by
  dsimp only [t29752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58115_ok,t58116_ok,t58117_ok,t58118_ok,t58119_ok]
  decide +kernel
def t29751 : CertTree := (.branch false t58110 [(2,t58111),(4,t58112),(7,t58113),(9,t58114)])
theorem t29751_ok : checkTreeNode 11 72 8 [2,1,0,5,0,6,7,0,4,0] [] [] t29751 = true := by
  dsimp only [t29751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58110_ok,t58111_ok,t58112_ok,t58113_ok,t58114_ok]
  decide +kernel
def t29750 : CertTree := (.branch false t58105 [(2,t58106),(6,t58107),(7,t58108),(9,t58109)])
theorem t29750_ok : checkTreeNode 11 72 8 [2,1,0,5,7,6,0,0,4,0] [] [] t29750 = true := by
  dsimp only [t29750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58105_ok,t58106_ok,t58107_ok,t58108_ok,t58109_ok]
  decide +kernel
def t29749 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t29749_ok : checkTreeNode 11 72 8 [2,1,7,5,0,6,0,0,4,0] [] [] t29749 = true := by
  decide +kernel
def t29748 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t29748_ok : checkTreeNode 11 72 8 [2,1,0,5,0,6,0,0,4,0] [7] [] t29748 = true := by
  decide +kernel
def t29747 : CertTree := (.conflictDup 3 5 8 10)
theorem t29747_ok : checkTreeNode 11 72 8 [2,1,0,5,6,0,0,0,4,7] [] [] t29747 = true := by
  decide +kernel
def t29746 : CertTree := (.conflictDup 3 5 7 9)
theorem t29746_ok : checkTreeNode 11 72 8 [2,1,0,5,6,0,0,7,4,0] [] [] t29746 = true := by
  decide +kernel
def t29745 : CertTree := (.branch false t58100 [(2,t58101),(5,t58102),(7,t58103),(9,t58104)])
theorem t29745_ok : checkTreeNode 11 72 8 [2,1,0,5,6,0,7,0,4,0] [] [] t29745 = true := by
  dsimp only [t29745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58100_ok,t58101_ok,t58102_ok,t58103_ok,t58104_ok]
  decide +kernel
def t29744 : CertTree := (.branch false t58095 [(2,t58096),(6,t58097),(7,t58098),(9,t58099)])
theorem t29744_ok : checkTreeNode 11 72 8 [2,1,0,5,6,7,0,0,4,0] [] [] t29744 = true := by
  dsimp only [t29744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58095_ok,t58096_ok,t58097_ok,t58098_ok,t58099_ok]
  decide +kernel
def t29743 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t29743_ok : checkTreeNode 11 72 8 [2,1,7,5,6,0,0,0,4,0] [] [] t29743 = true := by
  decide +kernel
def t29742 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t29742_ok : checkTreeNode 11 72 8 [2,1,0,5,6,0,0,0,4,0] [7] [] t29742 = true := by
  decide +kernel
def t12303 : CertTree := (.branch false t29760 [(2,t29761),(4,t29762),(5,t29763),(6,t29764),(9,t29765)])
theorem t12303_ok : checkTreeNode 11 72 7 [2,1,0,5,0,0,0,6,4,0] [] [] t12303 = true := by
  dsimp only [t12303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29760_ok,t29761_ok,t29762_ok,t29763_ok,t29764_ok,t29765_ok]
  decide +kernel
def t12302 : CertTree := (.branch false t29754 [(2,t29755),(4,t29756),(5,t29757),(7,t29758),(9,t29759)])
theorem t12302_ok : checkTreeNode 11 72 7 [2,1,0,5,0,0,6,0,4,0] [] [] t12302 = true := by
  dsimp only [t12302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29754_ok,t29755_ok,t29756_ok,t29757_ok,t29758_ok,t29759_ok]
  decide +kernel
def t12301 : CertTree := (.branch false t29748 [(2,t29749),(4,t29750),(6,t29751),(7,t29752),(9,t29753)])
theorem t12301_ok : checkTreeNode 11 72 7 [2,1,0,5,0,6,0,0,4,0] [] [] t12301 = true := by
  dsimp only [t12301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29748_ok,t29749_ok,t29750_ok,t29751_ok,t29752_ok,t29753_ok]
  decide +kernel
def t12300 : CertTree := (.branch false t29742 [(2,t29743),(5,t29744),(6,t29745),(7,t29746),(9,t29747)])
theorem t12300_ok : checkTreeNode 11 72 7 [2,1,0,5,6,0,0,0,4,0] [] [] t12300 = true := by
  dsimp only [t12300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29742_ok,t29743_ok,t29744_ok,t29745_ok,t29746_ok,t29747_ok]
  decide +kernel
end Pure11L72
