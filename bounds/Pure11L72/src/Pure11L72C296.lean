import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t218648 : CertTree := (.conflictDup 4 6 6 10)
theorem t218648_ok : checkTreeNode 11 72 14 [4,2,0,1,11,13,9,7,3,5] [] [] t218648 = true := by
  decide +kernel
def t218647 : CertTree := (.conflictDup 1 3 7 10)
theorem t218647_ok : checkTreeNode 11 72 14 [4,2,13,1,11,0,9,7,3,5] [] [] t218647 = true := by
  decide +kernel
def t218646 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218646_ok : checkTreeNode 11 72 14 [4,2,0,1,11,0,9,7,3,5] [13] [] t218646 = true := by
  decide +kernel
def t218645 : CertTree := (.conflictDup 4 6 6 8)
theorem t218645_ok : checkTreeNode 11 72 14 [4,2,0,1,11,9,13,7,3,5] [] [] t218645 = true := by
  decide +kernel
def t218644 : CertTree := (.conflictDup 1 3 7 10)
theorem t218644_ok : checkTreeNode 11 72 14 [4,2,13,1,11,9,0,7,3,5] [] [] t218644 = true := by
  decide +kernel
def t218643 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t218643_ok : checkTreeNode 11 72 14 [4,2,0,1,11,9,0,7,3,5] [13] [] t218643 = true := by
  decide +kernel
def t218642 : CertTree := (.conflictDup 3 6 6 10)
theorem t218642_ok : checkTreeNode 11 72 14 [4,2,0,1,10,13,7,9,3,5] [] [] t218642 = true := by
  decide +kernel
def t218641 : CertTree := (.conflictDup 2 5 6 10)
theorem t218641_ok : checkTreeNode 11 72 14 [4,2,13,1,10,0,7,9,3,5] [] [] t218641 = true := by
  decide +kernel
def t218640 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218640_ok : checkTreeNode 11 72 14 [4,2,0,1,10,0,7,9,3,5] [13] [] t218640 = true := by
  decide +kernel
def t218639 : CertTree := (.conflictDup 0 4 7 10)
theorem t218639_ok : checkTreeNode 11 72 14 [4,2,13,1,10,7,9,12,3,5] [] [] t218639 = true := by
  decide +kernel
def t218638 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218638_ok : checkTreeNode 11 72 14 [4,2,0,1,10,7,9,12,3,5] [13] [] t218638 = true := by
  decide +kernel
def t218637 : CertTree := (.conflictDup 0 4 7 10)
theorem t218637_ok : checkTreeNode 11 72 14 [4,2,13,1,9,7,11,12,3,5] [] [] t218637 = true := by
  decide +kernel
def t218636 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218636_ok : checkTreeNode 11 72 14 [4,2,0,1,9,7,11,12,3,5] [13] [] t218636 = true := by
  decide +kernel
def t204650 : CertTree := (.conflictDup 3 6 6 10)
theorem t204650_ok : checkTreeNode 11 72 13 [4,2,0,1,12,11,9,7,3,5] [] [] t204650 = true := by
  decide +kernel
def t204649 : CertTree := (.conflictDup 1 4 7 10)
theorem t204649_ok : checkTreeNode 11 72 13 [4,2,12,1,0,11,9,7,3,5] [] [] t204649 = true := by
  decide +kernel
def t204648 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204648_ok : checkTreeNode 11 72 13 [4,2,0,1,0,11,9,7,3,5] [12] [] t204648 = true := by
  decide +kernel
def t204647 : CertTree := (.branch false t218646 [(2,t218647),(5,t218648)])
theorem t204647_ok : checkTreeNode 11 72 13 [4,2,0,1,11,0,9,7,3,5] [] [] t204647 = true := by
  dsimp only [t204647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218646_ok,t218647_ok,t218648_ok]
  decide +kernel
def t204646 : CertTree := (.conflictDup 4 6 6 9)
theorem t204646_ok : checkTreeNode 11 72 13 [4,2,0,1,12,9,11,7,3,5] [] [] t204646 = true := by
  decide +kernel
def t204645 : CertTree := (.conflictDup 1 4 7 10)
theorem t204645_ok : checkTreeNode 11 72 13 [4,2,12,1,0,9,11,7,3,5] [] [] t204645 = true := by
  decide +kernel
def t204644 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204644_ok : checkTreeNode 11 72 13 [4,2,0,1,0,9,11,7,3,5] [12] [] t204644 = true := by
  decide +kernel
def t204643 : CertTree := (.branch false t218643 [(2,t218644),(6,t218645)])
theorem t204643_ok : checkTreeNode 11 72 13 [4,2,0,1,11,9,0,7,3,5] [] [] t204643 = true := by
  dsimp only [t204643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218643_ok,t218644_ok,t218645_ok]
  decide +kernel
def t204642 : CertTree := (.branch false t218640 [(2,t218641),(5,t218642)])
theorem t204642_ok : checkTreeNode 11 72 13 [4,2,0,1,10,0,7,9,3,5] [] [] t204642 = true := by
  dsimp only [t204642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218640_ok,t218641_ok,t218642_ok]
  decide +kernel
def t204641 : CertTree := (.conflictDup 3 6 7 10)
theorem t204641_ok : checkTreeNode 11 72 13 [4,2,0,1,10,9,7,12,3,5] [] [] t204641 = true := by
  decide +kernel
def t204640 : CertTree := (.conflictDup 0 4 4 6)
theorem t204640_ok : checkTreeNode 11 72 13 [4,2,12,1,10,9,7,0,3,5] [] [] t204640 = true := by
  decide +kernel
def t204639 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204639_ok : checkTreeNode 11 72 13 [4,2,0,1,10,9,7,0,3,5] [12] [] t204639 = true := by
  decide +kernel
def t204638 : CertTree := (.conflictDup 5 7 7 10)
theorem t204638_ok : checkTreeNode 11 72 13 [4,2,0,1,9,12,7,11,3,5] [] [] t204638 = true := by
  decide +kernel
def t204637 : CertTree := (.conflictDup 0 4 7 10)
theorem t204637_ok : checkTreeNode 11 72 13 [4,2,12,1,9,0,7,11,3,5] [] [] t204637 = true := by
  decide +kernel
def t204636 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204636_ok : checkTreeNode 11 72 13 [4,2,0,1,9,0,7,11,3,5] [12] [] t204636 = true := by
  decide +kernel
def t204635 : CertTree := (.conflictDup 4 6 7 10)
theorem t204635_ok : checkTreeNode 11 72 13 [4,2,0,1,9,11,7,12,3,5] [] [] t204635 = true := by
  decide +kernel
def t204634 : CertTree := (.conflictDup 0 3 5 7)
theorem t204634_ok : checkTreeNode 11 72 13 [4,2,12,1,9,11,7,0,3,5] [] [] t204634 = true := by
  decide +kernel
def t204633 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204633_ok : checkTreeNode 11 72 13 [4,2,0,1,9,11,7,0,3,5] [12] [] t204633 = true := by
  decide +kernel
def t204632 : CertTree := (.branch false t218638 [(2,t218639)])
theorem t204632_ok : checkTreeNode 11 72 13 [4,2,0,1,10,7,9,12,3,5] [] [] t204632 = true := by
  dsimp only [t204632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218638_ok,t218639_ok]
  decide +kernel
def t204631 : CertTree := (.conflictDup 0 3 3 6)
theorem t204631_ok : checkTreeNode 11 72 13 [4,2,12,1,10,7,9,0,3,5] [] [] t204631 = true := by
  decide +kernel
def t204630 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204630_ok : checkTreeNode 11 72 13 [4,2,0,1,10,7,9,0,3,5] [12] [] t204630 = true := by
  decide +kernel
def t204629 : CertTree := (.conflictDup 5 7 7 10)
theorem t204629_ok : checkTreeNode 11 72 13 [4,2,0,1,9,7,12,11,3,5] [] [] t204629 = true := by
  decide +kernel
def t204628 : CertTree := (.conflictDup 0 4 7 10)
theorem t204628_ok : checkTreeNode 11 72 13 [4,2,12,1,9,7,0,11,3,5] [] [] t204628 = true := by
  decide +kernel
def t204627 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t204627_ok : checkTreeNode 11 72 13 [4,2,0,1,9,7,0,11,3,5] [12] [] t204627 = true := by
  decide +kernel
def t204626 : CertTree := (.branch false t218636 [(2,t218637)])
theorem t204626_ok : checkTreeNode 11 72 13 [4,2,0,1,9,7,11,12,3,5] [] [] t204626 = true := by
  dsimp only [t204626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218636_ok,t218637_ok]
  decide +kernel
def t204625 : CertTree := (.conflictDup 0 3 5 7)
theorem t204625_ok : checkTreeNode 11 72 13 [4,2,12,1,9,7,11,0,3,5] [] [] t204625 = true := by
  decide +kernel
def t204624 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204624_ok : checkTreeNode 11 72 13 [4,2,0,1,9,7,11,0,3,5] [12] [] t204624 = true := by
  decide +kernel
def t179350 : CertTree := (.branch false t204648 [(2,t204649),(4,t204650)])
theorem t179350_ok : checkTreeNode 11 72 12 [4,2,0,1,0,11,9,7,3,5] [] [] t179350 = true := by
  dsimp only [t179350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204648_ok,t204649_ok,t204650_ok]
  decide +kernel
def t179349 : CertTree := (.advance 3 5 t204647)
theorem t179349_ok : checkTreeNode 11 72 12 [4,2,0,1,11,0,9,7,3,5] [] [] t179349 = true := by
  dsimp only [t179349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204647_ok]
  decide +kernel
def t179348 : CertTree := (.dual 30 [(1,p 0x5511ca40c51852882942),(2,p 0x113c62902946),(2,p 0x79a2948),(1,p 0x1a294a)] [])
theorem t179348_ok : checkTreeNode 11 72 12 [4,2,11,1,0,0,9,7,3,5] [] [] t179348 = true := by
  decide +kernel
def t179347 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t179347_ok : checkTreeNode 11 72 12 [4,2,0,1,0,0,9,7,3,5] [11] [] t179347 = true := by
  decide +kernel
def t179346 : CertTree := (.branch false t204644 [(2,t204645),(4,t204646)])
theorem t179346_ok : checkTreeNode 11 72 12 [4,2,0,1,0,9,11,7,3,5] [] [] t179346 = true := by
  dsimp only [t179346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204644_ok,t204645_ok,t204646_ok]
  decide +kernel
def t179345 : CertTree := (.advance 3 5 t204643)
theorem t179345_ok : checkTreeNode 11 72 12 [4,2,0,1,11,9,0,7,3,5] [] [] t179345 = true := by
  dsimp only [t179345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204643_ok]
  decide +kernel
def t179344 : CertTree := (.dual 4 [(1,p 0x111ce6162948),(1,p 0x1ce7162948)] [])
theorem t179344_ok : checkTreeNode 11 72 12 [4,2,11,1,0,9,0,7,3,5] [] [] t179344 = true := by
  decide +kernel
def t179343 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t179343_ok : checkTreeNode 11 72 12 [4,2,0,1,0,9,0,7,3,5] [11] [] t179343 = true := by
  decide +kernel
def t179342 : CertTree := (.advance 7 9 t204642)
theorem t179342_ok : checkTreeNode 11 72 12 [4,2,0,1,10,0,7,9,3,5] [] [] t179342 = true := by
  dsimp only [t179342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204642_ok]
  decide +kernel
def t179341 : CertTree := (.conflictDup 4 6 6 9)
theorem t179341_ok : checkTreeNode 11 72 12 [4,2,0,1,11,9,7,10,3,5] [] [] t179341 = true := by
  decide +kernel
def t179340 : CertTree := (.conflictDup 0 4 7 10)
theorem t179340_ok : checkTreeNode 11 72 12 [4,2,11,1,0,9,7,10,3,5] [] [] t179340 = true := by
  decide +kernel
def t179339 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179339_ok : checkTreeNode 11 72 12 [4,2,0,1,0,9,7,10,3,5] [11] [] t179339 = true := by
  decide +kernel
def t179338 : CertTree := (.branch false t204639 [(2,t204640),(7,t204641)])
theorem t179338_ok : checkTreeNode 11 72 12 [4,2,0,1,10,9,7,0,3,5] [] [] t179338 = true := by
  dsimp only [t179338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204639_ok,t204640_ok,t204641_ok]
  decide +kernel
def t179337 : CertTree := (.branch false t204636 [(2,t204637),(5,t204638)])
theorem t179337_ok : checkTreeNode 11 72 12 [4,2,0,1,9,0,7,11,3,5] [] [] t179337 = true := by
  dsimp only [t179337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204636_ok,t204637_ok,t204638_ok]
  decide +kernel
def t179336 : CertTree := (.branch false t204633 [(2,t204634),(7,t204635)])
theorem t179336_ok : checkTreeNode 11 72 12 [4,2,0,1,9,11,7,0,3,5] [] [] t179336 = true := by
  dsimp only [t179336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204633_ok,t204634_ok,t204635_ok]
  decide +kernel
def t179335 : CertTree := (.dual 5 [(1,p 0x1525071e318a)] [])
theorem t179335_ok : checkTreeNode 11 72 12 [4,2,11,1,9,0,7,0,3,5] [] [] t179335 = true := by
  decide +kernel
def t179334 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t179334_ok : checkTreeNode 11 72 12 [4,2,0,1,9,0,7,0,3,5] [11] [] t179334 = true := by
  decide +kernel
def t179333 : CertTree := (.conflictDup 4 6 7 10)
theorem t179333_ok : checkTreeNode 11 72 12 [4,2,0,1,11,7,9,10,3,5] [] [] t179333 = true := by
  decide +kernel
def t179332 : CertTree := (.conflictDup 0 4 7 10)
theorem t179332_ok : checkTreeNode 11 72 12 [4,2,11,1,0,7,9,10,3,5] [] [] t179332 = true := by
  decide +kernel
def t179331 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179331_ok : checkTreeNode 11 72 12 [4,2,0,1,0,7,9,10,3,5] [11] [] t179331 = true := by
  decide +kernel
def t179330 : CertTree := (.branch false t204630 [(2,t204631),(7,t204632)])
theorem t179330_ok : checkTreeNode 11 72 12 [4,2,0,1,10,7,9,0,3,5] [] [] t179330 = true := by
  dsimp only [t179330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204630_ok,t204631_ok,t204632_ok]
  decide +kernel
def t179329 : CertTree := (.branch false t204627 [(2,t204628),(6,t204629)])
theorem t179329_ok : checkTreeNode 11 72 12 [4,2,0,1,9,7,0,11,3,5] [] [] t179329 = true := by
  dsimp only [t179329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204627_ok,t204628_ok,t204629_ok]
  decide +kernel
def t179328 : CertTree := (.branch false t204624 [(2,t204625),(7,t204626)])
theorem t179328_ok : checkTreeNode 11 72 12 [4,2,0,1,9,7,11,0,3,5] [] [] t179328 = true := by
  dsimp only [t179328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204624_ok,t204625_ok,t204626_ok]
  decide +kernel
def t179327 : CertTree := (.conflictDup 0 3 3 6)
theorem t179327_ok : checkTreeNode 11 72 12 [4,2,11,1,9,7,0,0,3,5] [] [] t179327 = true := by
  decide +kernel
def t179326 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t179326_ok : checkTreeNode 11 72 12 [4,2,0,1,9,7,0,0,3,5] [11] [] t179326 = true := by
  decide +kernel
def t145525 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t145525_ok : checkTreeNode 11 72 11 [5,2,0,1,0,4,10,8,3,6] [] [] t145525 = true := by
  decide +kernel
def t145524 : CertTree := (.conflictDup 3 5 7 9)
theorem t145524_ok : checkTreeNode 11 72 11 [5,2,0,1,10,4,0,8,3,6] [] [] t145524 = true := by
  decide +kernel
def t145523 : CertTree := (.conflictDup 0 3 7 10)
theorem t145523_ok : checkTreeNode 11 72 11 [5,2,10,1,0,4,0,8,3,6] [] [] t145523 = true := by
  decide +kernel
def t145522 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145522_ok : checkTreeNode 11 72 11 [5,2,0,1,0,4,0,8,3,6] [10] [] t145522 = true := by
  decide +kernel
def t145521 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t145521_ok : checkTreeNode 11 72 11 [5,2,0,1,0,4,8,10,3,6] [] [] t145521 = true := by
  decide +kernel
def t145520 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c718830c2)] [])
theorem t145520_ok : checkTreeNode 11 72 11 [5,2,0,1,10,4,8,0,3,6] [] [] t145520 = true := by
  decide +kernel
def t145519 : CertTree := (.conflictDup 1 3 5 7)
theorem t145519_ok : checkTreeNode 11 72 11 [5,2,10,1,0,4,8,0,3,6] [] [] t145519 = true := by
  decide +kernel
def t145518 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t145518_ok : checkTreeNode 11 72 11 [5,2,0,1,0,4,8,0,3,6] [10] [] t145518 = true := by
  decide +kernel
def t145517 : CertTree := (.branch false t179347 [(2,t179348),(4,t179349),(5,t179350)])
theorem t145517_ok : checkTreeNode 11 72 11 [4,2,0,1,0,0,9,7,3,5] [] [] t145517 = true := by
  dsimp only [t145517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179347_ok,t179348_ok,t179349_ok,t179350_ok]
  decide +kernel
def t145516 : CertTree := (.branch false t179343 [(2,t179344),(4,t179345),(6,t179346)])
theorem t145516_ok : checkTreeNode 11 72 11 [4,2,0,1,0,9,0,7,3,5] [] [] t145516 = true := by
  dsimp only [t145516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179343_ok,t179344_ok,t179345_ok,t179346_ok]
  decide +kernel
def t145515 : CertTree := (.conflictDup 5 7 7 10)
theorem t145515_ok : checkTreeNode 11 72 11 [4,2,0,1,0,10,7,9,3,5] [] [] t145515 = true := by
  decide +kernel
def t145514 : CertTree := (.advance 3 5 t179342)
theorem t145514_ok : checkTreeNode 11 72 11 [4,2,0,1,10,0,7,9,3,5] [] [] t145514 = true := by
  dsimp only [t145514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179342_ok]
  decide +kernel
def t145513 : CertTree := (.conflictDup 0 4 7 10)
theorem t145513_ok : checkTreeNode 11 72 11 [4,2,10,1,0,0,7,9,3,5] [] [] t145513 = true := by
  decide +kernel
def t145512 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t145512_ok : checkTreeNode 11 72 11 [4,2,0,1,0,0,7,9,3,5] [10] [] t145512 = true := by
  decide +kernel
def t145511 : CertTree := (.branch false t179339 [(2,t179340),(4,t179341)])
theorem t145511_ok : checkTreeNode 11 72 11 [4,2,0,1,0,9,7,10,3,5] [] [] t145511 = true := by
  dsimp only [t145511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179339_ok,t179340_ok,t179341_ok]
  decide +kernel
def t145510 : CertTree := (.advance 3 5 t179338)
theorem t145510_ok : checkTreeNode 11 72 11 [4,2,0,1,10,9,7,0,3,5] [] [] t145510 = true := by
  dsimp only [t145510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179338_ok]
  decide +kernel
def t145509 : CertTree := (.conflictDup 0 3 5 7)
theorem t145509_ok : checkTreeNode 11 72 11 [4,2,10,1,0,9,7,0,3,5] [] [] t145509 = true := by
  decide +kernel
def t145508 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t145508_ok : checkTreeNode 11 72 11 [4,2,0,1,0,9,7,0,3,5] [10] [] t145508 = true := by
  decide +kernel
def t145507 : CertTree := (.branch false t179334 [(2,t179335),(5,t179336),(7,t179337)])
theorem t145507_ok : checkTreeNode 11 72 11 [4,2,0,1,9,0,7,0,3,5] [] [] t145507 = true := by
  dsimp only [t145507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179334_ok,t179335_ok,t179336_ok,t179337_ok]
  decide +kernel
def t145506 : CertTree := (.conflictDup 5 7 7 10)
theorem t145506_ok : checkTreeNode 11 72 11 [4,2,0,1,0,7,10,9,3,5] [] [] t145506 = true := by
  decide +kernel
def t145505 : CertTree := (.conflictDup 4 6 7 10)
theorem t145505_ok : checkTreeNode 11 72 11 [4,2,0,1,10,7,0,9,3,5] [] [] t145505 = true := by
  decide +kernel
def t145504 : CertTree := (.conflictDup 0 4 7 10)
theorem t145504_ok : checkTreeNode 11 72 11 [4,2,10,1,0,7,0,9,3,5] [] [] t145504 = true := by
  decide +kernel
def t145503 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145503_ok : checkTreeNode 11 72 11 [4,2,0,1,0,7,0,9,3,5] [10] [] t145503 = true := by
  decide +kernel
def t145502 : CertTree := (.branch false t179331 [(2,t179332),(4,t179333)])
theorem t145502_ok : checkTreeNode 11 72 11 [4,2,0,1,0,7,9,10,3,5] [] [] t145502 = true := by
  dsimp only [t145502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179331_ok,t179332_ok,t179333_ok]
  decide +kernel
def t145501 : CertTree := (.advance 3 5 t179330)
theorem t145501_ok : checkTreeNode 11 72 11 [4,2,0,1,10,7,9,0,3,5] [] [] t145501 = true := by
  dsimp only [t145501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179330_ok]
  decide +kernel
def t145500 : CertTree := (.conflictDup 0 3 5 7)
theorem t145500_ok : checkTreeNode 11 72 11 [4,2,10,1,0,7,9,0,3,5] [] [] t145500 = true := by
  decide +kernel
def t145499 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t145499_ok : checkTreeNode 11 72 11 [4,2,0,1,0,7,9,0,3,5] [10] [] t145499 = true := by
  decide +kernel
def t145498 : CertTree := (.branch false t179326 [(2,t179327),(6,t179328),(7,t179329)])
theorem t145498_ok : checkTreeNode 11 72 11 [4,2,0,1,9,7,0,0,3,5] [] [] t145498 = true := by
  dsimp only [t145498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179326_ok,t179327_ok,t179328_ok,t179329_ok]
  decide +kernel
def t106372 : CertTree := (.branch false t145522 [(2,t145523),(4,t145524),(6,t145525)])
theorem t106372_ok : checkTreeNode 11 72 10 [5,2,0,1,0,4,0,8,3,6] [] [] t106372 = true := by
  dsimp only [t106372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145522_ok,t145523_ok,t145524_ok,t145525_ok]
  decide +kernel
def t106371 : CertTree := (.branch false t145518 [(2,t145519),(4,t145520),(7,t145521)])
theorem t106371_ok : checkTreeNode 11 72 10 [5,2,0,1,0,4,8,0,3,6] [] [] t106371 = true := by
  dsimp only [t106371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145518_ok,t145519_ok,t145520_ok,t145521_ok]
  decide +kernel
def t106370 : CertTree := (.advance 7 9 t145517)
theorem t106370_ok : checkTreeNode 11 72 10 [4,2,0,1,0,0,9,7,3,5] [] [] t106370 = true := by
  dsimp only [t106370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145517_ok]
  decide +kernel
def t106369 : CertTree := (.advance 7 9 t145516)
theorem t106369_ok : checkTreeNode 11 72 10 [4,2,0,1,0,9,0,7,3,5] [] [] t106369 = true := by
  dsimp only [t106369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145516_ok]
  decide +kernel
def t106368 : CertTree := (.conflictDup 3 5 7 9)
theorem t106368_ok : checkTreeNode 11 72 10 [4,2,0,1,9,0,0,7,3,5] [] [] t106368 = true := by
  decide +kernel
def t106367 : CertTree := (.conflictDup 0 3 7 10)
theorem t106367_ok : checkTreeNode 11 72 10 [4,2,9,1,0,0,0,7,3,5] [] [] t106367 = true := by
  decide +kernel
def t106366 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t106366_ok : checkTreeNode 11 72 10 [4,2,0,1,0,0,0,7,3,5] [9] [] t106366 = true := by
  decide +kernel
def t106365 : CertTree := (.branch false t145512 [(2,t145513),(4,t145514),(5,t145515)])
theorem t106365_ok : checkTreeNode 11 72 10 [4,2,0,1,0,0,7,9,3,5] [] [] t106365 = true := by
  dsimp only [t106365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145512_ok,t145513_ok,t145514_ok,t145515_ok]
  decide +kernel
def t106364 : CertTree := (.branch false t145508 [(2,t145509),(4,t145510),(7,t145511)])
theorem t106364_ok : checkTreeNode 11 72 10 [4,2,0,1,0,9,7,0,3,5] [] [] t106364 = true := by
  dsimp only [t106364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145508_ok,t145509_ok,t145510_ok,t145511_ok]
  decide +kernel
def t106363 : CertTree := (.advance 3 5 t145507)
theorem t106363_ok : checkTreeNode 11 72 10 [4,2,0,1,9,0,7,0,3,5] [] [] t106363 = true := by
  dsimp only [t106363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145507_ok]
  decide +kernel
def t106362 : CertTree := (.dual 10002 [(1667,p 0xa94838f3c52902946),(1666,p 0x1a294a),(1667,p 0x318c)] [])
theorem t106362_ok : checkTreeNode 11 72 10 [4,2,9,1,0,0,7,0,3,5] [] [] t106362 = true := by
  decide +kernel
def t106361 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106361_ok : checkTreeNode 11 72 10 [4,2,0,1,0,0,7,0,3,5] [9] [] t106361 = true := by
  decide +kernel
def t106360 : CertTree := (.branch false t145503 [(2,t145504),(4,t145505),(6,t145506)])
theorem t106360_ok : checkTreeNode 11 72 10 [4,2,0,1,0,7,0,9,3,5] [] [] t106360 = true := by
  dsimp only [t106360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145503_ok,t145504_ok,t145505_ok,t145506_ok]
  decide +kernel
def t106359 : CertTree := (.branch false t145499 [(2,t145500),(4,t145501),(7,t145502)])
theorem t106359_ok : checkTreeNode 11 72 10 [4,2,0,1,0,7,9,0,3,5] [] [] t106359 = true := by
  dsimp only [t106359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145499_ok,t145500_ok,t145501_ok,t145502_ok]
  decide +kernel
def t106358 : CertTree := (.advance 3 5 t145498)
theorem t106358_ok : checkTreeNode 11 72 10 [4,2,0,1,9,7,0,0,3,5] [] [] t106358 = true := by
  dsimp only [t106358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145498_ok]
  decide +kernel
def t106357 : CertTree := (.dual 3 [(1,p 0xa9e39cc2c52902946)] [])
theorem t106357_ok : checkTreeNode 11 72 10 [4,2,9,1,0,7,0,0,3,5] [] [] t106357 = true := by
  decide +kernel
def t106356 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106356_ok : checkTreeNode 11 72 10 [4,2,0,1,0,7,0,0,3,5] [9] [] t106356 = true := by
  decide +kernel
def t106355 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t106355_ok : checkTreeNode 11 72 10 [4,2,0,1,0,5,9,8,3,7] [] [] t106355 = true := by
  decide +kernel
def t106354 : CertTree := (.conflictDup 3 5 8 10)
theorem t106354_ok : checkTreeNode 11 72 10 [4,2,0,1,9,5,0,8,3,7] [] [] t106354 = true := by
  decide +kernel
def t106353 : CertTree := (.conflictDup 2 4 8 10)
theorem t106353_ok : checkTreeNode 11 72 10 [4,2,9,1,0,5,0,8,3,7] [] [] t106353 = true := by
  decide +kernel
def t106352 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106352_ok : checkTreeNode 11 72 10 [4,2,0,1,0,5,0,8,3,7] [9] [] t106352 = true := by
  decide +kernel
def t106351 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t106351_ok : checkTreeNode 11 72 10 [4,2,0,1,0,5,8,9,3,7] [] [] t106351 = true := by
  decide +kernel
def t106350 : CertTree := (.conflictDup 3 5 8 10)
theorem t106350_ok : checkTreeNode 11 72 10 [4,2,0,1,9,5,8,0,3,7] [] [] t106350 = true := by
  decide +kernel
def t106349 : CertTree := (.conflictDup 2 4 8 10)
theorem t106349_ok : checkTreeNode 11 72 10 [4,2,9,1,0,5,8,0,3,7] [] [] t106349 = true := by
  decide +kernel
def t106348 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106348_ok : checkTreeNode 11 72 10 [4,2,0,1,0,5,8,0,3,7] [9] [] t106348 = true := by
  decide +kernel
def t106347 : CertTree := (.dual 9998 [(1034,p 0x1e39482c418820c2),(345,p 0x1a314824418820c2),(345,p 0x34629020c6)] [])
theorem t106347_ok : checkTreeNode 11 72 10 [4,2,0,1,0,5,9,7,3,8] [] [] t106347 = true := by
  decide +kernel
def t106346 : CertTree := (.conflictDup 3 5 7 9)
theorem t106346_ok : checkTreeNode 11 72 10 [4,2,0,1,9,5,0,7,3,8] [] [] t106346 = true := by
  decide +kernel
def t106345 : CertTree := (.conflictDup 1 3 8 10)
theorem t106345_ok : checkTreeNode 11 72 10 [4,2,9,1,0,5,0,7,3,8] [] [] t106345 = true := by
  decide +kernel
def t106344 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106344_ok : checkTreeNode 11 72 10 [4,2,0,1,0,5,0,7,3,8] [9] [] t106344 = true := by
  decide +kernel
def t67094 : CertTree := (.advance 8 10 t106372)
theorem t67094_ok : checkTreeNode 11 72 9 [5,2,0,1,0,4,0,8,3,6] [] [] t67094 = true := by
  dsimp only [t67094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106372_ok]
  decide +kernel
def t67093 : CertTree := (.advance 8 10 t106371)
theorem t67093_ok : checkTreeNode 11 72 9 [5,2,0,1,0,4,8,0,3,6] [] [] t67093 = true := by
  dsimp only [t67093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106371_ok]
  decide +kernel
def t67092 : CertTree := (.conflictDup 3 5 8 10)
theorem t67092_ok : checkTreeNode 11 72 9 [5,2,0,1,8,4,0,0,3,6] [] [] t67092 = true := by
  decide +kernel
def t67091 : CertTree := (.conflictDup 2 4 8 10)
theorem t67091_ok : checkTreeNode 11 72 9 [5,2,8,1,0,4,0,0,3,6] [] [] t67091 = true := by
  decide +kernel
def t67090 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67090_ok : checkTreeNode 11 72 9 [5,2,0,1,0,4,0,0,3,6] [8] [] t67090 = true := by
  decide +kernel
def t67089 : CertTree := (.branch false t106366 [(2,t106367),(4,t106368),(5,t106369),(6,t106370)])
theorem t67089_ok : checkTreeNode 11 72 9 [4,2,0,1,0,0,0,7,3,5] [] [] t67089 = true := by
  dsimp only [t67089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106366_ok,t106367_ok,t106368_ok,t106369_ok,t106370_ok]
  decide +kernel
def t67088 : CertTree := (.branch false t106361 [(2,t106362),(4,t106363),(5,t106364),(7,t106365)])
theorem t67088_ok : checkTreeNode 11 72 9 [4,2,0,1,0,0,7,0,3,5] [] [] t67088 = true := by
  dsimp only [t67088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106361_ok,t106362_ok,t106363_ok,t106364_ok,t106365_ok]
  decide +kernel
def t67087 : CertTree := (.branch false t106356 [(2,t106357),(4,t106358),(6,t106359),(7,t106360)])
theorem t67087_ok : checkTreeNode 11 72 9 [4,2,0,1,0,7,0,0,3,5] [] [] t67087 = true := by
  dsimp only [t67087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106356_ok,t106357_ok,t106358_ok,t106359_ok,t106360_ok]
  decide +kernel
def t67086 : CertTree := (.branch false t106352 [(2,t106353),(4,t106354),(6,t106355)])
theorem t67086_ok : checkTreeNode 11 72 9 [4,2,0,1,0,5,0,8,3,7] [] [] t67086 = true := by
  dsimp only [t67086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106352_ok,t106353_ok,t106354_ok,t106355_ok]
  decide +kernel
def t67085 : CertTree := (.branch false t106348 [(2,t106349),(4,t106350),(7,t106351)])
theorem t67085_ok : checkTreeNode 11 72 9 [4,2,0,1,0,5,8,0,3,7] [] [] t67085 = true := by
  dsimp only [t67085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106348_ok,t106349_ok,t106350_ok,t106351_ok]
  decide +kernel
def t67084 : CertTree := (.dual 10001 [(222,p 0x2aa94730939449c834618830c2),(667,p 0x2aa92730739439c834618828c2),(889,p 0x2639ce)] [])
theorem t67084_ok : checkTreeNode 11 72 9 [4,2,0,1,8,5,0,0,3,7] [] [] t67084 = true := by
  decide +kernel
def t67083 : CertTree := (.conflictDup 1 3 8 10)
theorem t67083_ok : checkTreeNode 11 72 9 [4,2,8,1,0,5,0,0,3,7] [] [] t67083 = true := by
  decide +kernel
def t67082 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67082_ok : checkTreeNode 11 72 9 [4,2,0,1,0,5,0,0,3,7] [8] [] t67082 = true := by
  decide +kernel
def t67081 : CertTree := (.branch false t106344 [(2,t106345),(4,t106346),(6,t106347)])
theorem t67081_ok : checkTreeNode 11 72 9 [4,2,0,1,0,5,0,7,3,8] [] [] t67081 = true := by
  dsimp only [t67081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106344_ok,t106345_ok,t106346_ok,t106347_ok]
  decide +kernel
def t67080 : CertTree := (.dual 10004 [(78,p 0xa94a48a520528e294626494834618828c2),(310,p 0x54a524529029471e31482c418820c2),(930,p 0x54a524529029471a31482c418820c2),(232,p 0x54a524529034629020c6),(698,p 0x2a52922948162948),(1861,p 0x5294)] [])
theorem t67080_ok : checkTreeNode 11 72 9 [4,2,0,1,0,5,8,7,3,0] [] [] t67080 = true := by
  decide +kernel
def t67079 : CertTree := (.dual 10002 [(370,p 0xa94a48a520a92730839441c834618830c2),(618,p 0xa94a48a520a90730739439c82c518828c2),(987,p 0x54a52439ce),(62,p 0x2a5292),(1296,p 0x5294)] [])
theorem t67079_ok : checkTreeNode 11 72 9 [4,2,0,1,8,5,0,7,3,0] [] [] t67079 = true := by
  decide +kernel
def t67078 : CertTree := (.conflictDup 1 3 7 9)
theorem t67078_ok : checkTreeNode 11 72 9 [4,2,8,1,0,5,0,7,3,0] [] [] t67078 = true := by
  decide +kernel
def t67077 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t67077_ok : checkTreeNode 11 72 9 [4,2,0,1,0,5,0,7,3,0] [8] [] t67077 = true := by
  decide +kernel
def t35587 : CertTree := (.branch false t67090 [(2,t67091),(4,t67092),(6,t67093),(7,t67094)])
theorem t35587_ok : checkTreeNode 11 72 8 [5,2,0,1,0,4,0,0,3,6] [] [] t35587 = true := by
  dsimp only [t35587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67090_ok,t67091_ok,t67092_ok,t67093_ok,t67094_ok]
  decide +kernel
def t35586 : CertTree := (.advance 8 10 t67089)
theorem t35586_ok : checkTreeNode 11 72 8 [4,2,0,1,0,0,0,7,3,5] [] [] t35586 = true := by
  dsimp only [t35586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67089_ok]
  decide +kernel
def t35585 : CertTree := (.advance 8 10 t67088)
theorem t35585_ok : checkTreeNode 11 72 8 [4,2,0,1,0,0,7,0,3,5] [] [] t35585 = true := by
  dsimp only [t35585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67088_ok]
  decide +kernel
def t35584 : CertTree := (.advance 8 10 t67087)
theorem t35584_ok : checkTreeNode 11 72 8 [4,2,0,1,0,7,0,0,3,5] [] [] t35584 = true := by
  dsimp only [t35584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67087_ok]
  decide +kernel
def t35583 : CertTree := (.conflictDup 3 5 8 10)
theorem t35583_ok : checkTreeNode 11 72 8 [4,2,0,1,7,0,0,0,3,5] [] [] t35583 = true := by
  decide +kernel
def t35582 : CertTree := (.conflictDup 2 4 8 10)
theorem t35582_ok : checkTreeNode 11 72 8 [4,2,7,1,0,0,0,0,3,5] [] [] t35582 = true := by
  decide +kernel
def t35581 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t35581_ok : checkTreeNode 11 72 8 [4,2,0,1,0,0,0,0,3,5] [7] [] t35581 = true := by
  decide +kernel
def t35580 : CertTree := (.branch false t67082 [(2,t67083),(4,t67084),(6,t67085),(7,t67086)])
theorem t35580_ok : checkTreeNode 11 72 8 [4,2,0,1,0,5,0,0,3,7] [] [] t35580 = true := by
  dsimp only [t35580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67082_ok,t67083_ok,t67084_ok,t67085_ok,t67086_ok]
  decide +kernel
def t35579 : CertTree := (.branch false t67077 [(2,t67078),(4,t67079),(6,t67080),(9,t67081)])
theorem t35579_ok : checkTreeNode 11 72 8 [4,2,0,1,0,5,0,7,3,0] [] [] t35579 = true := by
  dsimp only [t35579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67077_ok,t67078_ok,t67079_ok,t67080_ok,t67081_ok]
  decide +kernel
def t35578 : CertTree := (.dual 10001 [(417,p 0x1529492a520e25061e394834518828c2),(833,p 0x1529492a520e25061e39482c418820c2)] [])
theorem t35578_ok : checkTreeNode 11 72 8 [4,2,0,1,0,5,7,0,3,0] [] [] t35578 = true := by
  decide +kernel
def t35577 : CertTree := (.dual 10002 [(455,p 0x1529492aa94730939449c834618830c2),(454,p 0x1529492a992730739439c834518828c2),(909,p 0xa5284210),(5455,p 0x5294)] [])
theorem t35577_ok : checkTreeNode 11 72 8 [4,2,0,1,7,5,0,0,3,0] [] [] t35577 = true := by
  decide +kernel
def t35576 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t35576_ok : checkTreeNode 11 72 8 [4,2,7,1,0,5,0,0,3,0] [] [] t35576 = true := by
  decide +kernel
def t35575 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t35575_ok : checkTreeNode 11 72 8 [4,2,0,1,0,5,0,0,3,0] [7] [] t35575 = true := by
  decide +kernel
def t16047 : CertTree := (.dual 10 [(1,p 0x2a51cc3c729068c3109),(3,p 0x5)] [])
theorem t16047_ok : checkTreeNode 11 72 7 [0,2,0,1,0,4,0,6,3,5] [] [] t16047 = true := by
  decide +kernel
def t16046 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c729058a3109),(666,p 0x54a41c420c3c72905883109),(4667,p 0x3)] [])
theorem t16046_ok : checkTreeNode 11 72 7 [0,2,0,1,0,4,6,0,3,5] [] [] t16046 = true := by
  decide +kernel
def t16045 : CertTree := (.dual 9998 [(833,p 0x55528e610728739068c310d),(834,p 0x88e7385),(833,p 0x108405),(833,p 0x5)] [])
theorem t16045_ok : checkTreeNode 11 72 7 [0,2,0,1,6,4,0,0,3,5] [] [] t16045 = true := by
  decide +kernel
def t16044 : CertTree := (.conflictDup 1 3 8 10)
theorem t16044_ok : checkTreeNode 11 72 7 [0,2,6,1,0,4,0,0,3,5] [] [] t16044 = true := by
  decide +kernel
def t16043 : CertTree := (.conflictDup 0 2 8 10)
theorem t16043_ok : checkTreeNode 11 72 7 [6,2,0,1,0,4,0,0,3,5] [] [] t16043 = true := by
  decide +kernel
def t16042 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t16042_ok : checkTreeNode 11 72 7 [0,2,0,1,0,4,0,0,3,5] [6] [] t16042 = true := by
  decide +kernel
def t16041 : CertTree := (.advance 0 2 t35587)
theorem t16041_ok : checkTreeNode 11 72 7 [5,2,0,1,0,4,0,0,3,6] [] [] t16041 = true := by
  dsimp only [t16041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35587_ok]
  decide +kernel
def t16040 : CertTree := (.dual 10004 [(244,p 0x15294914a41528e626494834618830c2),(244,p 0x15294914a41528e622414834618828c2),(732,p 0x15294914a41320e61a314824418820c2),(5365,p 0x5294)] [])
theorem t16040_ok : checkTreeNode 11 72 7 [5,2,0,1,0,4,0,6,3,0] [] [] t16040 = true := by
  decide +kernel
def t16039 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394834418820c2),(666,p 0x1529492a4a0e25061e39482c418820c2)] [])
theorem t16039_ok : checkTreeNode 11 72 7 [5,2,0,1,0,4,6,0,3,0] [] [] t16039 = true := by
  decide +kernel
def t16038 : CertTree := (.conflictDup 0 2 3 5)
theorem t16038_ok : checkTreeNode 11 72 7 [5,2,0,1,6,4,0,0,3,0] [] [] t16038 = true := by
  decide +kernel
def t16037 : CertTree := (.conflictDup 0 2 2 4)
theorem t16037_ok : checkTreeNode 11 72 7 [5,2,6,1,0,4,0,0,3,0] [] [] t16037 = true := by
  decide +kernel
def t16036 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t16036_ok : checkTreeNode 11 72 7 [5,2,0,1,0,4,0,0,3,0] [6] [] t16036 = true := by
  decide +kernel
def t16035 : CertTree := (.branch false t35581 [(2,t35582),(4,t35583),(5,t35584),(6,t35585),(7,t35586)])
theorem t16035_ok : checkTreeNode 11 72 7 [4,2,0,1,0,0,0,0,3,5] [] [] t16035 = true := by
  dsimp only [t16035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35581_ok,t35582_ok,t35583_ok,t35584_ok,t35585_ok,t35586_ok]
  decide +kernel
def t16034 : CertTree := (.branch false t35575 [(2,t35576),(4,t35577),(6,t35578),(7,t35579),(9,t35580)])
theorem t16034_ok : checkTreeNode 11 72 7 [4,2,0,1,0,5,0,0,3,0] [] [] t16034 = true := by
  dsimp only [t16034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35575_ok,t35576_ok,t35577_ok,t35578_ok,t35579_ok,t35580_ok]
  decide +kernel
def t5544 : CertTree := (.branch false t16042 [(0,t16043),(2,t16044),(4,t16045),(6,t16046),(7,t16047)])
theorem t5544_ok : checkTreeNode 11 72 6 [0,2,0,1,0,4,0,0,3,5] [] [] t5544 = true := by
  dsimp only [t5544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16042_ok,t16043_ok,t16044_ok,t16045_ok,t16046_ok,t16047_ok]
  decide +kernel
def t5543 : CertTree := (.dual 10002 [(541,p 0x2a529229482a51cc44729068c310b),(270,p 0x2a529229482a51cc3c729068a3109),(270,p 0x2a529229482641cc3462904883109),(2568,p 0xa94a485)] [])
theorem t5543_ok : checkTreeNode 11 72 6 [0,2,0,1,0,4,0,5,3,0] [] [] t5543 = true := by
  decide +kernel
def t5542 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c4a0c3c729058a3109),(666,p 0x2a529254a41c420c3c72905883109),(4667,p 0x14a503)] [])
theorem t5542_ok : checkTreeNode 11 72 6 [0,2,0,1,0,4,5,0,3,0] [] [] t5542 = true := by
  decide +kernel
def t5541 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728739068a310b),(2,p 0x1529492aa9073073945883109),(2,p 0xa94a4953c73983863107),(1,p 0x1529490e7385),(9,p 0x14a503)] [])
theorem t5541_ok : checkTreeNode 11 72 6 [0,2,0,1,5,4,0,0,3,0] [] [] t5541 = true := by
  decide +kernel
def t5540 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a30a510b),(2,p 0x1529492aa90730f18a40a5189),(2,p 0xa94a4953c739868a5207),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t5540_ok : checkTreeNode 11 72 6 [0,2,5,1,0,4,0,0,3,0] [] [] t5540 = true := by
  decide +kernel
def t5539 : CertTree := (.branch false t16036 [(2,t16037),(4,t16038),(6,t16039),(7,t16040),(9,t16041)])
theorem t5539_ok : checkTreeNode 11 72 6 [5,2,0,1,0,4,0,0,3,0] [] [] t5539 = true := by
  dsimp only [t5539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16036_ok,t16037_ok,t16038_ok,t16039_ok,t16040_ok,t16041_ok]
  decide +kernel
def t5538 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44729068a310b),(2,p 0x54a524aaa41cc3c62905883109),(2,p 0x54a524a9e39cc3452903863107),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t5538_ok : checkTreeNode 11 72 6 [0,2,0,1,0,4,0,0,3,0] [5] [] t5538 = true := by
  decide +kernel
def t5537 : CertTree := (.advance 0 2 t16035)
theorem t5537_ok : checkTreeNode 11 72 6 [4,2,0,1,0,0,0,0,3,5] [] [] t5537 = true := by
  dsimp only [t5537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16035_ok]
  decide +kernel
def t5536 : CertTree := (.dual 10002 [(1667,p 0x2a529229482689a314824418820c2),(1666,p 0x1529491e6962948),(1667,p 0x5294)] [])
theorem t5536_ok : checkTreeNode 11 72 6 [4,2,0,1,0,0,0,5,3,0] [] [] t5536 = true := by
  decide +kernel
def t5535 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c99e39482c518820c2),(666,p 0x2a529254a41c89e39482c418820c2),(4667,p 0x5294)] [])
theorem t5535_ok : checkTreeNode 11 72 6 [4,2,0,1,0,0,5,0,3,0] [] [] t5535 = true := by
  decide +kernel
def t5534 : CertTree := (.advance 0 2 t16034)
theorem t5534_ok : checkTreeNode 11 72 6 [4,2,0,1,0,5,0,0,3,0] [] [] t5534 = true := by
  dsimp only [t5534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16034_ok]
  decide +kernel
def t5533 : CertTree := (.conflictDup 0 2 3 5)
theorem t5533_ok : checkTreeNode 11 72 6 [4,2,0,1,5,0,0,0,3,0] [] [] t5533 = true := by
  decide +kernel
def t5532 : CertTree := (.conflictDup 0 2 2 4)
theorem t5532_ok : checkTreeNode 11 72 6 [4,2,5,1,0,0,0,0,3,0] [] [] t5532 = true := by
  decide +kernel
def t5531 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394834518828c2),(2,p 0x54a524aaa89e31482c418820c2),(2,p 0x54a524a9e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t5531_ok : checkTreeNode 11 72 6 [4,2,0,1,0,0,0,0,3,0] [5] [] t5531 = true := by
  decide +kernel
def t1496 : CertTree := (.dual 10002 [(1667,p 0x54a52452904d13462904883109),(833,p 0xa94a48a52089a58a5205),(833,p 0x1529491a58a5205)] [])
theorem t1496_ok : checkTreeNode 11 72 5 [0,2,0,1,0,0,0,4,3,0] [] [] t1496 = true := by
  decide +kernel
def t1495 : CertTree := (.dual 8 [(1,p 0x54a524a9483933c729058a3109),(2,p 0xa94a485)] [])
theorem t1495_ok : checkTreeNode 11 72 5 [0,2,0,1,0,0,4,0,3,0] [] [] t1495 = true := by
  decide +kernel
def t1494 : CertTree := (.branch false t5538 [(0,t5539),(2,t5540),(4,t5541),(6,t5542),(7,t5543),(9,t5544)])
theorem t1494_ok : checkTreeNode 11 72 5 [0,2,0,1,0,4,0,0,3,0] [] [] t1494 = true := by
  dsimp only [t1494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5538_ok,t5539_ok,t5540_ok,t5541_ok,t5542_ok,t5543_ok,t5544_ok]
  decide +kernel
def t1493 : CertTree := (.dual 9999 [(135,p 0x54a524aaaa92628931068c310b),(946,p 0x54a524aaa78e628731058a310b),(1284,p 0x1529492678c6305),(203,p 0x54a52478c6305),(810,p 0x1529490c6305)] [])
theorem t1493_ok : checkTreeNode 11 72 5 [0,2,0,1,4,0,0,0,3,0] [] [] t1493 = true := by
  decide +kernel
def t1492 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394818a30a510b),(2,p 0x2a529255544f18a40a5189),(2,p 0x1529492a79e68a5207),(1,p 0x1529491e68a5285),(9,p 0x14a503)] [])
theorem t1492_ok : checkTreeNode 11 72 5 [0,2,4,1,0,0,0,0,3,0] [] [] t1492 = true := by
  decide +kernel
def t1491 : CertTree := (.branch false t5531 [(2,t5532),(4,t5533),(5,t5534),(6,t5535),(7,t5536),(9,t5537)])
theorem t1491_ok : checkTreeNode 11 72 5 [4,2,0,1,0,0,0,0,3,0] [] [] t1491 = true := by
  dsimp only [t1491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5531_ok,t5532_ok,t5533_ok,t5534_ok,t5535_ok,t5536_ok,t5537_ok]
  decide +kernel
end Pure11L72
