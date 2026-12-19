import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227693 : CertTree := (.conflictDup 0 4 7 10)
theorem t227693_ok : checkTreeNode 11 72 16 [3,1,10,9,13,5,7,15,2,6] [] [] t227693 = true := by
  decide +kernel
def t227692 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t227692_ok : checkTreeNode 11 72 16 [3,1,10,9,13,5,7,0,2,6] [15] [] t227692 = true := by
  decide +kernel
def t227691 : CertTree := (.conflictDup 0 4 7 10)
theorem t227691_ok : checkTreeNode 11 72 16 [3,1,10,9,7,5,13,15,2,6] [] [] t227691 = true := by
  decide +kernel
def t227690 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227690_ok : checkTreeNode 11 72 16 [3,1,10,9,7,5,13,0,2,6] [15] [] t227690 = true := by
  decide +kernel
def t224317 : CertTree := (.branch false t227692 [(7,t227693)])
theorem t224317_ok : checkTreeNode 11 72 15 [3,1,10,9,13,5,7,0,2,6] [] [] t224317 = true := by
  dsimp only [t224317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227692_ok,t227693_ok]
  decide +kernel
def t224316 : CertTree := (.conflictDup 2 4 6 10)
theorem t224316_ok : checkTreeNode 11 72 15 [3,1,14,13,7,5,10,9,2,6] [] [] t224316 = true := by
  decide +kernel
def t224315 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224315_ok : checkTreeNode 11 72 15 [3,1,0,13,7,5,10,9,2,6] [14] [] t224315 = true := by
  decide +kernel
def t224314 : CertTree := (.branch false t227690 [(7,t227691)])
theorem t224314_ok : checkTreeNode 11 72 15 [3,1,10,9,7,5,13,0,2,6] [] [] t224314 = true := by
  dsimp only [t224314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227690_ok,t227691_ok]
  decide +kernel
def t216525 : CertTree := (.conflictDup 2 4 5 8)
theorem t216525_ok : checkTreeNode 11 72 14 [3,1,13,10,12,5,11,7,2,6] [] [] t216525 = true := by
  decide +kernel
def t216524 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216524_ok : checkTreeNode 11 72 14 [3,1,0,10,12,5,11,7,2,6] [13] [] t216524 = true := by
  decide +kernel
def t216523 : CertTree := (.conflictDup 1 4 6 8)
theorem t216523_ok : checkTreeNode 11 72 14 [3,1,10,9,0,5,7,13,2,6] [] [] t216523 = true := by
  decide +kernel
def t216522 : CertTree := (.advance 0 3 t224317)
theorem t216522_ok : checkTreeNode 11 72 14 [3,1,10,9,13,5,7,0,2,6] [] [] t216522 = true := by
  dsimp only [t216522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224317_ok]
  decide +kernel
def t216521 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216521_ok : checkTreeNode 11 72 14 [3,1,10,9,0,5,7,0,2,6] [13] [] t216521 = true := by
  decide +kernel
def t216520 : CertTree := (.branch false t224315 [(2,t224316)])
theorem t216520_ok : checkTreeNode 11 72 14 [3,1,0,13,7,5,10,9,2,6] [] [] t216520 = true := by
  dsimp only [t216520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224315_ok,t224316_ok]
  decide +kernel
def t216519 : CertTree := (.conflictDup 0 3 7 10)
theorem t216519_ok : checkTreeNode 11 72 14 [3,1,13,0,7,5,10,9,2,6] [] [] t216519 = true := by
  decide +kernel
def t216518 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t216518_ok : checkTreeNode 11 72 14 [3,1,0,0,7,5,10,9,2,6] [13] [] t216518 = true := by
  decide +kernel
def t216517 : CertTree := (.conflictDup 3 6 7 10)
theorem t216517_ok : checkTreeNode 11 72 14 [3,1,10,9,7,5,0,13,2,6] [] [] t216517 = true := by
  decide +kernel
def t216516 : CertTree := (.advance 0 3 t224314)
theorem t216516_ok : checkTreeNode 11 72 14 [3,1,10,9,7,5,13,0,2,6] [] [] t216516 = true := by
  dsimp only [t216516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224314_ok]
  decide +kernel
def t216515 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t216515_ok : checkTreeNode 11 72 14 [3,1,10,9,7,5,0,0,2,6] [13] [] t216515 = true := by
  decide +kernel
def t216514 : CertTree := (.conflictDup 0 4 6 10)
theorem t216514_ok : checkTreeNode 11 72 14 [3,1,13,10,11,5,12,6,2,7] [] [] t216514 = true := by
  decide +kernel
def t216513 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216513_ok : checkTreeNode 11 72 14 [3,1,0,10,11,5,12,6,2,7] [13] [] t216513 = true := by
  decide +kernel
def t200393 : CertTree := (.conflictDup 0 3 7 9)
theorem t200393_ok : checkTreeNode 11 72 13 [3,1,10,6,0,8,5,12,2,7] [] [] t200393 = true := by
  decide +kernel
def t200392 : CertTree := (.conflictDup 0 4 4 6)
theorem t200392_ok : checkTreeNode 11 72 13 [3,1,10,6,12,8,5,0,2,7] [] [] t200392 = true := by
  decide +kernel
def t200391 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t200391_ok : checkTreeNode 11 72 13 [3,1,10,6,0,8,5,0,2,7] [12] [] t200391 = true := by
  decide +kernel
def t200390 : CertTree := (.conflictDup 4 6 7 10)
theorem t200390_ok : checkTreeNode 11 72 13 [3,1,0,6,7,12,5,9,2,8] [] [] t200390 = true := by
  decide +kernel
def t200389 : CertTree := (.conflictDup 1 4 7 10)
theorem t200389_ok : checkTreeNode 11 72 13 [3,1,12,6,7,0,5,9,2,8] [] [] t200389 = true := by
  decide +kernel
def t200388 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200388_ok : checkTreeNode 11 72 13 [3,1,0,6,7,0,5,9,2,8] [12] [] t200388 = true := by
  decide +kernel
def t200387 : CertTree := (.branch false t216524 [(2,t216525)])
theorem t200387_ok : checkTreeNode 11 72 13 [3,1,0,10,12,5,11,7,2,6] [] [] t200387 = true := by
  dsimp only [t200387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216524_ok,t216525_ok]
  decide +kernel
def t200386 : CertTree := (.conflictDup 0 4 6 10)
theorem t200386_ok : checkTreeNode 11 72 13 [3,1,12,10,0,5,11,7,2,6] [] [] t200386 = true := by
  decide +kernel
def t200385 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200385_ok : checkTreeNode 11 72 13 [3,1,0,10,0,5,11,7,2,6] [12] [] t200385 = true := by
  decide +kernel
def t200384 : CertTree := (.conflictDup 3 5 6 9)
theorem t200384_ok : checkTreeNode 11 72 13 [3,1,0,10,11,5,12,7,2,6] [] [] t200384 = true := by
  decide +kernel
def t200383 : CertTree := (.conflictDup 0 3 4 6)
theorem t200383_ok : checkTreeNode 11 72 13 [3,1,12,10,11,5,0,7,2,6] [] [] t200383 = true := by
  decide +kernel
def t200382 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200382_ok : checkTreeNode 11 72 13 [3,1,0,10,11,5,0,7,2,6] [12] [] t200382 = true := by
  decide +kernel
def t200381 : CertTree := (.branch false t216521 [(4,t216522),(7,t216523)])
theorem t200381_ok : checkTreeNode 11 72 13 [3,1,10,9,0,5,7,0,2,6] [] [] t200381 = true := by
  dsimp only [t200381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216521_ok,t216522_ok,t216523_ok]
  decide +kernel
def t200380 : CertTree := (.branch false t216518 [(2,t216519),(3,t216520)])
theorem t200380_ok : checkTreeNode 11 72 13 [3,1,0,0,7,5,10,9,2,6] [] [] t200380 = true := by
  dsimp only [t200380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216518_ok,t216519_ok,t216520_ok]
  decide +kernel
def t200379 : CertTree := (.branch false t216515 [(6,t216516),(7,t216517)])
theorem t200379_ok : checkTreeNode 11 72 13 [3,1,10,9,7,5,0,0,2,6] [] [] t200379 = true := by
  dsimp only [t200379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216515_ok,t216516_ok,t216517_ok]
  decide +kernel
def t200378 : CertTree := (.conflictDup 4 6 7 10)
theorem t200378_ok : checkTreeNode 11 72 13 [3,1,0,7,12,5,10,9,2,6] [] [] t200378 = true := by
  decide +kernel
def t200377 : CertTree := (.conflictDup 2 4 6 8)
theorem t200377_ok : checkTreeNode 11 72 13 [3,1,12,7,0,5,10,9,2,6] [] [] t200377 = true := by
  decide +kernel
def t200376 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200376_ok : checkTreeNode 11 72 13 [3,1,0,7,0,5,10,9,2,6] [12] [] t200376 = true := by
  decide +kernel
def t200375 : CertTree := (.branch false t216513 [(2,t216514)])
theorem t200375_ok : checkTreeNode 11 72 13 [3,1,0,10,11,5,12,6,2,7] [] [] t200375 = true := by
  dsimp only [t200375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216513_ok,t216514_ok]
  decide +kernel
def t200374 : CertTree := (.conflictDup 0 3 4 6)
theorem t200374_ok : checkTreeNode 11 72 13 [3,1,12,10,11,5,0,6,2,7] [] [] t200374 = true := by
  decide +kernel
def t200373 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200373_ok : checkTreeNode 11 72 13 [3,1,0,10,11,5,0,6,2,7] [12] [] t200373 = true := by
  decide +kernel
def t173461 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t173461_ok : checkTreeNode 11 72 12 [3,1,0,6,0,11,5,8,2,7] [] [] t173461 = true := by
  decide +kernel
def t173460 : CertTree := (.conflictDup 3 5 7 10)
theorem t173460_ok : checkTreeNode 11 72 12 [3,1,0,6,11,0,5,8,2,7] [] [] t173460 = true := by
  decide +kernel
def t173459 : CertTree := (.conflictDup 2 4 7 10)
theorem t173459_ok : checkTreeNode 11 72 12 [3,1,11,6,0,0,5,8,2,7] [] [] t173459 = true := by
  decide +kernel
def t173458 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t173458_ok : checkTreeNode 11 72 12 [3,1,0,6,0,0,5,8,2,7] [11] [] t173458 = true := by
  decide +kernel
def t173457 : CertTree := (.conflictDup 4 6 7 10)
theorem t173457_ok : checkTreeNode 11 72 12 [3,1,0,6,11,8,5,10,2,7] [] [] t173457 = true := by
  decide +kernel
def t173456 : CertTree := (.conflictDup 1 3 7 9)
theorem t173456_ok : checkTreeNode 11 72 12 [3,1,11,6,0,8,5,10,2,7] [] [] t173456 = true := by
  decide +kernel
def t173455 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173455_ok : checkTreeNode 11 72 12 [3,1,0,6,0,8,5,10,2,7] [11] [] t173455 = true := by
  decide +kernel
def t173454 : CertTree := (.conflictDup 5 7 7 9)
theorem t173454_ok : checkTreeNode 11 72 12 [3,1,0,6,10,8,5,11,2,7] [] [] t173454 = true := by
  decide +kernel
def t173453 : CertTree := (.conflictDup 1 4 4 6)
theorem t173453_ok : checkTreeNode 11 72 12 [3,1,11,6,10,8,5,0,2,7] [] [] t173453 = true := by
  decide +kernel
def t173452 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173452_ok : checkTreeNode 11 72 12 [3,1,0,6,10,8,5,0,2,7] [11] [] t173452 = true := by
  decide +kernel
def t173451 : CertTree := (.branch false t200391 [(4,t200392),(7,t200393)])
theorem t173451_ok : checkTreeNode 11 72 12 [3,1,10,6,0,8,5,0,2,7] [] [] t173451 = true := by
  dsimp only [t173451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200391_ok,t200392_ok,t200393_ok]
  decide +kernel
def t173450 : CertTree := (.conflictDup 4 6 7 10)
theorem t173450_ok : checkTreeNode 11 72 12 [3,1,0,6,8,11,5,10,2,7] [] [] t173450 = true := by
  decide +kernel
def t173449 : CertTree := (.conflictDup 1 3 7 9)
theorem t173449_ok : checkTreeNode 11 72 12 [3,1,11,6,8,0,5,10,2,7] [] [] t173449 = true := by
  decide +kernel
def t173448 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173448_ok : checkTreeNode 11 72 12 [3,1,0,6,8,0,5,10,2,7] [11] [] t173448 = true := by
  decide +kernel
def t173447 : CertTree := (.conflictDup 4 6 6 9)
theorem t173447_ok : checkTreeNode 11 72 12 [3,1,0,6,8,10,5,11,2,7] [] [] t173447 = true := by
  decide +kernel
def t173446 : CertTree := (.conflictDup 0 3 5 7)
theorem t173446_ok : checkTreeNode 11 72 12 [3,1,11,6,8,10,5,0,2,7] [] [] t173446 = true := by
  decide +kernel
def t173445 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173445_ok : checkTreeNode 11 72 12 [3,1,0,6,8,10,5,0,2,7] [11] [] t173445 = true := by
  decide +kernel
def t173444 : CertTree := (.conflictDup 4 7 7 10)
theorem t173444_ok : checkTreeNode 11 72 12 [3,1,0,6,9,7,5,11,2,8] [] [] t173444 = true := by
  decide +kernel
def t173443 : CertTree := (.conflictDup 1 3 5 7)
theorem t173443_ok : checkTreeNode 11 72 12 [3,1,11,6,9,7,5,0,2,8] [] [] t173443 = true := by
  decide +kernel
def t173442 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173442_ok : checkTreeNode 11 72 12 [3,1,0,6,9,7,5,0,2,8] [11] [] t173442 = true := by
  decide +kernel
def t173441 : CertTree := (.branch false t200388 [(2,t200389),(5,t200390)])
theorem t173441_ok : checkTreeNode 11 72 12 [3,1,0,6,7,0,5,9,2,8] [] [] t173441 = true := by
  dsimp only [t173441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200388_ok,t200389_ok,t200390_ok]
  decide +kernel
def t173440 : CertTree := (.conflictDup 4 7 7 10)
theorem t173440_ok : checkTreeNode 11 72 12 [3,1,0,6,7,9,5,11,2,8] [] [] t173440 = true := by
  decide +kernel
def t173439 : CertTree := (.conflictDup 0 4 4 7)
theorem t173439_ok : checkTreeNode 11 72 12 [3,1,11,6,7,9,5,0,2,8] [] [] t173439 = true := by
  decide +kernel
def t173438 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173438_ok : checkTreeNode 11 72 12 [3,1,0,6,7,9,5,0,2,8] [11] [] t173438 = true := by
  decide +kernel
def t173437 : CertTree := (.branch false t200385 [(2,t200386),(4,t200387)])
theorem t173437_ok : checkTreeNode 11 72 12 [3,1,0,10,0,5,11,7,2,6] [] [] t173437 = true := by
  dsimp only [t173437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200385_ok,t200386_ok,t200387_ok]
  decide +kernel
def t173436 : CertTree := (.branch false t200382 [(2,t200383),(6,t200384)])
theorem t173436_ok : checkTreeNode 11 72 12 [3,1,0,10,11,5,0,7,2,6] [] [] t173436 = true := by
  dsimp only [t173436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200382_ok,t200383_ok,t200384_ok]
  decide +kernel
def t173435 : CertTree := (.conflictDup 0 3 7 10)
theorem t173435_ok : checkTreeNode 11 72 12 [3,1,11,10,0,5,0,7,2,6] [] [] t173435 = true := by
  decide +kernel
def t173434 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173434_ok : checkTreeNode 11 72 12 [3,1,0,10,0,5,0,7,2,6] [11] [] t173434 = true := by
  decide +kernel
def t173433 : CertTree := (.conflictDup 3 5 7 10)
theorem t173433_ok : checkTreeNode 11 72 12 [3,1,0,10,9,5,7,11,2,6] [] [] t173433 = true := by
  decide +kernel
def t173432 : CertTree := (.conflictDup 1 3 5 7)
theorem t173432_ok : checkTreeNode 11 72 12 [3,1,11,10,9,5,7,0,2,6] [] [] t173432 = true := by
  decide +kernel
def t173431 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173431_ok : checkTreeNode 11 72 12 [3,1,0,10,9,5,7,0,2,6] [11] [] t173431 = true := by
  decide +kernel
def t173430 : CertTree := (.conflictDup 3 5 7 10)
theorem t173430_ok : checkTreeNode 11 72 12 [3,1,0,9,10,5,7,11,2,6] [] [] t173430 = true := by
  decide +kernel
def t173429 : CertTree := (.conflictDup 1 3 5 7)
theorem t173429_ok : checkTreeNode 11 72 12 [3,1,11,9,10,5,7,0,2,6] [] [] t173429 = true := by
  decide +kernel
def t173428 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173428_ok : checkTreeNode 11 72 12 [3,1,0,9,10,5,7,0,2,6] [11] [] t173428 = true := by
  decide +kernel
def t173427 : CertTree := (.advance 5 7 t200381)
theorem t173427_ok : checkTreeNode 11 72 12 [3,1,10,9,0,5,7,0,2,6] [] [] t173427 = true := by
  dsimp only [t173427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200381_ok]
  decide +kernel
def t173426 : CertTree := (.advance 4 6 t200380)
theorem t173426_ok : checkTreeNode 11 72 12 [3,1,0,0,7,5,10,9,2,6] [] [] t173426 = true := by
  dsimp only [t173426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200380_ok]
  decide +kernel
def t173425 : CertTree := (.conflictDup 3 6 6 9)
theorem t173425_ok : checkTreeNode 11 72 12 [3,1,0,10,7,5,9,11,2,6] [] [] t173425 = true := by
  decide +kernel
def t173424 : CertTree := (.conflictDup 2 4 4 7)
theorem t173424_ok : checkTreeNode 11 72 12 [3,1,11,10,7,5,9,0,2,6] [] [] t173424 = true := by
  decide +kernel
def t173423 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173423_ok : checkTreeNode 11 72 12 [3,1,0,10,7,5,9,0,2,6] [11] [] t173423 = true := by
  decide +kernel
def t173422 : CertTree := (.conflictDup 3 6 6 8)
theorem t173422_ok : checkTreeNode 11 72 12 [3,1,0,9,7,5,10,11,2,6] [] [] t173422 = true := by
  decide +kernel
def t173421 : CertTree := (.conflictDup 0 3 5 7)
theorem t173421_ok : checkTreeNode 11 72 12 [3,1,11,9,7,5,10,0,2,6] [] [] t173421 = true := by
  decide +kernel
def t173420 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173420_ok : checkTreeNode 11 72 12 [3,1,0,9,7,5,10,0,2,6] [11] [] t173420 = true := by
  decide +kernel
def t173419 : CertTree := (.advance 4 6 t200379)
theorem t173419_ok : checkTreeNode 11 72 12 [3,1,10,9,7,5,0,0,2,6] [] [] t173419 = true := by
  dsimp only [t173419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200379_ok]
  decide +kernel
def t173418 : CertTree := (.branch false t200376 [(2,t200377),(4,t200378)])
theorem t173418_ok : checkTreeNode 11 72 12 [3,1,0,7,0,5,10,9,2,6] [] [] t173418 = true := by
  dsimp only [t173418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200376_ok,t200377_ok,t200378_ok]
  decide +kernel
def t173417 : CertTree := (.conflictDup 3 5 7 10)
theorem t173417_ok : checkTreeNode 11 72 12 [3,1,0,7,11,5,9,10,2,6] [] [] t173417 = true := by
  decide +kernel
def t173416 : CertTree := (.conflictDup 2 4 7 10)
theorem t173416_ok : checkTreeNode 11 72 12 [3,1,11,7,0,5,9,10,2,6] [] [] t173416 = true := by
  decide +kernel
def t173415 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173415_ok : checkTreeNode 11 72 12 [3,1,0,7,0,5,9,10,2,6] [11] [] t173415 = true := by
  decide +kernel
def t173414 : CertTree := (.conflictDup 3 6 6 9)
theorem t173414_ok : checkTreeNode 11 72 12 [3,1,0,7,10,5,9,11,2,6] [] [] t173414 = true := by
  decide +kernel
def t173413 : CertTree := (.conflictDup 0 3 4 6)
theorem t173413_ok : checkTreeNode 11 72 12 [3,1,11,7,10,5,9,0,2,6] [] [] t173413 = true := by
  decide +kernel
def t173412 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173412_ok : checkTreeNode 11 72 12 [3,1,0,7,10,5,9,0,2,6] [11] [] t173412 = true := by
  decide +kernel
def t173411 : CertTree := (.conflictDup 3 6 6 8)
theorem t173411_ok : checkTreeNode 11 72 12 [3,1,0,7,9,5,11,10,2,6] [] [] t173411 = true := by
  decide +kernel
def t173410 : CertTree := (.conflictDup 2 4 7 10)
theorem t173410_ok : checkTreeNode 11 72 12 [3,1,11,7,9,5,0,10,2,6] [] [] t173410 = true := by
  decide +kernel
def t173409 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t173409_ok : checkTreeNode 11 72 12 [3,1,0,7,9,5,0,10,2,6] [11] [] t173409 = true := by
  decide +kernel
def t173408 : CertTree := (.conflictDup 3 6 6 8)
theorem t173408_ok : checkTreeNode 11 72 12 [3,1,0,7,9,5,10,11,2,6] [] [] t173408 = true := by
  decide +kernel
def t173407 : CertTree := (.conflictDup 0 3 5 7)
theorem t173407_ok : checkTreeNode 11 72 12 [3,1,11,7,9,5,10,0,2,6] [] [] t173407 = true := by
  decide +kernel
def t173406 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173406_ok : checkTreeNode 11 72 12 [3,1,0,7,9,5,10,0,2,6] [11] [] t173406 = true := by
  decide +kernel
def t173405 : CertTree := (.dual 3 [(1,p 0x314a1c318818c2)] [])
theorem t173405_ok : checkTreeNode 11 72 12 [3,1,0,10,0,5,11,6,2,7] [] [] t173405 = true := by
  decide +kernel
def t173404 : CertTree := (.branch false t200373 [(2,t200374),(6,t200375)])
theorem t173404_ok : checkTreeNode 11 72 12 [3,1,0,10,11,5,0,6,2,7] [] [] t173404 = true := by
  dsimp only [t173404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200373_ok,t200374_ok,t200375_ok]
  decide +kernel
def t173403 : CertTree := (.conflictDup 0 3 7 10)
theorem t173403_ok : checkTreeNode 11 72 12 [3,1,11,10,0,5,0,6,2,7] [] [] t173403 = true := by
  decide +kernel
def t173402 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173402_ok : checkTreeNode 11 72 12 [3,1,0,10,0,5,0,6,2,7] [11] [] t173402 = true := by
  decide +kernel
def t173401 : CertTree := (.conflictDup 3 5 5 7)
theorem t173401_ok : checkTreeNode 11 72 12 [3,1,0,7,9,5,11,6,2,10] [] [] t173401 = true := by
  decide +kernel
def t173400 : CertTree := (.conflictDup 1 3 8 10)
theorem t173400_ok : checkTreeNode 11 72 12 [3,1,11,7,9,5,0,6,2,10] [] [] t173400 = true := by
  decide +kernel
def t173399 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t173399_ok : checkTreeNode 11 72 12 [3,1,0,7,9,5,0,6,2,10] [11] [] t173399 = true := by
  decide +kernel
def t138754 : CertTree := (.branch false t173458 [(2,t173459),(4,t173460),(5,t173461)])
theorem t138754_ok : checkTreeNode 11 72 11 [3,1,0,6,0,0,5,8,2,7] [] [] t138754 = true := by
  dsimp only [t138754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173458_ok,t173459_ok,t173460_ok,t173461_ok]
  decide +kernel
def t138753 : CertTree := (.branch false t173455 [(2,t173456),(4,t173457)])
theorem t138753_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,5,10,2,7] [] [] t138753 = true := by
  dsimp only [t138753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173455_ok,t173456_ok,t173457_ok]
  decide +kernel
def t138752 : CertTree := (.branch false t173452 [(2,t173453),(7,t173454)])
theorem t138752_ok : checkTreeNode 11 72 11 [3,1,0,6,10,8,5,0,2,7] [] [] t138752 = true := by
  dsimp only [t138752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173452_ok,t173453_ok,t173454_ok]
  decide +kernel
def t138751 : CertTree := (.advance 1 3 t173451)
theorem t138751_ok : checkTreeNode 11 72 11 [3,1,10,6,0,8,5,0,2,7] [] [] t138751 = true := by
  dsimp only [t138751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173451_ok]
  decide +kernel
def t138750 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t138750_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,5,0,2,7] [10] [] t138750 = true := by
  decide +kernel
def t138749 : CertTree := (.branch false t173448 [(2,t173449),(5,t173450)])
theorem t138749_ok : checkTreeNode 11 72 11 [3,1,0,6,8,0,5,10,2,7] [] [] t138749 = true := by
  dsimp only [t138749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173448_ok,t173449_ok,t173450_ok]
  decide +kernel
def t138748 : CertTree := (.branch false t173445 [(2,t173446),(7,t173447)])
theorem t138748_ok : checkTreeNode 11 72 11 [3,1,0,6,8,10,5,0,2,7] [] [] t138748 = true := by
  dsimp only [t138748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173445_ok,t173446_ok,t173447_ok]
  decide +kernel
def t138747 : CertTree := (.conflictDup 0 3 3 5)
theorem t138747_ok : checkTreeNode 11 72 11 [3,1,10,6,8,0,5,0,2,7] [] [] t138747 = true := by
  decide +kernel
def t138746 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t138746_ok : checkTreeNode 11 72 11 [3,1,0,6,8,0,5,0,2,7] [10] [] t138746 = true := by
  decide +kernel
def t138745 : CertTree := (.branch false t173442 [(2,t173443),(7,t173444)])
theorem t138745_ok : checkTreeNode 11 72 11 [3,1,0,6,9,7,5,0,2,8] [] [] t138745 = true := by
  dsimp only [t138745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173442_ok,t173443_ok,t173444_ok]
  decide +kernel
def t138744 : CertTree := (.conflictDup 3 6 7 10)
theorem t138744_ok : checkTreeNode 11 72 11 [3,1,0,6,8,7,5,10,2,9] [] [] t138744 = true := by
  decide +kernel
def t138743 : CertTree := (.conflictDup 1 3 8 10)
theorem t138743_ok : checkTreeNode 11 72 11 [3,1,10,6,8,7,5,0,2,9] [] [] t138743 = true := by
  decide +kernel
def t138742 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t138742_ok : checkTreeNode 11 72 11 [3,1,0,6,8,7,5,0,2,9] [10] [] t138742 = true := by
  decide +kernel
def t138741 : CertTree := (.advance 7 9 t173441)
theorem t138741_ok : checkTreeNode 11 72 11 [3,1,0,6,7,0,5,9,2,8] [] [] t138741 = true := by
  dsimp only [t138741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173441_ok]
  decide +kernel
def t138740 : CertTree := (.branch false t173438 [(2,t173439),(7,t173440)])
theorem t138740_ok : checkTreeNode 11 72 11 [3,1,0,6,7,9,5,0,2,8] [] [] t138740 = true := by
  dsimp only [t138740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173438_ok,t173439_ok,t173440_ok]
  decide +kernel
def t138739 : CertTree := (.conflictDup 5 7 7 10)
theorem t138739_ok : checkTreeNode 11 72 11 [3,1,0,0,0,5,10,7,2,6] [] [] t138739 = true := by
  decide +kernel
def t138738 : CertTree := (.conflictDup 4 6 7 10)
theorem t138738_ok : checkTreeNode 11 72 11 [3,1,0,0,10,5,0,7,2,6] [] [] t138738 = true := by
  decide +kernel
def t138737 : CertTree := (.branch false t173434 [(2,t173435),(4,t173436),(6,t173437)])
theorem t138737_ok : checkTreeNode 11 72 11 [3,1,0,10,0,5,0,7,2,6] [] [] t138737 = true := by
  dsimp only [t138737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173434_ok,t173435_ok,t173436_ok,t173437_ok]
  decide +kernel
def t138736 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t138736_ok : checkTreeNode 11 72 11 [3,1,10,0,0,5,0,7,2,6] [] [] t138736 = true := by
  decide +kernel
def t138735 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t138735_ok : checkTreeNode 11 72 11 [3,1,0,0,0,5,0,7,2,6] [10] [] t138735 = true := by
  decide +kernel
def t138734 : CertTree := (.conflictDup 5 7 7 9)
theorem t138734_ok : checkTreeNode 11 72 11 [3,1,0,0,9,5,7,10,2,6] [] [] t138734 = true := by
  decide +kernel
def t138733 : CertTree := (.branch false t173431 [(2,t173432),(7,t173433)])
theorem t138733_ok : checkTreeNode 11 72 11 [3,1,0,10,9,5,7,0,2,6] [] [] t138733 = true := by
  dsimp only [t138733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173431_ok,t173432_ok,t173433_ok]
  decide +kernel
def t138732 : CertTree := (.conflictDup 0 3 4 6)
theorem t138732_ok : checkTreeNode 11 72 11 [3,1,10,0,9,5,7,0,2,6] [] [] t138732 = true := by
  decide +kernel
def t138731 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t138731_ok : checkTreeNode 11 72 11 [3,1,0,0,9,5,7,0,2,6] [10] [] t138731 = true := by
  decide +kernel
def t138730 : CertTree := (.conflictDup 5 7 7 9)
theorem t138730_ok : checkTreeNode 11 72 11 [3,1,0,9,0,5,7,10,2,6] [] [] t138730 = true := by
  decide +kernel
def t138729 : CertTree := (.branch false t173428 [(2,t173429),(7,t173430)])
theorem t138729_ok : checkTreeNode 11 72 11 [3,1,0,9,10,5,7,0,2,6] [] [] t138729 = true := by
  dsimp only [t138729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173428_ok,t173429_ok,t173430_ok]
  decide +kernel
def t138728 : CertTree := (.advance 1 3 t173427)
theorem t138728_ok : checkTreeNode 11 72 11 [3,1,10,9,0,5,7,0,2,6] [] [] t138728 = true := by
  dsimp only [t138728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173427_ok]
  decide +kernel
def t138727 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t138727_ok : checkTreeNode 11 72 11 [3,1,0,9,0,5,7,0,2,6] [10] [] t138727 = true := by
  decide +kernel
def t138726 : CertTree := (.advance 7 9 t173426)
theorem t138726_ok : checkTreeNode 11 72 11 [3,1,0,0,7,5,10,9,2,6] [] [] t138726 = true := by
  dsimp only [t138726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173426_ok]
  decide +kernel
def t138725 : CertTree := (.conflictDup 3 5 7 10)
theorem t138725_ok : checkTreeNode 11 72 11 [3,1,0,10,7,5,0,9,2,6] [] [] t138725 = true := by
  decide +kernel
def t138724 : CertTree := (.conflictDup 1 3 7 9)
theorem t138724_ok : checkTreeNode 11 72 11 [3,1,10,0,7,5,0,9,2,6] [] [] t138724 = true := by
  decide +kernel
def t138723 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138723_ok : checkTreeNode 11 72 11 [3,1,0,0,7,5,0,9,2,6] [10] [] t138723 = true := by
  decide +kernel
def t138722 : CertTree := (.conflictDup 4 6 7 9)
theorem t138722_ok : checkTreeNode 11 72 11 [3,1,0,0,7,5,9,10,2,6] [] [] t138722 = true := by
  decide +kernel
def t138721 : CertTree := (.branch false t173423 [(2,t173424),(7,t173425)])
theorem t138721_ok : checkTreeNode 11 72 11 [3,1,0,10,7,5,9,0,2,6] [] [] t138721 = true := by
  dsimp only [t138721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173423_ok,t173424_ok,t173425_ok]
  decide +kernel
def t138720 : CertTree := (.conflictDup 0 3 5 7)
theorem t138720_ok : checkTreeNode 11 72 11 [3,1,10,0,7,5,9,0,2,6] [] [] t138720 = true := by
  decide +kernel
def t138719 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t138719_ok : checkTreeNode 11 72 11 [3,1,0,0,7,5,9,0,2,6] [10] [] t138719 = true := by
  decide +kernel
def t138718 : CertTree := (.conflictDup 4 6 7 9)
theorem t138718_ok : checkTreeNode 11 72 11 [3,1,0,9,7,5,0,10,2,6] [] [] t138718 = true := by
  decide +kernel
def t138717 : CertTree := (.branch false t173420 [(2,t173421),(7,t173422)])
theorem t138717_ok : checkTreeNode 11 72 11 [3,1,0,9,7,5,10,0,2,6] [] [] t138717 = true := by
  dsimp only [t138717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173420_ok,t173421_ok,t173422_ok]
  decide +kernel
def t138716 : CertTree := (.advance 1 3 t173419)
theorem t138716_ok : checkTreeNode 11 72 11 [3,1,10,9,7,5,0,0,2,6] [] [] t138716 = true := by
  dsimp only [t138716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173419_ok]
  decide +kernel
def t138715 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138715_ok : checkTreeNode 11 72 11 [3,1,0,9,7,5,0,0,2,6] [10] [] t138715 = true := by
  decide +kernel
def t138714 : CertTree := (.advance 7 9 t173418)
theorem t138714_ok : checkTreeNode 11 72 11 [3,1,0,7,0,5,10,9,2,6] [] [] t138714 = true := by
  dsimp only [t138714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173418_ok]
  decide +kernel
def t138713 : CertTree := (.conflictDup 3 5 7 10)
theorem t138713_ok : checkTreeNode 11 72 11 [3,1,0,7,10,5,0,9,2,6] [] [] t138713 = true := by
  decide +kernel
def t138712 : CertTree := (.conflictDup 2 4 7 10)
theorem t138712_ok : checkTreeNode 11 72 11 [3,1,10,7,0,5,0,9,2,6] [] [] t138712 = true := by
  decide +kernel
def t138711 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138711_ok : checkTreeNode 11 72 11 [3,1,0,7,0,5,0,9,2,6] [10] [] t138711 = true := by
  decide +kernel
def t138710 : CertTree := (.branch false t173415 [(2,t173416),(4,t173417)])
theorem t138710_ok : checkTreeNode 11 72 11 [3,1,0,7,0,5,9,10,2,6] [] [] t138710 = true := by
  dsimp only [t138710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173415_ok,t173416_ok,t173417_ok]
  decide +kernel
def t138709 : CertTree := (.branch false t173412 [(2,t173413),(7,t173414)])
theorem t138709_ok : checkTreeNode 11 72 11 [3,1,0,7,10,5,9,0,2,6] [] [] t138709 = true := by
  dsimp only [t138709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173412_ok,t173413_ok,t173414_ok]
  decide +kernel
def t138708 : CertTree := (.conflictDup 0 3 5 7)
theorem t138708_ok : checkTreeNode 11 72 11 [3,1,10,7,0,5,9,0,2,6] [] [] t138708 = true := by
  decide +kernel
def t138707 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t138707_ok : checkTreeNode 11 72 11 [3,1,0,7,0,5,9,0,2,6] [10] [] t138707 = true := by
  decide +kernel
def t138706 : CertTree := (.branch false t173409 [(2,t173410),(6,t173411)])
theorem t138706_ok : checkTreeNode 11 72 11 [3,1,0,7,9,5,0,10,2,6] [] [] t138706 = true := by
  dsimp only [t138706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173409_ok,t173410_ok,t173411_ok]
  decide +kernel
def t138705 : CertTree := (.branch false t173406 [(2,t173407),(7,t173408)])
theorem t138705_ok : checkTreeNode 11 72 11 [3,1,0,7,9,5,10,0,2,6] [] [] t138705 = true := by
  dsimp only [t138705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173406_ok,t173407_ok,t173408_ok]
  decide +kernel
def t138704 : CertTree := (.conflictDup 0 3 4 6)
theorem t138704_ok : checkTreeNode 11 72 11 [3,1,10,7,9,5,0,0,2,6] [] [] t138704 = true := by
  decide +kernel
def t138703 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138703_ok : checkTreeNode 11 72 11 [3,1,0,7,9,5,0,0,2,6] [10] [] t138703 = true := by
  decide +kernel
def t138702 : CertTree := (.conflictDup 5 7 7 10)
theorem t138702_ok : checkTreeNode 11 72 11 [3,1,0,0,0,5,10,6,2,7] [] [] t138702 = true := by
  decide +kernel
def t138701 : CertTree := (.conflictDup 4 6 7 10)
theorem t138701_ok : checkTreeNode 11 72 11 [3,1,0,0,10,5,0,6,2,7] [] [] t138701 = true := by
  decide +kernel
def t138700 : CertTree := (.branch false t173402 [(2,t173403),(4,t173404),(6,t173405)])
theorem t138700_ok : checkTreeNode 11 72 11 [3,1,0,10,0,5,0,6,2,7] [] [] t138700 = true := by
  dsimp only [t138700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173402_ok,t173403_ok,t173404_ok,t173405_ok]
  decide +kernel
def t138699 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t138699_ok : checkTreeNode 11 72 11 [3,1,10,0,0,5,0,6,2,7] [] [] t138699 = true := by
  decide +kernel
def t138698 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t138698_ok : checkTreeNode 11 72 11 [3,1,0,0,0,5,0,6,2,7] [10] [] t138698 = true := by
  decide +kernel
def t138697 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t138697_ok : checkTreeNode 11 72 11 [3,1,0,0,7,5,10,6,2,9] [] [] t138697 = true := by
  decide +kernel
def t138696 : CertTree := (.conflictDup 3 5 7 10)
theorem t138696_ok : checkTreeNode 11 72 11 [3,1,0,10,7,5,0,6,2,9] [] [] t138696 = true := by
  decide +kernel
def t138695 : CertTree := (.conflictDup 1 3 8 10)
theorem t138695_ok : checkTreeNode 11 72 11 [3,1,10,0,7,5,0,6,2,9] [] [] t138695 = true := by
  decide +kernel
def t138694 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138694_ok : checkTreeNode 11 72 11 [3,1,0,0,7,5,0,6,2,9] [10] [] t138694 = true := by
  decide +kernel
def t138693 : CertTree := (.conflictDup 4 6 8 10)
theorem t138693_ok : checkTreeNode 11 72 11 [3,1,0,9,7,5,0,6,2,10] [] [] t138693 = true := by
  decide +kernel
def t138692 : CertTree := (.conflictDup 3 5 6 8)
theorem t138692_ok : checkTreeNode 11 72 11 [3,1,0,9,7,5,10,6,2,0] [] [] t138692 = true := by
  decide +kernel
def t138691 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c8),(2,p 0x54a524529054839839ca),(2,p 0x2a529229481e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t138691_ok : checkTreeNode 11 72 11 [3,1,10,9,7,5,0,6,2,0] [] [] t138691 = true := by
  decide +kernel
def t138690 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t138690_ok : checkTreeNode 11 72 11 [3,1,0,9,7,5,0,6,2,0] [10] [] t138690 = true := by
  decide +kernel
def t138689 : CertTree := (.dual 16 [(1,p 0x1e314824418820c2),(2,p 0x1a314824418818c2)] [])
theorem t138689_ok : checkTreeNode 11 72 11 [3,1,0,7,0,5,10,6,2,9] [] [] t138689 = true := by
  decide +kernel
def t138688 : CertTree := (.conflictDup 3 5 7 10)
theorem t138688_ok : checkTreeNode 11 72 11 [3,1,0,7,10,5,0,6,2,9] [] [] t138688 = true := by
  decide +kernel
def t138687 : CertTree := (.conflictDup 1 3 8 10)
theorem t138687_ok : checkTreeNode 11 72 11 [3,1,10,7,0,5,0,6,2,9] [] [] t138687 = true := by
  decide +kernel
def t138686 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138686_ok : checkTreeNode 11 72 11 [3,1,0,7,0,5,0,6,2,9] [10] [] t138686 = true := by
  decide +kernel
def t138685 : CertTree := (.branch false t173399 [(2,t173400),(6,t173401)])
theorem t138685_ok : checkTreeNode 11 72 11 [3,1,0,7,9,5,0,6,2,10] [] [] t138685 = true := by
  dsimp only [t138685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173399_ok,t173400_ok,t173401_ok]
  decide +kernel
def t138684 : CertTree := (.conflictDup 3 5 6 8)
theorem t138684_ok : checkTreeNode 11 72 11 [3,1,0,7,9,5,10,6,2,0] [] [] t138684 = true := by
  decide +kernel
def t138683 : CertTree := (.conflictDup 0 3 4 6)
theorem t138683_ok : checkTreeNode 11 72 11 [3,1,10,7,9,5,0,6,2,0] [] [] t138683 = true := by
  decide +kernel
def t138682 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t138682_ok : checkTreeNode 11 72 11 [3,1,0,7,9,5,0,6,2,0] [10] [] t138682 = true := by
  decide +kernel
def t99942 : CertTree := (.advance 7 9 t138754)
theorem t99942_ok : checkTreeNode 11 72 10 [3,1,0,6,0,0,5,8,2,7] [] [] t99942 = true := by
  dsimp only [t99942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138754_ok]
  decide +kernel
def t99941 : CertTree := (.branch false t138750 [(2,t138751),(4,t138752),(7,t138753)])
theorem t99941_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,5,0,2,7] [] [] t99941 = true := by
  dsimp only [t99941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138750_ok,t138751_ok,t138752_ok,t138753_ok]
  decide +kernel
def t99940 : CertTree := (.branch false t138746 [(2,t138747),(5,t138748),(7,t138749)])
theorem t99940_ok : checkTreeNode 11 72 10 [3,1,0,6,8,0,5,0,2,7] [] [] t99940 = true := by
  dsimp only [t99940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138746_ok,t138747_ok,t138748_ok,t138749_ok]
  decide +kernel
def t99939 : CertTree := (.dual 9 [(1,p 0x1e314824418820c2),(1,p 0x314a1c318818c2),(2,p 0x294a)] [])
theorem t99939_ok : checkTreeNode 11 72 10 [3,1,0,6,0,7,5,9,2,8] [] [] t99939 = true := by
  decide +kernel
def t99938 : CertTree := (.advance 8 10 t138745)
theorem t99938_ok : checkTreeNode 11 72 10 [3,1,0,6,9,7,5,0,2,8] [] [] t99938 = true := by
  dsimp only [t99938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138745_ok]
  decide +kernel
def t99937 : CertTree := (.conflictDup 1 3 8 10)
theorem t99937_ok : checkTreeNode 11 72 10 [3,1,9,6,0,7,5,0,2,8] [] [] t99937 = true := by
  decide +kernel
def t99936 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t99936_ok : checkTreeNode 11 72 10 [3,1,0,6,0,7,5,0,2,8] [9] [] t99936 = true := by
  decide +kernel
def t99935 : CertTree := (.branch false t138742 [(2,t138743),(7,t138744)])
theorem t99935_ok : checkTreeNode 11 72 10 [3,1,0,6,8,7,5,0,2,9] [] [] t99935 = true := by
  dsimp only [t99935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138742_ok,t138743_ok,t138744_ok]
  decide +kernel
def t99934 : CertTree := (.conflictDup 3 5 6 8)
theorem t99934_ok : checkTreeNode 11 72 10 [3,1,0,6,8,7,5,9,2,0] [] [] t99934 = true := by
  decide +kernel
def t99933 : CertTree := (.conflictDup 2 4 4 6)
theorem t99933_ok : checkTreeNode 11 72 10 [3,1,9,6,8,7,5,0,2,0] [] [] t99933 = true := by
  decide +kernel
def t99932 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t99932_ok : checkTreeNode 11 72 10 [3,1,0,6,8,7,5,0,2,0] [9] [] t99932 = true := by
  decide +kernel
def t99931 : CertTree := (.advance 8 10 t138741)
theorem t99931_ok : checkTreeNode 11 72 10 [3,1,0,6,7,0,5,9,2,8] [] [] t99931 = true := by
  dsimp only [t99931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138741_ok]
  decide +kernel
def t99930 : CertTree := (.advance 8 10 t138740)
theorem t99930_ok : checkTreeNode 11 72 10 [3,1,0,6,7,9,5,0,2,8] [] [] t99930 = true := by
  dsimp only [t99930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138740_ok]
  decide +kernel
def t99929 : CertTree := (.conflictDup 1 3 8 10)
theorem t99929_ok : checkTreeNode 11 72 10 [3,1,9,6,7,0,5,0,2,8] [] [] t99929 = true := by
  decide +kernel
def t99928 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t99928_ok : checkTreeNode 11 72 10 [3,1,0,6,7,0,5,0,2,8] [9] [] t99928 = true := by
  decide +kernel
def t99927 : CertTree := (.branch false t138735 [(2,t138736),(3,t138737),(4,t138738),(6,t138739)])
theorem t99927_ok : checkTreeNode 11 72 10 [3,1,0,0,0,5,0,7,2,6] [] [] t99927 = true := by
  dsimp only [t99927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138735_ok,t138736_ok,t138737_ok,t138738_ok,t138739_ok]
  decide +kernel
def t99926 : CertTree := (.dual 9 [(1,p 0x3cd24418820c2),(1,p 0x3491c318818c2),(2,p 0x162108)] [])
theorem t99926_ok : checkTreeNode 11 72 10 [3,1,0,0,0,5,7,9,2,6] [] [] t99926 = true := by
  decide +kernel
def t99925 : CertTree := (.branch false t138731 [(2,t138732),(3,t138733),(7,t138734)])
theorem t99925_ok : checkTreeNode 11 72 10 [3,1,0,0,9,5,7,0,2,6] [] [] t99925 = true := by
  dsimp only [t99925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138731_ok,t138732_ok,t138733_ok,t138734_ok]
  decide +kernel
def t99924 : CertTree := (.branch false t138727 [(2,t138728),(4,t138729),(7,t138730)])
theorem t99924_ok : checkTreeNode 11 72 10 [3,1,0,9,0,5,7,0,2,6] [] [] t99924 = true := by
  dsimp only [t99924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138727_ok,t138728_ok,t138729_ok,t138730_ok]
  decide +kernel
def t99923 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t99923_ok : checkTreeNode 11 72 10 [3,1,9,0,0,5,7,0,2,6] [] [] t99923 = true := by
  decide +kernel
def t99922 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t99922_ok : checkTreeNode 11 72 10 [3,1,0,0,0,5,7,0,2,6] [9] [] t99922 = true := by
  decide +kernel
def t99921 : CertTree := (.branch false t138723 [(2,t138724),(3,t138725),(6,t138726)])
theorem t99921_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,0,9,2,6] [] [] t99921 = true := by
  dsimp only [t99921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138723_ok,t138724_ok,t138725_ok,t138726_ok]
  decide +kernel
def t99920 : CertTree := (.branch false t138719 [(2,t138720),(3,t138721),(7,t138722)])
theorem t99920_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,9,0,2,6] [] [] t99920 = true := by
  dsimp only [t99920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138719_ok,t138720_ok,t138721_ok,t138722_ok]
  decide +kernel
def t99919 : CertTree := (.branch false t138715 [(2,t138716),(6,t138717),(7,t138718)])
theorem t99919_ok : checkTreeNode 11 72 10 [3,1,0,9,7,5,0,0,2,6] [] [] t99919 = true := by
  dsimp only [t99919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138715_ok,t138716_ok,t138717_ok,t138718_ok]
  decide +kernel
def t99918 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t99918_ok : checkTreeNode 11 72 10 [3,1,9,0,7,5,0,0,2,6] [] [] t99918 = true := by
  decide +kernel
def t99917 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t99917_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,0,0,2,6] [9] [] t99917 = true := by
  decide +kernel
def t99916 : CertTree := (.branch false t138711 [(2,t138712),(4,t138713),(6,t138714)])
theorem t99916_ok : checkTreeNode 11 72 10 [3,1,0,7,0,5,0,9,2,6] [] [] t99916 = true := by
  dsimp only [t99916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138711_ok,t138712_ok,t138713_ok,t138714_ok]
  decide +kernel
def t99915 : CertTree := (.branch false t138707 [(2,t138708),(4,t138709),(7,t138710)])
theorem t99915_ok : checkTreeNode 11 72 10 [3,1,0,7,0,5,9,0,2,6] [] [] t99915 = true := by
  dsimp only [t99915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138707_ok,t138708_ok,t138709_ok,t138710_ok]
  decide +kernel
def t99914 : CertTree := (.branch false t138703 [(2,t138704),(6,t138705),(7,t138706)])
theorem t99914_ok : checkTreeNode 11 72 10 [3,1,0,7,9,5,0,0,2,6] [] [] t99914 = true := by
  dsimp only [t99914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138703_ok,t138704_ok,t138705_ok,t138706_ok]
  decide +kernel
def t99913 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t99913_ok : checkTreeNode 11 72 10 [3,1,9,7,0,5,0,0,2,6] [] [] t99913 = true := by
  decide +kernel
def t99912 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99912_ok : checkTreeNode 11 72 10 [3,1,0,7,0,5,0,0,2,6] [9] [] t99912 = true := by
  decide +kernel
def t99911 : CertTree := (.branch false t138698 [(2,t138699),(3,t138700),(4,t138701),(6,t138702)])
theorem t99911_ok : checkTreeNode 11 72 10 [3,1,0,0,0,5,0,6,2,7] [] [] t99911 = true := by
  dsimp only [t99911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138698_ok,t138699_ok,t138700_ok,t138701_ok,t138702_ok]
  decide +kernel
def t99910 : CertTree := (.branch false t138694 [(2,t138695),(3,t138696),(6,t138697)])
theorem t99910_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,0,6,2,9] [] [] t99910 = true := by
  dsimp only [t99910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138694_ok,t138695_ok,t138696_ok,t138697_ok]
  decide +kernel
def t99909 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t99909_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,9,6,2,0] [] [] t99909 = true := by
  decide +kernel
def t99908 : CertTree := (.branch false t138690 [(2,t138691),(6,t138692),(9,t138693)])
theorem t99908_ok : checkTreeNode 11 72 10 [3,1,0,9,7,5,0,6,2,0] [] [] t99908 = true := by
  dsimp only [t99908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138690_ok,t138691_ok,t138692_ok,t138693_ok]
  decide +kernel
def t99907 : CertTree := (.dual 5000 [(294,p 0xa94a48a520a94730839478c41852082902),(1765,p 0xa94a48739c2108)] [])
theorem t99907_ok : checkTreeNode 11 72 10 [3,1,9,0,7,5,0,6,2,0] [] [] t99907 = true := by
  decide +kernel
def t99906 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t99906_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,0,6,2,0] [9] [] t99906 = true := by
  decide +kernel
def t99905 : CertTree := (.branch false t138686 [(2,t138687),(4,t138688),(6,t138689)])
theorem t99905_ok : checkTreeNode 11 72 10 [3,1,0,7,0,5,0,6,2,9] [] [] t99905 = true := by
  dsimp only [t99905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138686_ok,t138687_ok,t138688_ok,t138689_ok]
  decide +kernel
def t99904 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t99904_ok : checkTreeNode 11 72 10 [3,1,0,7,0,5,9,6,2,0] [] [] t99904 = true := by
  decide +kernel
def t99903 : CertTree := (.branch false t138682 [(2,t138683),(6,t138684),(9,t138685)])
theorem t99903_ok : checkTreeNode 11 72 10 [3,1,0,7,9,5,0,6,2,0] [] [] t99903 = true := by
  dsimp only [t99903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138682_ok,t138683_ok,t138684_ok,t138685_ok]
  decide +kernel
def t99902 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t99902_ok : checkTreeNode 11 72 10 [3,1,9,7,0,5,0,6,2,0] [] [] t99902 = true := by
  decide +kernel
def t99901 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t99901_ok : checkTreeNode 11 72 10 [3,1,0,7,0,5,0,6,2,0] [9] [] t99901 = true := by
  decide +kernel
def t61659 : CertTree := (.advance 8 10 t99942)
theorem t61659_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,5,8,2,7] [] [] t61659 = true := by
  dsimp only [t61659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99942_ok]
  decide +kernel
def t61658 : CertTree := (.advance 8 10 t99941)
theorem t61658_ok : checkTreeNode 11 72 9 [3,1,0,6,0,8,5,0,2,7] [] [] t61658 = true := by
  dsimp only [t61658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99941_ok]
  decide +kernel
def t61657 : CertTree := (.advance 8 10 t99940)
theorem t61657_ok : checkTreeNode 11 72 9 [3,1,0,6,8,0,5,0,2,7] [] [] t61657 = true := by
  dsimp only [t61657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99940_ok]
  decide +kernel
def t61656 : CertTree := (.conflictDup 1 3 8 10)
theorem t61656_ok : checkTreeNode 11 72 9 [3,1,8,6,0,0,5,0,2,7] [] [] t61656 = true := by
  decide +kernel
def t61655 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t61655_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,5,0,2,7] [8] [] t61655 = true := by
  decide +kernel
def t61654 : CertTree := (.branch false t99936 [(2,t99937),(4,t99938),(7,t99939)])
theorem t61654_ok : checkTreeNode 11 72 9 [3,1,0,6,0,7,5,0,2,8] [] [] t61654 = true := by
  dsimp only [t61654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99936_ok,t99937_ok,t99938_ok,t99939_ok]
  decide +kernel
def t61653 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t61653_ok : checkTreeNode 11 72 9 [3,1,0,6,0,7,5,8,2,0] [] [] t61653 = true := by
  decide +kernel
def t61652 : CertTree := (.branch false t99932 [(2,t99933),(7,t99934),(9,t99935)])
theorem t61652_ok : checkTreeNode 11 72 9 [3,1,0,6,8,7,5,0,2,0] [] [] t61652 = true := by
  dsimp only [t61652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99932_ok,t99933_ok,t99934_ok,t99935_ok]
  decide +kernel
def t61651 : CertTree := (.conflictDup 0 3 5 7)
theorem t61651_ok : checkTreeNode 11 72 9 [3,1,8,6,0,7,5,0,2,0] [] [] t61651 = true := by
  decide +kernel
def t61650 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t61650_ok : checkTreeNode 11 72 9 [3,1,0,6,0,7,5,0,2,0] [8] [] t61650 = true := by
  decide +kernel
def t61649 : CertTree := (.branch false t99928 [(2,t99929),(5,t99930),(7,t99931)])
theorem t61649_ok : checkTreeNode 11 72 9 [3,1,0,6,7,0,5,0,2,8] [] [] t61649 = true := by
  dsimp only [t61649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99928_ok,t99929_ok,t99930_ok,t99931_ok]
  decide +kernel
def t61648 : CertTree := (.conflictDup 3 5 6 8)
theorem t61648_ok : checkTreeNode 11 72 9 [3,1,0,6,7,0,5,8,2,0] [] [] t61648 = true := by
  decide +kernel
def t61647 : CertTree := (.conflictDup 3 5 5 7)
theorem t61647_ok : checkTreeNode 11 72 9 [3,1,0,6,7,8,5,0,2,0] [] [] t61647 = true := by
  decide +kernel
def t61646 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t61646_ok : checkTreeNode 11 72 9 [3,1,8,6,7,0,5,0,2,0] [] [] t61646 = true := by
  decide +kernel
def t61645 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t61645_ok : checkTreeNode 11 72 9 [3,1,0,6,7,0,5,0,2,0] [8] [] t61645 = true := by
  decide +kernel
def t61644 : CertTree := (.advance 7 9 t99927)
theorem t61644_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,0,7,2,6] [] [] t61644 = true := by
  dsimp only [t61644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99927_ok]
  decide +kernel
def t61643 : CertTree := (.branch false t99922 [(2,t99923),(3,t99924),(4,t99925),(7,t99926)])
theorem t61643_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,7,0,2,6] [] [] t61643 = true := by
  dsimp only [t61643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99922_ok,t99923_ok,t99924_ok,t99925_ok,t99926_ok]
  decide +kernel
def t61642 : CertTree := (.branch false t99917 [(2,t99918),(3,t99919),(6,t99920),(7,t99921)])
theorem t61642_ok : checkTreeNode 11 72 9 [3,1,0,0,7,5,0,0,2,6] [] [] t61642 = true := by
  dsimp only [t61642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99917_ok,t99918_ok,t99919_ok,t99920_ok,t99921_ok]
  decide +kernel
def t61641 : CertTree := (.branch false t99912 [(2,t99913),(4,t99914),(6,t99915),(7,t99916)])
theorem t61641_ok : checkTreeNode 11 72 9 [3,1,0,7,0,5,0,0,2,6] [] [] t61641 = true := by
  dsimp only [t61641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99912_ok,t99913_ok,t99914_ok,t99915_ok,t99916_ok]
  decide +kernel
def t61640 : CertTree := (.advance 8 10 t99911)
theorem t61640_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,0,6,2,7] [] [] t61640 = true := by
  dsimp only [t61640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99911_ok]
  decide +kernel
def t61639 : CertTree := (.branch false t99906 [(2,t99907),(3,t99908),(6,t99909),(9,t99910)])
theorem t61639_ok : checkTreeNode 11 72 9 [3,1,0,0,7,5,0,6,2,0] [] [] t61639 = true := by
  dsimp only [t61639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99906_ok,t99907_ok,t99908_ok,t99909_ok,t99910_ok]
  decide +kernel
def t61638 : CertTree := (.branch false t99901 [(2,t99902),(4,t99903),(6,t99904),(9,t99905)])
theorem t61638_ok : checkTreeNode 11 72 9 [3,1,0,7,0,5,0,6,2,0] [] [] t61638 = true := by
  dsimp only [t61638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99901_ok,t99902_ok,t99903_ok,t99904_ok,t99905_ok]
  decide +kernel
def t31445 : CertTree := (.branch false t61655 [(2,t61656),(4,t61657),(5,t61658),(7,t61659)])
theorem t31445_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,5,0,2,7] [] [] t31445 = true := by
  dsimp only [t31445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61655_ok,t61656_ok,t61657_ok,t61658_ok,t61659_ok]
  decide +kernel
def t31444 : CertTree := (.dual 10002 [(1000,p 0x15294914a40a51c99e314824418820c2),(667,p 0x15294914a40a51c89a294824418820c2),(333,p 0x1529491a294a),(2667,p 0xa528294a)] [])
theorem t31444_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,5,7,2,0] [] [] t31444 = true := by
  decide +kernel
def t31443 : CertTree := (.branch false t61650 [(2,t61651),(4,t61652),(7,t61653),(9,t61654)])
theorem t31443_ok : checkTreeNode 11 72 8 [3,1,0,6,0,7,5,0,2,0] [] [] t31443 = true := by
  dsimp only [t31443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61650_ok,t61651_ok,t61652_ok,t61653_ok,t61654_ok]
  decide +kernel
def t31442 : CertTree := (.branch false t61645 [(2,t61646),(5,t61647),(7,t61648),(9,t61649)])
theorem t31442_ok : checkTreeNode 11 72 8 [3,1,0,6,7,0,5,0,2,0] [] [] t31442 = true := by
  dsimp only [t31442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61645_ok,t61646_ok,t61647_ok,t61648_ok,t61649_ok]
  decide +kernel
def t31441 : CertTree := (.dual 10000 [(385,p 0x1529492a520e4cf1ca40e51852882942),(1153,p 0x54a524a9283913462902946),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t31441_ok : checkTreeNode 11 72 8 [3,1,7,6,0,0,5,0,2,0] [] [] t31441 = true := by
  decide +kernel
def t31440 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t31440_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,5,0,2,0] [7] [] t31440 = true := by
  decide +kernel
def t31439 : CertTree := (.advance 8 10 t61644)
theorem t31439_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,0,7,2,6] [] [] t31439 = true := by
  dsimp only [t31439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61644_ok]
  decide +kernel
def t31438 : CertTree := (.advance 8 10 t61643)
theorem t31438_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,7,0,2,6] [] [] t31438 = true := by
  dsimp only [t31438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61643_ok]
  decide +kernel
def t31437 : CertTree := (.advance 8 10 t61642)
theorem t31437_ok : checkTreeNode 11 72 8 [3,1,0,0,7,5,0,0,2,6] [] [] t31437 = true := by
  dsimp only [t31437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61642_ok]
  decide +kernel
def t31436 : CertTree := (.advance 8 10 t61641)
theorem t31436_ok : checkTreeNode 11 72 8 [3,1,0,7,0,5,0,0,2,6] [] [] t31436 = true := by
  dsimp only [t31436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61641_ok]
  decide +kernel
def t31435 : CertTree := (.conflictDup 1 3 8 10)
theorem t31435_ok : checkTreeNode 11 72 8 [3,1,7,0,0,5,0,0,2,6] [] [] t31435 = true := by
  decide +kernel
def t31434 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t31434_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,0,0,2,6] [7] [] t31434 = true := by
  decide +kernel
def t31433 : CertTree := (.advance 7 9 t61640)
theorem t31433_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,0,6,2,7] [] [] t31433 = true := by
  dsimp only [t31433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61640_ok]
  decide +kernel
def t31432 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t31432_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,7,6,2,0] [] [] t31432 = true := by
  decide +kernel
def t31431 : CertTree := (.advance 7 9 t61639)
theorem t31431_ok : checkTreeNode 11 72 8 [3,1,0,0,7,5,0,6,2,0] [] [] t31431 = true := by
  dsimp only [t31431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61639_ok]
  decide +kernel
def t31430 : CertTree := (.advance 7 9 t61638)
theorem t31430_ok : checkTreeNode 11 72 8 [3,1,0,7,0,5,0,6,2,0] [] [] t31430 = true := by
  dsimp only [t31430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61638_ok]
  decide +kernel
def t31429 : CertTree := (.conflictDup 1 3 7 9)
theorem t31429_ok : checkTreeNode 11 72 8 [3,1,7,0,0,5,0,6,2,0] [] [] t31429 = true := by
  decide +kernel
def t31428 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t31428_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,0,6,2,0] [7] [] t31428 = true := by
  decide +kernel
def t13202 : CertTree := (.branch false t31440 [(2,t31441),(4,t31442),(5,t31443),(7,t31444),(9,t31445)])
theorem t13202_ok : checkTreeNode 11 72 7 [3,1,0,6,0,0,5,0,2,0] [] [] t13202 = true := by
  dsimp only [t13202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31440_ok,t31441_ok,t31442_ok,t31443_ok,t31444_ok,t31445_ok]
  decide +kernel
def t13201 : CertTree := (.dual 5 [(1,p 0x2a529254941c79a58841842082102),(2,p 0x294a1a294a)] [])
theorem t13201_ok : checkTreeNode 11 72 7 [3,1,6,0,0,0,5,0,2,0] [] [] t13201 = true := by
  decide +kernel
def t13200 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f34518828c2),(2,p 0x54a524a9483913cd2c418820c2),(2,p 0x15294914840f34b1c318818c2),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t13200_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,5,0,2,0] [6] [] t13200 = true := by
  decide +kernel
def t13199 : CertTree := (.branch false t31434 [(2,t31435),(3,t31436),(4,t31437),(6,t31438),(7,t31439)])
theorem t13199_ok : checkTreeNode 11 72 7 [3,1,0,0,0,5,0,0,2,6] [] [] t13199 = true := by
  dsimp only [t13199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31434_ok,t31435_ok,t31436_ok,t31437_ok,t31438_ok,t31439_ok]
  decide +kernel
def t13198 : CertTree := (.branch false t31428 [(2,t31429),(3,t31430),(4,t31431),(6,t31432),(9,t31433)])
theorem t13198_ok : checkTreeNode 11 72 7 [3,1,0,0,0,5,0,6,2,0] [] [] t13198 = true := by
  dsimp only [t13198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31428_ok,t31429_ok,t31430_ok,t31431_ok,t31432_ok,t31433_ok]
  decide +kernel
end Pure11L72
