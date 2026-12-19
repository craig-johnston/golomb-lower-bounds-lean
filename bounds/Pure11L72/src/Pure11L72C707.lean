import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226585 : CertTree := (.conflictDup 1 3 7 10)
theorem t226585_ok : checkTreeNode 11 72 16 [1,4,15,6,8,3,13,10,2,7] [] [] t226585 = true := by
  decide +kernel
def t226584 : CertTree := (.dual 10 [(1,p 0x34518828c2)] [])
theorem t226584_ok : checkTreeNode 11 72 16 [1,4,0,6,8,3,13,10,2,7] [15] [] t226584 = true := by
  decide +kernel
def t226569 : CertTree := (.conflictDup 3 5 7 9)
theorem t226569_ok : checkTreeNode 11 72 16 [1,4,7,14,3,10,9,15,2,6] [] [] t226569 = true := by
  decide +kernel
def t226568 : CertTree := (.dual 1 [] [])
theorem t226568_ok : checkTreeNode 11 72 16 [1,4,7,14,3,10,9,0,2,6] [15] [] t226568 = true := by
  decide +kernel
def t222062 : CertTree := (.branch false t226584 [(2,t226585)])
theorem t222062_ok : checkTreeNode 11 72 15 [1,4,0,6,8,3,13,10,2,7] [] [] t222062 = true := by
  dsimp only [t222062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226584_ok,t226585_ok]
  decide +kernel
def t222018 : CertTree := (.conflictDup 2 4 6 10)
theorem t222018_ok : checkTreeNode 11 72 15 [1,4,12,14,3,10,11,7,2,6] [] [] t222018 = true := by
  decide +kernel
def t222017 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t222017_ok : checkTreeNode 11 72 15 [1,4,12,0,3,10,11,7,2,6] [14] [] t222017 = true := by
  decide +kernel
def t222016 : CertTree := (.conflictDup 2 4 6 10)
theorem t222016_ok : checkTreeNode 11 72 15 [1,4,14,10,3,12,7,9,2,6] [] [] t222016 = true := by
  decide +kernel
def t222015 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222015_ok : checkTreeNode 11 72 15 [1,4,0,10,3,12,7,9,2,6] [14] [] t222015 = true := by
  decide +kernel
def t222014 : CertTree := (.conflictDup 2 4 7 10)
theorem t222014_ok : checkTreeNode 11 72 15 [1,4,14,7,3,9,11,13,2,6] [] [] t222014 = true := by
  decide +kernel
def t222013 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t222013_ok : checkTreeNode 11 72 15 [1,4,0,7,3,9,11,13,2,6] [14] [] t222013 = true := by
  decide +kernel
def t222012 : CertTree := (.conflictDup 4 7 7 10)
theorem t222012_ok : checkTreeNode 11 72 15 [1,4,7,0,3,10,9,14,2,6] [] [] t222012 = true := by
  decide +kernel
def t222011 : CertTree := (.branch false t226568 [(7,t226569)])
theorem t222011_ok : checkTreeNode 11 72 15 [1,4,7,14,3,10,9,0,2,6] [] [] t222011 = true := by
  dsimp only [t222011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226568_ok,t226569_ok]
  decide +kernel
def t222010 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t222010_ok : checkTreeNode 11 72 15 [1,4,7,0,3,10,9,0,2,6] [14] [] t222010 = true := by
  decide +kernel
def t211469 : CertTree := (.conflictDup 3 5 7 10)
theorem t211469_ok : checkTreeNode 11 72 14 [1,4,0,6,13,3,8,10,2,7] [] [] t211469 = true := by
  decide +kernel
def t211468 : CertTree := (.conflictDup 2 4 7 10)
theorem t211468_ok : checkTreeNode 11 72 14 [1,4,13,6,0,3,8,10,2,7] [] [] t211468 = true := by
  decide +kernel
def t211467 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t211467_ok : checkTreeNode 11 72 14 [1,4,0,6,0,3,8,10,2,7] [13] [] t211467 = true := by
  decide +kernel
def t211466 : CertTree := (.advance 3 5 t222062)
theorem t211466_ok : checkTreeNode 11 72 14 [1,4,0,6,8,3,13,10,2,7] [] [] t211466 = true := by
  dsimp only [t211466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222062_ok]
  decide +kernel
def t211465 : CertTree := (.conflictDup 2 4 7 10)
theorem t211465_ok : checkTreeNode 11 72 14 [1,4,13,6,8,3,0,10,2,7] [] [] t211465 = true := by
  decide +kernel
def t211464 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t211464_ok : checkTreeNode 11 72 14 [1,4,0,6,8,3,0,10,2,7] [13] [] t211464 = true := by
  decide +kernel
def t211463 : CertTree := (.dual 9996 [(833,p 0x34618830c2)] [])
theorem t211463_ok : checkTreeNode 11 72 14 [1,4,0,6,8,3,13,7,2,10] [] [] t211463 = true := by
  decide +kernel
def t211462 : CertTree := (.conflictDup 2 4 7 10)
theorem t211462_ok : checkTreeNode 11 72 14 [1,4,13,6,8,3,0,7,2,10] [] [] t211462 = true := by
  decide +kernel
def t211461 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t211461_ok : checkTreeNode 11 72 14 [1,4,0,6,8,3,0,7,2,10] [13] [] t211461 = true := by
  decide +kernel
def t211383 : CertTree := (.branch false t222017 [(3,t222018)])
theorem t211383_ok : checkTreeNode 11 72 14 [1,4,12,0,3,10,11,7,2,6] [] [] t211383 = true := by
  dsimp only [t211383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222017_ok,t222018_ok]
  decide +kernel
def t211382 : CertTree := (.branch false t222015 [(2,t222016)])
theorem t211382_ok : checkTreeNode 11 72 14 [1,4,0,10,3,12,7,9,2,6] [] [] t211382 = true := by
  dsimp only [t211382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222015_ok,t222016_ok]
  decide +kernel
def t211381 : CertTree := (.conflictDup 3 6 6 9)
theorem t211381_ok : checkTreeNode 11 72 14 [1,4,0,13,3,7,12,9,2,6] [] [] t211381 = true := by
  decide +kernel
def t211380 : CertTree := (.conflictDup 1 3 7 10)
theorem t211380_ok : checkTreeNode 11 72 14 [1,4,13,0,3,7,12,9,2,6] [] [] t211380 = true := by
  decide +kernel
def t211379 : CertTree := (.dual 1 [] [])
theorem t211379_ok : checkTreeNode 11 72 14 [1,4,0,0,3,7,12,9,2,6] [13] [] t211379 = true := by
  decide +kernel
def t211378 : CertTree := (.conflictDup 3 6 6 8)
theorem t211378_ok : checkTreeNode 11 72 14 [1,4,0,12,3,7,13,9,2,6] [] [] t211378 = true := by
  decide +kernel
def t211377 : CertTree := (.conflictDup 1 3 7 10)
theorem t211377_ok : checkTreeNode 11 72 14 [1,4,13,12,3,7,0,9,2,6] [] [] t211377 = true := by
  decide +kernel
def t211376 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t211376_ok : checkTreeNode 11 72 14 [1,4,0,12,3,7,0,9,2,6] [13] [] t211376 = true := by
  decide +kernel
def t211375 : CertTree := (.conflictDup 4 7 7 10)
theorem t211375_ok : checkTreeNode 11 72 14 [1,4,0,9,3,7,11,13,2,6] [] [] t211375 = true := by
  decide +kernel
def t211374 : CertTree := (.conflictDup 0 3 5 7)
theorem t211374_ok : checkTreeNode 11 72 14 [1,4,13,9,3,7,11,0,2,6] [] [] t211374 = true := by
  decide +kernel
def t211373 : CertTree := (.dual 2 [(1,p 0x942018c6)] [])
theorem t211373_ok : checkTreeNode 11 72 14 [1,4,0,9,3,7,11,0,2,6] [13] [] t211373 = true := by
  decide +kernel
def t211372 : CertTree := (.conflictDup 1 3 7 9)
theorem t211372_ok : checkTreeNode 11 72 14 [1,4,11,9,3,7,0,13,2,6] [] [] t211372 = true := by
  decide +kernel
def t211371 : CertTree := (.conflictDup 2 4 5 7)
theorem t211371_ok : checkTreeNode 11 72 14 [1,4,11,9,3,7,13,0,2,6] [] [] t211371 = true := by
  decide +kernel
def t211370 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t211370_ok : checkTreeNode 11 72 14 [1,4,11,9,3,7,0,0,2,6] [13] [] t211370 = true := by
  decide +kernel
def t211369 : CertTree := (.conflictDup 3 6 6 9)
theorem t211369_ok : checkTreeNode 11 72 14 [1,4,0,7,3,13,12,9,2,6] [] [] t211369 = true := by
  decide +kernel
def t211368 : CertTree := (.conflictDup 1 3 7 10)
theorem t211368_ok : checkTreeNode 11 72 14 [1,4,13,7,3,0,12,9,2,6] [] [] t211368 = true := by
  decide +kernel
def t211367 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t211367_ok : checkTreeNode 11 72 14 [1,4,0,7,3,0,12,9,2,6] [13] [] t211367 = true := by
  decide +kernel
def t211366 : CertTree := (.conflictDup 3 6 6 8)
theorem t211366_ok : checkTreeNode 11 72 14 [1,4,0,7,3,12,13,9,2,6] [] [] t211366 = true := by
  decide +kernel
def t211365 : CertTree := (.conflictDup 1 3 7 10)
theorem t211365_ok : checkTreeNode 11 72 14 [1,4,13,7,3,12,0,9,2,6] [] [] t211365 = true := by
  decide +kernel
def t211364 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t211364_ok : checkTreeNode 11 72 14 [1,4,0,7,3,12,0,9,2,6] [13] [] t211364 = true := by
  decide +kernel
def t211363 : CertTree := (.branch false t222013 [(2,t222014)])
theorem t211363_ok : checkTreeNode 11 72 14 [1,4,0,7,3,9,11,13,2,6] [] [] t211363 = true := by
  dsimp only [t211363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222013_ok,t222014_ok]
  decide +kernel
def t211362 : CertTree := (.conflictDup 2 4 5 7)
theorem t211362_ok : checkTreeNode 11 72 14 [1,4,13,7,3,9,11,0,2,6] [] [] t211362 = true := by
  decide +kernel
def t211361 : CertTree := (.dual 2 [(1,p 0x942018c6)] [])
theorem t211361_ok : checkTreeNode 11 72 14 [1,4,0,7,3,9,11,0,2,6] [13] [] t211361 = true := by
  decide +kernel
def t211360 : CertTree := (.conflictDup 2 5 7 10)
theorem t211360_ok : checkTreeNode 11 72 14 [1,4,11,7,3,9,0,13,2,6] [] [] t211360 = true := by
  decide +kernel
def t211359 : CertTree := (.conflictDup 1 4 5 7)
theorem t211359_ok : checkTreeNode 11 72 14 [1,4,11,7,3,9,13,0,2,6] [] [] t211359 = true := by
  decide +kernel
def t211358 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t211358_ok : checkTreeNode 11 72 14 [1,4,11,7,3,9,0,0,2,6] [13] [] t211358 = true := by
  decide +kernel
def t211357 : CertTree := (.branch false t222010 [(3,t222011),(7,t222012)])
theorem t211357_ok : checkTreeNode 11 72 14 [1,4,7,0,3,10,9,0,2,6] [] [] t211357 = true := by
  dsimp only [t211357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222010_ok,t222011_ok,t222012_ok]
  decide +kernel
def t190675 : CertTree := (.conflictDup 5 7 7 9)
theorem t190675_ok : checkTreeNode 11 72 13 [1,4,0,7,6,3,11,12,2,8] [] [] t190675 = true := by
  decide +kernel
def t190674 : CertTree := (.conflictDup 1 3 3 6)
theorem t190674_ok : checkTreeNode 11 72 13 [1,4,12,7,6,3,11,0,2,8] [] [] t190674 = true := by
  decide +kernel
def t190673 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190673_ok : checkTreeNode 11 72 13 [1,4,0,7,6,3,11,0,2,8] [12] [] t190673 = true := by
  decide +kernel
def t190672 : CertTree := (.conflictDup 3 6 6 9)
theorem t190672_ok : checkTreeNode 11 72 13 [1,4,0,6,12,3,11,8,2,7] [] [] t190672 = true := by
  decide +kernel
def t190671 : CertTree := (.conflictDup 0 3 7 10)
theorem t190671_ok : checkTreeNode 11 72 13 [1,4,12,6,0,3,11,8,2,7] [] [] t190671 = true := by
  decide +kernel
def t190670 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190670_ok : checkTreeNode 11 72 13 [1,4,0,6,0,3,11,8,2,7] [12] [] t190670 = true := by
  decide +kernel
def t190669 : CertTree := (.branch false t211467 [(2,t211468),(4,t211469)])
theorem t190669_ok : checkTreeNode 11 72 13 [1,4,0,6,0,3,8,10,2,7] [] [] t190669 = true := by
  dsimp only [t190669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211467_ok,t211468_ok,t211469_ok]
  decide +kernel
def t190668 : CertTree := (.conflictDup 4 7 7 10)
theorem t190668_ok : checkTreeNode 11 72 13 [1,4,0,6,10,3,8,12,2,7] [] [] t190668 = true := by
  decide +kernel
def t190667 : CertTree := (.conflictDup 1 3 3 5)
theorem t190667_ok : checkTreeNode 11 72 13 [1,4,12,6,10,3,8,0,2,7] [] [] t190667 = true := by
  decide +kernel
def t190666 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190666_ok : checkTreeNode 11 72 13 [1,4,0,6,10,3,8,0,2,7] [12] [] t190666 = true := by
  decide +kernel
def t190665 : CertTree := (.conflictDup 0 4 7 10)
theorem t190665_ok : checkTreeNode 11 72 13 [1,4,10,6,0,3,8,12,2,7] [] [] t190665 = true := by
  decide +kernel
def t190664 : CertTree := (.conflictDup 0 3 4 6)
theorem t190664_ok : checkTreeNode 11 72 13 [1,4,10,6,12,3,8,0,2,7] [] [] t190664 = true := by
  decide +kernel
def t190663 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t190663_ok : checkTreeNode 11 72 13 [1,4,10,6,0,3,8,0,2,7] [12] [] t190663 = true := by
  decide +kernel
def t190662 : CertTree := (.branch false t211464 [(2,t211465),(6,t211466)])
theorem t190662_ok : checkTreeNode 11 72 13 [1,4,0,6,8,3,0,10,2,7] [] [] t190662 = true := by
  dsimp only [t190662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211464_ok,t211465_ok,t211466_ok]
  decide +kernel
def t190661 : CertTree := (.conflictDup 4 7 7 10)
theorem t190661_ok : checkTreeNode 11 72 13 [1,4,0,6,8,3,10,12,2,7] [] [] t190661 = true := by
  decide +kernel
def t190660 : CertTree := (.conflictDup 0 3 3 6)
theorem t190660_ok : checkTreeNode 11 72 13 [1,4,12,6,8,3,10,0,2,7] [] [] t190660 = true := by
  decide +kernel
def t190659 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190659_ok : checkTreeNode 11 72 13 [1,4,0,6,8,3,10,0,2,7] [12] [] t190659 = true := by
  decide +kernel
def t190658 : CertTree := (.conflictDup 3 5 6 8)
theorem t190658_ok : checkTreeNode 11 72 13 [1,4,0,6,12,3,11,7,2,8] [] [] t190658 = true := by
  decide +kernel
def t190657 : CertTree := (.conflictDup 0 3 7 10)
theorem t190657_ok : checkTreeNode 11 72 13 [1,4,12,6,0,3,11,7,2,8] [] [] t190657 = true := by
  decide +kernel
def t190656 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190656_ok : checkTreeNode 11 72 13 [1,4,0,6,0,3,11,7,2,8] [12] [] t190656 = true := by
  decide +kernel
def t190655 : CertTree := (.branch false t211461 [(2,t211462),(6,t211463)])
theorem t190655_ok : checkTreeNode 11 72 13 [1,4,0,6,8,3,0,7,2,10] [] [] t190655 = true := by
  dsimp only [t190655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211461_ok,t211462_ok,t211463_ok]
  decide +kernel
def t190514 : CertTree := (.conflictDup 3 5 7 10)
theorem t190514_ok : checkTreeNode 11 72 13 [1,4,0,12,3,11,10,7,2,6] [] [] t190514 = true := by
  decide +kernel
def t190513 : CertTree := (.conflictDup 0 3 6 8)
theorem t190513_ok : checkTreeNode 11 72 13 [1,4,12,0,3,11,10,7,2,6] [] [] t190513 = true := by
  decide +kernel
def t190512 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t190512_ok : checkTreeNode 11 72 13 [1,4,0,0,3,11,10,7,2,6] [12] [] t190512 = true := by
  decide +kernel
def t190511 : CertTree := (.conflictDup 4 6 7 10)
theorem t190511_ok : checkTreeNode 11 72 13 [1,4,0,11,3,12,10,7,2,6] [] [] t190511 = true := by
  decide +kernel
def t190510 : CertTree := (.conflictDup 0 3 6 8)
theorem t190510_ok : checkTreeNode 11 72 13 [1,4,12,11,3,0,10,7,2,6] [] [] t190510 = true := by
  decide +kernel
def t190509 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190509_ok : checkTreeNode 11 72 13 [1,4,0,11,3,0,10,7,2,6] [12] [] t190509 = true := by
  decide +kernel
def t190508 : CertTree := (.conflictDup 3 5 7 10)
theorem t190508_ok : checkTreeNode 11 72 13 [1,4,0,12,3,10,11,7,2,6] [] [] t190508 = true := by
  decide +kernel
def t190507 : CertTree := (.advance 4 6 t211383)
theorem t190507_ok : checkTreeNode 11 72 13 [1,4,12,0,3,10,11,7,2,6] [] [] t190507 = true := by
  dsimp only [t190507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211383_ok]
  decide +kernel
def t190506 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t190506_ok : checkTreeNode 11 72 13 [1,4,0,0,3,10,11,7,2,6] [12] [] t190506 = true := by
  decide +kernel
def t190505 : CertTree := (.conflictDup 4 6 7 10)
theorem t190505_ok : checkTreeNode 11 72 13 [1,4,0,10,3,12,11,7,2,6] [] [] t190505 = true := by
  decide +kernel
def t190504 : CertTree := (.conflictDup 1 4 6 10)
theorem t190504_ok : checkTreeNode 11 72 13 [1,4,12,10,3,0,11,7,2,6] [] [] t190504 = true := by
  decide +kernel
def t190503 : CertTree := (.dual 9999 [(769,p 0x3c731431882c518828c2),(3077,p 0x34631418c6)] [])
theorem t190503_ok : checkTreeNode 11 72 13 [1,4,0,10,3,0,11,7,2,6] [12] [] t190503 = true := by
  decide +kernel
def t190502 : CertTree := (.advance 3 5 t211382)
theorem t190502_ok : checkTreeNode 11 72 13 [1,4,0,10,3,12,7,9,2,6] [] [] t190502 = true := by
  dsimp only [t190502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211382_ok]
  decide +kernel
def t190501 : CertTree := (.conflictDup 0 3 7 10)
theorem t190501_ok : checkTreeNode 11 72 13 [1,4,12,10,3,0,7,9,2,6] [] [] t190501 = true := by
  decide +kernel
def t190500 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190500_ok : checkTreeNode 11 72 13 [1,4,0,10,3,0,7,9,2,6] [12] [] t190500 = true := by
  decide +kernel
def t190499 : CertTree := (.conflictDup 0 3 4 6)
theorem t190499_ok : checkTreeNode 11 72 13 [1,4,10,0,3,12,7,9,2,6] [] [] t190499 = true := by
  decide +kernel
def t190498 : CertTree := (.conflictDup 0 3 3 5)
theorem t190498_ok : checkTreeNode 11 72 13 [1,4,10,12,3,0,7,9,2,6] [] [] t190498 = true := by
  decide +kernel
def t190497 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t190497_ok : checkTreeNode 11 72 13 [1,4,10,0,3,0,7,9,2,6] [12] [] t190497 = true := by
  decide +kernel
def t190496 : CertTree := (.branch false t211379 [(2,t211380),(3,t211381)])
theorem t190496_ok : checkTreeNode 11 72 13 [1,4,0,0,3,7,12,9,2,6] [] [] t190496 = true := by
  dsimp only [t190496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211379_ok,t211380_ok,t211381_ok]
  decide +kernel
def t190495 : CertTree := (.branch false t211376 [(2,t211377),(6,t211378)])
theorem t190495_ok : checkTreeNode 11 72 13 [1,4,0,12,3,7,0,9,2,6] [] [] t190495 = true := by
  dsimp only [t190495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211376_ok,t211377_ok,t211378_ok]
  decide +kernel
def t190494 : CertTree := (.conflictDup 0 3 7 10)
theorem t190494_ok : checkTreeNode 11 72 13 [1,4,12,0,3,7,0,9,2,6] [] [] t190494 = true := by
  decide +kernel
def t190493 : CertTree := (.dual 10005 [(556,p 0x1528e614728f34618830c2),(555,p 0xf1ce60e728d1c318818c2),(556,p 0x78e730b1c318818c2)] [])
theorem t190493_ok : checkTreeNode 11 72 13 [1,4,0,0,3,7,0,9,2,6] [12] [] t190493 = true := by
  decide +kernel
def t190492 : CertTree := (.conflictDup 3 5 7 9)
theorem t190492_ok : checkTreeNode 11 72 13 [1,4,0,11,3,7,9,12,2,6] [] [] t190492 = true := by
  decide +kernel
def t190491 : CertTree := (.conflictDup 1 3 5 7)
theorem t190491_ok : checkTreeNode 11 72 13 [1,4,12,11,3,7,9,0,2,6] [] [] t190491 = true := by
  decide +kernel
def t190490 : CertTree := (.dual 5 [(1,p 0x2a420e1c318818c2),(1,p 0x21080e18c4)] [])
theorem t190490_ok : checkTreeNode 11 72 13 [1,4,0,11,3,7,9,0,2,6] [12] [] t190490 = true := by
  decide +kernel
def t190489 : CertTree := (.branch false t211373 [(2,t211374),(7,t211375)])
theorem t190489_ok : checkTreeNode 11 72 13 [1,4,0,9,3,7,11,0,2,6] [] [] t190489 = true := by
  dsimp only [t190489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211373_ok,t211374_ok,t211375_ok]
  decide +kernel
def t190488 : CertTree := (.branch false t211370 [(6,t211371),(7,t211372)])
theorem t190488_ok : checkTreeNode 11 72 13 [1,4,11,9,3,7,0,0,2,6] [] [] t190488 = true := by
  dsimp only [t190488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211370_ok,t211371_ok,t211372_ok]
  decide +kernel
def t190487 : CertTree := (.conflictDup 0 3 7 9)
theorem t190487_ok : checkTreeNode 11 72 13 [1,4,9,0,3,7,11,12,2,6] [] [] t190487 = true := by
  decide +kernel
def t190486 : CertTree := (.conflictDup 2 4 4 7)
theorem t190486_ok : checkTreeNode 11 72 13 [1,4,9,12,3,7,11,0,2,6] [] [] t190486 = true := by
  decide +kernel
def t190485 : CertTree := (.dual 9 [(1,p 0x29081a2906),(2,p 0xa4202908)] [])
theorem t190485_ok : checkTreeNode 11 72 13 [1,4,9,0,3,7,11,0,2,6] [12] [] t190485 = true := by
  decide +kernel
def t190484 : CertTree := (.branch false t211367 [(2,t211368),(5,t211369)])
theorem t190484_ok : checkTreeNode 11 72 13 [1,4,0,7,3,0,12,9,2,6] [] [] t190484 = true := by
  dsimp only [t190484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211367_ok,t211368_ok,t211369_ok]
  decide +kernel
def t190483 : CertTree := (.branch false t211364 [(2,t211365),(6,t211366)])
theorem t190483_ok : checkTreeNode 11 72 13 [1,4,0,7,3,12,0,9,2,6] [] [] t190483 = true := by
  dsimp only [t190483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211364_ok,t211365_ok,t211366_ok]
  decide +kernel
def t190482 : CertTree := (.conflictDup 0 3 7 10)
theorem t190482_ok : checkTreeNode 11 72 13 [1,4,12,7,3,0,0,9,2,6] [] [] t190482 = true := by
  decide +kernel
def t190481 : CertTree := (.dual 8 [(1,p 0x1544731431882c418820c2),(1,p 0xf34631418c6)] [])
theorem t190481_ok : checkTreeNode 11 72 13 [1,4,0,7,3,0,0,9,2,6] [12] [] t190481 = true := by
  decide +kernel
def t190480 : CertTree := (.conflictDup 3 6 6 9)
theorem t190480_ok : checkTreeNode 11 72 13 [1,4,0,7,3,12,9,11,2,6] [] [] t190480 = true := by
  decide +kernel
def t190479 : CertTree := (.conflictDup 2 4 7 10)
theorem t190479_ok : checkTreeNode 11 72 13 [1,4,12,7,3,0,9,11,2,6] [] [] t190479 = true := by
  decide +kernel
def t190478 : CertTree := (.dual 9999 [(769,p 0x3c731431882c518828c2),(3077,p 0x34631418c6)] [])
theorem t190478_ok : checkTreeNode 11 72 13 [1,4,0,7,3,0,9,11,2,6] [12] [] t190478 = true := by
  decide +kernel
def t190477 : CertTree := (.conflictDup 5 7 7 10)
theorem t190477_ok : checkTreeNode 11 72 13 [1,4,0,7,3,11,9,12,2,6] [] [] t190477 = true := by
  decide +kernel
def t190476 : CertTree := (.conflictDup 1 4 4 7)
theorem t190476_ok : checkTreeNode 11 72 13 [1,4,12,7,3,11,9,0,2,6] [] [] t190476 = true := by
  decide +kernel
def t190475 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t190475_ok : checkTreeNode 11 72 13 [1,4,0,7,3,11,9,0,2,6] [12] [] t190475 = true := by
  decide +kernel
def t190474 : CertTree := (.conflictDup 0 4 6 9)
theorem t190474_ok : checkTreeNode 11 72 13 [1,4,11,7,3,0,9,12,2,6] [] [] t190474 = true := by
  decide +kernel
def t190473 : CertTree := (.conflictDup 2 5 5 7)
theorem t190473_ok : checkTreeNode 11 72 13 [1,4,11,7,3,12,9,0,2,6] [] [] t190473 = true := by
  decide +kernel
def t190472 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t190472_ok : checkTreeNode 11 72 13 [1,4,11,7,3,0,9,0,2,6] [12] [] t190472 = true := by
  decide +kernel
def t190471 : CertTree := (.branch false t211361 [(2,t211362),(7,t211363)])
theorem t190471_ok : checkTreeNode 11 72 13 [1,4,0,7,3,9,11,0,2,6] [] [] t190471 = true := by
  dsimp only [t190471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211361_ok,t211362_ok,t211363_ok]
  decide +kernel
def t190470 : CertTree := (.branch false t211358 [(6,t211359),(7,t211360)])
theorem t190470_ok : checkTreeNode 11 72 13 [1,4,11,7,3,9,0,0,2,6] [] [] t190470 = true := by
  dsimp only [t190470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211358_ok,t211359_ok,t211360_ok]
  decide +kernel
def t190469 : CertTree := (.advance 4 6 t211357)
theorem t190469_ok : checkTreeNode 11 72 13 [1,4,7,0,3,10,9,0,2,6] [] [] t190469 = true := by
  dsimp only [t190469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211357_ok]
  decide +kernel
def t160986 : CertTree := (.conflictDup 3 5 7 9)
theorem t160986_ok : checkTreeNode 11 72 12 [1,4,0,7,6,3,0,11,2,8] [] [] t160986 = true := by
  decide +kernel
def t160985 : CertTree := (.branch false t190673 [(2,t190674),(7,t190675)])
theorem t160985_ok : checkTreeNode 11 72 12 [1,4,0,7,6,3,11,0,2,8] [] [] t160985 = true := by
  dsimp only [t160985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190673_ok,t190674_ok,t190675_ok]
  decide +kernel
def t160984 : CertTree := (.conflictDup 0 3 3 6)
theorem t160984_ok : checkTreeNode 11 72 12 [1,4,11,7,6,3,0,0,2,8] [] [] t160984 = true := by
  decide +kernel
def t160983 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t160983_ok : checkTreeNode 11 72 12 [1,4,0,7,6,3,0,0,2,8] [11] [] t160983 = true := by
  decide +kernel
def t160982 : CertTree := (.branch false t190670 [(2,t190671),(4,t190672)])
theorem t160982_ok : checkTreeNode 11 72 12 [1,4,0,6,0,3,11,8,2,7] [] [] t160982 = true := by
  dsimp only [t160982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190670_ok,t190671_ok,t190672_ok]
  decide +kernel
def t160981 : CertTree := (.conflictDup 3 5 7 10)
theorem t160981_ok : checkTreeNode 11 72 12 [1,4,0,6,11,3,0,8,2,7] [] [] t160981 = true := by
  decide +kernel
def t160980 : CertTree := (.conflictDup 2 4 7 10)
theorem t160980_ok : checkTreeNode 11 72 12 [1,4,11,6,0,3,0,8,2,7] [] [] t160980 = true := by
  decide +kernel
def t160979 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t160979_ok : checkTreeNode 11 72 12 [1,4,0,6,0,3,0,8,2,7] [11] [] t160979 = true := by
  decide +kernel
def t160978 : CertTree := (.advance 7 9 t190669)
theorem t160978_ok : checkTreeNode 11 72 12 [1,4,0,6,0,3,8,10,2,7] [] [] t160978 = true := by
  dsimp only [t160978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190669_ok]
  decide +kernel
def t160977 : CertTree := (.branch false t190666 [(2,t190667),(7,t190668)])
theorem t160977_ok : checkTreeNode 11 72 12 [1,4,0,6,10,3,8,0,2,7] [] [] t160977 = true := by
  dsimp only [t160977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190666_ok,t190667_ok,t190668_ok]
  decide +kernel
def t160976 : CertTree := (.branch false t190663 [(4,t190664),(7,t190665)])
theorem t160976_ok : checkTreeNode 11 72 12 [1,4,10,6,0,3,8,0,2,7] [] [] t160976 = true := by
  dsimp only [t160976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190663_ok,t190664_ok,t190665_ok]
  decide +kernel
def t160975 : CertTree := (.advance 7 9 t190662)
theorem t160975_ok : checkTreeNode 11 72 12 [1,4,0,6,8,3,0,10,2,7] [] [] t160975 = true := by
  dsimp only [t160975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190662_ok]
  decide +kernel
def t160974 : CertTree := (.branch false t190659 [(2,t190660),(7,t190661)])
theorem t160974_ok : checkTreeNode 11 72 12 [1,4,0,6,8,3,10,0,2,7] [] [] t160974 = true := by
  dsimp only [t160974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190659_ok,t190660_ok,t190661_ok]
  decide +kernel
def t160973 : CertTree := (.branch false t190656 [(2,t190657),(4,t190658)])
theorem t160973_ok : checkTreeNode 11 72 12 [1,4,0,6,0,3,11,7,2,8] [] [] t160973 = true := by
  dsimp only [t160973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190656_ok,t190657_ok,t190658_ok]
  decide +kernel
def t160972 : CertTree := (.conflictDup 3 5 7 10)
theorem t160972_ok : checkTreeNode 11 72 12 [1,4,0,6,11,3,0,7,2,8] [] [] t160972 = true := by
  decide +kernel
def t160971 : CertTree := (.conflictDup 2 4 7 10)
theorem t160971_ok : checkTreeNode 11 72 12 [1,4,11,6,0,3,0,7,2,8] [] [] t160971 = true := by
  decide +kernel
def t160970 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t160970_ok : checkTreeNode 11 72 12 [1,4,0,6,0,3,0,7,2,8] [11] [] t160970 = true := by
  decide +kernel
def t160969 : CertTree := (.advance 8 10 t190655)
theorem t160969_ok : checkTreeNode 11 72 12 [1,4,0,6,8,3,0,7,2,10] [] [] t160969 = true := by
  dsimp only [t160969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190655_ok]
  decide +kernel
def t160786 : CertTree := (.branch false t190512 [(2,t190513),(3,t190514)])
theorem t160786_ok : checkTreeNode 11 72 12 [1,4,0,0,3,11,10,7,2,6] [] [] t160786 = true := by
  dsimp only [t160786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190512_ok,t190513_ok,t190514_ok]
  decide +kernel
def t160785 : CertTree := (.branch false t190509 [(2,t190510),(5,t190511)])
theorem t160785_ok : checkTreeNode 11 72 12 [1,4,0,11,3,0,10,7,2,6] [] [] t160785 = true := by
  dsimp only [t160785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190509_ok,t190510_ok,t190511_ok]
  decide +kernel
def t160784 : CertTree := (.conflictDup 1 3 7 10)
theorem t160784_ok : checkTreeNode 11 72 12 [1,4,11,0,3,0,10,7,2,6] [] [] t160784 = true := by
  decide +kernel
def t160783 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t160783_ok : checkTreeNode 11 72 12 [1,4,0,0,3,0,10,7,2,6] [11] [] t160783 = true := by
  decide +kernel
def t160782 : CertTree := (.branch false t190506 [(2,t190507),(3,t190508)])
theorem t160782_ok : checkTreeNode 11 72 12 [1,4,0,0,3,10,11,7,2,6] [] [] t160782 = true := by
  dsimp only [t160782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190506_ok,t190507_ok,t190508_ok]
  decide +kernel
def t160781 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t160781_ok : checkTreeNode 11 72 12 [1,4,0,11,3,10,0,7,2,6] [] [] t160781 = true := by
  decide +kernel
def t160780 : CertTree := (.conflictDup 1 3 7 10)
theorem t160780_ok : checkTreeNode 11 72 12 [1,4,11,0,3,10,0,7,2,6] [] [] t160780 = true := by
  decide +kernel
def t160779 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2)] [])
theorem t160779_ok : checkTreeNode 11 72 12 [1,4,0,0,3,10,0,7,2,6] [11] [] t160779 = true := by
  decide +kernel
def t160778 : CertTree := (.branch false t190503 [(2,t190504),(5,t190505)])
theorem t160778_ok : checkTreeNode 11 72 12 [1,4,0,10,3,0,11,7,2,6] [] [] t160778 = true := by
  dsimp only [t160778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190503_ok,t190504_ok,t190505_ok]
  decide +kernel
def t160777 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t160777_ok : checkTreeNode 11 72 12 [1,4,0,10,3,11,0,7,2,6] [] [] t160777 = true := by
  decide +kernel
def t160776 : CertTree := (.conflictDup 1 3 7 10)
theorem t160776_ok : checkTreeNode 11 72 12 [1,4,11,10,3,0,0,7,2,6] [] [] t160776 = true := by
  decide +kernel
def t160775 : CertTree := (.dual 16 [(1,p 0x154c9314318834518828c2),(2,p 0x4cd18c50e18c4),(1,p 0x34631418c6),(1,p 0x18c6)] [])
theorem t160775_ok : checkTreeNode 11 72 12 [1,4,0,10,3,0,0,7,2,6] [11] [] t160775 = true := by
  decide +kernel
def t160774 : CertTree := (.branch false t190500 [(2,t190501),(5,t190502)])
theorem t160774_ok : checkTreeNode 11 72 12 [1,4,0,10,3,0,7,9,2,6] [] [] t160774 = true := by
  dsimp only [t160774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190500_ok,t190501_ok,t190502_ok]
  decide +kernel
def t160773 : CertTree := (.branch false t190497 [(3,t190498),(5,t190499)])
theorem t160773_ok : checkTreeNode 11 72 12 [1,4,10,0,3,0,7,9,2,6] [] [] t160773 = true := by
  dsimp only [t160773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190497_ok,t190498_ok,t190499_ok]
  decide +kernel
def t160772 : CertTree := (.conflictDup 4 7 7 10)
theorem t160772_ok : checkTreeNode 11 72 12 [1,4,0,10,3,9,7,11,2,6] [] [] t160772 = true := by
  decide +kernel
def t160771 : CertTree := (.conflictDup 0 3 5 7)
theorem t160771_ok : checkTreeNode 11 72 12 [1,4,11,10,3,9,7,0,2,6] [] [] t160771 = true := by
  decide +kernel
def t160770 : CertTree := (.dual 4 [(1,p 0x4a101c318818c2),(1,p 0x942018c6)] [])
theorem t160770_ok : checkTreeNode 11 72 12 [1,4,0,10,3,9,7,0,2,6] [11] [] t160770 = true := by
  decide +kernel
def t160769 : CertTree := (.conflictDup 4 7 7 10)
theorem t160769_ok : checkTreeNode 11 72 12 [1,4,10,0,3,9,7,11,2,6] [] [] t160769 = true := by
  decide +kernel
def t160768 : CertTree := (.conflictDup 1 3 3 5)
theorem t160768_ok : checkTreeNode 11 72 12 [1,4,10,11,3,9,7,0,2,6] [] [] t160768 = true := by
  decide +kernel
def t160767 : CertTree := (.dual 9 [(1,p 0x29081a2906),(2,p 0xa4202908)] [])
theorem t160767_ok : checkTreeNode 11 72 12 [1,4,10,0,3,9,7,0,2,6] [11] [] t160767 = true := by
  decide +kernel
def t160766 : CertTree := (.conflictDup 4 6 7 9)
theorem t160766_ok : checkTreeNode 11 72 12 [1,4,0,9,3,10,7,11,2,6] [] [] t160766 = true := by
  decide +kernel
def t160765 : CertTree := (.conflictDup 2 4 4 7)
theorem t160765_ok : checkTreeNode 11 72 12 [1,4,11,9,3,10,7,0,2,6] [] [] t160765 = true := by
  decide +kernel
def t160764 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2),(2,p 0x4210)] [])
theorem t160764_ok : checkTreeNode 11 72 12 [1,4,0,9,3,10,7,0,2,6] [11] [] t160764 = true := by
  decide +kernel
def t160763 : CertTree := (.conflictDup 2 4 7 10)
theorem t160763_ok : checkTreeNode 11 72 12 [1,4,10,9,3,0,7,11,2,6] [] [] t160763 = true := by
  decide +kernel
def t160762 : CertTree := (.conflictDup 1 3 4 6)
theorem t160762_ok : checkTreeNode 11 72 12 [1,4,10,9,3,11,7,0,2,6] [] [] t160762 = true := by
  decide +kernel
def t160761 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t160761_ok : checkTreeNode 11 72 12 [1,4,10,9,3,0,7,0,2,6] [11] [] t160761 = true := by
  decide +kernel
def t160760 : CertTree := (.conflictDup 5 7 7 10)
theorem t160760_ok : checkTreeNode 11 72 12 [1,4,9,0,3,11,7,10,2,6] [] [] t160760 = true := by
  decide +kernel
def t160759 : CertTree := (.conflictDup 0 4 6 10)
theorem t160759_ok : checkTreeNode 11 72 12 [1,4,9,11,3,0,7,10,2,6] [] [] t160759 = true := by
  decide +kernel
def t160758 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t160758_ok : checkTreeNode 11 72 12 [1,4,9,0,3,0,7,10,2,6] [11] [] t160758 = true := by
  decide +kernel
def t160757 : CertTree := (.branch false t190493 [(2,t190494),(3,t190495),(6,t190496)])
theorem t160757_ok : checkTreeNode 11 72 12 [1,4,0,0,3,7,0,9,2,6] [] [] t160757 = true := by
  dsimp only [t160757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190493_ok,t190494_ok,t190495_ok,t190496_ok]
  decide +kernel
def t160756 : CertTree := (.conflictDup 4 7 7 10)
theorem t160756_ok : checkTreeNode 11 72 12 [1,4,0,0,3,7,9,11,2,6] [] [] t160756 = true := by
  decide +kernel
def t160755 : CertTree := (.branch false t190490 [(2,t190491),(7,t190492)])
theorem t160755_ok : checkTreeNode 11 72 12 [1,4,0,11,3,7,9,0,2,6] [] [] t160755 = true := by
  dsimp only [t160755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190490_ok,t190491_ok,t190492_ok]
  decide +kernel
def t160754 : CertTree := (.conflictDup 0 3 5 7)
theorem t160754_ok : checkTreeNode 11 72 12 [1,4,11,0,3,7,9,0,2,6] [] [] t160754 = true := by
  decide +kernel
def t160753 : CertTree := (.dual 9997 [(571,p 0x2a520e290614828f34618830c2),(858,p 0x14840d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t160753_ok : checkTreeNode 11 72 12 [1,4,0,0,3,7,9,0,2,6] [11] [] t160753 = true := by
  decide +kernel
def t160752 : CertTree := (.conflictDup 3 6 7 10)
theorem t160752_ok : checkTreeNode 11 72 12 [1,4,0,9,3,7,0,11,2,6] [] [] t160752 = true := by
  decide +kernel
def t160751 : CertTree := (.advance 3 5 t190489)
theorem t160751_ok : checkTreeNode 11 72 12 [1,4,0,9,3,7,11,0,2,6] [] [] t160751 = true := by
  dsimp only [t160751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190489_ok]
  decide +kernel
def t160750 : CertTree := (.advance 3 5 t190488)
theorem t160750_ok : checkTreeNode 11 72 12 [1,4,11,9,3,7,0,0,2,6] [] [] t160750 = true := by
  dsimp only [t160750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190488_ok]
  decide +kernel
def t160749 : CertTree := (.dual 9997 [(571,p 0x2aa94730a39439c834618830c2),(858,p 0x153c739839ca1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t160749_ok : checkTreeNode 11 72 12 [1,4,0,9,3,7,0,0,2,6] [11] [] t160749 = true := by
  decide +kernel
def t160748 : CertTree := (.conflictDup 1 3 7 9)
theorem t160748_ok : checkTreeNode 11 72 12 [1,4,9,0,3,7,0,11,2,6] [] [] t160748 = true := by
  decide +kernel
def t160747 : CertTree := (.branch false t190485 [(3,t190486),(7,t190487)])
theorem t160747_ok : checkTreeNode 11 72 12 [1,4,9,0,3,7,11,0,2,6] [] [] t160747 = true := by
  dsimp only [t160747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190485_ok,t190486_ok,t190487_ok]
  decide +kernel
def t160746 : CertTree := (.conflictDup 0 3 3 5)
theorem t160746_ok : checkTreeNode 11 72 12 [1,4,9,11,3,7,0,0,2,6] [] [] t160746 = true := by
  decide +kernel
def t160745 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t160745_ok : checkTreeNode 11 72 12 [1,4,9,0,3,7,0,0,2,6] [11] [] t160745 = true := by
  decide +kernel
def t160744 : CertTree := (.branch false t190481 [(2,t190482),(5,t190483),(6,t190484)])
theorem t160744_ok : checkTreeNode 11 72 12 [1,4,0,7,3,0,0,9,2,6] [] [] t160744 = true := by
  dsimp only [t160744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190481_ok,t190482_ok,t190483_ok,t190484_ok]
  decide +kernel
def t160743 : CertTree := (.branch false t190478 [(2,t190479),(5,t190480)])
theorem t160743_ok : checkTreeNode 11 72 12 [1,4,0,7,3,0,9,11,2,6] [] [] t160743 = true := by
  dsimp only [t160743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190478_ok,t190479_ok,t190480_ok]
  decide +kernel
def t160742 : CertTree := (.branch false t190475 [(2,t190476),(7,t190477)])
theorem t160742_ok : checkTreeNode 11 72 12 [1,4,0,7,3,11,9,0,2,6] [] [] t160742 = true := by
  dsimp only [t160742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190475_ok,t190476_ok,t190477_ok]
  decide +kernel
def t160741 : CertTree := (.branch false t190472 [(5,t190473),(7,t190474)])
theorem t160741_ok : checkTreeNode 11 72 12 [1,4,11,7,3,0,9,0,2,6] [] [] t160741 = true := by
  dsimp only [t160741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190472_ok,t190473_ok,t190474_ok]
  decide +kernel
def t160740 : CertTree := (.dual 9998 [(833,p 0x2a520e3c731439882c518828c2),(2500,p 0x421034631418c6)] [])
theorem t160740_ok : checkTreeNode 11 72 12 [1,4,0,7,3,0,9,0,2,6] [11] [] t160740 = true := by
  decide +kernel
def t160739 : CertTree := (.conflictDup 3 6 7 10)
theorem t160739_ok : checkTreeNode 11 72 12 [1,4,0,7,3,9,0,11,2,6] [] [] t160739 = true := by
  decide +kernel
def t160738 : CertTree := (.advance 4 6 t190471)
theorem t160738_ok : checkTreeNode 11 72 12 [1,4,0,7,3,9,11,0,2,6] [] [] t160738 = true := by
  dsimp only [t160738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190471_ok]
  decide +kernel
def t160737 : CertTree := (.advance 4 6 t190470)
theorem t160737_ok : checkTreeNode 11 72 12 [1,4,11,7,3,9,0,0,2,6] [] [] t160737 = true := by
  dsimp only [t160737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190470_ok]
  decide +kernel
def t160736 : CertTree := (.dual 10003 [(1429,p 0xaa239cc2c418820c2),(4285,p 0x2239ce)] [])
theorem t160736_ok : checkTreeNode 11 72 12 [1,4,0,7,3,9,0,0,2,6] [11] [] t160736 = true := by
  decide +kernel
def t160735 : CertTree := (.advance 0 3 t190469)
theorem t160735_ok : checkTreeNode 11 72 12 [1,4,7,0,3,10,9,0,2,6] [] [] t160735 = true := by
  dsimp only [t160735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190469_ok]
  decide +kernel
def t124657 : CertTree := (.branch false t160983 [(2,t160984),(6,t160985),(7,t160986)])
theorem t124657_ok : checkTreeNode 11 72 11 [1,4,0,7,6,3,0,0,2,8] [] [] t124657 = true := by
  dsimp only [t124657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160983_ok,t160984_ok,t160985_ok,t160986_ok]
  decide +kernel
def t124656 : CertTree := (.branch false t160979 [(2,t160980),(4,t160981),(6,t160982)])
theorem t124656_ok : checkTreeNode 11 72 11 [1,4,0,6,0,3,0,8,2,7] [] [] t124656 = true := by
  dsimp only [t124656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160979_ok,t160980_ok,t160981_ok,t160982_ok]
  decide +kernel
def t124655 : CertTree := (.advance 5 7 t160978)
theorem t124655_ok : checkTreeNode 11 72 11 [1,4,0,6,0,3,8,10,2,7] [] [] t124655 = true := by
  dsimp only [t124655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160978_ok]
  decide +kernel
def t124654 : CertTree := (.advance 5 7 t160977)
theorem t124654_ok : checkTreeNode 11 72 11 [1,4,0,6,10,3,8,0,2,7] [] [] t124654 = true := by
  dsimp only [t124654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160977_ok]
  decide +kernel
def t124653 : CertTree := (.advance 5 7 t160976)
theorem t124653_ok : checkTreeNode 11 72 11 [1,4,10,6,0,3,8,0,2,7] [] [] t124653 = true := by
  dsimp only [t124653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160976_ok]
  decide +kernel
def t124652 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t124652_ok : checkTreeNode 11 72 11 [1,4,0,6,0,3,8,0,2,7] [10] [] t124652 = true := by
  decide +kernel
def t124651 : CertTree := (.advance 4 6 t160975)
theorem t124651_ok : checkTreeNode 11 72 11 [1,4,0,6,8,3,0,10,2,7] [] [] t124651 = true := by
  dsimp only [t124651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160975_ok]
  decide +kernel
def t124650 : CertTree := (.advance 4 6 t160974)
theorem t124650_ok : checkTreeNode 11 72 11 [1,4,0,6,8,3,10,0,2,7] [] [] t124650 = true := by
  dsimp only [t124650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160974_ok]
  decide +kernel
def t124649 : CertTree := (.conflictDup 1 3 3 5)
theorem t124649_ok : checkTreeNode 11 72 11 [1,4,10,6,8,3,0,0,2,7] [] [] t124649 = true := by
  decide +kernel
def t124648 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t124648_ok : checkTreeNode 11 72 11 [1,4,0,6,8,3,0,0,2,7] [10] [] t124648 = true := by
  decide +kernel
def t124647 : CertTree := (.branch false t160970 [(2,t160971),(4,t160972),(6,t160973)])
theorem t124647_ok : checkTreeNode 11 72 11 [1,4,0,6,0,3,0,7,2,8] [] [] t124647 = true := by
  dsimp only [t124647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160970_ok,t160971_ok,t160972_ok,t160973_ok]
  decide +kernel
def t124646 : CertTree := (.advance 4 6 t160969)
theorem t124646_ok : checkTreeNode 11 72 11 [1,4,0,6,8,3,0,7,2,10] [] [] t124646 = true := by
  dsimp only [t124646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160969_ok]
  decide +kernel
def t124645 : CertTree := (.conflictDup 3 6 6 8)
theorem t124645_ok : checkTreeNode 11 72 11 [1,4,0,6,8,3,10,7,2,0] [] [] t124645 = true := by
  decide +kernel
def t124644 : CertTree := (.conflictDup 1 3 3 5)
theorem t124644_ok : checkTreeNode 11 72 11 [1,4,10,6,8,3,0,7,2,0] [] [] t124644 = true := by
  decide +kernel
def t124643 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t124643_ok : checkTreeNode 11 72 11 [1,4,0,6,8,3,0,7,2,0] [10] [] t124643 = true := by
  decide +kernel
def t124430 : CertTree := (.branch false t160783 [(2,t160784),(3,t160785),(5,t160786)])
theorem t124430_ok : checkTreeNode 11 72 11 [1,4,0,0,3,0,10,7,2,6] [] [] t124430 = true := by
  dsimp only [t124430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160783_ok,t160784_ok,t160785_ok,t160786_ok]
  decide +kernel
def t124429 : CertTree := (.branch false t160779 [(2,t160780),(3,t160781),(6,t160782)])
theorem t124429_ok : checkTreeNode 11 72 11 [1,4,0,0,3,10,0,7,2,6] [] [] t124429 = true := by
  dsimp only [t124429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160779_ok,t160780_ok,t160781_ok,t160782_ok]
  decide +kernel
def t124428 : CertTree := (.branch false t160775 [(2,t160776),(5,t160777),(6,t160778)])
theorem t124428_ok : checkTreeNode 11 72 11 [1,4,0,10,3,0,0,7,2,6] [] [] t124428 = true := by
  dsimp only [t124428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160775_ok,t160776_ok,t160777_ok,t160778_ok]
  decide +kernel
def t124427 : CertTree := (.conflictDup 0 3 7 10)
theorem t124427_ok : checkTreeNode 11 72 11 [1,4,10,0,3,0,0,7,2,6] [] [] t124427 = true := by
  decide +kernel
def t124426 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t124426_ok : checkTreeNode 11 72 11 [1,4,0,0,3,0,0,7,2,6] [10] [] t124426 = true := by
  decide +kernel
def t124425 : CertTree := (.conflictDup 5 7 7 10)
theorem t124425_ok : checkTreeNode 11 72 11 [1,4,0,0,3,10,7,9,2,6] [] [] t124425 = true := by
  decide +kernel
def t124424 : CertTree := (.advance 7 9 t160774)
theorem t124424_ok : checkTreeNode 11 72 11 [1,4,0,10,3,0,7,9,2,6] [] [] t124424 = true := by
  dsimp only [t124424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160774_ok]
  decide +kernel
def t124423 : CertTree := (.advance 7 9 t160773)
theorem t124423_ok : checkTreeNode 11 72 11 [1,4,10,0,3,0,7,9,2,6] [] [] t124423 = true := by
  dsimp only [t124423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160773_ok]
  decide +kernel
def t124422 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t124422_ok : checkTreeNode 11 72 11 [1,4,0,0,3,0,7,9,2,6] [10] [] t124422 = true := by
  decide +kernel
def t124421 : CertTree := (.conflictDup 4 6 7 9)
theorem t124421_ok : checkTreeNode 11 72 11 [1,4,0,0,3,9,7,10,2,6] [] [] t124421 = true := by
  decide +kernel
def t124420 : CertTree := (.branch false t160770 [(2,t160771),(7,t160772)])
theorem t124420_ok : checkTreeNode 11 72 11 [1,4,0,10,3,9,7,0,2,6] [] [] t124420 = true := by
  dsimp only [t124420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160770_ok,t160771_ok,t160772_ok]
  decide +kernel
def t124419 : CertTree := (.branch false t160767 [(3,t160768),(7,t160769)])
theorem t124419_ok : checkTreeNode 11 72 11 [1,4,10,0,3,9,7,0,2,6] [] [] t124419 = true := by
  dsimp only [t124419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160767_ok,t160768_ok,t160769_ok]
  decide +kernel
def t124418 : CertTree := (.dual 3 [(1,p 0x14840b1c318818c2)] [])
theorem t124418_ok : checkTreeNode 11 72 11 [1,4,0,0,3,9,7,0,2,6] [10] [] t124418 = true := by
  decide +kernel
def t124417 : CertTree := (.conflictDup 3 5 7 9)
theorem t124417_ok : checkTreeNode 11 72 11 [1,4,0,9,3,0,7,10,2,6] [] [] t124417 = true := by
  decide +kernel
def t124416 : CertTree := (.branch false t160764 [(2,t160765),(7,t160766)])
theorem t124416_ok : checkTreeNode 11 72 11 [1,4,0,9,3,10,7,0,2,6] [] [] t124416 = true := by
  dsimp only [t124416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160764_ok,t160765_ok,t160766_ok]
  decide +kernel
def t124415 : CertTree := (.branch false t160761 [(5,t160762),(7,t160763)])
theorem t124415_ok : checkTreeNode 11 72 11 [1,4,10,9,3,0,7,0,2,6] [] [] t124415 = true := by
  dsimp only [t124415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160761_ok,t160762_ok,t160763_ok]
  decide +kernel
def t124414 : CertTree := (.dual 13 [(1,p 0x2a520e4c731439882c518828c2),(1,p 0x2a4a0e3c7314318824318818c2)] [])
theorem t124414_ok : checkTreeNode 11 72 11 [1,4,0,9,3,0,7,0,2,6] [10] [] t124414 = true := by
  decide +kernel
def t124413 : CertTree := (.branch false t160758 [(3,t160759),(5,t160760)])
theorem t124413_ok : checkTreeNode 11 72 11 [1,4,9,0,3,0,7,10,2,6] [] [] t124413 = true := by
  dsimp only [t124413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160758_ok,t160759_ok,t160760_ok]
  decide +kernel
def t124412 : CertTree := (.conflictDup 1 3 4 6)
theorem t124412_ok : checkTreeNode 11 72 11 [1,4,9,0,3,10,7,0,2,6] [] [] t124412 = true := by
  decide +kernel
def t124411 : CertTree := (.conflictDup 1 3 3 5)
theorem t124411_ok : checkTreeNode 11 72 11 [1,4,9,10,3,0,7,0,2,6] [] [] t124411 = true := by
  decide +kernel
def t124410 : CertTree := (.dual 10000 [(833,p 0x2a520e3c731458a41842082102),(1667,p 0x990838f1cc5162106)] [])
theorem t124410_ok : checkTreeNode 11 72 11 [1,4,9,0,3,0,7,0,2,6] [10] [] t124410 = true := by
  decide +kernel
def t124409 : CertTree := (.advance 7 9 t160757)
theorem t124409_ok : checkTreeNode 11 72 11 [1,4,0,0,3,7,0,9,2,6] [] [] t124409 = true := by
  dsimp only [t124409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160757_ok]
  decide +kernel
def t124408 : CertTree := (.branch false t160753 [(2,t160754),(3,t160755),(7,t160756)])
theorem t124408_ok : checkTreeNode 11 72 11 [1,4,0,0,3,7,9,0,2,6] [] [] t124408 = true := by
  dsimp only [t124408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160753_ok,t160754_ok,t160755_ok,t160756_ok]
  decide +kernel
def t124407 : CertTree := (.branch false t160749 [(2,t160750),(6,t160751),(7,t160752)])
theorem t124407_ok : checkTreeNode 11 72 11 [1,4,0,9,3,7,0,0,2,6] [] [] t124407 = true := by
  dsimp only [t124407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160749_ok,t160750_ok,t160751_ok,t160752_ok]
  decide +kernel
def t124406 : CertTree := (.branch false t160745 [(3,t160746),(6,t160747),(7,t160748)])
theorem t124406_ok : checkTreeNode 11 72 11 [1,4,9,0,3,7,0,0,2,6] [] [] t124406 = true := by
  dsimp only [t124406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160745_ok,t160746_ok,t160747_ok,t160748_ok]
  decide +kernel
def t124405 : CertTree := (.advance 7 9 t160744)
theorem t124405_ok : checkTreeNode 11 72 11 [1,4,0,7,3,0,0,9,2,6] [] [] t124405 = true := by
  dsimp only [t124405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160744_ok]
  decide +kernel
def t124404 : CertTree := (.branch false t160740 [(2,t160741),(5,t160742),(7,t160743)])
theorem t124404_ok : checkTreeNode 11 72 11 [1,4,0,7,3,0,9,0,2,6] [] [] t124404 = true := by
  dsimp only [t124404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160740_ok,t160741_ok,t160742_ok,t160743_ok]
  decide +kernel
def t124403 : CertTree := (.branch false t160736 [(2,t160737),(6,t160738),(7,t160739)])
theorem t124403_ok : checkTreeNode 11 72 11 [1,4,0,7,3,9,0,0,2,6] [] [] t124403 = true := by
  dsimp only [t124403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160736_ok,t160737_ok,t160738_ok,t160739_ok]
  decide +kernel
def t124402 : CertTree := (.conflictDup 0 3 7 9)
theorem t124402_ok : checkTreeNode 11 72 11 [1,4,7,0,3,0,9,10,2,6] [] [] t124402 = true := by
  decide +kernel
def t124401 : CertTree := (.advance 1 3 t160735)
theorem t124401_ok : checkTreeNode 11 72 11 [1,4,7,0,3,10,9,0,2,6] [] [] t124401 = true := by
  dsimp only [t124401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160735_ok]
  decide +kernel
def t124400 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t124400_ok : checkTreeNode 11 72 11 [1,4,7,10,3,0,9,0,2,6] [] [] t124400 = true := by
  decide +kernel
def t124399 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t124399_ok : checkTreeNode 11 72 11 [1,4,7,0,3,0,9,0,2,6] [10] [] t124399 = true := by
  decide +kernel
def t85757 : CertTree := (.advance 8 10 t124657)
theorem t85757_ok : checkTreeNode 11 72 10 [1,4,0,7,6,3,0,0,2,8] [] [] t85757 = true := by
  dsimp only [t85757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124657_ok]
  decide +kernel
def t85756 : CertTree := (.advance 7 9 t124656)
theorem t85756_ok : checkTreeNode 11 72 10 [1,4,0,6,0,3,0,8,2,7] [] [] t85756 = true := by
  dsimp only [t85756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124656_ok]
  decide +kernel
def t85755 : CertTree := (.branch false t124652 [(2,t124653),(4,t124654),(7,t124655)])
theorem t85755_ok : checkTreeNode 11 72 10 [1,4,0,6,0,3,8,0,2,7] [] [] t85755 = true := by
  dsimp only [t85755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124652_ok,t124653_ok,t124654_ok,t124655_ok]
  decide +kernel
def t85754 : CertTree := (.branch false t124648 [(2,t124649),(6,t124650),(7,t124651)])
theorem t85754_ok : checkTreeNode 11 72 10 [1,4,0,6,8,3,0,0,2,7] [] [] t85754 = true := by
  dsimp only [t85754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124648_ok,t124649_ok,t124650_ok,t124651_ok]
  decide +kernel
def t85753 : CertTree := (.advance 8 10 t124647)
theorem t85753_ok : checkTreeNode 11 72 10 [1,4,0,6,0,3,0,7,2,8] [] [] t85753 = true := by
  dsimp only [t85753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124647_ok]
  decide +kernel
def t85752 : CertTree := (.branch false t124643 [(2,t124644),(6,t124645),(9,t124646)])
theorem t85752_ok : checkTreeNode 11 72 10 [1,4,0,6,8,3,0,7,2,0] [] [] t85752 = true := by
  dsimp only [t85752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124643_ok,t124644_ok,t124645_ok,t124646_ok]
  decide +kernel
def t85541 : CertTree := (.branch false t124426 [(2,t124427),(3,t124428),(5,t124429),(6,t124430)])
theorem t85541_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,0,7,2,6] [] [] t85541 = true := by
  dsimp only [t85541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124426_ok,t124427_ok,t124428_ok,t124429_ok,t124430_ok]
  decide +kernel
def t85540 : CertTree := (.branch false t124422 [(2,t124423),(3,t124424),(5,t124425)])
theorem t85540_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,7,9,2,6] [] [] t85540 = true := by
  dsimp only [t85540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124422_ok,t124423_ok,t124424_ok,t124425_ok]
  decide +kernel
def t85539 : CertTree := (.branch false t124418 [(2,t124419),(3,t124420),(7,t124421)])
theorem t85539_ok : checkTreeNode 11 72 10 [1,4,0,0,3,9,7,0,2,6] [] [] t85539 = true := by
  dsimp only [t85539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124418_ok,t124419_ok,t124420_ok,t124421_ok]
  decide +kernel
def t85538 : CertTree := (.branch false t124414 [(2,t124415),(5,t124416),(7,t124417)])
theorem t85538_ok : checkTreeNode 11 72 10 [1,4,0,9,3,0,7,0,2,6] [] [] t85538 = true := by
  dsimp only [t85538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124414_ok,t124415_ok,t124416_ok,t124417_ok]
  decide +kernel
def t85537 : CertTree := (.branch false t124410 [(3,t124411),(5,t124412),(7,t124413)])
theorem t85537_ok : checkTreeNode 11 72 10 [1,4,9,0,3,0,7,0,2,6] [] [] t85537 = true := by
  dsimp only [t85537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124410_ok,t124411_ok,t124412_ok,t124413_ok]
  decide +kernel
def t85536 : CertTree := (.dual 10001 [(521,p 0x54a41c992628f2c518828c2),(312,p 0x54a41c78e628f2c518828c2),(417,p 0x54941c78e628b1c318818c2),(417,p 0x942078c628b1c318818c2)] [])
theorem t85536_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,7,0,2,6] [9] [] t85536 = true := by
  decide +kernel
def t85535 : CertTree := (.advance 4 6 t124409)
theorem t85535_ok : checkTreeNode 11 72 10 [1,4,0,0,3,7,0,9,2,6] [] [] t85535 = true := by
  dsimp only [t85535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124409_ok]
  decide +kernel
def t85534 : CertTree := (.advance 4 6 t124408)
theorem t85534_ok : checkTreeNode 11 72 10 [1,4,0,0,3,7,9,0,2,6] [] [] t85534 = true := by
  dsimp only [t85534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124408_ok]
  decide +kernel
def t85533 : CertTree := (.advance 4 6 t124407)
theorem t85533_ok : checkTreeNode 11 72 10 [1,4,0,9,3,7,0,0,2,6] [] [] t85533 = true := by
  dsimp only [t85533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124407_ok]
  decide +kernel
def t85532 : CertTree := (.advance 4 6 t124406)
theorem t85532_ok : checkTreeNode 11 72 10 [1,4,9,0,3,7,0,0,2,6] [] [] t85532 = true := by
  dsimp only [t85532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124406_ok]
  decide +kernel
def t85531 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t85531_ok : checkTreeNode 11 72 10 [1,4,0,0,3,7,0,0,2,6] [9] [] t85531 = true := by
  decide +kernel
def t85530 : CertTree := (.advance 3 5 t124405)
theorem t85530_ok : checkTreeNode 11 72 10 [1,4,0,7,3,0,0,9,2,6] [] [] t85530 = true := by
  dsimp only [t85530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124405_ok]
  decide +kernel
def t85529 : CertTree := (.advance 3 5 t124404)
theorem t85529_ok : checkTreeNode 11 72 10 [1,4,0,7,3,0,9,0,2,6] [] [] t85529 = true := by
  dsimp only [t85529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124404_ok]
  decide +kernel
def t85528 : CertTree := (.advance 3 5 t124403)
theorem t85528_ok : checkTreeNode 11 72 10 [1,4,0,7,3,9,0,0,2,6] [] [] t85528 = true := by
  dsimp only [t85528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124403_ok]
  decide +kernel
def t85527 : CertTree := (.dual 10001 [(1429,p 0x5533c63143188),(1428,p 0x99e318c),(2857,p 0x1e318c)] [])
theorem t85527_ok : checkTreeNode 11 72 10 [1,4,9,7,3,0,0,0,2,6] [] [] t85527 = true := by
  decide +kernel
def t85526 : CertTree := (.dual 10002 [(1429,p 0x5533c6314318824418820c2),(1428,p 0x133c631818c6),(2857,p 0x1e318c)] [])
theorem t85526_ok : checkTreeNode 11 72 10 [1,4,0,7,3,0,0,0,2,6] [9] [] t85526 = true := by
  decide +kernel
def t85525 : CertTree := (.conflictDup 1 3 7 9)
theorem t85525_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,0,9,2,6] [] [] t85525 = true := by
  decide +kernel
def t85524 : CertTree := (.branch false t124399 [(3,t124400),(5,t124401),(7,t124402)])
theorem t85524_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,9,0,2,6] [] [] t85524 = true := by
  dsimp only [t85524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124399_ok,t124400_ok,t124401_ok,t124402_ok]
  decide +kernel
def t85523 : CertTree := (.conflictDup 0 3 4 6)
theorem t85523_ok : checkTreeNode 11 72 10 [1,4,7,0,3,9,0,0,2,6] [] [] t85523 = true := by
  decide +kernel
def t85522 : CertTree := (.conflictDup 0 3 3 5)
theorem t85522_ok : checkTreeNode 11 72 10 [1,4,7,9,3,0,0,0,2,6] [] [] t85522 = true := by
  decide +kernel
def t85521 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t85521_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,0,0,2,6] [9] [] t85521 = true := by
  decide +kernel
def t51425 : CertTree := (.conflictDup 5 7 8 10)
theorem t51425_ok : checkTreeNode 11 72 9 [1,4,0,0,6,3,7,0,2,8] [] [] t51425 = true := by
  decide +kernel
def t51424 : CertTree := (.conflictDup 5 7 7 9)
theorem t51424_ok : checkTreeNode 11 72 9 [1,4,0,0,6,3,7,8,2,0] [] [] t51424 = true := by
  decide +kernel
def t51423 : CertTree := (.dual 9999 [(769,p 0xa94a49529071483094144a083c618830c2),(3077,p 0x2a5292)] [])
theorem t51423_ok : checkTreeNode 11 72 9 [1,4,0,8,6,3,7,0,2,0] [] [] t51423 = true := by
  decide +kernel
def t51422 : CertTree := (.dual 2 [(1,p 0xa94a4894202908)] [])
theorem t51422_ok : checkTreeNode 11 72 9 [1,4,8,0,6,3,7,0,2,0] [] [] t51422 = true := by
  decide +kernel
def t51421 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t51421_ok : checkTreeNode 11 72 9 [1,4,0,0,6,3,7,0,2,0] [8] [] t51421 = true := by
  decide +kernel
def t51420 : CertTree := (.advance 4 6 t85757)
theorem t51420_ok : checkTreeNode 11 72 9 [1,4,0,7,6,3,0,0,2,8] [] [] t51420 = true := by
  dsimp only [t51420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85757_ok]
  decide +kernel
def t51419 : CertTree := (.dual 10001 [(556,p 0xa94a48a520a94730939449c834618830c2),(277,p 0xa94a48a520992730739439c834618830c2),(3195,p 0x2a5292)] [])
theorem t51419_ok : checkTreeNode 11 72 9 [1,4,0,7,6,3,0,8,2,0] [] [] t51419 = true := by
  decide +kernel
def t51418 : CertTree := (.dual 9999 [(769,p 0xa94a49529071483094144a083c618830c2),(3077,p 0x2a5292)] [])
theorem t51418_ok : checkTreeNode 11 72 9 [1,4,0,7,6,3,8,0,2,0] [] [] t51418 = true := by
  decide +kernel
def t51417 : CertTree := (.conflictDup 0 3 3 5)
theorem t51417_ok : checkTreeNode 11 72 9 [1,4,8,7,6,3,0,0,2,0] [] [] t51417 = true := by
  decide +kernel
def t51416 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t51416_ok : checkTreeNode 11 72 9 [1,4,0,7,6,3,0,0,2,0] [8] [] t51416 = true := by
  decide +kernel
def t51415 : CertTree := (.advance 8 10 t85756)
theorem t51415_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,0,8,2,7] [] [] t51415 = true := by
  dsimp only [t51415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85756_ok]
  decide +kernel
def t51414 : CertTree := (.advance 8 10 t85755)
theorem t51414_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,8,0,2,7] [] [] t51414 = true := by
  dsimp only [t51414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85755_ok]
  decide +kernel
def t51413 : CertTree := (.advance 8 10 t85754)
theorem t51413_ok : checkTreeNode 11 72 9 [1,4,0,6,8,3,0,0,2,7] [] [] t51413 = true := by
  dsimp only [t51413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85754_ok]
  decide +kernel
def t51412 : CertTree := (.dual 2 [(1,p 0x133c7398314a)] [])
theorem t51412_ok : checkTreeNode 11 72 9 [1,4,8,6,0,3,0,0,2,7] [] [] t51412 = true := by
  decide +kernel
def t51411 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t51411_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,0,0,2,7] [8] [] t51411 = true := by
  decide +kernel
def t51410 : CertTree := (.advance 7 9 t85753)
theorem t51410_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,0,7,2,8] [] [] t51410 = true := by
  dsimp only [t51410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85753_ok]
  decide +kernel
def t51409 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t51409_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,8,7,2,0] [] [] t51409 = true := by
  decide +kernel
def t51408 : CertTree := (.advance 7 9 t85752)
theorem t51408_ok : checkTreeNode 11 72 9 [1,4,0,6,8,3,0,7,2,0] [] [] t51408 = true := by
  dsimp only [t51408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85752_ok]
  decide +kernel
def t51407 : CertTree := (.dual 10001 [(455,p 0x15294914a41524e61a3148),(681,p 0x15294914a41320e61a3148),(1591,p 0x54a524529020e71a2948),(228,p 0x15294914a40739c314a),(227,p 0xa94a48a520294a)] [])
theorem t51407_ok : checkTreeNode 11 72 9 [1,4,8,6,0,3,0,7,2,0] [] [] t51407 = true := by
  decide +kernel
def t51406 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t51406_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,0,7,2,0] [8] [] t51406 = true := by
  decide +kernel
def t51405 : CertTree := (.conflictDup 5 7 8 10)
theorem t51405_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,7,0,2,8] [] [] t51405 = true := by
  decide +kernel
def t51404 : CertTree := (.conflictDup 5 7 7 9)
theorem t51404_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,7,8,2,0] [] [] t51404 = true := by
  decide +kernel
def t51403 : CertTree := (.dual 9999 [(769,p 0xa94a49529071483094144a083c618830c2),(3077,p 0x2a5292)] [])
theorem t51403_ok : checkTreeNode 11 72 9 [1,4,0,6,8,3,7,0,2,0] [] [] t51403 = true := by
  decide +kernel
def t51402 : CertTree := (.dual 2 [(1,p 0xa94a489420314a)] [])
theorem t51402_ok : checkTreeNode 11 72 9 [1,4,8,6,0,3,7,0,2,0] [] [] t51402 = true := by
  decide +kernel
def t51401 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t51401_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,7,0,2,0] [8] [] t51401 = true := by
  decide +kernel
def t51400 : CertTree := (.conflictDup 4 6 8 10)
theorem t51400_ok : checkTreeNode 11 72 9 [1,4,0,6,7,3,0,0,2,8] [] [] t51400 = true := by
  decide +kernel
def t51399 : CertTree := (.conflictDup 4 6 7 9)
theorem t51399_ok : checkTreeNode 11 72 9 [1,4,0,6,7,3,0,8,2,0] [] [] t51399 = true := by
  decide +kernel
def t51398 : CertTree := (.dual 9999 [(769,p 0xa94a49529071483094144a083c618830c2),(3077,p 0x2a5292)] [])
theorem t51398_ok : checkTreeNode 11 72 9 [1,4,0,6,7,3,8,0,2,0] [] [] t51398 = true := by
  decide +kernel
def t51397 : CertTree := (.conflictDup 0 3 3 5)
theorem t51397_ok : checkTreeNode 11 72 9 [1,4,8,6,7,3,0,0,2,0] [] [] t51397 = true := by
  decide +kernel
def t51396 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t51396_ok : checkTreeNode 11 72 9 [1,4,0,6,7,3,0,0,2,0] [8] [] t51396 = true := by
  decide +kernel
def t51237 : CertTree := (.advance 7 9 t85541)
theorem t51237_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,0,7,2,6] [] [] t51237 = true := by
  dsimp only [t51237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85541_ok]
  decide +kernel
def t51236 : CertTree := (.branch false t85536 [(2,t85537),(3,t85538),(5,t85539),(7,t85540)])
theorem t51236_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,7,0,2,6] [] [] t51236 = true := by
  dsimp only [t51236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85536_ok,t85537_ok,t85538_ok,t85539_ok,t85540_ok]
  decide +kernel
def t51235 : CertTree := (.branch false t85531 [(2,t85532),(3,t85533),(6,t85534),(7,t85535)])
theorem t51235_ok : checkTreeNode 11 72 9 [1,4,0,0,3,7,0,0,2,6] [] [] t51235 = true := by
  dsimp only [t51235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85531_ok,t85532_ok,t85533_ok,t85534_ok,t85535_ok]
  decide +kernel
def t51234 : CertTree := (.branch false t85526 [(2,t85527),(5,t85528),(6,t85529),(7,t85530)])
theorem t51234_ok : checkTreeNode 11 72 9 [1,4,0,7,3,0,0,0,2,6] [] [] t51234 = true := by
  dsimp only [t51234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85526_ok,t85527_ok,t85528_ok,t85529_ok,t85530_ok]
  decide +kernel
def t51233 : CertTree := (.branch false t85521 [(3,t85522),(5,t85523),(6,t85524),(7,t85525)])
theorem t51233_ok : checkTreeNode 11 72 9 [1,4,7,0,3,0,0,0,2,6] [] [] t51233 = true := by
  dsimp only [t51233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85521_ok,t85522_ok,t85523_ok,t85524_ok,t85525_ok]
  decide +kernel
def t26364 : CertTree := (.conflictDup 4 6 8 10)
theorem t26364_ok : checkTreeNode 11 72 8 [1,4,0,0,6,3,0,0,2,7] [] [] t26364 = true := by
  decide +kernel
def t26363 : CertTree := (.conflictDup 4 6 7 9)
theorem t26363_ok : checkTreeNode 11 72 8 [1,4,0,0,6,3,0,7,2,0] [] [] t26363 = true := by
  decide +kernel
def t26362 : CertTree := (.branch false t51421 [(2,t51422),(3,t51423),(7,t51424),(9,t51425)])
theorem t26362_ok : checkTreeNode 11 72 8 [1,4,0,0,6,3,7,0,2,0] [] [] t26362 = true := by
  dsimp only [t26362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51421_ok,t51422_ok,t51423_ok,t51424_ok,t51425_ok]
  decide +kernel
def t26361 : CertTree := (.branch false t51416 [(2,t51417),(6,t51418),(7,t51419),(9,t51420)])
theorem t26361_ok : checkTreeNode 11 72 8 [1,4,0,7,6,3,0,0,2,0] [] [] t26361 = true := by
  dsimp only [t26361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51416_ok,t51417_ok,t51418_ok,t51419_ok,t51420_ok]
  decide +kernel
def t26360 : CertTree := (.dual 10002 [(244,p 0x1529492a992730739478c41862083102),(732,p 0x2a52924cf1ce61a2106),(2683,p 0xa94a4933c73982108),(731,p 0x2a52924c739c2108),(488,p 0xa94a48739c2108)] [])
theorem t26360_ok : checkTreeNode 11 72 8 [1,4,7,0,6,3,0,0,2,0] [] [] t26360 = true := by
  decide +kernel
def t26359 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t26359_ok : checkTreeNode 11 72 8 [1,4,0,0,6,3,0,0,2,0] [7] [] t26359 = true := by
  decide +kernel
def t26358 : CertTree := (.branch false t51411 [(2,t51412),(4,t51413),(6,t51414),(7,t51415)])
theorem t26358_ok : checkTreeNode 11 72 8 [1,4,0,6,0,3,0,0,2,7] [] [] t26358 = true := by
  dsimp only [t26358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51411_ok,t51412_ok,t51413_ok,t51414_ok,t51415_ok]
  decide +kernel
def t26357 : CertTree := (.branch false t51406 [(2,t51407),(4,t51408),(6,t51409),(9,t51410)])
theorem t26357_ok : checkTreeNode 11 72 8 [1,4,0,6,0,3,0,7,2,0] [] [] t26357 = true := by
  dsimp only [t26357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51406_ok,t51407_ok,t51408_ok,t51409_ok,t51410_ok]
  decide +kernel
def t26356 : CertTree := (.branch false t51401 [(2,t51402),(4,t51403),(7,t51404),(9,t51405)])
theorem t26356_ok : checkTreeNode 11 72 8 [1,4,0,6,0,3,7,0,2,0] [] [] t26356 = true := by
  dsimp only [t26356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51401_ok,t51402_ok,t51403_ok,t51404_ok,t51405_ok]
  decide +kernel
def t26355 : CertTree := (.branch false t51396 [(2,t51397),(6,t51398),(7,t51399),(9,t51400)])
theorem t26355_ok : checkTreeNode 11 72 8 [1,4,0,6,7,3,0,0,2,0] [] [] t26355 = true := by
  dsimp only [t26355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51396_ok,t51397_ok,t51398_ok,t51399_ok,t51400_ok]
  decide +kernel
def t26354 : CertTree := (.dual 2 [(1,p 0xa94a4933c7398314a)] [])
theorem t26354_ok : checkTreeNode 11 72 8 [1,4,7,6,0,3,0,0,2,0] [] [] t26354 = true := by
  decide +kernel
def t26353 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t26353_ok : checkTreeNode 11 72 8 [1,4,0,6,0,3,0,0,2,0] [7] [] t26353 = true := by
  decide +kernel
def t26267 : CertTree := (.advance 8 10 t51237)
theorem t26267_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,0,7,2,6] [] [] t26267 = true := by
  dsimp only [t26267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51237_ok]
  decide +kernel
def t26266 : CertTree := (.advance 8 10 t51236)
theorem t26266_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,7,0,2,6] [] [] t26266 = true := by
  dsimp only [t26266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51236_ok]
  decide +kernel
def t26265 : CertTree := (.advance 8 10 t51235)
theorem t26265_ok : checkTreeNode 11 72 8 [1,4,0,0,3,7,0,0,2,6] [] [] t26265 = true := by
  dsimp only [t26265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51235_ok]
  decide +kernel
def t26264 : CertTree := (.advance 8 10 t51234)
theorem t26264_ok : checkTreeNode 11 72 8 [1,4,0,7,3,0,0,0,2,6] [] [] t26264 = true := by
  dsimp only [t26264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51234_ok]
  decide +kernel
def t26263 : CertTree := (.advance 8 10 t51233)
theorem t26263_ok : checkTreeNode 11 72 8 [1,4,7,0,3,0,0,0,2,6] [] [] t26263 = true := by
  dsimp only [t26263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51233_ok]
  decide +kernel
def t26262 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t26262_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,0,0,2,6] [7] [] t26262 = true := by
  decide +kernel
def t10805 : CertTree := (.branch false t26359 [(2,t26360),(3,t26361),(6,t26362),(7,t26363),(9,t26364)])
theorem t10805_ok : checkTreeNode 11 72 7 [1,4,0,0,6,3,0,0,2,0] [] [] t10805 = true := by
  dsimp only [t10805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26359_ok,t26360_ok,t26361_ok,t26362_ok,t26363_ok,t26364_ok]
  decide +kernel
def t10804 : CertTree := (.branch false t26353 [(2,t26354),(4,t26355),(6,t26356),(7,t26357),(9,t26358)])
theorem t10804_ok : checkTreeNode 11 72 7 [1,4,0,6,0,3,0,0,2,0] [] [] t10804 = true := by
  dsimp only [t10804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26353_ok,t26354_ok,t26355_ok,t26356_ok,t26357_ok,t26358_ok]
  decide +kernel
def t10803 : CertTree := (.dual 2 [(1,p 0xa94a4933c73986922106)] [])
theorem t10803_ok : checkTreeNode 11 72 7 [1,4,6,0,0,3,0,0,2,0] [] [] t10803 = true := by
  decide +kernel
def t10802 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f34518828c2),(2,p 0x54a524aaa41cc3cd2c418820c2),(2,p 0x54a524a9e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t10802_ok : checkTreeNode 11 72 7 [1,4,0,0,0,3,0,0,2,0] [6] [] t10802 = true := by
  decide +kernel
def t10735 : CertTree := (.branch false t26262 [(2,t26263),(3,t26264),(5,t26265),(6,t26266),(7,t26267)])
theorem t10735_ok : checkTreeNode 11 72 7 [1,4,0,0,3,0,0,0,2,6] [] [] t10735 = true := by
  dsimp only [t10735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26262_ok,t26263_ok,t26264_ok,t26265_ok,t26266_ok,t26267_ok]
  decide +kernel
end Pure11L72
