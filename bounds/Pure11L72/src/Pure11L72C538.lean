import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227482 : CertTree := (.conflictDup 0 3 7 9)
theorem t227482_ok : checkTreeNode 11 72 16 [2,1,15,5,7,4,9,10,8,6] [] [] t227482 = true := by
  decide +kernel
def t227481 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227481_ok : checkTreeNode 11 72 16 [2,1,0,5,7,4,9,10,8,6] [15] [] t227481 = true := by
  decide +kernel
def t223901 : CertTree := (.branch false t227481 [(2,t227482)])
theorem t223901_ok : checkTreeNode 11 72 15 [2,1,0,5,7,4,9,10,8,6] [] [] t223901 = true := by
  dsimp only [t223901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227481_ok,t227482_ok]
  decide +kernel
def t215399 : CertTree := (.advance 8 10 t223901)
theorem t215399_ok : checkTreeNode 11 72 14 [2,1,0,5,7,4,9,10,8,6] [] [] t215399 = true := by
  dsimp only [t215399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223901_ok]
  decide +kernel
def t215398 : CertTree := (.conflictDup 2 4 6 8)
theorem t215398_ok : checkTreeNode 11 72 14 [2,1,13,5,7,4,10,8,9,6] [] [] t215398 = true := by
  decide +kernel
def t215397 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215397_ok : checkTreeNode 11 72 14 [2,1,0,5,7,4,10,8,9,6] [13] [] t215397 = true := by
  decide +kernel
def t197958 : CertTree := (.advance 5 7 t215399)
theorem t197958_ok : checkTreeNode 11 72 13 [2,1,0,5,7,4,9,10,8,6] [] [] t197958 = true := by
  dsimp only [t197958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215399_ok]
  decide +kernel
def t197957 : CertTree := (.branch false t215397 [(2,t215398)])
theorem t197957_ok : checkTreeNode 11 72 13 [2,1,0,5,7,4,10,8,9,6] [] [] t197957 = true := by
  dsimp only [t197957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215397_ok,t215398_ok]
  decide +kernel
def t170000 : CertTree := (.conflictDup 2 4 8 10)
theorem t170000_ok : checkTreeNode 11 72 12 [2,1,11,5,9,4,8,7,10,6] [] [] t170000 = true := by
  decide +kernel
def t169999 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t169999_ok : checkTreeNode 11 72 12 [2,1,0,5,9,4,8,7,10,6] [11] [] t169999 = true := by
  decide +kernel
def t169998 : CertTree := (.advance 3 5 t197958)
theorem t169998_ok : checkTreeNode 11 72 12 [2,1,0,5,7,4,9,10,8,6] [] [] t169998 = true := by
  dsimp only [t169998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197958_ok]
  decide +kernel
def t169997 : CertTree := (.advance 3 5 t197957)
theorem t169997_ok : checkTreeNode 11 72 12 [2,1,0,5,7,4,10,8,9,6] [] [] t169997 = true := by
  dsimp only [t169997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197957_ok]
  decide +kernel
def t169996 : CertTree := (.conflictDup 4 7 7 9)
theorem t169996_ok : checkTreeNode 11 72 12 [2,1,0,5,9,4,6,11,8,7] [] [] t169996 = true := by
  decide +kernel
def t169995 : CertTree := (.conflictDup 0 4 4 7)
theorem t169995_ok : checkTreeNode 11 72 12 [2,1,11,5,9,4,6,0,8,7] [] [] t169995 = true := by
  decide +kernel
def t169994 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169994_ok : checkTreeNode 11 72 12 [2,1,0,5,9,4,6,0,8,7] [11] [] t169994 = true := by
  decide +kernel
def t133534 : CertTree := (.conflictDup 4 7 7 10)
theorem t133534_ok : checkTreeNode 11 72 11 [2,1,0,5,10,4,8,9,7,6] [] [] t133534 = true := by
  decide +kernel
def t133533 : CertTree := (.conflictDup 0 3 8 10)
theorem t133533_ok : checkTreeNode 11 72 11 [2,1,10,5,0,4,8,9,7,6] [] [] t133533 = true := by
  decide +kernel
def t133532 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133532_ok : checkTreeNode 11 72 11 [2,1,0,5,0,4,8,9,7,6] [10] [] t133532 = true := by
  decide +kernel
def t133531 : CertTree := (.conflictDup 4 6 8 10)
theorem t133531_ok : checkTreeNode 11 72 11 [2,1,0,5,10,4,9,7,8,6] [] [] t133531 = true := by
  decide +kernel
def t133530 : CertTree := (.conflictDup 2 4 7 9)
theorem t133530_ok : checkTreeNode 11 72 11 [2,1,10,5,0,4,9,7,8,6] [] [] t133530 = true := by
  decide +kernel
def t133529 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133529_ok : checkTreeNode 11 72 11 [2,1,0,5,0,4,9,7,8,6] [10] [] t133529 = true := by
  decide +kernel
def t133528 : CertTree := (.branch false t169999 [(2,t170000)])
theorem t133528_ok : checkTreeNode 11 72 11 [2,1,0,5,9,4,8,7,10,6] [] [] t133528 = true := by
  dsimp only [t133528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169999_ok,t170000_ok]
  decide +kernel
def t133527 : CertTree := (.conflictDup 2 4 6 8)
theorem t133527_ok : checkTreeNode 11 72 11 [2,1,10,5,9,4,8,7,0,6] [] [] t133527 = true := by
  decide +kernel
def t133526 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133526_ok : checkTreeNode 11 72 11 [2,1,0,5,9,4,8,7,0,6] [10] [] t133526 = true := by
  decide +kernel
def t133525 : CertTree := (.conflictDup 4 7 7 10)
theorem t133525_ok : checkTreeNode 11 72 11 [2,1,0,5,8,4,10,7,9,6] [] [] t133525 = true := by
  decide +kernel
def t133524 : CertTree := (.conflictDup 2 4 8 10)
theorem t133524_ok : checkTreeNode 11 72 11 [2,1,10,5,8,4,0,7,9,6] [] [] t133524 = true := by
  decide +kernel
def t133523 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133523_ok : checkTreeNode 11 72 11 [2,1,0,5,8,4,0,7,9,6] [10] [] t133523 = true := by
  decide +kernel
def t133522 : CertTree := (.conflictDup 4 6 8 10)
theorem t133522_ok : checkTreeNode 11 72 11 [2,1,0,5,10,4,7,9,8,6] [] [] t133522 = true := by
  decide +kernel
def t133521 : CertTree := (.conflictDup 1 4 6 8)
theorem t133521_ok : checkTreeNode 11 72 11 [2,1,10,5,0,4,7,9,8,6] [] [] t133521 = true := by
  decide +kernel
def t133520 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133520_ok : checkTreeNode 11 72 11 [2,1,0,5,0,4,7,9,8,6] [10] [] t133520 = true := by
  decide +kernel
def t133519 : CertTree := (.conflictDup 3 6 7 9)
theorem t133519_ok : checkTreeNode 11 72 11 [2,1,0,5,9,4,7,8,10,6] [] [] t133519 = true := by
  decide +kernel
def t133518 : CertTree := (.conflictDup 2 4 6 8)
theorem t133518_ok : checkTreeNode 11 72 11 [2,1,10,5,9,4,7,8,0,6] [] [] t133518 = true := by
  decide +kernel
def t133517 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133517_ok : checkTreeNode 11 72 11 [2,1,0,5,9,4,7,8,0,6] [10] [] t133517 = true := by
  decide +kernel
def t133516 : CertTree := (.conflictDup 4 7 7 9)
theorem t133516_ok : checkTreeNode 11 72 11 [2,1,0,5,8,4,7,10,9,6] [] [] t133516 = true := by
  decide +kernel
def t133515 : CertTree := (.conflictDup 2 4 8 10)
theorem t133515_ok : checkTreeNode 11 72 11 [2,1,10,5,8,4,7,0,9,6] [] [] t133515 = true := by
  decide +kernel
def t133514 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133514_ok : checkTreeNode 11 72 11 [2,1,0,5,8,4,7,0,9,6] [10] [] t133514 = true := by
  decide +kernel
def t133513 : CertTree := (.conflictDup 5 7 8 10)
theorem t133513_ok : checkTreeNode 11 72 11 [2,1,0,5,7,4,10,9,8,6] [] [] t133513 = true := by
  decide +kernel
def t133512 : CertTree := (.conflictDup 1 5 7 10)
theorem t133512_ok : checkTreeNode 11 72 11 [2,1,10,5,7,4,0,9,8,6] [] [] t133512 = true := by
  decide +kernel
def t133511 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133511_ok : checkTreeNode 11 72 11 [2,1,0,5,7,4,0,9,8,6] [10] [] t133511 = true := by
  decide +kernel
def t133510 : CertTree := (.advance 4 6 t169998)
theorem t133510_ok : checkTreeNode 11 72 11 [2,1,0,5,7,4,9,10,8,6] [] [] t133510 = true := by
  dsimp only [t133510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169998_ok]
  decide +kernel
def t133509 : CertTree := (.conflictDup 0 3 5 7)
theorem t133509_ok : checkTreeNode 11 72 11 [2,1,10,5,7,4,9,0,8,6] [] [] t133509 = true := by
  decide +kernel
def t133508 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133508_ok : checkTreeNode 11 72 11 [2,1,0,5,7,4,9,0,8,6] [10] [] t133508 = true := by
  decide +kernel
def t133507 : CertTree := (.advance 4 6 t169997)
theorem t133507_ok : checkTreeNode 11 72 11 [2,1,0,5,7,4,10,8,9,6] [] [] t133507 = true := by
  dsimp only [t133507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169997_ok]
  decide +kernel
def t133506 : CertTree := (.conflictDup 2 4 8 10)
theorem t133506_ok : checkTreeNode 11 72 11 [2,1,10,5,7,4,0,8,9,6] [] [] t133506 = true := by
  decide +kernel
def t133505 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133505_ok : checkTreeNode 11 72 11 [2,1,0,5,7,4,0,8,9,6] [10] [] t133505 = true := by
  decide +kernel
def t133504 : CertTree := (.conflictDup 4 7 7 10)
theorem t133504_ok : checkTreeNode 11 72 11 [2,1,0,5,10,4,8,9,6,7] [] [] t133504 = true := by
  decide +kernel
def t133503 : CertTree := (.conflictDup 0 3 8 10)
theorem t133503_ok : checkTreeNode 11 72 11 [2,1,10,5,0,4,8,9,6,7] [] [] t133503 = true := by
  decide +kernel
def t133502 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133502_ok : checkTreeNode 11 72 11 [2,1,0,5,0,4,8,9,6,7] [10] [] t133502 = true := by
  decide +kernel
def t133501 : CertTree := (.conflictDup 5 7 8 10)
theorem t133501_ok : checkTreeNode 11 72 11 [2,1,0,5,7,4,10,9,6,8] [] [] t133501 = true := by
  decide +kernel
def t133500 : CertTree := (.conflictDup 1 5 7 10)
theorem t133500_ok : checkTreeNode 11 72 11 [2,1,10,5,7,4,0,9,6,8] [] [] t133500 = true := by
  decide +kernel
def t133499 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133499_ok : checkTreeNode 11 72 11 [2,1,0,5,7,4,0,9,6,8] [10] [] t133499 = true := by
  decide +kernel
def t133498 : CertTree := (.conflictDup 4 7 7 10)
theorem t133498_ok : checkTreeNode 11 72 11 [2,1,0,5,10,4,8,6,9,7] [] [] t133498 = true := by
  decide +kernel
def t133497 : CertTree := (.conflictDup 1 4 8 10)
theorem t133497_ok : checkTreeNode 11 72 11 [2,1,10,5,0,4,8,6,9,7] [] [] t133497 = true := by
  decide +kernel
def t133496 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133496_ok : checkTreeNode 11 72 11 [2,1,0,5,0,4,8,6,9,7] [10] [] t133496 = true := by
  decide +kernel
def t133495 : CertTree := (.conflictDup 6 8 8 10)
theorem t133495_ok : checkTreeNode 11 72 11 [2,1,0,5,8,4,10,6,9,7] [] [] t133495 = true := by
  decide +kernel
def t133494 : CertTree := (.conflictDup 1 4 8 10)
theorem t133494_ok : checkTreeNode 11 72 11 [2,1,10,5,8,4,0,6,9,7] [] [] t133494 = true := by
  decide +kernel
def t133493 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133493_ok : checkTreeNode 11 72 11 [2,1,0,5,8,4,0,6,9,7] [10] [] t133493 = true := by
  decide +kernel
def t133492 : CertTree := (.branch false t169994 [(2,t169995),(7,t169996)])
theorem t133492_ok : checkTreeNode 11 72 11 [2,1,0,5,9,4,6,0,8,7] [] [] t133492 = true := by
  dsimp only [t133492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169994_ok,t169995_ok,t169996_ok]
  decide +kernel
def t94031 : CertTree := (.conflictDup 5 7 8 10)
theorem t94031_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,9,8,7,6] [] [] t94031 = true := by
  decide +kernel
def t94030 : CertTree := (.conflictDup 4 6 8 10)
theorem t94030_ok : checkTreeNode 11 72 10 [2,1,0,5,9,4,0,8,7,6] [] [] t94030 = true := by
  decide +kernel
def t94029 : CertTree := (.conflictDup 1 4 7 9)
theorem t94029_ok : checkTreeNode 11 72 10 [2,1,9,5,0,4,0,8,7,6] [] [] t94029 = true := by
  decide +kernel
def t94028 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94028_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,0,8,7,6] [9] [] t94028 = true := by
  decide +kernel
def t94027 : CertTree := (.branch false t133532 [(2,t133533),(4,t133534)])
theorem t94027_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,8,9,7,6] [] [] t94027 = true := by
  dsimp only [t94027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133532_ok,t133533_ok,t133534_ok]
  decide +kernel
def t94026 : CertTree := (.conflictDup 4 6 8 10)
theorem t94026_ok : checkTreeNode 11 72 10 [2,1,0,5,9,4,8,0,7,6] [] [] t94026 = true := by
  decide +kernel
def t94025 : CertTree := (.conflictDup 0 3 5 7)
theorem t94025_ok : checkTreeNode 11 72 10 [2,1,9,5,0,4,8,0,7,6] [] [] t94025 = true := by
  decide +kernel
def t94024 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t94024_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,8,0,7,6] [9] [] t94024 = true := by
  decide +kernel
def t94023 : CertTree := (.branch false t133529 [(2,t133530),(4,t133531)])
theorem t94023_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,9,7,8,6] [] [] t94023 = true := by
  dsimp only [t94023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133529_ok,t133530_ok,t133531_ok]
  decide +kernel
def t94022 : CertTree := (.conflictDup 3 5 8 10)
theorem t94022_ok : checkTreeNode 11 72 10 [2,1,0,5,9,4,0,7,8,6] [] [] t94022 = true := by
  decide +kernel
def t94021 : CertTree := (.conflictDup 2 4 8 10)
theorem t94021_ok : checkTreeNode 11 72 10 [2,1,9,5,0,4,0,7,8,6] [] [] t94021 = true := by
  decide +kernel
def t94020 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94020_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,0,7,8,6] [9] [] t94020 = true := by
  decide +kernel
def t94019 : CertTree := (.conflictDup 6 8 8 10)
theorem t94019_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,8,7,9,6] [] [] t94019 = true := by
  decide +kernel
def t94018 : CertTree := (.branch false t133526 [(2,t133527),(8,t133528)])
theorem t94018_ok : checkTreeNode 11 72 10 [2,1,0,5,9,4,8,7,0,6] [] [] t94018 = true := by
  dsimp only [t94018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133526_ok,t133527_ok,t133528_ok]
  decide +kernel
def t94017 : CertTree := (.conflictDup 1 4 6 8)
theorem t94017_ok : checkTreeNode 11 72 10 [2,1,9,5,0,4,8,7,0,6] [] [] t94017 = true := by
  decide +kernel
def t94016 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94016_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,8,7,0,6] [9] [] t94016 = true := by
  decide +kernel
def t94015 : CertTree := (.branch false t133523 [(2,t133524),(6,t133525)])
theorem t94015_ok : checkTreeNode 11 72 10 [2,1,0,5,8,4,0,7,9,6] [] [] t94015 = true := by
  dsimp only [t94015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133523_ok,t133524_ok,t133525_ok]
  decide +kernel
def t94014 : CertTree := (.conflictDup 3 5 5 7)
theorem t94014_ok : checkTreeNode 11 72 10 [2,1,0,5,8,4,9,7,0,6] [] [] t94014 = true := by
  decide +kernel
def t94013 : CertTree := (.conflictDup 0 3 4 6)
theorem t94013_ok : checkTreeNode 11 72 10 [2,1,9,5,8,4,0,7,0,6] [] [] t94013 = true := by
  decide +kernel
def t94012 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t94012_ok : checkTreeNode 11 72 10 [2,1,0,5,8,4,0,7,0,6] [9] [] t94012 = true := by
  decide +kernel
def t94011 : CertTree := (.branch false t133520 [(2,t133521),(4,t133522)])
theorem t94011_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,7,9,8,6] [] [] t94011 = true := by
  dsimp only [t94011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133520_ok,t133521_ok,t133522_ok]
  decide +kernel
def t94010 : CertTree := (.conflictDup 3 5 8 10)
theorem t94010_ok : checkTreeNode 11 72 10 [2,1,0,5,9,4,7,0,8,6] [] [] t94010 = true := by
  decide +kernel
def t94009 : CertTree := (.conflictDup 2 4 8 10)
theorem t94009_ok : checkTreeNode 11 72 10 [2,1,9,5,0,4,7,0,8,6] [] [] t94009 = true := by
  decide +kernel
def t94008 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t94008_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,7,0,8,6] [9] [] t94008 = true := by
  decide +kernel
def t94007 : CertTree := (.conflictDup 6 8 8 10)
theorem t94007_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,7,8,9,6] [] [] t94007 = true := by
  decide +kernel
def t94006 : CertTree := (.branch false t133517 [(2,t133518),(8,t133519)])
theorem t94006_ok : checkTreeNode 11 72 10 [2,1,0,5,9,4,7,8,0,6] [] [] t94006 = true := by
  dsimp only [t94006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133517_ok,t133518_ok,t133519_ok]
  decide +kernel
def t94005 : CertTree := (.conflictDup 1 4 6 8)
theorem t94005_ok : checkTreeNode 11 72 10 [2,1,9,5,0,4,7,8,0,6] [] [] t94005 = true := by
  decide +kernel
def t94004 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94004_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,7,8,0,6] [9] [] t94004 = true := by
  decide +kernel
def t94003 : CertTree := (.branch false t133514 [(2,t133515),(7,t133516)])
theorem t94003_ok : checkTreeNode 11 72 10 [2,1,0,5,8,4,7,0,9,6] [] [] t94003 = true := by
  dsimp only [t94003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133514_ok,t133515_ok,t133516_ok]
  decide +kernel
def t94002 : CertTree := (.dual 12 [(1,p 0x15292814938a4984a4a34618830c2)] [])
theorem t94002_ok : checkTreeNode 11 72 10 [2,1,0,5,8,4,7,9,0,6] [] [] t94002 = true := by
  decide +kernel
def t94001 : CertTree := (.conflictDup 0 3 4 6)
theorem t94001_ok : checkTreeNode 11 72 10 [2,1,9,5,8,4,7,0,0,6] [] [] t94001 = true := by
  decide +kernel
def t94000 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t94000_ok : checkTreeNode 11 72 10 [2,1,0,5,8,4,7,0,0,6] [9] [] t94000 = true := by
  decide +kernel
def t93999 : CertTree := (.branch false t133511 [(2,t133512),(6,t133513)])
theorem t93999_ok : checkTreeNode 11 72 10 [2,1,0,5,7,4,0,9,8,6] [] [] t93999 = true := by
  dsimp only [t93999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133511_ok,t133512_ok,t133513_ok]
  decide +kernel
def t93998 : CertTree := (.branch false t133508 [(2,t133509),(7,t133510)])
theorem t93998_ok : checkTreeNode 11 72 10 [2,1,0,5,7,4,9,0,8,6] [] [] t93998 = true := by
  dsimp only [t93998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133508_ok,t133509_ok,t133510_ok]
  decide +kernel
def t93997 : CertTree := (.conflictDup 2 4 8 10)
theorem t93997_ok : checkTreeNode 11 72 10 [2,1,9,5,7,4,0,0,8,6] [] [] t93997 = true := by
  decide +kernel
def t93996 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t93996_ok : checkTreeNode 11 72 10 [2,1,0,5,7,4,0,0,8,6] [9] [] t93996 = true := by
  decide +kernel
def t93995 : CertTree := (.branch false t133505 [(2,t133506),(6,t133507)])
theorem t93995_ok : checkTreeNode 11 72 10 [2,1,0,5,7,4,0,8,9,6] [] [] t93995 = true := by
  dsimp only [t93995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133505_ok,t133506_ok,t133507_ok]
  decide +kernel
def t93994 : CertTree := (.dual 12 [(1,p 0x15292814938a4984a4a34618830c2)] [])
theorem t93994_ok : checkTreeNode 11 72 10 [2,1,0,5,7,4,9,8,0,6] [] [] t93994 = true := by
  decide +kernel
def t93993 : CertTree := (.conflictDup 0 3 3 5)
theorem t93993_ok : checkTreeNode 11 72 10 [2,1,9,5,7,4,0,8,0,6] [] [] t93993 = true := by
  decide +kernel
def t93992 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93992_ok : checkTreeNode 11 72 10 [2,1,0,5,7,4,0,8,0,6] [9] [] t93992 = true := by
  decide +kernel
def t93991 : CertTree := (.conflictDup 5 7 8 10)
theorem t93991_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,9,8,6,7] [] [] t93991 = true := by
  decide +kernel
def t93990 : CertTree := (.conflictDup 4 6 8 10)
theorem t93990_ok : checkTreeNode 11 72 10 [2,1,0,5,9,4,0,8,6,7] [] [] t93990 = true := by
  decide +kernel
def t93989 : CertTree := (.conflictDup 2 4 7 9)
theorem t93989_ok : checkTreeNode 11 72 10 [2,1,9,5,0,4,0,8,6,7] [] [] t93989 = true := by
  decide +kernel
def t93988 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93988_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,0,8,6,7] [9] [] t93988 = true := by
  decide +kernel
def t93987 : CertTree := (.branch false t133502 [(2,t133503),(4,t133504)])
theorem t93987_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,8,9,6,7] [] [] t93987 = true := by
  dsimp only [t93987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133502_ok,t133503_ok,t133504_ok]
  decide +kernel
def t93986 : CertTree := (.conflictDup 4 6 8 10)
theorem t93986_ok : checkTreeNode 11 72 10 [2,1,0,5,9,4,8,0,6,7] [] [] t93986 = true := by
  decide +kernel
def t93985 : CertTree := (.conflictDup 0 3 5 7)
theorem t93985_ok : checkTreeNode 11 72 10 [2,1,9,5,0,4,8,0,6,7] [] [] t93985 = true := by
  decide +kernel
def t93984 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t93984_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,8,0,6,7] [9] [] t93984 = true := by
  decide +kernel
def t93983 : CertTree := (.conflictDup 5 7 7 9)
theorem t93983_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,9,7,6,8] [] [] t93983 = true := by
  decide +kernel
def t93982 : CertTree := (.conflictDup 3 5 8 10)
theorem t93982_ok : checkTreeNode 11 72 10 [2,1,0,5,9,4,0,7,6,8] [] [] t93982 = true := by
  decide +kernel
def t93981 : CertTree := (.conflictDup 2 4 8 10)
theorem t93981_ok : checkTreeNode 11 72 10 [2,1,9,5,0,4,0,7,6,8] [] [] t93981 = true := by
  decide +kernel
def t93980 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93980_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,0,7,6,8] [9] [] t93980 = true := by
  decide +kernel
def t93979 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t93979_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,7,9,6,8] [] [] t93979 = true := by
  decide +kernel
def t93978 : CertTree := (.conflictDup 3 5 8 10)
theorem t93978_ok : checkTreeNode 11 72 10 [2,1,0,5,9,4,7,0,6,8] [] [] t93978 = true := by
  decide +kernel
def t93977 : CertTree := (.conflictDup 2 4 8 10)
theorem t93977_ok : checkTreeNode 11 72 10 [2,1,9,5,0,4,7,0,6,8] [] [] t93977 = true := by
  decide +kernel
def t93976 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t93976_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,7,0,6,8] [9] [] t93976 = true := by
  decide +kernel
def t93975 : CertTree := (.branch false t133499 [(2,t133500),(6,t133501)])
theorem t93975_ok : checkTreeNode 11 72 10 [2,1,0,5,7,4,0,9,6,8] [] [] t93975 = true := by
  dsimp only [t93975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133499_ok,t133500_ok,t133501_ok]
  decide +kernel
def t93974 : CertTree := (.dual 12 [(1,p 0x152907148309414420834618830c2)] [])
theorem t93974_ok : checkTreeNode 11 72 10 [2,1,0,5,7,4,9,0,6,8] [] [] t93974 = true := by
  decide +kernel
def t93973 : CertTree := (.conflictDup 2 4 8 10)
theorem t93973_ok : checkTreeNode 11 72 10 [2,1,9,5,7,4,0,0,6,8] [] [] t93973 = true := by
  decide +kernel
def t93972 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t93972_ok : checkTreeNode 11 72 10 [2,1,0,5,7,4,0,0,6,8] [9] [] t93972 = true := by
  decide +kernel
def t93971 : CertTree := (.conflictDup 6 8 8 10)
theorem t93971_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,9,6,8,7] [] [] t93971 = true := by
  decide +kernel
def t93970 : CertTree := (.conflictDup 3 5 7 9)
theorem t93970_ok : checkTreeNode 11 72 10 [2,1,0,5,9,4,0,6,8,7] [] [] t93970 = true := by
  decide +kernel
def t93969 : CertTree := (.conflictDup 1 4 8 10)
theorem t93969_ok : checkTreeNode 11 72 10 [2,1,9,5,0,4,0,6,8,7] [] [] t93969 = true := by
  decide +kernel
def t93968 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93968_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,0,6,8,7] [9] [] t93968 = true := by
  decide +kernel
def t93967 : CertTree := (.branch false t133496 [(2,t133497),(4,t133498)])
theorem t93967_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,8,6,9,7] [] [] t93967 = true := by
  dsimp only [t93967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133496_ok,t133497_ok,t133498_ok]
  decide +kernel
def t93966 : CertTree := (.conflictDup 3 5 6 8)
theorem t93966_ok : checkTreeNode 11 72 10 [2,1,0,5,9,4,8,6,0,7] [] [] t93966 = true := by
  decide +kernel
def t93965 : CertTree := (.conflictDup 2 4 6 8)
theorem t93965_ok : checkTreeNode 11 72 10 [2,1,9,5,0,4,8,6,0,7] [] [] t93965 = true := by
  decide +kernel
def t93964 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t93964_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,8,6,0,7] [9] [] t93964 = true := by
  decide +kernel
def t93963 : CertTree := (.branch false t133493 [(2,t133494),(6,t133495)])
theorem t93963_ok : checkTreeNode 11 72 10 [2,1,0,5,8,4,0,6,9,7] [] [] t93963 = true := by
  dsimp only [t93963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133493_ok,t133494_ok,t133495_ok]
  decide +kernel
def t93962 : CertTree := (.conflictDup 3 5 5 7)
theorem t93962_ok : checkTreeNode 11 72 10 [2,1,0,5,8,4,9,6,0,7] [] [] t93962 = true := by
  decide +kernel
def t93961 : CertTree := (.conflictDup 0 3 4 6)
theorem t93961_ok : checkTreeNode 11 72 10 [2,1,9,5,8,4,0,6,0,7] [] [] t93961 = true := by
  decide +kernel
def t93960 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93960_ok : checkTreeNode 11 72 10 [2,1,0,5,8,4,0,6,0,7] [9] [] t93960 = true := by
  decide +kernel
def t93959 : CertTree := (.conflictDup 6 8 8 10)
theorem t93959_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,9,6,7,8] [] [] t93959 = true := by
  decide +kernel
def t93958 : CertTree := (.conflictDup 4 6 7 9)
theorem t93958_ok : checkTreeNode 11 72 10 [2,1,0,5,9,4,0,6,7,8] [] [] t93958 = true := by
  decide +kernel
def t93957 : CertTree := (.conflictDup 1 4 8 10)
theorem t93957_ok : checkTreeNode 11 72 10 [2,1,9,5,0,4,0,6,7,8] [] [] t93957 = true := by
  decide +kernel
def t93956 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93956_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,0,6,7,8] [9] [] t93956 = true := by
  decide +kernel
def t93955 : CertTree := (.conflictDup 6 8 8 10)
theorem t93955_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,6,9,8,7] [] [] t93955 = true := by
  decide +kernel
def t93954 : CertTree := (.advance 5 7 t133492)
theorem t93954_ok : checkTreeNode 11 72 10 [2,1,0,5,9,4,6,0,8,7] [] [] t93954 = true := by
  dsimp only [t93954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133492_ok]
  decide +kernel
def t93953 : CertTree := (.conflictDup 1 4 8 10)
theorem t93953_ok : checkTreeNode 11 72 10 [2,1,9,5,0,4,6,0,8,7] [] [] t93953 = true := by
  decide +kernel
def t93952 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t93952_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,6,0,8,7] [9] [] t93952 = true := by
  decide +kernel
def t93951 : CertTree := (.conflictDup 6 8 8 10)
theorem t93951_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,6,9,7,8] [] [] t93951 = true := by
  decide +kernel
def t93950 : CertTree := (.dual 12 [(1,p 0x152907148309414420834618830c2)] [])
theorem t93950_ok : checkTreeNode 11 72 10 [2,1,0,5,9,4,6,0,7,8] [] [] t93950 = true := by
  decide +kernel
def t93949 : CertTree := (.conflictDup 1 4 8 10)
theorem t93949_ok : checkTreeNode 11 72 10 [2,1,9,5,0,4,6,0,7,8] [] [] t93949 = true := by
  decide +kernel
def t93948 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t93948_ok : checkTreeNode 11 72 10 [2,1,0,5,0,4,6,0,7,8] [9] [] t93948 = true := by
  decide +kernel
def t57044 : CertTree := (.branch false t94028 [(2,t94029),(4,t94030),(6,t94031)])
theorem t57044_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,0,8,7,6] [] [] t57044 = true := by
  dsimp only [t57044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94028_ok,t94029_ok,t94030_ok,t94031_ok]
  decide +kernel
def t57043 : CertTree := (.branch false t94024 [(2,t94025),(4,t94026),(7,t94027)])
theorem t57043_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,8,0,7,6] [] [] t57043 = true := by
  dsimp only [t57043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94024_ok,t94025_ok,t94026_ok,t94027_ok]
  decide +kernel
def t57042 : CertTree := (.conflictDup 3 5 8 10)
theorem t57042_ok : checkTreeNode 11 72 9 [2,1,0,5,8,4,0,0,7,6] [] [] t57042 = true := by
  decide +kernel
def t57041 : CertTree := (.conflictDup 2 4 8 10)
theorem t57041_ok : checkTreeNode 11 72 9 [2,1,8,5,0,4,0,0,7,6] [] [] t57041 = true := by
  decide +kernel
def t57040 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t57040_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,0,0,7,6] [8] [] t57040 = true := by
  decide +kernel
def t57039 : CertTree := (.branch false t94020 [(2,t94021),(4,t94022),(6,t94023)])
theorem t57039_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,0,7,8,6] [] [] t57039 = true := by
  dsimp only [t57039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94020_ok,t94021_ok,t94022_ok,t94023_ok]
  decide +kernel
def t57038 : CertTree := (.branch false t94016 [(2,t94017),(4,t94018),(8,t94019)])
theorem t57038_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,8,7,0,6] [] [] t57038 = true := by
  dsimp only [t57038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94016_ok,t94017_ok,t94018_ok,t94019_ok]
  decide +kernel
def t57037 : CertTree := (.branch false t94012 [(2,t94013),(6,t94014),(8,t94015)])
theorem t57037_ok : checkTreeNode 11 72 9 [2,1,0,5,8,4,0,7,0,6] [] [] t57037 = true := by
  dsimp only [t57037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94012_ok,t94013_ok,t94014_ok,t94015_ok]
  decide +kernel
def t57036 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t57036_ok : checkTreeNode 11 72 9 [2,1,8,5,0,4,0,7,0,6] [] [] t57036 = true := by
  decide +kernel
def t57035 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t57035_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,0,7,0,6] [8] [] t57035 = true := by
  decide +kernel
def t57034 : CertTree := (.branch false t94008 [(2,t94009),(4,t94010),(7,t94011)])
theorem t57034_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,7,0,8,6] [] [] t57034 = true := by
  dsimp only [t57034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94008_ok,t94009_ok,t94010_ok,t94011_ok]
  decide +kernel
def t57033 : CertTree := (.branch false t94004 [(2,t94005),(4,t94006),(8,t94007)])
theorem t57033_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,7,8,0,6] [] [] t57033 = true := by
  dsimp only [t57033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94004_ok,t94005_ok,t94006_ok,t94007_ok]
  decide +kernel
def t57032 : CertTree := (.branch false t94000 [(2,t94001),(7,t94002),(8,t94003)])
theorem t57032_ok : checkTreeNode 11 72 9 [2,1,0,5,8,4,7,0,0,6] [] [] t57032 = true := by
  dsimp only [t57032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94000_ok,t94001_ok,t94002_ok,t94003_ok]
  decide +kernel
def t57031 : CertTree := (.conflictDup 0 3 5 7)
theorem t57031_ok : checkTreeNode 11 72 9 [2,1,8,5,0,4,7,0,0,6] [] [] t57031 = true := by
  decide +kernel
def t57030 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t57030_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,7,0,0,6] [8] [] t57030 = true := by
  decide +kernel
def t57029 : CertTree := (.branch false t93996 [(2,t93997),(6,t93998),(7,t93999)])
theorem t57029_ok : checkTreeNode 11 72 9 [2,1,0,5,7,4,0,0,8,6] [] [] t57029 = true := by
  dsimp only [t57029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93996_ok,t93997_ok,t93998_ok,t93999_ok]
  decide +kernel
def t57028 : CertTree := (.branch false t93992 [(2,t93993),(6,t93994),(8,t93995)])
theorem t57028_ok : checkTreeNode 11 72 9 [2,1,0,5,7,4,0,8,0,6] [] [] t57028 = true := by
  dsimp only [t57028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93992_ok,t93993_ok,t93994_ok,t93995_ok]
  decide +kernel
def t57027 : CertTree := (.conflictDup 3 5 5 7)
theorem t57027_ok : checkTreeNode 11 72 9 [2,1,0,5,7,4,8,0,0,6] [] [] t57027 = true := by
  decide +kernel
def t57026 : CertTree := (.conflictDup 0 3 4 6)
theorem t57026_ok : checkTreeNode 11 72 9 [2,1,8,5,7,4,0,0,0,6] [] [] t57026 = true := by
  decide +kernel
def t57025 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t57025_ok : checkTreeNode 11 72 9 [2,1,0,5,7,4,0,0,0,6] [8] [] t57025 = true := by
  decide +kernel
def t57024 : CertTree := (.branch false t93988 [(2,t93989),(4,t93990),(6,t93991)])
theorem t57024_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,0,8,6,7] [] [] t57024 = true := by
  dsimp only [t57024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93988_ok,t93989_ok,t93990_ok,t93991_ok]
  decide +kernel
def t57023 : CertTree := (.branch false t93984 [(2,t93985),(4,t93986),(7,t93987)])
theorem t57023_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,8,0,6,7] [] [] t57023 = true := by
  dsimp only [t57023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93984_ok,t93985_ok,t93986_ok,t93987_ok]
  decide +kernel
def t57022 : CertTree := (.conflictDup 3 5 8 10)
theorem t57022_ok : checkTreeNode 11 72 9 [2,1,0,5,8,4,0,0,6,7] [] [] t57022 = true := by
  decide +kernel
def t57021 : CertTree := (.conflictDup 2 4 8 10)
theorem t57021_ok : checkTreeNode 11 72 9 [2,1,8,5,0,4,0,0,6,7] [] [] t57021 = true := by
  decide +kernel
def t57020 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t57020_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,0,0,6,7] [8] [] t57020 = true := by
  decide +kernel
def t57019 : CertTree := (.branch false t93980 [(2,t93981),(4,t93982),(6,t93983)])
theorem t57019_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,0,7,6,8] [] [] t57019 = true := by
  dsimp only [t57019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93980_ok,t93981_ok,t93982_ok,t93983_ok]
  decide +kernel
def t57018 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t57018_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,8,7,6,0] [] [] t57018 = true := by
  decide +kernel
def t57017 : CertTree := (.conflictDup 3 5 7 9)
theorem t57017_ok : checkTreeNode 11 72 9 [2,1,0,5,8,4,0,7,6,0] [] [] t57017 = true := by
  decide +kernel
def t57016 : CertTree := (.conflictDup 2 4 7 9)
theorem t57016_ok : checkTreeNode 11 72 9 [2,1,8,5,0,4,0,7,6,0] [] [] t57016 = true := by
  decide +kernel
def t57015 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t57015_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,0,7,6,0] [8] [] t57015 = true := by
  decide +kernel
def t57014 : CertTree := (.branch false t93976 [(2,t93977),(4,t93978),(7,t93979)])
theorem t57014_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,7,0,6,8] [] [] t57014 = true := by
  dsimp only [t57014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93976_ok,t93977_ok,t93978_ok,t93979_ok]
  decide +kernel
def t57013 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t57013_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,7,8,6,0] [] [] t57013 = true := by
  decide +kernel
def t57012 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t57012_ok : checkTreeNode 11 72 9 [2,1,0,5,8,4,7,0,6,0] [] [] t57012 = true := by
  decide +kernel
def t57011 : CertTree := (.conflictDup 0 3 5 7)
theorem t57011_ok : checkTreeNode 11 72 9 [2,1,8,5,0,4,7,0,6,0] [] [] t57011 = true := by
  decide +kernel
def t57010 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t57010_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,7,0,6,0] [8] [] t57010 = true := by
  decide +kernel
def t57009 : CertTree := (.branch false t93972 [(2,t93973),(6,t93974),(7,t93975)])
theorem t57009_ok : checkTreeNode 11 72 9 [2,1,0,5,7,4,0,0,6,8] [] [] t57009 = true := by
  dsimp only [t57009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93972_ok,t93973_ok,t93974_ok,t93975_ok]
  decide +kernel
def t57008 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730839441c834618830c2)] [])
theorem t57008_ok : checkTreeNode 11 72 9 [2,1,0,5,7,4,0,8,6,0] [] [] t57008 = true := by
  decide +kernel
def t57007 : CertTree := (.conflictDup 3 5 5 7)
theorem t57007_ok : checkTreeNode 11 72 9 [2,1,0,5,7,4,8,0,6,0] [] [] t57007 = true := by
  decide +kernel
def t57006 : CertTree := (.conflictDup 0 3 4 6)
theorem t57006_ok : checkTreeNode 11 72 9 [2,1,8,5,7,4,0,0,6,0] [] [] t57006 = true := by
  decide +kernel
def t57005 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t57005_ok : checkTreeNode 11 72 9 [2,1,0,5,7,4,0,0,6,0] [8] [] t57005 = true := by
  decide +kernel
def t57004 : CertTree := (.branch false t93968 [(2,t93969),(4,t93970),(6,t93971)])
theorem t57004_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,0,6,8,7] [] [] t57004 = true := by
  dsimp only [t57004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93968_ok,t93969_ok,t93970_ok,t93971_ok]
  decide +kernel
def t57003 : CertTree := (.branch false t93964 [(2,t93965),(4,t93966),(8,t93967)])
theorem t57003_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,8,6,0,7] [] [] t57003 = true := by
  dsimp only [t57003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93964_ok,t93965_ok,t93966_ok,t93967_ok]
  decide +kernel
def t57002 : CertTree := (.branch false t93960 [(2,t93961),(6,t93962),(8,t93963)])
theorem t57002_ok : checkTreeNode 11 72 9 [2,1,0,5,8,4,0,6,0,7] [] [] t57002 = true := by
  dsimp only [t57002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93960_ok,t93961_ok,t93962_ok,t93963_ok]
  decide +kernel
def t57001 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t57001_ok : checkTreeNode 11 72 9 [2,1,8,5,0,4,0,6,0,7] [] [] t57001 = true := by
  decide +kernel
def t57000 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t57000_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,0,6,0,7] [8] [] t57000 = true := by
  decide +kernel
def t56999 : CertTree := (.branch false t93956 [(2,t93957),(4,t93958),(6,t93959)])
theorem t56999_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,0,6,7,8] [] [] t56999 = true := by
  dsimp only [t56999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93956_ok,t93957_ok,t93958_ok,t93959_ok]
  decide +kernel
def t56998 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t56998_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,8,6,7,0] [] [] t56998 = true := by
  decide +kernel
def t56997 : CertTree := (.conflictDup 3 5 7 9)
theorem t56997_ok : checkTreeNode 11 72 9 [2,1,0,5,8,4,0,6,7,0] [] [] t56997 = true := by
  decide +kernel
def t56996 : CertTree := (.conflictDup 2 4 7 9)
theorem t56996_ok : checkTreeNode 11 72 9 [2,1,8,5,0,4,0,6,7,0] [] [] t56996 = true := by
  decide +kernel
def t56995 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t56995_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,0,6,7,0] [8] [] t56995 = true := by
  decide +kernel
def t56994 : CertTree := (.branch false t93952 [(2,t93953),(4,t93954),(7,t93955)])
theorem t56994_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,6,0,8,7] [] [] t56994 = true := by
  dsimp only [t56994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93952_ok,t93953_ok,t93954_ok,t93955_ok]
  decide +kernel
def t56993 : CertTree := (.dual 6 [(1,p 0x54a4a04a4e25261e394824418820c2)] [])
theorem t56993_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,6,8,0,7] [] [] t56993 = true := by
  decide +kernel
def t56992 : CertTree := (.dual 11 [(1,p 0x5552907128308414420834618828c2),(1,p 0x264210),(3,p 0x4a52)] [])
theorem t56992_ok : checkTreeNode 11 72 9 [2,1,0,5,8,4,6,0,0,7] [] [] t56992 = true := by
  decide +kernel
def t56991 : CertTree := (.dual 4 [(1,p 0x55121071a2948),(1,p 0x1544841c294a)] [])
theorem t56991_ok : checkTreeNode 11 72 9 [2,1,8,5,0,4,6,0,0,7] [] [] t56991 = true := by
  decide +kernel
def t56990 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t56990_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,6,0,0,7] [8] [] t56990 = true := by
  decide +kernel
def t56989 : CertTree := (.branch false t93948 [(2,t93949),(4,t93950),(7,t93951)])
theorem t56989_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,6,0,7,8] [] [] t56989 = true := by
  dsimp only [t56989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93948_ok,t93949_ok,t93950_ok,t93951_ok]
  decide +kernel
def t56988 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t56988_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,6,8,7,0] [] [] t56988 = true := by
  decide +kernel
def t56987 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t56987_ok : checkTreeNode 11 72 9 [2,1,0,5,8,4,6,0,7,0] [] [] t56987 = true := by
  decide +kernel
def t56986 : CertTree := (.dual 30 [(1,p 0xa94a49529071483111ca40c51852882942),(2,p 0x2a529254a41c420c3c62902946),(2,p 0x2a529229081a2948),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t56986_ok : checkTreeNode 11 72 9 [2,1,8,5,0,4,6,0,7,0] [] [] t56986 = true := by
  decide +kernel
def t56985 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t56985_ok : checkTreeNode 11 72 9 [2,1,0,5,0,4,6,0,7,0] [8] [] t56985 = true := by
  decide +kernel
def t29303 : CertTree := (.branch false t57040 [(2,t57041),(4,t57042),(6,t57043),(7,t57044)])
theorem t29303_ok : checkTreeNode 11 72 8 [2,1,0,5,0,4,0,0,7,6] [] [] t29303 = true := by
  dsimp only [t29303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57040_ok,t57041_ok,t57042_ok,t57043_ok,t57044_ok]
  decide +kernel
def t29302 : CertTree := (.branch false t57035 [(2,t57036),(4,t57037),(6,t57038),(8,t57039)])
theorem t29302_ok : checkTreeNode 11 72 8 [2,1,0,5,0,4,0,7,0,6] [] [] t29302 = true := by
  dsimp only [t29302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57035_ok,t57036_ok,t57037_ok,t57038_ok,t57039_ok]
  decide +kernel
def t29301 : CertTree := (.branch false t57030 [(2,t57031),(4,t57032),(7,t57033),(8,t57034)])
theorem t29301_ok : checkTreeNode 11 72 8 [2,1,0,5,0,4,7,0,0,6] [] [] t29301 = true := by
  dsimp only [t29301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57030_ok,t57031_ok,t57032_ok,t57033_ok,t57034_ok]
  decide +kernel
def t29300 : CertTree := (.branch false t57025 [(2,t57026),(6,t57027),(7,t57028),(8,t57029)])
theorem t29300_ok : checkTreeNode 11 72 8 [2,1,0,5,7,4,0,0,0,6] [] [] t29300 = true := by
  dsimp only [t29300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57025_ok,t57026_ok,t57027_ok,t57028_ok,t57029_ok]
  decide +kernel
def t29299 : CertTree := (.dual 2 [(1,p 0x5513c7398314a)] [])
theorem t29299_ok : checkTreeNode 11 72 8 [2,1,7,5,0,4,0,0,0,6] [] [] t29299 = true := by
  decide +kernel
def t29298 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t29298_ok : checkTreeNode 11 72 8 [2,1,0,5,0,4,0,0,0,6] [7] [] t29298 = true := by
  decide +kernel
def t29297 : CertTree := (.branch false t57020 [(2,t57021),(4,t57022),(6,t57023),(7,t57024)])
theorem t29297_ok : checkTreeNode 11 72 8 [2,1,0,5,0,4,0,0,6,7] [] [] t29297 = true := by
  dsimp only [t29297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57020_ok,t57021_ok,t57022_ok,t57023_ok,t57024_ok]
  decide +kernel
def t29296 : CertTree := (.branch false t57015 [(2,t57016),(4,t57017),(6,t57018),(9,t57019)])
theorem t29296_ok : checkTreeNode 11 72 8 [2,1,0,5,0,4,0,7,6,0] [] [] t29296 = true := by
  dsimp only [t29296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57015_ok,t57016_ok,t57017_ok,t57018_ok,t57019_ok]
  decide +kernel
def t29295 : CertTree := (.branch false t57010 [(2,t57011),(4,t57012),(7,t57013),(9,t57014)])
theorem t29295_ok : checkTreeNode 11 72 8 [2,1,0,5,0,4,7,0,6,0] [] [] t29295 = true := by
  dsimp only [t29295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57010_ok,t57011_ok,t57012_ok,t57013_ok,t57014_ok]
  decide +kernel
def t29294 : CertTree := (.branch false t57005 [(2,t57006),(6,t57007),(7,t57008),(9,t57009)])
theorem t29294_ok : checkTreeNode 11 72 8 [2,1,0,5,7,4,0,0,6,0] [] [] t29294 = true := by
  dsimp only [t29294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57005_ok,t57006_ok,t57007_ok,t57008_ok,t57009_ok]
  decide +kernel
def t29293 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t29293_ok : checkTreeNode 11 72 8 [2,1,7,5,0,4,0,0,6,0] [] [] t29293 = true := by
  decide +kernel
def t29292 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t29292_ok : checkTreeNode 11 72 8 [2,1,0,5,0,4,0,0,6,0] [7] [] t29292 = true := by
  decide +kernel
def t29291 : CertTree := (.branch false t57000 [(2,t57001),(4,t57002),(6,t57003),(8,t57004)])
theorem t29291_ok : checkTreeNode 11 72 8 [2,1,0,5,0,4,0,6,0,7] [] [] t29291 = true := by
  dsimp only [t29291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57000_ok,t57001_ok,t57002_ok,t57003_ok,t57004_ok]
  decide +kernel
def t29290 : CertTree := (.branch false t56995 [(2,t56996),(4,t56997),(6,t56998),(9,t56999)])
theorem t29290_ok : checkTreeNode 11 72 8 [2,1,0,5,0,4,0,6,7,0] [] [] t29290 = true := by
  dsimp only [t29290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56995_ok,t56996_ok,t56997_ok,t56998_ok,t56999_ok]
  decide +kernel
def t29289 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t29289_ok : checkTreeNode 11 72 8 [2,1,0,5,0,4,7,6,0,0] [] [] t29289 = true := by
  decide +kernel
def t29288 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t29288_ok : checkTreeNode 11 72 8 [2,1,0,5,7,4,0,6,0,0] [] [] t29288 = true := by
  decide +kernel
def t29287 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t29287_ok : checkTreeNode 11 72 8 [2,1,7,5,0,4,0,6,0,0] [] [] t29287 = true := by
  decide +kernel
def t29286 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t29286_ok : checkTreeNode 11 72 8 [2,1,0,5,0,4,0,6,0,0] [7] [] t29286 = true := by
  decide +kernel
def t29285 : CertTree := (.branch false t56990 [(2,t56991),(4,t56992),(7,t56993),(8,t56994)])
theorem t29285_ok : checkTreeNode 11 72 8 [2,1,0,5,0,4,6,0,0,7] [] [] t29285 = true := by
  dsimp only [t29285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56990_ok,t56991_ok,t56992_ok,t56993_ok,t56994_ok]
  decide +kernel
def t29284 : CertTree := (.branch false t56985 [(2,t56986),(4,t56987),(7,t56988),(9,t56989)])
theorem t29284_ok : checkTreeNode 11 72 8 [2,1,0,5,0,4,6,0,7,0] [] [] t29284 = true := by
  dsimp only [t29284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56985_ok,t56986_ok,t56987_ok,t56988_ok,t56989_ok]
  decide +kernel
def t29283 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t29283_ok : checkTreeNode 11 72 8 [2,1,0,5,0,4,6,7,0,0] [] [] t29283 = true := by
  decide +kernel
def t29282 : CertTree := (.dual 10002 [(370,p 0x155552907128308414420834618830c2),(618,p 0x55554a41c420c2c518828c2),(308,p 0xaaa4a10),(741,p 0xaaa4210),(617,p 0xaa64210),(679,p 0x2a4a52)] [])
theorem t29282_ok : checkTreeNode 11 72 8 [2,1,0,5,7,4,6,0,0,0] [] [] t29282 = true := by
  decide +kernel
def t29281 : CertTree := (.conflictDup 0 3 5 7)
theorem t29281_ok : checkTreeNode 11 72 8 [2,1,7,5,0,4,6,0,0,0] [] [] t29281 = true := by
  decide +kernel
def t29280 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290622394834518828c2),(2,p 0x2aaaa520e21061e31482c418820c2),(2,p 0x55529081a29481c318818c2),(1,p 0x54a4a4294a),(9,p 0x5294)] [])
theorem t29280_ok : checkTreeNode 11 72 8 [2,1,0,5,0,4,6,0,0,0] [7] [] t29280 = true := by
  decide +kernel
def t12178 : CertTree := (.branch false t29298 [(2,t29299),(4,t29300),(6,t29301),(7,t29302),(8,t29303)])
theorem t12178_ok : checkTreeNode 11 72 7 [2,1,0,5,0,4,0,0,0,6] [] [] t12178 = true := by
  dsimp only [t12178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29298_ok,t29299_ok,t29300_ok,t29301_ok,t29302_ok,t29303_ok]
  decide +kernel
def t12177 : CertTree := (.branch false t29292 [(2,t29293),(4,t29294),(6,t29295),(7,t29296),(9,t29297)])
theorem t12177_ok : checkTreeNode 11 72 7 [2,1,0,5,0,4,0,0,6,0] [] [] t12177 = true := by
  dsimp only [t12177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29292_ok,t29293_ok,t29294_ok,t29295_ok,t29296_ok,t29297_ok]
  decide +kernel
def t12176 : CertTree := (.branch false t29286 [(2,t29287),(4,t29288),(6,t29289),(8,t29290),(9,t29291)])
theorem t12176_ok : checkTreeNode 11 72 7 [2,1,0,5,0,4,0,6,0,0] [] [] t12176 = true := by
  dsimp only [t12176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29286_ok,t29287_ok,t29288_ok,t29289_ok,t29290_ok,t29291_ok]
  decide +kernel
def t12175 : CertTree := (.branch false t29280 [(2,t29281),(4,t29282),(7,t29283),(8,t29284),(9,t29285)])
theorem t12175_ok : checkTreeNode 11 72 7 [2,1,0,5,0,4,6,0,0,0] [] [] t12175 = true := by
  dsimp only [t12175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29280_ok,t29281_ok,t29282_ok,t29283_ok,t29284_ok,t29285_ok]
  decide +kernel
def t12174 : CertTree := (.dual 9998 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2a9a239ce),(833,p 0xaa64210),(2500,p 0x2a4a52)] [])
theorem t12174_ok : checkTreeNode 11 72 7 [2,1,0,5,6,4,0,0,0,0] [] [] t12174 = true := by
  decide +kernel
def t12173 : CertTree := (.dual 30 [(1,p 0x2aaaaa9473111ca40c51852882942),(2,p 0xaaaaaa41cc3c62902946),(2,p 0x55554f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t12173_ok : checkTreeNode 11 72 7 [2,1,6,5,0,4,0,0,0,0] [] [] t12173 = true := by
  decide +kernel
def t12172 : CertTree := (.dual 30 [(1,p 0x55555528e622394834518828c2),(2,p 0x55555520e61e31482c418820c2),(2,p 0x55554f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t12172_ok : checkTreeNode 11 72 7 [2,1,0,5,0,4,0,0,0,0] [6] [] t12172 = true := by
  decide +kernel
def t3820 : CertTree := (.branch false t12172 [(2,t12173),(4,t12174),(6,t12175),(7,t12176),(8,t12177),(9,t12178)])
theorem t3820_ok : checkTreeNode 11 72 6 [2,1,0,5,0,4,0,0,0,0] [] [] t3820 = true := by
  dsimp only [t3820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12172_ok,t12173_ok,t12174_ok,t12175_ok,t12176_ok,t12177_ok,t12178_ok]
  decide +kernel
def t3819 : CertTree := (.dual 10002 [(1429,p 0x5554d11ce61a58841842082102),(2857,p 0x55344f1ce6162108),(2857,p 0x154c8420294a)] [])
theorem t3819_ok : checkTreeNode 11 72 6 [2,1,5,0,0,4,0,0,0,0] [] [] t3819 = true := by
  decide +kernel
def t3818 : CertTree := (.dual 30 [(1,p 0xaaaaaa51cc44f34518828c2),(2,p 0xaaaaaa41cc3cd2c418820c2),(2,p 0xaaaa9e39cc34b1c318818c2),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t3818_ok : checkTreeNode 11 72 6 [2,1,0,0,0,4,0,0,0,0] [5] [] t3818 = true := by
  decide +kernel
end Pure11L72
