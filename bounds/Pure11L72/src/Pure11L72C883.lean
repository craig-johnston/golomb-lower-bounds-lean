import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227881 : CertTree := (.conflictDup 2 4 7 10)
theorem t227881_ok : checkTreeNode 11 72 16 [4,1,12,11,9,7,3,15,6,2] [14] [] t227881 = true := by
  decide +kernel
def t227880 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227880_ok : checkTreeNode 11 72 16 [4,1,12,11,9,7,3,0,6,2] [15,14] [] t227880 = true := by
  decide +kernel
def t227879 : CertTree := (.conflictDup 2 4 6 9)
theorem t227879_ok : checkTreeNode 11 72 16 [4,1,13,11,9,7,3,15,6,2] [12] [] t227879 = true := by
  decide +kernel
def t227878 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227878_ok : checkTreeNode 11 72 16 [4,1,13,11,9,7,3,0,6,2] [15,12] [] t227878 = true := by
  decide +kernel
def t224670 : CertTree := (.conflictDup 3 5 7 9)
theorem t224670_ok : checkTreeNode 11 72 15 [4,1,12,11,9,7,3,14,6,2] [] [] t224670 = true := by
  decide +kernel
def t224669 : CertTree := (.branch false t227880 [(7,t227881)])
theorem t224669_ok : checkTreeNode 11 72 15 [4,1,12,11,9,7,3,0,6,2] [14] [] t224669 = true := by
  dsimp only [t224669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227880_ok,t227881_ok]
  decide +kernel
def t224668 : CertTree := (.branch false t227878 [(7,t227879)])
theorem t224668_ok : checkTreeNode 11 72 15 [4,1,13,11,9,7,3,0,6,2] [12] [] t224668 = true := by
  dsimp only [t224668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227878_ok,t227879_ok]
  decide +kernel
def t224667 : CertTree := (.conflictDup 3 5 7 9)
theorem t224667_ok : checkTreeNode 11 72 15 [4,1,10,13,7,9,3,14,6,2] [] [] t224667 = true := by
  decide +kernel
def t224666 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t224666_ok : checkTreeNode 11 72 15 [4,1,10,13,7,9,3,0,6,2] [14] [] t224666 = true := by
  decide +kernel
def t217429 : CertTree := (.conflictDup 4 6 7 10)
theorem t217429_ok : checkTreeNode 11 72 14 [4,1,6,0,10,8,9,3,13,2] [] [] t217429 = true := by
  decide +kernel
def t217428 : CertTree := (.conflictDup 1 4 5 8)
theorem t217428_ok : checkTreeNode 11 72 14 [4,1,6,13,10,8,9,3,0,2] [] [] t217428 = true := by
  decide +kernel
def t217427 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t217427_ok : checkTreeNode 11 72 14 [4,1,6,0,10,8,9,3,0,2] [13] [] t217427 = true := by
  decide +kernel
def t217426 : CertTree := (.conflictDup 4 6 7 10)
theorem t217426_ok : checkTreeNode 11 72 14 [4,1,6,0,8,10,9,3,13,2] [] [] t217426 = true := by
  decide +kernel
def t217425 : CertTree := (.conflictDup 2 4 5 7)
theorem t217425_ok : checkTreeNode 11 72 14 [4,1,6,13,8,10,9,3,0,2] [] [] t217425 = true := by
  decide +kernel
def t217424 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t217424_ok : checkTreeNode 11 72 14 [4,1,6,0,8,10,9,3,0,2] [13] [] t217424 = true := by
  decide +kernel
def t217370 : CertTree := (.branch false t224669 [(7,t224670)])
theorem t217370_ok : checkTreeNode 11 72 14 [4,1,12,11,9,7,3,0,6,2] [] [] t217370 = true := by
  dsimp only [t217370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224669_ok,t224670_ok]
  decide +kernel
def t217369 : CertTree := (.conflictDup 4 7 7 9)
theorem t217369_ok : checkTreeNode 11 72 14 [4,1,0,11,9,7,3,13,6,2] [12] [] t217369 = true := by
  decide +kernel
def t217368 : CertTree := (.advance 1 3 t224668)
theorem t217368_ok : checkTreeNode 11 72 14 [4,1,13,11,9,7,3,0,6,2] [12] [] t217368 = true := by
  dsimp only [t217368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224668_ok]
  decide +kernel
def t217367 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t217367_ok : checkTreeNode 11 72 14 [4,1,0,11,9,7,3,0,6,2] [13,12] [] t217367 = true := by
  decide +kernel
def t217366 : CertTree := (.conflictDup 1 4 7 10)
theorem t217366_ok : checkTreeNode 11 72 14 [4,1,11,9,0,7,3,13,6,2] [] [] t217366 = true := by
  decide +kernel
def t217365 : CertTree := (.conflictDup 2 4 4 6)
theorem t217365_ok : checkTreeNode 11 72 14 [4,1,11,9,13,7,3,0,6,2] [] [] t217365 = true := by
  decide +kernel
def t217364 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t217364_ok : checkTreeNode 11 72 14 [4,1,11,9,0,7,3,0,6,2] [13] [] t217364 = true := by
  decide +kernel
def t217363 : CertTree := (.conflictDup 4 7 7 9)
theorem t217363_ok : checkTreeNode 11 72 14 [4,1,0,10,7,9,3,13,6,2] [11] [] t217363 = true := by
  decide +kernel
def t217362 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t217362_ok : checkTreeNode 11 72 14 [4,1,13,10,7,9,3,0,6,2] [11] [] t217362 = true := by
  decide +kernel
def t217361 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t217361_ok : checkTreeNode 11 72 14 [4,1,0,10,7,9,3,0,6,2] [13,11] [] t217361 = true := by
  decide +kernel
def t217360 : CertTree := (.conflictDup 4 7 7 9)
theorem t217360_ok : checkTreeNode 11 72 14 [4,1,10,0,7,9,3,13,6,2] [] [] t217360 = true := by
  decide +kernel
def t217359 : CertTree := (.branch false t224666 [(7,t224667)])
theorem t217359_ok : checkTreeNode 11 72 14 [4,1,10,13,7,9,3,0,6,2] [] [] t217359 = true := by
  dsimp only [t217359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224666_ok,t224667_ok]
  decide +kernel
def t217358 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t217358_ok : checkTreeNode 11 72 14 [4,1,10,0,7,9,3,0,6,2] [13] [] t217358 = true := by
  decide +kernel
def t217357 : CertTree := (.conflictDup 1 4 7 10)
theorem t217357_ok : checkTreeNode 11 72 14 [4,1,9,11,7,12,3,13,6,2] [] [] t217357 = true := by
  decide +kernel
def t217356 : CertTree := (.dual 6 [(1,p 0x2a520e)] [])
theorem t217356_ok : checkTreeNode 11 72 14 [4,1,9,11,7,12,3,0,6,2] [13] [] t217356 = true := by
  decide +kernel
def t217355 : CertTree := (.conflictDup 0 4 6 9)
theorem t217355_ok : checkTreeNode 11 72 14 [4,1,10,7,0,9,3,13,6,2] [] [] t217355 = true := by
  decide +kernel
def t217354 : CertTree := (.conflictDup 0 4 4 6)
theorem t217354_ok : checkTreeNode 11 72 14 [4,1,10,7,13,9,3,0,6,2] [] [] t217354 = true := by
  decide +kernel
def t217353 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t217353_ok : checkTreeNode 11 72 14 [4,1,10,7,0,9,3,0,6,2] [13] [] t217353 = true := by
  decide +kernel
def t217352 : CertTree := (.conflictDup 0 4 7 10)
theorem t217352_ok : checkTreeNode 11 72 14 [4,1,9,7,11,12,3,13,6,2] [] [] t217352 = true := by
  decide +kernel
def t217351 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t217351_ok : checkTreeNode 11 72 14 [4,1,9,7,11,12,3,0,6,2] [13] [] t217351 = true := by
  decide +kernel
def t217350 : CertTree := (.conflictDup 1 3 7 9)
theorem t217350_ok : checkTreeNode 11 72 14 [4,1,13,7,11,12,3,6,8,2] [] [] t217350 = true := by
  decide +kernel
def t217349 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217349_ok : checkTreeNode 11 72 14 [4,1,0,7,11,12,3,6,8,2] [13] [] t217349 = true := by
  decide +kernel
def t217348 : CertTree := (.conflictDup 4 6 6 10)
theorem t217348_ok : checkTreeNode 11 72 14 [4,1,0,7,13,8,3,6,10,2] [] [] t217348 = true := by
  decide +kernel
def t217347 : CertTree := (.conflictDup 0 3 7 10)
theorem t217347_ok : checkTreeNode 11 72 14 [4,1,13,7,0,8,3,6,10,2] [] [] t217347 = true := by
  decide +kernel
def t217346 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t217346_ok : checkTreeNode 11 72 14 [4,1,0,7,0,8,3,6,10,2] [13] [] t217346 = true := by
  decide +kernel
def t217345 : CertTree := (.conflictDup 3 5 7 10)
theorem t217345_ok : checkTreeNode 11 72 14 [4,1,7,11,10,0,3,6,13,2] [] [] t217345 = true := by
  decide +kernel
def t217344 : CertTree := (.conflictDup 0 4 4 6)
theorem t217344_ok : checkTreeNode 11 72 14 [4,1,7,11,10,13,3,6,0,2] [] [] t217344 = true := by
  decide +kernel
def t217343 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t217343_ok : checkTreeNode 11 72 14 [4,1,7,11,10,0,3,6,0,2] [13] [] t217343 = true := by
  decide +kernel
def t217342 : CertTree := (.conflictDup 3 5 7 10)
theorem t217342_ok : checkTreeNode 11 72 14 [4,1,7,10,11,0,3,6,13,2] [] [] t217342 = true := by
  decide +kernel
def t217341 : CertTree := (.conflictDup 0 4 5 8)
theorem t217341_ok : checkTreeNode 11 72 14 [4,1,7,10,11,13,3,6,0,2] [] [] t217341 = true := by
  decide +kernel
def t217340 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t217340_ok : checkTreeNode 11 72 14 [4,1,7,10,11,0,3,6,0,2] [13] [] t217340 = true := by
  decide +kernel
def t202748 : CertTree := (.branch false t217427 [(3,t217428),(8,t217429)])
theorem t202748_ok : checkTreeNode 11 72 13 [4,1,6,0,10,8,9,3,0,2] [] [] t202748 = true := by
  dsimp only [t202748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217427_ok,t217428_ok,t217429_ok]
  decide +kernel
def t202747 : CertTree := (.conflictDup 4 6 7 10)
theorem t202747_ok : checkTreeNode 11 72 13 [4,1,6,0,9,8,10,3,12,2] [] [] t202747 = true := by
  decide +kernel
def t202746 : CertTree := (.conflictDup 3 5 5 8)
theorem t202746_ok : checkTreeNode 11 72 13 [4,1,6,12,9,8,10,3,0,2] [] [] t202746 = true := by
  decide +kernel
def t202745 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t202745_ok : checkTreeNode 11 72 13 [4,1,6,0,9,8,10,3,0,2] [12] [] t202745 = true := by
  decide +kernel
def t202744 : CertTree := (.branch false t217424 [(3,t217425),(8,t217426)])
theorem t202744_ok : checkTreeNode 11 72 13 [4,1,6,0,8,10,9,3,0,2] [] [] t202744 = true := by
  dsimp only [t202744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217424_ok,t217425_ok,t217426_ok]
  decide +kernel
def t202743 : CertTree := (.conflictDup 4 6 7 10)
theorem t202743_ok : checkTreeNode 11 72 13 [4,1,6,0,8,9,10,3,12,2] [] [] t202743 = true := by
  decide +kernel
def t202742 : CertTree := (.conflictDup 1 4 5 7)
theorem t202742_ok : checkTreeNode 11 72 13 [4,1,6,12,8,9,10,3,0,2] [] [] t202742 = true := by
  decide +kernel
def t202741 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t202741_ok : checkTreeNode 11 72 13 [4,1,6,0,8,9,10,3,0,2] [12] [] t202741 = true := by
  decide +kernel
def t202634 : CertTree := (.conflictDup 3 5 7 10)
theorem t202634_ok : checkTreeNode 11 72 13 [4,1,0,11,9,7,3,12,6,2] [] [] t202634 = true := by
  decide +kernel
def t202633 : CertTree := (.advance 1 3 t217370)
theorem t202633_ok : checkTreeNode 11 72 13 [4,1,12,11,9,7,3,0,6,2] [] [] t202633 = true := by
  dsimp only [t202633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217370_ok]
  decide +kernel
def t202632 : CertTree := (.branch false t217367 [(2,t217368),(7,t217369)])
theorem t202632_ok : checkTreeNode 11 72 13 [4,1,0,11,9,7,3,0,6,2] [12] [] t202632 = true := by
  dsimp only [t202632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217367_ok,t217368_ok,t217369_ok]
  decide +kernel
def t202631 : CertTree := (.conflictDup 4 6 7 10)
theorem t202631_ok : checkTreeNode 11 72 13 [4,1,0,9,12,7,3,11,6,2] [] [] t202631 = true := by
  decide +kernel
def t202630 : CertTree := (.conflictDup 0 3 7 9)
theorem t202630_ok : checkTreeNode 11 72 13 [4,1,12,9,0,7,3,11,6,2] [] [] t202630 = true := by
  decide +kernel
def t202629 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202629_ok : checkTreeNode 11 72 13 [4,1,0,9,0,7,3,11,6,2] [12] [] t202629 = true := by
  decide +kernel
def t202628 : CertTree := (.conflictDup 3 5 7 10)
theorem t202628_ok : checkTreeNode 11 72 13 [4,1,0,9,11,7,3,12,6,2] [] [] t202628 = true := by
  decide +kernel
def t202627 : CertTree := (.conflictDup 2 4 4 7)
theorem t202627_ok : checkTreeNode 11 72 13 [4,1,12,9,11,7,3,0,6,2] [] [] t202627 = true := by
  decide +kernel
def t202626 : CertTree := (.dual 9998 [(833,p 0x54a41c520c24418820c2),(2500,p 0x21080e18c4)] [])
theorem t202626_ok : checkTreeNode 11 72 13 [4,1,0,9,11,7,3,0,6,2] [12] [] t202626 = true := by
  decide +kernel
def t202625 : CertTree := (.branch false t217364 [(4,t217365),(7,t217366)])
theorem t202625_ok : checkTreeNode 11 72 13 [4,1,11,9,0,7,3,0,6,2] [] [] t202625 = true := by
  dsimp only [t202625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217364_ok,t217365_ok,t217366_ok]
  decide +kernel
def t202624 : CertTree := (.branch false t217361 [(2,t217362),(7,t217363)])
theorem t202624_ok : checkTreeNode 11 72 13 [4,1,0,10,7,9,3,0,6,2] [11] [] t202624 = true := by
  dsimp only [t202624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217361_ok,t217362_ok,t217363_ok]
  decide +kernel
def t202623 : CertTree := (.branch false t217358 [(3,t217359),(7,t217360)])
theorem t202623_ok : checkTreeNode 11 72 13 [4,1,10,0,7,9,3,0,6,2] [] [] t202623 = true := by
  dsimp only [t202623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217358_ok,t217359_ok,t217360_ok]
  decide +kernel
def t202622 : CertTree := (.conflictDup 1 4 7 10)
theorem t202622_ok : checkTreeNode 11 72 13 [4,1,10,9,7,0,3,12,6,2] [] [] t202622 = true := by
  decide +kernel
def t202621 : CertTree := (.conflictDup 0 3 5 7)
theorem t202621_ok : checkTreeNode 11 72 13 [4,1,10,9,7,12,3,0,6,2] [] [] t202621 = true := by
  decide +kernel
def t202620 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t202620_ok : checkTreeNode 11 72 13 [4,1,10,9,7,0,3,0,6,2] [12] [] t202620 = true := by
  decide +kernel
def t202619 : CertTree := (.conflictDup 2 4 7 10)
theorem t202619_ok : checkTreeNode 11 72 13 [4,1,9,11,7,0,3,12,6,2] [] [] t202619 = true := by
  decide +kernel
def t202618 : CertTree := (.branch false t217356 [(7,t217357)])
theorem t202618_ok : checkTreeNode 11 72 13 [4,1,9,11,7,12,3,0,6,2] [] [] t202618 = true := by
  dsimp only [t202618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217356_ok,t217357_ok]
  decide +kernel
def t202617 : CertTree := (.dual 9998 [(667,p 0x2a520e4c73143988),(666,p 0x2a520e4473143988)] [])
theorem t202617_ok : checkTreeNode 11 72 13 [4,1,9,11,7,0,3,0,6,2] [12] [] t202617 = true := by
  decide +kernel
def t202616 : CertTree := (.branch false t217353 [(4,t217354),(7,t217355)])
theorem t202616_ok : checkTreeNode 11 72 13 [4,1,10,7,0,9,3,0,6,2] [] [] t202616 = true := by
  dsimp only [t202616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217353_ok,t217354_ok,t217355_ok]
  decide +kernel
def t202615 : CertTree := (.conflictDup 1 4 7 9)
theorem t202615_ok : checkTreeNode 11 72 13 [4,1,10,7,9,0,3,12,6,2] [] [] t202615 = true := by
  decide +kernel
def t202614 : CertTree := (.conflictDup 0 3 5 7)
theorem t202614_ok : checkTreeNode 11 72 13 [4,1,10,7,9,12,3,0,6,2] [] [] t202614 = true := by
  decide +kernel
def t202613 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t202613_ok : checkTreeNode 11 72 13 [4,1,10,7,9,0,3,0,6,2] [12] [] t202613 = true := by
  decide +kernel
def t202612 : CertTree := (.conflictDup 3 5 7 9)
theorem t202612_ok : checkTreeNode 11 72 13 [4,1,9,7,11,0,3,12,6,2] [] [] t202612 = true := by
  decide +kernel
def t202611 : CertTree := (.branch false t217351 [(7,t217352)])
theorem t202611_ok : checkTreeNode 11 72 13 [4,1,9,7,11,12,3,0,6,2] [] [] t202611 = true := by
  dsimp only [t202611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217351_ok,t217352_ok]
  decide +kernel
def t202610 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t202610_ok : checkTreeNode 11 72 13 [4,1,9,7,11,0,3,0,6,2] [12] [] t202610 = true := by
  decide +kernel
def t202609 : CertTree := (.conflictDup 4 7 7 9)
theorem t202609_ok : checkTreeNode 11 72 13 [4,1,0,11,8,7,3,6,12,2] [] [] t202609 = true := by
  decide +kernel
def t202608 : CertTree := (.conflictDup 1 4 4 8)
theorem t202608_ok : checkTreeNode 11 72 13 [4,1,12,11,8,7,3,6,0,2] [] [] t202608 = true := by
  decide +kernel
def t202607 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202607_ok : checkTreeNode 11 72 13 [4,1,0,11,8,7,3,6,0,2] [12] [] t202607 = true := by
  decide +kernel
def t202606 : CertTree := (.conflictDup 4 6 7 9)
theorem t202606_ok : checkTreeNode 11 72 13 [4,1,0,8,11,7,3,6,12,2] [] [] t202606 = true := by
  decide +kernel
def t202605 : CertTree := (.conflictDup 1 4 4 7)
theorem t202605_ok : checkTreeNode 11 72 13 [4,1,12,8,11,7,3,6,0,2] [] [] t202605 = true := by
  decide +kernel
def t202604 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202604_ok : checkTreeNode 11 72 13 [4,1,0,8,11,7,3,6,0,2] [12] [] t202604 = true := by
  decide +kernel
def t202603 : CertTree := (.conflictDup 4 6 6 10)
theorem t202603_ok : checkTreeNode 11 72 13 [4,1,0,11,7,12,3,6,8,2] [] [] t202603 = true := by
  decide +kernel
def t202602 : CertTree := (.conflictDup 0 3 6 9)
theorem t202602_ok : checkTreeNode 11 72 13 [4,1,12,11,7,0,3,6,8,2] [] [] t202602 = true := by
  decide +kernel
def t202601 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202601_ok : checkTreeNode 11 72 13 [4,1,0,11,7,0,3,6,8,2] [12] [] t202601 = true := by
  decide +kernel
def t202600 : CertTree := (.branch false t217349 [(2,t217350)])
theorem t202600_ok : checkTreeNode 11 72 13 [4,1,0,7,11,12,3,6,8,2] [] [] t202600 = true := by
  dsimp only [t202600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217349_ok,t217350_ok]
  decide +kernel
def t202599 : CertTree := (.conflictDup 2 4 6 10)
theorem t202599_ok : checkTreeNode 11 72 13 [4,1,12,7,11,0,3,6,8,2] [] [] t202599 = true := by
  decide +kernel
def t202598 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202598_ok : checkTreeNode 11 72 13 [4,1,0,7,11,0,3,6,8,2] [12] [] t202598 = true := by
  decide +kernel
def t202597 : CertTree := (.branch false t217346 [(2,t217347),(4,t217348)])
theorem t202597_ok : checkTreeNode 11 72 13 [4,1,0,7,0,8,3,6,10,2] [] [] t202597 = true := by
  dsimp only [t202597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217346_ok,t217347_ok,t217348_ok]
  decide +kernel
def t202596 : CertTree := (.branch false t217343 [(5,t217344),(8,t217345)])
theorem t202596_ok : checkTreeNode 11 72 13 [4,1,7,11,10,0,3,6,0,2] [] [] t202596 = true := by
  dsimp only [t202596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217343_ok,t217344_ok,t217345_ok]
  decide +kernel
def t202595 : CertTree := (.branch false t217340 [(5,t217341),(8,t217342)])
theorem t202595_ok : checkTreeNode 11 72 13 [4,1,7,10,11,0,3,6,0,2] [] [] t202595 = true := by
  dsimp only [t202595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217340_ok,t217341_ok,t217342_ok]
  decide +kernel
def t176462 : CertTree := (.advance 6 8 t202748)
theorem t176462_ok : checkTreeNode 11 72 12 [4,1,6,0,10,8,9,3,0,2] [] [] t176462 = true := by
  dsimp only [t176462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202748_ok]
  decide +kernel
def t176461 : CertTree := (.branch false t202745 [(3,t202746),(8,t202747)])
theorem t176461_ok : checkTreeNode 11 72 12 [4,1,6,0,9,8,10,3,0,2] [] [] t176461 = true := by
  dsimp only [t176461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202745_ok,t202746_ok,t202747_ok]
  decide +kernel
def t176460 : CertTree := (.advance 6 8 t202744)
theorem t176460_ok : checkTreeNode 11 72 12 [4,1,6,0,8,10,9,3,0,2] [] [] t176460 = true := by
  dsimp only [t176460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202744_ok]
  decide +kernel
def t176459 : CertTree := (.branch false t202741 [(3,t202742),(8,t202743)])
theorem t176459_ok : checkTreeNode 11 72 12 [4,1,6,0,8,9,10,3,0,2] [] [] t176459 = true := by
  dsimp only [t176459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202741_ok,t202742_ok,t202743_ok]
  decide +kernel
def t176330 : CertTree := (.conflictDup 4 7 7 10)
theorem t176330_ok : checkTreeNode 11 72 12 [4,1,0,0,9,7,3,11,6,2] [] [] t176330 = true := by
  decide +kernel
def t176329 : CertTree := (.branch false t202632 [(2,t202633),(7,t202634)])
theorem t176329_ok : checkTreeNode 11 72 12 [4,1,0,11,9,7,3,0,6,2] [] [] t176329 = true := by
  dsimp only [t176329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202632_ok,t202633_ok,t202634_ok]
  decide +kernel
def t176328 : CertTree := (.conflictDup 0 3 4 6)
theorem t176328_ok : checkTreeNode 11 72 12 [4,1,11,0,9,7,3,0,6,2] [] [] t176328 = true := by
  decide +kernel
def t176327 : CertTree := (.dual 9 [(1,p 0x15290710830b24418818c2),(2,p 0x842048e18c4)] [])
theorem t176327_ok : checkTreeNode 11 72 12 [4,1,0,0,9,7,3,0,6,2] [11] [] t176327 = true := by
  decide +kernel
def t176326 : CertTree := (.branch false t202629 [(2,t202630),(4,t202631)])
theorem t176326_ok : checkTreeNode 11 72 12 [4,1,0,9,0,7,3,11,6,2] [] [] t176326 = true := by
  dsimp only [t176326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202629_ok,t202630_ok,t202631_ok]
  decide +kernel
def t176325 : CertTree := (.branch false t202626 [(2,t202627),(7,t202628)])
theorem t176325_ok : checkTreeNode 11 72 12 [4,1,0,9,11,7,3,0,6,2] [] [] t176325 = true := by
  dsimp only [t176325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202626_ok,t202627_ok,t202628_ok]
  decide +kernel
def t176324 : CertTree := (.advance 1 3 t202625)
theorem t176324_ok : checkTreeNode 11 72 12 [4,1,11,9,0,7,3,0,6,2] [] [] t176324 = true := by
  dsimp only [t176324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202625_ok]
  decide +kernel
def t176323 : CertTree := (.dual 10 [(1,p 0x2a520e25061e394824418820c2),(2,p 0x421018a50e18c4)] [])
theorem t176323_ok : checkTreeNode 11 72 12 [4,1,0,9,0,7,3,0,6,2] [11] [] t176323 = true := by
  decide +kernel
def t176322 : CertTree := (.conflictDup 4 7 7 10)
theorem t176322_ok : checkTreeNode 11 72 12 [4,1,0,10,7,9,3,11,6,2] [] [] t176322 = true := by
  decide +kernel
def t176321 : CertTree := (.conflictDup 1 3 5 7)
theorem t176321_ok : checkTreeNode 11 72 12 [4,1,11,10,7,9,3,0,6,2] [] [] t176321 = true := by
  decide +kernel
def t176320 : CertTree := (.advance 5 7 t202624)
theorem t176320_ok : checkTreeNode 11 72 12 [4,1,0,10,7,9,3,0,6,2] [11] [] t176320 = true := by
  dsimp only [t176320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202624_ok]
  decide +kernel
def t176319 : CertTree := (.advance 5 7 t202623)
theorem t176319_ok : checkTreeNode 11 72 12 [4,1,10,0,7,9,3,0,6,2] [] [] t176319 = true := by
  dsimp only [t176319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202623_ok]
  decide +kernel
def t176318 : CertTree := (.conflictDup 4 6 7 9)
theorem t176318_ok : checkTreeNode 11 72 12 [4,1,0,9,7,10,3,11,6,2] [] [] t176318 = true := by
  decide +kernel
def t176317 : CertTree := (.conflictDup 2 4 4 7)
theorem t176317_ok : checkTreeNode 11 72 12 [4,1,11,9,7,10,3,0,6,2] [] [] t176317 = true := by
  decide +kernel
def t176316 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t176316_ok : checkTreeNode 11 72 12 [4,1,0,9,7,10,3,0,6,2] [11] [] t176316 = true := by
  decide +kernel
def t176315 : CertTree := (.branch false t202620 [(5,t202621),(7,t202622)])
theorem t176315_ok : checkTreeNode 11 72 12 [4,1,10,9,7,0,3,0,6,2] [] [] t176315 = true := by
  dsimp only [t176315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202620_ok,t202621_ok,t202622_ok]
  decide +kernel
def t176314 : CertTree := (.conflictDup 0 3 6 8)
theorem t176314_ok : checkTreeNode 11 72 12 [4,1,9,0,7,0,3,11,6,2] [] [] t176314 = true := by
  decide +kernel
def t176313 : CertTree := (.conflictDup 0 3 5 7)
theorem t176313_ok : checkTreeNode 11 72 12 [4,1,9,0,7,11,3,0,6,2] [] [] t176313 = true := by
  decide +kernel
def t176312 : CertTree := (.branch false t202617 [(5,t202618),(7,t202619)])
theorem t176312_ok : checkTreeNode 11 72 12 [4,1,9,11,7,0,3,0,6,2] [] [] t176312 = true := by
  dsimp only [t176312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202617_ok,t202618_ok,t202619_ok]
  decide +kernel
def t176311 : CertTree := (.dual 7 [(1,p 0x2a520e44731468a41842082102)] [])
theorem t176311_ok : checkTreeNode 11 72 12 [4,1,9,0,7,0,3,0,6,2] [11] [] t176311 = true := by
  decide +kernel
def t176310 : CertTree := (.conflictDup 3 5 6 9)
theorem t176310_ok : checkTreeNode 11 72 12 [4,1,0,7,11,10,3,9,6,2] [] [] t176310 = true := by
  decide +kernel
def t176309 : CertTree := (.conflictDup 2 4 6 9)
theorem t176309_ok : checkTreeNode 11 72 12 [4,1,11,7,0,10,3,9,6,2] [] [] t176309 = true := by
  decide +kernel
def t176308 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t176308_ok : checkTreeNode 11 72 12 [4,1,0,7,0,10,3,9,6,2] [11] [] t176308 = true := by
  decide +kernel
def t176307 : CertTree := (.conflictDup 3 5 7 10)
theorem t176307_ok : checkTreeNode 11 72 12 [4,1,0,7,11,9,3,10,6,2] [] [] t176307 = true := by
  decide +kernel
def t176306 : CertTree := (.conflictDup 2 4 7 10)
theorem t176306_ok : checkTreeNode 11 72 12 [4,1,11,7,0,9,3,10,6,2] [] [] t176306 = true := by
  decide +kernel
def t176305 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t176305_ok : checkTreeNode 11 72 12 [4,1,0,7,0,9,3,10,6,2] [11] [] t176305 = true := by
  decide +kernel
def t176304 : CertTree := (.conflictDup 4 6 7 10)
theorem t176304_ok : checkTreeNode 11 72 12 [4,1,0,7,10,9,3,11,6,2] [] [] t176304 = true := by
  decide +kernel
def t176303 : CertTree := (.conflictDup 1 3 5 7)
theorem t176303_ok : checkTreeNode 11 72 12 [4,1,11,7,10,9,3,0,6,2] [] [] t176303 = true := by
  decide +kernel
def t176302 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t176302_ok : checkTreeNode 11 72 12 [4,1,0,7,10,9,3,0,6,2] [11] [] t176302 = true := by
  decide +kernel
def t176301 : CertTree := (.advance 5 7 t202616)
theorem t176301_ok : checkTreeNode 11 72 12 [4,1,10,7,0,9,3,0,6,2] [] [] t176301 = true := by
  dsimp only [t176301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202616_ok]
  decide +kernel
def t176300 : CertTree := (.conflictDup 4 6 7 10)
theorem t176300_ok : checkTreeNode 11 72 12 [4,1,0,7,9,10,3,11,6,2] [] [] t176300 = true := by
  decide +kernel
def t176299 : CertTree := (.conflictDup 1 4 4 6)
theorem t176299_ok : checkTreeNode 11 72 12 [4,1,11,7,9,10,3,0,6,2] [] [] t176299 = true := by
  decide +kernel
def t176298 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t176298_ok : checkTreeNode 11 72 12 [4,1,0,7,9,10,3,0,6,2] [11] [] t176298 = true := by
  decide +kernel
def t176297 : CertTree := (.branch false t202613 [(5,t202614),(7,t202615)])
theorem t176297_ok : checkTreeNode 11 72 12 [4,1,10,7,9,0,3,0,6,2] [] [] t176297 = true := by
  dsimp only [t176297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202613_ok,t202614_ok,t202615_ok]
  decide +kernel
def t176296 : CertTree := (.conflictDup 1 4 7 9)
theorem t176296_ok : checkTreeNode 11 72 12 [4,1,9,7,0,0,3,11,6,2] [] [] t176296 = true := by
  decide +kernel
def t176295 : CertTree := (.conflictDup 0 3 5 7)
theorem t176295_ok : checkTreeNode 11 72 12 [4,1,9,7,0,11,3,0,6,2] [] [] t176295 = true := by
  decide +kernel
def t176294 : CertTree := (.branch false t202610 [(5,t202611),(7,t202612)])
theorem t176294_ok : checkTreeNode 11 72 12 [4,1,9,7,11,0,3,0,6,2] [] [] t176294 = true := by
  dsimp only [t176294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202610_ok,t202611_ok,t202612_ok]
  decide +kernel
def t176293 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t176293_ok : checkTreeNode 11 72 12 [4,1,9,7,0,0,3,0,6,2] [11] [] t176293 = true := by
  decide +kernel
def t176292 : CertTree := (.dual 10002 [(1429,p 0xf24418818c2),(1428,p 0x48e18c4)] [])
theorem t176292_ok : checkTreeNode 11 72 12 [4,1,0,0,8,7,3,6,11,2] [] [] t176292 = true := by
  decide +kernel
def t176291 : CertTree := (.branch false t202607 [(2,t202608),(8,t202609)])
theorem t176291_ok : checkTreeNode 11 72 12 [4,1,0,11,8,7,3,6,0,2] [] [] t176291 = true := by
  dsimp only [t176291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202607_ok,t202608_ok,t202609_ok]
  decide +kernel
def t176290 : CertTree := (.conflictDup 0 3 5 8)
theorem t176290_ok : checkTreeNode 11 72 12 [4,1,11,0,8,7,3,6,0,2] [] [] t176290 = true := by
  decide +kernel
def t176289 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t176289_ok : checkTreeNode 11 72 12 [4,1,0,0,8,7,3,6,0,2] [11] [] t176289 = true := by
  decide +kernel
def t176288 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t176288_ok : checkTreeNode 11 72 12 [4,1,0,8,0,7,3,6,11,2] [] [] t176288 = true := by
  decide +kernel
def t176287 : CertTree := (.branch false t202604 [(2,t202605),(8,t202606)])
theorem t176287_ok : checkTreeNode 11 72 12 [4,1,0,8,11,7,3,6,0,2] [] [] t176287 = true := by
  dsimp only [t176287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202604_ok,t202605_ok,t202606_ok]
  decide +kernel
def t176286 : CertTree := (.conflictDup 0 3 5 8)
theorem t176286_ok : checkTreeNode 11 72 12 [4,1,11,8,0,7,3,6,0,2] [] [] t176286 = true := by
  decide +kernel
def t176285 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t176285_ok : checkTreeNode 11 72 12 [4,1,0,8,0,7,3,6,0,2] [11] [] t176285 = true := by
  decide +kernel
def t176284 : CertTree := (.conflictDup 5 7 7 9)
theorem t176284_ok : checkTreeNode 11 72 12 [4,1,0,0,7,11,3,6,8,2] [] [] t176284 = true := by
  decide +kernel
def t176283 : CertTree := (.branch false t202601 [(2,t202602),(5,t202603)])
theorem t176283_ok : checkTreeNode 11 72 12 [4,1,0,11,7,0,3,6,8,2] [] [] t176283 = true := by
  dsimp only [t176283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202601_ok,t202602_ok,t202603_ok]
  decide +kernel
def t176282 : CertTree := (.conflictDup 0 3 7 10)
theorem t176282_ok : checkTreeNode 11 72 12 [4,1,11,0,7,0,3,6,8,2] [] [] t176282 = true := by
  decide +kernel
def t176281 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t176281_ok : checkTreeNode 11 72 12 [4,1,0,0,7,0,3,6,8,2] [11] [] t176281 = true := by
  decide +kernel
def t176280 : CertTree := (.conflictDup 4 6 7 10)
theorem t176280_ok : checkTreeNode 11 72 12 [4,1,0,8,7,11,3,6,10,2] [] [] t176280 = true := by
  decide +kernel
def t176279 : CertTree := (.conflictDup 1 3 8 10)
theorem t176279_ok : checkTreeNode 11 72 12 [4,1,11,8,7,0,3,6,10,2] [] [] t176279 = true := by
  decide +kernel
def t176278 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t176278_ok : checkTreeNode 11 72 12 [4,1,0,8,7,0,3,6,10,2] [11] [] t176278 = true := by
  decide +kernel
def t176277 : CertTree := (.conflictDup 5 7 8 10)
theorem t176277_ok : checkTreeNode 11 72 12 [4,1,0,8,7,10,3,6,11,2] [] [] t176277 = true := by
  decide +kernel
def t176276 : CertTree := (.conflictDup 2 4 5 8)
theorem t176276_ok : checkTreeNode 11 72 12 [4,1,11,8,7,10,3,6,0,2] [] [] t176276 = true := by
  decide +kernel
def t176275 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t176275_ok : checkTreeNode 11 72 12 [4,1,0,8,7,10,3,6,0,2] [11] [] t176275 = true := by
  decide +kernel
def t176274 : CertTree := (.conflictDup 5 7 7 9)
theorem t176274_ok : checkTreeNode 11 72 12 [4,1,0,7,0,11,3,6,8,2] [] [] t176274 = true := by
  decide +kernel
def t176273 : CertTree := (.branch false t202598 [(2,t202599),(5,t202600)])
theorem t176273_ok : checkTreeNode 11 72 12 [4,1,0,7,11,0,3,6,8,2] [] [] t176273 = true := by
  dsimp only [t176273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202598_ok,t202599_ok,t202600_ok]
  decide +kernel
def t176272 : CertTree := (.conflictDup 0 3 7 10)
theorem t176272_ok : checkTreeNode 11 72 12 [4,1,11,7,0,0,3,6,8,2] [] [] t176272 = true := by
  decide +kernel
def t176271 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t176271_ok : checkTreeNode 11 72 12 [4,1,0,7,0,0,3,6,8,2] [11] [] t176271 = true := by
  decide +kernel
def t176270 : CertTree := (.advance 8 10 t202597)
theorem t176270_ok : checkTreeNode 11 72 12 [4,1,0,7,0,8,3,6,10,2] [] [] t176270 = true := by
  dsimp only [t176270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202597_ok]
  decide +kernel
def t176269 : CertTree := (.conflictDup 4 6 6 9)
theorem t176269_ok : checkTreeNode 11 72 12 [4,1,0,7,8,11,3,6,10,2] [] [] t176269 = true := by
  decide +kernel
def t176268 : CertTree := (.conflictDup 1 3 8 10)
theorem t176268_ok : checkTreeNode 11 72 12 [4,1,11,7,8,0,3,6,10,2] [] [] t176268 = true := by
  decide +kernel
def t176267 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t176267_ok : checkTreeNode 11 72 12 [4,1,0,7,8,0,3,6,10,2] [11] [] t176267 = true := by
  decide +kernel
def t176266 : CertTree := (.conflictDup 5 7 8 10)
theorem t176266_ok : checkTreeNode 11 72 12 [4,1,0,7,8,10,3,6,11,2] [] [] t176266 = true := by
  decide +kernel
def t176265 : CertTree := (.conflictDup 1 4 5 8)
theorem t176265_ok : checkTreeNode 11 72 12 [4,1,11,7,8,10,3,6,0,2] [] [] t176265 = true := by
  decide +kernel
def t176264 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t176264_ok : checkTreeNode 11 72 12 [4,1,0,7,8,10,3,6,0,2] [11] [] t176264 = true := by
  decide +kernel
def t176263 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t176263_ok : checkTreeNode 11 72 12 [4,1,7,0,10,0,3,6,11,2] [] [] t176263 = true := by
  decide +kernel
def t176262 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t176262_ok : checkTreeNode 11 72 12 [4,1,7,0,10,11,3,6,0,2] [] [] t176262 = true := by
  decide +kernel
def t176261 : CertTree := (.advance 0 3 t202596)
theorem t176261_ok : checkTreeNode 11 72 12 [4,1,7,11,10,0,3,6,0,2] [] [] t176261 = true := by
  dsimp only [t176261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202596_ok]
  decide +kernel
def t176260 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t176260_ok : checkTreeNode 11 72 12 [4,1,7,0,10,0,3,6,0,2] [11] [] t176260 = true := by
  decide +kernel
def t176259 : CertTree := (.conflictDup 2 4 7 9)
theorem t176259_ok : checkTreeNode 11 72 12 [4,1,7,10,0,0,3,6,11,2] [] [] t176259 = true := by
  decide +kernel
def t176258 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t176258_ok : checkTreeNode 11 72 12 [4,1,7,10,0,11,3,6,0,2] [] [] t176258 = true := by
  decide +kernel
def t176257 : CertTree := (.advance 0 3 t202595)
theorem t176257_ok : checkTreeNode 11 72 12 [4,1,7,10,11,0,3,6,0,2] [] [] t176257 = true := by
  dsimp only [t176257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202595_ok]
  decide +kernel
def t176256 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t176256_ok : checkTreeNode 11 72 12 [4,1,7,10,0,0,3,6,0,2] [11] [] t176256 = true := by
  decide +kernel
def t142016 : CertTree := (.conflictDup 6 8 8 10)
theorem t142016_ok : checkTreeNode 11 72 11 [4,1,6,0,0,8,9,3,10,2] [] [] t142016 = true := by
  decide +kernel
def t142015 : CertTree := (.advance 0 3 t176462)
theorem t142015_ok : checkTreeNode 11 72 11 [4,1,6,0,10,8,9,3,0,2] [] [] t142015 = true := by
  dsimp only [t142015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176462_ok]
  decide +kernel
def t142014 : CertTree := (.conflictDup 1 4 5 7)
theorem t142014_ok : checkTreeNode 11 72 11 [4,1,6,10,0,8,9,3,0,2] [] [] t142014 = true := by
  decide +kernel
def t142013 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t142013_ok : checkTreeNode 11 72 11 [4,1,6,0,0,8,9,3,0,2] [10] [] t142013 = true := by
  decide +kernel
def t142012 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t142012_ok : checkTreeNode 11 72 11 [4,1,6,0,9,8,0,3,10,2] [] [] t142012 = true := by
  decide +kernel
def t142011 : CertTree := (.advance 0 3 t176461)
theorem t142011_ok : checkTreeNode 11 72 11 [4,1,6,0,9,8,10,3,0,2] [] [] t142011 = true := by
  dsimp only [t142011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176461_ok]
  decide +kernel
def t142010 : CertTree := (.conflictDup 1 4 4 6)
theorem t142010_ok : checkTreeNode 11 72 11 [4,1,6,10,9,8,0,3,0,2] [] [] t142010 = true := by
  decide +kernel
def t142009 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t142009_ok : checkTreeNode 11 72 11 [4,1,6,0,9,8,0,3,0,2] [10] [] t142009 = true := by
  decide +kernel
def t142008 : CertTree := (.conflictDup 6 8 8 10)
theorem t142008_ok : checkTreeNode 11 72 11 [4,1,6,0,8,0,9,3,10,2] [] [] t142008 = true := by
  decide +kernel
def t142007 : CertTree := (.advance 0 3 t176460)
theorem t142007_ok : checkTreeNode 11 72 11 [4,1,6,0,8,10,9,3,0,2] [] [] t142007 = true := by
  dsimp only [t142007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176460_ok]
  decide +kernel
def t142006 : CertTree := (.dual 4 [(1,p 0x15292822318a)] [])
theorem t142006_ok : checkTreeNode 11 72 11 [4,1,6,10,8,0,9,3,0,2] [] [] t142006 = true := by
  decide +kernel
def t142005 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t142005_ok : checkTreeNode 11 72 11 [4,1,6,0,8,0,9,3,0,2] [10] [] t142005 = true := by
  decide +kernel
def t142004 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t142004_ok : checkTreeNode 11 72 11 [4,1,6,0,8,9,0,3,10,2] [] [] t142004 = true := by
  decide +kernel
def t142003 : CertTree := (.advance 0 3 t176459)
theorem t142003_ok : checkTreeNode 11 72 11 [4,1,6,0,8,9,10,3,0,2] [] [] t142003 = true := by
  dsimp only [t142003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176459_ok]
  decide +kernel
def t142002 : CertTree := (.conflictDup 1 4 4 6)
theorem t142002_ok : checkTreeNode 11 72 11 [4,1,6,10,8,9,0,3,0,2] [] [] t142002 = true := by
  decide +kernel
def t142001 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t142001_ok : checkTreeNode 11 72 11 [4,1,6,0,8,9,0,3,0,2] [10] [] t142001 = true := by
  decide +kernel
def t141846 : CertTree := (.branch false t176327 [(2,t176328),(3,t176329),(7,t176330)])
theorem t141846_ok : checkTreeNode 11 72 11 [4,1,0,0,9,7,3,0,6,2] [] [] t141846 = true := by
  dsimp only [t141846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176327_ok,t176328_ok,t176329_ok,t176330_ok]
  decide +kernel
def t141845 : CertTree := (.branch false t176323 [(2,t176324),(4,t176325),(7,t176326)])
theorem t141845_ok : checkTreeNode 11 72 11 [4,1,0,9,0,7,3,0,6,2] [] [] t141845 = true := by
  dsimp only [t141845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176323_ok,t176324_ok,t176325_ok,t176326_ok]
  decide +kernel
def t141844 : CertTree := (.conflictDup 4 6 7 10)
theorem t141844_ok : checkTreeNode 11 72 11 [4,1,0,0,7,10,3,9,6,2] [] [] t141844 = true := by
  decide +kernel
def t141843 : CertTree := (.conflictDup 3 5 7 10)
theorem t141843_ok : checkTreeNode 11 72 11 [4,1,0,10,7,0,3,9,6,2] [] [] t141843 = true := by
  decide +kernel
def t141842 : CertTree := (.conflictDup 0 3 7 9)
theorem t141842_ok : checkTreeNode 11 72 11 [4,1,10,0,7,0,3,9,6,2] [] [] t141842 = true := by
  decide +kernel
def t141841 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t141841_ok : checkTreeNode 11 72 11 [4,1,0,0,7,0,3,9,6,2] [10] [] t141841 = true := by
  decide +kernel
def t141840 : CertTree := (.conflictDup 4 6 7 9)
theorem t141840_ok : checkTreeNode 11 72 11 [4,1,0,0,7,9,3,10,6,2] [] [] t141840 = true := by
  decide +kernel
def t141839 : CertTree := (.branch false t176320 [(2,t176321),(7,t176322)])
theorem t141839_ok : checkTreeNode 11 72 11 [4,1,0,10,7,9,3,0,6,2] [] [] t141839 = true := by
  dsimp only [t141839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176320_ok,t176321_ok,t176322_ok]
  decide +kernel
def t141838 : CertTree := (.advance 1 3 t176319)
theorem t141838_ok : checkTreeNode 11 72 11 [4,1,10,0,7,9,3,0,6,2] [] [] t141838 = true := by
  dsimp only [t141838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176319_ok]
  decide +kernel
def t141837 : CertTree := (.dual 11 [(1,p 0x15290710830d24418818c2),(2,p 0x890838b1c318818c2)] [])
theorem t141837_ok : checkTreeNode 11 72 11 [4,1,0,0,7,9,3,0,6,2] [10] [] t141837 = true := by
  decide +kernel
def t141836 : CertTree := (.conflictDup 3 5 7 9)
theorem t141836_ok : checkTreeNode 11 72 11 [4,1,0,9,7,0,3,10,6,2] [] [] t141836 = true := by
  decide +kernel
def t141835 : CertTree := (.branch false t176316 [(2,t176317),(7,t176318)])
theorem t141835_ok : checkTreeNode 11 72 11 [4,1,0,9,7,10,3,0,6,2] [] [] t141835 = true := by
  dsimp only [t141835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176316_ok,t176317_ok,t176318_ok]
  decide +kernel
def t141834 : CertTree := (.advance 1 3 t176315)
theorem t141834_ok : checkTreeNode 11 72 11 [4,1,10,9,7,0,3,0,6,2] [] [] t141834 = true := by
  dsimp only [t141834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176315_ok]
  decide +kernel
def t141833 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t141833_ok : checkTreeNode 11 72 11 [4,1,0,9,7,0,3,0,6,2] [10] [] t141833 = true := by
  decide +kernel
def t141832 : CertTree := (.branch false t176311 [(3,t176312),(5,t176313),(7,t176314)])
theorem t141832_ok : checkTreeNode 11 72 11 [4,1,9,0,7,0,3,0,6,2] [] [] t141832 = true := by
  dsimp only [t141832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176311_ok,t176312_ok,t176313_ok,t176314_ok]
  decide +kernel
def t141831 : CertTree := (.branch false t176308 [(2,t176309),(4,t176310)])
theorem t141831_ok : checkTreeNode 11 72 11 [4,1,0,7,0,10,3,9,6,2] [] [] t141831 = true := by
  dsimp only [t141831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176308_ok,t176309_ok,t176310_ok]
  decide +kernel
def t141830 : CertTree := (.conflictDup 3 5 7 10)
theorem t141830_ok : checkTreeNode 11 72 11 [4,1,0,7,10,0,3,9,6,2] [] [] t141830 = true := by
  decide +kernel
def t141829 : CertTree := (.conflictDup 2 4 7 10)
theorem t141829_ok : checkTreeNode 11 72 11 [4,1,10,7,0,0,3,9,6,2] [] [] t141829 = true := by
  decide +kernel
def t141828 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t141828_ok : checkTreeNode 11 72 11 [4,1,0,7,0,0,3,9,6,2] [10] [] t141828 = true := by
  decide +kernel
def t141827 : CertTree := (.branch false t176305 [(2,t176306),(4,t176307)])
theorem t141827_ok : checkTreeNode 11 72 11 [4,1,0,7,0,9,3,10,6,2] [] [] t141827 = true := by
  dsimp only [t141827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176305_ok,t176306_ok,t176307_ok]
  decide +kernel
def t141826 : CertTree := (.branch false t176302 [(2,t176303),(7,t176304)])
theorem t141826_ok : checkTreeNode 11 72 11 [4,1,0,7,10,9,3,0,6,2] [] [] t141826 = true := by
  dsimp only [t141826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176302_ok,t176303_ok,t176304_ok]
  decide +kernel
def t141825 : CertTree := (.advance 1 3 t176301)
theorem t141825_ok : checkTreeNode 11 72 11 [4,1,10,7,0,9,3,0,6,2] [] [] t141825 = true := by
  dsimp only [t141825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176301_ok]
  decide +kernel
def t141824 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e314824418820c2),(714,p 0x14a50e18c4),(2143,p 0x294a)] [])
theorem t141824_ok : checkTreeNode 11 72 11 [4,1,0,7,0,9,3,0,6,2] [10] [] t141824 = true := by
  decide +kernel
def t141823 : CertTree := (.conflictDup 3 5 7 9)
theorem t141823_ok : checkTreeNode 11 72 11 [4,1,0,7,9,0,3,10,6,2] [] [] t141823 = true := by
  decide +kernel
def t141822 : CertTree := (.branch false t176298 [(2,t176299),(7,t176300)])
theorem t141822_ok : checkTreeNode 11 72 11 [4,1,0,7,9,10,3,0,6,2] [] [] t141822 = true := by
  dsimp only [t141822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176298_ok,t176299_ok,t176300_ok]
  decide +kernel
def t141821 : CertTree := (.advance 1 3 t176297)
theorem t141821_ok : checkTreeNode 11 72 11 [4,1,10,7,9,0,3,0,6,2] [] [] t141821 = true := by
  dsimp only [t141821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176297_ok]
  decide +kernel
def t141820 : CertTree := (.dual 8 [(1,p 0x2a520e44731431882c518820c2),(1,p 0x8420318c)] [])
theorem t141820_ok : checkTreeNode 11 72 11 [4,1,0,7,9,0,3,0,6,2] [10] [] t141820 = true := by
  decide +kernel
def t141819 : CertTree := (.branch false t176293 [(4,t176294),(5,t176295),(7,t176296)])
theorem t141819_ok : checkTreeNode 11 72 11 [4,1,9,7,0,0,3,0,6,2] [] [] t141819 = true := by
  dsimp only [t141819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176293_ok,t176294_ok,t176295_ok,t176296_ok]
  decide +kernel
def t141818 : CertTree := (.branch false t176289 [(2,t176290),(3,t176291),(8,t176292)])
theorem t141818_ok : checkTreeNode 11 72 11 [4,1,0,0,8,7,3,6,0,2] [] [] t141818 = true := by
  dsimp only [t141818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176289_ok,t176290_ok,t176291_ok,t176292_ok]
  decide +kernel
def t141817 : CertTree := (.branch false t176285 [(2,t176286),(4,t176287),(8,t176288)])
theorem t141817_ok : checkTreeNode 11 72 11 [4,1,0,8,0,7,3,6,0,2] [] [] t141817 = true := by
  dsimp only [t141817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176285_ok,t176286_ok,t176287_ok,t176288_ok]
  decide +kernel
def t141816 : CertTree := (.branch false t176281 [(2,t176282),(3,t176283),(5,t176284)])
theorem t141816_ok : checkTreeNode 11 72 11 [4,1,0,0,7,0,3,6,8,2] [] [] t141816 = true := by
  dsimp only [t141816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176281_ok,t176282_ok,t176283_ok,t176284_ok]
  decide +kernel
def t141815 : CertTree := (.conflictDup 4 7 7 10)
theorem t141815_ok : checkTreeNode 11 72 11 [4,1,0,0,7,8,3,6,10,2] [] [] t141815 = true := by
  decide +kernel
def t141814 : CertTree := (.conflictDup 3 5 5 8)
theorem t141814_ok : checkTreeNode 11 72 11 [4,1,0,10,7,8,3,6,0,2] [] [] t141814 = true := by
  decide +kernel
def t141813 : CertTree := (.conflictDup 1 3 5 7)
theorem t141813_ok : checkTreeNode 11 72 11 [4,1,10,0,7,8,3,6,0,2] [] [] t141813 = true := by
  decide +kernel
def t141812 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t141812_ok : checkTreeNode 11 72 11 [4,1,0,0,7,8,3,6,0,2] [10] [] t141812 = true := by
  decide +kernel
def t141811 : CertTree := (.branch false t176278 [(2,t176279),(5,t176280)])
theorem t141811_ok : checkTreeNode 11 72 11 [4,1,0,8,7,0,3,6,10,2] [] [] t141811 = true := by
  dsimp only [t141811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176278_ok,t176279_ok,t176280_ok]
  decide +kernel
def t141810 : CertTree := (.branch false t176275 [(2,t176276),(8,t176277)])
theorem t141810_ok : checkTreeNode 11 72 11 [4,1,0,8,7,10,3,6,0,2] [] [] t141810 = true := by
  dsimp only [t141810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176275_ok,t176276_ok,t176277_ok]
  decide +kernel
def t141809 : CertTree := (.conflictDup 0 3 3 5)
theorem t141809_ok : checkTreeNode 11 72 11 [4,1,10,8,7,0,3,6,0,2] [] [] t141809 = true := by
  decide +kernel
def t141808 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t141808_ok : checkTreeNode 11 72 11 [4,1,0,8,7,0,3,6,0,2] [10] [] t141808 = true := by
  decide +kernel
def t141807 : CertTree := (.branch false t176271 [(2,t176272),(4,t176273),(5,t176274)])
theorem t141807_ok : checkTreeNode 11 72 11 [4,1,0,7,0,0,3,6,8,2] [] [] t141807 = true := by
  dsimp only [t141807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176271_ok,t176272_ok,t176273_ok,t176274_ok]
  decide +kernel
def t141806 : CertTree := (.advance 5 7 t176270)
theorem t141806_ok : checkTreeNode 11 72 11 [4,1,0,7,0,8,3,6,10,2] [] [] t141806 = true := by
  dsimp only [t141806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176270_ok]
  decide +kernel
def t141805 : CertTree := (.conflictDup 3 5 5 8)
theorem t141805_ok : checkTreeNode 11 72 11 [4,1,0,7,10,8,3,6,0,2] [] [] t141805 = true := by
  decide +kernel
def t141804 : CertTree := (.conflictDup 2 4 5 8)
theorem t141804_ok : checkTreeNode 11 72 11 [4,1,10,7,0,8,3,6,0,2] [] [] t141804 = true := by
  decide +kernel
def t141803 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t141803_ok : checkTreeNode 11 72 11 [4,1,0,7,0,8,3,6,0,2] [10] [] t141803 = true := by
  decide +kernel
def t141802 : CertTree := (.branch false t176267 [(2,t176268),(5,t176269)])
theorem t141802_ok : checkTreeNode 11 72 11 [4,1,0,7,8,0,3,6,10,2] [] [] t141802 = true := by
  dsimp only [t141802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176267_ok,t176268_ok,t176269_ok]
  decide +kernel
def t141801 : CertTree := (.branch false t176264 [(2,t176265),(8,t176266)])
theorem t141801_ok : checkTreeNode 11 72 11 [4,1,0,7,8,10,3,6,0,2] [] [] t141801 = true := by
  dsimp only [t141801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176264_ok,t176265_ok,t176266_ok]
  decide +kernel
def t141800 : CertTree := (.conflictDup 0 3 3 5)
theorem t141800_ok : checkTreeNode 11 72 11 [4,1,10,7,8,0,3,6,0,2] [] [] t141800 = true := by
  decide +kernel
def t141799 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t141799_ok : checkTreeNode 11 72 11 [4,1,0,7,8,0,3,6,0,2] [10] [] t141799 = true := by
  decide +kernel
def t141798 : CertTree := (.conflictDup 0 3 8 10)
theorem t141798_ok : checkTreeNode 11 72 11 [4,1,7,0,0,0,3,6,10,2] [] [] t141798 = true := by
  decide +kernel
def t141797 : CertTree := (.dual 2 [(1,p 0x2929162108),(1,p 0x162108)] [])
theorem t141797_ok : checkTreeNode 11 72 11 [4,1,7,0,0,10,3,6,0,2] [] [] t141797 = true := by
  decide +kernel
def t141796 : CertTree := (.branch false t176260 [(3,t176261),(5,t176262),(8,t176263)])
theorem t141796_ok : checkTreeNode 11 72 11 [4,1,7,0,10,0,3,6,0,2] [] [] t141796 = true := by
  dsimp only [t141796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176260_ok,t176261_ok,t176262_ok,t176263_ok]
  decide +kernel
def t141795 : CertTree := (.branch false t176256 [(4,t176257),(5,t176258),(8,t176259)])
theorem t141795_ok : checkTreeNode 11 72 11 [4,1,7,10,0,0,3,6,0,2] [] [] t141795 = true := by
  dsimp only [t141795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176256_ok,t176257_ok,t176258_ok,t176259_ok]
  decide +kernel
def t141794 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t141794_ok : checkTreeNode 11 72 11 [4,1,7,0,0,0,3,6,0,2] [10] [] t141794 = true := by
  decide +kernel
def t102540 : CertTree := (.conflictDup 0 3 8 10)
theorem t102540_ok : checkTreeNode 11 72 10 [4,1,6,0,0,8,0,3,9,2] [] [] t102540 = true := by
  decide +kernel
def t102539 : CertTree := (.branch false t142013 [(3,t142014),(4,t142015),(8,t142016)])
theorem t102539_ok : checkTreeNode 11 72 10 [4,1,6,0,0,8,9,3,0,2] [] [] t102539 = true := by
  dsimp only [t102539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142013_ok,t142014_ok,t142015_ok,t142016_ok]
  decide +kernel
def t102538 : CertTree := (.branch false t142009 [(3,t142010),(6,t142011),(8,t142012)])
theorem t102538_ok : checkTreeNode 11 72 10 [4,1,6,0,9,8,0,3,0,2] [] [] t102538 = true := by
  dsimp only [t102538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142009_ok,t142010_ok,t142011_ok,t142012_ok]
  decide +kernel
def t102537 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] [])
theorem t102537_ok : checkTreeNode 11 72 10 [4,1,6,9,0,8,0,3,0,2] [] [] t102537 = true := by
  decide +kernel
def t102536 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t102536_ok : checkTreeNode 11 72 10 [4,1,6,0,0,8,0,3,0,2] [9] [] t102536 = true := by
  decide +kernel
def t102535 : CertTree := (.conflictDup 0 3 8 10)
theorem t102535_ok : checkTreeNode 11 72 10 [4,1,6,0,8,0,0,3,9,2] [] [] t102535 = true := by
  decide +kernel
def t102534 : CertTree := (.branch false t142005 [(3,t142006),(5,t142007),(8,t142008)])
theorem t102534_ok : checkTreeNode 11 72 10 [4,1,6,0,8,0,9,3,0,2] [] [] t102534 = true := by
  dsimp only [t102534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142005_ok,t142006_ok,t142007_ok,t142008_ok]
  decide +kernel
def t102533 : CertTree := (.branch false t142001 [(3,t142002),(6,t142003),(8,t142004)])
theorem t102533_ok : checkTreeNode 11 72 10 [4,1,6,0,8,9,0,3,0,2] [] [] t102533 = true := by
  dsimp only [t102533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142001_ok,t142002_ok,t142003_ok,t142004_ok]
  decide +kernel
def t102532 : CertTree := (.dual 4 [(1,p 0x54a4a089e318a),(1,p 0x318c)] [])
theorem t102532_ok : checkTreeNode 11 72 10 [4,1,6,9,8,0,0,3,0,2] [] [] t102532 = true := by
  decide +kernel
def t102531 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t102531_ok : checkTreeNode 11 72 10 [4,1,6,0,8,0,0,3,0,2] [9] [] t102531 = true := by
  decide +kernel
def t102398 : CertTree := (.dual 9 [(1,p 0x3cd24418820c2),(1,p 0x3491c318818c2),(2,p 0x162108)] [])
theorem t102398_ok : checkTreeNode 11 72 10 [4,1,0,0,0,7,3,9,6,2] [] [] t102398 = true := by
  decide +kernel
def t102397 : CertTree := (.advance 5 7 t141846)
theorem t102397_ok : checkTreeNode 11 72 10 [4,1,0,0,9,7,3,0,6,2] [] [] t102397 = true := by
  dsimp only [t102397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141846_ok]
  decide +kernel
def t102396 : CertTree := (.advance 5 7 t141845)
theorem t102396_ok : checkTreeNode 11 72 10 [4,1,0,9,0,7,3,0,6,2] [] [] t102396 = true := by
  dsimp only [t102396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141845_ok]
  decide +kernel
def t102395 : CertTree := (.conflictDup 1 3 5 7)
theorem t102395_ok : checkTreeNode 11 72 10 [4,1,9,0,0,7,3,0,6,2] [] [] t102395 = true := by
  decide +kernel
def t102394 : CertTree := (.dual 5 [(1,p 0x2a420e34b1c318818c2),(1,p 0x21081648e18c4),(1,p 0x162108)] [])
theorem t102394_ok : checkTreeNode 11 72 10 [4,1,0,0,0,7,3,0,6,2] [9] [] t102394 = true := by
  decide +kernel
def t102393 : CertTree := (.branch false t141841 [(2,t141842),(3,t141843),(5,t141844)])
theorem t102393_ok : checkTreeNode 11 72 10 [4,1,0,0,7,0,3,9,6,2] [] [] t102393 = true := by
  dsimp only [t102393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141841_ok,t141842_ok,t141843_ok,t141844_ok]
  decide +kernel
def t102392 : CertTree := (.branch false t141837 [(2,t141838),(3,t141839),(7,t141840)])
theorem t102392_ok : checkTreeNode 11 72 10 [4,1,0,0,7,9,3,0,6,2] [] [] t102392 = true := by
  dsimp only [t102392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141837_ok,t141838_ok,t141839_ok,t141840_ok]
  decide +kernel
def t102391 : CertTree := (.branch false t141833 [(2,t141834),(5,t141835),(7,t141836)])
theorem t102391_ok : checkTreeNode 11 72 10 [4,1,0,9,7,0,3,0,6,2] [] [] t102391 = true := by
  dsimp only [t102391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141833_ok,t141834_ok,t141835_ok,t141836_ok]
  decide +kernel
def t102390 : CertTree := (.advance 1 3 t141832)
theorem t102390_ok : checkTreeNode 11 72 10 [4,1,9,0,7,0,3,0,6,2] [] [] t102390 = true := by
  dsimp only [t102390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141832_ok]
  decide +kernel
def t102389 : CertTree := (.dual 7 [(1,p 0x54a41c88e628d2c418820c2)] [])
theorem t102389_ok : checkTreeNode 11 72 10 [4,1,0,0,7,0,3,0,6,2] [9] [] t102389 = true := by
  decide +kernel
def t102388 : CertTree := (.branch false t141828 [(2,t141829),(4,t141830),(5,t141831)])
theorem t102388_ok : checkTreeNode 11 72 10 [4,1,0,7,0,0,3,9,6,2] [] [] t102388 = true := by
  dsimp only [t102388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141828_ok,t141829_ok,t141830_ok,t141831_ok]
  decide +kernel
def t102387 : CertTree := (.branch false t141824 [(2,t141825),(4,t141826),(7,t141827)])
theorem t102387_ok : checkTreeNode 11 72 10 [4,1,0,7,0,9,3,0,6,2] [] [] t102387 = true := by
  dsimp only [t102387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141824_ok,t141825_ok,t141826_ok,t141827_ok]
  decide +kernel
def t102386 : CertTree := (.branch false t141820 [(2,t141821),(5,t141822),(7,t141823)])
theorem t102386_ok : checkTreeNode 11 72 10 [4,1,0,7,9,0,3,0,6,2] [] [] t102386 = true := by
  dsimp only [t102386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141820_ok,t141821_ok,t141822_ok,t141823_ok]
  decide +kernel
def t102385 : CertTree := (.advance 1 3 t141819)
theorem t102385_ok : checkTreeNode 11 72 10 [4,1,9,7,0,0,3,0,6,2] [] [] t102385 = true := by
  dsimp only [t102385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141819_ok]
  decide +kernel
def t102384 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t102384_ok : checkTreeNode 11 72 10 [4,1,0,7,0,0,3,0,6,2] [9] [] t102384 = true := by
  decide +kernel
def t102383 : CertTree := (.advance 5 7 t141818)
theorem t102383_ok : checkTreeNode 11 72 10 [4,1,0,0,8,7,3,6,0,2] [] [] t102383 = true := by
  dsimp only [t102383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141818_ok]
  decide +kernel
def t102382 : CertTree := (.advance 5 7 t141817)
theorem t102382_ok : checkTreeNode 11 72 10 [4,1,0,8,0,7,3,6,0,2] [] [] t102382 = true := by
  dsimp only [t102382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141817_ok]
  decide +kernel
def t102381 : CertTree := (.advance 8 10 t141816)
theorem t102381_ok : checkTreeNode 11 72 10 [4,1,0,0,7,0,3,6,8,2] [] [] t102381 = true := by
  dsimp only [t102381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141816_ok]
  decide +kernel
def t102380 : CertTree := (.branch false t141812 [(2,t141813),(3,t141814),(8,t141815)])
theorem t102380_ok : checkTreeNode 11 72 10 [4,1,0,0,7,8,3,6,0,2] [] [] t102380 = true := by
  dsimp only [t102380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141812_ok,t141813_ok,t141814_ok,t141815_ok]
  decide +kernel
def t102379 : CertTree := (.branch false t141808 [(2,t141809),(5,t141810),(8,t141811)])
theorem t102379_ok : checkTreeNode 11 72 10 [4,1,0,8,7,0,3,6,0,2] [] [] t102379 = true := by
  dsimp only [t102379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141808_ok,t141809_ok,t141810_ok,t141811_ok]
  decide +kernel
def t102378 : CertTree := (.advance 8 10 t141807)
theorem t102378_ok : checkTreeNode 11 72 10 [4,1,0,7,0,0,3,6,8,2] [] [] t102378 = true := by
  dsimp only [t102378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141807_ok]
  decide +kernel
def t102377 : CertTree := (.branch false t141803 [(2,t141804),(4,t141805),(8,t141806)])
theorem t102377_ok : checkTreeNode 11 72 10 [4,1,0,7,0,8,3,6,0,2] [] [] t102377 = true := by
  dsimp only [t102377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141803_ok,t141804_ok,t141805_ok,t141806_ok]
  decide +kernel
def t102376 : CertTree := (.branch false t141799 [(2,t141800),(5,t141801),(8,t141802)])
theorem t102376_ok : checkTreeNode 11 72 10 [4,1,0,7,8,0,3,6,0,2] [] [] t102376 = true := by
  dsimp only [t102376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141799_ok,t141800_ok,t141801_ok,t141802_ok]
  decide +kernel
def t102375 : CertTree := (.branch false t141794 [(3,t141795),(4,t141796),(5,t141797),(8,t141798)])
theorem t102375_ok : checkTreeNode 11 72 10 [4,1,7,0,0,0,3,6,0,2] [] [] t102375 = true := by
  dsimp only [t102375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141794_ok,t141795_ok,t141796_ok,t141797_ok,t141798_ok]
  decide +kernel
def t63398 : CertTree := (.conflictDup 0 3 7 9)
theorem t63398_ok : checkTreeNode 11 72 9 [4,1,6,0,0,0,0,3,8,2] [] [] t63398 = true := by
  decide +kernel
def t63397 : CertTree := (.conflictDup 0 3 6 8)
theorem t63397_ok : checkTreeNode 11 72 9 [4,1,6,0,0,0,8,3,0,2] [] [] t63397 = true := by
  decide +kernel
def t63396 : CertTree := (.branch false t102536 [(3,t102537),(4,t102538),(6,t102539),(8,t102540)])
theorem t63396_ok : checkTreeNode 11 72 9 [4,1,6,0,0,8,0,3,0,2] [] [] t63396 = true := by
  dsimp only [t63396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102536_ok,t102537_ok,t102538_ok,t102539_ok,t102540_ok]
  decide +kernel
def t63395 : CertTree := (.branch false t102531 [(3,t102532),(5,t102533),(6,t102534),(8,t102535)])
theorem t63395_ok : checkTreeNode 11 72 9 [4,1,6,0,8,0,0,3,0,2] [] [] t63395 = true := by
  dsimp only [t63395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102531_ok,t102532_ok,t102533_ok,t102534_ok,t102535_ok]
  decide +kernel
def t63394 : CertTree := (.dual 4 [(1,p 0x1529282279a2948),(1,p 0x79a294a)] [])
theorem t63394_ok : checkTreeNode 11 72 9 [4,1,6,8,0,0,0,3,0,2] [] [] t63394 = true := by
  decide +kernel
def t63393 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t63393_ok : checkTreeNode 11 72 9 [4,1,6,0,0,0,0,3,0,2] [8] [] t63393 = true := by
  decide +kernel
def t63275 : CertTree := (.branch false t102394 [(2,t102395),(3,t102396),(4,t102397),(7,t102398)])
theorem t63275_ok : checkTreeNode 11 72 9 [4,1,0,0,0,7,3,0,6,2] [] [] t63275 = true := by
  dsimp only [t63275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102394_ok,t102395_ok,t102396_ok,t102397_ok,t102398_ok]
  decide +kernel
def t63274 : CertTree := (.branch false t102389 [(2,t102390),(3,t102391),(5,t102392),(7,t102393)])
theorem t63274_ok : checkTreeNode 11 72 9 [4,1,0,0,7,0,3,0,6,2] [] [] t63274 = true := by
  dsimp only [t63274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102389_ok,t102390_ok,t102391_ok,t102392_ok,t102393_ok]
  decide +kernel
def t63273 : CertTree := (.branch false t102384 [(2,t102385),(4,t102386),(5,t102387),(7,t102388)])
theorem t63273_ok : checkTreeNode 11 72 9 [4,1,0,7,0,0,3,0,6,2] [] [] t63273 = true := by
  dsimp only [t63273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102384_ok,t102385_ok,t102386_ok,t102387_ok,t102388_ok]
  decide +kernel
def t63272 : CertTree := (.conflictDup 5 7 8 10)
theorem t63272_ok : checkTreeNode 11 72 9 [4,1,0,0,0,7,3,6,8,2] [] [] t63272 = true := by
  decide +kernel
def t63271 : CertTree := (.advance 6 8 t102383)
theorem t63271_ok : checkTreeNode 11 72 9 [4,1,0,0,8,7,3,6,0,2] [] [] t63271 = true := by
  dsimp only [t63271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102383_ok]
  decide +kernel
def t63270 : CertTree := (.advance 6 8 t102382)
theorem t63270_ok : checkTreeNode 11 72 9 [4,1,0,8,0,7,3,6,0,2] [] [] t63270 = true := by
  dsimp only [t63270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102382_ok]
  decide +kernel
def t63269 : CertTree := (.conflictDup 1 3 6 8)
theorem t63269_ok : checkTreeNode 11 72 9 [4,1,8,0,0,7,3,6,0,2] [] [] t63269 = true := by
  decide +kernel
def t63268 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t63268_ok : checkTreeNode 11 72 9 [4,1,0,0,0,7,3,6,0,2] [8] [] t63268 = true := by
  decide +kernel
def t63267 : CertTree := (.advance 6 8 t102381)
theorem t63267_ok : checkTreeNode 11 72 9 [4,1,0,0,7,0,3,6,8,2] [] [] t63267 = true := by
  dsimp only [t63267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102381_ok]
  decide +kernel
def t63266 : CertTree := (.advance 6 8 t102380)
theorem t63266_ok : checkTreeNode 11 72 9 [4,1,0,0,7,8,3,6,0,2] [] [] t63266 = true := by
  dsimp only [t63266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102380_ok]
  decide +kernel
def t63265 : CertTree := (.advance 6 8 t102379)
theorem t63265_ok : checkTreeNode 11 72 9 [4,1,0,8,7,0,3,6,0,2] [] [] t63265 = true := by
  dsimp only [t63265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102379_ok]
  decide +kernel
def t63264 : CertTree := (.conflictDup 1 3 6 8)
theorem t63264_ok : checkTreeNode 11 72 9 [4,1,8,0,7,0,3,6,0,2] [] [] t63264 = true := by
  decide +kernel
def t63263 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t63263_ok : checkTreeNode 11 72 9 [4,1,0,0,7,0,3,6,0,2] [8] [] t63263 = true := by
  decide +kernel
def t63262 : CertTree := (.advance 6 8 t102378)
theorem t63262_ok : checkTreeNode 11 72 9 [4,1,0,7,0,0,3,6,8,2] [] [] t63262 = true := by
  dsimp only [t63262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102378_ok]
  decide +kernel
def t63261 : CertTree := (.advance 6 8 t102377)
theorem t63261_ok : checkTreeNode 11 72 9 [4,1,0,7,0,8,3,6,0,2] [] [] t63261 = true := by
  dsimp only [t63261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102377_ok]
  decide +kernel
def t63260 : CertTree := (.advance 6 8 t102376)
theorem t63260_ok : checkTreeNode 11 72 9 [4,1,0,7,8,0,3,6,0,2] [] [] t63260 = true := by
  dsimp only [t63260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102376_ok]
  decide +kernel
def t63259 : CertTree := (.conflictDup 1 3 6 8)
theorem t63259_ok : checkTreeNode 11 72 9 [4,1,8,7,0,0,3,6,0,2] [] [] t63259 = true := by
  decide +kernel
def t63258 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t63258_ok : checkTreeNode 11 72 9 [4,1,0,7,0,0,3,6,0,2] [8] [] t63258 = true := by
  decide +kernel
def t63257 : CertTree := (.advance 6 8 t102375)
theorem t63257_ok : checkTreeNode 11 72 9 [4,1,7,0,0,0,3,6,0,2] [] [] t63257 = true := by
  dsimp only [t63257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102375_ok]
  decide +kernel
def t32349 : CertTree := (.branch false t63393 [(3,t63394),(4,t63395),(5,t63396),(6,t63397),(8,t63398)])
theorem t32349_ok : checkTreeNode 11 72 8 [4,1,6,0,0,0,0,3,0,2] [] [] t32349 = true := by
  dsimp only [t32349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63393_ok,t63394_ok,t63395_ok,t63396_ok,t63397_ok,t63398_ok]
  decide +kernel
def t32290 : CertTree := (.dual 2 [(1,p 0x79658e18c4)] [])
theorem t32290_ok : checkTreeNode 11 72 8 [4,1,0,0,0,0,3,7,6,2] [] [] t32290 = true := by
  decide +kernel
def t32289 : CertTree := (.advance 8 10 t63275)
theorem t32289_ok : checkTreeNode 11 72 8 [4,1,0,0,0,7,3,0,6,2] [] [] t32289 = true := by
  dsimp only [t32289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63275_ok]
  decide +kernel
def t32288 : CertTree := (.advance 8 10 t63274)
theorem t32288_ok : checkTreeNode 11 72 8 [4,1,0,0,7,0,3,0,6,2] [] [] t32288 = true := by
  dsimp only [t32288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63274_ok]
  decide +kernel
def t32287 : CertTree := (.advance 8 10 t63273)
theorem t32287_ok : checkTreeNode 11 72 8 [4,1,0,7,0,0,3,0,6,2] [] [] t32287 = true := by
  dsimp only [t32287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63273_ok]
  decide +kernel
def t32286 : CertTree := (.conflictDup 1 3 8 10)
theorem t32286_ok : checkTreeNode 11 72 8 [4,1,7,0,0,0,3,0,6,2] [] [] t32286 = true := by
  decide +kernel
def t32285 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t32285_ok : checkTreeNode 11 72 8 [4,1,0,0,0,0,3,0,6,2] [7] [] t32285 = true := by
  decide +kernel
def t32284 : CertTree := (.conflictDup 6 8 8 10)
theorem t32284_ok : checkTreeNode 11 72 8 [4,1,0,0,0,0,3,6,7,2] [] [] t32284 = true := by
  decide +kernel
def t32283 : CertTree := (.branch false t63268 [(2,t63269),(3,t63270),(4,t63271),(8,t63272)])
theorem t32283_ok : checkTreeNode 11 72 8 [4,1,0,0,0,7,3,6,0,2] [] [] t32283 = true := by
  dsimp only [t32283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63268_ok,t63269_ok,t63270_ok,t63271_ok,t63272_ok]
  decide +kernel
def t32282 : CertTree := (.branch false t63263 [(2,t63264),(3,t63265),(5,t63266),(8,t63267)])
theorem t32282_ok : checkTreeNode 11 72 8 [4,1,0,0,7,0,3,6,0,2] [] [] t32282 = true := by
  dsimp only [t32282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63263_ok,t63264_ok,t63265_ok,t63266_ok,t63267_ok]
  decide +kernel
def t32281 : CertTree := (.branch false t63258 [(2,t63259),(4,t63260),(5,t63261),(8,t63262)])
theorem t32281_ok : checkTreeNode 11 72 8 [4,1,0,7,0,0,3,6,0,2] [] [] t32281 = true := by
  dsimp only [t32281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63258_ok,t63259_ok,t63260_ok,t63261_ok,t63262_ok]
  decide +kernel
def t32280 : CertTree := (.advance 1 3 t63257)
theorem t32280_ok : checkTreeNode 11 72 8 [4,1,7,0,0,0,3,6,0,2] [] [] t32280 = true := by
  dsimp only [t32280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63257_ok]
  decide +kernel
def t32279 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t32279_ok : checkTreeNode 11 72 8 [4,1,0,0,0,0,3,6,0,2] [7] [] t32279 = true := by
  decide +kernel
def t13699 : CertTree := (.advance 1 3 t32349)
theorem t13699_ok : checkTreeNode 11 72 7 [4,1,6,0,0,0,0,3,0,2] [] [] t13699 = true := by
  dsimp only [t13699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32349_ok]
  decide +kernel
def t13698 : CertTree := (.dual 30 [(1,p 0x2a525055544f34518828c2),(2,p 0x2a52505513cd2c418820c2),(2,p 0x2a52503cf34b1c318818c2),(1,p 0x29291e6962108)] [])
theorem t13698_ok : checkTreeNode 11 72 7 [4,1,0,0,0,0,0,3,0,2] [6] [] t13698 = true := by
  decide +kernel
def t13628 : CertTree := (.branch false t32285 [(2,t32286),(3,t32287),(4,t32288),(5,t32289),(7,t32290)])
theorem t13628_ok : checkTreeNode 11 72 7 [4,1,0,0,0,0,3,0,6,2] [] [] t13628 = true := by
  dsimp only [t13628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32285_ok,t32286_ok,t32287_ok,t32288_ok,t32289_ok,t32290_ok]
  decide +kernel
def t13627 : CertTree := (.branch false t32279 [(2,t32280),(3,t32281),(4,t32282),(5,t32283),(8,t32284)])
theorem t13627_ok : checkTreeNode 11 72 7 [4,1,0,0,0,0,3,6,0,2] [] [] t13627 = true := by
  dsimp only [t13627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32279_ok,t32280_ok,t32281_ok,t32282_ok,t32283_ok,t32284_ok]
  decide +kernel
end Pure11L72
