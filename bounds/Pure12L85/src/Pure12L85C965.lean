import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210046 : CertTree := (.conflictDup 2 4 8 11)
theorem t210046_ok : checkTreeNode 12 85 16 [3,1,10,12,6,13,8,9,15,5,2] [] [] t210046 = true := by
  decide +kernel
def t210045 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210045_ok : checkTreeNode 12 85 16 [3,1,10,12,6,13,8,9,0,5,2] [15] [] t210045 = true := by
  decide +kernel
def t207461 : CertTree := (.conflictDup 3 5 8 11)
theorem t207461_ok : checkTreeNode 12 85 15 [3,1,11,14,6,10,9,8,13,5,2] [] [] t207461 = true := by
  decide +kernel
def t207460 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t207460_ok : checkTreeNode 12 85 15 [3,1,11,0,6,10,9,8,13,5,2] [14] [] t207460 = true := by
  decide +kernel
def t207459 : CertTree := (.branch false t210045 [(8,t210046)])
theorem t207459_ok : checkTreeNode 12 85 15 [3,1,10,12,6,13,8,9,0,5,2] [] [] t207459 = true := by
  dsimp only [t207459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210045_ok,t210046_ok]
  decide +kernel
def t200331 : CertTree := (.conflictDup 1 4 8 11)
theorem t200331_ok : checkTreeNode 12 85 14 [3,1,11,8,10,6,0,9,13,5,2] [] [] t200331 = true := by
  decide +kernel
def t200330 : CertTree := (.conflictDup 2 4 5 7)
theorem t200330_ok : checkTreeNode 12 85 14 [3,1,11,8,10,6,13,9,0,5,2] [] [] t200330 = true := by
  decide +kernel
def t200329 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200329_ok : checkTreeNode 12 85 14 [3,1,11,8,10,6,0,9,0,5,2] [13] [] t200329 = true := by
  decide +kernel
def t200328 : CertTree := (.conflictDup 0 3 8 10)
theorem t200328_ok : checkTreeNode 12 85 14 [3,1,13,8,10,6,9,11,12,5,2] [] [] t200328 = true := by
  decide +kernel
def t200327 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t200327_ok : checkTreeNode 12 85 14 [3,1,0,8,10,6,9,11,12,5,2] [13] [] t200327 = true := by
  decide +kernel
def t200326 : CertTree := (.branch false t207460 [(3,t207461)])
theorem t200326_ok : checkTreeNode 12 85 14 [3,1,11,0,6,10,9,8,13,5,2] [] [] t200326 = true := by
  dsimp only [t200326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207460_ok,t207461_ok]
  decide +kernel
def t200325 : CertTree := (.conflictDup 3 5 5 7)
theorem t200325_ok : checkTreeNode 12 85 14 [3,1,11,13,6,10,9,8,0,5,2] [] [] t200325 = true := by
  decide +kernel
def t200324 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200324_ok : checkTreeNode 12 85 14 [3,1,11,0,6,10,9,8,0,5,2] [13] [] t200324 = true := by
  decide +kernel
def t200323 : CertTree := (.conflictDup 1 5 7 11)
theorem t200323_ok : checkTreeNode 12 85 14 [3,1,11,10,6,0,9,8,13,5,2] [] [] t200323 = true := by
  decide +kernel
def t200322 : CertTree := (.conflictDup 1 4 5 7)
theorem t200322_ok : checkTreeNode 12 85 14 [3,1,11,10,6,13,9,8,0,5,2] [] [] t200322 = true := by
  decide +kernel
def t200321 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200321_ok : checkTreeNode 12 85 14 [3,1,11,10,6,0,9,8,0,5,2] [13] [] t200321 = true := by
  decide +kernel
def t200320 : CertTree := (.conflictDup 4 6 8 10)
theorem t200320_ok : checkTreeNode 12 85 14 [3,1,10,0,6,12,9,8,13,5,2] [] [] t200320 = true := by
  decide +kernel
def t200319 : CertTree := (.conflictDup 2 5 5 8)
theorem t200319_ok : checkTreeNode 12 85 14 [3,1,10,13,6,12,9,8,0,5,2] [] [] t200319 = true := by
  decide +kernel
def t200318 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200318_ok : checkTreeNode 12 85 14 [3,1,10,0,6,12,9,8,0,5,2] [13] [] t200318 = true := by
  decide +kernel
def t200317 : CertTree := (.conflictDup 3 5 8 10)
theorem t200317_ok : checkTreeNode 12 85 14 [3,1,10,12,6,0,9,8,13,5,2] [] [] t200317 = true := by
  decide +kernel
def t200316 : CertTree := (.conflictDup 2 4 5 7)
theorem t200316_ok : checkTreeNode 12 85 14 [3,1,10,12,6,13,9,8,0,5,2] [] [] t200316 = true := by
  decide +kernel
def t200315 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200315_ok : checkTreeNode 12 85 14 [3,1,10,12,6,0,9,8,0,5,2] [13] [] t200315 = true := by
  decide +kernel
def t200314 : CertTree := (.conflictDup 5 7 8 10)
theorem t200314_ok : checkTreeNode 12 85 14 [3,1,11,0,6,10,8,9,13,5,2] [] [] t200314 = true := by
  decide +kernel
def t200313 : CertTree := (.conflictDup 2 4 4 7)
theorem t200313_ok : checkTreeNode 12 85 14 [3,1,11,13,6,10,8,9,0,5,2] [] [] t200313 = true := by
  decide +kernel
def t200312 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200312_ok : checkTreeNode 12 85 14 [3,1,11,0,6,10,8,9,0,5,2] [13] [] t200312 = true := by
  decide +kernel
def t200311 : CertTree := (.conflictDup 2 5 7 10)
theorem t200311_ok : checkTreeNode 12 85 14 [3,1,11,10,6,0,8,9,13,5,2] [] [] t200311 = true := by
  decide +kernel
def t200310 : CertTree := (.conflictDup 2 4 5 7)
theorem t200310_ok : checkTreeNode 12 85 14 [3,1,11,10,6,13,8,9,0,5,2] [] [] t200310 = true := by
  decide +kernel
def t200309 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200309_ok : checkTreeNode 12 85 14 [3,1,11,10,6,0,8,9,0,5,2] [13] [] t200309 = true := by
  decide +kernel
def t200308 : CertTree := (.conflictDup 5 7 8 11)
theorem t200308_ok : checkTreeNode 12 85 14 [3,1,10,0,6,12,8,9,13,5,2] [] [] t200308 = true := by
  decide +kernel
def t200307 : CertTree := (.conflictDup 2 5 5 8)
theorem t200307_ok : checkTreeNode 12 85 14 [3,1,10,13,6,12,8,9,0,5,2] [] [] t200307 = true := by
  decide +kernel
def t200306 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200306_ok : checkTreeNode 12 85 14 [3,1,10,0,6,12,8,9,0,5,2] [13] [] t200306 = true := by
  decide +kernel
def t200305 : CertTree := (.conflictDup 3 5 8 10)
theorem t200305_ok : checkTreeNode 12 85 14 [3,1,10,12,6,0,8,9,13,5,2] [] [] t200305 = true := by
  decide +kernel
def t200304 : CertTree := (.advance 0 3 t207459)
theorem t200304_ok : checkTreeNode 12 85 14 [3,1,10,12,6,13,8,9,0,5,2] [] [] t200304 = true := by
  dsimp only [t200304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207459_ok]
  decide +kernel
def t200303 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200303_ok : checkTreeNode 12 85 14 [3,1,10,12,6,0,8,9,0,5,2] [13] [] t200303 = true := by
  decide +kernel
def t183661 : CertTree := (.conflictDup 3 6 7 11)
theorem t183661_ok : checkTreeNode 12 85 13 [3,1,0,8,12,6,11,10,9,5,2] [] [] t183661 = true := by
  decide +kernel
def t183660 : CertTree := (.conflictDup 0 3 8 11)
theorem t183660_ok : checkTreeNode 12 85 13 [3,1,12,8,0,6,11,10,9,5,2] [] [] t183660 = true := by
  decide +kernel
def t183659 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183659_ok : checkTreeNode 12 85 13 [3,1,0,8,0,6,11,10,9,5,2] [12] [] t183659 = true := by
  decide +kernel
def t183658 : CertTree := (.conflictDup 5 7 8 10)
theorem t183658_ok : checkTreeNode 12 85 13 [3,1,0,8,10,6,11,9,12,5,2] [] [] t183658 = true := by
  decide +kernel
def t183657 : CertTree := (.conflictDup 2 4 6 8)
theorem t183657_ok : checkTreeNode 12 85 13 [3,1,12,8,10,6,11,9,0,5,2] [] [] t183657 = true := by
  decide +kernel
def t183656 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183656_ok : checkTreeNode 12 85 13 [3,1,0,8,10,6,11,9,0,5,2] [12] [] t183656 = true := by
  decide +kernel
def t183655 : CertTree := (.branch false t200329 [(6,t200330),(8,t200331)])
theorem t183655_ok : checkTreeNode 12 85 13 [3,1,11,8,10,6,0,9,0,5,2] [] [] t183655 = true := by
  dsimp only [t183655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200329_ok,t200330_ok,t200331_ok]
  decide +kernel
def t183654 : CertTree := (.conflictDup 4 6 8 11)
theorem t183654_ok : checkTreeNode 12 85 13 [3,1,0,8,12,6,9,10,11,5,2] [] [] t183654 = true := by
  decide +kernel
def t183653 : CertTree := (.conflictDup 0 3 8 10)
theorem t183653_ok : checkTreeNode 12 85 13 [3,1,12,8,0,6,9,10,11,5,2] [] [] t183653 = true := by
  decide +kernel
def t183652 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183652_ok : checkTreeNode 12 85 13 [3,1,0,8,0,6,9,10,11,5,2] [12] [] t183652 = true := by
  decide +kernel
def t183651 : CertTree := (.branch false t200327 [(2,t200328)])
theorem t183651_ok : checkTreeNode 12 85 13 [3,1,0,8,10,6,9,11,12,5,2] [] [] t183651 = true := by
  dsimp only [t183651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200327_ok,t200328_ok]
  decide +kernel
def t183650 : CertTree := (.conflictDup 2 4 6 8)
theorem t183650_ok : checkTreeNode 12 85 13 [3,1,12,8,10,6,9,11,0,5,2] [] [] t183650 = true := by
  decide +kernel
def t183649 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183649_ok : checkTreeNode 12 85 13 [3,1,0,8,10,6,9,11,0,5,2] [12] [] t183649 = true := by
  decide +kernel
def t183648 : CertTree := (.conflictDup 5 7 8 11)
theorem t183648_ok : checkTreeNode 12 85 13 [3,1,0,8,9,6,12,10,11,5,2] [] [] t183648 = true := by
  decide +kernel
def t183647 : CertTree := (.conflictDup 0 3 8 10)
theorem t183647_ok : checkTreeNode 12 85 13 [3,1,12,8,9,6,0,10,11,5,2] [] [] t183647 = true := by
  decide +kernel
def t183646 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t183646_ok : checkTreeNode 12 85 13 [3,1,0,8,9,6,0,10,11,5,2] [12] [] t183646 = true := by
  decide +kernel
def t183645 : CertTree := (.conflictDup 3 5 8 10)
theorem t183645_ok : checkTreeNode 12 85 13 [3,1,0,8,9,6,10,11,12,5,2] [] [] t183645 = true := by
  decide +kernel
def t183644 : CertTree := (.conflictDup 1 4 6 8)
theorem t183644_ok : checkTreeNode 12 85 13 [3,1,12,8,9,6,10,11,0,5,2] [] [] t183644 = true := by
  decide +kernel
def t183643 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183643_ok : checkTreeNode 12 85 13 [3,1,0,8,9,6,10,11,0,5,2] [12] [] t183643 = true := by
  decide +kernel
def t183642 : CertTree := (.conflictDup 3 6 6 9)
theorem t183642_ok : checkTreeNode 12 85 13 [3,1,0,12,6,10,11,9,8,5,2] [] [] t183642 = true := by
  decide +kernel
def t183641 : CertTree := (.conflictDup 1 3 8 10)
theorem t183641_ok : checkTreeNode 12 85 13 [3,1,12,0,6,10,11,9,8,5,2] [] [] t183641 = true := by
  decide +kernel
def t183640 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t183640_ok : checkTreeNode 12 85 13 [3,1,0,0,6,10,11,9,8,5,2] [12] [] t183640 = true := by
  decide +kernel
def t183639 : CertTree := (.conflictDup 3 6 6 9)
theorem t183639_ok : checkTreeNode 12 85 13 [3,1,0,10,6,12,11,9,8,5,2] [] [] t183639 = true := by
  decide +kernel
def t183638 : CertTree := (.conflictDup 1 3 8 10)
theorem t183638_ok : checkTreeNode 12 85 13 [3,1,12,10,6,0,11,9,8,5,2] [] [] t183638 = true := by
  decide +kernel
def t183637 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183637_ok : checkTreeNode 12 85 13 [3,1,0,10,6,0,11,9,8,5,2] [12] [] t183637 = true := by
  decide +kernel
def t183636 : CertTree := (.conflictDup 3 5 7 9)
theorem t183636_ok : checkTreeNode 12 85 13 [3,1,0,12,6,11,9,10,8,5,2] [] [] t183636 = true := by
  decide +kernel
def t183635 : CertTree := (.conflictDup 1 3 8 10)
theorem t183635_ok : checkTreeNode 12 85 13 [3,1,12,0,6,11,9,10,8,5,2] [] [] t183635 = true := by
  decide +kernel
def t183634 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t183634_ok : checkTreeNode 12 85 13 [3,1,0,0,6,11,9,10,8,5,2] [12] [] t183634 = true := by
  decide +kernel
def t183633 : CertTree := (.conflictDup 4 6 7 9)
theorem t183633_ok : checkTreeNode 12 85 13 [3,1,0,11,6,12,9,10,8,5,2] [] [] t183633 = true := by
  decide +kernel
def t183632 : CertTree := (.conflictDup 1 3 8 10)
theorem t183632_ok : checkTreeNode 12 85 13 [3,1,12,11,6,0,9,10,8,5,2] [] [] t183632 = true := by
  decide +kernel
def t183631 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183631_ok : checkTreeNode 12 85 13 [3,1,0,11,6,0,9,10,8,5,2] [12] [] t183631 = true := by
  decide +kernel
def t183630 : CertTree := (.conflictDup 3 6 7 11)
theorem t183630_ok : checkTreeNode 12 85 13 [3,1,0,11,6,10,9,12,8,5,2] [] [] t183630 = true := by
  decide +kernel
def t183629 : CertTree := (.conflictDup 1 3 8 10)
theorem t183629_ok : checkTreeNode 12 85 13 [3,1,12,11,6,10,9,0,8,5,2] [] [] t183629 = true := by
  decide +kernel
def t183628 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183628_ok : checkTreeNode 12 85 13 [3,1,0,11,6,10,9,0,8,5,2] [12] [] t183628 = true := by
  decide +kernel
def t183627 : CertTree := (.conflictDup 3 6 6 9)
theorem t183627_ok : checkTreeNode 12 85 13 [3,1,0,10,6,12,9,11,8,5,2] [] [] t183627 = true := by
  decide +kernel
def t183626 : CertTree := (.conflictDup 1 3 8 10)
theorem t183626_ok : checkTreeNode 12 85 13 [3,1,12,10,6,0,9,11,8,5,2] [] [] t183626 = true := by
  decide +kernel
def t183625 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183625_ok : checkTreeNode 12 85 13 [3,1,0,10,6,0,9,11,8,5,2] [12] [] t183625 = true := by
  decide +kernel
def t183624 : CertTree := (.conflictDup 3 6 7 11)
theorem t183624_ok : checkTreeNode 12 85 13 [3,1,0,10,6,11,9,12,8,5,2] [] [] t183624 = true := by
  decide +kernel
def t183623 : CertTree := (.conflictDup 1 3 8 10)
theorem t183623_ok : checkTreeNode 12 85 13 [3,1,12,10,6,11,9,0,8,5,2] [] [] t183623 = true := by
  decide +kernel
def t183622 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183622_ok : checkTreeNode 12 85 13 [3,1,0,10,6,11,9,0,8,5,2] [12] [] t183622 = true := by
  decide +kernel
def t183621 : CertTree := (.branch false t200324 [(3,t200325),(8,t200326)])
theorem t183621_ok : checkTreeNode 12 85 13 [3,1,11,0,6,10,9,8,0,5,2] [] [] t183621 = true := by
  dsimp only [t183621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200324_ok,t200325_ok,t200326_ok]
  decide +kernel
def t183620 : CertTree := (.branch false t200321 [(5,t200322),(8,t200323)])
theorem t183620_ok : checkTreeNode 12 85 13 [3,1,11,10,6,0,9,8,0,5,2] [] [] t183620 = true := by
  dsimp only [t183620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200321_ok,t200322_ok,t200323_ok]
  decide +kernel
def t183619 : CertTree := (.conflictDup 6 8 8 10)
theorem t183619_ok : checkTreeNode 12 85 13 [3,1,10,0,6,0,9,8,12,5,2] [] [] t183619 = true := by
  decide +kernel
def t183618 : CertTree := (.branch false t200318 [(3,t200319),(8,t200320)])
theorem t183618_ok : checkTreeNode 12 85 13 [3,1,10,0,6,12,9,8,0,5,2] [] [] t183618 = true := by
  dsimp only [t183618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200318_ok,t200319_ok,t200320_ok]
  decide +kernel
def t183617 : CertTree := (.branch false t200315 [(5,t200316),(8,t200317)])
theorem t183617_ok : checkTreeNode 12 85 13 [3,1,10,12,6,0,9,8,0,5,2] [] [] t183617 = true := by
  dsimp only [t183617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200315_ok,t200316_ok,t200317_ok]
  decide +kernel
def t183616 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t183616_ok : checkTreeNode 12 85 13 [3,1,10,0,6,0,9,8,0,5,2] [12] [] t183616 = true := by
  decide +kernel
def t183615 : CertTree := (.conflictDup 5 7 8 11)
theorem t183615_ok : checkTreeNode 12 85 13 [3,1,0,11,6,9,10,8,12,5,2] [] [] t183615 = true := by
  decide +kernel
def t183614 : CertTree := (.conflictDup 0 4 5 8)
theorem t183614_ok : checkTreeNode 12 85 13 [3,1,12,11,6,9,10,8,0,5,2] [] [] t183614 = true := by
  decide +kernel
def t183613 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183613_ok : checkTreeNode 12 85 13 [3,1,0,11,6,9,10,8,0,5,2] [12] [] t183613 = true := by
  decide +kernel
def t183612 : CertTree := (.conflictDup 6 8 8 11)
theorem t183612_ok : checkTreeNode 12 85 13 [3,1,0,10,6,9,11,8,12,5,2] [] [] t183612 = true := by
  decide +kernel
def t183611 : CertTree := (.conflictDup 2 5 5 8)
theorem t183611_ok : checkTreeNode 12 85 13 [3,1,12,10,6,9,11,8,0,5,2] [] [] t183611 = true := by
  decide +kernel
def t183610 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183610_ok : checkTreeNode 12 85 13 [3,1,0,10,6,9,11,8,0,5,2] [12] [] t183610 = true := by
  decide +kernel
def t183609 : CertTree := (.conflictDup 4 6 8 10)
theorem t183609_ok : checkTreeNode 12 85 13 [3,1,0,9,6,11,10,8,12,5,2] [] [] t183609 = true := by
  decide +kernel
def t183608 : CertTree := (.conflictDup 2 4 5 7)
theorem t183608_ok : checkTreeNode 12 85 13 [3,1,12,9,6,11,10,8,0,5,2] [] [] t183608 = true := by
  decide +kernel
def t183607 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183607_ok : checkTreeNode 12 85 13 [3,1,0,9,6,11,10,8,0,5,2] [12] [] t183607 = true := by
  decide +kernel
def t183606 : CertTree := (.conflictDup 6 8 8 11)
theorem t183606_ok : checkTreeNode 12 85 13 [3,1,0,9,6,10,11,8,12,5,2] [] [] t183606 = true := by
  decide +kernel
def t183605 : CertTree := (.conflictDup 2 4 5 7)
theorem t183605_ok : checkTreeNode 12 85 13 [3,1,12,9,6,10,11,8,0,5,2] [] [] t183605 = true := by
  decide +kernel
def t183604 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183604_ok : checkTreeNode 12 85 13 [3,1,0,9,6,10,11,8,0,5,2] [12] [] t183604 = true := by
  decide +kernel
def t183603 : CertTree := (.conflictDup 4 7 7 11)
theorem t183603_ok : checkTreeNode 12 85 13 [3,1,0,11,6,12,8,10,9,5,2] [] [] t183603 = true := by
  decide +kernel
def t183602 : CertTree := (.conflictDup 0 3 8 11)
theorem t183602_ok : checkTreeNode 12 85 13 [3,1,12,11,6,0,8,10,9,5,2] [] [] t183602 = true := by
  decide +kernel
def t183601 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183601_ok : checkTreeNode 12 85 13 [3,1,0,11,6,0,8,10,9,5,2] [12] [] t183601 = true := by
  decide +kernel
def t183600 : CertTree := (.branch false t200312 [(3,t200313),(8,t200314)])
theorem t183600_ok : checkTreeNode 12 85 13 [3,1,11,0,6,10,8,9,0,5,2] [] [] t183600 = true := by
  dsimp only [t183600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200312_ok,t200313_ok,t200314_ok]
  decide +kernel
def t183599 : CertTree := (.branch false t200309 [(5,t200310),(8,t200311)])
theorem t183599_ok : checkTreeNode 12 85 13 [3,1,11,10,6,0,8,9,0,5,2] [] [] t183599 = true := by
  dsimp only [t183599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200309_ok,t200310_ok,t200311_ok]
  decide +kernel
def t183598 : CertTree := (.conflictDup 6 8 8 10)
theorem t183598_ok : checkTreeNode 12 85 13 [3,1,10,0,6,0,8,9,12,5,2] [] [] t183598 = true := by
  decide +kernel
def t183597 : CertTree := (.branch false t200306 [(3,t200307),(8,t200308)])
theorem t183597_ok : checkTreeNode 12 85 13 [3,1,10,0,6,12,8,9,0,5,2] [] [] t183597 = true := by
  dsimp only [t183597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200306_ok,t200307_ok,t200308_ok]
  decide +kernel
def t183596 : CertTree := (.branch false t200303 [(5,t200304),(8,t200305)])
theorem t183596_ok : checkTreeNode 12 85 13 [3,1,10,12,6,0,8,9,0,5,2] [] [] t183596 = true := by
  dsimp only [t183596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200303_ok,t200304_ok,t200305_ok]
  decide +kernel
def t183595 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t183595_ok : checkTreeNode 12 85 13 [3,1,10,0,6,0,8,9,0,5,2] [12] [] t183595 = true := by
  decide +kernel
def t183594 : CertTree := (.conflictDup 6 8 8 11)
theorem t183594_ok : checkTreeNode 12 85 13 [3,1,0,10,6,9,8,11,12,5,2] [] [] t183594 = true := by
  decide +kernel
def t183593 : CertTree := (.conflictDup 2 5 5 8)
theorem t183593_ok : checkTreeNode 12 85 13 [3,1,12,10,6,9,8,11,0,5,2] [] [] t183593 = true := by
  decide +kernel
def t183592 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183592_ok : checkTreeNode 12 85 13 [3,1,0,10,6,9,8,11,0,5,2] [12] [] t183592 = true := by
  decide +kernel
def t183591 : CertTree := (.conflictDup 5 7 8 11)
theorem t183591_ok : checkTreeNode 12 85 13 [3,1,0,9,6,11,8,10,12,5,2] [] [] t183591 = true := by
  decide +kernel
def t183590 : CertTree := (.conflictDup 0 4 4 7)
theorem t183590_ok : checkTreeNode 12 85 13 [3,1,12,9,6,11,8,10,0,5,2] [] [] t183590 = true := by
  decide +kernel
def t183589 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183589_ok : checkTreeNode 12 85 13 [3,1,0,9,6,11,8,10,0,5,2] [12] [] t183589 = true := by
  decide +kernel
def t183588 : CertTree := (.conflictDup 6 8 8 11)
theorem t183588_ok : checkTreeNode 12 85 13 [3,1,0,9,6,10,8,11,12,5,2] [] [] t183588 = true := by
  decide +kernel
def t183587 : CertTree := (.conflictDup 0 3 4 6)
theorem t183587_ok : checkTreeNode 12 85 13 [3,1,12,9,6,10,8,11,0,5,2] [] [] t183587 = true := by
  decide +kernel
def t183586 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183586_ok : checkTreeNode 12 85 13 [3,1,0,9,6,10,8,11,0,5,2] [12] [] t183586 = true := by
  decide +kernel
def t153797 : CertTree := (.branch false t183659 [(2,t183660),(4,t183661)])
theorem t153797_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,11,10,9,5,2] [] [] t153797 = true := by
  dsimp only [t153797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183659_ok,t183660_ok,t183661_ok]
  decide +kernel
def t153796 : CertTree := (.conflictDup 3 5 7 9)
theorem t153796_ok : checkTreeNode 12 85 12 [3,1,0,8,11,6,0,10,9,5,2] [] [] t153796 = true := by
  decide +kernel
def t153795 : CertTree := (.conflictDup 2 4 7 9)
theorem t153795_ok : checkTreeNode 12 85 12 [3,1,11,8,0,6,0,10,9,5,2] [] [] t153795 = true := by
  decide +kernel
def t153794 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153794_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,0,10,9,5,2] [11] [] t153794 = true := by
  decide +kernel
def t153793 : CertTree := (.conflictDup 5 7 8 11)
theorem t153793_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,11,9,10,5,2] [] [] t153793 = true := by
  decide +kernel
def t153792 : CertTree := (.conflictDup 4 6 8 11)
theorem t153792_ok : checkTreeNode 12 85 12 [3,1,0,8,11,6,0,9,10,5,2] [] [] t153792 = true := by
  decide +kernel
def t153791 : CertTree := (.conflictDup 0 3 8 10)
theorem t153791_ok : checkTreeNode 12 85 12 [3,1,11,8,0,6,0,9,10,5,2] [] [] t153791 = true := by
  decide +kernel
def t153790 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153790_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,0,9,10,5,2] [11] [] t153790 = true := by
  decide +kernel
def t153789 : CertTree := (.conflictDup 5 7 8 10)
theorem t153789_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,10,9,11,5,2] [] [] t153789 = true := by
  decide +kernel
def t153788 : CertTree := (.conflictDup 3 5 6 8)
theorem t153788_ok : checkTreeNode 12 85 12 [3,1,0,8,11,6,10,9,0,5,2] [] [] t153788 = true := by
  decide +kernel
def t153787 : CertTree := (.conflictDup 2 4 6 8)
theorem t153787_ok : checkTreeNode 12 85 12 [3,1,11,8,0,6,10,9,0,5,2] [] [] t153787 = true := by
  decide +kernel
def t153786 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153786_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,10,9,0,5,2] [11] [] t153786 = true := by
  decide +kernel
def t153785 : CertTree := (.conflictDup 3 5 8 11)
theorem t153785_ok : checkTreeNode 12 85 12 [3,1,0,8,10,6,0,9,11,5,2] [] [] t153785 = true := by
  decide +kernel
def t153784 : CertTree := (.branch false t183656 [(2,t183657),(8,t183658)])
theorem t153784_ok : checkTreeNode 12 85 12 [3,1,0,8,10,6,11,9,0,5,2] [] [] t153784 = true := by
  dsimp only [t153784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183656_ok,t183657_ok,t183658_ok]
  decide +kernel
def t153783 : CertTree := (.advance 1 3 t183655)
theorem t153783_ok : checkTreeNode 12 85 12 [3,1,11,8,10,6,0,9,0,5,2] [] [] t153783 = true := by
  dsimp only [t153783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183655_ok]
  decide +kernel
def t153782 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153782_ok : checkTreeNode 12 85 12 [3,1,0,8,10,6,0,9,0,5,2] [11] [] t153782 = true := by
  decide +kernel
def t153781 : CertTree := (.branch false t183652 [(2,t183653),(4,t183654)])
theorem t153781_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,9,10,11,5,2] [] [] t153781 = true := by
  dsimp only [t153781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183652_ok,t183653_ok,t183654_ok]
  decide +kernel
def t153780 : CertTree := (.conflictDup 3 5 6 8)
theorem t153780_ok : checkTreeNode 12 85 12 [3,1,0,8,11,6,9,10,0,5,2] [] [] t153780 = true := by
  decide +kernel
def t153779 : CertTree := (.conflictDup 2 4 6 8)
theorem t153779_ok : checkTreeNode 12 85 12 [3,1,11,8,0,6,9,10,0,5,2] [] [] t153779 = true := by
  decide +kernel
def t153778 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153778_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,9,10,0,5,2] [11] [] t153778 = true := by
  decide +kernel
def t153777 : CertTree := (.conflictDup 3 5 8 11)
theorem t153777_ok : checkTreeNode 12 85 12 [3,1,0,8,10,6,9,0,11,5,2] [] [] t153777 = true := by
  decide +kernel
def t153776 : CertTree := (.branch false t183649 [(2,t183650),(8,t183651)])
theorem t153776_ok : checkTreeNode 12 85 12 [3,1,0,8,10,6,9,11,0,5,2] [] [] t153776 = true := by
  dsimp only [t153776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183649_ok,t183650_ok,t183651_ok]
  decide +kernel
def t153775 : CertTree := (.conflictDup 0 3 5 7)
theorem t153775_ok : checkTreeNode 12 85 12 [3,1,11,8,10,6,9,0,0,5,2] [] [] t153775 = true := by
  decide +kernel
def t153774 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153774_ok : checkTreeNode 12 85 12 [3,1,0,8,10,6,9,0,0,5,2] [11] [] t153774 = true := by
  decide +kernel
def t153773 : CertTree := (.branch false t183646 [(2,t183647),(6,t183648)])
theorem t153773_ok : checkTreeNode 12 85 12 [3,1,0,8,9,6,0,10,11,5,2] [] [] t153773 = true := by
  dsimp only [t153773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183646_ok,t183647_ok,t183648_ok]
  decide +kernel
def t153772 : CertTree := (.conflictDup 3 5 5 7)
theorem t153772_ok : checkTreeNode 12 85 12 [3,1,0,8,9,6,11,10,0,5,2] [] [] t153772 = true := by
  decide +kernel
def t153771 : CertTree := (.conflictDup 0 3 4 6)
theorem t153771_ok : checkTreeNode 12 85 12 [3,1,11,8,9,6,0,10,0,5,2] [] [] t153771 = true := by
  decide +kernel
def t153770 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153770_ok : checkTreeNode 12 85 12 [3,1,0,8,9,6,0,10,0,5,2] [11] [] t153770 = true := by
  decide +kernel
def t153769 : CertTree := (.conflictDup 5 7 8 10)
theorem t153769_ok : checkTreeNode 12 85 12 [3,1,0,8,9,6,10,0,11,5,2] [] [] t153769 = true := by
  decide +kernel
def t153768 : CertTree := (.branch false t183643 [(2,t183644),(8,t183645)])
theorem t153768_ok : checkTreeNode 12 85 12 [3,1,0,8,9,6,10,11,0,5,2] [] [] t153768 = true := by
  dsimp only [t153768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183643_ok,t183644_ok,t183645_ok]
  decide +kernel
def t153767 : CertTree := (.conflictDup 0 3 4 6)
theorem t153767_ok : checkTreeNode 12 85 12 [3,1,11,8,9,6,10,0,0,5,2] [] [] t153767 = true := by
  decide +kernel
def t153766 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153766_ok : checkTreeNode 12 85 12 [3,1,0,8,9,6,10,0,0,5,2] [11] [] t153766 = true := by
  decide +kernel
def t153765 : CertTree := (.conflictDup 4 6 7 9)
theorem t153765_ok : checkTreeNode 12 85 12 [3,1,0,0,6,11,10,9,8,5,2] [] [] t153765 = true := by
  decide +kernel
def t153764 : CertTree := (.conflictDup 3 5 7 9)
theorem t153764_ok : checkTreeNode 12 85 12 [3,1,0,11,6,0,10,9,8,5,2] [] [] t153764 = true := by
  decide +kernel
def t153763 : CertTree := (.conflictDup 0 3 8 11)
theorem t153763_ok : checkTreeNode 12 85 12 [3,1,11,0,6,0,10,9,8,5,2] [] [] t153763 = true := by
  decide +kernel
def t153762 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t153762_ok : checkTreeNode 12 85 12 [3,1,0,0,6,0,10,9,8,5,2] [11] [] t153762 = true := by
  decide +kernel
def t153761 : CertTree := (.branch false t183640 [(2,t183641),(3,t183642)])
theorem t153761_ok : checkTreeNode 12 85 12 [3,1,0,0,6,10,11,9,8,5,2] [] [] t153761 = true := by
  dsimp only [t153761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183640_ok,t183641_ok,t183642_ok]
  decide +kernel
def t153760 : CertTree := (.conflictDup 3 5 7 9)
theorem t153760_ok : checkTreeNode 12 85 12 [3,1,0,11,6,10,0,9,8,5,2] [] [] t153760 = true := by
  decide +kernel
def t153759 : CertTree := (.conflictDup 0 3 8 11)
theorem t153759_ok : checkTreeNode 12 85 12 [3,1,11,0,6,10,0,9,8,5,2] [] [] t153759 = true := by
  decide +kernel
def t153758 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t153758_ok : checkTreeNode 12 85 12 [3,1,0,0,6,10,0,9,8,5,2] [11] [] t153758 = true := by
  decide +kernel
def t153757 : CertTree := (.branch false t183637 [(2,t183638),(5,t183639)])
theorem t153757_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,11,9,8,5,2] [] [] t153757 = true := by
  dsimp only [t153757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183637_ok,t183638_ok,t183639_ok]
  decide +kernel
def t153756 : CertTree := (.conflictDup 4 6 7 9)
theorem t153756_ok : checkTreeNode 12 85 12 [3,1,0,10,6,11,0,9,8,5,2] [] [] t153756 = true := by
  decide +kernel
def t153755 : CertTree := (.conflictDup 0 3 8 11)
theorem t153755_ok : checkTreeNode 12 85 12 [3,1,11,10,6,0,0,9,8,5,2] [] [] t153755 = true := by
  decide +kernel
def t153754 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t153754_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,0,9,8,5,2] [11] [] t153754 = true := by
  decide +kernel
def t153753 : CertTree := (.branch false t183634 [(2,t183635),(3,t183636)])
theorem t153753_ok : checkTreeNode 12 85 12 [3,1,0,0,6,11,9,10,8,5,2] [] [] t153753 = true := by
  dsimp only [t153753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183634_ok,t183635_ok,t183636_ok]
  decide +kernel
def t153752 : CertTree := (.branch false t183631 [(2,t183632),(5,t183633)])
theorem t153752_ok : checkTreeNode 12 85 12 [3,1,0,11,6,0,9,10,8,5,2] [] [] t153752 = true := by
  dsimp only [t153752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183631_ok,t183632_ok,t183633_ok]
  decide +kernel
def t153751 : CertTree := (.conflictDup 0 3 8 11)
theorem t153751_ok : checkTreeNode 12 85 12 [3,1,11,0,6,0,9,10,8,5,2] [] [] t153751 = true := by
  decide +kernel
def t153750 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t153750_ok : checkTreeNode 12 85 12 [3,1,0,0,6,0,9,10,8,5,2] [11] [] t153750 = true := by
  decide +kernel
def t153749 : CertTree := (.conflictDup 5 7 7 9)
theorem t153749_ok : checkTreeNode 12 85 12 [3,1,0,0,6,10,9,11,8,5,2] [] [] t153749 = true := by
  decide +kernel
def t153748 : CertTree := (.branch false t183628 [(2,t183629),(7,t183630)])
theorem t153748_ok : checkTreeNode 12 85 12 [3,1,0,11,6,10,9,0,8,5,2] [] [] t153748 = true := by
  dsimp only [t153748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183628_ok,t183629_ok,t183630_ok]
  decide +kernel
def t153747 : CertTree := (.conflictDup 0 3 8 11)
theorem t153747_ok : checkTreeNode 12 85 12 [3,1,11,0,6,10,9,0,8,5,2] [] [] t153747 = true := by
  decide +kernel
def t153746 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t153746_ok : checkTreeNode 12 85 12 [3,1,0,0,6,10,9,0,8,5,2] [11] [] t153746 = true := by
  decide +kernel
def t153745 : CertTree := (.branch false t183625 [(2,t183626),(5,t183627)])
theorem t153745_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,9,11,8,5,2] [] [] t153745 = true := by
  dsimp only [t153745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183625_ok,t183626_ok,t183627_ok]
  decide +kernel
def t153744 : CertTree := (.branch false t183622 [(2,t183623),(7,t183624)])
theorem t153744_ok : checkTreeNode 12 85 12 [3,1,0,10,6,11,9,0,8,5,2] [] [] t153744 = true := by
  dsimp only [t153744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183622_ok,t183623_ok,t183624_ok]
  decide +kernel
def t153743 : CertTree := (.conflictDup 0 3 8 11)
theorem t153743_ok : checkTreeNode 12 85 12 [3,1,11,10,6,0,9,0,8,5,2] [] [] t153743 = true := by
  decide +kernel
def t153742 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t153742_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,9,0,8,5,2] [11] [] t153742 = true := by
  decide +kernel
def t153741 : CertTree := (.conflictDup 4 6 7 9)
theorem t153741_ok : checkTreeNode 12 85 12 [3,1,0,0,6,11,10,8,9,5,2] [] [] t153741 = true := by
  decide +kernel
def t153740 : CertTree := (.conflictDup 3 5 7 9)
theorem t153740_ok : checkTreeNode 12 85 12 [3,1,0,11,6,0,10,8,9,5,2] [] [] t153740 = true := by
  decide +kernel
def t153739 : CertTree := (.dual 3 [(1,p 0xf18c5162106)] [])
theorem t153739_ok : checkTreeNode 12 85 12 [3,1,11,0,6,0,10,8,9,5,2] [] [] t153739 = true := by
  decide +kernel
def t153738 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t153738_ok : checkTreeNode 12 85 12 [3,1,0,0,6,0,10,8,9,5,2] [11] [] t153738 = true := by
  decide +kernel
def t153737 : CertTree := (.conflictDup 4 6 8 10)
theorem t153737_ok : checkTreeNode 12 85 12 [3,1,0,0,6,10,9,8,11,5,2] [] [] t153737 = true := by
  decide +kernel
def t153736 : CertTree := (.conflictDup 3 5 6 8)
theorem t153736_ok : checkTreeNode 12 85 12 [3,1,0,11,6,10,9,8,0,5,2] [] [] t153736 = true := by
  decide +kernel
def t153735 : CertTree := (.advance 1 3 t183621)
theorem t153735_ok : checkTreeNode 12 85 12 [3,1,11,0,6,10,9,8,0,5,2] [] [] t153735 = true := by
  dsimp only [t153735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183621_ok]
  decide +kernel
def t153734 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153734_ok : checkTreeNode 12 85 12 [3,1,0,0,6,10,9,8,0,5,2] [11] [] t153734 = true := by
  decide +kernel
def t153733 : CertTree := (.conflictDup 3 5 8 10)
theorem t153733_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,9,8,11,5,2] [] [] t153733 = true := by
  decide +kernel
def t153732 : CertTree := (.conflictDup 4 6 6 8)
theorem t153732_ok : checkTreeNode 12 85 12 [3,1,0,10,6,11,9,8,0,5,2] [] [] t153732 = true := by
  decide +kernel
def t153731 : CertTree := (.advance 1 3 t183620)
theorem t153731_ok : checkTreeNode 12 85 12 [3,1,11,10,6,0,9,8,0,5,2] [] [] t153731 = true := by
  dsimp only [t153731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183620_ok]
  decide +kernel
def t153730 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153730_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,9,8,0,5,2] [11] [] t153730 = true := by
  decide +kernel
def t153729 : CertTree := (.branch false t183616 [(3,t183617),(5,t183618),(8,t183619)])
theorem t153729_ok : checkTreeNode 12 85 12 [3,1,10,0,6,0,9,8,0,5,2] [] [] t153729 = true := by
  dsimp only [t153729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183616_ok,t183617_ok,t183618_ok,t183619_ok]
  decide +kernel
def t153728 : CertTree := (.conflictDup 6 8 8 11)
theorem t153728_ok : checkTreeNode 12 85 12 [3,1,0,0,6,9,10,8,11,5,2] [] [] t153728 = true := by
  decide +kernel
def t153727 : CertTree := (.branch false t183613 [(2,t183614),(8,t183615)])
theorem t153727_ok : checkTreeNode 12 85 12 [3,1,0,11,6,9,10,8,0,5,2] [] [] t153727 = true := by
  dsimp only [t153727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183613_ok,t183614_ok,t183615_ok]
  decide +kernel
def t153726 : CertTree := (.conflictDup 0 3 4 6)
theorem t153726_ok : checkTreeNode 12 85 12 [3,1,11,0,6,9,10,8,0,5,2] [] [] t153726 = true := by
  decide +kernel
def t153725 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153725_ok : checkTreeNode 12 85 12 [3,1,0,0,6,9,10,8,0,5,2] [11] [] t153725 = true := by
  decide +kernel
def t153724 : CertTree := (.conflictDup 3 5 8 10)
theorem t153724_ok : checkTreeNode 12 85 12 [3,1,0,10,6,9,0,8,11,5,2] [] [] t153724 = true := by
  decide +kernel
def t153723 : CertTree := (.branch false t183610 [(2,t183611),(8,t183612)])
theorem t153723_ok : checkTreeNode 12 85 12 [3,1,0,10,6,9,11,8,0,5,2] [] [] t153723 = true := by
  dsimp only [t153723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183610_ok,t183611_ok,t183612_ok]
  decide +kernel
def t153722 : CertTree := (.conflictDup 0 3 4 6)
theorem t153722_ok : checkTreeNode 12 85 12 [3,1,11,10,6,9,0,8,0,5,2] [] [] t153722 = true := by
  decide +kernel
def t153721 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153721_ok : checkTreeNode 12 85 12 [3,1,0,10,6,9,0,8,0,5,2] [11] [] t153721 = true := by
  decide +kernel
def t153720 : CertTree := (.conflictDup 6 8 8 11)
theorem t153720_ok : checkTreeNode 12 85 12 [3,1,0,9,6,0,10,8,11,5,2] [] [] t153720 = true := by
  decide +kernel
def t153719 : CertTree := (.branch false t183607 [(2,t183608),(8,t183609)])
theorem t153719_ok : checkTreeNode 12 85 12 [3,1,0,9,6,11,10,8,0,5,2] [] [] t153719 = true := by
  dsimp only [t153719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183607_ok,t183608_ok,t183609_ok]
  decide +kernel
def t153718 : CertTree := (.conflictDup 0 3 3 5)
theorem t153718_ok : checkTreeNode 12 85 12 [3,1,11,9,6,0,10,8,0,5,2] [] [] t153718 = true := by
  decide +kernel
def t153717 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153717_ok : checkTreeNode 12 85 12 [3,1,0,9,6,0,10,8,0,5,2] [11] [] t153717 = true := by
  decide +kernel
def t153716 : CertTree := (.conflictDup 4 6 8 10)
theorem t153716_ok : checkTreeNode 12 85 12 [3,1,0,9,6,10,0,8,11,5,2] [] [] t153716 = true := by
  decide +kernel
def t153715 : CertTree := (.branch false t183604 [(2,t183605),(8,t183606)])
theorem t153715_ok : checkTreeNode 12 85 12 [3,1,0,9,6,10,11,8,0,5,2] [] [] t153715 = true := by
  dsimp only [t153715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183604_ok,t183605_ok,t183606_ok]
  decide +kernel
def t153714 : CertTree := (.conflictDup 0 3 3 5)
theorem t153714_ok : checkTreeNode 12 85 12 [3,1,11,9,6,10,0,8,0,5,2] [] [] t153714 = true := by
  decide +kernel
def t153713 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153713_ok : checkTreeNode 12 85 12 [3,1,0,9,6,10,0,8,0,5,2] [11] [] t153713 = true := by
  decide +kernel
def t153712 : CertTree := (.conflictDup 5 7 7 9)
theorem t153712_ok : checkTreeNode 12 85 12 [3,1,0,0,6,11,8,10,9,5,2] [] [] t153712 = true := by
  decide +kernel
def t153711 : CertTree := (.branch false t183601 [(2,t183602),(5,t183603)])
theorem t153711_ok : checkTreeNode 12 85 12 [3,1,0,11,6,0,8,10,9,5,2] [] [] t153711 = true := by
  dsimp only [t153711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183601_ok,t183602_ok,t183603_ok]
  decide +kernel
def t153710 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t153710_ok : checkTreeNode 12 85 12 [3,1,11,0,6,0,8,10,9,5,2] [] [] t153710 = true := by
  decide +kernel
def t153709 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t153709_ok : checkTreeNode 12 85 12 [3,1,0,0,6,0,8,10,9,5,2] [11] [] t153709 = true := by
  decide +kernel
def t153708 : CertTree := (.conflictDup 5 7 8 11)
theorem t153708_ok : checkTreeNode 12 85 12 [3,1,0,0,6,10,8,9,11,5,2] [] [] t153708 = true := by
  decide +kernel
def t153707 : CertTree := (.conflictDup 3 5 6 8)
theorem t153707_ok : checkTreeNode 12 85 12 [3,1,0,11,6,10,8,9,0,5,2] [] [] t153707 = true := by
  decide +kernel
def t153706 : CertTree := (.advance 1 3 t183600)
theorem t153706_ok : checkTreeNode 12 85 12 [3,1,11,0,6,10,8,9,0,5,2] [] [] t153706 = true := by
  dsimp only [t153706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183600_ok]
  decide +kernel
def t153705 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153705_ok : checkTreeNode 12 85 12 [3,1,0,0,6,10,8,9,0,5,2] [11] [] t153705 = true := by
  decide +kernel
def t153704 : CertTree := (.conflictDup 3 5 8 10)
theorem t153704_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,8,9,11,5,2] [] [] t153704 = true := by
  decide +kernel
def t153703 : CertTree := (.conflictDup 4 6 6 8)
theorem t153703_ok : checkTreeNode 12 85 12 [3,1,0,10,6,11,8,9,0,5,2] [] [] t153703 = true := by
  decide +kernel
def t153702 : CertTree := (.advance 1 3 t183599)
theorem t153702_ok : checkTreeNode 12 85 12 [3,1,11,10,6,0,8,9,0,5,2] [] [] t153702 = true := by
  dsimp only [t153702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183599_ok]
  decide +kernel
def t153701 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153701_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,8,9,0,5,2] [11] [] t153701 = true := by
  decide +kernel
def t153700 : CertTree := (.branch false t183595 [(3,t183596),(5,t183597),(8,t183598)])
theorem t153700_ok : checkTreeNode 12 85 12 [3,1,10,0,6,0,8,9,0,5,2] [] [] t153700 = true := by
  dsimp only [t153700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183595_ok,t183596_ok,t183597_ok,t183598_ok]
  decide +kernel
def t153699 : CertTree := (.conflictDup 6 8 8 11)
theorem t153699_ok : checkTreeNode 12 85 12 [3,1,0,0,6,9,8,10,11,5,2] [] [] t153699 = true := by
  decide +kernel
def t153698 : CertTree := (.conflictDup 3 5 5 7)
theorem t153698_ok : checkTreeNode 12 85 12 [3,1,0,11,6,9,8,10,0,5,2] [] [] t153698 = true := by
  decide +kernel
def t153697 : CertTree := (.conflictDup 0 3 4 6)
theorem t153697_ok : checkTreeNode 12 85 12 [3,1,11,0,6,9,8,10,0,5,2] [] [] t153697 = true := by
  decide +kernel
def t153696 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153696_ok : checkTreeNode 12 85 12 [3,1,0,0,6,9,8,10,0,5,2] [11] [] t153696 = true := by
  decide +kernel
def t153695 : CertTree := (.conflictDup 3 5 8 10)
theorem t153695_ok : checkTreeNode 12 85 12 [3,1,0,10,6,9,8,0,11,5,2] [] [] t153695 = true := by
  decide +kernel
def t153694 : CertTree := (.branch false t183592 [(2,t183593),(8,t183594)])
theorem t153694_ok : checkTreeNode 12 85 12 [3,1,0,10,6,9,8,11,0,5,2] [] [] t153694 = true := by
  dsimp only [t153694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183592_ok,t183593_ok,t183594_ok]
  decide +kernel
def t153693 : CertTree := (.conflictDup 0 3 4 6)
theorem t153693_ok : checkTreeNode 12 85 12 [3,1,11,10,6,9,8,0,0,5,2] [] [] t153693 = true := by
  decide +kernel
def t153692 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153692_ok : checkTreeNode 12 85 12 [3,1,0,10,6,9,8,0,0,5,2] [11] [] t153692 = true := by
  decide +kernel
def t153691 : CertTree := (.conflictDup 6 8 8 11)
theorem t153691_ok : checkTreeNode 12 85 12 [3,1,0,9,6,0,8,10,11,5,2] [] [] t153691 = true := by
  decide +kernel
def t153690 : CertTree := (.branch false t183589 [(2,t183590),(8,t183591)])
theorem t153690_ok : checkTreeNode 12 85 12 [3,1,0,9,6,11,8,10,0,5,2] [] [] t153690 = true := by
  dsimp only [t153690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183589_ok,t183590_ok,t183591_ok]
  decide +kernel
def t153689 : CertTree := (.conflictDup 0 3 3 5)
theorem t153689_ok : checkTreeNode 12 85 12 [3,1,11,9,6,0,8,10,0,5,2] [] [] t153689 = true := by
  decide +kernel
def t153688 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153688_ok : checkTreeNode 12 85 12 [3,1,0,9,6,0,8,10,0,5,2] [11] [] t153688 = true := by
  decide +kernel
def t153687 : CertTree := (.conflictDup 5 7 8 11)
theorem t153687_ok : checkTreeNode 12 85 12 [3,1,0,9,6,10,8,0,11,5,2] [] [] t153687 = true := by
  decide +kernel
def t153686 : CertTree := (.branch false t183586 [(2,t183587),(8,t183588)])
theorem t153686_ok : checkTreeNode 12 85 12 [3,1,0,9,6,10,8,11,0,5,2] [] [] t153686 = true := by
  dsimp only [t153686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183586_ok,t183587_ok,t183588_ok]
  decide +kernel
def t153685 : CertTree := (.conflictDup 0 4 4 7)
theorem t153685_ok : checkTreeNode 12 85 12 [3,1,11,9,6,10,8,0,0,5,2] [] [] t153685 = true := by
  decide +kernel
def t153684 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153684_ok : checkTreeNode 12 85 12 [3,1,0,9,6,10,8,0,0,5,2] [11] [] t153684 = true := by
  decide +kernel
def t114119 : CertTree := (.branch false t153794 [(2,t153795),(4,t153796),(6,t153797)])
theorem t114119_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,0,10,9,5,2] [] [] t114119 = true := by
  dsimp only [t114119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153794_ok,t153795_ok,t153796_ok,t153797_ok]
  decide +kernel
def t114118 : CertTree := (.conflictDup 5 7 8 11)
theorem t114118_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,10,0,9,5,2] [] [] t114118 = true := by
  decide +kernel
def t114117 : CertTree := (.conflictDup 4 6 8 11)
theorem t114117_ok : checkTreeNode 12 85 11 [3,1,0,8,10,6,0,0,9,5,2] [] [] t114117 = true := by
  decide +kernel
def t114116 : CertTree := (.conflictDup 0 3 8 10)
theorem t114116_ok : checkTreeNode 12 85 11 [3,1,10,8,0,6,0,0,9,5,2] [] [] t114116 = true := by
  decide +kernel
def t114115 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t114115_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,0,0,9,5,2] [10] [] t114115 = true := by
  decide +kernel
def t114114 : CertTree := (.branch false t153790 [(2,t153791),(4,t153792),(6,t153793)])
theorem t114114_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,0,9,10,5,2] [] [] t114114 = true := by
  dsimp only [t114114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153790_ok,t153791_ok,t153792_ok,t153793_ok]
  decide +kernel
def t114113 : CertTree := (.branch false t153786 [(2,t153787),(4,t153788),(8,t153789)])
theorem t114113_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,10,9,0,5,2] [] [] t114113 = true := by
  dsimp only [t114113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153786_ok,t153787_ok,t153788_ok,t153789_ok]
  decide +kernel
def t114112 : CertTree := (.branch false t153782 [(2,t153783),(6,t153784),(8,t153785)])
theorem t114112_ok : checkTreeNode 12 85 11 [3,1,0,8,10,6,0,9,0,5,2] [] [] t114112 = true := by
  dsimp only [t114112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153782_ok,t153783_ok,t153784_ok,t153785_ok]
  decide +kernel
def t114111 : CertTree := (.dual 4 [(1,p 0xb9294111ce61a2948),(1,p 0x739c294a)] [])
theorem t114111_ok : checkTreeNode 12 85 11 [3,1,10,8,0,6,0,9,0,5,2] [] [] t114111 = true := by
  decide +kernel
def t114110 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t114110_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,0,9,0,5,2] [10] [] t114110 = true := by
  decide +kernel
def t114109 : CertTree := (.conflictDup 5 7 8 10)
theorem t114109_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,9,0,10,5,2] [] [] t114109 = true := by
  decide +kernel
def t114108 : CertTree := (.branch false t153778 [(2,t153779),(4,t153780),(8,t153781)])
theorem t114108_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,9,10,0,5,2] [] [] t114108 = true := by
  dsimp only [t114108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153778_ok,t153779_ok,t153780_ok,t153781_ok]
  decide +kernel
def t114107 : CertTree := (.branch false t153774 [(2,t153775),(7,t153776),(8,t153777)])
theorem t114107_ok : checkTreeNode 12 85 11 [3,1,0,8,10,6,9,0,0,5,2] [] [] t114107 = true := by
  dsimp only [t114107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153774_ok,t153775_ok,t153776_ok,t153777_ok]
  decide +kernel
def t114106 : CertTree := (.dual 4 [(1,p 0x5d121071a2948),(1,p 0x4c8420294a),(1,p 0x4210)] [])
theorem t114106_ok : checkTreeNode 12 85 11 [3,1,10,8,0,6,9,0,0,5,2] [] [] t114106 = true := by
  decide +kernel
def t114105 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t114105_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,9,0,0,5,2] [10] [] t114105 = true := by
  decide +kernel
def t114104 : CertTree := (.conflictDup 3 5 8 11)
theorem t114104_ok : checkTreeNode 12 85 11 [3,1,0,8,9,6,0,0,10,5,2] [] [] t114104 = true := by
  decide +kernel
def t114103 : CertTree := (.branch false t153770 [(2,t153771),(6,t153772),(8,t153773)])
theorem t114103_ok : checkTreeNode 12 85 11 [3,1,0,8,9,6,0,10,0,5,2] [] [] t114103 = true := by
  dsimp only [t114103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153770_ok,t153771_ok,t153772_ok,t153773_ok]
  decide +kernel
def t114102 : CertTree := (.branch false t153766 [(2,t153767),(7,t153768),(8,t153769)])
theorem t114102_ok : checkTreeNode 12 85 11 [3,1,0,8,9,6,10,0,0,5,2] [] [] t114102 = true := by
  dsimp only [t114102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153766_ok,t153767_ok,t153768_ok,t153769_ok]
  decide +kernel
def t114101 : CertTree := (.dual 6 [(1,p 0xbae890730739439c8)] [])
theorem t114101_ok : checkTreeNode 12 85 11 [3,1,10,8,9,6,0,0,0,5,2] [] [] t114101 = true := by
  decide +kernel
def t114100 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t114100_ok : checkTreeNode 12 85 11 [3,1,0,8,9,6,0,0,0,5,2] [10] [] t114100 = true := by
  decide +kernel
def t114099 : CertTree := (.branch false t153762 [(2,t153763),(3,t153764),(5,t153765)])
theorem t114099_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,10,9,8,5,2] [] [] t114099 = true := by
  dsimp only [t114099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153762_ok,t153763_ok,t153764_ok,t153765_ok]
  decide +kernel
def t114098 : CertTree := (.branch false t153758 [(2,t153759),(3,t153760),(6,t153761)])
theorem t114098_ok : checkTreeNode 12 85 11 [3,1,0,0,6,10,0,9,8,5,2] [] [] t114098 = true := by
  dsimp only [t114098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153758_ok,t153759_ok,t153760_ok,t153761_ok]
  decide +kernel
def t114097 : CertTree := (.branch false t153754 [(2,t153755),(5,t153756),(6,t153757)])
theorem t114097_ok : checkTreeNode 12 85 11 [3,1,0,10,6,0,0,9,8,5,2] [] [] t114097 = true := by
  dsimp only [t114097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153754_ok,t153755_ok,t153756_ok,t153757_ok]
  decide +kernel
def t114096 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t114096_ok : checkTreeNode 12 85 11 [3,1,10,0,6,0,0,9,8,5,2] [] [] t114096 = true := by
  decide +kernel
def t114095 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t114095_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,0,9,8,5,2] [10] [] t114095 = true := by
  decide +kernel
def t114094 : CertTree := (.branch false t153750 [(2,t153751),(3,t153752),(5,t153753)])
theorem t114094_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,9,10,8,5,2] [] [] t114094 = true := by
  dsimp only [t114094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153750_ok,t153751_ok,t153752_ok,t153753_ok]
  decide +kernel
def t114093 : CertTree := (.branch false t153746 [(2,t153747),(3,t153748),(7,t153749)])
theorem t114093_ok : checkTreeNode 12 85 11 [3,1,0,0,6,10,9,0,8,5,2] [] [] t114093 = true := by
  dsimp only [t114093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153746_ok,t153747_ok,t153748_ok,t153749_ok]
  decide +kernel
def t114092 : CertTree := (.branch false t153742 [(2,t153743),(5,t153744),(7,t153745)])
theorem t114092_ok : checkTreeNode 12 85 11 [3,1,0,10,6,0,9,0,8,5,2] [] [] t114092 = true := by
  dsimp only [t114092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153742_ok,t153743_ok,t153744_ok,t153745_ok]
  decide +kernel
def t114091 : CertTree := (.dual 2 [(1,p 0x42103463142908)] [])
theorem t114091_ok : checkTreeNode 12 85 11 [3,1,10,0,6,0,9,0,8,5,2] [] [] t114091 = true := by
  decide +kernel
def t114090 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t114090_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,9,0,8,5,2] [10] [] t114090 = true := by
  decide +kernel
def t114089 : CertTree := (.branch false t153738 [(2,t153739),(3,t153740),(5,t153741)])
theorem t114089_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,10,8,9,5,2] [] [] t114089 = true := by
  dsimp only [t114089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153738_ok,t153739_ok,t153740_ok,t153741_ok]
  decide +kernel
def t114088 : CertTree := (.conflictDup 4 6 8 11)
theorem t114088_ok : checkTreeNode 12 85 11 [3,1,0,0,6,10,0,8,9,5,2] [] [] t114088 = true := by
  decide +kernel
def t114087 : CertTree := (.conflictDup 3 5 8 11)
theorem t114087_ok : checkTreeNode 12 85 11 [3,1,0,10,6,0,0,8,9,5,2] [] [] t114087 = true := by
  decide +kernel
def t114086 : CertTree := (.conflictDup 0 3 8 10)
theorem t114086_ok : checkTreeNode 12 85 11 [3,1,10,0,6,0,0,8,9,5,2] [] [] t114086 = true := by
  decide +kernel
def t114085 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t114085_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,0,8,9,5,2] [10] [] t114085 = true := by
  decide +kernel
def t114084 : CertTree := (.conflictDup 6 8 8 11)
theorem t114084_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,9,8,10,5,2] [] [] t114084 = true := by
  decide +kernel
def t114083 : CertTree := (.branch false t153734 [(2,t153735),(3,t153736),(8,t153737)])
theorem t114083_ok : checkTreeNode 12 85 11 [3,1,0,0,6,10,9,8,0,5,2] [] [] t114083 = true := by
  dsimp only [t114083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153734_ok,t153735_ok,t153736_ok,t153737_ok]
  decide +kernel
def t114082 : CertTree := (.branch false t153730 [(2,t153731),(5,t153732),(8,t153733)])
theorem t114082_ok : checkTreeNode 12 85 11 [3,1,0,10,6,0,9,8,0,5,2] [] [] t114082 = true := by
  dsimp only [t114082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153730_ok,t153731_ok,t153732_ok,t153733_ok]
  decide +kernel
def t114081 : CertTree := (.advance 1 3 t153729)
theorem t114081_ok : checkTreeNode 12 85 11 [3,1,10,0,6,0,9,8,0,5,2] [] [] t114081 = true := by
  dsimp only [t114081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153729_ok]
  decide +kernel
def t114080 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t114080_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,9,8,0,5,2] [10] [] t114080 = true := by
  decide +kernel
def t114079 : CertTree := (.conflictDup 4 6 8 10)
theorem t114079_ok : checkTreeNode 12 85 11 [3,1,0,0,6,9,0,8,10,5,2] [] [] t114079 = true := by
  decide +kernel
def t114078 : CertTree := (.branch false t153725 [(2,t153726),(3,t153727),(8,t153728)])
theorem t114078_ok : checkTreeNode 12 85 11 [3,1,0,0,6,9,10,8,0,5,2] [] [] t114078 = true := by
  dsimp only [t114078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153725_ok,t153726_ok,t153727_ok,t153728_ok]
  decide +kernel
def t114077 : CertTree := (.branch false t153721 [(2,t153722),(6,t153723),(8,t153724)])
theorem t114077_ok : checkTreeNode 12 85 11 [3,1,0,10,6,9,0,8,0,5,2] [] [] t114077 = true := by
  dsimp only [t114077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153721_ok,t153722_ok,t153723_ok,t153724_ok]
  decide +kernel
def t114076 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t114076_ok : checkTreeNode 12 85 11 [3,1,10,0,6,9,0,8,0,5,2] [] [] t114076 = true := by
  decide +kernel
def t114075 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t114075_ok : checkTreeNode 12 85 11 [3,1,0,0,6,9,0,8,0,5,2] [10] [] t114075 = true := by
  decide +kernel
def t114074 : CertTree := (.conflictDup 3 5 8 10)
theorem t114074_ok : checkTreeNode 12 85 11 [3,1,0,9,6,0,0,8,10,5,2] [] [] t114074 = true := by
  decide +kernel
def t114073 : CertTree := (.branch false t153717 [(2,t153718),(5,t153719),(8,t153720)])
theorem t114073_ok : checkTreeNode 12 85 11 [3,1,0,9,6,0,10,8,0,5,2] [] [] t114073 = true := by
  dsimp only [t114073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153717_ok,t153718_ok,t153719_ok,t153720_ok]
  decide +kernel
def t114072 : CertTree := (.branch false t153713 [(2,t153714),(6,t153715),(8,t153716)])
theorem t114072_ok : checkTreeNode 12 85 11 [3,1,0,9,6,10,0,8,0,5,2] [] [] t114072 = true := by
  dsimp only [t114072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153713_ok,t153714_ok,t153715_ok,t153716_ok]
  decide +kernel
def t114071 : CertTree := (.dual 10000 [(64,p 0x172d282688e62863103186),(1019,p 0xb9694134473143188),(63,p 0xb9294134473143188),(128,p 0x5c94a08a2398a),(382,p 0xb4a489e318a),(446,p 0x94a479a318a),(382,p 0x1e318c)] [])
theorem t114071_ok : checkTreeNode 12 85 11 [3,1,10,9,6,0,0,8,0,5,2] [] [] t114071 = true := by
  decide +kernel
def t114070 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t114070_ok : checkTreeNode 12 85 11 [3,1,0,9,6,0,0,8,0,5,2] [10] [] t114070 = true := by
  decide +kernel
def t114069 : CertTree := (.branch false t153709 [(2,t153710),(3,t153711),(5,t153712)])
theorem t114069_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,8,10,9,5,2] [] [] t114069 = true := by
  dsimp only [t114069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153709_ok,t153710_ok,t153711_ok,t153712_ok]
  decide +kernel
def t114068 : CertTree := (.conflictDup 4 6 8 11)
theorem t114068_ok : checkTreeNode 12 85 11 [3,1,0,0,6,10,8,0,9,5,2] [] [] t114068 = true := by
  decide +kernel
def t114067 : CertTree := (.conflictDup 3 5 8 11)
theorem t114067_ok : checkTreeNode 12 85 11 [3,1,0,10,6,0,8,0,9,5,2] [] [] t114067 = true := by
  decide +kernel
def t114066 : CertTree := (.conflictDup 0 3 8 10)
theorem t114066_ok : checkTreeNode 12 85 11 [3,1,10,0,6,0,8,0,9,5,2] [] [] t114066 = true := by
  decide +kernel
def t114065 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t114065_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,8,0,9,5,2] [10] [] t114065 = true := by
  decide +kernel
def t114064 : CertTree := (.conflictDup 6 8 8 11)
theorem t114064_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,8,9,10,5,2] [] [] t114064 = true := by
  decide +kernel
def t114063 : CertTree := (.branch false t153705 [(2,t153706),(3,t153707),(8,t153708)])
theorem t114063_ok : checkTreeNode 12 85 11 [3,1,0,0,6,10,8,9,0,5,2] [] [] t114063 = true := by
  dsimp only [t114063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153705_ok,t153706_ok,t153707_ok,t153708_ok]
  decide +kernel
def t114062 : CertTree := (.branch false t153701 [(2,t153702),(5,t153703),(8,t153704)])
theorem t114062_ok : checkTreeNode 12 85 11 [3,1,0,10,6,0,8,9,0,5,2] [] [] t114062 = true := by
  dsimp only [t114062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153701_ok,t153702_ok,t153703_ok,t153704_ok]
  decide +kernel
def t114061 : CertTree := (.advance 1 3 t153700)
theorem t114061_ok : checkTreeNode 12 85 11 [3,1,10,0,6,0,8,9,0,5,2] [] [] t114061 = true := by
  dsimp only [t114061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153700_ok]
  decide +kernel
def t114060 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t114060_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,8,9,0,5,2] [10] [] t114060 = true := by
  decide +kernel
def t114059 : CertTree := (.conflictDup 5 7 8 11)
theorem t114059_ok : checkTreeNode 12 85 11 [3,1,0,0,6,9,8,0,10,5,2] [] [] t114059 = true := by
  decide +kernel
def t114058 : CertTree := (.branch false t153696 [(2,t153697),(3,t153698),(8,t153699)])
theorem t114058_ok : checkTreeNode 12 85 11 [3,1,0,0,6,9,8,10,0,5,2] [] [] t114058 = true := by
  dsimp only [t114058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153696_ok,t153697_ok,t153698_ok,t153699_ok]
  decide +kernel
def t114057 : CertTree := (.branch false t153692 [(2,t153693),(7,t153694),(8,t153695)])
theorem t114057_ok : checkTreeNode 12 85 11 [3,1,0,10,6,9,8,0,0,5,2] [] [] t114057 = true := by
  dsimp only [t114057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153692_ok,t153693_ok,t153694_ok,t153695_ok]
  decide +kernel
def t114056 : CertTree := (.dual 1 [(1,p 0x4c84202108)] [])
theorem t114056_ok : checkTreeNode 12 85 11 [3,1,10,0,6,9,8,0,0,5,2] [] [] t114056 = true := by
  decide +kernel
def t114055 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t114055_ok : checkTreeNode 12 85 11 [3,1,0,0,6,9,8,0,0,5,2] [10] [] t114055 = true := by
  decide +kernel
def t114054 : CertTree := (.conflictDup 3 5 8 10)
theorem t114054_ok : checkTreeNode 12 85 11 [3,1,0,9,6,0,8,0,10,5,2] [] [] t114054 = true := by
  decide +kernel
def t114053 : CertTree := (.branch false t153688 [(2,t153689),(5,t153690),(8,t153691)])
theorem t114053_ok : checkTreeNode 12 85 11 [3,1,0,9,6,0,8,10,0,5,2] [] [] t114053 = true := by
  dsimp only [t114053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153688_ok,t153689_ok,t153690_ok,t153691_ok]
  decide +kernel
def t114052 : CertTree := (.branch false t153684 [(2,t153685),(7,t153686),(8,t153687)])
theorem t114052_ok : checkTreeNode 12 85 11 [3,1,0,9,6,10,8,0,0,5,2] [] [] t114052 = true := by
  dsimp only [t114052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153684_ok,t153685_ok,t153686_ok,t153687_ok]
  decide +kernel
def t114051 : CertTree := (.dual 10000 [(3333,p 0x5d121071e318a),(3334,p 0x4210)] [])
theorem t114051_ok : checkTreeNode 12 85 11 [3,1,10,9,6,0,8,0,0,5,2] [] [] t114051 = true := by
  decide +kernel
def t114050 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t114050_ok : checkTreeNode 12 85 11 [3,1,0,9,6,0,8,0,0,5,2] [10] [] t114050 = true := by
  decide +kernel
def t75109 : CertTree := (.branch false t114115 [(2,t114116),(4,t114117),(6,t114118),(7,t114119)])
theorem t75109_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,0,0,9,5,2] [] [] t75109 = true := by
  dsimp only [t75109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114115_ok,t114116_ok,t114117_ok,t114118_ok,t114119_ok]
  decide +kernel
def t75108 : CertTree := (.branch false t114110 [(2,t114111),(4,t114112),(6,t114113),(8,t114114)])
theorem t75108_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,0,9,0,5,2] [] [] t75108 = true := by
  dsimp only [t75108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114110_ok,t114111_ok,t114112_ok,t114113_ok,t114114_ok]
  decide +kernel
def t75107 : CertTree := (.branch false t114105 [(2,t114106),(4,t114107),(7,t114108),(8,t114109)])
theorem t75107_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,9,0,0,5,2] [] [] t75107 = true := by
  dsimp only [t75107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114105_ok,t114106_ok,t114107_ok,t114108_ok,t114109_ok]
  decide +kernel
def t75106 : CertTree := (.branch false t114100 [(2,t114101),(6,t114102),(7,t114103),(8,t114104)])
theorem t75106_ok : checkTreeNode 12 85 10 [3,1,0,8,9,6,0,0,0,5,2] [] [] t75106 = true := by
  dsimp only [t75106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114100_ok,t114101_ok,t114102_ok,t114103_ok,t114104_ok]
  decide +kernel
def t75105 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t75105_ok : checkTreeNode 12 85 10 [3,1,9,8,0,6,0,0,0,5,2] [] [] t75105 = true := by
  decide +kernel
def t75104 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t75104_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,0,0,0,5,2] [9] [] t75104 = true := by
  decide +kernel
def t75103 : CertTree := (.branch false t114095 [(2,t114096),(3,t114097),(5,t114098),(6,t114099)])
theorem t75103_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,0,9,8,5,2] [] [] t75103 = true := by
  dsimp only [t75103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114095_ok,t114096_ok,t114097_ok,t114098_ok,t114099_ok]
  decide +kernel
def t75102 : CertTree := (.branch false t114090 [(2,t114091),(3,t114092),(5,t114093),(7,t114094)])
theorem t75102_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,9,0,8,5,2] [] [] t75102 = true := by
  dsimp only [t75102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114090_ok,t114091_ok,t114092_ok,t114093_ok,t114094_ok]
  decide +kernel
def t75101 : CertTree := (.conflictDup 4 6 8 11)
theorem t75101_ok : checkTreeNode 12 85 10 [3,1,0,0,6,9,0,0,8,5,2] [] [] t75101 = true := by
  decide +kernel
def t75100 : CertTree := (.conflictDup 3 5 8 11)
theorem t75100_ok : checkTreeNode 12 85 10 [3,1,0,9,6,0,0,0,8,5,2] [] [] t75100 = true := by
  decide +kernel
def t75099 : CertTree := (.conflictDup 0 3 8 10)
theorem t75099_ok : checkTreeNode 12 85 10 [3,1,9,0,6,0,0,0,8,5,2] [] [] t75099 = true := by
  decide +kernel
def t75098 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t75098_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,0,0,8,5,2] [9] [] t75098 = true := by
  decide +kernel
def t75097 : CertTree := (.branch false t114085 [(2,t114086),(3,t114087),(5,t114088),(6,t114089)])
theorem t75097_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,0,8,9,5,2] [] [] t75097 = true := by
  dsimp only [t75097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114085_ok,t114086_ok,t114087_ok,t114088_ok,t114089_ok]
  decide +kernel
def t75096 : CertTree := (.branch false t114080 [(2,t114081),(3,t114082),(5,t114083),(8,t114084)])
theorem t75096_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,9,8,0,5,2] [] [] t75096 = true := by
  dsimp only [t75096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114080_ok,t114081_ok,t114082_ok,t114083_ok,t114084_ok]
  decide +kernel
def t75095 : CertTree := (.branch false t114075 [(2,t114076),(3,t114077),(6,t114078),(8,t114079)])
theorem t75095_ok : checkTreeNode 12 85 10 [3,1,0,0,6,9,0,8,0,5,2] [] [] t75095 = true := by
  dsimp only [t75095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114075_ok,t114076_ok,t114077_ok,t114078_ok,t114079_ok]
  decide +kernel
def t75094 : CertTree := (.branch false t114070 [(2,t114071),(5,t114072),(6,t114073),(8,t114074)])
theorem t75094_ok : checkTreeNode 12 85 10 [3,1,0,9,6,0,0,8,0,5,2] [] [] t75094 = true := by
  dsimp only [t75094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114070_ok,t114071_ok,t114072_ok,t114073_ok,t114074_ok]
  decide +kernel
def t75093 : CertTree := (.dual 1 [(1,p 0x4a523c63182108)] [])
theorem t75093_ok : checkTreeNode 12 85 10 [3,1,9,0,6,0,0,8,0,5,2] [] [] t75093 = true := by
  decide +kernel
def t75092 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t75092_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,0,8,0,5,2] [9] [] t75092 = true := by
  decide +kernel
def t75091 : CertTree := (.branch false t114065 [(2,t114066),(3,t114067),(5,t114068),(7,t114069)])
theorem t75091_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,8,0,9,5,2] [] [] t75091 = true := by
  dsimp only [t75091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114065_ok,t114066_ok,t114067_ok,t114068_ok,t114069_ok]
  decide +kernel
def t75090 : CertTree := (.branch false t114060 [(2,t114061),(3,t114062),(5,t114063),(8,t114064)])
theorem t75090_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,8,9,0,5,2] [] [] t75090 = true := by
  dsimp only [t75090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114060_ok,t114061_ok,t114062_ok,t114063_ok,t114064_ok]
  decide +kernel
def t75089 : CertTree := (.branch false t114055 [(2,t114056),(3,t114057),(7,t114058),(8,t114059)])
theorem t75089_ok : checkTreeNode 12 85 10 [3,1,0,0,6,9,8,0,0,5,2] [] [] t75089 = true := by
  dsimp only [t75089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114055_ok,t114056_ok,t114057_ok,t114058_ok,t114059_ok]
  decide +kernel
def t75088 : CertTree := (.branch false t114050 [(2,t114051),(5,t114052),(7,t114053),(8,t114054)])
theorem t75088_ok : checkTreeNode 12 85 10 [3,1,0,9,6,0,8,0,0,5,2] [] [] t75088 = true := by
  dsimp only [t75088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114050_ok,t114051_ok,t114052_ok,t114053_ok,t114054_ok]
  decide +kernel
def t75087 : CertTree := (.dual 1 [(1,p 0x99084063182108)] [])
theorem t75087_ok : checkTreeNode 12 85 10 [3,1,9,0,6,0,8,0,0,5,2] [] [] t75087 = true := by
  decide +kernel
def t75086 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t75086_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,8,0,0,5,2] [9] [] t75086 = true := by
  decide +kernel
def t40393 : CertTree := (.branch false t75104 [(2,t75105),(4,t75106),(6,t75107),(7,t75108),(8,t75109)])
theorem t40393_ok : checkTreeNode 12 85 9 [3,1,0,8,0,6,0,0,0,5,2] [] [] t40393 = true := by
  dsimp only [t40393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75104_ok,t75105_ok,t75106_ok,t75107_ok,t75108_ok,t75109_ok]
  decide +kernel
def t40392 : CertTree := (.dual 4 [(1,p 0x5d11ce71a2108),(1,p 0x4d11ce7162108),(1,p 0x111ce7162108),(1,p 0x44739c2108)] [])
theorem t40392_ok : checkTreeNode 12 85 9 [3,1,8,0,0,6,0,0,0,5,2] [] [] t40392 = true := by
  decide +kernel
def t40391 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t40391_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,0,0,0,5,2] [8] [] t40391 = true := by
  decide +kernel
def t40390 : CertTree := (.branch false t75098 [(2,t75099),(3,t75100),(5,t75101),(6,t75102),(7,t75103)])
theorem t40390_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,0,0,8,5,2] [] [] t40390 = true := by
  dsimp only [t40390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75098_ok,t75099_ok,t75100_ok,t75101_ok,t75102_ok,t75103_ok]
  decide +kernel
def t40389 : CertTree := (.branch false t75092 [(2,t75093),(3,t75094),(5,t75095),(6,t75096),(8,t75097)])
theorem t40389_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,0,8,0,5,2] [] [] t40389 = true := by
  dsimp only [t40389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75092_ok,t75093_ok,t75094_ok,t75095_ok,t75096_ok,t75097_ok]
  decide +kernel
def t40388 : CertTree := (.branch false t75086 [(2,t75087),(3,t75088),(5,t75089),(7,t75090),(8,t75091)])
theorem t40388_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,8,0,0,5,2] [] [] t40388 = true := by
  dsimp only [t40388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75086_ok,t75087_ok,t75088_ok,t75089_ok,t75090_ok,t75091_ok]
  decide +kernel
end Pure12L85
