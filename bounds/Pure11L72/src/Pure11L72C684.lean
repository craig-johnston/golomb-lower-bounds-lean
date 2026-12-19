import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228793 : CertTree := (.conflictDup 1 4 7 10)
theorem t228793_ok : checkTreeNode 11 72 17 [1,4,8,14,6,9,2,16,7,3] [] [] t228793 = true := by
  decide +kernel
def t228792 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t228792_ok : checkTreeNode 11 72 17 [1,4,8,14,6,9,2,0,7,3] [16] [] t228792 = true := by
  decide +kernel
def t228791 : CertTree := (.conflictDup 4 6 7 10)
theorem t228791_ok : checkTreeNode 11 72 17 [1,4,8,6,16,9,2,15,7,3] [] [] t228791 = true := by
  decide +kernel
def t228790 : CertTree := (.dual 1 [] [])
theorem t228790_ok : checkTreeNode 11 72 17 [1,4,8,6,0,9,2,15,7,3] [16] [] t228790 = true := by
  decide +kernel
def t228789 : CertTree := (.conflictDup 4 7 7 10)
theorem t228789_ok : checkTreeNode 11 72 17 [1,4,8,6,15,9,2,16,7,3] [] [] t228789 = true := by
  decide +kernel
def t228788 : CertTree := (.dual 1 [] [])
theorem t228788_ok : checkTreeNode 11 72 17 [1,4,8,6,15,9,2,0,7,3] [16] [] t228788 = true := by
  decide +kernel
def t226364 : CertTree := (.conflictDup 4 6 6 10)
theorem t226364_ok : checkTreeNode 11 72 16 [1,4,8,14,6,15,2,9,7,3] [] [] t226364 = true := by
  decide +kernel
def t226363 : CertTree := (.dual 4 [(1,p 0x1e398a)] [])
theorem t226363_ok : checkTreeNode 11 72 16 [1,4,8,14,6,0,2,9,7,3] [15] [] t226363 = true := by
  decide +kernel
def t226362 : CertTree := (.branch false t228792 [(7,t228793)])
theorem t226362_ok : checkTreeNode 11 72 16 [1,4,8,14,6,9,2,0,7,3] [] [] t226362 = true := by
  dsimp only [t226362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228792_ok,t228793_ok]
  decide +kernel
def t226361 : CertTree := (.branch false t228790 [(4,t228791)])
theorem t226361_ok : checkTreeNode 11 72 16 [1,4,8,6,0,9,2,15,7,3] [] [] t226361 = true := by
  dsimp only [t226361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228790_ok,t228791_ok]
  decide +kernel
def t226360 : CertTree := (.branch false t228788 [(7,t228789)])
theorem t226360_ok : checkTreeNode 11 72 16 [1,4,8,6,15,9,2,0,7,3] [] [] t226360 = true := by
  dsimp only [t226360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228788_ok,t228789_ok]
  decide +kernel
def t226359 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t226359_ok : checkTreeNode 11 72 16 [1,4,8,6,0,9,2,0,7,3] [15] [] t226359 = true := by
  decide +kernel
def t221508 : CertTree := (.conflictDup 5 7 7 9)
theorem t221508_ok : checkTreeNode 11 72 15 [1,4,8,0,6,14,2,9,7,3] [] [] t221508 = true := by
  decide +kernel
def t221507 : CertTree := (.branch false t226363 [(5,t226364)])
theorem t221507_ok : checkTreeNode 11 72 15 [1,4,8,14,6,0,2,9,7,3] [] [] t221507 = true := by
  dsimp only [t221507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226363_ok,t226364_ok]
  decide +kernel
def t221506 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t221506_ok : checkTreeNode 11 72 15 [1,4,8,0,6,0,2,9,7,3] [14] [] t221506 = true := by
  decide +kernel
def t221505 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t221505_ok : checkTreeNode 11 72 15 [1,4,8,0,6,9,2,14,7,3] [] [] t221505 = true := by
  decide +kernel
def t221504 : CertTree := (.advance 4 6 t226362)
theorem t221504_ok : checkTreeNode 11 72 15 [1,4,8,14,6,9,2,0,7,3] [] [] t221504 = true := by
  dsimp only [t221504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226362_ok]
  decide +kernel
def t221503 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t221503_ok : checkTreeNode 11 72 15 [1,4,8,0,6,9,2,0,7,3] [14] [] t221503 = true := by
  decide +kernel
def t221502 : CertTree := (.branch false t226359 [(4,t226360),(7,t226361)])
theorem t221502_ok : checkTreeNode 11 72 15 [1,4,8,6,0,9,2,0,7,3] [] [] t221502 = true := by
  dsimp only [t221502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226359_ok,t226360_ok,t226361_ok]
  decide +kernel
def t210330 : CertTree := (.conflictDup 3 6 7 10)
theorem t210330_ok : checkTreeNode 11 72 14 [1,4,0,8,6,9,2,13,7,3] [12] [] t210330 = true := by
  decide +kernel
def t210329 : CertTree := (.conflictDup 1 3 4 7)
theorem t210329_ok : checkTreeNode 11 72 14 [1,4,13,8,6,9,2,0,7,3] [12] [] t210329 = true := by
  decide +kernel
def t210328 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t210328_ok : checkTreeNode 11 72 14 [1,4,0,8,6,9,2,0,7,3] [13,12] [] t210328 = true := by
  decide +kernel
def t210327 : CertTree := (.branch false t221506 [(3,t221507),(5,t221508)])
theorem t210327_ok : checkTreeNode 11 72 14 [1,4,8,0,6,0,2,9,7,3] [] [] t210327 = true := by
  dsimp only [t210327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221506_ok,t221507_ok,t221508_ok]
  decide +kernel
def t210326 : CertTree := (.branch false t221503 [(3,t221504),(7,t221505)])
theorem t210326_ok : checkTreeNode 11 72 14 [1,4,8,0,6,9,2,0,7,3] [] [] t210326 = true := by
  dsimp only [t210326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221503_ok,t221504_ok,t221505_ok]
  decide +kernel
def t210325 : CertTree := (.conflictDup 2 4 8 10)
theorem t210325_ok : checkTreeNode 11 72 14 [1,4,7,9,6,0,2,8,13,3] [] [] t210325 = true := by
  decide +kernel
def t210324 : CertTree := (.conflictDup 3 5 5 7)
theorem t210324_ok : checkTreeNode 11 72 14 [1,4,7,9,6,13,2,8,0,3] [] [] t210324 = true := by
  decide +kernel
def t210323 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t210323_ok : checkTreeNode 11 72 14 [1,4,7,9,6,0,2,8,0,3] [13] [] t210323 = true := by
  decide +kernel
def t210322 : CertTree := (.advance 2 4 t221502)
theorem t210322_ok : checkTreeNode 11 72 14 [1,4,8,6,0,9,2,0,7,3] [] [] t210322 = true := by
  dsimp only [t210322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221502_ok]
  decide +kernel
def t210321 : CertTree := (.conflictDup 3 5 5 8)
theorem t210321_ok : checkTreeNode 11 72 14 [1,4,0,6,13,10,2,7,8,3] [] [] t210321 = true := by
  decide +kernel
def t210320 : CertTree := (.conflictDup 0 3 7 10)
theorem t210320_ok : checkTreeNode 11 72 14 [1,4,13,6,0,10,2,7,8,3] [] [] t210320 = true := by
  decide +kernel
def t210319 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t210319_ok : checkTreeNode 11 72 14 [1,4,0,6,0,10,2,7,8,3] [13] [] t210319 = true := by
  decide +kernel
def t210318 : CertTree := (.conflictDup 0 3 7 10)
theorem t210318_ok : checkTreeNode 11 72 14 [1,4,13,6,10,12,2,7,8,3] [] [] t210318 = true := by
  decide +kernel
def t210317 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t210317_ok : checkTreeNode 11 72 14 [1,4,0,6,10,12,2,7,8,3] [13] [] t210317 = true := by
  decide +kernel
def t210316 : CertTree := (.conflictDup 4 6 6 9)
theorem t210316_ok : checkTreeNode 11 72 14 [1,4,0,6,13,7,2,10,8,3] [] [] t210316 = true := by
  decide +kernel
def t210315 : CertTree := (.conflictDup 0 3 7 9)
theorem t210315_ok : checkTreeNode 11 72 14 [1,4,13,6,0,7,2,10,8,3] [] [] t210315 = true := by
  decide +kernel
def t210314 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t210314_ok : checkTreeNode 11 72 14 [1,4,0,6,0,7,2,10,8,3] [13] [] t210314 = true := by
  decide +kernel
def t188604 : CertTree := (.conflictDup 4 6 6 9)
theorem t188604_ok : checkTreeNode 11 72 13 [1,4,0,8,6,12,2,9,7,3] [] [] t188604 = true := by
  decide +kernel
def t188603 : CertTree := (.conflictDup 1 3 7 9)
theorem t188603_ok : checkTreeNode 11 72 13 [1,4,12,8,6,0,2,9,7,3] [] [] t188603 = true := by
  decide +kernel
def t188602 : CertTree := (.dual 11 [(1,p 0x44731431882c418820c2),(1,p 0x22398a24318818c2)] [])
theorem t188602_ok : checkTreeNode 11 72 13 [1,4,0,8,6,0,2,9,7,3] [12] [] t188602 = true := by
  decide +kernel
def t188601 : CertTree := (.conflictDup 3 5 6 8)
theorem t188601_ok : checkTreeNode 11 72 13 [1,4,0,8,6,9,2,12,7,3] [] [] t188601 = true := by
  decide +kernel
def t188600 : CertTree := (.conflictDup 0 3 4 7)
theorem t188600_ok : checkTreeNode 11 72 13 [1,4,12,8,6,9,2,0,7,3] [] [] t188600 = true := by
  decide +kernel
def t188599 : CertTree := (.branch false t210328 [(2,t210329),(7,t210330)])
theorem t188599_ok : checkTreeNode 11 72 13 [1,4,0,8,6,9,2,0,7,3] [12] [] t188599 = true := by
  dsimp only [t188599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210328_ok,t210329_ok,t210330_ok]
  decide +kernel
def t188598 : CertTree := (.advance 0 3 t210327)
theorem t188598_ok : checkTreeNode 11 72 13 [1,4,8,0,6,0,2,9,7,3] [] [] t188598 = true := by
  dsimp only [t188598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210327_ok]
  decide +kernel
def t188597 : CertTree := (.advance 0 3 t210326)
theorem t188597_ok : checkTreeNode 11 72 13 [1,4,8,0,6,9,2,0,7,3] [] [] t188597 = true := by
  dsimp only [t188597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210326_ok]
  decide +kernel
def t188596 : CertTree := (.conflictDup 4 6 7 10)
theorem t188596_ok : checkTreeNode 11 72 13 [1,4,0,10,6,12,2,7,8,3] [] [] t188596 = true := by
  decide +kernel
def t188595 : CertTree := (.conflictDup 0 3 6 9)
theorem t188595_ok : checkTreeNode 11 72 13 [1,4,12,10,6,0,2,7,8,3] [] [] t188595 = true := by
  decide +kernel
def t188594 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188594_ok : checkTreeNode 11 72 13 [1,4,0,10,6,0,2,7,8,3] [12] [] t188594 = true := by
  decide +kernel
def t188593 : CertTree := (.conflictDup 3 6 7 10)
theorem t188593_ok : checkTreeNode 11 72 13 [1,4,0,10,6,7,2,12,8,3] [] [] t188593 = true := by
  decide +kernel
def t188592 : CertTree := (.conflictDup 1 3 3 5)
theorem t188592_ok : checkTreeNode 11 72 13 [1,4,12,10,6,7,2,0,8,3] [] [] t188592 = true := by
  decide +kernel
def t188591 : CertTree := (.dual 4 [(1,p 0x22420e1c318818c2),(1,p 0x44841c18c6)] [])
theorem t188591_ok : checkTreeNode 11 72 13 [1,4,0,10,6,7,2,0,8,3] [12] [] t188591 = true := by
  decide +kernel
def t188590 : CertTree := (.conflictDup 4 6 8 10)
theorem t188590_ok : checkTreeNode 11 72 13 [1,4,0,7,6,9,2,8,12,3] [] [] t188590 = true := by
  decide +kernel
def t188589 : CertTree := (.conflictDup 2 4 5 8)
theorem t188589_ok : checkTreeNode 11 72 13 [1,4,12,7,6,9,2,8,0,3] [] [] t188589 = true := by
  decide +kernel
def t188588 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t188588_ok : checkTreeNode 11 72 13 [1,4,0,7,6,9,2,8,0,3] [12] [] t188588 = true := by
  decide +kernel
def t188587 : CertTree := (.conflictDup 3 6 7 9)
theorem t188587_ok : checkTreeNode 11 72 13 [1,4,0,7,6,8,2,9,12,3] [] [] t188587 = true := by
  decide +kernel
def t188586 : CertTree := (.conflictDup 2 4 5 8)
theorem t188586_ok : checkTreeNode 11 72 13 [1,4,12,7,6,8,2,9,0,3] [] [] t188586 = true := by
  decide +kernel
def t188585 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t188585_ok : checkTreeNode 11 72 13 [1,4,0,7,6,8,2,9,0,3] [12] [] t188585 = true := by
  decide +kernel
def t188584 : CertTree := (.branch false t210323 [(5,t210324),(8,t210325)])
theorem t188584_ok : checkTreeNode 11 72 13 [1,4,7,9,6,0,2,8,0,3] [] [] t188584 = true := by
  dsimp only [t188584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210323_ok,t210324_ok,t210325_ok]
  decide +kernel
def t188583 : CertTree := (.conflictDup 3 5 5 7)
theorem t188583_ok : checkTreeNode 11 72 13 [1,4,0,6,8,12,2,9,7,3] [] [] t188583 = true := by
  decide +kernel
def t188582 : CertTree := (.conflictDup 1 3 7 9)
theorem t188582_ok : checkTreeNode 11 72 13 [1,4,12,6,8,0,2,9,7,3] [] [] t188582 = true := by
  decide +kernel
def t188581 : CertTree := (.dual 9998 [(667,p 0x4c731439882c518820c2),(666,p 0x44731439882c418820c2)] [])
theorem t188581_ok : checkTreeNode 11 72 13 [1,4,0,6,8,0,2,9,7,3] [12] [] t188581 = true := by
  decide +kernel
def t188580 : CertTree := (.conflictDup 4 7 7 9)
theorem t188580_ok : checkTreeNode 11 72 13 [1,4,0,6,8,9,2,12,7,3] [] [] t188580 = true := by
  decide +kernel
def t188579 : CertTree := (.conflictDup 0 3 4 6)
theorem t188579_ok : checkTreeNode 11 72 13 [1,4,12,6,8,9,2,0,7,3] [] [] t188579 = true := by
  decide +kernel
def t188578 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t188578_ok : checkTreeNode 11 72 13 [1,4,0,6,8,9,2,0,7,3] [12] [] t188578 = true := by
  decide +kernel
def t188577 : CertTree := (.advance 0 3 t210322)
theorem t188577_ok : checkTreeNode 11 72 13 [1,4,8,6,0,9,2,0,7,3] [] [] t188577 = true := by
  dsimp only [t188577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210322_ok]
  decide +kernel
def t188576 : CertTree := (.branch false t210319 [(2,t210320),(4,t210321)])
theorem t188576_ok : checkTreeNode 11 72 13 [1,4,0,6,0,10,2,7,8,3] [] [] t188576 = true := by
  dsimp only [t188576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210319_ok,t210320_ok,t210321_ok]
  decide +kernel
def t188575 : CertTree := (.branch false t210317 [(2,t210318)])
theorem t188575_ok : checkTreeNode 11 72 13 [1,4,0,6,10,12,2,7,8,3] [] [] t188575 = true := by
  dsimp only [t188575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210317_ok,t210318_ok]
  decide +kernel
def t188574 : CertTree := (.conflictDup 2 4 7 10)
theorem t188574_ok : checkTreeNode 11 72 13 [1,4,12,6,10,0,2,7,8,3] [] [] t188574 = true := by
  decide +kernel
def t188573 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188573_ok : checkTreeNode 11 72 13 [1,4,0,6,10,0,2,7,8,3] [12] [] t188573 = true := by
  decide +kernel
def t188572 : CertTree := (.conflictDup 3 5 7 9)
theorem t188572_ok : checkTreeNode 11 72 13 [1,4,0,6,12,8,2,7,11,3] [] [] t188572 = true := by
  decide +kernel
def t188571 : CertTree := (.conflictDup 2 4 7 9)
theorem t188571_ok : checkTreeNode 11 72 13 [1,4,12,6,0,8,2,7,11,3] [] [] t188571 = true := by
  decide +kernel
def t188570 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188570_ok : checkTreeNode 11 72 13 [1,4,0,6,0,8,2,7,11,3] [12] [] t188570 = true := by
  decide +kernel
def t188569 : CertTree := (.branch false t210314 [(2,t210315),(4,t210316)])
theorem t188569_ok : checkTreeNode 11 72 13 [1,4,0,6,0,7,2,10,8,3] [] [] t188569 = true := by
  dsimp only [t188569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210314_ok,t210315_ok,t210316_ok]
  decide +kernel
def t188568 : CertTree := (.conflictDup 3 6 7 10)
theorem t188568_ok : checkTreeNode 11 72 13 [1,4,0,6,10,7,2,12,8,3] [] [] t188568 = true := by
  decide +kernel
def t188567 : CertTree := (.conflictDup 0 3 4 6)
theorem t188567_ok : checkTreeNode 11 72 13 [1,4,12,6,10,7,2,0,8,3] [] [] t188567 = true := by
  decide +kernel
def t188566 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t188566_ok : checkTreeNode 11 72 13 [1,4,0,6,10,7,2,0,8,3] [12] [] t188566 = true := by
  decide +kernel
def t188565 : CertTree := (.conflictDup 1 4 7 9)
theorem t188565_ok : checkTreeNode 11 72 13 [1,4,10,6,0,7,2,12,8,3] [] [] t188565 = true := by
  decide +kernel
def t188564 : CertTree := (.conflictDup 0 4 4 7)
theorem t188564_ok : checkTreeNode 11 72 13 [1,4,10,6,12,7,2,0,8,3] [] [] t188564 = true := by
  decide +kernel
def t188563 : CertTree := (.dual 9998 [(667,p 0xa94838941878e520528c2944),(666,p 0x54a41c420c3c72902946)] [])
theorem t188563_ok : checkTreeNode 11 72 13 [1,4,10,6,0,7,2,0,8,3] [12] [] t188563 = true := by
  decide +kernel
def t188562 : CertTree := (.conflictDup 4 6 7 9)
theorem t188562_ok : checkTreeNode 11 72 13 [1,4,0,6,12,7,2,8,11,3] [] [] t188562 = true := by
  decide +kernel
def t188561 : CertTree := (.conflictDup 1 4 7 10)
theorem t188561_ok : checkTreeNode 11 72 13 [1,4,12,6,0,7,2,8,11,3] [] [] t188561 = true := by
  decide +kernel
def t188560 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188560_ok : checkTreeNode 11 72 13 [1,4,0,6,0,7,2,8,11,3] [12] [] t188560 = true := by
  decide +kernel
def t188559 : CertTree := (.conflictDup 3 6 6 9)
theorem t188559_ok : checkTreeNode 11 72 13 [1,4,0,6,7,9,2,8,12,3] [] [] t188559 = true := by
  decide +kernel
def t188558 : CertTree := (.conflictDup 2 4 4 7)
theorem t188558_ok : checkTreeNode 11 72 13 [1,4,12,6,7,9,2,8,0,3] [] [] t188558 = true := by
  decide +kernel
def t188557 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t188557_ok : checkTreeNode 11 72 13 [1,4,0,6,7,9,2,8,0,3] [12] [] t188557 = true := by
  decide +kernel
def t188556 : CertTree := (.conflictDup 4 6 8 10)
theorem t188556_ok : checkTreeNode 11 72 13 [1,4,0,6,7,8,2,9,12,3] [] [] t188556 = true := by
  decide +kernel
def t188555 : CertTree := (.conflictDup 0 3 4 7)
theorem t188555_ok : checkTreeNode 11 72 13 [1,4,12,6,7,8,2,9,0,3] [] [] t188555 = true := by
  decide +kernel
def t188554 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t188554_ok : checkTreeNode 11 72 13 [1,4,0,6,7,8,2,9,0,3] [12] [] t188554 = true := by
  decide +kernel
def t158151 : CertTree := (.branch false t188602 [(2,t188603),(5,t188604)])
theorem t158151_ok : checkTreeNode 11 72 12 [1,4,0,8,6,0,2,9,7,3] [] [] t158151 = true := by
  dsimp only [t158151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188602_ok,t188603_ok,t188604_ok]
  decide +kernel
def t158150 : CertTree := (.branch false t188599 [(2,t188600),(7,t188601)])
theorem t158150_ok : checkTreeNode 11 72 12 [1,4,0,8,6,9,2,0,7,3] [] [] t158150 = true := by
  dsimp only [t158150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188599_ok,t188600_ok,t188601_ok]
  decide +kernel
def t158149 : CertTree := (.advance 1 3 t188598)
theorem t158149_ok : checkTreeNode 11 72 12 [1,4,8,0,6,0,2,9,7,3] [] [] t158149 = true := by
  dsimp only [t158149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188598_ok]
  decide +kernel
def t158148 : CertTree := (.advance 1 3 t188597)
theorem t158148_ok : checkTreeNode 11 72 12 [1,4,8,0,6,9,2,0,7,3] [] [] t158148 = true := by
  dsimp only [t158148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188597_ok]
  decide +kernel
def t158147 : CertTree := (.conflictDup 1 4 7 10)
theorem t158147_ok : checkTreeNode 11 72 12 [1,4,8,9,6,0,2,11,7,3] [] [] t158147 = true := by
  decide +kernel
def t158146 : CertTree := (.conflictDup 0 3 5 7)
theorem t158146_ok : checkTreeNode 11 72 12 [1,4,8,9,6,11,2,0,7,3] [] [] t158146 = true := by
  decide +kernel
def t158145 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t158145_ok : checkTreeNode 11 72 12 [1,4,8,9,6,0,2,0,7,3] [11] [] t158145 = true := by
  decide +kernel
def t158144 : CertTree := (.branch false t188594 [(2,t188595),(5,t188596)])
theorem t158144_ok : checkTreeNode 11 72 12 [1,4,0,10,6,0,2,7,8,3] [] [] t158144 = true := by
  dsimp only [t158144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188594_ok,t188595_ok,t188596_ok]
  decide +kernel
def t158143 : CertTree := (.conflictDup 4 6 8 10)
theorem t158143_ok : checkTreeNode 11 72 12 [1,4,0,0,6,8,2,7,11,3] [] [] t158143 = true := by
  decide +kernel
def t158142 : CertTree := (.conflictDup 3 5 5 8)
theorem t158142_ok : checkTreeNode 11 72 12 [1,4,0,11,6,8,2,7,0,3] [] [] t158142 = true := by
  decide +kernel
def t158141 : CertTree := (.conflictDup 0 3 4 7)
theorem t158141_ok : checkTreeNode 11 72 12 [1,4,11,0,6,8,2,7,0,3] [] [] t158141 = true := by
  decide +kernel
def t158140 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t158140_ok : checkTreeNode 11 72 12 [1,4,0,0,6,8,2,7,0,3] [11] [] t158140 = true := by
  decide +kernel
def t158139 : CertTree := (.conflictDup 5 7 8 10)
theorem t158139_ok : checkTreeNode 11 72 12 [1,4,0,8,6,11,2,7,10,3] [] [] t158139 = true := by
  decide +kernel
def t158138 : CertTree := (.conflictDup 2 4 6 9)
theorem t158138_ok : checkTreeNode 11 72 12 [1,4,11,8,6,0,2,7,10,3] [] [] t158138 = true := by
  decide +kernel
def t158137 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t158137_ok : checkTreeNode 11 72 12 [1,4,0,8,6,0,2,7,10,3] [11] [] t158137 = true := by
  decide +kernel
def t158136 : CertTree := (.conflictDup 3 5 8 10)
theorem t158136_ok : checkTreeNode 11 72 12 [1,4,0,8,6,10,2,7,11,3] [] [] t158136 = true := by
  decide +kernel
def t158135 : CertTree := (.conflictDup 2 4 5 8)
theorem t158135_ok : checkTreeNode 11 72 12 [1,4,11,8,6,10,2,7,0,3] [] [] t158135 = true := by
  decide +kernel
def t158134 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158134_ok : checkTreeNode 11 72 12 [1,4,0,8,6,10,2,7,0,3] [11] [] t158134 = true := by
  decide +kernel
def t158133 : CertTree := (.conflictDup 2 4 7 9)
theorem t158133_ok : checkTreeNode 11 72 12 [1,4,8,10,6,0,2,7,11,3] [] [] t158133 = true := by
  decide +kernel
def t158132 : CertTree := (.conflictDup 0 3 5 7)
theorem t158132_ok : checkTreeNode 11 72 12 [1,4,8,10,6,11,2,7,0,3] [] [] t158132 = true := by
  decide +kernel
def t158131 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158131_ok : checkTreeNode 11 72 12 [1,4,8,10,6,0,2,7,0,3] [11] [] t158131 = true := by
  decide +kernel
def t158130 : CertTree := (.branch false t188591 [(2,t188592),(7,t188593)])
theorem t158130_ok : checkTreeNode 11 72 12 [1,4,0,10,6,7,2,0,8,3] [] [] t158130 = true := by
  dsimp only [t158130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188591_ok,t188592_ok,t188593_ok]
  decide +kernel
def t158129 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t158129_ok : checkTreeNode 11 72 12 [1,4,0,0,6,7,2,8,11,3] [] [] t158129 = true := by
  decide +kernel
def t158128 : CertTree := (.conflictDup 3 5 5 8)
theorem t158128_ok : checkTreeNode 11 72 12 [1,4,0,11,6,7,2,8,0,3] [] [] t158128 = true := by
  decide +kernel
def t158127 : CertTree := (.conflictDup 1 3 4 7)
theorem t158127_ok : checkTreeNode 11 72 12 [1,4,11,0,6,7,2,8,0,3] [] [] t158127 = true := by
  decide +kernel
def t158126 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t158126_ok : checkTreeNode 11 72 12 [1,4,0,0,6,7,2,8,0,3] [11] [] t158126 = true := by
  decide +kernel
def t158125 : CertTree := (.conflictDup 3 5 8 10)
theorem t158125_ok : checkTreeNode 11 72 12 [1,4,0,8,6,7,2,10,11,3] [] [] t158125 = true := by
  decide +kernel
def t158124 : CertTree := (.conflictDup 2 4 5 8)
theorem t158124_ok : checkTreeNode 11 72 12 [1,4,11,8,6,7,2,10,0,3] [] [] t158124 = true := by
  decide +kernel
def t158123 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158123_ok : checkTreeNode 11 72 12 [1,4,0,8,6,7,2,10,0,3] [11] [] t158123 = true := by
  decide +kernel
def t158122 : CertTree := (.conflictDup 4 6 7 9)
theorem t158122_ok : checkTreeNode 11 72 12 [1,4,0,7,6,11,2,8,9,3] [] [] t158122 = true := by
  decide +kernel
def t158121 : CertTree := (.conflictDup 1 4 6 10)
theorem t158121_ok : checkTreeNode 11 72 12 [1,4,11,7,6,0,2,8,9,3] [] [] t158121 = true := by
  decide +kernel
def t158120 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t158120_ok : checkTreeNode 11 72 12 [1,4,0,7,6,0,2,8,9,3] [11] [] t158120 = true := by
  decide +kernel
def t158119 : CertTree := (.branch false t188588 [(2,t188589),(8,t188590)])
theorem t158119_ok : checkTreeNode 11 72 12 [1,4,0,7,6,9,2,8,0,3] [] [] t158119 = true := by
  dsimp only [t158119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188588_ok,t188589_ok,t188590_ok]
  decide +kernel
def t158118 : CertTree := (.conflictDup 3 7 7 10)
theorem t158118_ok : checkTreeNode 11 72 12 [1,4,0,7,6,8,2,11,9,3] [] [] t158118 = true := by
  decide +kernel
def t158117 : CertTree := (.conflictDup 0 3 4 7)
theorem t158117_ok : checkTreeNode 11 72 12 [1,4,11,7,6,8,2,0,9,3] [] [] t158117 = true := by
  decide +kernel
def t158116 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2),(1,p 0x18c6)] [])
theorem t158116_ok : checkTreeNode 11 72 12 [1,4,0,7,6,8,2,0,9,3] [11] [] t158116 = true := by
  decide +kernel
def t158115 : CertTree := (.branch false t188585 [(2,t188586),(8,t188587)])
theorem t158115_ok : checkTreeNode 11 72 12 [1,4,0,7,6,8,2,9,0,3] [] [] t158115 = true := by
  dsimp only [t158115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188585_ok,t188586_ok,t188587_ok]
  decide +kernel
def t158114 : CertTree := (.advance 0 3 t188584)
theorem t158114_ok : checkTreeNode 11 72 12 [1,4,7,9,6,0,2,8,0,3] [] [] t158114 = true := by
  dsimp only [t158114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188584_ok]
  decide +kernel
def t158113 : CertTree := (.branch false t188581 [(2,t188582),(5,t188583)])
theorem t158113_ok : checkTreeNode 11 72 12 [1,4,0,6,8,0,2,9,7,3] [] [] t158113 = true := by
  dsimp only [t158113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188581_ok,t188582_ok,t188583_ok]
  decide +kernel
def t158112 : CertTree := (.branch false t188578 [(2,t188579),(7,t188580)])
theorem t158112_ok : checkTreeNode 11 72 12 [1,4,0,6,8,9,2,0,7,3] [] [] t158112 = true := by
  dsimp only [t158112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188578_ok,t188579_ok,t188580_ok]
  decide +kernel
def t158111 : CertTree := (.advance 1 3 t188577)
theorem t158111_ok : checkTreeNode 11 72 12 [1,4,8,6,0,9,2,0,7,3] [] [] t158111 = true := by
  dsimp only [t158111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188577_ok]
  decide +kernel
def t158110 : CertTree := (.conflictDup 1 4 7 9)
theorem t158110_ok : checkTreeNode 11 72 12 [1,4,8,6,9,0,2,11,7,3] [] [] t158110 = true := by
  decide +kernel
def t158109 : CertTree := (.conflictDup 0 3 5 7)
theorem t158109_ok : checkTreeNode 11 72 12 [1,4,8,6,9,11,2,0,7,3] [] [] t158109 = true := by
  decide +kernel
def t158108 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t158108_ok : checkTreeNode 11 72 12 [1,4,8,6,9,0,2,0,7,3] [11] [] t158108 = true := by
  decide +kernel
def t158107 : CertTree := (.advance 5 7 t188576)
theorem t158107_ok : checkTreeNode 11 72 12 [1,4,0,6,0,10,2,7,8,3] [] [] t158107 = true := by
  dsimp only [t158107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188576_ok]
  decide +kernel
def t158106 : CertTree := (.branch false t188573 [(2,t188574),(5,t188575)])
theorem t158106_ok : checkTreeNode 11 72 12 [1,4,0,6,10,0,2,7,8,3] [] [] t158106 = true := by
  dsimp only [t158106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188573_ok,t188574_ok,t188575_ok]
  decide +kernel
def t158105 : CertTree := (.branch false t188570 [(2,t188571),(4,t188572)])
theorem t158105_ok : checkTreeNode 11 72 12 [1,4,0,6,0,8,2,7,11,3] [] [] t158105 = true := by
  dsimp only [t158105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188570_ok,t188571_ok,t188572_ok]
  decide +kernel
def t158104 : CertTree := (.conflictDup 3 5 5 8)
theorem t158104_ok : checkTreeNode 11 72 12 [1,4,0,6,11,8,2,7,0,3] [] [] t158104 = true := by
  decide +kernel
def t158103 : CertTree := (.conflictDup 2 4 5 8)
theorem t158103_ok : checkTreeNode 11 72 12 [1,4,11,6,0,8,2,7,0,3] [] [] t158103 = true := by
  decide +kernel
def t158102 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t158102_ok : checkTreeNode 11 72 12 [1,4,0,6,0,8,2,7,0,3] [11] [] t158102 = true := by
  decide +kernel
def t158101 : CertTree := (.conflictDup 5 7 8 10)
theorem t158101_ok : checkTreeNode 11 72 12 [1,4,0,6,8,11,2,7,10,3] [] [] t158101 = true := by
  decide +kernel
def t158100 : CertTree := (.conflictDup 2 4 7 9)
theorem t158100_ok : checkTreeNode 11 72 12 [1,4,11,6,8,0,2,7,10,3] [] [] t158100 = true := by
  decide +kernel
def t158099 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t158099_ok : checkTreeNode 11 72 12 [1,4,0,6,8,0,2,7,10,3] [11] [] t158099 = true := by
  decide +kernel
def t158098 : CertTree := (.conflictDup 3 5 8 10)
theorem t158098_ok : checkTreeNode 11 72 12 [1,4,0,6,8,10,2,7,11,3] [] [] t158098 = true := by
  decide +kernel
def t158097 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t158097_ok : checkTreeNode 11 72 12 [1,4,11,6,8,10,2,7,0,3] [] [] t158097 = true := by
  decide +kernel
def t158096 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158096_ok : checkTreeNode 11 72 12 [1,4,0,6,8,10,2,7,0,3] [11] [] t158096 = true := by
  decide +kernel
def t158095 : CertTree := (.conflictDup 2 4 8 10)
theorem t158095_ok : checkTreeNode 11 72 12 [1,4,8,6,10,0,2,7,11,3] [] [] t158095 = true := by
  decide +kernel
def t158094 : CertTree := (.conflictDup 0 3 5 7)
theorem t158094_ok : checkTreeNode 11 72 12 [1,4,8,6,10,11,2,7,0,3] [] [] t158094 = true := by
  decide +kernel
def t158093 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158093_ok : checkTreeNode 11 72 12 [1,4,8,6,10,0,2,7,0,3] [11] [] t158093 = true := by
  decide +kernel
def t158092 : CertTree := (.advance 6 8 t188569)
theorem t158092_ok : checkTreeNode 11 72 12 [1,4,0,6,0,7,2,10,8,3] [] [] t158092 = true := by
  dsimp only [t158092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188569_ok]
  decide +kernel
def t158091 : CertTree := (.branch false t188566 [(2,t188567),(7,t188568)])
theorem t158091_ok : checkTreeNode 11 72 12 [1,4,0,6,10,7,2,0,8,3] [] [] t158091 = true := by
  dsimp only [t158091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188566_ok,t188567_ok,t188568_ok]
  decide +kernel
def t158090 : CertTree := (.branch false t188563 [(4,t188564),(7,t188565)])
theorem t158090_ok : checkTreeNode 11 72 12 [1,4,10,6,0,7,2,0,8,3] [] [] t158090 = true := by
  dsimp only [t158090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188563_ok,t188564_ok,t188565_ok]
  decide +kernel
def t158089 : CertTree := (.branch false t188560 [(2,t188561),(4,t188562)])
theorem t158089_ok : checkTreeNode 11 72 12 [1,4,0,6,0,7,2,8,11,3] [] [] t158089 = true := by
  dsimp only [t158089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188560_ok,t188561_ok,t188562_ok]
  decide +kernel
def t158088 : CertTree := (.conflictDup 3 5 5 8)
theorem t158088_ok : checkTreeNode 11 72 12 [1,4,0,6,11,7,2,8,0,3] [] [] t158088 = true := by
  decide +kernel
def t158087 : CertTree := (.conflictDup 2 4 5 8)
theorem t158087_ok : checkTreeNode 11 72 12 [1,4,11,6,0,7,2,8,0,3] [] [] t158087 = true := by
  decide +kernel
def t158086 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t158086_ok : checkTreeNode 11 72 12 [1,4,0,6,0,7,2,8,0,3] [11] [] t158086 = true := by
  decide +kernel
def t158085 : CertTree := (.conflictDup 6 8 8 10)
theorem t158085_ok : checkTreeNode 11 72 12 [1,4,0,6,8,7,2,11,10,3] [] [] t158085 = true := by
  decide +kernel
def t158084 : CertTree := (.conflictDup 2 4 4 7)
theorem t158084_ok : checkTreeNode 11 72 12 [1,4,11,6,8,7,2,0,10,3] [] [] t158084 = true := by
  decide +kernel
def t158083 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2),(1,p 0x18c6)] [])
theorem t158083_ok : checkTreeNode 11 72 12 [1,4,0,6,8,7,2,0,10,3] [11] [] t158083 = true := by
  decide +kernel
def t158082 : CertTree := (.conflictDup 3 5 8 10)
theorem t158082_ok : checkTreeNode 11 72 12 [1,4,0,6,8,7,2,10,11,3] [] [] t158082 = true := by
  decide +kernel
def t158081 : CertTree := (.conflictDup 2 4 4 7)
theorem t158081_ok : checkTreeNode 11 72 12 [1,4,11,6,8,7,2,10,0,3] [] [] t158081 = true := by
  decide +kernel
def t158080 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158080_ok : checkTreeNode 11 72 12 [1,4,0,6,8,7,2,10,0,3] [11] [] t158080 = true := by
  decide +kernel
def t158079 : CertTree := (.conflictDup 4 7 7 10)
theorem t158079_ok : checkTreeNode 11 72 12 [1,4,0,6,7,11,2,8,9,3] [] [] t158079 = true := by
  decide +kernel
def t158078 : CertTree := (.conflictDup 2 4 7 9)
theorem t158078_ok : checkTreeNode 11 72 12 [1,4,11,6,7,0,2,8,9,3] [] [] t158078 = true := by
  decide +kernel
def t158077 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t158077_ok : checkTreeNode 11 72 12 [1,4,0,6,7,0,2,8,9,3] [11] [] t158077 = true := by
  decide +kernel
def t158076 : CertTree := (.branch false t188557 [(2,t188558),(8,t188559)])
theorem t158076_ok : checkTreeNode 11 72 12 [1,4,0,6,7,9,2,8,0,3] [] [] t158076 = true := by
  dsimp only [t158076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188557_ok,t188558_ok,t188559_ok]
  decide +kernel
def t158075 : CertTree := (.conflictDup 3 7 7 10)
theorem t158075_ok : checkTreeNode 11 72 12 [1,4,0,6,7,8,2,11,9,3] [] [] t158075 = true := by
  decide +kernel
def t158074 : CertTree := (.conflictDup 2 4 4 7)
theorem t158074_ok : checkTreeNode 11 72 12 [1,4,11,6,7,8,2,0,9,3] [] [] t158074 = true := by
  decide +kernel
def t158073 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2),(1,p 0x18c6)] [])
theorem t158073_ok : checkTreeNode 11 72 12 [1,4,0,6,7,8,2,0,9,3] [11] [] t158073 = true := by
  decide +kernel
def t158072 : CertTree := (.branch false t188554 [(2,t188555),(8,t188556)])
theorem t158072_ok : checkTreeNode 11 72 12 [1,4,0,6,7,8,2,9,0,3] [] [] t158072 = true := by
  dsimp only [t158072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188554_ok,t188555_ok,t188556_ok]
  decide +kernel
def t121200 : CertTree := (.advance 6 8 t158151)
theorem t121200_ok : checkTreeNode 11 72 11 [1,4,0,8,6,0,2,9,7,3] [] [] t121200 = true := by
  dsimp only [t121200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158151_ok]
  decide +kernel
def t121199 : CertTree := (.advance 5 7 t158150)
theorem t121199_ok : checkTreeNode 11 72 11 [1,4,0,8,6,9,2,0,7,3] [] [] t121199 = true := by
  dsimp only [t121199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158150_ok]
  decide +kernel
def t121198 : CertTree := (.advance 6 8 t158149)
theorem t121198_ok : checkTreeNode 11 72 11 [1,4,8,0,6,0,2,9,7,3] [] [] t121198 = true := by
  dsimp only [t121198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158149_ok]
  decide +kernel
def t121197 : CertTree := (.advance 5 7 t158148)
theorem t121197_ok : checkTreeNode 11 72 11 [1,4,8,0,6,9,2,0,7,3] [] [] t121197 = true := by
  dsimp only [t121197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158148_ok]
  decide +kernel
def t121196 : CertTree := (.branch false t158145 [(5,t158146),(7,t158147)])
theorem t121196_ok : checkTreeNode 11 72 11 [1,4,8,9,6,0,2,0,7,3] [] [] t121196 = true := by
  dsimp only [t121196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158145_ok,t158146_ok,t158147_ok]
  decide +kernel
def t121195 : CertTree := (.conflictDup 4 7 7 10)
theorem t121195_ok : checkTreeNode 11 72 11 [1,4,0,0,6,10,2,7,8,3] [] [] t121195 = true := by
  decide +kernel
def t121194 : CertTree := (.advance 8 10 t158144)
theorem t121194_ok : checkTreeNode 11 72 11 [1,4,0,10,6,0,2,7,8,3] [] [] t121194 = true := by
  dsimp only [t121194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158144_ok]
  decide +kernel
def t121193 : CertTree := (.conflictDup 0 3 7 9)
theorem t121193_ok : checkTreeNode 11 72 11 [1,4,10,0,6,0,2,7,8,3] [] [] t121193 = true := by
  decide +kernel
def t121192 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t121192_ok : checkTreeNode 11 72 11 [1,4,0,0,6,0,2,7,8,3] [10] [] t121192 = true := by
  decide +kernel
def t121191 : CertTree := (.branch false t158140 [(2,t158141),(3,t158142),(8,t158143)])
theorem t121191_ok : checkTreeNode 11 72 11 [1,4,0,0,6,8,2,7,0,3] [] [] t121191 = true := by
  dsimp only [t121191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158140_ok,t158141_ok,t158142_ok,t158143_ok]
  decide +kernel
def t121190 : CertTree := (.branch false t158137 [(2,t158138),(5,t158139)])
theorem t121190_ok : checkTreeNode 11 72 11 [1,4,0,8,6,0,2,7,10,3] [] [] t121190 = true := by
  dsimp only [t121190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158137_ok,t158138_ok,t158139_ok]
  decide +kernel
def t121189 : CertTree := (.branch false t158134 [(2,t158135),(8,t158136)])
theorem t121189_ok : checkTreeNode 11 72 11 [1,4,0,8,6,10,2,7,0,3] [] [] t121189 = true := by
  dsimp only [t121189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158134_ok,t158135_ok,t158136_ok]
  decide +kernel
def t121188 : CertTree := (.conflictDup 1 3 3 5)
theorem t121188_ok : checkTreeNode 11 72 11 [1,4,10,8,6,0,2,7,0,3] [] [] t121188 = true := by
  decide +kernel
def t121187 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t121187_ok : checkTreeNode 11 72 11 [1,4,0,8,6,0,2,7,0,3] [10] [] t121187 = true := by
  decide +kernel
def t121186 : CertTree := (.conflictDup 0 3 8 10)
theorem t121186_ok : checkTreeNode 11 72 11 [1,4,8,0,6,0,2,7,10,3] [] [] t121186 = true := by
  decide +kernel
def t121185 : CertTree := (.conflictDup 1 3 5 7)
theorem t121185_ok : checkTreeNode 11 72 11 [1,4,8,0,6,10,2,7,0,3] [] [] t121185 = true := by
  decide +kernel
def t121184 : CertTree := (.branch false t158131 [(5,t158132),(8,t158133)])
theorem t121184_ok : checkTreeNode 11 72 11 [1,4,8,10,6,0,2,7,0,3] [] [] t121184 = true := by
  dsimp only [t121184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158131_ok,t158132_ok,t158133_ok]
  decide +kernel
def t121183 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t121183_ok : checkTreeNode 11 72 11 [1,4,8,0,6,0,2,7,0,3] [10] [] t121183 = true := by
  decide +kernel
def t121182 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t121182_ok : checkTreeNode 11 72 11 [1,4,0,0,6,7,2,10,8,3] [] [] t121182 = true := by
  decide +kernel
def t121181 : CertTree := (.advance 8 10 t158130)
theorem t121181_ok : checkTreeNode 11 72 11 [1,4,0,10,6,7,2,0,8,3] [] [] t121181 = true := by
  dsimp only [t121181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158130_ok]
  decide +kernel
def t121180 : CertTree := (.conflictDup 0 3 4 7)
theorem t121180_ok : checkTreeNode 11 72 11 [1,4,10,0,6,7,2,0,8,3] [] [] t121180 = true := by
  decide +kernel
def t121179 : CertTree := (.dual 10000 [(1667,p 0x992838b1c318818c2),(1666,p 0x89083891c318818c2),(5000,p 0x2108)] [])
theorem t121179_ok : checkTreeNode 11 72 11 [1,4,0,0,6,7,2,0,8,3] [10] [] t121179 = true := by
  decide +kernel
def t121178 : CertTree := (.branch false t158126 [(2,t158127),(3,t158128),(8,t158129)])
theorem t121178_ok : checkTreeNode 11 72 11 [1,4,0,0,6,7,2,8,0,3] [] [] t121178 = true := by
  dsimp only [t121178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158126_ok,t158127_ok,t158128_ok,t158129_ok]
  decide +kernel
def t121177 : CertTree := (.conflictDup 4 6 8 10)
theorem t121177_ok : checkTreeNode 11 72 11 [1,4,0,8,6,7,2,0,10,3] [] [] t121177 = true := by
  decide +kernel
def t121176 : CertTree := (.branch false t158123 [(2,t158124),(8,t158125)])
theorem t121176_ok : checkTreeNode 11 72 11 [1,4,0,8,6,7,2,10,0,3] [] [] t121176 = true := by
  dsimp only [t121176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158123_ok,t158124_ok,t158125_ok]
  decide +kernel
def t121175 : CertTree := (.conflictDup 0 3 4 7)
theorem t121175_ok : checkTreeNode 11 72 11 [1,4,10,8,6,7,2,0,0,3] [] [] t121175 = true := by
  decide +kernel
def t121174 : CertTree := (.dual 9999 [(667,p 0x1554a41c4a0c2c518820c2),(666,p 0x1554a41c420c2c418820c2),(1334,p 0x4a52)] [])
theorem t121174_ok : checkTreeNode 11 72 11 [1,4,0,8,6,7,2,0,0,3] [10] [] t121174 = true := by
  decide +kernel
def t121173 : CertTree := (.branch false t158120 [(2,t158121),(5,t158122)])
theorem t121173_ok : checkTreeNode 11 72 11 [1,4,0,7,6,0,2,8,9,3] [] [] t121173 = true := by
  dsimp only [t121173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158120_ok,t158121_ok,t158122_ok]
  decide +kernel
def t121172 : CertTree := (.advance 5 7 t158119)
theorem t121172_ok : checkTreeNode 11 72 11 [1,4,0,7,6,9,2,8,0,3] [] [] t121172 = true := by
  dsimp only [t121172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158119_ok]
  decide +kernel
def t121171 : CertTree := (.branch false t158116 [(2,t158117),(7,t158118)])
theorem t121171_ok : checkTreeNode 11 72 11 [1,4,0,7,6,8,2,0,9,3] [] [] t121171 = true := by
  dsimp only [t121171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158116_ok,t158117_ok,t158118_ok]
  decide +kernel
def t121170 : CertTree := (.advance 6 8 t158115)
theorem t121170_ok : checkTreeNode 11 72 11 [1,4,0,7,6,8,2,9,0,3] [] [] t121170 = true := by
  dsimp only [t121170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158115_ok]
  decide +kernel
def t121169 : CertTree := (.advance 1 3 t158114)
theorem t121169_ok : checkTreeNode 11 72 11 [1,4,7,9,6,0,2,8,0,3] [] [] t121169 = true := by
  dsimp only [t121169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158114_ok]
  decide +kernel
def t121168 : CertTree := (.advance 6 8 t158113)
theorem t121168_ok : checkTreeNode 11 72 11 [1,4,0,6,8,0,2,9,7,3] [] [] t121168 = true := by
  dsimp only [t121168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158113_ok]
  decide +kernel
def t121167 : CertTree := (.advance 5 7 t158112)
theorem t121167_ok : checkTreeNode 11 72 11 [1,4,0,6,8,9,2,0,7,3] [] [] t121167 = true := by
  dsimp only [t121167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158112_ok]
  decide +kernel
def t121166 : CertTree := (.advance 5 7 t158111)
theorem t121166_ok : checkTreeNode 11 72 11 [1,4,8,6,0,9,2,0,7,3] [] [] t121166 = true := by
  dsimp only [t121166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158111_ok]
  decide +kernel
def t121165 : CertTree := (.branch false t158108 [(5,t158109),(7,t158110)])
theorem t121165_ok : checkTreeNode 11 72 11 [1,4,8,6,9,0,2,0,7,3] [] [] t121165 = true := by
  dsimp only [t121165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158108_ok,t158109_ok,t158110_ok]
  decide +kernel
def t121164 : CertTree := (.advance 8 10 t158107)
theorem t121164_ok : checkTreeNode 11 72 11 [1,4,0,6,0,10,2,7,8,3] [] [] t121164 = true := by
  dsimp only [t121164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158107_ok]
  decide +kernel
def t121163 : CertTree := (.advance 8 10 t158106)
theorem t121163_ok : checkTreeNode 11 72 11 [1,4,0,6,10,0,2,7,8,3] [] [] t121163 = true := by
  dsimp only [t121163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158106_ok]
  decide +kernel
def t121162 : CertTree := (.conflictDup 0 3 7 9)
theorem t121162_ok : checkTreeNode 11 72 11 [1,4,10,6,0,0,2,7,8,3] [] [] t121162 = true := by
  decide +kernel
def t121161 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t121161_ok : checkTreeNode 11 72 11 [1,4,0,6,0,0,2,7,8,3] [10] [] t121161 = true := by
  decide +kernel
def t121160 : CertTree := (.branch false t158102 [(2,t158103),(4,t158104),(8,t158105)])
theorem t121160_ok : checkTreeNode 11 72 11 [1,4,0,6,0,8,2,7,0,3] [] [] t121160 = true := by
  dsimp only [t121160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158102_ok,t158103_ok,t158104_ok,t158105_ok]
  decide +kernel
def t121159 : CertTree := (.branch false t158099 [(2,t158100),(5,t158101)])
theorem t121159_ok : checkTreeNode 11 72 11 [1,4,0,6,8,0,2,7,10,3] [] [] t121159 = true := by
  dsimp only [t121159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158099_ok,t158100_ok,t158101_ok]
  decide +kernel
def t121158 : CertTree := (.branch false t158096 [(2,t158097),(8,t158098)])
theorem t121158_ok : checkTreeNode 11 72 11 [1,4,0,6,8,10,2,7,0,3] [] [] t121158 = true := by
  dsimp only [t121158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158096_ok,t158097_ok,t158098_ok]
  decide +kernel
def t121157 : CertTree := (.conflictDup 1 3 3 5)
theorem t121157_ok : checkTreeNode 11 72 11 [1,4,10,6,8,0,2,7,0,3] [] [] t121157 = true := by
  decide +kernel
def t121156 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t121156_ok : checkTreeNode 11 72 11 [1,4,0,6,8,0,2,7,0,3] [10] [] t121156 = true := by
  decide +kernel
def t121155 : CertTree := (.conflictDup 0 3 8 10)
theorem t121155_ok : checkTreeNode 11 72 11 [1,4,8,6,0,0,2,7,10,3] [] [] t121155 = true := by
  decide +kernel
def t121154 : CertTree := (.conflictDup 0 4 5 8)
theorem t121154_ok : checkTreeNode 11 72 11 [1,4,8,6,0,10,2,7,0,3] [] [] t121154 = true := by
  decide +kernel
def t121153 : CertTree := (.branch false t158093 [(5,t158094),(8,t158095)])
theorem t121153_ok : checkTreeNode 11 72 11 [1,4,8,6,10,0,2,7,0,3] [] [] t121153 = true := by
  dsimp only [t121153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158093_ok,t158094_ok,t158095_ok]
  decide +kernel
def t121152 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t121152_ok : checkTreeNode 11 72 11 [1,4,8,6,0,0,2,7,0,3] [10] [] t121152 = true := by
  decide +kernel
def t121151 : CertTree := (.advance 8 10 t158092)
theorem t121151_ok : checkTreeNode 11 72 11 [1,4,0,6,0,7,2,10,8,3] [] [] t121151 = true := by
  dsimp only [t121151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158092_ok]
  decide +kernel
def t121150 : CertTree := (.advance 8 10 t158091)
theorem t121150_ok : checkTreeNode 11 72 11 [1,4,0,6,10,7,2,0,8,3] [] [] t121150 = true := by
  dsimp only [t121150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158091_ok]
  decide +kernel
def t121149 : CertTree := (.advance 8 10 t158090)
theorem t121149_ok : checkTreeNode 11 72 11 [1,4,10,6,0,7,2,0,8,3] [] [] t121149 = true := by
  dsimp only [t121149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158090_ok]
  decide +kernel
def t121148 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t121148_ok : checkTreeNode 11 72 11 [1,4,0,6,0,7,2,0,8,3] [10] [] t121148 = true := by
  decide +kernel
def t121147 : CertTree := (.branch false t158086 [(2,t158087),(4,t158088),(8,t158089)])
theorem t121147_ok : checkTreeNode 11 72 11 [1,4,0,6,0,7,2,8,0,3] [] [] t121147 = true := by
  dsimp only [t121147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158086_ok,t158087_ok,t158088_ok,t158089_ok]
  decide +kernel
def t121146 : CertTree := (.branch false t158083 [(2,t158084),(7,t158085)])
theorem t121146_ok : checkTreeNode 11 72 11 [1,4,0,6,8,7,2,0,10,3] [] [] t121146 = true := by
  dsimp only [t121146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158083_ok,t158084_ok,t158085_ok]
  decide +kernel
def t121145 : CertTree := (.branch false t158080 [(2,t158081),(8,t158082)])
theorem t121145_ok : checkTreeNode 11 72 11 [1,4,0,6,8,7,2,10,0,3] [] [] t121145 = true := by
  dsimp only [t121145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158080_ok,t158081_ok,t158082_ok]
  decide +kernel
def t121144 : CertTree := (.conflictDup 0 3 4 6)
theorem t121144_ok : checkTreeNode 11 72 11 [1,4,10,6,8,7,2,0,0,3] [] [] t121144 = true := by
  decide +kernel
def t121143 : CertTree := (.dual 9999 [(667,p 0x1554a41c4a0c2c518820c2),(666,p 0x1554a41c420c2c418820c2),(1334,p 0x4a52)] [])
theorem t121143_ok : checkTreeNode 11 72 11 [1,4,0,6,8,7,2,0,0,3] [10] [] t121143 = true := by
  decide +kernel
def t121142 : CertTree := (.conflictDup 0 3 8 10)
theorem t121142_ok : checkTreeNode 11 72 11 [1,4,8,6,0,7,2,0,10,3] [] [] t121142 = true := by
  decide +kernel
def t121141 : CertTree := (.conflictDup 1 3 6 8)
theorem t121141_ok : checkTreeNode 11 72 11 [1,4,8,6,0,7,2,10,0,3] [] [] t121141 = true := by
  decide +kernel
def t121140 : CertTree := (.conflictDup 0 4 4 7)
theorem t121140_ok : checkTreeNode 11 72 11 [1,4,8,6,10,7,2,0,0,3] [] [] t121140 = true := by
  decide +kernel
def t121139 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t121139_ok : checkTreeNode 11 72 11 [1,4,8,6,0,7,2,0,0,3] [10] [] t121139 = true := by
  decide +kernel
def t121138 : CertTree := (.branch false t158077 [(2,t158078),(5,t158079)])
theorem t121138_ok : checkTreeNode 11 72 11 [1,4,0,6,7,0,2,8,9,3] [] [] t121138 = true := by
  dsimp only [t121138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158077_ok,t158078_ok,t158079_ok]
  decide +kernel
def t121137 : CertTree := (.advance 5 7 t158076)
theorem t121137_ok : checkTreeNode 11 72 11 [1,4,0,6,7,9,2,8,0,3] [] [] t121137 = true := by
  dsimp only [t121137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158076_ok]
  decide +kernel
def t121136 : CertTree := (.branch false t158073 [(2,t158074),(7,t158075)])
theorem t121136_ok : checkTreeNode 11 72 11 [1,4,0,6,7,8,2,0,9,3] [] [] t121136 = true := by
  dsimp only [t121136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158073_ok,t158074_ok,t158075_ok]
  decide +kernel
def t121135 : CertTree := (.advance 6 8 t158072)
theorem t121135_ok : checkTreeNode 11 72 11 [1,4,0,6,7,8,2,9,0,3] [] [] t121135 = true := by
  dsimp only [t121135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158072_ok]
  decide +kernel
def t82637 : CertTree := (.advance 8 10 t121200)
theorem t82637_ok : checkTreeNode 11 72 10 [1,4,0,8,6,0,2,9,7,3] [] [] t82637 = true := by
  dsimp only [t82637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121200_ok]
  decide +kernel
def t82636 : CertTree := (.advance 8 10 t121199)
theorem t82636_ok : checkTreeNode 11 72 10 [1,4,0,8,6,9,2,0,7,3] [] [] t82636 = true := by
  dsimp only [t82636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121199_ok]
  decide +kernel
def t82635 : CertTree := (.conflictDup 0 3 3 5)
theorem t82635_ok : checkTreeNode 11 72 10 [1,4,9,8,6,0,2,0,7,3] [] [] t82635 = true := by
  decide +kernel
def t82634 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t82634_ok : checkTreeNode 11 72 10 [1,4,0,8,6,0,2,0,7,3] [9] [] t82634 = true := by
  decide +kernel
def t82633 : CertTree := (.advance 8 10 t121198)
theorem t82633_ok : checkTreeNode 11 72 10 [1,4,8,0,6,0,2,9,7,3] [] [] t82633 = true := by
  dsimp only [t82633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121198_ok]
  decide +kernel
def t82632 : CertTree := (.advance 8 10 t121197)
theorem t82632_ok : checkTreeNode 11 72 10 [1,4,8,0,6,9,2,0,7,3] [] [] t82632 = true := by
  dsimp only [t82632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121197_ok]
  decide +kernel
def t82631 : CertTree := (.advance 8 10 t121196)
theorem t82631_ok : checkTreeNode 11 72 10 [1,4,8,9,6,0,2,0,7,3] [] [] t82631 = true := by
  dsimp only [t82631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121196_ok]
  decide +kernel
def t82630 : CertTree := (.dual 9999 [(1304,p 0x2a520e44731458a41842082102),(435,p 0x22420e3c73142108),(1739,p 0x63182108)] [])
theorem t82630_ok : checkTreeNode 11 72 10 [1,4,8,0,6,0,2,0,7,3] [9] [] t82630 = true := by
  decide +kernel
def t82629 : CertTree := (.branch false t121192 [(2,t121193),(3,t121194),(5,t121195)])
theorem t82629_ok : checkTreeNode 11 72 10 [1,4,0,0,6,0,2,7,8,3] [] [] t82629 = true := by
  dsimp only [t82629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121192_ok,t121193_ok,t121194_ok,t121195_ok]
  decide +kernel
def t82628 : CertTree := (.advance 5 7 t121191)
theorem t82628_ok : checkTreeNode 11 72 10 [1,4,0,0,6,8,2,7,0,3] [] [] t82628 = true := by
  dsimp only [t82628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121191_ok]
  decide +kernel
def t82627 : CertTree := (.branch false t121187 [(2,t121188),(5,t121189),(8,t121190)])
theorem t82627_ok : checkTreeNode 11 72 10 [1,4,0,8,6,0,2,7,0,3] [] [] t82627 = true := by
  dsimp only [t82627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121187_ok,t121188_ok,t121189_ok,t121190_ok]
  decide +kernel
def t82626 : CertTree := (.branch false t121183 [(3,t121184),(5,t121185),(8,t121186)])
theorem t82626_ok : checkTreeNode 11 72 10 [1,4,8,0,6,0,2,7,0,3] [] [] t82626 = true := by
  dsimp only [t82626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121183_ok,t121184_ok,t121185_ok,t121186_ok]
  decide +kernel
def t82625 : CertTree := (.branch false t121179 [(2,t121180),(3,t121181),(7,t121182)])
theorem t82625_ok : checkTreeNode 11 72 10 [1,4,0,0,6,7,2,0,8,3] [] [] t82625 = true := by
  dsimp only [t82625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121179_ok,t121180_ok,t121181_ok,t121182_ok]
  decide +kernel
def t82624 : CertTree := (.advance 6 8 t121178)
theorem t82624_ok : checkTreeNode 11 72 10 [1,4,0,0,6,7,2,8,0,3] [] [] t82624 = true := by
  dsimp only [t82624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121178_ok]
  decide +kernel
def t82623 : CertTree := (.branch false t121174 [(2,t121175),(7,t121176),(8,t121177)])
theorem t82623_ok : checkTreeNode 11 72 10 [1,4,0,8,6,7,2,0,0,3] [] [] t82623 = true := by
  dsimp only [t82623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121174_ok,t121175_ok,t121176_ok,t121177_ok]
  decide +kernel
def t82622 : CertTree := (.conflictDup 6 8 8 10)
theorem t82622_ok : checkTreeNode 11 72 10 [1,4,0,7,6,0,2,9,8,3] [] [] t82622 = true := by
  decide +kernel
def t82621 : CertTree := (.conflictDup 5 7 8 10)
theorem t82621_ok : checkTreeNode 11 72 10 [1,4,0,7,6,9,2,0,8,3] [] [] t82621 = true := by
  decide +kernel
def t82620 : CertTree := (.conflictDup 1 3 3 5)
theorem t82620_ok : checkTreeNode 11 72 10 [1,4,9,7,6,0,2,0,8,3] [] [] t82620 = true := by
  decide +kernel
def t82619 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t82619_ok : checkTreeNode 11 72 10 [1,4,0,7,6,0,2,0,8,3] [9] [] t82619 = true := by
  decide +kernel
def t82618 : CertTree := (.advance 6 8 t121173)
theorem t82618_ok : checkTreeNode 11 72 10 [1,4,0,7,6,0,2,8,9,3] [] [] t82618 = true := by
  dsimp only [t82618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121173_ok]
  decide +kernel
def t82617 : CertTree := (.advance 6 8 t121172)
theorem t82617_ok : checkTreeNode 11 72 10 [1,4,0,7,6,9,2,8,0,3] [] [] t82617 = true := by
  dsimp only [t82617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121172_ok]
  decide +kernel
def t82616 : CertTree := (.conflictDup 1 3 3 5)
theorem t82616_ok : checkTreeNode 11 72 10 [1,4,9,7,6,0,2,8,0,3] [] [] t82616 = true := by
  decide +kernel
def t82615 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t82615_ok : checkTreeNode 11 72 10 [1,4,0,7,6,0,2,8,0,3] [9] [] t82615 = true := by
  decide +kernel
def t82614 : CertTree := (.advance 5 7 t121171)
theorem t82614_ok : checkTreeNode 11 72 10 [1,4,0,7,6,8,2,0,9,3] [] [] t82614 = true := by
  dsimp only [t82614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121171_ok]
  decide +kernel
def t82613 : CertTree := (.advance 5 7 t121170)
theorem t82613_ok : checkTreeNode 11 72 10 [1,4,0,7,6,8,2,9,0,3] [] [] t82613 = true := by
  dsimp only [t82613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121170_ok]
  decide +kernel
def t82612 : CertTree := (.conflictDup 2 4 4 7)
theorem t82612_ok : checkTreeNode 11 72 10 [1,4,9,7,6,8,2,0,0,3] [] [] t82612 = true := by
  decide +kernel
def t82611 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t82611_ok : checkTreeNode 11 72 10 [1,4,0,7,6,8,2,0,0,3] [9] [] t82611 = true := by
  decide +kernel
def t82610 : CertTree := (.conflictDup 0 3 8 10)
theorem t82610_ok : checkTreeNode 11 72 10 [1,4,7,0,6,0,2,8,9,3] [] [] t82610 = true := by
  decide +kernel
def t82609 : CertTree := (.conflictDup 1 3 5 7)
theorem t82609_ok : checkTreeNode 11 72 10 [1,4,7,0,6,9,2,8,0,3] [] [] t82609 = true := by
  decide +kernel
def t82608 : CertTree := (.advance 6 8 t121169)
theorem t82608_ok : checkTreeNode 11 72 10 [1,4,7,9,6,0,2,8,0,3] [] [] t82608 = true := by
  dsimp only [t82608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121169_ok]
  decide +kernel
def t82607 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t82607_ok : checkTreeNode 11 72 10 [1,4,7,0,6,0,2,8,0,3] [9] [] t82607 = true := by
  decide +kernel
def t82606 : CertTree := (.conflictDup 0 3 8 10)
theorem t82606_ok : checkTreeNode 11 72 10 [1,4,7,0,6,8,2,0,9,3] [] [] t82606 = true := by
  decide +kernel
def t82605 : CertTree := (.conflictDup 1 3 6 8)
theorem t82605_ok : checkTreeNode 11 72 10 [1,4,7,0,6,8,2,9,0,3] [] [] t82605 = true := by
  decide +kernel
def t82604 : CertTree := (.conflictDup 2 4 4 7)
theorem t82604_ok : checkTreeNode 11 72 10 [1,4,7,9,6,8,2,0,0,3] [] [] t82604 = true := by
  decide +kernel
def t82603 : CertTree := (.dual 9997 [(370,p 0x555290714830a41488e41872083902),(2593,p 0x1544841c2108),(1111,p 0x94a42108)] [])
theorem t82603_ok : checkTreeNode 11 72 10 [1,4,7,0,6,8,2,0,0,3] [9] [] t82603 = true := by
  decide +kernel
def t82602 : CertTree := (.conflictDup 0 3 8 10)
theorem t82602_ok : checkTreeNode 11 72 10 [1,4,7,8,6,0,2,0,9,3] [] [] t82602 = true := by
  decide +kernel
def t82601 : CertTree := (.conflictDup 1 3 6 8)
theorem t82601_ok : checkTreeNode 11 72 10 [1,4,7,8,6,0,2,9,0,3] [] [] t82601 = true := by
  decide +kernel
def t82600 : CertTree := (.conflictDup 1 3 5 7)
theorem t82600_ok : checkTreeNode 11 72 10 [1,4,7,8,6,9,2,0,0,3] [] [] t82600 = true := by
  decide +kernel
def t82599 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t82599_ok : checkTreeNode 11 72 10 [1,4,7,8,6,0,2,0,0,3] [9] [] t82599 = true := by
  decide +kernel
def t82598 : CertTree := (.advance 8 10 t121168)
theorem t82598_ok : checkTreeNode 11 72 10 [1,4,0,6,8,0,2,9,7,3] [] [] t82598 = true := by
  dsimp only [t82598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121168_ok]
  decide +kernel
def t82597 : CertTree := (.advance 8 10 t121167)
theorem t82597_ok : checkTreeNode 11 72 10 [1,4,0,6,8,9,2,0,7,3] [] [] t82597 = true := by
  dsimp only [t82597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121167_ok]
  decide +kernel
def t82596 : CertTree := (.conflictDup 0 3 3 5)
theorem t82596_ok : checkTreeNode 11 72 10 [1,4,9,6,8,0,2,0,7,3] [] [] t82596 = true := by
  decide +kernel
def t82595 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t82595_ok : checkTreeNode 11 72 10 [1,4,0,6,8,0,2,0,7,3] [9] [] t82595 = true := by
  decide +kernel
def t82594 : CertTree := (.conflictDup 0 4 7 10)
theorem t82594_ok : checkTreeNode 11 72 10 [1,4,8,6,0,0,2,9,7,3] [] [] t82594 = true := by
  decide +kernel
def t82593 : CertTree := (.advance 8 10 t121166)
theorem t82593_ok : checkTreeNode 11 72 10 [1,4,8,6,0,9,2,0,7,3] [] [] t82593 = true := by
  dsimp only [t82593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121166_ok]
  decide +kernel
def t82592 : CertTree := (.advance 8 10 t121165)
theorem t82592_ok : checkTreeNode 11 72 10 [1,4,8,6,9,0,2,0,7,3] [] [] t82592 = true := by
  dsimp only [t82592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121165_ok]
  decide +kernel
def t82591 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t82591_ok : checkTreeNode 11 72 10 [1,4,8,6,0,0,2,0,7,3] [9] [] t82591 = true := by
  decide +kernel
def t82590 : CertTree := (.branch false t121161 [(2,t121162),(4,t121163),(5,t121164)])
theorem t82590_ok : checkTreeNode 11 72 10 [1,4,0,6,0,0,2,7,8,3] [] [] t82590 = true := by
  dsimp only [t82590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121161_ok,t121162_ok,t121163_ok,t121164_ok]
  decide +kernel
def t82589 : CertTree := (.advance 5 7 t121160)
theorem t82589_ok : checkTreeNode 11 72 10 [1,4,0,6,0,8,2,7,0,3] [] [] t82589 = true := by
  dsimp only [t82589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121160_ok]
  decide +kernel
def t82588 : CertTree := (.branch false t121156 [(2,t121157),(5,t121158),(8,t121159)])
theorem t82588_ok : checkTreeNode 11 72 10 [1,4,0,6,8,0,2,7,0,3] [] [] t82588 = true := by
  dsimp only [t82588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121156_ok,t121157_ok,t121158_ok,t121159_ok]
  decide +kernel
def t82587 : CertTree := (.branch false t121152 [(4,t121153),(5,t121154),(8,t121155)])
theorem t82587_ok : checkTreeNode 11 72 10 [1,4,8,6,0,0,2,7,0,3] [] [] t82587 = true := by
  dsimp only [t82587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121152_ok,t121153_ok,t121154_ok,t121155_ok]
  decide +kernel
def t82586 : CertTree := (.branch false t121148 [(2,t121149),(4,t121150),(7,t121151)])
theorem t82586_ok : checkTreeNode 11 72 10 [1,4,0,6,0,7,2,0,8,3] [] [] t82586 = true := by
  dsimp only [t82586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121148_ok,t121149_ok,t121150_ok,t121151_ok]
  decide +kernel
def t82585 : CertTree := (.advance 6 8 t121147)
theorem t82585_ok : checkTreeNode 11 72 10 [1,4,0,6,0,7,2,8,0,3] [] [] t82585 = true := by
  dsimp only [t82585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121147_ok]
  decide +kernel
def t82584 : CertTree := (.branch false t121143 [(2,t121144),(7,t121145),(8,t121146)])
theorem t82584_ok : checkTreeNode 11 72 10 [1,4,0,6,8,7,2,0,0,3] [] [] t82584 = true := by
  dsimp only [t82584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121143_ok,t121144_ok,t121145_ok,t121146_ok]
  decide +kernel
def t82583 : CertTree := (.branch false t121139 [(4,t121140),(7,t121141),(8,t121142)])
theorem t82583_ok : checkTreeNode 11 72 10 [1,4,8,6,0,7,2,0,0,3] [] [] t82583 = true := by
  dsimp only [t82583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121139_ok,t121140_ok,t121141_ok,t121142_ok]
  decide +kernel
def t82582 : CertTree := (.conflictDup 6 8 8 10)
theorem t82582_ok : checkTreeNode 11 72 10 [1,4,0,6,7,0,2,9,8,3] [] [] t82582 = true := by
  decide +kernel
def t82581 : CertTree := (.conflictDup 5 7 8 10)
theorem t82581_ok : checkTreeNode 11 72 10 [1,4,0,6,7,9,2,0,8,3] [] [] t82581 = true := by
  decide +kernel
def t82580 : CertTree := (.conflictDup 1 3 3 5)
theorem t82580_ok : checkTreeNode 11 72 10 [1,4,9,6,7,0,2,0,8,3] [] [] t82580 = true := by
  decide +kernel
def t82579 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t82579_ok : checkTreeNode 11 72 10 [1,4,0,6,7,0,2,0,8,3] [9] [] t82579 = true := by
  decide +kernel
def t82578 : CertTree := (.advance 6 8 t121138)
theorem t82578_ok : checkTreeNode 11 72 10 [1,4,0,6,7,0,2,8,9,3] [] [] t82578 = true := by
  dsimp only [t82578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121138_ok]
  decide +kernel
def t82577 : CertTree := (.advance 6 8 t121137)
theorem t82577_ok : checkTreeNode 11 72 10 [1,4,0,6,7,9,2,8,0,3] [] [] t82577 = true := by
  dsimp only [t82577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121137_ok]
  decide +kernel
def t82576 : CertTree := (.conflictDup 1 3 3 5)
theorem t82576_ok : checkTreeNode 11 72 10 [1,4,9,6,7,0,2,8,0,3] [] [] t82576 = true := by
  decide +kernel
def t82575 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t82575_ok : checkTreeNode 11 72 10 [1,4,0,6,7,0,2,8,0,3] [9] [] t82575 = true := by
  decide +kernel
def t82574 : CertTree := (.advance 5 7 t121136)
theorem t82574_ok : checkTreeNode 11 72 10 [1,4,0,6,7,8,2,0,9,3] [] [] t82574 = true := by
  dsimp only [t82574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121136_ok]
  decide +kernel
def t82573 : CertTree := (.advance 5 7 t121135)
theorem t82573_ok : checkTreeNode 11 72 10 [1,4,0,6,7,8,2,9,0,3] [] [] t82573 = true := by
  dsimp only [t82573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121135_ok]
  decide +kernel
def t82572 : CertTree := (.conflictDup 2 4 4 6)
theorem t82572_ok : checkTreeNode 11 72 10 [1,4,9,6,7,8,2,0,0,3] [] [] t82572 = true := by
  decide +kernel
def t82571 : CertTree := (.dual 16 [(1,p 0x555290714830a41442083c718838c2),(1,p 0x2a890838841818c6),(4,p 0x4a52)] [])
theorem t82571_ok : checkTreeNode 11 72 10 [1,4,0,6,7,8,2,0,0,3] [9] [] t82571 = true := by
  decide +kernel
def t48731 : CertTree := (.conflictDup 6 8 8 10)
theorem t48731_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,2,8,7,3] [] [] t48731 = true := by
  decide +kernel
def t48730 : CertTree := (.conflictDup 5 7 8 10)
theorem t48730_ok : checkTreeNode 11 72 9 [1,4,0,0,6,8,2,0,7,3] [] [] t48730 = true := by
  decide +kernel
def t48729 : CertTree := (.branch false t82634 [(2,t82635),(5,t82636),(7,t82637)])
theorem t48729_ok : checkTreeNode 11 72 9 [1,4,0,8,6,0,2,0,7,3] [] [] t48729 = true := by
  dsimp only [t48729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82634_ok,t82635_ok,t82636_ok,t82637_ok]
  decide +kernel
def t48728 : CertTree := (.branch false t82630 [(3,t82631),(5,t82632),(7,t82633)])
theorem t48728_ok : checkTreeNode 11 72 9 [1,4,8,0,6,0,2,0,7,3] [] [] t48728 = true := by
  dsimp only [t48728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82630_ok,t82631_ok,t82632_ok,t82633_ok]
  decide +kernel
def t48727 : CertTree := (.dual 10000 [(490,p 0x54a41c990628f2c518828c2),(588,p 0x54a41c88e628d2c418820c2),(98,p 0x54a41c88e628b1c318818c2),(393,p 0x44841c78e628b1c318818c2)] [])
theorem t48727_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,2,0,7,3] [8] [] t48727 = true := by
  decide +kernel
def t48726 : CertTree := (.advance 6 8 t82629)
theorem t48726_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,2,7,8,3] [] [] t48726 = true := by
  dsimp only [t48726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82629_ok]
  decide +kernel
def t48725 : CertTree := (.advance 6 8 t82628)
theorem t48725_ok : checkTreeNode 11 72 9 [1,4,0,0,6,8,2,7,0,3] [] [] t48725 = true := by
  dsimp only [t48725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82628_ok]
  decide +kernel
def t48724 : CertTree := (.advance 6 8 t82627)
theorem t48724_ok : checkTreeNode 11 72 9 [1,4,0,8,6,0,2,7,0,3] [] [] t48724 = true := by
  dsimp only [t48724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82627_ok]
  decide +kernel
def t48723 : CertTree := (.advance 6 8 t82626)
theorem t48723_ok : checkTreeNode 11 72 9 [1,4,8,0,6,0,2,7,0,3] [] [] t48723 = true := by
  dsimp only [t48723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82626_ok]
  decide +kernel
def t48722 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t48722_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,2,7,0,3] [8] [] t48722 = true := by
  decide +kernel
def t48721 : CertTree := (.advance 5 7 t82625)
theorem t48721_ok : checkTreeNode 11 72 9 [1,4,0,0,6,7,2,0,8,3] [] [] t48721 = true := by
  dsimp only [t48721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82625_ok]
  decide +kernel
def t48720 : CertTree := (.advance 5 7 t82624)
theorem t48720_ok : checkTreeNode 11 72 9 [1,4,0,0,6,7,2,8,0,3] [] [] t48720 = true := by
  dsimp only [t48720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82624_ok]
  decide +kernel
def t48719 : CertTree := (.advance 5 7 t82623)
theorem t48719_ok : checkTreeNode 11 72 9 [1,4,0,8,6,7,2,0,0,3] [] [] t48719 = true := by
  dsimp only [t48719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82623_ok]
  decide +kernel
def t48718 : CertTree := (.conflictDup 0 3 4 6)
theorem t48718_ok : checkTreeNode 11 72 9 [1,4,8,0,6,7,2,0,0,3] [] [] t48718 = true := by
  decide +kernel
def t48717 : CertTree := (.dual 8 [(1,p 0x555290710830d2c418820c2),(1,p 0x1521081218c6)] [])
theorem t48717_ok : checkTreeNode 11 72 9 [1,4,0,0,6,7,2,0,0,3] [8] [] t48717 = true := by
  decide +kernel
def t48716 : CertTree := (.branch false t82619 [(2,t82620),(5,t82621),(7,t82622)])
theorem t48716_ok : checkTreeNode 11 72 9 [1,4,0,7,6,0,2,0,8,3] [] [] t48716 = true := by
  dsimp only [t48716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82619_ok,t82620_ok,t82621_ok,t82622_ok]
  decide +kernel
def t48715 : CertTree := (.branch false t82615 [(2,t82616),(5,t82617),(8,t82618)])
theorem t48715_ok : checkTreeNode 11 72 9 [1,4,0,7,6,0,2,8,0,3] [] [] t48715 = true := by
  dsimp only [t48715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82615_ok,t82616_ok,t82617_ok,t82618_ok]
  decide +kernel
def t48714 : CertTree := (.branch false t82611 [(2,t82612),(7,t82613),(8,t82614)])
theorem t48714_ok : checkTreeNode 11 72 9 [1,4,0,7,6,8,2,0,0,3] [] [] t48714 = true := by
  dsimp only [t48714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82611_ok,t82612_ok,t82613_ok,t82614_ok]
  decide +kernel
def t48713 : CertTree := (.conflictDup 0 3 3 5)
theorem t48713_ok : checkTreeNode 11 72 9 [1,4,8,7,6,0,2,0,0,3] [] [] t48713 = true := by
  decide +kernel
def t48712 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t48712_ok : checkTreeNode 11 72 9 [1,4,0,7,6,0,2,0,0,3] [8] [] t48712 = true := by
  decide +kernel
def t48711 : CertTree := (.conflictDup 1 3 8 10)
theorem t48711_ok : checkTreeNode 11 72 9 [1,4,7,0,6,0,2,0,8,3] [] [] t48711 = true := by
  decide +kernel
def t48710 : CertTree := (.branch false t82607 [(3,t82608),(5,t82609),(8,t82610)])
theorem t48710_ok : checkTreeNode 11 72 9 [1,4,7,0,6,0,2,8,0,3] [] [] t48710 = true := by
  dsimp only [t48710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82607_ok,t82608_ok,t82609_ok,t82610_ok]
  decide +kernel
def t48709 : CertTree := (.branch false t82603 [(3,t82604),(7,t82605),(8,t82606)])
theorem t48709_ok : checkTreeNode 11 72 9 [1,4,7,0,6,8,2,0,0,3] [] [] t48709 = true := by
  dsimp only [t48709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82603_ok,t82604_ok,t82605_ok,t82606_ok]
  decide +kernel
def t48708 : CertTree := (.branch false t82599 [(5,t82600),(7,t82601),(8,t82602)])
theorem t48708_ok : checkTreeNode 11 72 9 [1,4,7,8,6,0,2,0,0,3] [] [] t48708 = true := by
  dsimp only [t48708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82599_ok,t82600_ok,t82601_ok,t82602_ok]
  decide +kernel
def t48707 : CertTree := (.dual 8 [(1,p 0xaaa520e44731468a41842082102),(1,p 0x2a42103463142108)] [])
theorem t48707_ok : checkTreeNode 11 72 9 [1,4,7,0,6,0,2,0,0,3] [8] [] t48707 = true := by
  decide +kernel
def t48706 : CertTree := (.conflictDup 6 8 8 10)
theorem t48706_ok : checkTreeNode 11 72 9 [1,4,0,6,0,0,2,8,7,3] [] [] t48706 = true := by
  decide +kernel
def t48705 : CertTree := (.conflictDup 5 7 8 10)
theorem t48705_ok : checkTreeNode 11 72 9 [1,4,0,6,0,8,2,0,7,3] [] [] t48705 = true := by
  decide +kernel
def t48704 : CertTree := (.branch false t82595 [(2,t82596),(5,t82597),(7,t82598)])
theorem t48704_ok : checkTreeNode 11 72 9 [1,4,0,6,8,0,2,0,7,3] [] [] t48704 = true := by
  dsimp only [t48704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82595_ok,t82596_ok,t82597_ok,t82598_ok]
  decide +kernel
def t48703 : CertTree := (.branch false t82591 [(4,t82592),(5,t82593),(7,t82594)])
theorem t48703_ok : checkTreeNode 11 72 9 [1,4,8,6,0,0,2,0,7,3] [] [] t48703 = true := by
  dsimp only [t48703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82591_ok,t82592_ok,t82593_ok,t82594_ok]
  decide +kernel
def t48702 : CertTree := (.dual 7 [(1,p 0x54a41c89e31482c418820c2)] [])
theorem t48702_ok : checkTreeNode 11 72 9 [1,4,0,6,0,0,2,0,7,3] [8] [] t48702 = true := by
  decide +kernel
def t48701 : CertTree := (.advance 6 8 t82590)
theorem t48701_ok : checkTreeNode 11 72 9 [1,4,0,6,0,0,2,7,8,3] [] [] t48701 = true := by
  dsimp only [t48701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82590_ok]
  decide +kernel
def t48700 : CertTree := (.advance 6 8 t82589)
theorem t48700_ok : checkTreeNode 11 72 9 [1,4,0,6,0,8,2,7,0,3] [] [] t48700 = true := by
  dsimp only [t48700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82589_ok]
  decide +kernel
def t48699 : CertTree := (.advance 6 8 t82588)
theorem t48699_ok : checkTreeNode 11 72 9 [1,4,0,6,8,0,2,7,0,3] [] [] t48699 = true := by
  dsimp only [t48699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82588_ok]
  decide +kernel
def t48698 : CertTree := (.advance 6 8 t82587)
theorem t48698_ok : checkTreeNode 11 72 9 [1,4,8,6,0,0,2,7,0,3] [] [] t48698 = true := by
  dsimp only [t48698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82587_ok]
  decide +kernel
def t48697 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t48697_ok : checkTreeNode 11 72 9 [1,4,0,6,0,0,2,7,0,3] [8] [] t48697 = true := by
  decide +kernel
def t48696 : CertTree := (.advance 5 7 t82586)
theorem t48696_ok : checkTreeNode 11 72 9 [1,4,0,6,0,7,2,0,8,3] [] [] t48696 = true := by
  dsimp only [t48696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82586_ok]
  decide +kernel
def t48695 : CertTree := (.advance 5 7 t82585)
theorem t48695_ok : checkTreeNode 11 72 9 [1,4,0,6,0,7,2,8,0,3] [] [] t48695 = true := by
  dsimp only [t48695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82585_ok]
  decide +kernel
def t48694 : CertTree := (.advance 5 7 t82584)
theorem t48694_ok : checkTreeNode 11 72 9 [1,4,0,6,8,7,2,0,0,3] [] [] t48694 = true := by
  dsimp only [t48694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82584_ok]
  decide +kernel
def t48693 : CertTree := (.advance 5 7 t82583)
theorem t48693_ok : checkTreeNode 11 72 9 [1,4,8,6,0,7,2,0,0,3] [] [] t48693 = true := by
  dsimp only [t48693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82583_ok]
  decide +kernel
def t48692 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t48692_ok : checkTreeNode 11 72 9 [1,4,0,6,0,7,2,0,0,3] [8] [] t48692 = true := by
  decide +kernel
def t48691 : CertTree := (.branch false t82579 [(2,t82580),(5,t82581),(7,t82582)])
theorem t48691_ok : checkTreeNode 11 72 9 [1,4,0,6,7,0,2,0,8,3] [] [] t48691 = true := by
  dsimp only [t48691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82579_ok,t82580_ok,t82581_ok,t82582_ok]
  decide +kernel
def t48690 : CertTree := (.branch false t82575 [(2,t82576),(5,t82577),(8,t82578)])
theorem t48690_ok : checkTreeNode 11 72 9 [1,4,0,6,7,0,2,8,0,3] [] [] t48690 = true := by
  dsimp only [t48690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82575_ok,t82576_ok,t82577_ok,t82578_ok]
  decide +kernel
def t48689 : CertTree := (.branch false t82571 [(2,t82572),(7,t82573),(8,t82574)])
theorem t48689_ok : checkTreeNode 11 72 9 [1,4,0,6,7,8,2,0,0,3] [] [] t48689 = true := by
  dsimp only [t48689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82571_ok,t82572_ok,t82573_ok,t82574_ok]
  decide +kernel
def t48688 : CertTree := (.conflictDup 0 3 3 5)
theorem t48688_ok : checkTreeNode 11 72 9 [1,4,8,6,7,0,2,0,0,3] [] [] t48688 = true := by
  decide +kernel
def t48687 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t48687_ok : checkTreeNode 11 72 9 [1,4,0,6,7,0,2,0,0,3] [8] [] t48687 = true := by
  decide +kernel
def t24615 : CertTree := (.branch false t48727 [(2,t48728),(3,t48729),(5,t48730),(7,t48731)])
theorem t24615_ok : checkTreeNode 11 72 8 [1,4,0,0,6,0,2,0,7,3] [] [] t24615 = true := by
  dsimp only [t24615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48727_ok,t48728_ok,t48729_ok,t48730_ok,t48731_ok]
  decide +kernel
def t24614 : CertTree := (.branch false t48722 [(2,t48723),(3,t48724),(5,t48725),(8,t48726)])
theorem t24614_ok : checkTreeNode 11 72 8 [1,4,0,0,6,0,2,7,0,3] [] [] t24614 = true := by
  dsimp only [t24614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48722_ok,t48723_ok,t48724_ok,t48725_ok,t48726_ok]
  decide +kernel
def t24613 : CertTree := (.branch false t48717 [(2,t48718),(3,t48719),(7,t48720),(8,t48721)])
theorem t24613_ok : checkTreeNode 11 72 8 [1,4,0,0,6,7,2,0,0,3] [] [] t24613 = true := by
  dsimp only [t24613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48717_ok,t48718_ok,t48719_ok,t48720_ok,t48721_ok]
  decide +kernel
def t24612 : CertTree := (.branch false t48712 [(2,t48713),(5,t48714),(7,t48715),(8,t48716)])
theorem t24612_ok : checkTreeNode 11 72 8 [1,4,0,7,6,0,2,0,0,3] [] [] t24612 = true := by
  dsimp only [t24612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48712_ok,t48713_ok,t48714_ok,t48715_ok,t48716_ok]
  decide +kernel
def t24611 : CertTree := (.branch false t48707 [(3,t48708),(5,t48709),(7,t48710),(8,t48711)])
theorem t24611_ok : checkTreeNode 11 72 8 [1,4,7,0,6,0,2,0,0,3] [] [] t24611 = true := by
  dsimp only [t24611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48707_ok,t48708_ok,t48709_ok,t48710_ok,t48711_ok]
  decide +kernel
def t24610 : CertTree := (.dual 33 [(1,p 0x1554a41c990628f2c518828c2),(1,p 0x1554a41c890628f2c418820c2),(2,p 0x1554a41c88e628d2c418820c2),(1,p 0x1544841c78e62891c318818c2)] [])
theorem t24610_ok : checkTreeNode 11 72 8 [1,4,0,0,6,0,2,0,0,3] [7] [] t24610 = true := by
  decide +kernel
def t24609 : CertTree := (.branch false t48702 [(2,t48703),(4,t48704),(5,t48705),(7,t48706)])
theorem t24609_ok : checkTreeNode 11 72 8 [1,4,0,6,0,0,2,0,7,3] [] [] t24609 = true := by
  dsimp only [t24609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48702_ok,t48703_ok,t48704_ok,t48705_ok,t48706_ok]
  decide +kernel
def t24608 : CertTree := (.branch false t48697 [(2,t48698),(4,t48699),(5,t48700),(8,t48701)])
theorem t24608_ok : checkTreeNode 11 72 8 [1,4,0,6,0,0,2,7,0,3] [] [] t24608 = true := by
  dsimp only [t24608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48697_ok,t48698_ok,t48699_ok,t48700_ok,t48701_ok]
  decide +kernel
def t24607 : CertTree := (.branch false t48692 [(2,t48693),(4,t48694),(7,t48695),(8,t48696)])
theorem t24607_ok : checkTreeNode 11 72 8 [1,4,0,6,0,7,2,0,0,3] [] [] t24607 = true := by
  dsimp only [t24607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48692_ok,t48693_ok,t48694_ok,t48695_ok,t48696_ok]
  decide +kernel
def t24606 : CertTree := (.branch false t48687 [(2,t48688),(5,t48689),(7,t48690),(8,t48691)])
theorem t24606_ok : checkTreeNode 11 72 8 [1,4,0,6,7,0,2,0,0,3] [] [] t24606 = true := by
  dsimp only [t24606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48687_ok,t48688_ok,t48689_ok,t48690_ok,t48691_ok]
  decide +kernel
def t24605 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t24605_ok : checkTreeNode 11 72 8 [1,4,7,6,0,0,2,0,0,3] [] [] t24605 = true := by
  decide +kernel
def t24604 : CertTree := (.dual 9999 [(667,p 0x1554a41c99e39482c518820c2),(666,p 0x1554a41c89e39482c418820c2),(1334,p 0x4a52)] [])
theorem t24604_ok : checkTreeNode 11 72 8 [1,4,0,6,0,0,2,0,0,3] [7] [] t24604 = true := by
  decide +kernel
def t9888 : CertTree := (.branch false t24610 [(2,t24611),(3,t24612),(5,t24613),(7,t24614),(8,t24615)])
theorem t9888_ok : checkTreeNode 11 72 7 [1,4,0,0,6,0,2,0,0,3] [] [] t9888 = true := by
  dsimp only [t9888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24610_ok,t24611_ok,t24612_ok,t24613_ok,t24614_ok,t24615_ok]
  decide +kernel
def t9887 : CertTree := (.branch false t24604 [(2,t24605),(4,t24606),(5,t24607),(7,t24608),(8,t24609)])
theorem t9887_ok : checkTreeNode 11 72 7 [1,4,0,6,0,0,2,0,0,3] [] [] t9887 = true := by
  dsimp only [t9887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24604_ok,t24605_ok,t24606_ok,t24607_ok,t24608_ok,t24609_ok]
  decide +kernel
end Pure11L72
