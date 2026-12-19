import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208220 : CertTree := (.conflictDup 3 5 8 10)
theorem t208220_ok : checkTreeNode 12 85 16 [1,2,11,8,12,6,10,7,15,5,4] [] [] t208220 = true := by
  decide +kernel
def t208219 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208219_ok : checkTreeNode 12 85 16 [1,2,11,8,12,6,10,7,0,5,4] [15] [] t208219 = true := by
  decide +kernel
def t201847 : CertTree := (.branch false t208219 [(8,t208220)])
theorem t201847_ok : checkTreeNode 12 85 15 [1,2,11,8,12,6,10,7,0,5,4] [] [] t201847 = true := by
  dsimp only [t201847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208219_ok,t208220_ok]
  decide +kernel
def t201846 : CertTree := (.conflictDup 3 5 8 10)
theorem t201846_ok : checkTreeNode 12 85 15 [1,2,10,8,11,6,0,7,14,5,4] [] [] t201846 = true := by
  decide +kernel
def t201845 : CertTree := (.conflictDup 0 4 6 8)
theorem t201845_ok : checkTreeNode 12 85 15 [1,2,10,8,11,6,14,7,0,5,4] [] [] t201845 = true := by
  decide +kernel
def t201844 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201844_ok : checkTreeNode 12 85 15 [1,2,10,8,11,6,0,7,0,5,4] [14] [] t201844 = true := by
  decide +kernel
def t187303 : CertTree := (.conflictDup 0 3 8 10)
theorem t187303_ok : checkTreeNode 12 85 14 [1,2,13,10,7,8,6,12,11,5,4] [] [] t187303 = true := by
  decide +kernel
def t187302 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t187302_ok : checkTreeNode 12 85 14 [1,2,0,10,7,8,6,12,11,5,4] [13] [] t187302 = true := by
  decide +kernel
def t187301 : CertTree := (.conflictDup 2 5 7 11)
theorem t187301_ok : checkTreeNode 12 85 14 [1,2,13,7,11,8,6,10,12,5,4] [] [] t187301 = true := by
  decide +kernel
def t187300 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t187300_ok : checkTreeNode 12 85 14 [1,2,0,7,11,8,6,10,12,5,4] [13] [] t187300 = true := by
  decide +kernel
def t187299 : CertTree := (.conflictDup 3 5 6 8)
theorem t187299_ok : checkTreeNode 12 85 14 [1,2,0,10,11,6,13,8,7,5,4] [] [] t187299 = true := by
  decide +kernel
def t187298 : CertTree := (.conflictDup 0 3 8 11)
theorem t187298_ok : checkTreeNode 12 85 14 [1,2,13,10,11,6,0,8,7,5,4] [] [] t187298 = true := by
  decide +kernel
def t187297 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t187297_ok : checkTreeNode 12 85 14 [1,2,0,10,11,6,0,8,7,5,4] [13] [] t187297 = true := by
  decide +kernel
def t187296 : CertTree := (.conflictDup 4 7 7 11)
theorem t187296_ok : checkTreeNode 12 85 14 [1,2,0,10,13,6,8,11,7,5,4] [] [] t187296 = true := by
  decide +kernel
def t187295 : CertTree := (.conflictDup 0 3 8 11)
theorem t187295_ok : checkTreeNode 12 85 14 [1,2,13,10,0,6,8,11,7,5,4] [] [] t187295 = true := by
  decide +kernel
def t187294 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187294_ok : checkTreeNode 12 85 14 [1,2,0,10,0,6,8,11,7,5,4] [13] [] t187294 = true := by
  decide +kernel
def t187293 : CertTree := (.conflictDup 4 7 7 10)
theorem t187293_ok : checkTreeNode 12 85 14 [1,2,0,10,11,6,8,13,7,5,4] [] [] t187293 = true := by
  decide +kernel
def t187292 : CertTree := (.conflictDup 0 3 8 11)
theorem t187292_ok : checkTreeNode 12 85 14 [1,2,13,10,11,6,8,0,7,5,4] [] [] t187292 = true := by
  decide +kernel
def t187291 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187291_ok : checkTreeNode 12 85 14 [1,2,0,10,11,6,8,0,7,5,4] [13] [] t187291 = true := by
  decide +kernel
def t187290 : CertTree := (.conflictDup 3 5 5 7)
theorem t187290_ok : checkTreeNode 12 85 14 [1,2,0,11,8,6,13,10,7,5,4] [] [] t187290 = true := by
  decide +kernel
def t187289 : CertTree := (.conflictDup 0 3 8 11)
theorem t187289_ok : checkTreeNode 12 85 14 [1,2,13,11,8,6,0,10,7,5,4] [] [] t187289 = true := by
  decide +kernel
def t187288 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t187288_ok : checkTreeNode 12 85 14 [1,2,0,11,8,6,0,10,7,5,4] [13] [] t187288 = true := by
  decide +kernel
def t187287 : CertTree := (.conflictDup 4 7 7 10)
theorem t187287_ok : checkTreeNode 12 85 14 [1,2,0,10,8,6,11,13,7,5,4] [] [] t187287 = true := by
  decide +kernel
def t187286 : CertTree := (.conflictDup 0 3 8 11)
theorem t187286_ok : checkTreeNode 12 85 14 [1,2,13,10,8,6,11,0,7,5,4] [] [] t187286 = true := by
  decide +kernel
def t187285 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187285_ok : checkTreeNode 12 85 14 [1,2,0,10,8,6,11,0,7,5,4] [13] [] t187285 = true := by
  decide +kernel
def t187284 : CertTree := (.advance 0 3 t201847)
theorem t187284_ok : checkTreeNode 12 85 14 [1,2,11,8,12,6,10,7,0,5,4] [] [] t187284 = true := by
  dsimp only [t187284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201847_ok]
  decide +kernel
def t187283 : CertTree := (.branch false t201844 [(6,t201845),(8,t201846)])
theorem t187283_ok : checkTreeNode 12 85 14 [1,2,10,8,11,6,0,7,0,5,4] [] [] t187283 = true := by
  dsimp only [t187283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201844_ok,t201845_ok,t201846_ok]
  decide +kernel
def t159622 : CertTree := (.conflictDup 4 6 8 10)
theorem t159622_ok : checkTreeNode 12 85 13 [1,2,0,11,7,10,6,8,12,5,4] [] [] t159622 = true := by
  decide +kernel
def t159621 : CertTree := (.conflictDup 1 3 6 8)
theorem t159621_ok : checkTreeNode 12 85 13 [1,2,12,11,7,10,6,8,0,5,4] [] [] t159621 = true := by
  decide +kernel
def t159620 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159620_ok : checkTreeNode 12 85 13 [1,2,0,11,7,10,6,8,0,5,4] [12] [] t159620 = true := by
  decide +kernel
def t159619 : CertTree := (.conflictDup 4 6 7 9)
theorem t159619_ok : checkTreeNode 12 85 13 [1,2,0,10,7,12,6,8,11,5,4] [] [] t159619 = true := by
  decide +kernel
def t159618 : CertTree := (.conflictDup 1 4 7 10)
theorem t159618_ok : checkTreeNode 12 85 13 [1,2,12,10,7,0,6,8,11,5,4] [] [] t159618 = true := by
  decide +kernel
def t159617 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159617_ok : checkTreeNode 12 85 13 [1,2,0,10,7,0,6,8,11,5,4] [12] [] t159617 = true := by
  decide +kernel
def t159616 : CertTree := (.conflictDup 4 7 8 11)
theorem t159616_ok : checkTreeNode 12 85 13 [1,2,0,11,7,8,6,10,12,5,4] [] [] t159616 = true := by
  decide +kernel
def t159615 : CertTree := (.conflictDup 1 3 5 7)
theorem t159615_ok : checkTreeNode 12 85 13 [1,2,12,11,7,8,6,10,0,5,4] [] [] t159615 = true := by
  decide +kernel
def t159614 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159614_ok : checkTreeNode 12 85 13 [1,2,0,11,7,8,6,10,0,5,4] [12] [] t159614 = true := by
  decide +kernel
def t159613 : CertTree := (.branch false t187302 [(2,t187303)])
theorem t159613_ok : checkTreeNode 12 85 13 [1,2,0,10,7,8,6,12,11,5,4] [] [] t159613 = true := by
  dsimp only [t159613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187302_ok,t187303_ok]
  decide +kernel
def t159612 : CertTree := (.conflictDup 1 3 5 7)
theorem t159612_ok : checkTreeNode 12 85 13 [1,2,12,10,7,8,6,0,11,5,4] [] [] t159612 = true := by
  decide +kernel
def t159611 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159611_ok : checkTreeNode 12 85 13 [1,2,0,10,7,8,6,0,11,5,4] [12] [] t159611 = true := by
  decide +kernel
def t159610 : CertTree := (.conflictDup 5 7 8 10)
theorem t159610_ok : checkTreeNode 12 85 13 [1,2,0,8,7,11,6,10,12,5,4] [] [] t159610 = true := by
  decide +kernel
def t159609 : CertTree := (.conflictDup 2 5 5 8)
theorem t159609_ok : checkTreeNode 12 85 13 [1,2,12,8,7,11,6,10,0,5,4] [] [] t159609 = true := by
  decide +kernel
def t159608 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159608_ok : checkTreeNode 12 85 13 [1,2,0,8,7,11,6,10,0,5,4] [12] [] t159608 = true := by
  decide +kernel
def t159607 : CertTree := (.conflictDup 1 4 8 11)
theorem t159607_ok : checkTreeNode 12 85 13 [1,2,11,8,7,0,6,10,12,5,4] [] [] t159607 = true := by
  decide +kernel
def t159606 : CertTree := (.conflictDup 1 5 5 8)
theorem t159606_ok : checkTreeNode 12 85 13 [1,2,11,8,7,12,6,10,0,5,4] [] [] t159606 = true := by
  decide +kernel
def t159605 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t159605_ok : checkTreeNode 12 85 13 [1,2,11,8,7,0,6,10,0,5,4] [12] [] t159605 = true := by
  decide +kernel
def t159604 : CertTree := (.conflictDup 3 5 6 8)
theorem t159604_ok : checkTreeNode 12 85 13 [1,2,0,7,11,10,6,12,8,5,4] [] [] t159604 = true := by
  decide +kernel
def t159603 : CertTree := (.conflictDup 1 4 4 6)
theorem t159603_ok : checkTreeNode 12 85 13 [1,2,12,7,11,10,6,0,8,5,4] [] [] t159603 = true := by
  decide +kernel
def t159602 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159602_ok : checkTreeNode 12 85 13 [1,2,0,7,11,10,6,0,8,5,4] [12] [] t159602 = true := by
  decide +kernel
def t159601 : CertTree := (.conflictDup 3 5 8 11)
theorem t159601_ok : checkTreeNode 12 85 13 [1,2,0,7,12,11,6,8,10,5,4] [] [] t159601 = true := by
  decide +kernel
def t159600 : CertTree := (.conflictDup 2 4 8 11)
theorem t159600_ok : checkTreeNode 12 85 13 [1,2,12,7,0,11,6,8,10,5,4] [] [] t159600 = true := by
  decide +kernel
def t159599 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159599_ok : checkTreeNode 12 85 13 [1,2,0,7,0,11,6,8,10,5,4] [12] [] t159599 = true := by
  decide +kernel
def t159598 : CertTree := (.conflictDup 4 6 8 11)
theorem t159598_ok : checkTreeNode 12 85 13 [1,2,0,7,11,10,6,8,12,5,4] [] [] t159598 = true := by
  decide +kernel
def t159597 : CertTree := (.conflictDup 1 3 6 8)
theorem t159597_ok : checkTreeNode 12 85 13 [1,2,12,7,11,10,6,8,0,5,4] [] [] t159597 = true := by
  decide +kernel
def t159596 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159596_ok : checkTreeNode 12 85 13 [1,2,0,7,11,10,6,8,0,5,4] [12] [] t159596 = true := by
  decide +kernel
def t159595 : CertTree := (.conflictDup 4 7 7 11)
theorem t159595_ok : checkTreeNode 12 85 13 [1,2,0,7,10,12,6,8,11,5,4] [] [] t159595 = true := by
  decide +kernel
def t159594 : CertTree := (.conflictDup 2 4 7 9)
theorem t159594_ok : checkTreeNode 12 85 13 [1,2,12,7,10,0,6,8,11,5,4] [] [] t159594 = true := by
  decide +kernel
def t159593 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159593_ok : checkTreeNode 12 85 13 [1,2,0,7,10,0,6,8,11,5,4] [12] [] t159593 = true := by
  decide +kernel
def t159592 : CertTree := (.conflictDup 3 5 8 11)
theorem t159592_ok : checkTreeNode 12 85 13 [1,2,0,7,12,8,6,11,10,5,4] [] [] t159592 = true := by
  decide +kernel
def t159591 : CertTree := (.conflictDup 2 4 8 11)
theorem t159591_ok : checkTreeNode 12 85 13 [1,2,12,7,0,8,6,11,10,5,4] [] [] t159591 = true := by
  decide +kernel
def t159590 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159590_ok : checkTreeNode 12 85 13 [1,2,0,7,0,8,6,11,10,5,4] [12] [] t159590 = true := by
  decide +kernel
def t159589 : CertTree := (.branch false t187300 [(2,t187301)])
theorem t159589_ok : checkTreeNode 12 85 13 [1,2,0,7,11,8,6,10,12,5,4] [] [] t159589 = true := by
  dsimp only [t159589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187300_ok,t187301_ok]
  decide +kernel
def t159588 : CertTree := (.conflictDup 1 3 5 7)
theorem t159588_ok : checkTreeNode 12 85 13 [1,2,12,7,11,8,6,10,0,5,4] [] [] t159588 = true := by
  decide +kernel
def t159587 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159587_ok : checkTreeNode 12 85 13 [1,2,0,7,11,8,6,10,0,5,4] [12] [] t159587 = true := by
  decide +kernel
def t159586 : CertTree := (.conflictDup 4 6 6 8)
theorem t159586_ok : checkTreeNode 12 85 13 [1,2,0,7,10,8,6,12,11,5,4] [] [] t159586 = true := by
  decide +kernel
def t159585 : CertTree := (.conflictDup 1 3 5 7)
theorem t159585_ok : checkTreeNode 12 85 13 [1,2,12,7,10,8,6,0,11,5,4] [] [] t159585 = true := by
  decide +kernel
def t159584 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159584_ok : checkTreeNode 12 85 13 [1,2,0,7,10,8,6,0,11,5,4] [12] [] t159584 = true := by
  decide +kernel
def t159583 : CertTree := (.conflictDup 5 7 8 10)
theorem t159583_ok : checkTreeNode 12 85 13 [1,2,0,7,8,11,6,10,12,5,4] [] [] t159583 = true := by
  decide +kernel
def t159582 : CertTree := (.conflictDup 2 5 5 8)
theorem t159582_ok : checkTreeNode 12 85 13 [1,2,12,7,8,11,6,10,0,5,4] [] [] t159582 = true := by
  decide +kernel
def t159581 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159581_ok : checkTreeNode 12 85 13 [1,2,0,7,8,11,6,10,0,5,4] [12] [] t159581 = true := by
  decide +kernel
def t159580 : CertTree := (.conflictDup 6 8 8 10)
theorem t159580_ok : checkTreeNode 12 85 13 [1,2,0,7,8,10,6,11,12,5,4] [] [] t159580 = true := by
  decide +kernel
def t159579 : CertTree := (.conflictDup 2 5 5 8)
theorem t159579_ok : checkTreeNode 12 85 13 [1,2,12,7,8,10,6,11,0,5,4] [] [] t159579 = true := by
  decide +kernel
def t159578 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159578_ok : checkTreeNode 12 85 13 [1,2,0,7,8,10,6,11,0,5,4] [12] [] t159578 = true := by
  decide +kernel
def t159577 : CertTree := (.branch false t187297 [(2,t187298),(6,t187299)])
theorem t159577_ok : checkTreeNode 12 85 13 [1,2,0,10,11,6,0,8,7,5,4] [] [] t159577 = true := by
  dsimp only [t159577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187297_ok,t187298_ok,t187299_ok]
  decide +kernel
def t159576 : CertTree := (.branch false t187294 [(2,t187295),(4,t187296)])
theorem t159576_ok : checkTreeNode 12 85 13 [1,2,0,10,0,6,8,11,7,5,4] [] [] t159576 = true := by
  dsimp only [t159576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187294_ok,t187295_ok,t187296_ok]
  decide +kernel
def t159575 : CertTree := (.branch false t187291 [(2,t187292),(7,t187293)])
theorem t159575_ok : checkTreeNode 12 85 13 [1,2,0,10,11,6,8,0,7,5,4] [] [] t159575 = true := by
  dsimp only [t159575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187291_ok,t187292_ok,t187293_ok]
  decide +kernel
def t159574 : CertTree := (.branch false t187288 [(2,t187289),(6,t187290)])
theorem t159574_ok : checkTreeNode 12 85 13 [1,2,0,11,8,6,0,10,7,5,4] [] [] t159574 = true := by
  dsimp only [t159574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187288_ok,t187289_ok,t187290_ok]
  decide +kernel
def t159573 : CertTree := (.branch false t187285 [(2,t187286),(7,t187287)])
theorem t159573_ok : checkTreeNode 12 85 13 [1,2,0,10,8,6,11,0,7,5,4] [] [] t159573 = true := by
  dsimp only [t159573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187285_ok,t187286_ok,t187287_ok]
  decide +kernel
def t159572 : CertTree := (.conflictDup 3 6 6 9)
theorem t159572_ok : checkTreeNode 12 85 13 [1,2,0,11,10,6,12,7,8,5,4] [] [] t159572 = true := by
  decide +kernel
def t159571 : CertTree := (.conflictDup 0 3 7 9)
theorem t159571_ok : checkTreeNode 12 85 13 [1,2,12,11,10,6,0,7,8,5,4] [] [] t159571 = true := by
  decide +kernel
def t159570 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t159570_ok : checkTreeNode 12 85 13 [1,2,0,11,10,6,0,7,8,5,4] [12] [] t159570 = true := by
  decide +kernel
def t159569 : CertTree := (.conflictDup 4 6 7 9)
theorem t159569_ok : checkTreeNode 12 85 13 [1,2,0,10,12,6,8,7,11,5,4] [] [] t159569 = true := by
  decide +kernel
def t159568 : CertTree := (.conflictDup 0 3 6 8)
theorem t159568_ok : checkTreeNode 12 85 13 [1,2,12,10,0,6,8,7,11,5,4] [] [] t159568 = true := by
  decide +kernel
def t159567 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159567_ok : checkTreeNode 12 85 13 [1,2,0,10,0,6,8,7,11,5,4] [12] [] t159567 = true := by
  decide +kernel
def t159566 : CertTree := (.conflictDup 6 8 8 10)
theorem t159566_ok : checkTreeNode 12 85 13 [1,2,0,11,8,6,10,7,12,5,4] [] [] t159566 = true := by
  decide +kernel
def t159565 : CertTree := (.conflictDup 2 4 5 8)
theorem t159565_ok : checkTreeNode 12 85 13 [1,2,12,11,8,6,10,7,0,5,4] [] [] t159565 = true := by
  decide +kernel
def t159564 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159564_ok : checkTreeNode 12 85 13 [1,2,0,11,8,6,10,7,0,5,4] [12] [] t159564 = true := by
  decide +kernel
def t159563 : CertTree := (.conflictDup 1 4 8 11)
theorem t159563_ok : checkTreeNode 12 85 13 [1,2,11,8,0,6,10,7,12,5,4] [] [] t159563 = true := by
  decide +kernel
def t159562 : CertTree := (.advance 1 3 t187284)
theorem t159562_ok : checkTreeNode 12 85 13 [1,2,11,8,12,6,10,7,0,5,4] [] [] t159562 = true := by
  dsimp only [t159562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187284_ok]
  decide +kernel
def t159561 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t159561_ok : checkTreeNode 12 85 13 [1,2,11,8,0,6,10,7,0,5,4] [12] [] t159561 = true := by
  decide +kernel
def t159560 : CertTree := (.conflictDup 1 4 8 11)
theorem t159560_ok : checkTreeNode 12 85 13 [1,2,11,8,10,6,0,7,12,5,4] [] [] t159560 = true := by
  decide +kernel
def t159559 : CertTree := (.conflictDup 2 4 6 8)
theorem t159559_ok : checkTreeNode 12 85 13 [1,2,11,8,10,6,12,7,0,5,4] [] [] t159559 = true := by
  decide +kernel
def t159558 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t159558_ok : checkTreeNode 12 85 13 [1,2,11,8,10,6,0,7,0,5,4] [12] [] t159558 = true := by
  decide +kernel
def t159557 : CertTree := (.advance 0 3 t187283)
theorem t159557_ok : checkTreeNode 12 85 13 [1,2,10,8,11,6,0,7,0,5,4] [] [] t159557 = true := by
  dsimp only [t159557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187283_ok]
  decide +kernel
def t120906 : CertTree := (.conflictDup 5 7 8 11)
theorem t120906_ok : checkTreeNode 12 85 12 [1,2,0,0,7,11,6,10,8,5,4] [] [] t120906 = true := by
  decide +kernel
def t120905 : CertTree := (.conflictDup 3 5 7 9)
theorem t120905_ok : checkTreeNode 12 85 12 [1,2,0,11,7,0,6,10,8,5,4] [] [] t120905 = true := by
  decide +kernel
def t120904 : CertTree := (.conflictDup 1 3 8 10)
theorem t120904_ok : checkTreeNode 12 85 12 [1,2,11,0,7,0,6,10,8,5,4] [] [] t120904 = true := by
  decide +kernel
def t120903 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t120903_ok : checkTreeNode 12 85 12 [1,2,0,0,7,0,6,10,8,5,4] [11] [] t120903 = true := by
  decide +kernel
def t120902 : CertTree := (.conflictDup 4 6 7 9)
theorem t120902_ok : checkTreeNode 12 85 12 [1,2,0,0,7,11,6,8,10,5,4] [] [] t120902 = true := by
  decide +kernel
def t120901 : CertTree := (.conflictDup 3 5 7 9)
theorem t120901_ok : checkTreeNode 12 85 12 [1,2,0,11,7,0,6,8,10,5,4] [] [] t120901 = true := by
  decide +kernel
def t120900 : CertTree := (.conflictDup 0 3 6 8)
theorem t120900_ok : checkTreeNode 12 85 12 [1,2,11,0,7,0,6,8,10,5,4] [] [] t120900 = true := by
  decide +kernel
def t120899 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t120899_ok : checkTreeNode 12 85 12 [1,2,0,0,7,0,6,8,10,5,4] [11] [] t120899 = true := by
  decide +kernel
def t120898 : CertTree := (.conflictDup 5 7 8 10)
theorem t120898_ok : checkTreeNode 12 85 12 [1,2,0,0,7,10,6,8,11,5,4] [] [] t120898 = true := by
  decide +kernel
def t120897 : CertTree := (.branch false t159620 [(2,t159621),(8,t159622)])
theorem t120897_ok : checkTreeNode 12 85 12 [1,2,0,11,7,10,6,8,0,5,4] [] [] t120897 = true := by
  dsimp only [t120897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159620_ok,t159621_ok,t159622_ok]
  decide +kernel
def t120896 : CertTree := (.conflictDup 0 3 6 8)
theorem t120896_ok : checkTreeNode 12 85 12 [1,2,11,0,7,10,6,8,0,5,4] [] [] t120896 = true := by
  decide +kernel
def t120895 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120895_ok : checkTreeNode 12 85 12 [1,2,0,0,7,10,6,8,0,5,4] [11] [] t120895 = true := by
  decide +kernel
def t120894 : CertTree := (.branch false t159617 [(2,t159618),(5,t159619)])
theorem t120894_ok : checkTreeNode 12 85 12 [1,2,0,10,7,0,6,8,11,5,4] [] [] t120894 = true := by
  dsimp only [t120894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159617_ok,t159618_ok,t159619_ok]
  decide +kernel
def t120893 : CertTree := (.conflictDup 3 5 5 7)
theorem t120893_ok : checkTreeNode 12 85 12 [1,2,0,10,7,11,6,8,0,5,4] [] [] t120893 = true := by
  decide +kernel
def t120892 : CertTree := (.conflictDup 0 3 6 8)
theorem t120892_ok : checkTreeNode 12 85 12 [1,2,11,10,7,0,6,8,0,5,4] [] [] t120892 = true := by
  decide +kernel
def t120891 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120891_ok : checkTreeNode 12 85 12 [1,2,0,10,7,0,6,8,0,5,4] [11] [] t120891 = true := by
  decide +kernel
def t120890 : CertTree := (.conflictDup 6 8 8 10)
theorem t120890_ok : checkTreeNode 12 85 12 [1,2,0,0,7,8,6,10,11,5,4] [] [] t120890 = true := by
  decide +kernel
def t120889 : CertTree := (.branch false t159614 [(2,t159615),(8,t159616)])
theorem t120889_ok : checkTreeNode 12 85 12 [1,2,0,11,7,8,6,10,0,5,4] [] [] t120889 = true := by
  dsimp only [t120889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159614_ok,t159615_ok,t159616_ok]
  decide +kernel
def t120888 : CertTree := (.conflictDup 0 3 5 7)
theorem t120888_ok : checkTreeNode 12 85 12 [1,2,11,0,7,8,6,10,0,5,4] [] [] t120888 = true := by
  decide +kernel
def t120887 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120887_ok : checkTreeNode 12 85 12 [1,2,0,0,7,8,6,10,0,5,4] [11] [] t120887 = true := by
  decide +kernel
def t120886 : CertTree := (.branch false t159611 [(2,t159612),(7,t159613)])
theorem t120886_ok : checkTreeNode 12 85 12 [1,2,0,10,7,8,6,0,11,5,4] [] [] t120886 = true := by
  dsimp only [t120886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159611_ok,t159612_ok,t159613_ok]
  decide +kernel
def t120885 : CertTree := (.conflictDup 3 5 6 8)
theorem t120885_ok : checkTreeNode 12 85 12 [1,2,0,10,7,8,6,11,0,5,4] [] [] t120885 = true := by
  decide +kernel
def t120884 : CertTree := (.conflictDup 0 3 5 7)
theorem t120884_ok : checkTreeNode 12 85 12 [1,2,11,10,7,8,6,0,0,5,4] [] [] t120884 = true := by
  decide +kernel
def t120883 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120883_ok : checkTreeNode 12 85 12 [1,2,0,10,7,8,6,0,0,5,4] [11] [] t120883 = true := by
  decide +kernel
def t120882 : CertTree := (.conflictDup 6 8 8 10)
theorem t120882_ok : checkTreeNode 12 85 12 [1,2,0,8,7,0,6,10,11,5,4] [] [] t120882 = true := by
  decide +kernel
def t120881 : CertTree := (.branch false t159608 [(2,t159609),(8,t159610)])
theorem t120881_ok : checkTreeNode 12 85 12 [1,2,0,8,7,11,6,10,0,5,4] [] [] t120881 = true := by
  dsimp only [t120881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159608_ok,t159609_ok,t159610_ok]
  decide +kernel
def t120880 : CertTree := (.branch false t159605 [(5,t159606),(8,t159607)])
theorem t120880_ok : checkTreeNode 12 85 12 [1,2,11,8,7,0,6,10,0,5,4] [] [] t120880 = true := by
  dsimp only [t120880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159605_ok,t159606_ok,t159607_ok]
  decide +kernel
def t120879 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120879_ok : checkTreeNode 12 85 12 [1,2,0,8,7,0,6,10,0,5,4] [11] [] t120879 = true := by
  decide +kernel
def t120878 : CertTree := (.conflictDup 5 7 8 10)
theorem t120878_ok : checkTreeNode 12 85 12 [1,2,0,8,7,10,6,0,11,5,4] [] [] t120878 = true := by
  decide +kernel
def t120877 : CertTree := (.conflictDup 4 6 6 8)
theorem t120877_ok : checkTreeNode 12 85 12 [1,2,0,8,7,10,6,11,0,5,4] [] [] t120877 = true := by
  decide +kernel
def t120876 : CertTree := (.dual 10000 [(3333,p 0xba2420e),(3334,p 0x4210)] [])
theorem t120876_ok : checkTreeNode 12 85 12 [1,2,11,8,7,10,6,0,0,5,4] [] [] t120876 = true := by
  decide +kernel
def t120875 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120875_ok : checkTreeNode 12 85 12 [1,2,0,8,7,10,6,0,0,5,4] [11] [] t120875 = true := by
  decide +kernel
def t120874 : CertTree := (.conflictDup 5 7 8 11)
theorem t120874_ok : checkTreeNode 12 85 12 [1,2,0,7,0,11,6,10,8,5,4] [] [] t120874 = true := by
  decide +kernel
def t120873 : CertTree := (.conflictDup 3 5 7 9)
theorem t120873_ok : checkTreeNode 12 85 12 [1,2,0,7,11,0,6,10,8,5,4] [] [] t120873 = true := by
  decide +kernel
def t120872 : CertTree := (.conflictDup 1 3 8 10)
theorem t120872_ok : checkTreeNode 12 85 12 [1,2,11,7,0,0,6,10,8,5,4] [] [] t120872 = true := by
  decide +kernel
def t120871 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t120871_ok : checkTreeNode 12 85 12 [1,2,0,7,0,0,6,10,8,5,4] [11] [] t120871 = true := by
  decide +kernel
def t120870 : CertTree := (.conflictDup 6 8 8 11)
theorem t120870_ok : checkTreeNode 12 85 12 [1,2,0,7,0,10,6,11,8,5,4] [] [] t120870 = true := by
  decide +kernel
def t120869 : CertTree := (.branch false t159602 [(2,t159603),(7,t159604)])
theorem t120869_ok : checkTreeNode 12 85 12 [1,2,0,7,11,10,6,0,8,5,4] [] [] t120869 = true := by
  dsimp only [t120869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159602_ok,t159603_ok,t159604_ok]
  decide +kernel
def t120868 : CertTree := (.conflictDup 1 3 8 10)
theorem t120868_ok : checkTreeNode 12 85 12 [1,2,11,7,0,10,6,0,8,5,4] [] [] t120868 = true := by
  decide +kernel
def t120867 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t120867_ok : checkTreeNode 12 85 12 [1,2,0,7,0,10,6,0,8,5,4] [11] [] t120867 = true := by
  decide +kernel
def t120866 : CertTree := (.branch false t159599 [(2,t159600),(4,t159601)])
theorem t120866_ok : checkTreeNode 12 85 12 [1,2,0,7,0,11,6,8,10,5,4] [] [] t120866 = true := by
  dsimp only [t120866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159599_ok,t159600_ok,t159601_ok]
  decide +kernel
def t120865 : CertTree := (.conflictDup 3 5 7 9)
theorem t120865_ok : checkTreeNode 12 85 12 [1,2,0,7,11,0,6,8,10,5,4] [] [] t120865 = true := by
  decide +kernel
def t120864 : CertTree := (.conflictDup 2 4 7 9)
theorem t120864_ok : checkTreeNode 12 85 12 [1,2,11,7,0,0,6,8,10,5,4] [] [] t120864 = true := by
  decide +kernel
def t120863 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t120863_ok : checkTreeNode 12 85 12 [1,2,0,7,0,0,6,8,10,5,4] [11] [] t120863 = true := by
  decide +kernel
def t120862 : CertTree := (.conflictDup 5 7 8 10)
theorem t120862_ok : checkTreeNode 12 85 12 [1,2,0,7,0,10,6,8,11,5,4] [] [] t120862 = true := by
  decide +kernel
def t120861 : CertTree := (.branch false t159596 [(2,t159597),(8,t159598)])
theorem t120861_ok : checkTreeNode 12 85 12 [1,2,0,7,11,10,6,8,0,5,4] [] [] t120861 = true := by
  dsimp only [t120861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159596_ok,t159597_ok,t159598_ok]
  decide +kernel
def t120860 : CertTree := (.conflictDup 0 3 6 8)
theorem t120860_ok : checkTreeNode 12 85 12 [1,2,11,7,0,10,6,8,0,5,4] [] [] t120860 = true := by
  decide +kernel
def t120859 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120859_ok : checkTreeNode 12 85 12 [1,2,0,7,0,10,6,8,0,5,4] [11] [] t120859 = true := by
  decide +kernel
def t120858 : CertTree := (.branch false t159593 [(2,t159594),(5,t159595)])
theorem t120858_ok : checkTreeNode 12 85 12 [1,2,0,7,10,0,6,8,11,5,4] [] [] t120858 = true := by
  dsimp only [t120858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159593_ok,t159594_ok,t159595_ok]
  decide +kernel
def t120857 : CertTree := (.conflictDup 3 5 5 7)
theorem t120857_ok : checkTreeNode 12 85 12 [1,2,0,7,10,11,6,8,0,5,4] [] [] t120857 = true := by
  decide +kernel
def t120856 : CertTree := (.conflictDup 0 3 6 8)
theorem t120856_ok : checkTreeNode 12 85 12 [1,2,11,7,10,0,6,8,0,5,4] [] [] t120856 = true := by
  decide +kernel
def t120855 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120855_ok : checkTreeNode 12 85 12 [1,2,0,7,10,0,6,8,0,5,4] [11] [] t120855 = true := by
  decide +kernel
def t120854 : CertTree := (.branch false t159590 [(2,t159591),(4,t159592)])
theorem t120854_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,6,11,10,5,4] [] [] t120854 = true := by
  dsimp only [t120854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159590_ok,t159591_ok,t159592_ok]
  decide +kernel
def t120853 : CertTree := (.conflictDup 4 6 8 11)
theorem t120853_ok : checkTreeNode 12 85 12 [1,2,0,7,11,8,6,0,10,5,4] [] [] t120853 = true := by
  decide +kernel
def t120852 : CertTree := (.conflictDup 0 3 5 7)
theorem t120852_ok : checkTreeNode 12 85 12 [1,2,11,7,0,8,6,0,10,5,4] [] [] t120852 = true := by
  decide +kernel
def t120851 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t120851_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,6,0,10,5,4] [11] [] t120851 = true := by
  decide +kernel
def t120850 : CertTree := (.conflictDup 6 8 8 10)
theorem t120850_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,6,10,11,5,4] [] [] t120850 = true := by
  decide +kernel
def t120849 : CertTree := (.branch false t159587 [(2,t159588),(8,t159589)])
theorem t120849_ok : checkTreeNode 12 85 12 [1,2,0,7,11,8,6,10,0,5,4] [] [] t120849 = true := by
  dsimp only [t120849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159587_ok,t159588_ok,t159589_ok]
  decide +kernel
def t120848 : CertTree := (.conflictDup 0 3 5 7)
theorem t120848_ok : checkTreeNode 12 85 12 [1,2,11,7,0,8,6,10,0,5,4] [] [] t120848 = true := by
  decide +kernel
def t120847 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120847_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,6,10,0,5,4] [11] [] t120847 = true := by
  decide +kernel
def t120846 : CertTree := (.branch false t159584 [(2,t159585),(7,t159586)])
theorem t120846_ok : checkTreeNode 12 85 12 [1,2,0,7,10,8,6,0,11,5,4] [] [] t120846 = true := by
  dsimp only [t120846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159584_ok,t159585_ok,t159586_ok]
  decide +kernel
def t120845 : CertTree := (.conflictDup 3 5 6 8)
theorem t120845_ok : checkTreeNode 12 85 12 [1,2,0,7,10,8,6,11,0,5,4] [] [] t120845 = true := by
  decide +kernel
def t120844 : CertTree := (.conflictDup 0 3 5 7)
theorem t120844_ok : checkTreeNode 12 85 12 [1,2,11,7,10,8,6,0,0,5,4] [] [] t120844 = true := by
  decide +kernel
def t120843 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120843_ok : checkTreeNode 12 85 12 [1,2,0,7,10,8,6,0,0,5,4] [11] [] t120843 = true := by
  decide +kernel
def t120842 : CertTree := (.conflictDup 6 8 8 10)
theorem t120842_ok : checkTreeNode 12 85 12 [1,2,0,7,8,0,6,10,11,5,4] [] [] t120842 = true := by
  decide +kernel
def t120841 : CertTree := (.branch false t159581 [(2,t159582),(8,t159583)])
theorem t120841_ok : checkTreeNode 12 85 12 [1,2,0,7,8,11,6,10,0,5,4] [] [] t120841 = true := by
  dsimp only [t120841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159581_ok,t159582_ok,t159583_ok]
  decide +kernel
def t120840 : CertTree := (.dual 6 [(1,p 0x5ca4a04a4e4473143188)] [])
theorem t120840_ok : checkTreeNode 12 85 12 [1,2,11,7,8,0,6,10,0,5,4] [] [] t120840 = true := by
  decide +kernel
def t120839 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120839_ok : checkTreeNode 12 85 12 [1,2,0,7,8,0,6,10,0,5,4] [11] [] t120839 = true := by
  decide +kernel
def t120838 : CertTree := (.conflictDup 5 7 8 10)
theorem t120838_ok : checkTreeNode 12 85 12 [1,2,0,7,8,10,6,0,11,5,4] [] [] t120838 = true := by
  decide +kernel
def t120837 : CertTree := (.branch false t159578 [(2,t159579),(8,t159580)])
theorem t120837_ok : checkTreeNode 12 85 12 [1,2,0,7,8,10,6,11,0,5,4] [] [] t120837 = true := by
  dsimp only [t120837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159578_ok,t159579_ok,t159580_ok]
  decide +kernel
def t120836 : CertTree := (.conflictDup 2 4 4 6)
theorem t120836_ok : checkTreeNode 12 85 12 [1,2,11,7,8,10,6,0,0,5,4] [] [] t120836 = true := by
  decide +kernel
def t120835 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120835_ok : checkTreeNode 12 85 12 [1,2,0,7,8,10,6,0,0,5,4] [11] [] t120835 = true := by
  decide +kernel
def t120834 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t120834_ok : checkTreeNode 12 85 12 [1,2,0,10,0,6,11,8,7,5,4] [] [] t120834 = true := by
  decide +kernel
def t120833 : CertTree := (.advance 8 10 t159577)
theorem t120833_ok : checkTreeNode 12 85 12 [1,2,0,10,11,6,0,8,7,5,4] [] [] t120833 = true := by
  dsimp only [t120833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159577_ok]
  decide +kernel
def t120832 : CertTree := (.conflictDup 0 4 7 11)
theorem t120832_ok : checkTreeNode 12 85 12 [1,2,11,10,0,6,0,8,7,5,4] [] [] t120832 = true := by
  decide +kernel
def t120831 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t120831_ok : checkTreeNode 12 85 12 [1,2,0,10,0,6,0,8,7,5,4] [11] [] t120831 = true := by
  decide +kernel
def t120830 : CertTree := (.advance 8 10 t159576)
theorem t120830_ok : checkTreeNode 12 85 12 [1,2,0,10,0,6,8,11,7,5,4] [] [] t120830 = true := by
  dsimp only [t120830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159576_ok]
  decide +kernel
def t120829 : CertTree := (.advance 8 10 t159575)
theorem t120829_ok : checkTreeNode 12 85 12 [1,2,0,10,11,6,8,0,7,5,4] [] [] t120829 = true := by
  dsimp only [t120829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159575_ok]
  decide +kernel
def t120828 : CertTree := (.conflictDup 0 3 5 7)
theorem t120828_ok : checkTreeNode 12 85 12 [1,2,11,10,0,6,8,0,7,5,4] [] [] t120828 = true := by
  decide +kernel
def t120827 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t120827_ok : checkTreeNode 12 85 12 [1,2,0,10,0,6,8,0,7,5,4] [11] [] t120827 = true := by
  decide +kernel
def t120826 : CertTree := (.conflictDup 5 7 7 9)
theorem t120826_ok : checkTreeNode 12 85 12 [1,2,0,0,8,6,11,10,7,5,4] [] [] t120826 = true := by
  decide +kernel
def t120825 : CertTree := (.advance 8 10 t159574)
theorem t120825_ok : checkTreeNode 12 85 12 [1,2,0,11,8,6,0,10,7,5,4] [] [] t120825 = true := by
  dsimp only [t120825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159574_ok]
  decide +kernel
def t120824 : CertTree := (.conflictDup 0 3 4 6)
theorem t120824_ok : checkTreeNode 12 85 12 [1,2,11,0,8,6,0,10,7,5,4] [] [] t120824 = true := by
  decide +kernel
def t120823 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t120823_ok : checkTreeNode 12 85 12 [1,2,0,0,8,6,0,10,7,5,4] [11] [] t120823 = true := by
  decide +kernel
def t120822 : CertTree := (.conflictDup 3 5 7 9)
theorem t120822_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,0,11,7,5,4] [] [] t120822 = true := by
  decide +kernel
def t120821 : CertTree := (.advance 8 10 t159573)
theorem t120821_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,11,0,7,5,4] [] [] t120821 = true := by
  dsimp only [t120821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159573_ok]
  decide +kernel
def t120820 : CertTree := (.conflictDup 0 3 4 6)
theorem t120820_ok : checkTreeNode 12 85 12 [1,2,11,10,8,6,0,0,7,5,4] [] [] t120820 = true := by
  decide +kernel
def t120819 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t120819_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,0,0,7,5,4] [11] [] t120819 = true := by
  decide +kernel
def t120818 : CertTree := (.conflictDup 5 7 7 9)
theorem t120818_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,11,10,7,5,4] [] [] t120818 = true := by
  decide +kernel
def t120817 : CertTree := (.conflictDup 4 6 7 9)
theorem t120817_ok : checkTreeNode 12 85 12 [1,2,0,8,11,6,0,10,7,5,4] [] [] t120817 = true := by
  decide +kernel
def t120816 : CertTree := (.conflictDup 0 4 7 10)
theorem t120816_ok : checkTreeNode 12 85 12 [1,2,11,8,0,6,0,10,7,5,4] [] [] t120816 = true := by
  decide +kernel
def t120815 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t120815_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,0,10,7,5,4] [11] [] t120815 = true := by
  decide +kernel
def t120814 : CertTree := (.conflictDup 5 7 8 11)
theorem t120814_ok : checkTreeNode 12 85 12 [1,2,0,0,10,6,11,7,8,5,4] [] [] t120814 = true := by
  decide +kernel
def t120813 : CertTree := (.branch false t159570 [(2,t159571),(6,t159572)])
theorem t120813_ok : checkTreeNode 12 85 12 [1,2,0,11,10,6,0,7,8,5,4] [] [] t120813 = true := by
  dsimp only [t120813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159570_ok,t159571_ok,t159572_ok]
  decide +kernel
def t120812 : CertTree := (.conflictDup 1 3 8 10)
theorem t120812_ok : checkTreeNode 12 85 12 [1,2,11,0,10,6,0,7,8,5,4] [] [] t120812 = true := by
  decide +kernel
def t120811 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t120811_ok : checkTreeNode 12 85 12 [1,2,0,0,10,6,0,7,8,5,4] [11] [] t120811 = true := by
  decide +kernel
def t120810 : CertTree := (.conflictDup 5 7 8 11)
theorem t120810_ok : checkTreeNode 12 85 12 [1,2,0,10,0,6,11,7,8,5,4] [] [] t120810 = true := by
  decide +kernel
def t120809 : CertTree := (.conflictDup 4 6 8 11)
theorem t120809_ok : checkTreeNode 12 85 12 [1,2,0,10,11,6,0,7,8,5,4] [] [] t120809 = true := by
  decide +kernel
def t120808 : CertTree := (.conflictDup 1 3 8 10)
theorem t120808_ok : checkTreeNode 12 85 12 [1,2,11,10,0,6,0,7,8,5,4] [] [] t120808 = true := by
  decide +kernel
def t120807 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t120807_ok : checkTreeNode 12 85 12 [1,2,0,10,0,6,0,7,8,5,4] [11] [] t120807 = true := by
  decide +kernel
def t120806 : CertTree := (.conflictDup 4 6 8 10)
theorem t120806_ok : checkTreeNode 12 85 12 [1,2,0,0,10,6,8,7,11,5,4] [] [] t120806 = true := by
  decide +kernel
def t120805 : CertTree := (.conflictDup 3 5 5 8)
theorem t120805_ok : checkTreeNode 12 85 12 [1,2,0,11,10,6,8,7,0,5,4] [] [] t120805 = true := by
  decide +kernel
def t120804 : CertTree := (.conflictDup 0 3 5 7)
theorem t120804_ok : checkTreeNode 12 85 12 [1,2,11,0,10,6,8,7,0,5,4] [] [] t120804 = true := by
  decide +kernel
def t120803 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120803_ok : checkTreeNode 12 85 12 [1,2,0,0,10,6,8,7,0,5,4] [11] [] t120803 = true := by
  decide +kernel
def t120802 : CertTree := (.branch false t159567 [(2,t159568),(4,t159569)])
theorem t120802_ok : checkTreeNode 12 85 12 [1,2,0,10,0,6,8,7,11,5,4] [] [] t120802 = true := by
  dsimp only [t120802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159567_ok,t159568_ok,t159569_ok]
  decide +kernel
def t120801 : CertTree := (.conflictDup 3 5 5 8)
theorem t120801_ok : checkTreeNode 12 85 12 [1,2,0,10,11,6,8,7,0,5,4] [] [] t120801 = true := by
  decide +kernel
def t120800 : CertTree := (.conflictDup 2 4 5 8)
theorem t120800_ok : checkTreeNode 12 85 12 [1,2,11,10,0,6,8,7,0,5,4] [] [] t120800 = true := by
  decide +kernel
def t120799 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120799_ok : checkTreeNode 12 85 12 [1,2,0,10,0,6,8,7,0,5,4] [11] [] t120799 = true := by
  decide +kernel
def t120798 : CertTree := (.conflictDup 5 7 7 9)
theorem t120798_ok : checkTreeNode 12 85 12 [1,2,0,0,8,6,11,7,10,5,4] [] [] t120798 = true := by
  decide +kernel
def t120797 : CertTree := (.conflictDup 3 5 8 11)
theorem t120797_ok : checkTreeNode 12 85 12 [1,2,0,11,8,6,0,7,10,5,4] [] [] t120797 = true := by
  decide +kernel
def t120796 : CertTree := (.conflictDup 0 3 4 6)
theorem t120796_ok : checkTreeNode 12 85 12 [1,2,11,0,8,6,0,7,10,5,4] [] [] t120796 = true := by
  decide +kernel
def t120795 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t120795_ok : checkTreeNode 12 85 12 [1,2,0,0,8,6,0,7,10,5,4] [11] [] t120795 = true := by
  decide +kernel
def t120794 : CertTree := (.conflictDup 5 7 8 10)
theorem t120794_ok : checkTreeNode 12 85 12 [1,2,0,0,8,6,10,7,11,5,4] [] [] t120794 = true := by
  decide +kernel
def t120793 : CertTree := (.branch false t159564 [(2,t159565),(8,t159566)])
theorem t120793_ok : checkTreeNode 12 85 12 [1,2,0,11,8,6,10,7,0,5,4] [] [] t120793 = true := by
  dsimp only [t120793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159564_ok,t159565_ok,t159566_ok]
  decide +kernel
def t120792 : CertTree := (.conflictDup 0 3 4 6)
theorem t120792_ok : checkTreeNode 12 85 12 [1,2,11,0,8,6,10,7,0,5,4] [] [] t120792 = true := by
  decide +kernel
def t120791 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120791_ok : checkTreeNode 12 85 12 [1,2,0,0,8,6,10,7,0,5,4] [11] [] t120791 = true := by
  decide +kernel
def t120790 : CertTree := (.conflictDup 3 5 7 9)
theorem t120790_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,0,7,11,5,4] [] [] t120790 = true := by
  decide +kernel
def t120789 : CertTree := (.conflictDup 3 5 6 8)
theorem t120789_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,11,7,0,5,4] [] [] t120789 = true := by
  decide +kernel
def t120788 : CertTree := (.conflictDup 0 3 4 6)
theorem t120788_ok : checkTreeNode 12 85 12 [1,2,11,10,8,6,0,7,0,5,4] [] [] t120788 = true := by
  decide +kernel
def t120787 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120787_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,0,7,0,5,4] [11] [] t120787 = true := by
  decide +kernel
def t120786 : CertTree := (.conflictDup 5 7 7 9)
theorem t120786_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,11,7,10,5,4] [] [] t120786 = true := by
  decide +kernel
def t120785 : CertTree := (.conflictDup 3 5 8 11)
theorem t120785_ok : checkTreeNode 12 85 12 [1,2,0,8,11,6,0,7,10,5,4] [] [] t120785 = true := by
  decide +kernel
def t120784 : CertTree := (.conflictDup 2 4 8 11)
theorem t120784_ok : checkTreeNode 12 85 12 [1,2,11,8,0,6,0,7,10,5,4] [] [] t120784 = true := by
  decide +kernel
def t120783 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t120783_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,0,7,10,5,4] [11] [] t120783 = true := by
  decide +kernel
def t120782 : CertTree := (.conflictDup 5 7 8 10)
theorem t120782_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,10,7,11,5,4] [] [] t120782 = true := by
  decide +kernel
def t120781 : CertTree := (.conflictDup 4 6 6 8)
theorem t120781_ok : checkTreeNode 12 85 12 [1,2,0,8,11,6,10,7,0,5,4] [] [] t120781 = true := by
  decide +kernel
def t120780 : CertTree := (.branch false t159561 [(4,t159562),(8,t159563)])
theorem t120780_ok : checkTreeNode 12 85 12 [1,2,11,8,0,6,10,7,0,5,4] [] [] t120780 = true := by
  dsimp only [t120780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159561_ok,t159562_ok,t159563_ok]
  decide +kernel
def t120779 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120779_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,10,7,0,5,4] [11] [] t120779 = true := by
  decide +kernel
def t120778 : CertTree := (.conflictDup 4 6 8 10)
theorem t120778_ok : checkTreeNode 12 85 12 [1,2,0,8,10,6,0,7,11,5,4] [] [] t120778 = true := by
  decide +kernel
def t120777 : CertTree := (.conflictDup 3 5 6 8)
theorem t120777_ok : checkTreeNode 12 85 12 [1,2,0,8,10,6,11,7,0,5,4] [] [] t120777 = true := by
  decide +kernel
def t120776 : CertTree := (.branch false t159558 [(6,t159559),(8,t159560)])
theorem t120776_ok : checkTreeNode 12 85 12 [1,2,11,8,10,6,0,7,0,5,4] [] [] t120776 = true := by
  dsimp only [t120776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159558_ok,t159559_ok,t159560_ok]
  decide +kernel
def t120775 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120775_ok : checkTreeNode 12 85 12 [1,2,0,8,10,6,0,7,0,5,4] [11] [] t120775 = true := by
  decide +kernel
def t120774 : CertTree := (.conflictDup 1 4 8 11)
theorem t120774_ok : checkTreeNode 12 85 12 [1,2,10,8,0,6,0,7,11,5,4] [] [] t120774 = true := by
  decide +kernel
def t120773 : CertTree := (.conflictDup 2 4 6 8)
theorem t120773_ok : checkTreeNode 12 85 12 [1,2,10,8,0,6,11,7,0,5,4] [] [] t120773 = true := by
  decide +kernel
def t120772 : CertTree := (.advance 1 3 t159557)
theorem t120772_ok : checkTreeNode 12 85 12 [1,2,10,8,11,6,0,7,0,5,4] [] [] t120772 = true := by
  dsimp only [t120772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159557_ok]
  decide +kernel
def t120771 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t120771_ok : checkTreeNode 12 85 12 [1,2,10,8,0,6,0,7,0,5,4] [11] [] t120771 = true := by
  decide +kernel
def t83665 : CertTree := (.branch false t120903 [(2,t120904),(3,t120905),(5,t120906)])
theorem t83665_ok : checkTreeNode 12 85 11 [1,2,0,0,7,0,6,10,8,5,4] [] [] t83665 = true := by
  dsimp only [t83665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120903_ok,t120904_ok,t120905_ok,t120906_ok]
  decide +kernel
def t83664 : CertTree := (.conflictDup 4 6 8 11)
theorem t83664_ok : checkTreeNode 12 85 11 [1,2,0,0,7,10,6,0,8,5,4] [] [] t83664 = true := by
  decide +kernel
def t83663 : CertTree := (.conflictDup 3 5 8 11)
theorem t83663_ok : checkTreeNode 12 85 11 [1,2,0,10,7,0,6,0,8,5,4] [] [] t83663 = true := by
  decide +kernel
def t83662 : CertTree := (.conflictDup 0 3 8 10)
theorem t83662_ok : checkTreeNode 12 85 11 [1,2,10,0,7,0,6,0,8,5,4] [] [] t83662 = true := by
  decide +kernel
def t83661 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t83661_ok : checkTreeNode 12 85 11 [1,2,0,0,7,0,6,0,8,5,4] [10] [] t83661 = true := by
  decide +kernel
def t83660 : CertTree := (.branch false t120899 [(2,t120900),(3,t120901),(5,t120902)])
theorem t83660_ok : checkTreeNode 12 85 11 [1,2,0,0,7,0,6,8,10,5,4] [] [] t83660 = true := by
  dsimp only [t83660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120899_ok,t120900_ok,t120901_ok,t120902_ok]
  decide +kernel
def t83659 : CertTree := (.branch false t120895 [(2,t120896),(3,t120897),(8,t120898)])
theorem t83659_ok : checkTreeNode 12 85 11 [1,2,0,0,7,10,6,8,0,5,4] [] [] t83659 = true := by
  dsimp only [t83659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120895_ok,t120896_ok,t120897_ok,t120898_ok]
  decide +kernel
def t83658 : CertTree := (.branch false t120891 [(2,t120892),(5,t120893),(8,t120894)])
theorem t83658_ok : checkTreeNode 12 85 11 [1,2,0,10,7,0,6,8,0,5,4] [] [] t83658 = true := by
  dsimp only [t83658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120891_ok,t120892_ok,t120893_ok,t120894_ok]
  decide +kernel
def t83657 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t83657_ok : checkTreeNode 12 85 11 [1,2,10,0,7,0,6,8,0,5,4] [] [] t83657 = true := by
  decide +kernel
def t83656 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t83656_ok : checkTreeNode 12 85 11 [1,2,0,0,7,0,6,8,0,5,4] [10] [] t83656 = true := by
  decide +kernel
def t83655 : CertTree := (.conflictDup 4 6 8 10)
theorem t83655_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,6,0,10,5,4] [] [] t83655 = true := by
  decide +kernel
def t83654 : CertTree := (.branch false t120887 [(2,t120888),(3,t120889),(8,t120890)])
theorem t83654_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,6,10,0,5,4] [] [] t83654 = true := by
  dsimp only [t83654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120887_ok,t120888_ok,t120889_ok,t120890_ok]
  decide +kernel
def t83653 : CertTree := (.branch false t120883 [(2,t120884),(7,t120885),(8,t120886)])
theorem t83653_ok : checkTreeNode 12 85 11 [1,2,0,10,7,8,6,0,0,5,4] [] [] t83653 = true := by
  dsimp only [t83653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120883_ok,t120884_ok,t120885_ok,t120886_ok]
  decide +kernel
def t83652 : CertTree := (.dual 10000 [(3333,p 0x5484202108),(3334,p 0x4c84202108),(3333,p 0x84202108)] [])
theorem t83652_ok : checkTreeNode 12 85 11 [1,2,10,0,7,8,6,0,0,5,4] [] [] t83652 = true := by
  decide +kernel
def t83651 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t83651_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,6,0,0,5,4] [10] [] t83651 = true := by
  decide +kernel
def t83650 : CertTree := (.conflictDup 3 5 8 10)
theorem t83650_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,6,0,10,5,4] [] [] t83650 = true := by
  decide +kernel
def t83649 : CertTree := (.branch false t120879 [(2,t120880),(5,t120881),(8,t120882)])
theorem t83649_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,6,10,0,5,4] [] [] t83649 = true := by
  dsimp only [t83649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120879_ok,t120880_ok,t120881_ok,t120882_ok]
  decide +kernel
def t83648 : CertTree := (.branch false t120875 [(2,t120876),(7,t120877),(8,t120878)])
theorem t83648_ok : checkTreeNode 12 85 11 [1,2,0,8,7,10,6,0,0,5,4] [] [] t83648 = true := by
  dsimp only [t83648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120875_ok,t120876_ok,t120877_ok,t120878_ok]
  decide +kernel
def t83647 : CertTree := (.dual 3 [(1,p 0x5d121071e318a)] [])
theorem t83647_ok : checkTreeNode 12 85 11 [1,2,10,8,7,0,6,0,0,5,4] [] [] t83647 = true := by
  decide +kernel
def t83646 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t83646_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,6,0,0,5,4] [10] [] t83646 = true := by
  decide +kernel
def t83645 : CertTree := (.branch false t120871 [(2,t120872),(4,t120873),(5,t120874)])
theorem t83645_ok : checkTreeNode 12 85 11 [1,2,0,7,0,0,6,10,8,5,4] [] [] t83645 = true := by
  dsimp only [t83645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120871_ok,t120872_ok,t120873_ok,t120874_ok]
  decide +kernel
def t83644 : CertTree := (.branch false t120867 [(2,t120868),(4,t120869),(7,t120870)])
theorem t83644_ok : checkTreeNode 12 85 11 [1,2,0,7,0,10,6,0,8,5,4] [] [] t83644 = true := by
  dsimp only [t83644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120867_ok,t120868_ok,t120869_ok,t120870_ok]
  decide +kernel
def t83643 : CertTree := (.conflictDup 3 5 8 11)
theorem t83643_ok : checkTreeNode 12 85 11 [1,2,0,7,10,0,6,0,8,5,4] [] [] t83643 = true := by
  decide +kernel
def t83642 : CertTree := (.conflictDup 2 4 8 11)
theorem t83642_ok : checkTreeNode 12 85 11 [1,2,10,7,0,0,6,0,8,5,4] [] [] t83642 = true := by
  decide +kernel
def t83641 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t83641_ok : checkTreeNode 12 85 11 [1,2,0,7,0,0,6,0,8,5,4] [10] [] t83641 = true := by
  decide +kernel
def t83640 : CertTree := (.branch false t120863 [(2,t120864),(4,t120865),(5,t120866)])
theorem t83640_ok : checkTreeNode 12 85 11 [1,2,0,7,0,0,6,8,10,5,4] [] [] t83640 = true := by
  dsimp only [t83640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120863_ok,t120864_ok,t120865_ok,t120866_ok]
  decide +kernel
def t83639 : CertTree := (.branch false t120859 [(2,t120860),(4,t120861),(8,t120862)])
theorem t83639_ok : checkTreeNode 12 85 11 [1,2,0,7,0,10,6,8,0,5,4] [] [] t83639 = true := by
  dsimp only [t83639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120859_ok,t120860_ok,t120861_ok,t120862_ok]
  decide +kernel
def t83638 : CertTree := (.branch false t120855 [(2,t120856),(5,t120857),(8,t120858)])
theorem t83638_ok : checkTreeNode 12 85 11 [1,2,0,7,10,0,6,8,0,5,4] [] [] t83638 = true := by
  dsimp only [t83638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120855_ok,t120856_ok,t120857_ok,t120858_ok]
  decide +kernel
def t83637 : CertTree := (.dual 2 [(1,p 0xa4a47962948)] [])
theorem t83637_ok : checkTreeNode 12 85 11 [1,2,10,7,0,0,6,8,0,5,4] [] [] t83637 = true := by
  decide +kernel
def t83636 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t83636_ok : checkTreeNode 12 85 11 [1,2,0,7,0,0,6,8,0,5,4] [10] [] t83636 = true := by
  decide +kernel
def t83635 : CertTree := (.branch false t120851 [(2,t120852),(4,t120853),(7,t120854)])
theorem t83635_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,6,0,10,5,4] [] [] t83635 = true := by
  dsimp only [t83635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120851_ok,t120852_ok,t120853_ok,t120854_ok]
  decide +kernel
def t83634 : CertTree := (.branch false t120847 [(2,t120848),(4,t120849),(8,t120850)])
theorem t83634_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,6,10,0,5,4] [] [] t83634 = true := by
  dsimp only [t83634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120847_ok,t120848_ok,t120849_ok,t120850_ok]
  decide +kernel
def t83633 : CertTree := (.branch false t120843 [(2,t120844),(7,t120845),(8,t120846)])
theorem t83633_ok : checkTreeNode 12 85 11 [1,2,0,7,10,8,6,0,0,5,4] [] [] t83633 = true := by
  dsimp only [t83633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120843_ok,t120844_ok,t120845_ok,t120846_ok]
  decide +kernel
def t83632 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t83632_ok : checkTreeNode 12 85 11 [1,2,10,7,0,8,6,0,0,5,4] [] [] t83632 = true := by
  decide +kernel
def t83631 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t83631_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,6,0,0,5,4] [10] [] t83631 = true := by
  decide +kernel
def t83630 : CertTree := (.conflictDup 3 5 8 10)
theorem t83630_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,6,0,10,5,4] [] [] t83630 = true := by
  decide +kernel
def t83629 : CertTree := (.branch false t120839 [(2,t120840),(5,t120841),(8,t120842)])
theorem t83629_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,6,10,0,5,4] [] [] t83629 = true := by
  dsimp only [t83629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120839_ok,t120840_ok,t120841_ok,t120842_ok]
  decide +kernel
def t83628 : CertTree := (.branch false t120835 [(2,t120836),(7,t120837),(8,t120838)])
theorem t83628_ok : checkTreeNode 12 85 11 [1,2,0,7,8,10,6,0,0,5,4] [] [] t83628 = true := by
  dsimp only [t83628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120835_ok,t120836_ok,t120837_ok,t120838_ok]
  decide +kernel
def t83627 : CertTree := (.dual 10001 [(241,p 0x175c941c88e62873103986),(964,p 0xbae4a0e4473143188),(60,p 0xbaa4a0e4473143188),(181,p 0xba6420e4473143188),(120,p 0x5d121071e318a),(121,p 0x1344841c398c)] [])
theorem t83627_ok : checkTreeNode 12 85 11 [1,2,10,7,8,0,6,0,0,5,4] [] [] t83627 = true := by
  decide +kernel
def t83626 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t83626_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,6,0,0,5,4] [10] [] t83626 = true := by
  decide +kernel
def t83625 : CertTree := (.conflictDup 5 7 8 11)
theorem t83625_ok : checkTreeNode 12 85 11 [1,2,0,0,0,6,10,8,7,5,4] [] [] t83625 = true := by
  decide +kernel
def t83624 : CertTree := (.conflictDup 4 6 8 11)
theorem t83624_ok : checkTreeNode 12 85 11 [1,2,0,0,10,6,0,8,7,5,4] [] [] t83624 = true := by
  decide +kernel
def t83623 : CertTree := (.branch false t120831 [(2,t120832),(4,t120833),(6,t120834)])
theorem t83623_ok : checkTreeNode 12 85 11 [1,2,0,10,0,6,0,8,7,5,4] [] [] t83623 = true := by
  dsimp only [t83623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120831_ok,t120832_ok,t120833_ok,t120834_ok]
  decide +kernel
def t83622 : CertTree := (.conflictDup 1 3 8 10)
theorem t83622_ok : checkTreeNode 12 85 11 [1,2,10,0,0,6,0,8,7,5,4] [] [] t83622 = true := by
  decide +kernel
def t83621 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t83621_ok : checkTreeNode 12 85 11 [1,2,0,0,0,6,0,8,7,5,4] [10] [] t83621 = true := by
  decide +kernel
def t83620 : CertTree := (.dual 9 [(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t83620_ok : checkTreeNode 12 85 11 [1,2,0,0,0,6,8,10,7,5,4] [] [] t83620 = true := by
  decide +kernel
def t83619 : CertTree := (.conflictDup 4 6 8 11)
theorem t83619_ok : checkTreeNode 12 85 11 [1,2,0,0,10,6,8,0,7,5,4] [] [] t83619 = true := by
  decide +kernel
def t83618 : CertTree := (.branch false t120827 [(2,t120828),(4,t120829),(7,t120830)])
theorem t83618_ok : checkTreeNode 12 85 11 [1,2,0,10,0,6,8,0,7,5,4] [] [] t83618 = true := by
  dsimp only [t83618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120827_ok,t120828_ok,t120829_ok,t120830_ok]
  decide +kernel
def t83617 : CertTree := (.conflictDup 1 3 8 10)
theorem t83617_ok : checkTreeNode 12 85 11 [1,2,10,0,0,6,8,0,7,5,4] [] [] t83617 = true := by
  decide +kernel
def t83616 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t83616_ok : checkTreeNode 12 85 11 [1,2,0,0,0,6,8,0,7,5,4] [10] [] t83616 = true := by
  decide +kernel
def t83615 : CertTree := (.branch false t120823 [(2,t120824),(3,t120825),(6,t120826)])
theorem t83615_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,0,10,7,5,4] [] [] t83615 = true := by
  dsimp only [t83615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120823_ok,t120824_ok,t120825_ok,t120826_ok]
  decide +kernel
def t83614 : CertTree := (.conflictDup 5 7 8 11)
theorem t83614_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,10,0,7,5,4] [] [] t83614 = true := by
  decide +kernel
def t83613 : CertTree := (.branch false t120819 [(2,t120820),(6,t120821),(7,t120822)])
theorem t83613_ok : checkTreeNode 12 85 11 [1,2,0,10,8,6,0,0,7,5,4] [] [] t83613 = true := by
  dsimp only [t83613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120819_ok,t120820_ok,t120821_ok,t120822_ok]
  decide +kernel
def t83612 : CertTree := (.conflictDup 1 3 8 10)
theorem t83612_ok : checkTreeNode 12 85 11 [1,2,10,0,8,6,0,0,7,5,4] [] [] t83612 = true := by
  decide +kernel
def t83611 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t83611_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,0,0,7,5,4] [10] [] t83611 = true := by
  decide +kernel
def t83610 : CertTree := (.branch false t120815 [(2,t120816),(4,t120817),(6,t120818)])
theorem t83610_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,0,10,7,5,4] [] [] t83610 = true := by
  dsimp only [t83610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120815_ok,t120816_ok,t120817_ok,t120818_ok]
  decide +kernel
def t83609 : CertTree := (.conflictDup 5 7 8 11)
theorem t83609_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,10,0,7,5,4] [] [] t83609 = true := by
  decide +kernel
def t83608 : CertTree := (.conflictDup 4 6 8 11)
theorem t83608_ok : checkTreeNode 12 85 11 [1,2,0,8,10,6,0,0,7,5,4] [] [] t83608 = true := by
  decide +kernel
def t83607 : CertTree := (.conflictDup 1 3 8 10)
theorem t83607_ok : checkTreeNode 12 85 11 [1,2,10,8,0,6,0,0,7,5,4] [] [] t83607 = true := by
  decide +kernel
def t83606 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t83606_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,0,0,7,5,4] [10] [] t83606 = true := by
  decide +kernel
def t83605 : CertTree := (.conflictDup 6 8 8 11)
theorem t83605_ok : checkTreeNode 12 85 11 [1,2,0,0,0,6,10,7,8,5,4] [] [] t83605 = true := by
  decide +kernel
def t83604 : CertTree := (.branch false t120811 [(2,t120812),(3,t120813),(6,t120814)])
theorem t83604_ok : checkTreeNode 12 85 11 [1,2,0,0,10,6,0,7,8,5,4] [] [] t83604 = true := by
  dsimp only [t83604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120811_ok,t120812_ok,t120813_ok,t120814_ok]
  decide +kernel
def t83603 : CertTree := (.branch false t120807 [(2,t120808),(4,t120809),(6,t120810)])
theorem t83603_ok : checkTreeNode 12 85 11 [1,2,0,10,0,6,0,7,8,5,4] [] [] t83603 = true := by
  dsimp only [t83603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120807_ok,t120808_ok,t120809_ok,t120810_ok]
  decide +kernel
def t83602 : CertTree := (.conflictDup 0 3 8 10)
theorem t83602_ok : checkTreeNode 12 85 11 [1,2,10,0,0,6,0,7,8,5,4] [] [] t83602 = true := by
  decide +kernel
def t83601 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t83601_ok : checkTreeNode 12 85 11 [1,2,0,0,0,6,0,7,8,5,4] [10] [] t83601 = true := by
  decide +kernel
def t83600 : CertTree := (.conflictDup 6 8 8 10)
theorem t83600_ok : checkTreeNode 12 85 11 [1,2,0,0,0,6,8,7,10,5,4] [] [] t83600 = true := by
  decide +kernel
def t83599 : CertTree := (.branch false t120803 [(2,t120804),(3,t120805),(8,t120806)])
theorem t83599_ok : checkTreeNode 12 85 11 [1,2,0,0,10,6,8,7,0,5,4] [] [] t83599 = true := by
  dsimp only [t83599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120803_ok,t120804_ok,t120805_ok,t120806_ok]
  decide +kernel
def t83598 : CertTree := (.branch false t120799 [(2,t120800),(4,t120801),(8,t120802)])
theorem t83598_ok : checkTreeNode 12 85 11 [1,2,0,10,0,6,8,7,0,5,4] [] [] t83598 = true := by
  dsimp only [t83598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120799_ok,t120800_ok,t120801_ok,t120802_ok]
  decide +kernel
def t83597 : CertTree := (.dual 10000 [(3333,p 0x29291a2108),(3334,p 0x2529162108),(3333,p 0x2108)] [])
theorem t83597_ok : checkTreeNode 12 85 11 [1,2,10,0,0,6,8,7,0,5,4] [] [] t83597 = true := by
  decide +kernel
def t83596 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t83596_ok : checkTreeNode 12 85 11 [1,2,0,0,0,6,8,7,0,5,4] [10] [] t83596 = true := by
  decide +kernel
def t83595 : CertTree := (.branch false t120795 [(2,t120796),(3,t120797),(6,t120798)])
theorem t83595_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,0,7,10,5,4] [] [] t83595 = true := by
  dsimp only [t83595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120795_ok,t120796_ok,t120797_ok,t120798_ok]
  decide +kernel
def t83594 : CertTree := (.branch false t120791 [(2,t120792),(3,t120793),(8,t120794)])
theorem t83594_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,10,7,0,5,4] [] [] t83594 = true := by
  dsimp only [t83594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120791_ok,t120792_ok,t120793_ok,t120794_ok]
  decide +kernel
def t83593 : CertTree := (.branch false t120787 [(2,t120788),(6,t120789),(8,t120790)])
theorem t83593_ok : checkTreeNode 12 85 11 [1,2,0,10,8,6,0,7,0,5,4] [] [] t83593 = true := by
  dsimp only [t83593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120787_ok,t120788_ok,t120789_ok,t120790_ok]
  decide +kernel
def t83592 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t83592_ok : checkTreeNode 12 85 11 [1,2,10,0,8,6,0,7,0,5,4] [] [] t83592 = true := by
  decide +kernel
def t83591 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t83591_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,0,7,0,5,4] [10] [] t83591 = true := by
  decide +kernel
def t83590 : CertTree := (.branch false t120783 [(2,t120784),(4,t120785),(6,t120786)])
theorem t83590_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,0,7,10,5,4] [] [] t83590 = true := by
  dsimp only [t83590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120783_ok,t120784_ok,t120785_ok,t120786_ok]
  decide +kernel
def t83589 : CertTree := (.branch false t120779 [(2,t120780),(4,t120781),(8,t120782)])
theorem t83589_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,10,7,0,5,4] [] [] t83589 = true := by
  dsimp only [t83589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120779_ok,t120780_ok,t120781_ok,t120782_ok]
  decide +kernel
def t83588 : CertTree := (.branch false t120775 [(2,t120776),(6,t120777),(8,t120778)])
theorem t83588_ok : checkTreeNode 12 85 11 [1,2,0,8,10,6,0,7,0,5,4] [] [] t83588 = true := by
  dsimp only [t83588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120775_ok,t120776_ok,t120777_ok,t120778_ok]
  decide +kernel
def t83587 : CertTree := (.branch false t120771 [(4,t120772),(6,t120773),(8,t120774)])
theorem t83587_ok : checkTreeNode 12 85 11 [1,2,10,8,0,6,0,7,0,5,4] [] [] t83587 = true := by
  dsimp only [t83587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120771_ok,t120772_ok,t120773_ok,t120774_ok]
  decide +kernel
def t83586 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83586_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,0,7,0,5,4] [10] [] t83586 = true := by
  decide +kernel
def t47714 : CertTree := (.branch false t83661 [(2,t83662),(3,t83663),(5,t83664),(7,t83665)])
theorem t47714_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,6,0,8,5,4] [] [] t47714 = true := by
  dsimp only [t47714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83661_ok,t83662_ok,t83663_ok,t83664_ok,t83665_ok]
  decide +kernel
def t47713 : CertTree := (.branch false t83656 [(2,t83657),(3,t83658),(5,t83659),(8,t83660)])
theorem t47713_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,6,8,0,5,4] [] [] t47713 = true := by
  dsimp only [t47713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83656_ok,t83657_ok,t83658_ok,t83659_ok,t83660_ok]
  decide +kernel
def t47712 : CertTree := (.branch false t83651 [(2,t83652),(3,t83653),(7,t83654),(8,t83655)])
theorem t47712_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,6,0,0,5,4] [] [] t47712 = true := by
  dsimp only [t47712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83651_ok,t83652_ok,t83653_ok,t83654_ok,t83655_ok]
  decide +kernel
def t47711 : CertTree := (.branch false t83646 [(2,t83647),(5,t83648),(7,t83649),(8,t83650)])
theorem t47711_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,6,0,0,5,4] [] [] t47711 = true := by
  dsimp only [t47711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83646_ok,t83647_ok,t83648_ok,t83649_ok,t83650_ok]
  decide +kernel
def t47710 : CertTree := (.branch false t83641 [(2,t83642),(4,t83643),(5,t83644),(7,t83645)])
theorem t47710_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,6,0,8,5,4] [] [] t47710 = true := by
  dsimp only [t47710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83641_ok,t83642_ok,t83643_ok,t83644_ok,t83645_ok]
  decide +kernel
def t47709 : CertTree := (.branch false t83636 [(2,t83637),(4,t83638),(5,t83639),(8,t83640)])
theorem t47709_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,6,8,0,5,4] [] [] t47709 = true := by
  dsimp only [t47709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83636_ok,t83637_ok,t83638_ok,t83639_ok,t83640_ok]
  decide +kernel
def t47708 : CertTree := (.branch false t83631 [(2,t83632),(4,t83633),(7,t83634),(8,t83635)])
theorem t47708_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,6,0,0,5,4] [] [] t47708 = true := by
  dsimp only [t47708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83631_ok,t83632_ok,t83633_ok,t83634_ok,t83635_ok]
  decide +kernel
def t47707 : CertTree := (.branch false t83626 [(2,t83627),(5,t83628),(7,t83629),(8,t83630)])
theorem t47707_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,6,0,0,5,4] [] [] t47707 = true := by
  dsimp only [t47707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83626_ok,t83627_ok,t83628_ok,t83629_ok,t83630_ok]
  decide +kernel
def t47706 : CertTree := (.branch false t83621 [(2,t83622),(3,t83623),(4,t83624),(6,t83625)])
theorem t47706_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,0,8,7,5,4] [] [] t47706 = true := by
  dsimp only [t47706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83621_ok,t83622_ok,t83623_ok,t83624_ok,t83625_ok]
  decide +kernel
def t47705 : CertTree := (.branch false t83616 [(2,t83617),(3,t83618),(4,t83619),(7,t83620)])
theorem t47705_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,8,0,7,5,4] [] [] t47705 = true := by
  dsimp only [t47705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83616_ok,t83617_ok,t83618_ok,t83619_ok,t83620_ok]
  decide +kernel
def t47704 : CertTree := (.branch false t83611 [(2,t83612),(3,t83613),(6,t83614),(7,t83615)])
theorem t47704_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,0,0,7,5,4] [] [] t47704 = true := by
  dsimp only [t47704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83611_ok,t83612_ok,t83613_ok,t83614_ok,t83615_ok]
  decide +kernel
def t47703 : CertTree := (.branch false t83606 [(2,t83607),(4,t83608),(6,t83609),(7,t83610)])
theorem t47703_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,0,0,7,5,4] [] [] t47703 = true := by
  dsimp only [t47703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83606_ok,t83607_ok,t83608_ok,t83609_ok,t83610_ok]
  decide +kernel
def t47702 : CertTree := (.branch false t83601 [(2,t83602),(3,t83603),(4,t83604),(6,t83605)])
theorem t47702_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,0,7,8,5,4] [] [] t47702 = true := by
  dsimp only [t47702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83601_ok,t83602_ok,t83603_ok,t83604_ok,t83605_ok]
  decide +kernel
def t47701 : CertTree := (.branch false t83596 [(2,t83597),(3,t83598),(4,t83599),(8,t83600)])
theorem t47701_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,8,7,0,5,4] [] [] t47701 = true := by
  dsimp only [t47701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83596_ok,t83597_ok,t83598_ok,t83599_ok,t83600_ok]
  decide +kernel
def t47700 : CertTree := (.branch false t83591 [(2,t83592),(3,t83593),(6,t83594),(8,t83595)])
theorem t47700_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,0,7,0,5,4] [] [] t47700 = true := by
  dsimp only [t47700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83591_ok,t83592_ok,t83593_ok,t83594_ok,t83595_ok]
  decide +kernel
def t47699 : CertTree := (.branch false t83586 [(2,t83587),(4,t83588),(6,t83589),(8,t83590)])
theorem t47699_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,0,7,0,5,4] [] [] t47699 = true := by
  dsimp only [t47699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83586_ok,t83587_ok,t83588_ok,t83589_ok,t83590_ok]
  decide +kernel
def t24278 : CertTree := (.advance 9 11 t47714)
theorem t24278_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,6,0,8,5,4] [] [] t24278 = true := by
  dsimp only [t24278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47714_ok]
  decide +kernel
def t24277 : CertTree := (.advance 9 11 t47713)
theorem t24277_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,6,8,0,5,4] [] [] t24277 = true := by
  dsimp only [t24277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47713_ok]
  decide +kernel
def t24276 : CertTree := (.advance 9 11 t47712)
theorem t24276_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,6,0,0,5,4] [] [] t24276 = true := by
  dsimp only [t24276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47712_ok]
  decide +kernel
def t24275 : CertTree := (.advance 9 11 t47711)
theorem t24275_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,6,0,0,5,4] [] [] t24275 = true := by
  dsimp only [t24275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47711_ok]
  decide +kernel
def t24274 : CertTree := (.dual 1 [(1,p 0x99084063182108)] [])
theorem t24274_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,6,0,0,5,4] [] [] t24274 = true := by
  decide +kernel
def t24273 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t24273_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,6,0,0,5,4] [8] [] t24273 = true := by
  decide +kernel
def t24272 : CertTree := (.advance 9 11 t47710)
theorem t24272_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,6,0,8,5,4] [] [] t24272 = true := by
  dsimp only [t24272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47710_ok]
  decide +kernel
def t24271 : CertTree := (.advance 9 11 t47709)
theorem t24271_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,6,8,0,5,4] [] [] t24271 = true := by
  dsimp only [t24271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47709_ok]
  decide +kernel
def t24270 : CertTree := (.advance 9 11 t47708)
theorem t24270_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,6,0,0,5,4] [] [] t24270 = true := by
  dsimp only [t24270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47708_ok]
  decide +kernel
def t24269 : CertTree := (.advance 9 11 t47707)
theorem t24269_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,6,0,0,5,4] [] [] t24269 = true := by
  dsimp only [t24269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47707_ok]
  decide +kernel
def t24268 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t24268_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,6,0,0,5,4] [] [] t24268 = true := by
  decide +kernel
def t24267 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t24267_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,6,0,0,5,4] [8] [] t24267 = true := by
  decide +kernel
def t24266 : CertTree := (.advance 9 11 t47706)
theorem t24266_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,8,7,5,4] [] [] t24266 = true := by
  dsimp only [t24266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47706_ok]
  decide +kernel
def t24265 : CertTree := (.advance 9 11 t47705)
theorem t24265_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,8,0,7,5,4] [] [] t24265 = true := by
  dsimp only [t24265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47705_ok]
  decide +kernel
def t24264 : CertTree := (.advance 9 11 t47704)
theorem t24264_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,0,0,7,5,4] [] [] t24264 = true := by
  dsimp only [t24264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47704_ok]
  decide +kernel
def t24263 : CertTree := (.advance 9 11 t47703)
theorem t24263_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,0,0,7,5,4] [] [] t24263 = true := by
  dsimp only [t24263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47703_ok]
  decide +kernel
def t24262 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t24262_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,0,0,7,5,4] [] [] t24262 = true := by
  decide +kernel
def t24261 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t24261_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,0,7,5,4] [8] [] t24261 = true := by
  decide +kernel
def t24260 : CertTree := (.advance 9 11 t47702)
theorem t24260_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,7,8,5,4] [] [] t24260 = true := by
  dsimp only [t24260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47702_ok]
  decide +kernel
def t24259 : CertTree := (.advance 9 11 t47701)
theorem t24259_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,8,7,0,5,4] [] [] t24259 = true := by
  dsimp only [t24259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47701_ok]
  decide +kernel
def t24258 : CertTree := (.advance 9 11 t47700)
theorem t24258_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,0,7,0,5,4] [] [] t24258 = true := by
  dsimp only [t24258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47700_ok]
  decide +kernel
def t24257 : CertTree := (.advance 9 11 t47699)
theorem t24257_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,0,7,0,5,4] [] [] t24257 = true := by
  dsimp only [t24257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47699_ok]
  decide +kernel
def t24256 : CertTree := (.dual 1 [(1,p 0x4a521ce7162108)] [])
theorem t24256_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,0,7,0,5,4] [] [] t24256 = true := by
  decide +kernel
def t24255 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t24255_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,7,0,5,4] [8] [] t24255 = true := by
  decide +kernel
def t11487 : CertTree := (.branch false t24273 [(2,t24274),(3,t24275),(5,t24276),(7,t24277),(8,t24278)])
theorem t11487_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,6,0,0,5,4] [] [] t11487 = true := by
  dsimp only [t11487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24273_ok,t24274_ok,t24275_ok,t24276_ok,t24277_ok,t24278_ok]
  decide +kernel
def t11486 : CertTree := (.branch false t24267 [(2,t24268),(4,t24269),(5,t24270),(7,t24271),(8,t24272)])
theorem t11486_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,6,0,0,5,4] [] [] t11486 = true := by
  dsimp only [t11486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24267_ok,t24268_ok,t24269_ok,t24270_ok,t24271_ok,t24272_ok]
  decide +kernel
def t11485 : CertTree := (.conflictDup 1 3 9 11)
theorem t11485_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,6,0,0,5,4] [] [] t11485 = true := by
  decide +kernel
def t11484 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t11484_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,0,0,5,4] [7] [] t11484 = true := by
  decide +kernel
def t11483 : CertTree := (.branch false t24261 [(2,t24262),(3,t24263),(4,t24264),(6,t24265),(7,t24266)])
theorem t11483_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,0,7,5,4] [] [] t11483 = true := by
  dsimp only [t11483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24261_ok,t24262_ok,t24263_ok,t24264_ok,t24265_ok,t24266_ok]
  decide +kernel
def t11482 : CertTree := (.branch false t24255 [(2,t24256),(3,t24257),(4,t24258),(6,t24259),(8,t24260)])
theorem t11482_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,7,0,5,4] [] [] t11482 = true := by
  dsimp only [t11482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24255_ok,t24256_ok,t24257_ok,t24258_ok,t24259_ok,t24260_ok]
  decide +kernel
end Pure12L85
