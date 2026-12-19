import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205683 : CertTree := (.conflictDup 5 8 8 11)
theorem t205683_ok : checkTreeNode 12 85 15 [1,4,13,11,9,7,3,12,14,6,2] [] [] t205683 = true := by
  decide +kernel
def t205682 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t205682_ok : checkTreeNode 12 85 15 [1,4,13,11,9,7,3,12,0,6,2] [14] [] t205682 = true := by
  decide +kernel
def t205681 : CertTree := (.conflictDup 5 8 8 11)
theorem t205681_ok : checkTreeNode 12 85 15 [1,4,0,11,7,10,3,9,14,6,2] [] [] t205681 = true := by
  decide +kernel
def t205680 : CertTree := (.conflictDup 1 4 4 8)
theorem t205680_ok : checkTreeNode 12 85 15 [1,4,14,11,7,10,3,9,0,6,2] [] [] t205680 = true := by
  decide +kernel
def t205679 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205679_ok : checkTreeNode 12 85 15 [1,4,0,11,7,10,3,9,0,6,2] [14] [] t205679 = true := by
  decide +kernel
def t205678 : CertTree := (.conflictDup 5 8 8 11)
theorem t205678_ok : checkTreeNode 12 85 15 [1,4,0,11,7,9,3,10,14,6,2] [] [] t205678 = true := by
  decide +kernel
def t205677 : CertTree := (.conflictDup 1 4 4 8)
theorem t205677_ok : checkTreeNode 12 85 15 [1,4,14,11,7,9,3,10,0,6,2] [] [] t205677 = true := by
  decide +kernel
def t205676 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205676_ok : checkTreeNode 12 85 15 [1,4,0,11,7,9,3,10,0,6,2] [14] [] t205676 = true := by
  decide +kernel
def t205675 : CertTree := (.conflictDup 3 6 6 11)
theorem t205675_ok : checkTreeNode 12 85 15 [1,4,0,7,14,10,3,9,11,6,2] [] [] t205675 = true := by
  decide +kernel
def t205674 : CertTree := (.conflictDup 0 3 8 11)
theorem t205674_ok : checkTreeNode 12 85 15 [1,4,14,7,0,10,3,9,11,6,2] [] [] t205674 = true := by
  decide +kernel
def t205673 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205673_ok : checkTreeNode 12 85 15 [1,4,0,7,0,10,3,9,11,6,2] [14] [] t205673 = true := by
  decide +kernel
def t205672 : CertTree := (.conflictDup 5 8 8 11)
theorem t205672_ok : checkTreeNode 12 85 15 [1,4,0,7,11,10,3,9,14,6,2] [] [] t205672 = true := by
  decide +kernel
def t205671 : CertTree := (.conflictDup 2 4 4 6)
theorem t205671_ok : checkTreeNode 12 85 15 [1,4,14,7,11,10,3,9,0,6,2] [] [] t205671 = true := by
  decide +kernel
def t205670 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205670_ok : checkTreeNode 12 85 15 [1,4,0,7,11,10,3,9,0,6,2] [14] [] t205670 = true := by
  decide +kernel
def t205669 : CertTree := (.conflictDup 3 5 7 9)
theorem t205669_ok : checkTreeNode 12 85 15 [1,4,0,7,14,9,3,10,11,6,2] [] [] t205669 = true := by
  decide +kernel
def t205668 : CertTree := (.conflictDup 0 3 8 11)
theorem t205668_ok : checkTreeNode 12 85 15 [1,4,14,7,0,9,3,10,11,6,2] [] [] t205668 = true := by
  decide +kernel
def t205667 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205667_ok : checkTreeNode 12 85 15 [1,4,0,7,0,9,3,10,11,6,2] [14] [] t205667 = true := by
  decide +kernel
def t205666 : CertTree := (.conflictDup 5 8 8 11)
theorem t205666_ok : checkTreeNode 12 85 15 [1,4,0,7,11,9,3,10,14,6,2] [] [] t205666 = true := by
  decide +kernel
def t205665 : CertTree := (.conflictDup 1 3 3 5)
theorem t205665_ok : checkTreeNode 12 85 15 [1,4,14,7,11,9,3,10,0,6,2] [] [] t205665 = true := by
  decide +kernel
def t205664 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205664_ok : checkTreeNode 12 85 15 [1,4,0,7,11,9,3,10,0,6,2] [14] [] t205664 = true := by
  decide +kernel
def t195627 : CertTree := (.conflictDup 3 6 7 11)
theorem t195627_ok : checkTreeNode 12 85 14 [1,4,0,12,11,7,3,13,9,6,2] [] [] t195627 = true := by
  decide +kernel
def t195626 : CertTree := (.conflictDup 1 3 8 11)
theorem t195626_ok : checkTreeNode 12 85 14 [1,4,13,12,11,7,3,0,9,6,2] [] [] t195626 = true := by
  decide +kernel
def t195625 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t195625_ok : checkTreeNode 12 85 14 [1,4,0,12,11,7,3,0,9,6,2] [13] [] t195625 = true := by
  decide +kernel
def t195624 : CertTree := (.conflictDup 3 6 7 11)
theorem t195624_ok : checkTreeNode 12 85 14 [1,4,0,11,12,7,3,13,9,6,2] [] [] t195624 = true := by
  decide +kernel
def t195623 : CertTree := (.conflictDup 1 3 8 11)
theorem t195623_ok : checkTreeNode 12 85 14 [1,4,13,11,12,7,3,0,9,6,2] [] [] t195623 = true := by
  decide +kernel
def t195622 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t195622_ok : checkTreeNode 12 85 14 [1,4,0,11,12,7,3,0,9,6,2] [13] [] t195622 = true := by
  decide +kernel
def t195621 : CertTree := (.conflictDup 3 6 7 10)
theorem t195621_ok : checkTreeNode 12 85 14 [1,4,0,13,9,7,3,11,12,6,2] [] [] t195621 = true := by
  decide +kernel
def t195620 : CertTree := (.conflictDup 0 3 8 10)
theorem t195620_ok : checkTreeNode 12 85 14 [1,4,13,0,9,7,3,11,12,6,2] [] [] t195620 = true := by
  decide +kernel
def t195619 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t195619_ok : checkTreeNode 12 85 14 [1,4,0,0,9,7,3,11,12,6,2] [13] [] t195619 = true := by
  decide +kernel
def t195618 : CertTree := (.conflictDup 4 7 8 10)
theorem t195618_ok : checkTreeNode 12 85 14 [1,4,0,11,9,7,3,12,13,6,2] [] [] t195618 = true := by
  decide +kernel
def t195617 : CertTree := (.branch false t205682 [(8,t205683)])
theorem t195617_ok : checkTreeNode 12 85 14 [1,4,13,11,9,7,3,12,0,6,2] [] [] t195617 = true := by
  dsimp only [t195617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205682_ok,t205683_ok]
  decide +kernel
def t195616 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195616_ok : checkTreeNode 12 85 14 [1,4,0,11,9,7,3,12,0,6,2] [13] [] t195616 = true := by
  decide +kernel
def t195615 : CertTree := (.conflictDup 3 6 7 10)
theorem t195615_ok : checkTreeNode 12 85 14 [1,4,0,9,13,7,3,12,11,6,2] [] [] t195615 = true := by
  decide +kernel
def t195614 : CertTree := (.conflictDup 1 3 8 10)
theorem t195614_ok : checkTreeNode 12 85 14 [1,4,13,9,0,7,3,12,11,6,2] [] [] t195614 = true := by
  decide +kernel
def t195613 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195613_ok : checkTreeNode 12 85 14 [1,4,0,9,0,7,3,12,11,6,2] [13] [] t195613 = true := by
  decide +kernel
def t195612 : CertTree := (.conflictDup 4 6 8 11)
theorem t195612_ok : checkTreeNode 12 85 14 [1,4,0,9,13,7,3,11,12,6,2] [] [] t195612 = true := by
  decide +kernel
def t195611 : CertTree := (.conflictDup 0 3 8 10)
theorem t195611_ok : checkTreeNode 12 85 14 [1,4,13,9,0,7,3,11,12,6,2] [] [] t195611 = true := by
  decide +kernel
def t195610 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195610_ok : checkTreeNode 12 85 14 [1,4,0,9,0,7,3,11,12,6,2] [13] [] t195610 = true := by
  decide +kernel
def t195609 : CertTree := (.conflictDup 4 7 8 11)
theorem t195609_ok : checkTreeNode 12 85 14 [1,4,0,9,11,7,3,12,13,6,2] [] [] t195609 = true := by
  decide +kernel
def t195608 : CertTree := (.conflictDup 2 4 5 8)
theorem t195608_ok : checkTreeNode 12 85 14 [1,4,13,9,11,7,3,12,0,6,2] [] [] t195608 = true := by
  decide +kernel
def t195607 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195607_ok : checkTreeNode 12 85 14 [1,4,0,9,11,7,3,12,0,6,2] [13] [] t195607 = true := by
  decide +kernel
def t195606 : CertTree := (.conflictDup 3 5 8 11)
theorem t195606_ok : checkTreeNode 12 85 14 [1,4,11,9,12,7,3,0,13,6,2] [] [] t195606 = true := by
  decide +kernel
def t195605 : CertTree := (.conflictDup 0 3 6 8)
theorem t195605_ok : checkTreeNode 12 85 14 [1,4,11,9,12,7,3,13,0,6,2] [] [] t195605 = true := by
  decide +kernel
def t195604 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t195604_ok : checkTreeNode 12 85 14 [1,4,11,9,12,7,3,0,0,6,2] [13] [] t195604 = true := by
  decide +kernel
def t195603 : CertTree := (.branch false t205679 [(2,t205680),(8,t205681)])
theorem t195603_ok : checkTreeNode 12 85 14 [1,4,0,11,7,10,3,9,0,6,2] [] [] t195603 = true := by
  dsimp only [t195603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205679_ok,t205680_ok,t205681_ok]
  decide +kernel
def t195602 : CertTree := (.conflictDup 4 7 8 11)
theorem t195602_ok : checkTreeNode 12 85 14 [1,4,0,10,7,11,3,9,13,6,2] [] [] t195602 = true := by
  decide +kernel
def t195601 : CertTree := (.conflictDup 2 4 5 8)
theorem t195601_ok : checkTreeNode 12 85 14 [1,4,13,10,7,11,3,9,0,6,2] [] [] t195601 = true := by
  decide +kernel
def t195600 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195600_ok : checkTreeNode 12 85 14 [1,4,0,10,7,11,3,9,0,6,2] [13] [] t195600 = true := by
  decide +kernel
def t195599 : CertTree := (.conflictDup 2 4 8 11)
theorem t195599_ok : checkTreeNode 12 85 14 [1,4,11,10,7,0,3,9,13,6,2] [] [] t195599 = true := by
  decide +kernel
def t195598 : CertTree := (.conflictDup 1 4 5 8)
theorem t195598_ok : checkTreeNode 12 85 14 [1,4,11,10,7,13,3,9,0,6,2] [] [] t195598 = true := by
  decide +kernel
def t195597 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195597_ok : checkTreeNode 12 85 14 [1,4,11,10,7,0,3,9,0,6,2] [13] [] t195597 = true := by
  decide +kernel
def t195596 : CertTree := (.conflictDup 4 6 7 9)
theorem t195596_ok : checkTreeNode 12 85 14 [1,4,10,0,7,13,3,9,11,6,2] [] [] t195596 = true := by
  decide +kernel
def t195595 : CertTree := (.conflictDup 0 4 7 11)
theorem t195595_ok : checkTreeNode 12 85 14 [1,4,10,13,7,0,3,9,11,6,2] [] [] t195595 = true := by
  decide +kernel
def t195594 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t195594_ok : checkTreeNode 12 85 14 [1,4,10,0,7,0,3,9,11,6,2] [13] [] t195594 = true := by
  decide +kernel
def t195593 : CertTree := (.conflictDup 2 4 8 11)
theorem t195593_ok : checkTreeNode 12 85 14 [1,4,10,11,7,0,3,9,13,6,2] [] [] t195593 = true := by
  decide +kernel
def t195592 : CertTree := (.conflictDup 1 4 5 8)
theorem t195592_ok : checkTreeNode 12 85 14 [1,4,10,11,7,13,3,9,0,6,2] [] [] t195592 = true := by
  decide +kernel
def t195591 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195591_ok : checkTreeNode 12 85 14 [1,4,10,11,7,0,3,9,0,6,2] [13] [] t195591 = true := by
  decide +kernel
def t195590 : CertTree := (.branch false t205676 [(2,t205677),(8,t205678)])
theorem t195590_ok : checkTreeNode 12 85 14 [1,4,0,11,7,9,3,10,0,6,2] [] [] t195590 = true := by
  dsimp only [t195590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205676_ok,t205677_ok,t205678_ok]
  decide +kernel
def t195589 : CertTree := (.conflictDup 4 7 8 10)
theorem t195589_ok : checkTreeNode 12 85 14 [1,4,0,10,7,9,3,11,13,6,2] [] [] t195589 = true := by
  decide +kernel
def t195588 : CertTree := (.conflictDup 2 4 5 8)
theorem t195588_ok : checkTreeNode 12 85 14 [1,4,13,10,7,9,3,11,0,6,2] [] [] t195588 = true := by
  decide +kernel
def t195587 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195587_ok : checkTreeNode 12 85 14 [1,4,0,10,7,9,3,11,0,6,2] [13] [] t195587 = true := by
  decide +kernel
def t195586 : CertTree := (.branch false t205673 [(2,t205674),(4,t205675)])
theorem t195586_ok : checkTreeNode 12 85 14 [1,4,0,7,0,10,3,9,11,6,2] [] [] t195586 = true := by
  dsimp only [t195586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205673_ok,t205674_ok,t205675_ok]
  decide +kernel
def t195585 : CertTree := (.branch false t205670 [(2,t205671),(8,t205672)])
theorem t195585_ok : checkTreeNode 12 85 14 [1,4,0,7,11,10,3,9,0,6,2] [] [] t195585 = true := by
  dsimp only [t195585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205670_ok,t205671_ok,t205672_ok]
  decide +kernel
def t195584 : CertTree := (.conflictDup 4 6 8 11)
theorem t195584_ok : checkTreeNode 12 85 14 [1,4,0,7,10,11,3,9,13,6,2] [] [] t195584 = true := by
  decide +kernel
def t195583 : CertTree := (.conflictDup 1 4 4 7)
theorem t195583_ok : checkTreeNode 12 85 14 [1,4,13,7,10,11,3,9,0,6,2] [] [] t195583 = true := by
  decide +kernel
def t195582 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195582_ok : checkTreeNode 12 85 14 [1,4,0,7,10,11,3,9,0,6,2] [13] [] t195582 = true := by
  decide +kernel
def t195581 : CertTree := (.conflictDup 2 5 7 10)
theorem t195581_ok : checkTreeNode 12 85 14 [1,4,11,7,10,0,3,9,13,6,2] [] [] t195581 = true := by
  decide +kernel
def t195580 : CertTree := (.conflictDup 0 3 5 7)
theorem t195580_ok : checkTreeNode 12 85 14 [1,4,11,7,10,13,3,9,0,6,2] [] [] t195580 = true := by
  decide +kernel
def t195579 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195579_ok : checkTreeNode 12 85 14 [1,4,11,7,10,0,3,9,0,6,2] [13] [] t195579 = true := by
  decide +kernel
def t195578 : CertTree := (.conflictDup 1 4 8 11)
theorem t195578_ok : checkTreeNode 12 85 14 [1,4,10,7,11,0,3,9,13,6,2] [] [] t195578 = true := by
  decide +kernel
def t195577 : CertTree := (.dual 10000 [(10000,p 0x4a52)] [])
theorem t195577_ok : checkTreeNode 12 85 14 [1,4,10,7,11,13,3,9,0,6,2] [] [] t195577 = true := by
  decide +kernel
def t195576 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195576_ok : checkTreeNode 12 85 14 [1,4,10,7,11,0,3,9,0,6,2] [13] [] t195576 = true := by
  decide +kernel
def t195575 : CertTree := (.conflictDup 3 6 7 11)
theorem t195575_ok : checkTreeNode 12 85 14 [1,4,0,7,13,9,3,11,10,6,2] [] [] t195575 = true := by
  decide +kernel
def t195574 : CertTree := (.conflictDup 0 3 8 11)
theorem t195574_ok : checkTreeNode 12 85 14 [1,4,13,7,0,9,3,11,10,6,2] [] [] t195574 = true := by
  decide +kernel
def t195573 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195573_ok : checkTreeNode 12 85 14 [1,4,0,7,0,9,3,11,10,6,2] [13] [] t195573 = true := by
  decide +kernel
def t195572 : CertTree := (.branch false t205667 [(2,t205668),(4,t205669)])
theorem t195572_ok : checkTreeNode 12 85 14 [1,4,0,7,0,9,3,10,11,6,2] [] [] t195572 = true := by
  dsimp only [t195572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205667_ok,t205668_ok,t205669_ok]
  decide +kernel
def t195571 : CertTree := (.branch false t205664 [(2,t205665),(8,t205666)])
theorem t195571_ok : checkTreeNode 12 85 14 [1,4,0,7,11,9,3,10,0,6,2] [] [] t195571 = true := by
  dsimp only [t195571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205664_ok,t205665_ok,t205666_ok]
  decide +kernel
def t195570 : CertTree := (.conflictDup 4 6 8 10)
theorem t195570_ok : checkTreeNode 12 85 14 [1,4,0,7,10,9,3,11,13,6,2] [] [] t195570 = true := by
  decide +kernel
def t195569 : CertTree := (.conflictDup 1 3 3 5)
theorem t195569_ok : checkTreeNode 12 85 14 [1,4,13,7,10,9,3,11,0,6,2] [] [] t195569 = true := by
  decide +kernel
def t195568 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195568_ok : checkTreeNode 12 85 14 [1,4,0,7,10,9,3,11,0,6,2] [13] [] t195568 = true := by
  decide +kernel
def t174965 : CertTree := (.conflictDup 6 8 8 10)
theorem t174965_ok : checkTreeNode 12 85 13 [1,4,0,0,11,7,3,12,9,6,2] [] [] t174965 = true := by
  decide +kernel
def t174964 : CertTree := (.branch false t195625 [(2,t195626),(7,t195627)])
theorem t174964_ok : checkTreeNode 12 85 13 [1,4,0,12,11,7,3,0,9,6,2] [] [] t174964 = true := by
  dsimp only [t174964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195625_ok,t195626_ok,t195627_ok]
  decide +kernel
def t174963 : CertTree := (.conflictDup 0 3 8 11)
theorem t174963_ok : checkTreeNode 12 85 13 [1,4,12,0,11,7,3,0,9,6,2] [] [] t174963 = true := by
  decide +kernel
def t174962 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t174962_ok : checkTreeNode 12 85 13 [1,4,0,0,11,7,3,0,9,6,2] [12] [] t174962 = true := by
  decide +kernel
def t174961 : CertTree := (.conflictDup 6 8 8 10)
theorem t174961_ok : checkTreeNode 12 85 13 [1,4,0,11,0,7,3,12,9,6,2] [] [] t174961 = true := by
  decide +kernel
def t174960 : CertTree := (.branch false t195622 [(2,t195623),(7,t195624)])
theorem t174960_ok : checkTreeNode 12 85 13 [1,4,0,11,12,7,3,0,9,6,2] [] [] t174960 = true := by
  dsimp only [t174960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195622_ok,t195623_ok,t195624_ok]
  decide +kernel
def t174959 : CertTree := (.conflictDup 0 3 8 11)
theorem t174959_ok : checkTreeNode 12 85 13 [1,4,12,11,0,7,3,0,9,6,2] [] [] t174959 = true := by
  decide +kernel
def t174958 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174958_ok : checkTreeNode 12 85 13 [1,4,0,11,0,7,3,0,9,6,2] [12] [] t174958 = true := by
  decide +kernel
def t174957 : CertTree := (.branch false t195619 [(2,t195620),(3,t195621)])
theorem t174957_ok : checkTreeNode 12 85 13 [1,4,0,0,9,7,3,11,12,6,2] [] [] t174957 = true := by
  dsimp only [t174957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195619_ok,t195620_ok,t195621_ok]
  decide +kernel
def t174956 : CertTree := (.conflictDup 3 5 5 8)
theorem t174956_ok : checkTreeNode 12 85 13 [1,4,0,12,9,7,3,11,0,6,2] [] [] t174956 = true := by
  decide +kernel
def t174955 : CertTree := (.conflictDup 1 3 4 6)
theorem t174955_ok : checkTreeNode 12 85 13 [1,4,12,0,9,7,3,11,0,6,2] [] [] t174955 = true := by
  decide +kernel
def t174954 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t174954_ok : checkTreeNode 12 85 13 [1,4,0,0,9,7,3,11,0,6,2] [12] [] t174954 = true := by
  decide +kernel
def t174953 : CertTree := (.conflictDup 3 5 8 11)
theorem t174953_ok : checkTreeNode 12 85 13 [1,4,0,11,9,7,3,0,12,6,2] [] [] t174953 = true := by
  decide +kernel
def t174952 : CertTree := (.branch false t195616 [(2,t195617),(8,t195618)])
theorem t174952_ok : checkTreeNode 12 85 13 [1,4,0,11,9,7,3,12,0,6,2] [] [] t174952 = true := by
  dsimp only [t174952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195616_ok,t195617_ok,t195618_ok]
  decide +kernel
def t174951 : CertTree := (.conflictDup 1 3 4 6)
theorem t174951_ok : checkTreeNode 12 85 13 [1,4,12,11,9,7,3,0,0,6,2] [] [] t174951 = true := by
  decide +kernel
def t174950 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t174950_ok : checkTreeNode 12 85 13 [1,4,0,11,9,7,3,0,0,6,2] [12] [] t174950 = true := by
  decide +kernel
def t174949 : CertTree := (.branch false t195613 [(2,t195614),(4,t195615)])
theorem t174949_ok : checkTreeNode 12 85 13 [1,4,0,9,0,7,3,12,11,6,2] [] [] t174949 = true := by
  dsimp only [t174949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195613_ok,t195614_ok,t195615_ok]
  decide +kernel
def t174948 : CertTree := (.conflictDup 4 6 8 11)
theorem t174948_ok : checkTreeNode 12 85 13 [1,4,0,9,12,7,3,0,11,6,2] [] [] t174948 = true := by
  decide +kernel
def t174947 : CertTree := (.conflictDup 0 3 8 10)
theorem t174947_ok : checkTreeNode 12 85 13 [1,4,12,9,0,7,3,0,11,6,2] [] [] t174947 = true := by
  decide +kernel
def t174946 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174946_ok : checkTreeNode 12 85 13 [1,4,0,9,0,7,3,0,11,6,2] [12] [] t174946 = true := by
  decide +kernel
def t174945 : CertTree := (.branch false t195610 [(2,t195611),(4,t195612)])
theorem t174945_ok : checkTreeNode 12 85 13 [1,4,0,9,0,7,3,11,12,6,2] [] [] t174945 = true := by
  dsimp only [t174945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195610_ok,t195611_ok,t195612_ok]
  decide +kernel
def t174944 : CertTree := (.conflictDup 3 5 5 8)
theorem t174944_ok : checkTreeNode 12 85 13 [1,4,0,9,12,7,3,11,0,6,2] [] [] t174944 = true := by
  decide +kernel
def t174943 : CertTree := (.conflictDup 2 4 5 8)
theorem t174943_ok : checkTreeNode 12 85 13 [1,4,12,9,0,7,3,11,0,6,2] [] [] t174943 = true := by
  decide +kernel
def t174942 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t174942_ok : checkTreeNode 12 85 13 [1,4,0,9,0,7,3,11,0,6,2] [12] [] t174942 = true := by
  decide +kernel
def t174941 : CertTree := (.conflictDup 3 5 8 11)
theorem t174941_ok : checkTreeNode 12 85 13 [1,4,0,9,11,7,3,0,12,6,2] [] [] t174941 = true := by
  decide +kernel
def t174940 : CertTree := (.branch false t195607 [(2,t195608),(8,t195609)])
theorem t174940_ok : checkTreeNode 12 85 13 [1,4,0,9,11,7,3,12,0,6,2] [] [] t174940 = true := by
  dsimp only [t174940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195607_ok,t195608_ok,t195609_ok]
  decide +kernel
def t174939 : CertTree := (.conflictDup 2 4 4 7)
theorem t174939_ok : checkTreeNode 12 85 13 [1,4,12,9,11,7,3,0,0,6,2] [] [] t174939 = true := by
  decide +kernel
def t174938 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t174938_ok : checkTreeNode 12 85 13 [1,4,0,9,11,7,3,0,0,6,2] [12] [] t174938 = true := by
  decide +kernel
def t174937 : CertTree := (.conflictDup 2 4 8 11)
theorem t174937_ok : checkTreeNode 12 85 13 [1,4,11,9,0,7,3,0,12,6,2] [] [] t174937 = true := by
  decide +kernel
def t174936 : CertTree := (.conflictDup 1 3 6 8)
theorem t174936_ok : checkTreeNode 12 85 13 [1,4,11,9,0,7,3,12,0,6,2] [] [] t174936 = true := by
  decide +kernel
def t174935 : CertTree := (.branch false t195604 [(7,t195605),(8,t195606)])
theorem t174935_ok : checkTreeNode 12 85 13 [1,4,11,9,12,7,3,0,0,6,2] [] [] t174935 = true := by
  dsimp only [t174935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195604_ok,t195605_ok,t195606_ok]
  decide +kernel
def t174934 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t174934_ok : checkTreeNode 12 85 13 [1,4,11,9,0,7,3,0,0,6,2] [12] [] t174934 = true := by
  decide +kernel
def t174933 : CertTree := (.conflictDup 5 7 8 10)
theorem t174933_ok : checkTreeNode 12 85 13 [1,4,0,11,7,12,3,10,9,6,2] [] [] t174933 = true := by
  decide +kernel
def t174932 : CertTree := (.conflictDup 0 3 8 11)
theorem t174932_ok : checkTreeNode 12 85 13 [1,4,12,11,7,0,3,10,9,6,2] [] [] t174932 = true := by
  decide +kernel
def t174931 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t174931_ok : checkTreeNode 12 85 13 [1,4,0,11,7,0,3,10,9,6,2] [12] [] t174931 = true := by
  decide +kernel
def t174930 : CertTree := (.advance 5 7 t195603)
theorem t174930_ok : checkTreeNode 12 85 13 [1,4,0,11,7,10,3,9,0,6,2] [] [] t174930 = true := by
  dsimp only [t174930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195603_ok]
  decide +kernel
def t174929 : CertTree := (.branch false t195600 [(2,t195601),(8,t195602)])
theorem t174929_ok : checkTreeNode 12 85 13 [1,4,0,10,7,11,3,9,0,6,2] [] [] t174929 = true := by
  dsimp only [t174929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195600_ok,t195601_ok,t195602_ok]
  decide +kernel
def t174928 : CertTree := (.branch false t195597 [(5,t195598),(8,t195599)])
theorem t174928_ok : checkTreeNode 12 85 13 [1,4,11,10,7,0,3,9,0,6,2] [] [] t174928 = true := by
  dsimp only [t174928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195597_ok,t195598_ok,t195599_ok]
  decide +kernel
def t174927 : CertTree := (.branch false t195594 [(3,t195595),(5,t195596)])
theorem t174927_ok : checkTreeNode 12 85 13 [1,4,10,0,7,0,3,9,11,6,2] [] [] t174927 = true := by
  dsimp only [t174927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195594_ok,t195595_ok,t195596_ok]
  decide +kernel
def t174926 : CertTree := (.branch false t195591 [(5,t195592),(8,t195593)])
theorem t174926_ok : checkTreeNode 12 85 13 [1,4,10,11,7,0,3,9,0,6,2] [] [] t174926 = true := by
  dsimp only [t174926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195591_ok,t195592_ok,t195593_ok]
  decide +kernel
def t174925 : CertTree := (.advance 6 8 t195590)
theorem t174925_ok : checkTreeNode 12 85 13 [1,4,0,11,7,9,3,10,0,6,2] [] [] t174925 = true := by
  dsimp only [t174925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195590_ok]
  decide +kernel
def t174924 : CertTree := (.branch false t195587 [(2,t195588),(8,t195589)])
theorem t174924_ok : checkTreeNode 12 85 13 [1,4,0,10,7,9,3,11,0,6,2] [] [] t174924 = true := by
  dsimp only [t174924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195587_ok,t195588_ok,t195589_ok]
  decide +kernel
def t174923 : CertTree := (.conflictDup 4 6 8 11)
theorem t174923_ok : checkTreeNode 12 85 13 [1,4,0,9,7,12,3,10,11,6,2] [] [] t174923 = true := by
  decide +kernel
def t174922 : CertTree := (.conflictDup 0 3 8 10)
theorem t174922_ok : checkTreeNode 12 85 13 [1,4,12,9,7,0,3,10,11,6,2] [] [] t174922 = true := by
  decide +kernel
def t174921 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t174921_ok : checkTreeNode 12 85 13 [1,4,0,9,7,0,3,10,11,6,2] [12] [] t174921 = true := by
  decide +kernel
def t174920 : CertTree := (.conflictDup 4 6 8 10)
theorem t174920_ok : checkTreeNode 12 85 13 [1,4,0,9,7,11,3,10,12,6,2] [] [] t174920 = true := by
  decide +kernel
def t174919 : CertTree := (.conflictDup 2 4 4 7)
theorem t174919_ok : checkTreeNode 12 85 13 [1,4,12,9,7,11,3,10,0,6,2] [] [] t174919 = true := by
  decide +kernel
def t174918 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t174918_ok : checkTreeNode 12 85 13 [1,4,0,9,7,11,3,10,0,6,2] [12] [] t174918 = true := by
  decide +kernel
def t174917 : CertTree := (.conflictDup 4 7 8 11)
theorem t174917_ok : checkTreeNode 12 85 13 [1,4,0,9,7,10,3,11,12,6,2] [] [] t174917 = true := by
  decide +kernel
def t174916 : CertTree := (.conflictDup 0 3 4 6)
theorem t174916_ok : checkTreeNode 12 85 13 [1,4,12,9,7,10,3,11,0,6,2] [] [] t174916 = true := by
  decide +kernel
def t174915 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t174915_ok : checkTreeNode 12 85 13 [1,4,0,9,7,10,3,11,0,6,2] [12] [] t174915 = true := by
  decide +kernel
def t174914 : CertTree := (.conflictDup 5 7 8 10)
theorem t174914_ok : checkTreeNode 12 85 13 [1,4,0,7,11,12,3,10,9,6,2] [] [] t174914 = true := by
  decide +kernel
def t174913 : CertTree := (.conflictDup 0 3 8 11)
theorem t174913_ok : checkTreeNode 12 85 13 [1,4,12,7,11,0,3,10,9,6,2] [] [] t174913 = true := by
  decide +kernel
def t174912 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t174912_ok : checkTreeNode 12 85 13 [1,4,0,7,11,0,3,10,9,6,2] [12] [] t174912 = true := by
  decide +kernel
def t174911 : CertTree := (.conflictDup 3 6 6 10)
theorem t174911_ok : checkTreeNode 12 85 13 [1,4,0,7,12,10,3,11,9,6,2] [] [] t174911 = true := by
  decide +kernel
def t174910 : CertTree := (.conflictDup 0 3 8 11)
theorem t174910_ok : checkTreeNode 12 85 13 [1,4,12,7,0,10,3,11,9,6,2] [] [] t174910 = true := by
  decide +kernel
def t174909 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t174909_ok : checkTreeNode 12 85 13 [1,4,0,7,0,10,3,11,9,6,2] [12] [] t174909 = true := by
  decide +kernel
def t174908 : CertTree := (.conflictDup 6 8 8 10)
theorem t174908_ok : checkTreeNode 12 85 13 [1,4,0,7,11,10,3,12,9,6,2] [] [] t174908 = true := by
  decide +kernel
def t174907 : CertTree := (.conflictDup 0 3 8 11)
theorem t174907_ok : checkTreeNode 12 85 13 [1,4,12,7,11,10,3,0,9,6,2] [] [] t174907 = true := by
  decide +kernel
def t174906 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t174906_ok : checkTreeNode 12 85 13 [1,4,0,7,11,10,3,0,9,6,2] [12] [] t174906 = true := by
  decide +kernel
def t174905 : CertTree := (.advance 5 7 t195586)
theorem t174905_ok : checkTreeNode 12 85 13 [1,4,0,7,0,10,3,9,11,6,2] [] [] t174905 = true := by
  dsimp only [t174905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195586_ok]
  decide +kernel
def t174904 : CertTree := (.advance 5 7 t195585)
theorem t174904_ok : checkTreeNode 12 85 13 [1,4,0,7,11,10,3,9,0,6,2] [] [] t174904 = true := by
  dsimp only [t174904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195585_ok]
  decide +kernel
def t174903 : CertTree := (.branch false t195582 [(2,t195583),(8,t195584)])
theorem t174903_ok : checkTreeNode 12 85 13 [1,4,0,7,10,11,3,9,0,6,2] [] [] t174903 = true := by
  dsimp only [t174903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195582_ok,t195583_ok,t195584_ok]
  decide +kernel
def t174902 : CertTree := (.branch false t195579 [(5,t195580),(8,t195581)])
theorem t174902_ok : checkTreeNode 12 85 13 [1,4,11,7,10,0,3,9,0,6,2] [] [] t174902 = true := by
  dsimp only [t174902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195579_ok,t195580_ok,t195581_ok]
  decide +kernel
def t174901 : CertTree := (.branch false t195576 [(5,t195577),(8,t195578)])
theorem t174901_ok : checkTreeNode 12 85 13 [1,4,10,7,11,0,3,9,0,6,2] [] [] t174901 = true := by
  dsimp only [t174901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195576_ok,t195577_ok,t195578_ok]
  decide +kernel
def t174900 : CertTree := (.branch false t195573 [(2,t195574),(4,t195575)])
theorem t174900_ok : checkTreeNode 12 85 13 [1,4,0,7,0,9,3,11,10,6,2] [] [] t174900 = true := by
  dsimp only [t174900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195573_ok,t195574_ok,t195575_ok]
  decide +kernel
def t174899 : CertTree := (.advance 6 8 t195572)
theorem t174899_ok : checkTreeNode 12 85 13 [1,4,0,7,0,9,3,10,11,6,2] [] [] t174899 = true := by
  dsimp only [t174899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195572_ok]
  decide +kernel
def t174898 : CertTree := (.advance 6 8 t195571)
theorem t174898_ok : checkTreeNode 12 85 13 [1,4,0,7,11,9,3,10,0,6,2] [] [] t174898 = true := by
  dsimp only [t174898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195571_ok]
  decide +kernel
def t174897 : CertTree := (.branch false t195568 [(2,t195569),(8,t195570)])
theorem t174897_ok : checkTreeNode 12 85 13 [1,4,0,7,10,9,3,11,0,6,2] [] [] t174897 = true := by
  dsimp only [t174897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195568_ok,t195569_ok,t195570_ok]
  decide +kernel
def t174896 : CertTree := (.conflictDup 4 6 7 9)
theorem t174896_ok : checkTreeNode 12 85 13 [1,4,0,7,9,12,3,10,11,6,2] [] [] t174896 = true := by
  decide +kernel
def t174895 : CertTree := (.conflictDup 2 4 8 11)
theorem t174895_ok : checkTreeNode 12 85 13 [1,4,12,7,9,0,3,10,11,6,2] [] [] t174895 = true := by
  decide +kernel
def t174894 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t174894_ok : checkTreeNode 12 85 13 [1,4,0,7,9,0,3,10,11,6,2] [12] [] t174894 = true := by
  decide +kernel
def t174893 : CertTree := (.conflictDup 4 6 8 11)
theorem t174893_ok : checkTreeNode 12 85 13 [1,4,0,7,9,11,3,10,12,6,2] [] [] t174893 = true := by
  decide +kernel
def t174892 : CertTree := (.conflictDup 0 4 5 8)
theorem t174892_ok : checkTreeNode 12 85 13 [1,4,12,7,9,11,3,10,0,6,2] [] [] t174892 = true := by
  decide +kernel
def t174891 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t174891_ok : checkTreeNode 12 85 13 [1,4,0,7,9,11,3,10,0,6,2] [12] [] t174891 = true := by
  decide +kernel
def t174890 : CertTree := (.conflictDup 3 7 7 10)
theorem t174890_ok : checkTreeNode 12 85 13 [1,4,0,7,9,10,3,11,12,6,2] [] [] t174890 = true := by
  decide +kernel
def t174889 : CertTree := (.conflictDup 0 4 5 8)
theorem t174889_ok : checkTreeNode 12 85 13 [1,4,12,7,9,10,3,11,0,6,2] [] [] t174889 = true := by
  decide +kernel
def t174888 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t174888_ok : checkTreeNode 12 85 13 [1,4,0,7,9,10,3,11,0,6,2] [12] [] t174888 = true := by
  decide +kernel
def t141272 : CertTree := (.dual 10000 [(741,p 0x44f24418820c2),(740,p 0x3cd24418820c2),(371,p 0x3c91c318818c2)] [])
theorem t141272_ok : checkTreeNode 12 85 12 [1,4,0,0,0,7,3,11,9,6,2] [] [] t141272 = true := by
  decide +kernel
def t141271 : CertTree := (.branch false t174962 [(2,t174963),(3,t174964),(7,t174965)])
theorem t141271_ok : checkTreeNode 12 85 12 [1,4,0,0,11,7,3,0,9,6,2] [] [] t141271 = true := by
  dsimp only [t141271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174962_ok,t174963_ok,t174964_ok,t174965_ok]
  decide +kernel
def t141270 : CertTree := (.branch false t174958 [(2,t174959),(4,t174960),(7,t174961)])
theorem t141270_ok : checkTreeNode 12 85 12 [1,4,0,11,0,7,3,0,9,6,2] [] [] t141270 = true := by
  dsimp only [t141270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174958_ok,t174959_ok,t174960_ok,t174961_ok]
  decide +kernel
def t141269 : CertTree := (.conflictDup 1 3 8 10)
theorem t141269_ok : checkTreeNode 12 85 12 [1,4,11,0,0,7,3,0,9,6,2] [] [] t141269 = true := by
  decide +kernel
def t141268 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t141268_ok : checkTreeNode 12 85 12 [1,4,0,0,0,7,3,0,9,6,2] [11] [] t141268 = true := by
  decide +kernel
def t141267 : CertTree := (.conflictDup 4 7 8 11)
theorem t141267_ok : checkTreeNode 12 85 12 [1,4,0,0,9,7,3,0,11,6,2] [] [] t141267 = true := by
  decide +kernel
def t141266 : CertTree := (.branch false t174954 [(2,t174955),(3,t174956),(8,t174957)])
theorem t141266_ok : checkTreeNode 12 85 12 [1,4,0,0,9,7,3,11,0,6,2] [] [] t141266 = true := by
  dsimp only [t141266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174954_ok,t174955_ok,t174956_ok,t174957_ok]
  decide +kernel
def t141265 : CertTree := (.branch false t174950 [(2,t174951),(7,t174952),(8,t174953)])
theorem t141265_ok : checkTreeNode 12 85 12 [1,4,0,11,9,7,3,0,0,6,2] [] [] t141265 = true := by
  dsimp only [t141265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174950_ok,t174951_ok,t174952_ok,t174953_ok]
  decide +kernel
def t141264 : CertTree := (.conflictDup 0 3 4 6)
theorem t141264_ok : checkTreeNode 12 85 12 [1,4,11,0,9,7,3,0,0,6,2] [] [] t141264 = true := by
  decide +kernel
def t141263 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t141263_ok : checkTreeNode 12 85 12 [1,4,0,0,9,7,3,0,0,6,2] [11] [] t141263 = true := by
  decide +kernel
def t141262 : CertTree := (.branch false t174946 [(2,t174947),(4,t174948),(7,t174949)])
theorem t141262_ok : checkTreeNode 12 85 12 [1,4,0,9,0,7,3,0,11,6,2] [] [] t141262 = true := by
  dsimp only [t141262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174946_ok,t174947_ok,t174948_ok,t174949_ok]
  decide +kernel
def t141261 : CertTree := (.branch false t174942 [(2,t174943),(4,t174944),(8,t174945)])
theorem t141261_ok : checkTreeNode 12 85 12 [1,4,0,9,0,7,3,11,0,6,2] [] [] t141261 = true := by
  dsimp only [t141261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174942_ok,t174943_ok,t174944_ok,t174945_ok]
  decide +kernel
def t141260 : CertTree := (.branch false t174938 [(2,t174939),(7,t174940),(8,t174941)])
theorem t141260_ok : checkTreeNode 12 85 12 [1,4,0,9,11,7,3,0,0,6,2] [] [] t141260 = true := by
  dsimp only [t141260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174938_ok,t174939_ok,t174940_ok,t174941_ok]
  decide +kernel
def t141259 : CertTree := (.branch false t174934 [(4,t174935),(7,t174936),(8,t174937)])
theorem t141259_ok : checkTreeNode 12 85 12 [1,4,11,9,0,7,3,0,0,6,2] [] [] t141259 = true := by
  dsimp only [t141259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174934_ok,t174935_ok,t174936_ok,t174937_ok]
  decide +kernel
def t141258 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141258_ok : checkTreeNode 12 85 12 [1,4,0,9,0,7,3,0,0,6,2] [11] [] t141258 = true := by
  decide +kernel
def t141257 : CertTree := (.dual 10001 [(1429,p 0xf24318818c2),(1428,p 0xb1c318818c2)] [])
theorem t141257_ok : checkTreeNode 12 85 12 [1,4,0,0,7,11,3,10,9,6,2] [] [] t141257 = true := by
  decide +kernel
def t141256 : CertTree := (.branch false t174931 [(2,t174932),(5,t174933)])
theorem t141256_ok : checkTreeNode 12 85 12 [1,4,0,11,7,0,3,10,9,6,2] [] [] t141256 = true := by
  dsimp only [t141256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174931_ok,t174932_ok,t174933_ok]
  decide +kernel
def t141255 : CertTree := (.conflictDup 1 3 8 10)
theorem t141255_ok : checkTreeNode 12 85 12 [1,4,11,0,7,0,3,10,9,6,2] [] [] t141255 = true := by
  decide +kernel
def t141254 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t141254_ok : checkTreeNode 12 85 12 [1,4,0,0,7,0,3,10,9,6,2] [11] [] t141254 = true := by
  decide +kernel
def t141253 : CertTree := (.conflictDup 4 6 8 11)
theorem t141253_ok : checkTreeNode 12 85 12 [1,4,0,0,7,11,3,9,10,6,2] [] [] t141253 = true := by
  decide +kernel
def t141252 : CertTree := (.conflictDup 3 5 8 11)
theorem t141252_ok : checkTreeNode 12 85 12 [1,4,0,11,7,0,3,9,10,6,2] [] [] t141252 = true := by
  decide +kernel
def t141251 : CertTree := (.conflictDup 0 3 8 10)
theorem t141251_ok : checkTreeNode 12 85 12 [1,4,11,0,7,0,3,9,10,6,2] [] [] t141251 = true := by
  decide +kernel
def t141250 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t141250_ok : checkTreeNode 12 85 12 [1,4,0,0,7,0,3,9,10,6,2] [11] [] t141250 = true := by
  decide +kernel
def t141249 : CertTree := (.conflictDup 4 6 8 10)
theorem t141249_ok : checkTreeNode 12 85 12 [1,4,0,0,7,10,3,9,11,6,2] [] [] t141249 = true := by
  decide +kernel
def t141248 : CertTree := (.advance 6 8 t174930)
theorem t141248_ok : checkTreeNode 12 85 12 [1,4,0,11,7,10,3,9,0,6,2] [] [] t141248 = true := by
  dsimp only [t141248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174930_ok]
  decide +kernel
def t141247 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t141247_ok : checkTreeNode 12 85 12 [1,4,11,0,7,10,3,9,0,6,2] [] [] t141247 = true := by
  decide +kernel
def t141246 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t141246_ok : checkTreeNode 12 85 12 [1,4,0,0,7,10,3,9,0,6,2] [11] [] t141246 = true := by
  decide +kernel
def t141245 : CertTree := (.conflictDup 3 5 8 10)
theorem t141245_ok : checkTreeNode 12 85 12 [1,4,0,10,7,0,3,9,11,6,2] [] [] t141245 = true := by
  decide +kernel
def t141244 : CertTree := (.advance 6 8 t174929)
theorem t141244_ok : checkTreeNode 12 85 12 [1,4,0,10,7,11,3,9,0,6,2] [] [] t141244 = true := by
  dsimp only [t141244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174929_ok]
  decide +kernel
def t141243 : CertTree := (.advance 6 8 t174928)
theorem t141243_ok : checkTreeNode 12 85 12 [1,4,11,10,7,0,3,9,0,6,2] [] [] t141243 = true := by
  dsimp only [t141243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174928_ok]
  decide +kernel
def t141242 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t141242_ok : checkTreeNode 12 85 12 [1,4,0,10,7,0,3,9,0,6,2] [11] [] t141242 = true := by
  decide +kernel
def t141241 : CertTree := (.advance 6 8 t174927)
theorem t141241_ok : checkTreeNode 12 85 12 [1,4,10,0,7,0,3,9,11,6,2] [] [] t141241 = true := by
  dsimp only [t141241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174927_ok]
  decide +kernel
def t141240 : CertTree := (.conflictDup 1 3 5 7)
theorem t141240_ok : checkTreeNode 12 85 12 [1,4,10,0,7,11,3,9,0,6,2] [] [] t141240 = true := by
  decide +kernel
def t141239 : CertTree := (.advance 6 8 t174926)
theorem t141239_ok : checkTreeNode 12 85 12 [1,4,10,11,7,0,3,9,0,6,2] [] [] t141239 = true := by
  dsimp only [t141239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174926_ok]
  decide +kernel
def t141238 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t141238_ok : checkTreeNode 12 85 12 [1,4,10,0,7,0,3,9,0,6,2] [11] [] t141238 = true := by
  decide +kernel
def t141237 : CertTree := (.conflictDup 4 7 8 11)
theorem t141237_ok : checkTreeNode 12 85 12 [1,4,0,0,7,9,3,10,11,6,2] [] [] t141237 = true := by
  decide +kernel
def t141236 : CertTree := (.advance 5 7 t174925)
theorem t141236_ok : checkTreeNode 12 85 12 [1,4,0,11,7,9,3,10,0,6,2] [] [] t141236 = true := by
  dsimp only [t141236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174925_ok]
  decide +kernel
def t141235 : CertTree := (.conflictDup 0 3 4 6)
theorem t141235_ok : checkTreeNode 12 85 12 [1,4,11,0,7,9,3,10,0,6,2] [] [] t141235 = true := by
  decide +kernel
def t141234 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t141234_ok : checkTreeNode 12 85 12 [1,4,0,0,7,9,3,10,0,6,2] [11] [] t141234 = true := by
  decide +kernel
def t141233 : CertTree := (.conflictDup 4 7 8 11)
theorem t141233_ok : checkTreeNode 12 85 12 [1,4,0,10,7,9,3,0,11,6,2] [] [] t141233 = true := by
  decide +kernel
def t141232 : CertTree := (.advance 5 7 t174924)
theorem t141232_ok : checkTreeNode 12 85 12 [1,4,0,10,7,9,3,11,0,6,2] [] [] t141232 = true := by
  dsimp only [t141232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174924_ok]
  decide +kernel
def t141231 : CertTree := (.conflictDup 0 3 4 6)
theorem t141231_ok : checkTreeNode 12 85 12 [1,4,11,10,7,9,3,0,0,6,2] [] [] t141231 = true := by
  decide +kernel
def t141230 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t141230_ok : checkTreeNode 12 85 12 [1,4,0,10,7,9,3,0,0,6,2] [11] [] t141230 = true := by
  decide +kernel
def t141229 : CertTree := (.conflictDup 4 7 8 11)
theorem t141229_ok : checkTreeNode 12 85 12 [1,4,10,0,7,9,3,0,11,6,2] [] [] t141229 = true := by
  decide +kernel
def t141228 : CertTree := (.conflictDup 1 3 6 8)
theorem t141228_ok : checkTreeNode 12 85 12 [1,4,10,0,7,9,3,11,0,6,2] [] [] t141228 = true := by
  decide +kernel
def t141227 : CertTree := (.dual 2 [(1,p 0xaa2420e)] [])
theorem t141227_ok : checkTreeNode 12 85 12 [1,4,10,11,7,9,3,0,0,6,2] [] [] t141227 = true := by
  decide +kernel
def t141226 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t141226_ok : checkTreeNode 12 85 12 [1,4,10,0,7,9,3,0,0,6,2] [11] [] t141226 = true := by
  decide +kernel
def t141225 : CertTree := (.branch false t174921 [(2,t174922),(5,t174923)])
theorem t141225_ok : checkTreeNode 12 85 12 [1,4,0,9,7,0,3,10,11,6,2] [] [] t141225 = true := by
  dsimp only [t141225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174921_ok,t174922_ok,t174923_ok]
  decide +kernel
def t141224 : CertTree := (.branch false t174918 [(2,t174919),(8,t174920)])
theorem t141224_ok : checkTreeNode 12 85 12 [1,4,0,9,7,11,3,10,0,6,2] [] [] t141224 = true := by
  dsimp only [t141224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174918_ok,t174919_ok,t174920_ok]
  decide +kernel
def t141223 : CertTree := (.conflictDup 0 3 3 5)
theorem t141223_ok : checkTreeNode 12 85 12 [1,4,11,9,7,0,3,10,0,6,2] [] [] t141223 = true := by
  decide +kernel
def t141222 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t141222_ok : checkTreeNode 12 85 12 [1,4,0,9,7,0,3,10,0,6,2] [11] [] t141222 = true := by
  decide +kernel
def t141221 : CertTree := (.conflictDup 4 6 8 10)
theorem t141221_ok : checkTreeNode 12 85 12 [1,4,0,9,7,10,3,0,11,6,2] [] [] t141221 = true := by
  decide +kernel
def t141220 : CertTree := (.branch false t174915 [(2,t174916),(8,t174917)])
theorem t141220_ok : checkTreeNode 12 85 12 [1,4,0,9,7,10,3,11,0,6,2] [] [] t141220 = true := by
  dsimp only [t141220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174915_ok,t174916_ok,t174917_ok]
  decide +kernel
def t141219 : CertTree := (.conflictDup 2 4 4 7)
theorem t141219_ok : checkTreeNode 12 85 12 [1,4,11,9,7,10,3,0,0,6,2] [] [] t141219 = true := by
  decide +kernel
def t141218 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t141218_ok : checkTreeNode 12 85 12 [1,4,0,9,7,10,3,0,0,6,2] [11] [] t141218 = true := by
  decide +kernel
def t141217 : CertTree := (.conflictDup 2 4 8 11)
theorem t141217_ok : checkTreeNode 12 85 12 [1,4,10,9,7,0,3,0,11,6,2] [] [] t141217 = true := by
  decide +kernel
def t141216 : CertTree := (.conflictDup 1 3 6 8)
theorem t141216_ok : checkTreeNode 12 85 12 [1,4,10,9,7,0,3,11,0,6,2] [] [] t141216 = true := by
  decide +kernel
def t141215 : CertTree := (.conflictDup 1 3 5 7)
theorem t141215_ok : checkTreeNode 12 85 12 [1,4,10,9,7,11,3,0,0,6,2] [] [] t141215 = true := by
  decide +kernel
def t141214 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t141214_ok : checkTreeNode 12 85 12 [1,4,10,9,7,0,3,0,0,6,2] [11] [] t141214 = true := by
  decide +kernel
def t141213 : CertTree := (.conflictDup 0 3 6 8)
theorem t141213_ok : checkTreeNode 12 85 12 [1,4,9,0,7,0,3,11,10,6,2] [] [] t141213 = true := by
  decide +kernel
def t141212 : CertTree := (.conflictDup 4 6 8 11)
theorem t141212_ok : checkTreeNode 12 85 12 [1,4,9,0,7,11,3,0,10,6,2] [] [] t141212 = true := by
  decide +kernel
def t141211 : CertTree := (.conflictDup 3 5 8 11)
theorem t141211_ok : checkTreeNode 12 85 12 [1,4,9,11,7,0,3,0,10,6,2] [] [] t141211 = true := by
  decide +kernel
def t141210 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t141210_ok : checkTreeNode 12 85 12 [1,4,9,0,7,0,3,0,10,6,2] [11] [] t141210 = true := by
  decide +kernel
def t141209 : CertTree := (.conflictDup 2 4 8 11)
theorem t141209_ok : checkTreeNode 12 85 12 [1,4,9,10,7,0,3,0,11,6,2] [] [] t141209 = true := by
  decide +kernel
def t141208 : CertTree := (.conflictDup 0 3 6 8)
theorem t141208_ok : checkTreeNode 12 85 12 [1,4,9,10,7,0,3,11,0,6,2] [] [] t141208 = true := by
  decide +kernel
def t141207 : CertTree := (.conflictDup 0 3 5 7)
theorem t141207_ok : checkTreeNode 12 85 12 [1,4,9,10,7,11,3,0,0,6,2] [] [] t141207 = true := by
  decide +kernel
def t141206 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t141206_ok : checkTreeNode 12 85 12 [1,4,9,10,7,0,3,0,0,6,2] [11] [] t141206 = true := by
  decide +kernel
def t141205 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t141205_ok : checkTreeNode 12 85 12 [1,4,0,7,0,11,3,10,9,6,2] [] [] t141205 = true := by
  decide +kernel
def t141204 : CertTree := (.branch false t174912 [(2,t174913),(5,t174914)])
theorem t141204_ok : checkTreeNode 12 85 12 [1,4,0,7,11,0,3,10,9,6,2] [] [] t141204 = true := by
  dsimp only [t141204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174912_ok,t174913_ok,t174914_ok]
  decide +kernel
def t141203 : CertTree := (.conflictDup 1 3 8 10)
theorem t141203_ok : checkTreeNode 12 85 12 [1,4,11,7,0,0,3,10,9,6,2] [] [] t141203 = true := by
  decide +kernel
def t141202 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t141202_ok : checkTreeNode 12 85 12 [1,4,0,7,0,0,3,10,9,6,2] [11] [] t141202 = true := by
  decide +kernel
def t141201 : CertTree := (.branch false t174909 [(2,t174910),(4,t174911)])
theorem t141201_ok : checkTreeNode 12 85 12 [1,4,0,7,0,10,3,11,9,6,2] [] [] t141201 = true := by
  dsimp only [t141201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174909_ok,t174910_ok,t174911_ok]
  decide +kernel
def t141200 : CertTree := (.branch false t174906 [(2,t174907),(7,t174908)])
theorem t141200_ok : checkTreeNode 12 85 12 [1,4,0,7,11,10,3,0,9,6,2] [] [] t141200 = true := by
  dsimp only [t141200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174906_ok,t174907_ok,t174908_ok]
  decide +kernel
def t141199 : CertTree := (.conflictDup 1 3 8 10)
theorem t141199_ok : checkTreeNode 12 85 12 [1,4,11,7,0,10,3,0,9,6,2] [] [] t141199 = true := by
  decide +kernel
def t141198 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141198_ok : checkTreeNode 12 85 12 [1,4,0,7,0,10,3,0,9,6,2] [11] [] t141198 = true := by
  decide +kernel
def t141197 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t141197_ok : checkTreeNode 12 85 12 [1,4,0,7,0,11,3,9,10,6,2] [] [] t141197 = true := by
  decide +kernel
def t141196 : CertTree := (.conflictDup 3 5 8 11)
theorem t141196_ok : checkTreeNode 12 85 12 [1,4,0,7,11,0,3,9,10,6,2] [] [] t141196 = true := by
  decide +kernel
def t141195 : CertTree := (.conflictDup 2 4 8 11)
theorem t141195_ok : checkTreeNode 12 85 12 [1,4,11,7,0,0,3,9,10,6,2] [] [] t141195 = true := by
  decide +kernel
def t141194 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t141194_ok : checkTreeNode 12 85 12 [1,4,0,7,0,0,3,9,10,6,2] [11] [] t141194 = true := by
  decide +kernel
def t141193 : CertTree := (.advance 6 8 t174905)
theorem t141193_ok : checkTreeNode 12 85 12 [1,4,0,7,0,10,3,9,11,6,2] [] [] t141193 = true := by
  dsimp only [t141193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174905_ok]
  decide +kernel
def t141192 : CertTree := (.advance 6 8 t174904)
theorem t141192_ok : checkTreeNode 12 85 12 [1,4,0,7,11,10,3,9,0,6,2] [] [] t141192 = true := by
  dsimp only [t141192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174904_ok]
  decide +kernel
def t141191 : CertTree := (.conflictDup 1 4 5 8)
theorem t141191_ok : checkTreeNode 12 85 12 [1,4,11,7,0,10,3,9,0,6,2] [] [] t141191 = true := by
  decide +kernel
def t141190 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t141190_ok : checkTreeNode 12 85 12 [1,4,0,7,0,10,3,9,0,6,2] [11] [] t141190 = true := by
  decide +kernel
def t141189 : CertTree := (.conflictDup 3 5 8 10)
theorem t141189_ok : checkTreeNode 12 85 12 [1,4,0,7,10,0,3,9,11,6,2] [] [] t141189 = true := by
  decide +kernel
def t141188 : CertTree := (.advance 6 8 t174903)
theorem t141188_ok : checkTreeNode 12 85 12 [1,4,0,7,10,11,3,9,0,6,2] [] [] t141188 = true := by
  dsimp only [t141188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174903_ok]
  decide +kernel
def t141187 : CertTree := (.advance 6 8 t174902)
theorem t141187_ok : checkTreeNode 12 85 12 [1,4,11,7,10,0,3,9,0,6,2] [] [] t141187 = true := by
  dsimp only [t141187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174902_ok]
  decide +kernel
def t141186 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t141186_ok : checkTreeNode 12 85 12 [1,4,0,7,10,0,3,9,0,6,2] [11] [] t141186 = true := by
  decide +kernel
def t141185 : CertTree := (.conflictDup 2 4 8 10)
theorem t141185_ok : checkTreeNode 12 85 12 [1,4,10,7,0,0,3,9,11,6,2] [] [] t141185 = true := by
  decide +kernel
def t141184 : CertTree := (.conflictDup 1 3 5 7)
theorem t141184_ok : checkTreeNode 12 85 12 [1,4,10,7,0,11,3,9,0,6,2] [] [] t141184 = true := by
  decide +kernel
def t141183 : CertTree := (.advance 6 8 t174901)
theorem t141183_ok : checkTreeNode 12 85 12 [1,4,10,7,11,0,3,9,0,6,2] [] [] t141183 = true := by
  dsimp only [t141183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174901_ok]
  decide +kernel
def t141182 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t141182_ok : checkTreeNode 12 85 12 [1,4,10,7,0,0,3,9,0,6,2] [11] [] t141182 = true := by
  decide +kernel
def t141181 : CertTree := (.advance 5 7 t174900)
theorem t141181_ok : checkTreeNode 12 85 12 [1,4,0,7,0,9,3,11,10,6,2] [] [] t141181 = true := by
  dsimp only [t141181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174900_ok]
  decide +kernel
def t141180 : CertTree := (.conflictDup 3 5 8 11)
theorem t141180_ok : checkTreeNode 12 85 12 [1,4,0,7,11,9,3,0,10,6,2] [] [] t141180 = true := by
  decide +kernel
def t141179 : CertTree := (.conflictDup 2 4 8 11)
theorem t141179_ok : checkTreeNode 12 85 12 [1,4,11,7,0,9,3,0,10,6,2] [] [] t141179 = true := by
  decide +kernel
def t141178 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141178_ok : checkTreeNode 12 85 12 [1,4,0,7,0,9,3,0,10,6,2] [11] [] t141178 = true := by
  decide +kernel
def t141177 : CertTree := (.advance 5 7 t174899)
theorem t141177_ok : checkTreeNode 12 85 12 [1,4,0,7,0,9,3,10,11,6,2] [] [] t141177 = true := by
  dsimp only [t141177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174899_ok]
  decide +kernel
def t141176 : CertTree := (.advance 5 7 t174898)
theorem t141176_ok : checkTreeNode 12 85 12 [1,4,0,7,11,9,3,10,0,6,2] [] [] t141176 = true := by
  dsimp only [t141176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174898_ok]
  decide +kernel
def t141175 : CertTree := (.conflictDup 1 4 5 8)
theorem t141175_ok : checkTreeNode 12 85 12 [1,4,11,7,0,9,3,10,0,6,2] [] [] t141175 = true := by
  decide +kernel
def t141174 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t141174_ok : checkTreeNode 12 85 12 [1,4,0,7,0,9,3,10,0,6,2] [11] [] t141174 = true := by
  decide +kernel
def t141173 : CertTree := (.conflictDup 4 6 8 11)
theorem t141173_ok : checkTreeNode 12 85 12 [1,4,0,7,10,9,3,0,11,6,2] [] [] t141173 = true := by
  decide +kernel
def t141172 : CertTree := (.advance 5 7 t174897)
theorem t141172_ok : checkTreeNode 12 85 12 [1,4,0,7,10,9,3,11,0,6,2] [] [] t141172 = true := by
  dsimp only [t141172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174897_ok]
  decide +kernel
def t141171 : CertTree := (.conflictDup 1 4 4 7)
theorem t141171_ok : checkTreeNode 12 85 12 [1,4,11,7,10,9,3,0,0,6,2] [] [] t141171 = true := by
  decide +kernel
def t141170 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t141170_ok : checkTreeNode 12 85 12 [1,4,0,7,10,9,3,0,0,6,2] [11] [] t141170 = true := by
  decide +kernel
def t141169 : CertTree := (.conflictDup 2 4 8 10)
theorem t141169_ok : checkTreeNode 12 85 12 [1,4,10,7,0,9,3,0,11,6,2] [] [] t141169 = true := by
  decide +kernel
def t141168 : CertTree := (.conflictDup 1 3 6 8)
theorem t141168_ok : checkTreeNode 12 85 12 [1,4,10,7,0,9,3,11,0,6,2] [] [] t141168 = true := by
  decide +kernel
def t141167 : CertTree := (.dual 2 [(1,p 0xaa2420e)] [])
theorem t141167_ok : checkTreeNode 12 85 12 [1,4,10,7,11,9,3,0,0,6,2] [] [] t141167 = true := by
  decide +kernel
def t141166 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t141166_ok : checkTreeNode 12 85 12 [1,4,10,7,0,9,3,0,0,6,2] [11] [] t141166 = true := by
  decide +kernel
def t141165 : CertTree := (.branch false t174894 [(2,t174895),(5,t174896)])
theorem t141165_ok : checkTreeNode 12 85 12 [1,4,0,7,9,0,3,10,11,6,2] [] [] t141165 = true := by
  dsimp only [t141165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174894_ok,t174895_ok,t174896_ok]
  decide +kernel
def t141164 : CertTree := (.branch false t174891 [(2,t174892),(8,t174893)])
theorem t141164_ok : checkTreeNode 12 85 12 [1,4,0,7,9,11,3,10,0,6,2] [] [] t141164 = true := by
  dsimp only [t141164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174891_ok,t174892_ok,t174893_ok]
  decide +kernel
def t141163 : CertTree := (.conflictDup 0 3 3 5)
theorem t141163_ok : checkTreeNode 12 85 12 [1,4,11,7,9,0,3,10,0,6,2] [] [] t141163 = true := by
  decide +kernel
def t141162 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t141162_ok : checkTreeNode 12 85 12 [1,4,0,7,9,0,3,10,0,6,2] [11] [] t141162 = true := by
  decide +kernel
def t141161 : CertTree := (.conflictDup 4 6 8 11)
theorem t141161_ok : checkTreeNode 12 85 12 [1,4,0,7,9,10,3,0,11,6,2] [] [] t141161 = true := by
  decide +kernel
def t141160 : CertTree := (.branch false t174888 [(2,t174889),(8,t174890)])
theorem t141160_ok : checkTreeNode 12 85 12 [1,4,0,7,9,10,3,11,0,6,2] [] [] t141160 = true := by
  dsimp only [t141160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174888_ok,t174889_ok,t174890_ok]
  decide +kernel
def t141159 : CertTree := (.conflictDup 1 4 4 7)
theorem t141159_ok : checkTreeNode 12 85 12 [1,4,11,7,9,10,3,0,0,6,2] [] [] t141159 = true := by
  decide +kernel
def t141158 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t141158_ok : checkTreeNode 12 85 12 [1,4,0,7,9,10,3,0,0,6,2] [11] [] t141158 = true := by
  decide +kernel
def t141157 : CertTree := (.conflictDup 2 4 8 10)
theorem t141157_ok : checkTreeNode 12 85 12 [1,4,10,7,9,0,3,0,11,6,2] [] [] t141157 = true := by
  decide +kernel
def t141156 : CertTree := (.conflictDup 1 3 6 8)
theorem t141156_ok : checkTreeNode 12 85 12 [1,4,10,7,9,0,3,11,0,6,2] [] [] t141156 = true := by
  decide +kernel
def t141155 : CertTree := (.conflictDup 1 3 5 7)
theorem t141155_ok : checkTreeNode 12 85 12 [1,4,10,7,9,11,3,0,0,6,2] [] [] t141155 = true := by
  decide +kernel
def t141154 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t141154_ok : checkTreeNode 12 85 12 [1,4,10,7,9,0,3,0,0,6,2] [11] [] t141154 = true := by
  decide +kernel
def t102274 : CertTree := (.branch false t141268 [(2,t141269),(3,t141270),(4,t141271),(7,t141272)])
theorem t102274_ok : checkTreeNode 12 85 11 [1,4,0,0,0,7,3,0,9,6,2] [] [] t102274 = true := by
  dsimp only [t102274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141268_ok,t141269_ok,t141270_ok,t141271_ok,t141272_ok]
  decide +kernel
def t102273 : CertTree := (.branch false t141263 [(2,t141264),(3,t141265),(7,t141266),(8,t141267)])
theorem t102273_ok : checkTreeNode 12 85 11 [1,4,0,0,9,7,3,0,0,6,2] [] [] t102273 = true := by
  dsimp only [t102273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141263_ok,t141264_ok,t141265_ok,t141266_ok,t141267_ok]
  decide +kernel
def t102272 : CertTree := (.branch false t141258 [(2,t141259),(4,t141260),(7,t141261),(8,t141262)])
theorem t102272_ok : checkTreeNode 12 85 11 [1,4,0,9,0,7,3,0,0,6,2] [] [] t102272 = true := by
  dsimp only [t102272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141258_ok,t141259_ok,t141260_ok,t141261_ok,t141262_ok]
  decide +kernel
def t102271 : CertTree := (.branch false t141254 [(2,t141255),(3,t141256),(5,t141257)])
theorem t102271_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,3,10,9,6,2] [] [] t102271 = true := by
  dsimp only [t102271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141254_ok,t141255_ok,t141256_ok,t141257_ok]
  decide +kernel
def t102270 : CertTree := (.conflictDup 4 6 8 11)
theorem t102270_ok : checkTreeNode 12 85 11 [1,4,0,0,7,10,3,0,9,6,2] [] [] t102270 = true := by
  decide +kernel
def t102269 : CertTree := (.conflictDup 3 5 8 11)
theorem t102269_ok : checkTreeNode 12 85 11 [1,4,0,10,7,0,3,0,9,6,2] [] [] t102269 = true := by
  decide +kernel
def t102268 : CertTree := (.conflictDup 0 3 8 10)
theorem t102268_ok : checkTreeNode 12 85 11 [1,4,10,0,7,0,3,0,9,6,2] [] [] t102268 = true := by
  decide +kernel
def t102267 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t102267_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,3,0,9,6,2] [10] [] t102267 = true := by
  decide +kernel
def t102266 : CertTree := (.branch false t141250 [(2,t141251),(3,t141252),(5,t141253)])
theorem t102266_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,3,9,10,6,2] [] [] t102266 = true := by
  dsimp only [t102266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141250_ok,t141251_ok,t141252_ok,t141253_ok]
  decide +kernel
def t102265 : CertTree := (.branch false t141246 [(2,t141247),(3,t141248),(8,t141249)])
theorem t102265_ok : checkTreeNode 12 85 11 [1,4,0,0,7,10,3,9,0,6,2] [] [] t102265 = true := by
  dsimp only [t102265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141246_ok,t141247_ok,t141248_ok,t141249_ok]
  decide +kernel
def t102264 : CertTree := (.branch false t141242 [(2,t141243),(5,t141244),(8,t141245)])
theorem t102264_ok : checkTreeNode 12 85 11 [1,4,0,10,7,0,3,9,0,6,2] [] [] t102264 = true := by
  dsimp only [t102264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141242_ok,t141243_ok,t141244_ok,t141245_ok]
  decide +kernel
def t102263 : CertTree := (.branch false t141238 [(3,t141239),(5,t141240),(8,t141241)])
theorem t102263_ok : checkTreeNode 12 85 11 [1,4,10,0,7,0,3,9,0,6,2] [] [] t102263 = true := by
  dsimp only [t102263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141238_ok,t141239_ok,t141240_ok,t141241_ok]
  decide +kernel
def t102262 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t102262_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,3,9,0,6,2] [10] [] t102262 = true := by
  decide +kernel
def t102261 : CertTree := (.conflictDup 4 6 8 10)
theorem t102261_ok : checkTreeNode 12 85 11 [1,4,0,0,7,9,3,0,10,6,2] [] [] t102261 = true := by
  decide +kernel
def t102260 : CertTree := (.branch false t141234 [(2,t141235),(3,t141236),(8,t141237)])
theorem t102260_ok : checkTreeNode 12 85 11 [1,4,0,0,7,9,3,10,0,6,2] [] [] t102260 = true := by
  dsimp only [t102260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141234_ok,t141235_ok,t141236_ok,t141237_ok]
  decide +kernel
def t102259 : CertTree := (.branch false t141230 [(2,t141231),(7,t141232),(8,t141233)])
theorem t102259_ok : checkTreeNode 12 85 11 [1,4,0,10,7,9,3,0,0,6,2] [] [] t102259 = true := by
  dsimp only [t102259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141230_ok,t141231_ok,t141232_ok,t141233_ok]
  decide +kernel
def t102258 : CertTree := (.branch false t141226 [(3,t141227),(7,t141228),(8,t141229)])
theorem t102258_ok : checkTreeNode 12 85 11 [1,4,10,0,7,9,3,0,0,6,2] [] [] t102258 = true := by
  dsimp only [t102258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141226_ok,t141227_ok,t141228_ok,t141229_ok]
  decide +kernel
def t102257 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t102257_ok : checkTreeNode 12 85 11 [1,4,0,0,7,9,3,0,0,6,2] [10] [] t102257 = true := by
  decide +kernel
def t102256 : CertTree := (.conflictDup 3 5 8 10)
theorem t102256_ok : checkTreeNode 12 85 11 [1,4,0,9,7,0,3,0,10,6,2] [] [] t102256 = true := by
  decide +kernel
def t102255 : CertTree := (.branch false t141222 [(2,t141223),(5,t141224),(8,t141225)])
theorem t102255_ok : checkTreeNode 12 85 11 [1,4,0,9,7,0,3,10,0,6,2] [] [] t102255 = true := by
  dsimp only [t102255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141222_ok,t141223_ok,t141224_ok,t141225_ok]
  decide +kernel
def t102254 : CertTree := (.branch false t141218 [(2,t141219),(7,t141220),(8,t141221)])
theorem t102254_ok : checkTreeNode 12 85 11 [1,4,0,9,7,10,3,0,0,6,2] [] [] t102254 = true := by
  dsimp only [t102254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141218_ok,t141219_ok,t141220_ok,t141221_ok]
  decide +kernel
def t102253 : CertTree := (.branch false t141214 [(5,t141215),(7,t141216),(8,t141217)])
theorem t102253_ok : checkTreeNode 12 85 11 [1,4,10,9,7,0,3,0,0,6,2] [] [] t102253 = true := by
  dsimp only [t102253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141214_ok,t141215_ok,t141216_ok,t141217_ok]
  decide +kernel
def t102252 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t102252_ok : checkTreeNode 12 85 11 [1,4,0,9,7,0,3,0,0,6,2] [10] [] t102252 = true := by
  decide +kernel
def t102251 : CertTree := (.branch false t141210 [(3,t141211),(5,t141212),(7,t141213)])
theorem t102251_ok : checkTreeNode 12 85 11 [1,4,9,0,7,0,3,0,10,6,2] [] [] t102251 = true := by
  dsimp only [t102251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141210_ok,t141211_ok,t141212_ok,t141213_ok]
  decide +kernel
def t102250 : CertTree := (.conflictDup 1 3 6 8)
theorem t102250_ok : checkTreeNode 12 85 11 [1,4,9,0,7,0,3,10,0,6,2] [] [] t102250 = true := by
  decide +kernel
def t102249 : CertTree := (.conflictDup 1 3 5 7)
theorem t102249_ok : checkTreeNode 12 85 11 [1,4,9,0,7,10,3,0,0,6,2] [] [] t102249 = true := by
  decide +kernel
def t102248 : CertTree := (.branch false t141206 [(5,t141207),(7,t141208),(8,t141209)])
theorem t102248_ok : checkTreeNode 12 85 11 [1,4,9,10,7,0,3,0,0,6,2] [] [] t102248 = true := by
  dsimp only [t102248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141206_ok,t141207_ok,t141208_ok,t141209_ok]
  decide +kernel
def t102247 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t102247_ok : checkTreeNode 12 85 11 [1,4,9,0,7,0,3,0,0,6,2] [10] [] t102247 = true := by
  decide +kernel
def t102246 : CertTree := (.branch false t141202 [(2,t141203),(4,t141204),(5,t141205)])
theorem t102246_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,3,10,9,6,2] [] [] t102246 = true := by
  dsimp only [t102246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141202_ok,t141203_ok,t141204_ok,t141205_ok]
  decide +kernel
def t102245 : CertTree := (.branch false t141198 [(2,t141199),(4,t141200),(7,t141201)])
theorem t102245_ok : checkTreeNode 12 85 11 [1,4,0,7,0,10,3,0,9,6,2] [] [] t102245 = true := by
  dsimp only [t102245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141198_ok,t141199_ok,t141200_ok,t141201_ok]
  decide +kernel
def t102244 : CertTree := (.conflictDup 3 5 8 11)
theorem t102244_ok : checkTreeNode 12 85 11 [1,4,0,7,10,0,3,0,9,6,2] [] [] t102244 = true := by
  decide +kernel
def t102243 : CertTree := (.conflictDup 2 4 8 11)
theorem t102243_ok : checkTreeNode 12 85 11 [1,4,10,7,0,0,3,0,9,6,2] [] [] t102243 = true := by
  decide +kernel
def t102242 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t102242_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,3,0,9,6,2] [10] [] t102242 = true := by
  decide +kernel
def t102241 : CertTree := (.branch false t141194 [(2,t141195),(4,t141196),(5,t141197)])
theorem t102241_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,3,9,10,6,2] [] [] t102241 = true := by
  dsimp only [t102241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141194_ok,t141195_ok,t141196_ok,t141197_ok]
  decide +kernel
def t102240 : CertTree := (.branch false t141190 [(2,t141191),(4,t141192),(8,t141193)])
theorem t102240_ok : checkTreeNode 12 85 11 [1,4,0,7,0,10,3,9,0,6,2] [] [] t102240 = true := by
  dsimp only [t102240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141190_ok,t141191_ok,t141192_ok,t141193_ok]
  decide +kernel
def t102239 : CertTree := (.branch false t141186 [(2,t141187),(5,t141188),(8,t141189)])
theorem t102239_ok : checkTreeNode 12 85 11 [1,4,0,7,10,0,3,9,0,6,2] [] [] t102239 = true := by
  dsimp only [t102239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141186_ok,t141187_ok,t141188_ok,t141189_ok]
  decide +kernel
def t102238 : CertTree := (.branch false t141182 [(4,t141183),(5,t141184),(8,t141185)])
theorem t102238_ok : checkTreeNode 12 85 11 [1,4,10,7,0,0,3,9,0,6,2] [] [] t102238 = true := by
  dsimp only [t102238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141182_ok,t141183_ok,t141184_ok,t141185_ok]
  decide +kernel
def t102237 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t102237_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,3,9,0,6,2] [10] [] t102237 = true := by
  decide +kernel
def t102236 : CertTree := (.branch false t141178 [(2,t141179),(4,t141180),(7,t141181)])
theorem t102236_ok : checkTreeNode 12 85 11 [1,4,0,7,0,9,3,0,10,6,2] [] [] t102236 = true := by
  dsimp only [t102236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141178_ok,t141179_ok,t141180_ok,t141181_ok]
  decide +kernel
def t102235 : CertTree := (.branch false t141174 [(2,t141175),(4,t141176),(8,t141177)])
theorem t102235_ok : checkTreeNode 12 85 11 [1,4,0,7,0,9,3,10,0,6,2] [] [] t102235 = true := by
  dsimp only [t102235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141174_ok,t141175_ok,t141176_ok,t141177_ok]
  decide +kernel
def t102234 : CertTree := (.branch false t141170 [(2,t141171),(7,t141172),(8,t141173)])
theorem t102234_ok : checkTreeNode 12 85 11 [1,4,0,7,10,9,3,0,0,6,2] [] [] t102234 = true := by
  dsimp only [t102234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141170_ok,t141171_ok,t141172_ok,t141173_ok]
  decide +kernel
def t102233 : CertTree := (.branch false t141166 [(4,t141167),(7,t141168),(8,t141169)])
theorem t102233_ok : checkTreeNode 12 85 11 [1,4,10,7,0,9,3,0,0,6,2] [] [] t102233 = true := by
  dsimp only [t102233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141166_ok,t141167_ok,t141168_ok,t141169_ok]
  decide +kernel
def t102232 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t102232_ok : checkTreeNode 12 85 11 [1,4,0,7,0,9,3,0,0,6,2] [10] [] t102232 = true := by
  decide +kernel
def t102231 : CertTree := (.conflictDup 3 5 8 10)
theorem t102231_ok : checkTreeNode 12 85 11 [1,4,0,7,9,0,3,0,10,6,2] [] [] t102231 = true := by
  decide +kernel
def t102230 : CertTree := (.branch false t141162 [(2,t141163),(5,t141164),(8,t141165)])
theorem t102230_ok : checkTreeNode 12 85 11 [1,4,0,7,9,0,3,10,0,6,2] [] [] t102230 = true := by
  dsimp only [t102230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141162_ok,t141163_ok,t141164_ok,t141165_ok]
  decide +kernel
def t102229 : CertTree := (.branch false t141158 [(2,t141159),(7,t141160),(8,t141161)])
theorem t102229_ok : checkTreeNode 12 85 11 [1,4,0,7,9,10,3,0,0,6,2] [] [] t102229 = true := by
  dsimp only [t102229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141158_ok,t141159_ok,t141160_ok,t141161_ok]
  decide +kernel
def t102228 : CertTree := (.branch false t141154 [(5,t141155),(7,t141156),(8,t141157)])
theorem t102228_ok : checkTreeNode 12 85 11 [1,4,10,7,9,0,3,0,0,6,2] [] [] t102228 = true := by
  dsimp only [t102228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141154_ok,t141155_ok,t141156_ok,t141157_ok]
  decide +kernel
def t102227 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t102227_ok : checkTreeNode 12 85 11 [1,4,0,7,9,0,3,0,0,6,2] [10] [] t102227 = true := by
  decide +kernel
def t64236 : CertTree := (.advance 5 7 t102274)
theorem t64236_ok : checkTreeNode 12 85 10 [1,4,0,0,0,7,3,0,9,6,2] [] [] t64236 = true := by
  dsimp only [t64236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102274_ok]
  decide +kernel
def t64235 : CertTree := (.dual 1 [(1,p 0x94a459218c6)] [])
theorem t64235_ok : checkTreeNode 12 85 10 [1,4,0,0,0,7,3,9,0,6,2] [] [] t64235 = true := by
  decide +kernel
def t64234 : CertTree := (.advance 5 7 t102273)
theorem t64234_ok : checkTreeNode 12 85 10 [1,4,0,0,9,7,3,0,0,6,2] [] [] t64234 = true := by
  dsimp only [t64234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102273_ok]
  decide +kernel
def t64233 : CertTree := (.advance 5 7 t102272)
theorem t64233_ok : checkTreeNode 12 85 10 [1,4,0,9,0,7,3,0,0,6,2] [] [] t64233 = true := by
  dsimp only [t64233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102272_ok]
  decide +kernel
def t64232 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t64232_ok : checkTreeNode 12 85 10 [1,4,9,0,0,7,3,0,0,6,2] [] [] t64232 = true := by
  decide +kernel
def t64231 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t64231_ok : checkTreeNode 12 85 10 [1,4,0,0,0,7,3,0,0,6,2] [9] [] t64231 = true := by
  decide +kernel
def t64230 : CertTree := (.branch false t102267 [(2,t102268),(3,t102269),(5,t102270),(7,t102271)])
theorem t64230_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,3,0,9,6,2] [] [] t64230 = true := by
  dsimp only [t64230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102267_ok,t102268_ok,t102269_ok,t102270_ok,t102271_ok]
  decide +kernel
def t64229 : CertTree := (.branch false t102262 [(2,t102263),(3,t102264),(5,t102265),(8,t102266)])
theorem t64229_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,3,9,0,6,2] [] [] t64229 = true := by
  dsimp only [t64229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102262_ok,t102263_ok,t102264_ok,t102265_ok,t102266_ok]
  decide +kernel
def t64228 : CertTree := (.branch false t102257 [(2,t102258),(3,t102259),(7,t102260),(8,t102261)])
theorem t64228_ok : checkTreeNode 12 85 10 [1,4,0,0,7,9,3,0,0,6,2] [] [] t64228 = true := by
  dsimp only [t64228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102257_ok,t102258_ok,t102259_ok,t102260_ok,t102261_ok]
  decide +kernel
def t64227 : CertTree := (.branch false t102252 [(2,t102253),(5,t102254),(7,t102255),(8,t102256)])
theorem t64227_ok : checkTreeNode 12 85 10 [1,4,0,9,7,0,3,0,0,6,2] [] [] t64227 = true := by
  dsimp only [t64227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102252_ok,t102253_ok,t102254_ok,t102255_ok,t102256_ok]
  decide +kernel
def t64226 : CertTree := (.branch false t102247 [(3,t102248),(5,t102249),(7,t102250),(8,t102251)])
theorem t64226_ok : checkTreeNode 12 85 10 [1,4,9,0,7,0,3,0,0,6,2] [] [] t64226 = true := by
  dsimp only [t64226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102247_ok,t102248_ok,t102249_ok,t102250_ok,t102251_ok]
  decide +kernel
def t64225 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t64225_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,3,0,0,6,2] [9] [] t64225 = true := by
  decide +kernel
def t64224 : CertTree := (.branch false t102242 [(2,t102243),(4,t102244),(5,t102245),(7,t102246)])
theorem t64224_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,3,0,9,6,2] [] [] t64224 = true := by
  dsimp only [t64224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102242_ok,t102243_ok,t102244_ok,t102245_ok,t102246_ok]
  decide +kernel
def t64223 : CertTree := (.branch false t102237 [(2,t102238),(4,t102239),(5,t102240),(8,t102241)])
theorem t64223_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,3,9,0,6,2] [] [] t64223 = true := by
  dsimp only [t64223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102237_ok,t102238_ok,t102239_ok,t102240_ok,t102241_ok]
  decide +kernel
def t64222 : CertTree := (.branch false t102232 [(2,t102233),(4,t102234),(7,t102235),(8,t102236)])
theorem t64222_ok : checkTreeNode 12 85 10 [1,4,0,7,0,9,3,0,0,6,2] [] [] t64222 = true := by
  dsimp only [t64222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102232_ok,t102233_ok,t102234_ok,t102235_ok,t102236_ok]
  decide +kernel
def t64221 : CertTree := (.branch false t102227 [(2,t102228),(5,t102229),(7,t102230),(8,t102231)])
theorem t64221_ok : checkTreeNode 12 85 10 [1,4,0,7,9,0,3,0,0,6,2] [] [] t64221 = true := by
  dsimp only [t64221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102227_ok,t102228_ok,t102229_ok,t102230_ok,t102231_ok]
  decide +kernel
def t64220 : CertTree := (.dual 4 [(1,p 0x1744841c7962948),(1,p 0x1344841c7962948)] [])
theorem t64220_ok : checkTreeNode 12 85 10 [1,4,9,7,0,0,3,0,0,6,2] [] [] t64220 = true := by
  decide +kernel
def t64219 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t64219_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,3,0,0,6,2] [9] [] t64219 = true := by
  decide +kernel
def t34324 : CertTree := (.branch false t64231 [(2,t64232),(3,t64233),(4,t64234),(7,t64235),(8,t64236)])
theorem t34324_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,3,0,0,6,2] [] [] t34324 = true := by
  dsimp only [t34324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64231_ok,t64232_ok,t64233_ok,t64234_ok,t64235_ok,t64236_ok]
  decide +kernel
def t34323 : CertTree := (.branch false t64225 [(2,t64226),(3,t64227),(5,t64228),(7,t64229),(8,t64230)])
theorem t34323_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,3,0,0,6,2] [] [] t34323 = true := by
  dsimp only [t34323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64225_ok,t64226_ok,t64227_ok,t64228_ok,t64229_ok,t64230_ok]
  decide +kernel
def t34322 : CertTree := (.branch false t64219 [(2,t64220),(4,t64221),(5,t64222),(7,t64223),(8,t64224)])
theorem t34322_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,3,0,0,6,2] [] [] t34322 = true := by
  dsimp only [t34322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64219_ok,t64220_ok,t64221_ok,t64222_ok,t64223_ok,t64224_ok]
  decide +kernel
def t17288 : CertTree := (.advance 9 11 t34324)
theorem t17288_ok : checkTreeNode 12 85 8 [1,4,0,0,0,7,3,0,0,6,2] [] [] t17288 = true := by
  dsimp only [t17288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34324_ok]
  decide +kernel
def t17287 : CertTree := (.advance 9 11 t34323)
theorem t17287_ok : checkTreeNode 12 85 8 [1,4,0,0,7,0,3,0,0,6,2] [] [] t17287 = true := by
  dsimp only [t17287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34323_ok]
  decide +kernel
def t17286 : CertTree := (.advance 9 11 t34322)
theorem t17286_ok : checkTreeNode 12 85 8 [1,4,0,7,0,0,3,0,0,6,2] [] [] t17286 = true := by
  dsimp only [t17286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34322_ok]
  decide +kernel
end Pure12L85
