import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t198645 : CertTree := (.conflictDup 3 5 7 9)
theorem t198645_ok : checkTreeNode 12 85 14 [2,1,0,9,8,12,7,13,4,6,5] [] [] t198645 = true := by
  decide +kernel
def t198644 : CertTree := (.dual 3 [(1,p 0x26420e)] [])
theorem t198644_ok : checkTreeNode 12 85 14 [2,1,13,9,8,12,7,0,4,6,5] [] [] t198644 = true := by
  decide +kernel
def t198643 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198643_ok : checkTreeNode 12 85 14 [2,1,0,9,8,12,7,0,4,6,5] [13] [] t198643 = true := by
  decide +kernel
def t198642 : CertTree := (.conflictDup 4 7 7 11)
theorem t198642_ok : checkTreeNode 12 85 14 [2,1,0,8,12,9,7,13,4,6,5] [] [] t198642 = true := by
  decide +kernel
def t198641 : CertTree := (.conflictDup 0 3 5 7)
theorem t198641_ok : checkTreeNode 12 85 14 [2,1,13,8,12,9,7,0,4,6,5] [] [] t198641 = true := by
  decide +kernel
def t198640 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198640_ok : checkTreeNode 12 85 14 [2,1,0,8,12,9,7,0,4,6,5] [13] [] t198640 = true := by
  decide +kernel
def t198639 : CertTree := (.conflictDup 4 7 7 11)
theorem t198639_ok : checkTreeNode 12 85 14 [2,1,0,8,9,12,7,13,4,6,5] [] [] t198639 = true := by
  decide +kernel
def t198638 : CertTree := (.conflictDup 2 4 4 6)
theorem t198638_ok : checkTreeNode 12 85 14 [2,1,13,8,9,12,7,0,4,6,5] [] [] t198638 = true := by
  decide +kernel
def t198637 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198637_ok : checkTreeNode 12 85 14 [2,1,0,8,9,12,7,0,4,6,5] [13] [] t198637 = true := by
  decide +kernel
def t198636 : CertTree := (.conflictDup 4 7 7 11)
theorem t198636_ok : checkTreeNode 12 85 14 [2,1,0,8,12,7,9,13,4,6,5] [] [] t198636 = true := by
  decide +kernel
def t198635 : CertTree := (.conflictDup 0 3 5 7)
theorem t198635_ok : checkTreeNode 12 85 14 [2,1,13,8,12,7,9,0,4,6,5] [] [] t198635 = true := by
  decide +kernel
def t198634 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198634_ok : checkTreeNode 12 85 14 [2,1,0,8,12,7,9,0,4,6,5] [13] [] t198634 = true := by
  decide +kernel
def t198633 : CertTree := (.conflictDup 3 6 7 11)
theorem t198633_ok : checkTreeNode 12 85 14 [2,1,0,9,7,12,8,13,4,6,5] [] [] t198633 = true := by
  decide +kernel
def t198632 : CertTree := (.conflictDup 0 3 3 5)
theorem t198632_ok : checkTreeNode 12 85 14 [2,1,13,9,7,12,8,0,4,6,5] [] [] t198632 = true := by
  decide +kernel
def t198631 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198631_ok : checkTreeNode 12 85 14 [2,1,0,9,7,12,8,0,4,6,5] [13] [] t198631 = true := by
  decide +kernel
def t198630 : CertTree := (.conflictDup 3 6 7 11)
theorem t198630_ok : checkTreeNode 12 85 14 [2,1,0,7,12,9,8,13,4,6,5] [] [] t198630 = true := by
  decide +kernel
def t198629 : CertTree := (.conflictDup 1 4 4 6)
theorem t198629_ok : checkTreeNode 12 85 14 [2,1,13,7,12,9,8,0,4,6,5] [] [] t198629 = true := by
  decide +kernel
def t198628 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198628_ok : checkTreeNode 12 85 14 [2,1,0,7,12,9,8,0,4,6,5] [13] [] t198628 = true := by
  decide +kernel
def t198627 : CertTree := (.conflictDup 3 6 7 11)
theorem t198627_ok : checkTreeNode 12 85 14 [2,1,0,7,9,12,8,13,4,6,5] [] [] t198627 = true := by
  decide +kernel
def t198626 : CertTree := (.conflictDup 2 4 5 7)
theorem t198626_ok : checkTreeNode 12 85 14 [2,1,13,7,9,12,8,0,4,6,5] [] [] t198626 = true := by
  decide +kernel
def t198625 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198625_ok : checkTreeNode 12 85 14 [2,1,0,7,9,12,8,0,4,6,5] [13] [] t198625 = true := by
  decide +kernel
def t198624 : CertTree := (.conflictDup 5 7 7 9)
theorem t198624_ok : checkTreeNode 12 85 14 [2,1,0,7,12,8,9,13,4,6,5] [] [] t198624 = true := by
  decide +kernel
def t198623 : CertTree := (.conflictDup 2 4 4 6)
theorem t198623_ok : checkTreeNode 12 85 14 [2,1,13,7,12,8,9,0,4,6,5] [] [] t198623 = true := by
  decide +kernel
def t198622 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198622_ok : checkTreeNode 12 85 14 [2,1,0,7,12,8,9,0,4,6,5] [13] [] t198622 = true := by
  decide +kernel
def t198621 : CertTree := (.conflictDup 4 6 7 9)
theorem t198621_ok : checkTreeNode 12 85 14 [2,1,0,7,9,8,12,13,4,6,5] [] [] t198621 = true := by
  decide +kernel
def t198620 : CertTree := (.conflictDup 2 4 5 7)
theorem t198620_ok : checkTreeNode 12 85 14 [2,1,13,7,9,8,12,0,4,6,5] [] [] t198620 = true := by
  decide +kernel
def t198619 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198619_ok : checkTreeNode 12 85 14 [2,1,0,7,9,8,12,0,4,6,5] [13] [] t198619 = true := by
  decide +kernel
def t179684 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t179684_ok : checkTreeNode 12 85 13 [2,1,0,9,8,0,7,12,4,6,5] [] [] t179684 = true := by
  decide +kernel
def t179683 : CertTree := (.branch false t198643 [(2,t198644),(7,t198645)])
theorem t179683_ok : checkTreeNode 12 85 13 [2,1,0,9,8,12,7,0,4,6,5] [] [] t179683 = true := by
  dsimp only [t179683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198643_ok,t198644_ok,t198645_ok]
  decide +kernel
def t179682 : CertTree := (.conflictDup 0 3 8 11)
theorem t179682_ok : checkTreeNode 12 85 13 [2,1,12,9,8,0,7,0,4,6,5] [] [] t179682 = true := by
  decide +kernel
def t179681 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t179681_ok : checkTreeNode 12 85 13 [2,1,0,9,8,0,7,0,4,6,5] [12] [] t179681 = true := by
  decide +kernel
def t179680 : CertTree := (.conflictDup 5 7 7 9)
theorem t179680_ok : checkTreeNode 12 85 13 [2,1,0,8,0,9,7,12,4,6,5] [] [] t179680 = true := by
  decide +kernel
def t179679 : CertTree := (.branch false t198640 [(2,t198641),(7,t198642)])
theorem t179679_ok : checkTreeNode 12 85 13 [2,1,0,8,12,9,7,0,4,6,5] [] [] t179679 = true := by
  dsimp only [t179679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198640_ok,t198641_ok,t198642_ok]
  decide +kernel
def t179678 : CertTree := (.conflictDup 0 3 8 11)
theorem t179678_ok : checkTreeNode 12 85 13 [2,1,12,8,0,9,7,0,4,6,5] [] [] t179678 = true := by
  decide +kernel
def t179677 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t179677_ok : checkTreeNode 12 85 13 [2,1,0,8,0,9,7,0,4,6,5] [12] [] t179677 = true := by
  decide +kernel
def t179676 : CertTree := (.dual 6 [(1,p 0x447314318824418820c2)] [])
theorem t179676_ok : checkTreeNode 12 85 13 [2,1,0,8,9,0,7,12,4,6,5] [] [] t179676 = true := by
  decide +kernel
def t179675 : CertTree := (.branch false t198637 [(2,t198638),(7,t198639)])
theorem t179675_ok : checkTreeNode 12 85 13 [2,1,0,8,9,12,7,0,4,6,5] [] [] t179675 = true := by
  dsimp only [t179675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198637_ok,t198638_ok,t198639_ok]
  decide +kernel
def t179674 : CertTree := (.conflictDup 0 3 8 11)
theorem t179674_ok : checkTreeNode 12 85 13 [2,1,12,8,9,0,7,0,4,6,5] [] [] t179674 = true := by
  decide +kernel
def t179673 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t179673_ok : checkTreeNode 12 85 13 [2,1,0,8,9,0,7,0,4,6,5] [12] [] t179673 = true := by
  decide +kernel
def t179672 : CertTree := (.conflictDup 5 7 7 9)
theorem t179672_ok : checkTreeNode 12 85 13 [2,1,0,8,0,7,9,12,4,6,5] [] [] t179672 = true := by
  decide +kernel
def t179671 : CertTree := (.branch false t198634 [(2,t198635),(7,t198636)])
theorem t179671_ok : checkTreeNode 12 85 13 [2,1,0,8,12,7,9,0,4,6,5] [] [] t179671 = true := by
  dsimp only [t179671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198634_ok,t198635_ok,t198636_ok]
  decide +kernel
def t179670 : CertTree := (.conflictDup 0 3 8 11)
theorem t179670_ok : checkTreeNode 12 85 13 [2,1,12,8,0,7,9,0,4,6,5] [] [] t179670 = true := by
  decide +kernel
def t179669 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t179669_ok : checkTreeNode 12 85 13 [2,1,0,8,0,7,9,0,4,6,5] [12] [] t179669 = true := by
  decide +kernel
def t179668 : CertTree := (.conflictDup 3 5 7 9)
theorem t179668_ok : checkTreeNode 12 85 13 [2,1,0,9,7,0,8,12,4,6,5] [] [] t179668 = true := by
  decide +kernel
def t179667 : CertTree := (.branch false t198631 [(2,t198632),(7,t198633)])
theorem t179667_ok : checkTreeNode 12 85 13 [2,1,0,9,7,12,8,0,4,6,5] [] [] t179667 = true := by
  dsimp only [t179667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198631_ok,t198632_ok,t198633_ok]
  decide +kernel
def t179666 : CertTree := (.conflictDup 0 3 8 11)
theorem t179666_ok : checkTreeNode 12 85 13 [2,1,12,9,7,0,8,0,4,6,5] [] [] t179666 = true := by
  decide +kernel
def t179665 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t179665_ok : checkTreeNode 12 85 13 [2,1,0,9,7,0,8,0,4,6,5] [12] [] t179665 = true := by
  decide +kernel
def t179664 : CertTree := (.dual 6 [(1,p 0x1a294824418820c2)] [])
theorem t179664_ok : checkTreeNode 12 85 13 [2,1,0,7,0,9,8,12,4,6,5] [] [] t179664 = true := by
  decide +kernel
def t179663 : CertTree := (.branch false t198628 [(2,t198629),(7,t198630)])
theorem t179663_ok : checkTreeNode 12 85 13 [2,1,0,7,12,9,8,0,4,6,5] [] [] t179663 = true := by
  dsimp only [t179663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198628_ok,t198629_ok,t198630_ok]
  decide +kernel
def t179662 : CertTree := (.conflictDup 0 3 8 11)
theorem t179662_ok : checkTreeNode 12 85 13 [2,1,12,7,0,9,8,0,4,6,5] [] [] t179662 = true := by
  decide +kernel
def t179661 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t179661_ok : checkTreeNode 12 85 13 [2,1,0,7,0,9,8,0,4,6,5] [12] [] t179661 = true := by
  decide +kernel
def t179660 : CertTree := (.conflictDup 3 5 7 9)
theorem t179660_ok : checkTreeNode 12 85 13 [2,1,0,7,9,0,8,12,4,6,5] [] [] t179660 = true := by
  decide +kernel
def t179659 : CertTree := (.branch false t198625 [(2,t198626),(7,t198627)])
theorem t179659_ok : checkTreeNode 12 85 13 [2,1,0,7,9,12,8,0,4,6,5] [] [] t179659 = true := by
  dsimp only [t179659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198625_ok,t198626_ok,t198627_ok]
  decide +kernel
def t179658 : CertTree := (.conflictDup 0 3 8 11)
theorem t179658_ok : checkTreeNode 12 85 13 [2,1,12,7,9,0,8,0,4,6,5] [] [] t179658 = true := by
  decide +kernel
def t179657 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t179657_ok : checkTreeNode 12 85 13 [2,1,0,7,9,0,8,0,4,6,5] [12] [] t179657 = true := by
  decide +kernel
def t179656 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t179656_ok : checkTreeNode 12 85 13 [2,1,0,7,0,8,9,12,4,6,5] [] [] t179656 = true := by
  decide +kernel
def t179655 : CertTree := (.branch false t198622 [(2,t198623),(7,t198624)])
theorem t179655_ok : checkTreeNode 12 85 13 [2,1,0,7,12,8,9,0,4,6,5] [] [] t179655 = true := by
  dsimp only [t179655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198622_ok,t198623_ok,t198624_ok]
  decide +kernel
def t179654 : CertTree := (.conflictDup 0 3 8 11)
theorem t179654_ok : checkTreeNode 12 85 13 [2,1,12,7,0,8,9,0,4,6,5] [] [] t179654 = true := by
  decide +kernel
def t179653 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t179653_ok : checkTreeNode 12 85 13 [2,1,0,7,0,8,9,0,4,6,5] [12] [] t179653 = true := by
  decide +kernel
def t179652 : CertTree := (.conflictDup 3 5 7 9)
theorem t179652_ok : checkTreeNode 12 85 13 [2,1,0,7,9,8,0,12,4,6,5] [] [] t179652 = true := by
  decide +kernel
def t179651 : CertTree := (.branch false t198619 [(2,t198620),(7,t198621)])
theorem t179651_ok : checkTreeNode 12 85 13 [2,1,0,7,9,8,12,0,4,6,5] [] [] t179651 = true := by
  dsimp only [t179651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198619_ok,t198620_ok,t198621_ok]
  decide +kernel
def t179650 : CertTree := (.conflictDup 0 3 8 11)
theorem t179650_ok : checkTreeNode 12 85 13 [2,1,12,7,9,8,0,0,4,6,5] [] [] t179650 = true := by
  decide +kernel
def t179649 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t179649_ok : checkTreeNode 12 85 13 [2,1,0,7,9,8,0,0,4,6,5] [12] [] t179649 = true := by
  decide +kernel
def t147295 : CertTree := (.branch false t179681 [(2,t179682),(5,t179683),(7,t179684)])
theorem t147295_ok : checkTreeNode 12 85 12 [2,1,0,9,8,0,7,0,4,6,5] [] [] t147295 = true := by
  dsimp only [t147295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179681_ok,t179682_ok,t179683_ok,t179684_ok]
  decide +kernel
def t147294 : CertTree := (.branch false t179677 [(2,t179678),(4,t179679),(7,t179680)])
theorem t147294_ok : checkTreeNode 12 85 12 [2,1,0,8,0,9,7,0,4,6,5] [] [] t147294 = true := by
  dsimp only [t147294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179677_ok,t179678_ok,t179679_ok,t179680_ok]
  decide +kernel
def t147293 : CertTree := (.branch false t179673 [(2,t179674),(5,t179675),(7,t179676)])
theorem t147293_ok : checkTreeNode 12 85 12 [2,1,0,8,9,0,7,0,4,6,5] [] [] t147293 = true := by
  dsimp only [t147293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179673_ok,t179674_ok,t179675_ok,t179676_ok]
  decide +kernel
def t147292 : CertTree := (.branch false t179669 [(2,t179670),(4,t179671),(7,t179672)])
theorem t147292_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,9,0,4,6,5] [] [] t147292 = true := by
  dsimp only [t147292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179669_ok,t179670_ok,t179671_ok,t179672_ok]
  decide +kernel
def t147291 : CertTree := (.branch false t179665 [(2,t179666),(5,t179667),(7,t179668)])
theorem t147291_ok : checkTreeNode 12 85 12 [2,1,0,9,7,0,8,0,4,6,5] [] [] t147291 = true := by
  dsimp only [t147291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179665_ok,t179666_ok,t179667_ok,t179668_ok]
  decide +kernel
def t147290 : CertTree := (.branch false t179661 [(2,t179662),(4,t179663),(7,t179664)])
theorem t147290_ok : checkTreeNode 12 85 12 [2,1,0,7,0,9,8,0,4,6,5] [] [] t147290 = true := by
  dsimp only [t147290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179661_ok,t179662_ok,t179663_ok,t179664_ok]
  decide +kernel
def t147289 : CertTree := (.branch false t179657 [(2,t179658),(5,t179659),(7,t179660)])
theorem t147289_ok : checkTreeNode 12 85 12 [2,1,0,7,9,0,8,0,4,6,5] [] [] t147289 = true := by
  dsimp only [t147289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179657_ok,t179658_ok,t179659_ok,t179660_ok]
  decide +kernel
def t147288 : CertTree := (.branch false t179653 [(2,t179654),(4,t179655),(7,t179656)])
theorem t147288_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,9,0,4,6,5] [] [] t147288 = true := by
  dsimp only [t147288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179653_ok,t179654_ok,t179655_ok,t179656_ok]
  decide +kernel
def t147287 : CertTree := (.branch false t179649 [(2,t179650),(6,t179651),(7,t179652)])
theorem t147287_ok : checkTreeNode 12 85 12 [2,1,0,7,9,8,0,0,4,6,5] [] [] t147287 = true := by
  dsimp only [t147287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179649_ok,t179650_ok,t179651_ok,t179652_ok]
  decide +kernel
def t108083 : CertTree := (.advance 9 11 t147295)
theorem t108083_ok : checkTreeNode 12 85 11 [2,1,0,9,8,0,7,0,4,6,5] [] [] t108083 = true := by
  dsimp only [t108083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147295_ok]
  decide +kernel
def t108082 : CertTree := (.advance 9 11 t147294)
theorem t108082_ok : checkTreeNode 12 85 11 [2,1,0,8,0,9,7,0,4,6,5] [] [] t108082 = true := by
  dsimp only [t108082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147294_ok]
  decide +kernel
def t108081 : CertTree := (.advance 9 11 t147293)
theorem t108081_ok : checkTreeNode 12 85 11 [2,1,0,8,9,0,7,0,4,6,5] [] [] t108081 = true := by
  dsimp only [t108081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147293_ok]
  decide +kernel
def t108080 : CertTree := (.advance 9 11 t147292)
theorem t108080_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,9,0,4,6,5] [] [] t108080 = true := by
  dsimp only [t108080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147292_ok]
  decide +kernel
def t108079 : CertTree := (.advance 9 11 t147291)
theorem t108079_ok : checkTreeNode 12 85 11 [2,1,0,9,7,0,8,0,4,6,5] [] [] t108079 = true := by
  dsimp only [t108079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147291_ok]
  decide +kernel
def t108078 : CertTree := (.advance 9 11 t147290)
theorem t108078_ok : checkTreeNode 12 85 11 [2,1,0,7,0,9,8,0,4,6,5] [] [] t108078 = true := by
  dsimp only [t108078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147290_ok]
  decide +kernel
def t108077 : CertTree := (.advance 9 11 t147289)
theorem t108077_ok : checkTreeNode 12 85 11 [2,1,0,7,9,0,8,0,4,6,5] [] [] t108077 = true := by
  dsimp only [t108077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147289_ok]
  decide +kernel
def t108076 : CertTree := (.advance 9 11 t147288)
theorem t108076_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,9,0,4,6,5] [] [] t108076 = true := by
  dsimp only [t108076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147288_ok]
  decide +kernel
def t108075 : CertTree := (.advance 9 11 t147287)
theorem t108075_ok : checkTreeNode 12 85 11 [2,1,0,7,9,8,0,0,4,6,5] [] [] t108075 = true := by
  dsimp only [t108075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147287_ok]
  decide +kernel
def t70220 : CertTree := (.conflictDup 4 6 8 10)
theorem t70220_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,0,6,9,4,7] [] [] t70220 = true := by
  decide +kernel
def t70219 : CertTree := (.dual 10003 [(385,p 0x2e5a502d2714931134618828c2),(769,p 0x172d2812938d24418820c2),(384,p 0x1294891c318818c2)] [])
theorem t70219_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,9,6,0,4,7] [] [] t70219 = true := by
  decide +kernel
def t70218 : CertTree := (.dual 10002 [(250,p 0x5cb4a0b96730a39441c834618830c2),(167,p 0x5cb4a0a92730839441c834618830c2),(833,p 0x2e5a5044839839ca24418820c2)] [])
theorem t70218_ok : checkTreeNode 12 85 10 [2,1,0,9,8,5,0,6,0,4,7] [] [] t70218 = true := by
  decide +kernel
def t70217 : CertTree := (.dual 9 [(1,p 0x5cb4a0990730839468a41852082902),(2,p 0x94a439ce)] [])
theorem t70217_ok : checkTreeNode 12 85 10 [2,1,9,0,8,5,0,6,0,4,7] [] [] t70217 = true := by
  decide +kernel
def t70216 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t70216_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,0,6,0,4,7] [9] [] t70216 = true := by
  decide +kernel
def t70120 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70120_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,7,9,4,6,5] [] [] t70120 = true := by
  decide +kernel
def t70119 : CertTree := (.dual 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] [])
theorem t70119_ok : checkTreeNode 12 85 10 [2,1,0,0,8,9,7,0,4,6,5] [] [] t70119 = true := by
  decide +kernel
def t70118 : CertTree := (.advance 8 10 t108083)
theorem t70118_ok : checkTreeNode 12 85 10 [2,1,0,9,8,0,7,0,4,6,5] [] [] t70118 = true := by
  dsimp only [t70118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108083_ok]
  decide +kernel
def t70117 : CertTree := (.conflictDup 1 3 8 10)
theorem t70117_ok : checkTreeNode 12 85 10 [2,1,9,0,8,0,7,0,4,6,5] [] [] t70117 = true := by
  decide +kernel
def t70116 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t70116_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,7,0,4,6,5] [9] [] t70116 = true := by
  decide +kernel
def t70115 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t70115_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,7,9,4,6,5] [] [] t70115 = true := by
  decide +kernel
def t70114 : CertTree := (.advance 8 10 t108082)
theorem t70114_ok : checkTreeNode 12 85 10 [2,1,0,8,0,9,7,0,4,6,5] [] [] t70114 = true := by
  dsimp only [t70114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108082_ok]
  decide +kernel
def t70113 : CertTree := (.advance 8 10 t108081)
theorem t70113_ok : checkTreeNode 12 85 10 [2,1,0,8,9,0,7,0,4,6,5] [] [] t70113 = true := by
  dsimp only [t70113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108081_ok]
  decide +kernel
def t70112 : CertTree := (.conflictDup 1 3 8 10)
theorem t70112_ok : checkTreeNode 12 85 10 [2,1,9,8,0,0,7,0,4,6,5] [] [] t70112 = true := by
  decide +kernel
def t70111 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t70111_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,7,0,4,6,5] [9] [] t70111 = true := by
  decide +kernel
def t70110 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t70110_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,0,9,4,6,5] [] [] t70110 = true := by
  decide +kernel
def t70109 : CertTree := (.advance 8 10 t108080)
theorem t70109_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,9,0,4,6,5] [] [] t70109 = true := by
  dsimp only [t70109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108080_ok]
  decide +kernel
def t70108 : CertTree := (.dual 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] [])
theorem t70108_ok : checkTreeNode 12 85 10 [2,1,0,8,9,7,0,0,4,6,5] [] [] t70108 = true := by
  decide +kernel
def t70107 : CertTree := (.conflictDup 1 3 8 10)
theorem t70107_ok : checkTreeNode 12 85 10 [2,1,9,8,0,7,0,0,4,6,5] [] [] t70107 = true := by
  decide +kernel
def t70106 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t70106_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,0,0,4,6,5] [9] [] t70106 = true := by
  decide +kernel
def t70105 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70105_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,8,9,4,6,5] [] [] t70105 = true := by
  decide +kernel
def t70104 : CertTree := (.dual 10000 [(3333,p 0x12840b1c318818c2),(3334,p 0x84202108)] [])
theorem t70104_ok : checkTreeNode 12 85 10 [2,1,0,0,7,9,8,0,4,6,5] [] [] t70104 = true := by
  decide +kernel
def t70103 : CertTree := (.advance 8 10 t108079)
theorem t70103_ok : checkTreeNode 12 85 10 [2,1,0,9,7,0,8,0,4,6,5] [] [] t70103 = true := by
  dsimp only [t70103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108079_ok]
  decide +kernel
def t70102 : CertTree := (.conflictDup 1 3 8 10)
theorem t70102_ok : checkTreeNode 12 85 10 [2,1,9,0,7,0,8,0,4,6,5] [] [] t70102 = true := by
  decide +kernel
def t70101 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t70101_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,8,0,4,6,5] [9] [] t70101 = true := by
  decide +kernel
def t70100 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t70100_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,8,9,4,6,5] [] [] t70100 = true := by
  decide +kernel
def t70099 : CertTree := (.advance 8 10 t108078)
theorem t70099_ok : checkTreeNode 12 85 10 [2,1,0,7,0,9,8,0,4,6,5] [] [] t70099 = true := by
  dsimp only [t70099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108078_ok]
  decide +kernel
def t70098 : CertTree := (.advance 8 10 t108077)
theorem t70098_ok : checkTreeNode 12 85 10 [2,1,0,7,9,0,8,0,4,6,5] [] [] t70098 = true := by
  dsimp only [t70098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108077_ok]
  decide +kernel
def t70097 : CertTree := (.conflictDup 1 3 8 10)
theorem t70097_ok : checkTreeNode 12 85 10 [2,1,9,7,0,0,8,0,4,6,5] [] [] t70097 = true := by
  decide +kernel
def t70096 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t70096_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,8,0,4,6,5] [9] [] t70096 = true := by
  decide +kernel
def t70095 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t70095_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,0,9,4,6,5] [] [] t70095 = true := by
  decide +kernel
def t70094 : CertTree := (.advance 8 10 t108076)
theorem t70094_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,9,0,4,6,5] [] [] t70094 = true := by
  dsimp only [t70094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108076_ok]
  decide +kernel
def t70093 : CertTree := (.advance 8 10 t108075)
theorem t70093_ok : checkTreeNode 12 85 10 [2,1,0,7,9,8,0,0,4,6,5] [] [] t70093 = true := by
  dsimp only [t70093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108075_ok]
  decide +kernel
def t70092 : CertTree := (.conflictDup 1 3 8 10)
theorem t70092_ok : checkTreeNode 12 85 10 [2,1,9,7,0,8,0,0,4,6,5] [] [] t70092 = true := by
  decide +kernel
def t70091 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t70091_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,0,0,4,6,5] [9] [] t70091 = true := by
  decide +kernel
def t37665 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t37665_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,0,6,8,4,7] [] [] t37665 = true := by
  decide +kernel
def t37664 : CertTree := (.dual 10000 [(645,p 0xb96940b49c524c44f34618828c2),(323,p 0x2e5a503cd24418820c2),(322,p 0x2a4a503491c318818c2)] [])
theorem t37664_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,8,6,0,4,7] [] [] t37664 = true := by
  decide +kernel
def t37663 : CertTree := (.branch false t70216 [(2,t70217),(3,t70218),(6,t70219),(8,t70220)])
theorem t37663_ok : checkTreeNode 12 85 9 [2,1,0,0,8,5,0,6,0,4,7] [] [] t37663 = true := by
  dsimp only [t37663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70216_ok,t70217_ok,t70218_ok,t70219_ok,t70220_ok]
  decide +kernel
def t37662 : CertTree := (.dual 10003 [(278,p 0xb9694172ce62a414834618830c2),(555,p 0xb96941120e61e314824418820c2),(556,p 0xb94941120e61e314824418820c2)] [])
theorem t37662_ok : checkTreeNode 12 85 9 [2,1,0,8,0,5,0,6,0,4,7] [] [] t37662 = true := by
  decide +kernel
def t37661 : CertTree := (.conflictDup 0 3 9 11)
theorem t37661_ok : checkTreeNode 12 85 9 [2,1,8,0,0,5,0,6,0,4,7] [] [] t37661 = true := by
  decide +kernel
def t37660 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t37660_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,0,6,0,4,7] [8] [] t37660 = true := by
  decide +kernel
def t37605 : CertTree := (.conflictDup 6 8 8 11)
theorem t37605_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,7,8,4,6,5] [] [] t37605 = true := by
  decide +kernel
def t37604 : CertTree := (.conflictDup 5 7 8 11)
theorem t37604_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,7,0,4,6,5] [] [] t37604 = true := by
  decide +kernel
def t37603 : CertTree := (.branch false t70116 [(2,t70117),(3,t70118),(5,t70119),(7,t70120)])
theorem t37603_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,7,0,4,6,5] [] [] t37603 = true := by
  dsimp only [t37603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70116_ok,t70117_ok,t70118_ok,t70119_ok,t70120_ok]
  decide +kernel
def t37602 : CertTree := (.branch false t70111 [(2,t70112),(4,t70113),(5,t70114),(7,t70115)])
theorem t37602_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,7,0,4,6,5] [] [] t37602 = true := by
  dsimp only [t37602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70111_ok,t70112_ok,t70113_ok,t70114_ok,t70115_ok]
  decide +kernel
def t37601 : CertTree := (.conflictDup 0 3 9 11)
theorem t37601_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,7,0,4,6,5] [] [] t37601 = true := by
  decide +kernel
def t37600 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t37600_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,7,0,4,6,5] [8] [] t37600 = true := by
  decide +kernel
def t37599 : CertTree := (.dual 6 [(1,p 0x2641cc3cd24418820c2)] [])
theorem t37599_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,0,8,4,6,5] [] [] t37599 = true := by
  decide +kernel
def t37598 : CertTree := (.conflictDup 5 7 8 11)
theorem t37598_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,8,0,4,6,5] [] [] t37598 = true := by
  decide +kernel
def t37597 : CertTree := (.conflictDup 4 6 8 11)
theorem t37597_ok : checkTreeNode 12 85 9 [2,1,0,0,8,7,0,0,4,6,5] [] [] t37597 = true := by
  decide +kernel
def t37596 : CertTree := (.branch false t70106 [(2,t70107),(4,t70108),(6,t70109),(7,t70110)])
theorem t37596_ok : checkTreeNode 12 85 9 [2,1,0,8,0,7,0,0,4,6,5] [] [] t37596 = true := by
  dsimp only [t37596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70106_ok,t70107_ok,t70108_ok,t70109_ok,t70110_ok]
  decide +kernel
def t37595 : CertTree := (.conflictDup 0 3 9 11)
theorem t37595_ok : checkTreeNode 12 85 9 [2,1,8,0,0,7,0,0,4,6,5] [] [] t37595 = true := by
  decide +kernel
def t37594 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t37594_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,0,0,4,6,5] [8] [] t37594 = true := by
  decide +kernel
def t37593 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t37593_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,8,4,6,5] [] [] t37593 = true := by
  decide +kernel
def t37592 : CertTree := (.branch false t70101 [(2,t70102),(3,t70103),(5,t70104),(7,t70105)])
theorem t37592_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,8,0,4,6,5] [] [] t37592 = true := by
  dsimp only [t37592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70101_ok,t70102_ok,t70103_ok,t70104_ok,t70105_ok]
  decide +kernel
def t37591 : CertTree := (.conflictDup 4 6 8 11)
theorem t37591_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,0,0,4,6,5] [] [] t37591 = true := by
  decide +kernel
def t37590 : CertTree := (.conflictDup 3 5 8 11)
theorem t37590_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,0,0,4,6,5] [] [] t37590 = true := by
  decide +kernel
def t37589 : CertTree := (.conflictDup 0 3 9 11)
theorem t37589_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,0,0,4,6,5] [] [] t37589 = true := by
  decide +kernel
def t37588 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t37588_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,0,4,6,5] [8] [] t37588 = true := by
  decide +kernel
def t37587 : CertTree := (.dual 6 [(1,p 0x2689e314824418820c2)] [])
theorem t37587_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,0,8,4,6,5] [] [] t37587 = true := by
  decide +kernel
def t37586 : CertTree := (.branch false t70096 [(2,t70097),(4,t70098),(5,t70099),(7,t70100)])
theorem t37586_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,8,0,4,6,5] [] [] t37586 = true := by
  dsimp only [t37586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70096_ok,t70097_ok,t70098_ok,t70099_ok,t70100_ok]
  decide +kernel
def t37585 : CertTree := (.branch false t70091 [(2,t70092),(4,t70093),(6,t70094),(7,t70095)])
theorem t37585_ok : checkTreeNode 12 85 9 [2,1,0,7,0,8,0,0,4,6,5] [] [] t37585 = true := by
  dsimp only [t37585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70091_ok,t70092_ok,t70093_ok,t70094_ok,t70095_ok]
  decide +kernel
def t37584 : CertTree := (.conflictDup 3 5 8 11)
theorem t37584_ok : checkTreeNode 12 85 9 [2,1,0,7,8,0,0,0,4,6,5] [] [] t37584 = true := by
  decide +kernel
def t37583 : CertTree := (.conflictDup 0 3 9 11)
theorem t37583_ok : checkTreeNode 12 85 9 [2,1,8,7,0,0,0,0,4,6,5] [] [] t37583 = true := by
  decide +kernel
def t37582 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t37582_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,0,0,4,6,5] [8] [] t37582 = true := by
  decide +kernel
def t18958 : CertTree := (.branch false t37660 [(2,t37661),(3,t37662),(4,t37663),(6,t37664),(8,t37665)])
theorem t18958_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,0,6,0,4,7] [] [] t18958 = true := by
  dsimp only [t18958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37660_ok,t37661_ok,t37662_ok,t37663_ok,t37664_ok,t37665_ok]
  decide +kernel
def t18957 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e49cc44f34518828c2),(1,p 0x5cb5a85ad22d682641cc3cd2c418820c2),(2,p 0x5cb5a85ad22d682241cc3cd24418820c2),(3,p 0x2e5ad42d692239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t18957_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,0,6,7,4,0] [] [] t18957 = true := by
  decide +kernel
def t18956 : CertTree := (.dual 10003 [(455,p 0x2e5ad45cb4a0524e44d2c518820c2),(454,p 0x2e5ad45cb4a04a4e44d2c518820c2),(455,p 0x2e5ad45cb4a04a4e44d24418820c2),(454,p 0x2e5ad4),(3637,p 0x5ad6)] [])
theorem t18956_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,7,6,0,4,0] [] [] t18956 = true := by
  decide +kernel
def t18955 : CertTree := (.dual 10003 [(455,p 0x5cb5a8b96941520e610728d2c518820c2),(454,p 0x5cb5a8b96941320e610728d2c518820c2),(455,p 0x5cb5a8b96941320e610728d24418820c2),(454,p 0x2e5ad4),(3637,p 0x5ad6)] [])
theorem t18955_ok : checkTreeNode 12 85 8 [2,1,0,0,7,5,0,6,0,4,0] [] [] t18955 = true := by
  decide +kernel
def t18954 : CertTree := (.dual 10003 [(455,p 0x5cb5a8b96941520e62231482c518820c2),(454,p 0x5cb5a8b96941320e62231482c518820c2),(455,p 0x5cb5a8b96941320e622314824418820c2),(454,p 0x2e5ad4),(3637,p 0x5ad6)] [])
theorem t18954_ok : checkTreeNode 12 85 8 [2,1,0,7,0,5,0,6,0,4,0] [] [] t18954 = true := by
  decide +kernel
def t18953 : CertTree := (.dual 48 [(2,p 0x5cb5a8b96941724e62278c41852082902),(1,p 0x5cb5a8b96941320e61e68a41842082102),(2,p 0x5cb5a8b96941120e61e68841842082102),(3,p 0x172d6a1694911ce61a2908),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t18953_ok : checkTreeNode 12 85 8 [2,1,7,0,0,5,0,6,0,4,0] [] [] t18953 = true := by
  decide +kernel
def t18952 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e49cc44f34518828c2),(1,p 0xb96b5172d282641cc3cd2c418820c2),(2,p 0xb96b5172d282241cc3cd24418820c2),(3,p 0x2e5ad42d292239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t18952_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,0,6,0,4,0] [7] [] t18952 = true := by
  decide +kernel
def t18951 : CertTree := (.conflictDup 5 7 9 11)
theorem t18951_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,6,0,0,4,7] [] [] t18951 = true := by
  decide +kernel
def t18950 : CertTree := (.conflictDup 5 7 8 10)
theorem t18950_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,6,0,7,4,0] [] [] t18950 = true := by
  decide +kernel
def t18949 : CertTree := (.dual 10000 [(833,p 0x2e5ad45cb4a0524e44d2c518828c2),(417,p 0x2e5ad45cb4a0524e44d24418820c2),(5000,p 0x5ad6)] [])
theorem t18949_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,6,7,0,4,0] [] [] t18949 = true := by
  decide +kernel
def t18948 : CertTree := (.dual 5 [(1,p 0x2e5ad45d5210710830d24418818c2),(2,p 0x5ad6)] [])
theorem t18948_ok : checkTreeNode 12 85 8 [2,1,0,0,7,5,6,0,0,4,0] [] [] t18948 = true := by
  decide +kernel
def t18947 : CertTree := (.dual 5 [(1,p 0x5cb5a8baa420e21061e314824418818c2),(2,p 0x5ad6)] [])
theorem t18947_ok : checkTreeNode 12 85 8 [2,1,0,7,0,5,6,0,0,4,0] [] [] t18947 = true := by
  decide +kernel
def t18946 : CertTree := (.dual 48 [(2,p 0x5cb5a8bae5a0e25062278c41852082902),(1,p 0x5cb5a8bae4a0e21061e68a41842082102),(2,p 0x5cb5a8bae420e21061e68841842082102),(3,p 0x2e5ad45d121071a2908),(1,p 0x2e5ad42108162108),(15,p 0x5ad6)] [])
theorem t18946_ok : checkTreeNode 12 85 8 [2,1,7,0,0,5,6,0,0,4,0] [] [] t18946 = true := by
  decide +kernel
def t18945 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c4a0c44f34518828c2),(1,p 0xb96b5175c941c420c3cd2c418820c2),(2,p 0xb96b5175c841c420c3cd24418820c2),(3,p 0x5cb5a8ba2420e34b1c318818c2),(1,p 0x2e5ad42108162108),(15,p 0x5ad6)] [])
theorem t18945_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,6,0,0,4,0] [7] [] t18945 = true := by
  decide +kernel
def t18944 : CertTree := (.conflictDup 4 6 9 11)
theorem t18944_ok : checkTreeNode 12 85 8 [2,1,0,0,6,5,0,0,0,4,7] [] [] t18944 = true := by
  decide +kernel
def t18943 : CertTree := (.conflictDup 4 6 8 10)
theorem t18943_ok : checkTreeNode 12 85 8 [2,1,0,0,6,5,0,0,7,4,0] [] [] t18943 = true := by
  decide +kernel
def t18942 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96941520e610728d2c518828c2),(417,p 0x5cb5a8b96941520e610728d24418820c2),(5000,p 0x5ad6)] [])
theorem t18942_ok : checkTreeNode 12 85 8 [2,1,0,0,6,5,0,7,0,4,0] [] [] t18942 = true := by
  decide +kernel
def t18941 : CertTree := (.dual 5 [(1,p 0x2e5ad45d5210710830d24418818c2),(2,p 0x5ad6)] [])
theorem t18941_ok : checkTreeNode 12 85 8 [2,1,0,0,6,5,7,0,0,4,0] [] [] t18941 = true := by
  decide +kernel
def t18940 : CertTree := (.dual 5 [(1,p 0x2e5ad45d544839839ca24418818c2),(2,p 0x5ad6)] [])
theorem t18940_ok : checkTreeNode 12 85 8 [2,1,0,7,6,5,0,0,0,4,0] [] [] t18940 = true := by
  decide +kernel
def t18939 : CertTree := (.dual 48 [(2,p 0x5cb5a8baeb92730839478c41852082902),(1,p 0x5cb5a8bae990730739468a41842082102),(2,p 0x5cb5a8bae890730739468841842082102),(3,p 0x2e5ad45d14473982908),(1,p 0x2e5ad444739c2108),(15,p 0x5ad6)] [])
theorem t18939_ok : checkTreeNode 12 85 8 [2,1,7,0,6,5,0,0,0,4,0] [] [] t18939 = true := by
  decide +kernel
def t18938 : CertTree := (.dual 48 [(2,p 0xb96b5175d724e610728f34518828c2),(1,p 0xb96b5175d320e60e728d2c418820c2),(2,p 0xb96b5175d120e60e728d24418820c2),(3,p 0x5cb5a8ba288e730b1c318818c2),(1,p 0x2e5ad444739c2108),(15,p 0x5ad6)] [])
theorem t18938_ok : checkTreeNode 12 85 8 [2,1,0,0,6,5,0,0,0,4,0] [7] [] t18938 = true := by
  decide +kernel
def t18909 : CertTree := (.conflictDup 7 9 9 11)
theorem t18909_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,7,4,6,5] [] [] t18909 = true := by
  decide +kernel
def t18908 : CertTree := (.branch false t37600 [(2,t37601),(3,t37602),(4,t37603),(5,t37604),(7,t37605)])
theorem t18908_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,7,0,4,6,5] [] [] t18908 = true := by
  dsimp only [t18908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37600_ok,t37601_ok,t37602_ok,t37603_ok,t37604_ok,t37605_ok]
  decide +kernel
def t18907 : CertTree := (.branch false t37594 [(2,t37595),(3,t37596),(4,t37597),(6,t37598),(7,t37599)])
theorem t18907_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,0,0,4,6,5] [] [] t18907 = true := by
  dsimp only [t18907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37594_ok,t37595_ok,t37596_ok,t37597_ok,t37598_ok,t37599_ok]
  decide +kernel
def t18906 : CertTree := (.branch false t37588 [(2,t37589),(3,t37590),(5,t37591),(6,t37592),(7,t37593)])
theorem t18906_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,0,0,4,6,5] [] [] t18906 = true := by
  dsimp only [t18906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37588_ok,t37589_ok,t37590_ok,t37591_ok,t37592_ok,t37593_ok]
  decide +kernel
def t18905 : CertTree := (.branch false t37582 [(2,t37583),(4,t37584),(5,t37585),(6,t37586),(7,t37587)])
theorem t18905_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,0,0,4,6,5] [] [] t18905 = true := by
  dsimp only [t18905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37582_ok,t37583_ok,t37584_ok,t37585_ok,t37586_ok,t37587_ok]
  decide +kernel
def t18904 : CertTree := (.conflictDup 0 3 8 10)
theorem t18904_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,0,0,4,6,5] [] [] t18904 = true := by
  decide +kernel
def t18903 : CertTree := (.dual 48 [(2,p 0x175d344f34518828c2),(1,p 0x174d13cd2c418820c2),(2,p 0x174513cd24418820c2),(3,p 0x1144f34b1c318818c2),(1,p 0x89e6962108)] [])
theorem t18903_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,0,4,6,5] [7] [] t18903 = true := by
  decide +kernel
def t8818 : CertTree := (.dual 9 [(1,p 0xb96b50b5a4ba641cc3cd24418820c2),(1,p 0xb96b50b5a499e39cc34b1c318818c2),(1,p 0x2e5ad41ce7162108)] [])
theorem t8818_ok : checkTreeNode 12 85 7 [2,1,0,0,0,5,0,0,6,4,0] [] [] t8818 = true := by
  decide +kernel
def t8817 : CertTree := (.branch false t18952 [(2,t18953),(3,t18954),(4,t18955),(6,t18956),(8,t18957),(10,t18958)])
theorem t8817_ok : checkTreeNode 12 85 7 [2,1,0,0,0,5,0,6,0,4,0] [] [] t8817 = true := by
  dsimp only [t8817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18952_ok,t18953_ok,t18954_ok,t18955_ok,t18956_ok,t18957_ok,t18958_ok]
  decide +kernel
def t8816 : CertTree := (.branch false t18945 [(2,t18946),(3,t18947),(4,t18948),(7,t18949),(8,t18950),(10,t18951)])
theorem t8816_ok : checkTreeNode 12 85 7 [2,1,0,0,0,5,6,0,0,4,0] [] [] t8816 = true := by
  dsimp only [t8816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18945_ok,t18946_ok,t18947_ok,t18948_ok,t18949_ok,t18950_ok,t18951_ok]
  decide +kernel
def t8815 : CertTree := (.branch false t18938 [(2,t18939),(3,t18940),(6,t18941),(7,t18942),(8,t18943),(10,t18944)])
theorem t8815_ok : checkTreeNode 12 85 7 [2,1,0,0,6,5,0,0,0,4,0] [] [] t8815 = true := by
  dsimp only [t8815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18938_ok,t18939_ok,t18940_ok,t18941_ok,t18942_ok,t18943_ok,t18944_ok]
  decide +kernel
def t8814 : CertTree := (.dual 10002 [(417,p 0xb96b5175d728e622394834618830c2),(416,p 0xb96b5175d320e61e394824418820c2),(417,p 0xb96b51755120e61e314824418820c2),(417,p 0xb5ac4a52)] [])
theorem t8814_ok : checkTreeNode 12 85 7 [2,1,0,6,0,5,0,0,0,4,0] [] [] t8814 = true := by
  decide +kernel
def t8813 : CertTree := (.dual 10000 [(196,p 0xb96b5175d520e61e78c41862083102),(588,p 0xb96b5175d120e61e68841842082102),(196,p 0xb96b51755120e61a48841842082102),(785,p 0xb96b5154511ce61a2108),(392,p 0x2e5ad45511ce71a2108),(784,p 0x2e5ad45511ce7162108),(1177,p 0xb96b5111ce7162108)] [])
theorem t8813_ok : checkTreeNode 12 85 7 [2,1,6,0,0,5,0,0,0,4,0] [] [] t8813 = true := by
  decide +kernel
def t8812 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc44f34518828c2),(1,p 0x172d6a2eba641cc3cd2c418820c2),(2,p 0x172d6a2eba241cc3cd24418820c2),(3,p 0x172d6a2e8a239cc34b1c318818c2),(1,p 0xb96b5111ce7162108),(15,p 0x5ad6)] [])
theorem t8812_ok : checkTreeNode 12 85 7 [2,1,0,0,0,5,0,0,0,4,0] [6] [] t8812 = true := by
  decide +kernel
def t8795 : CertTree := (.branch false t18903 [(2,t18904),(3,t18905),(4,t18906),(5,t18907),(6,t18908),(7,t18909)])
theorem t8795_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,0,4,6,5] [] [] t8795 = true := by
  dsimp only [t8795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18903_ok,t18904_ok,t18905_ok,t18906_ok,t18907_ok,t18908_ok,t18909_ok]
  decide +kernel
end Pure12L85
