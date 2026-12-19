import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201984 : CertTree := (.conflictDup 3 6 7 9)
theorem t201984_ok : checkTreeNode 12 85 15 [1,5,0,2,11,10,8,14,9,3,4] [] [] t201984 = true := by
  decide +kernel
def t201983 : CertTree := (.conflictDup 2 4 8 11)
theorem t201983_ok : checkTreeNode 12 85 15 [1,5,14,2,11,10,8,0,9,3,4] [] [] t201983 = true := by
  decide +kernel
def t201982 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201982_ok : checkTreeNode 12 85 15 [1,5,0,2,11,10,8,0,9,3,4] [14] [] t201982 = true := by
  decide +kernel
def t201981 : CertTree := (.conflictDup 3 7 7 11)
theorem t201981_ok : checkTreeNode 12 85 15 [1,5,0,2,9,12,8,14,10,3,4] [] [] t201981 = true := by
  decide +kernel
def t201980 : CertTree := (.conflictDup 0 3 5 7)
theorem t201980_ok : checkTreeNode 12 85 15 [1,5,14,2,9,12,8,0,10,3,4] [] [] t201980 = true := by
  decide +kernel
def t201979 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201979_ok : checkTreeNode 12 85 15 [1,5,0,2,9,12,8,0,10,3,4] [14] [] t201979 = true := by
  decide +kernel
def t187738 : CertTree := (.conflictDup 4 6 6 8)
theorem t187738_ok : checkTreeNode 12 85 14 [1,5,0,2,8,13,12,9,11,4,3] [] [] t187738 = true := by
  decide +kernel
def t187737 : CertTree := (.conflictDup 1 3 8 11)
theorem t187737_ok : checkTreeNode 12 85 14 [1,5,13,2,8,0,12,9,11,4,3] [] [] t187737 = true := by
  decide +kernel
def t187736 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187736_ok : checkTreeNode 12 85 14 [1,5,0,2,8,0,12,9,11,4,3] [13] [] t187736 = true := by
  decide +kernel
def t187735 : CertTree := (.conflictDup 4 6 7 9)
theorem t187735_ok : checkTreeNode 12 85 14 [1,5,0,2,8,13,11,9,12,4,3] [] [] t187735 = true := by
  decide +kernel
def t187734 : CertTree := (.conflictDup 0 3 8 11)
theorem t187734_ok : checkTreeNode 12 85 14 [1,5,13,2,8,0,11,9,12,4,3] [] [] t187734 = true := by
  decide +kernel
def t187733 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187733_ok : checkTreeNode 12 85 14 [1,5,0,2,8,0,11,9,12,4,3] [13] [] t187733 = true := by
  decide +kernel
def t187732 : CertTree := (.conflictDup 4 7 7 11)
theorem t187732_ok : checkTreeNode 12 85 14 [1,5,0,2,8,13,9,12,11,4,3] [] [] t187732 = true := by
  decide +kernel
def t187731 : CertTree := (.conflictDup 1 3 8 11)
theorem t187731_ok : checkTreeNode 12 85 14 [1,5,13,2,8,0,9,12,11,4,3] [] [] t187731 = true := by
  decide +kernel
def t187730 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187730_ok : checkTreeNode 12 85 14 [1,5,0,2,8,0,9,12,11,4,3] [13] [] t187730 = true := by
  decide +kernel
def t187729 : CertTree := (.conflictDup 3 7 7 11)
theorem t187729_ok : checkTreeNode 12 85 14 [1,5,0,2,8,12,9,13,11,4,3] [] [] t187729 = true := by
  decide +kernel
def t187728 : CertTree := (.conflictDup 1 3 8 11)
theorem t187728_ok : checkTreeNode 12 85 14 [1,5,13,2,8,12,9,0,11,4,3] [] [] t187728 = true := by
  decide +kernel
def t187727 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187727_ok : checkTreeNode 12 85 14 [1,5,0,2,8,12,9,0,11,4,3] [13] [] t187727 = true := by
  decide +kernel
def t187726 : CertTree := (.conflictDup 4 7 7 11)
theorem t187726_ok : checkTreeNode 12 85 14 [1,5,0,2,8,13,9,11,12,4,3] [] [] t187726 = true := by
  decide +kernel
def t187725 : CertTree := (.conflictDup 0 3 8 11)
theorem t187725_ok : checkTreeNode 12 85 14 [1,5,13,2,8,0,9,11,12,4,3] [] [] t187725 = true := by
  decide +kernel
def t187724 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187724_ok : checkTreeNode 12 85 14 [1,5,0,2,8,0,9,11,12,4,3] [13] [] t187724 = true := by
  decide +kernel
def t187723 : CertTree := (.conflictDup 4 7 7 11)
theorem t187723_ok : checkTreeNode 12 85 14 [1,5,0,2,8,9,13,12,11,4,3] [] [] t187723 = true := by
  decide +kernel
def t187722 : CertTree := (.conflictDup 1 3 8 11)
theorem t187722_ok : checkTreeNode 12 85 14 [1,5,13,2,8,9,0,12,11,4,3] [] [] t187722 = true := by
  decide +kernel
def t187721 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t187721_ok : checkTreeNode 12 85 14 [1,5,0,2,8,9,0,12,11,4,3] [13] [] t187721 = true := by
  decide +kernel
def t187720 : CertTree := (.conflictDup 3 7 7 11)
theorem t187720_ok : checkTreeNode 12 85 14 [1,5,0,2,8,9,12,13,11,4,3] [] [] t187720 = true := by
  decide +kernel
def t187719 : CertTree := (.conflictDup 1 3 8 11)
theorem t187719_ok : checkTreeNode 12 85 14 [1,5,13,2,8,9,12,0,11,4,3] [] [] t187719 = true := by
  decide +kernel
def t187718 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187718_ok : checkTreeNode 12 85 14 [1,5,0,2,8,9,12,0,11,4,3] [13] [] t187718 = true := by
  decide +kernel
def t187717 : CertTree := (.conflictDup 4 6 8 10)
theorem t187717_ok : checkTreeNode 12 85 14 [1,5,0,2,8,9,12,11,13,4,3] [] [] t187717 = true := by
  decide +kernel
def t187716 : CertTree := (.conflictDup 2 5 6 8)
theorem t187716_ok : checkTreeNode 12 85 14 [1,5,13,2,8,9,12,11,0,4,3] [] [] t187716 = true := by
  decide +kernel
def t187715 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187715_ok : checkTreeNode 12 85 14 [1,5,0,2,8,9,12,11,0,4,3] [13] [] t187715 = true := by
  decide +kernel
def t187714 : CertTree := (.conflictDup 5 7 8 11)
theorem t187714_ok : checkTreeNode 12 85 14 [1,5,0,2,8,9,11,12,13,4,3] [] [] t187714 = true := by
  decide +kernel
def t187713 : CertTree := (.conflictDup 2 5 6 8)
theorem t187713_ok : checkTreeNode 12 85 14 [1,5,13,2,8,9,11,12,0,4,3] [] [] t187713 = true := by
  decide +kernel
def t187712 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187712_ok : checkTreeNode 12 85 14 [1,5,0,2,8,9,11,12,0,4,3] [13] [] t187712 = true := by
  decide +kernel
def t187583 : CertTree := (.conflictDup 3 5 8 11)
theorem t187583_ok : checkTreeNode 12 85 14 [1,5,0,2,13,10,9,12,8,3,4] [] [] t187583 = true := by
  decide +kernel
def t187582 : CertTree := (.conflictDup 2 4 8 11)
theorem t187582_ok : checkTreeNode 12 85 14 [1,5,13,2,0,10,9,12,8,3,4] [] [] t187582 = true := by
  decide +kernel
def t187581 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187581_ok : checkTreeNode 12 85 14 [1,5,0,2,0,10,9,12,8,3,4] [13] [] t187581 = true := by
  decide +kernel
def t187580 : CertTree := (.conflictDup 3 6 7 10)
theorem t187580_ok : checkTreeNode 12 85 14 [1,5,0,2,12,10,9,13,8,3,4] [] [] t187580 = true := by
  decide +kernel
def t187579 : CertTree := (.conflictDup 2 4 8 11)
theorem t187579_ok : checkTreeNode 12 85 14 [1,5,13,2,12,10,9,0,8,3,4] [] [] t187579 = true := by
  decide +kernel
def t187578 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187578_ok : checkTreeNode 12 85 14 [1,5,0,2,12,10,9,0,8,3,4] [13] [] t187578 = true := by
  decide +kernel
def t187577 : CertTree := (.conflictDup 3 5 8 11)
theorem t187577_ok : checkTreeNode 12 85 14 [1,5,0,2,13,9,10,12,8,3,4] [] [] t187577 = true := by
  decide +kernel
def t187576 : CertTree := (.conflictDup 2 4 8 11)
theorem t187576_ok : checkTreeNode 12 85 14 [1,5,13,2,0,9,10,12,8,3,4] [] [] t187576 = true := by
  decide +kernel
def t187575 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187575_ok : checkTreeNode 12 85 14 [1,5,0,2,0,9,10,12,8,3,4] [13] [] t187575 = true := by
  decide +kernel
def t187574 : CertTree := (.conflictDup 4 6 7 9)
theorem t187574_ok : checkTreeNode 12 85 14 [1,5,0,2,12,9,10,13,8,3,4] [] [] t187574 = true := by
  decide +kernel
def t187573 : CertTree := (.conflictDup 2 4 8 11)
theorem t187573_ok : checkTreeNode 12 85 14 [1,5,13,2,12,9,10,0,8,3,4] [] [] t187573 = true := by
  decide +kernel
def t187572 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187572_ok : checkTreeNode 12 85 14 [1,5,0,2,12,9,10,0,8,3,4] [13] [] t187572 = true := by
  decide +kernel
def t187571 : CertTree := (.conflictDup 5 7 7 10)
theorem t187571_ok : checkTreeNode 12 85 14 [1,5,0,2,10,13,9,8,11,3,4] [] [] t187571 = true := by
  decide +kernel
def t187570 : CertTree := (.conflictDup 1 3 8 11)
theorem t187570_ok : checkTreeNode 12 85 14 [1,5,13,2,10,0,9,8,11,3,4] [] [] t187570 = true := by
  decide +kernel
def t187569 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187569_ok : checkTreeNode 12 85 14 [1,5,0,2,10,0,9,8,11,3,4] [13] [] t187569 = true := by
  decide +kernel
def t187568 : CertTree := (.conflictDup 5 7 8 11)
theorem t187568_ok : checkTreeNode 12 85 14 [1,5,0,2,10,11,9,8,13,3,4] [] [] t187568 = true := by
  decide +kernel
def t187567 : CertTree := (.conflictDup 1 4 5 7)
theorem t187567_ok : checkTreeNode 12 85 14 [1,5,13,2,10,11,9,8,0,3,4] [] [] t187567 = true := by
  decide +kernel
def t187566 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187566_ok : checkTreeNode 12 85 14 [1,5,0,2,10,11,9,8,0,3,4] [13] [] t187566 = true := by
  decide +kernel
def t187565 : CertTree := (.conflictDup 5 7 7 10)
theorem t187565_ok : checkTreeNode 12 85 14 [1,5,0,2,9,13,10,8,12,3,4] [] [] t187565 = true := by
  decide +kernel
def t187564 : CertTree := (.conflictDup 0 3 8 11)
theorem t187564_ok : checkTreeNode 12 85 14 [1,5,13,2,9,0,10,8,12,3,4] [] [] t187564 = true := by
  decide +kernel
def t187563 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187563_ok : checkTreeNode 12 85 14 [1,5,0,2,9,0,10,8,12,3,4] [13] [] t187563 = true := by
  decide +kernel
def t187562 : CertTree := (.conflictDup 4 6 7 9)
theorem t187562_ok : checkTreeNode 12 85 14 [1,5,0,2,9,12,10,8,13,3,4] [] [] t187562 = true := by
  decide +kernel
def t187561 : CertTree := (.conflictDup 1 3 6 8)
theorem t187561_ok : checkTreeNode 12 85 14 [1,5,13,2,9,12,10,8,0,3,4] [] [] t187561 = true := by
  decide +kernel
def t187560 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187560_ok : checkTreeNode 12 85 14 [1,5,0,2,9,12,10,8,0,3,4] [13] [] t187560 = true := by
  decide +kernel
def t187559 : CertTree := (.conflictDup 6 8 8 11)
theorem t187559_ok : checkTreeNode 12 85 14 [1,5,0,2,9,10,12,8,13,3,4] [] [] t187559 = true := by
  decide +kernel
def t187558 : CertTree := (.conflictDup 1 4 6 8)
theorem t187558_ok : checkTreeNode 12 85 14 [1,5,13,2,9,10,12,8,0,3,4] [] [] t187558 = true := by
  decide +kernel
def t187557 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187557_ok : checkTreeNode 12 85 14 [1,5,0,2,9,10,12,8,0,3,4] [13] [] t187557 = true := by
  decide +kernel
def t187556 : CertTree := (.conflictDup 4 6 7 10)
theorem t187556_ok : checkTreeNode 12 85 14 [1,5,0,2,13,10,8,11,9,3,4] [] [] t187556 = true := by
  decide +kernel
def t187555 : CertTree := (.conflictDup 1 4 7 9)
theorem t187555_ok : checkTreeNode 12 85 14 [1,5,13,2,0,10,8,11,9,3,4] [] [] t187555 = true := by
  decide +kernel
def t187554 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187554_ok : checkTreeNode 12 85 14 [1,5,0,2,0,10,8,11,9,3,4] [13] [] t187554 = true := by
  decide +kernel
def t187553 : CertTree := (.branch false t201982 [(2,t201983),(7,t201984)])
theorem t187553_ok : checkTreeNode 12 85 14 [1,5,0,2,11,10,8,0,9,3,4] [] [] t187553 = true := by
  dsimp only [t187553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201982_ok,t201983_ok,t201984_ok]
  decide +kernel
def t187552 : CertTree := (.conflictDup 4 6 7 10)
theorem t187552_ok : checkTreeNode 12 85 14 [1,5,0,2,10,13,8,9,11,3,4] [] [] t187552 = true := by
  decide +kernel
def t187551 : CertTree := (.conflictDup 1 3 8 11)
theorem t187551_ok : checkTreeNode 12 85 14 [1,5,13,2,10,0,8,9,11,3,4] [] [] t187551 = true := by
  decide +kernel
def t187550 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187550_ok : checkTreeNode 12 85 14 [1,5,0,2,10,0,8,9,11,3,4] [13] [] t187550 = true := by
  decide +kernel
def t187549 : CertTree := (.conflictDup 4 7 7 11)
theorem t187549_ok : checkTreeNode 12 85 14 [1,5,0,2,10,11,8,9,13,3,4] [] [] t187549 = true := by
  decide +kernel
def t187548 : CertTree := (.conflictDup 0 3 5 7)
theorem t187548_ok : checkTreeNode 12 85 14 [1,5,13,2,10,11,8,9,0,3,4] [] [] t187548 = true := by
  decide +kernel
def t187547 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187547_ok : checkTreeNode 12 85 14 [1,5,0,2,10,11,8,9,0,3,4] [13] [] t187547 = true := by
  decide +kernel
def t187546 : CertTree := (.conflictDup 4 7 7 10)
theorem t187546_ok : checkTreeNode 12 85 14 [1,5,0,2,10,9,8,13,11,3,4] [] [] t187546 = true := by
  decide +kernel
def t187545 : CertTree := (.conflictDup 1 3 8 11)
theorem t187545_ok : checkTreeNode 12 85 14 [1,5,13,2,10,9,8,0,11,3,4] [] [] t187545 = true := by
  decide +kernel
def t187544 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187544_ok : checkTreeNode 12 85 14 [1,5,0,2,10,9,8,0,11,3,4] [13] [] t187544 = true := by
  decide +kernel
def t187543 : CertTree := (.branch false t201979 [(2,t201980),(7,t201981)])
theorem t187543_ok : checkTreeNode 12 85 14 [1,5,0,2,9,12,8,0,10,3,4] [] [] t187543 = true := by
  dsimp only [t187543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201979_ok,t201980_ok,t201981_ok]
  decide +kernel
def t187542 : CertTree := (.conflictDup 4 6 7 9)
theorem t187542_ok : checkTreeNode 12 85 14 [1,5,0,2,9,13,8,10,12,3,4] [] [] t187542 = true := by
  decide +kernel
def t187541 : CertTree := (.conflictDup 0 3 8 11)
theorem t187541_ok : checkTreeNode 12 85 14 [1,5,13,2,9,0,8,10,12,3,4] [] [] t187541 = true := by
  decide +kernel
def t187540 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187540_ok : checkTreeNode 12 85 14 [1,5,0,2,9,0,8,10,12,3,4] [13] [] t187540 = true := by
  decide +kernel
def t187539 : CertTree := (.conflictDup 5 7 8 11)
theorem t187539_ok : checkTreeNode 12 85 14 [1,5,0,2,9,12,8,10,13,3,4] [] [] t187539 = true := by
  decide +kernel
def t187538 : CertTree := (.conflictDup 1 3 6 8)
theorem t187538_ok : checkTreeNode 12 85 14 [1,5,13,2,9,12,8,10,0,3,4] [] [] t187538 = true := by
  decide +kernel
def t187537 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187537_ok : checkTreeNode 12 85 14 [1,5,0,2,9,12,8,10,0,3,4] [13] [] t187537 = true := by
  decide +kernel
def t187536 : CertTree := (.conflictDup 6 8 8 11)
theorem t187536_ok : checkTreeNode 12 85 14 [1,5,0,2,9,10,8,12,13,3,4] [] [] t187536 = true := by
  decide +kernel
def t187535 : CertTree := (.conflictDup 1 4 6 8)
theorem t187535_ok : checkTreeNode 12 85 14 [1,5,13,2,9,10,8,12,0,3,4] [] [] t187535 = true := by
  decide +kernel
def t187534 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187534_ok : checkTreeNode 12 85 14 [1,5,0,2,9,10,8,12,0,3,4] [13] [] t187534 = true := by
  decide +kernel
def t160354 : CertTree := (.branch false t187736 [(2,t187737),(5,t187738)])
theorem t160354_ok : checkTreeNode 12 85 13 [1,5,0,2,8,0,12,9,11,4,3] [] [] t160354 = true := by
  dsimp only [t160354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187736_ok,t187737_ok,t187738_ok]
  decide +kernel
def t160353 : CertTree := (.conflictDup 4 6 7 9)
theorem t160353_ok : checkTreeNode 12 85 13 [1,5,0,2,8,12,0,9,11,4,3] [] [] t160353 = true := by
  decide +kernel
def t160352 : CertTree := (.conflictDup 0 3 8 11)
theorem t160352_ok : checkTreeNode 12 85 13 [1,5,12,2,8,0,0,9,11,4,3] [] [] t160352 = true := by
  decide +kernel
def t160351 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t160351_ok : checkTreeNode 12 85 13 [1,5,0,2,8,0,0,9,11,4,3] [12] [] t160351 = true := by
  decide +kernel
def t160350 : CertTree := (.branch false t187733 [(2,t187734),(5,t187735)])
theorem t160350_ok : checkTreeNode 12 85 13 [1,5,0,2,8,0,11,9,12,4,3] [] [] t160350 = true := by
  dsimp only [t160350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187733_ok,t187734_ok,t187735_ok]
  decide +kernel
def t160349 : CertTree := (.conflictDup 4 6 6 8)
theorem t160349_ok : checkTreeNode 12 85 13 [1,5,0,2,8,12,11,9,0,4,3] [] [] t160349 = true := by
  decide +kernel
def t160348 : CertTree := (.conflictDup 0 4 6 8)
theorem t160348_ok : checkTreeNode 12 85 13 [1,5,12,2,8,0,11,9,0,4,3] [] [] t160348 = true := by
  decide +kernel
def t160347 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t160347_ok : checkTreeNode 12 85 13 [1,5,0,2,8,0,11,9,0,4,3] [12] [] t160347 = true := by
  decide +kernel
def t160346 : CertTree := (.conflictDup 4 6 8 11)
theorem t160346_ok : checkTreeNode 12 85 13 [1,5,0,2,8,11,0,9,12,4,3] [] [] t160346 = true := by
  decide +kernel
def t160345 : CertTree := (.conflictDup 3 6 6 8)
theorem t160345_ok : checkTreeNode 12 85 13 [1,5,0,2,8,11,12,9,0,4,3] [] [] t160345 = true := by
  decide +kernel
def t160344 : CertTree := (.conflictDup 1 4 4 6)
theorem t160344_ok : checkTreeNode 12 85 13 [1,5,12,2,8,11,0,9,0,4,3] [] [] t160344 = true := by
  decide +kernel
def t160343 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t160343_ok : checkTreeNode 12 85 13 [1,5,0,2,8,11,0,9,0,4,3] [12] [] t160343 = true := by
  decide +kernel
def t160342 : CertTree := (.branch false t187730 [(2,t187731),(5,t187732)])
theorem t160342_ok : checkTreeNode 12 85 13 [1,5,0,2,8,0,9,12,11,4,3] [] [] t160342 = true := by
  dsimp only [t160342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187730_ok,t187731_ok,t187732_ok]
  decide +kernel
def t160341 : CertTree := (.branch false t187727 [(2,t187728),(7,t187729)])
theorem t160341_ok : checkTreeNode 12 85 13 [1,5,0,2,8,12,9,0,11,4,3] [] [] t160341 = true := by
  dsimp only [t160341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187727_ok,t187728_ok,t187729_ok]
  decide +kernel
def t160340 : CertTree := (.conflictDup 0 3 8 11)
theorem t160340_ok : checkTreeNode 12 85 13 [1,5,12,2,8,0,9,0,11,4,3] [] [] t160340 = true := by
  decide +kernel
def t160339 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t160339_ok : checkTreeNode 12 85 13 [1,5,0,2,8,0,9,0,11,4,3] [12] [] t160339 = true := by
  decide +kernel
def t160338 : CertTree := (.branch false t187724 [(2,t187725),(5,t187726)])
theorem t160338_ok : checkTreeNode 12 85 13 [1,5,0,2,8,0,9,11,12,4,3] [] [] t160338 = true := by
  dsimp only [t160338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187724_ok,t187725_ok,t187726_ok]
  decide +kernel
def t160337 : CertTree := (.conflictDup 4 6 6 8)
theorem t160337_ok : checkTreeNode 12 85 13 [1,5,0,2,8,12,9,11,0,4,3] [] [] t160337 = true := by
  decide +kernel
def t160336 : CertTree := (.conflictDup 0 4 6 8)
theorem t160336_ok : checkTreeNode 12 85 13 [1,5,12,2,8,0,9,11,0,4,3] [] [] t160336 = true := by
  decide +kernel
def t160335 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t160335_ok : checkTreeNode 12 85 13 [1,5,0,2,8,0,9,11,0,4,3] [12] [] t160335 = true := by
  decide +kernel
def t160334 : CertTree := (.conflictDup 4 6 8 11)
theorem t160334_ok : checkTreeNode 12 85 13 [1,5,0,2,8,11,9,0,12,4,3] [] [] t160334 = true := by
  decide +kernel
def t160333 : CertTree := (.conflictDup 3 6 6 8)
theorem t160333_ok : checkTreeNode 12 85 13 [1,5,0,2,8,11,9,12,0,4,3] [] [] t160333 = true := by
  decide +kernel
def t160332 : CertTree := (.conflictDup 0 4 5 7)
theorem t160332_ok : checkTreeNode 12 85 13 [1,5,12,2,8,11,9,0,0,4,3] [] [] t160332 = true := by
  decide +kernel
def t160331 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t160331_ok : checkTreeNode 12 85 13 [1,5,0,2,8,11,9,0,0,4,3] [12] [] t160331 = true := by
  decide +kernel
def t160330 : CertTree := (.branch false t187721 [(2,t187722),(6,t187723)])
theorem t160330_ok : checkTreeNode 12 85 13 [1,5,0,2,8,9,0,12,11,4,3] [] [] t160330 = true := by
  dsimp only [t160330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187721_ok,t187722_ok,t187723_ok]
  decide +kernel
def t160329 : CertTree := (.branch false t187718 [(2,t187719),(7,t187720)])
theorem t160329_ok : checkTreeNode 12 85 13 [1,5,0,2,8,9,12,0,11,4,3] [] [] t160329 = true := by
  dsimp only [t160329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187718_ok,t187719_ok,t187720_ok]
  decide +kernel
def t160328 : CertTree := (.conflictDup 0 3 8 11)
theorem t160328_ok : checkTreeNode 12 85 13 [1,5,12,2,8,9,0,0,11,4,3] [] [] t160328 = true := by
  decide +kernel
def t160327 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t160327_ok : checkTreeNode 12 85 13 [1,5,0,2,8,9,0,0,11,4,3] [12] [] t160327 = true := by
  decide +kernel
def t160326 : CertTree := (.conflictDup 3 6 8 11)
theorem t160326_ok : checkTreeNode 12 85 13 [1,5,0,2,8,9,0,11,12,4,3] [] [] t160326 = true := by
  decide +kernel
def t160325 : CertTree := (.branch false t187715 [(2,t187716),(8,t187717)])
theorem t160325_ok : checkTreeNode 12 85 13 [1,5,0,2,8,9,12,11,0,4,3] [] [] t160325 = true := by
  dsimp only [t160325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187715_ok,t187716_ok,t187717_ok]
  decide +kernel
def t160324 : CertTree := (.conflictDup 1 3 4 6)
theorem t160324_ok : checkTreeNode 12 85 13 [1,5,12,2,8,9,0,11,0,4,3] [] [] t160324 = true := by
  decide +kernel
def t160323 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t160323_ok : checkTreeNode 12 85 13 [1,5,0,2,8,9,0,11,0,4,3] [12] [] t160323 = true := by
  decide +kernel
def t160322 : CertTree := (.conflictDup 3 6 8 11)
theorem t160322_ok : checkTreeNode 12 85 13 [1,5,0,2,8,9,11,0,12,4,3] [] [] t160322 = true := by
  decide +kernel
def t160321 : CertTree := (.branch false t187712 [(2,t187713),(8,t187714)])
theorem t160321_ok : checkTreeNode 12 85 13 [1,5,0,2,8,9,11,12,0,4,3] [] [] t160321 = true := by
  dsimp only [t160321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187712_ok,t187713_ok,t187714_ok]
  decide +kernel
def t160320 : CertTree := (.conflictDup 0 4 5 7)
theorem t160320_ok : checkTreeNode 12 85 13 [1,5,12,2,8,9,11,0,0,4,3] [] [] t160320 = true := by
  decide +kernel
def t160319 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t160319_ok : checkTreeNode 12 85 13 [1,5,0,2,8,9,11,0,0,4,3] [12] [] t160319 = true := by
  decide +kernel
def t160044 : CertTree := (.branch false t187581 [(2,t187582),(4,t187583)])
theorem t160044_ok : checkTreeNode 12 85 13 [1,5,0,2,0,10,9,12,8,3,4] [] [] t160044 = true := by
  dsimp only [t160044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187581_ok,t187582_ok,t187583_ok]
  decide +kernel
def t160043 : CertTree := (.branch false t187578 [(2,t187579),(7,t187580)])
theorem t160043_ok : checkTreeNode 12 85 13 [1,5,0,2,12,10,9,0,8,3,4] [] [] t160043 = true := by
  dsimp only [t160043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187578_ok,t187579_ok,t187580_ok]
  decide +kernel
def t160042 : CertTree := (.conflictDup 1 4 5 7)
theorem t160042_ok : checkTreeNode 12 85 13 [1,5,12,2,0,10,9,0,8,3,4] [] [] t160042 = true := by
  decide +kernel
def t160041 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t160041_ok : checkTreeNode 12 85 13 [1,5,0,2,0,10,9,0,8,3,4] [12] [] t160041 = true := by
  decide +kernel
def t160040 : CertTree := (.branch false t187575 [(2,t187576),(4,t187577)])
theorem t160040_ok : checkTreeNode 12 85 13 [1,5,0,2,0,9,10,12,8,3,4] [] [] t160040 = true := by
  dsimp only [t160040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187575_ok,t187576_ok,t187577_ok]
  decide +kernel
def t160039 : CertTree := (.branch false t187572 [(2,t187573),(7,t187574)])
theorem t160039_ok : checkTreeNode 12 85 13 [1,5,0,2,12,9,10,0,8,3,4] [] [] t160039 = true := by
  dsimp only [t160039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187572_ok,t187573_ok,t187574_ok]
  decide +kernel
def t160038 : CertTree := (.conflictDup 1 4 5 7)
theorem t160038_ok : checkTreeNode 12 85 13 [1,5,12,2,0,9,10,0,8,3,4] [] [] t160038 = true := by
  decide +kernel
def t160037 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t160037_ok : checkTreeNode 12 85 13 [1,5,0,2,0,9,10,0,8,3,4] [12] [] t160037 = true := by
  decide +kernel
def t160036 : CertTree := (.conflictDup 5 7 8 11)
theorem t160036_ok : checkTreeNode 12 85 13 [1,5,0,2,11,10,9,8,12,3,4] [] [] t160036 = true := by
  decide +kernel
def t160035 : CertTree := (.conflictDup 1 3 6 8)
theorem t160035_ok : checkTreeNode 12 85 13 [1,5,12,2,11,10,9,8,0,3,4] [] [] t160035 = true := by
  decide +kernel
def t160034 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t160034_ok : checkTreeNode 12 85 13 [1,5,0,2,11,10,9,8,0,3,4] [12] [] t160034 = true := by
  decide +kernel
def t160033 : CertTree := (.branch false t187569 [(2,t187570),(5,t187571)])
theorem t160033_ok : checkTreeNode 12 85 13 [1,5,0,2,10,0,9,8,11,3,4] [] [] t160033 = true := by
  dsimp only [t160033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187569_ok,t187570_ok,t187571_ok]
  decide +kernel
def t160032 : CertTree := (.branch false t187566 [(2,t187567),(8,t187568)])
theorem t160032_ok : checkTreeNode 12 85 13 [1,5,0,2,10,11,9,8,0,3,4] [] [] t160032 = true := by
  dsimp only [t160032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187566_ok,t187567_ok,t187568_ok]
  decide +kernel
def t160031 : CertTree := (.conflictDup 4 6 7 10)
theorem t160031_ok : checkTreeNode 12 85 13 [1,5,0,2,12,9,11,8,10,3,4] [] [] t160031 = true := by
  decide +kernel
def t160030 : CertTree := (.conflictDup 1 3 8 11)
theorem t160030_ok : checkTreeNode 12 85 13 [1,5,12,2,0,9,11,8,10,3,4] [] [] t160030 = true := by
  decide +kernel
def t160029 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160029_ok : checkTreeNode 12 85 13 [1,5,0,2,0,9,11,8,10,3,4] [12] [] t160029 = true := by
  decide +kernel
def t160028 : CertTree := (.conflictDup 5 7 8 11)
theorem t160028_ok : checkTreeNode 12 85 13 [1,5,0,2,11,9,10,8,12,3,4] [] [] t160028 = true := by
  decide +kernel
def t160027 : CertTree := (.conflictDup 0 3 6 8)
theorem t160027_ok : checkTreeNode 12 85 13 [1,5,12,2,11,9,10,8,0,3,4] [] [] t160027 = true := by
  decide +kernel
def t160026 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t160026_ok : checkTreeNode 12 85 13 [1,5,0,2,11,9,10,8,0,3,4] [12] [] t160026 = true := by
  decide +kernel
def t160025 : CertTree := (.branch false t187563 [(2,t187564),(5,t187565)])
theorem t160025_ok : checkTreeNode 12 85 13 [1,5,0,2,9,0,10,8,12,3,4] [] [] t160025 = true := by
  dsimp only [t160025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187563_ok,t187564_ok,t187565_ok]
  decide +kernel
def t160024 : CertTree := (.branch false t187560 [(2,t187561),(8,t187562)])
theorem t160024_ok : checkTreeNode 12 85 13 [1,5,0,2,9,12,10,8,0,3,4] [] [] t160024 = true := by
  dsimp only [t160024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187560_ok,t187561_ok,t187562_ok]
  decide +kernel
def t160023 : CertTree := (.conflictDup 0 3 6 8)
theorem t160023_ok : checkTreeNode 12 85 13 [1,5,12,2,9,0,10,8,0,3,4] [] [] t160023 = true := by
  decide +kernel
def t160022 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t160022_ok : checkTreeNode 12 85 13 [1,5,0,2,9,0,10,8,0,3,4] [12] [] t160022 = true := by
  decide +kernel
def t160021 : CertTree := (.conflictDup 4 6 8 11)
theorem t160021_ok : checkTreeNode 12 85 13 [1,5,0,2,9,10,0,8,12,3,4] [] [] t160021 = true := by
  decide +kernel
def t160020 : CertTree := (.branch false t187557 [(2,t187558),(8,t187559)])
theorem t160020_ok : checkTreeNode 12 85 13 [1,5,0,2,9,10,12,8,0,3,4] [] [] t160020 = true := by
  dsimp only [t160020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187557_ok,t187558_ok,t187559_ok]
  decide +kernel
def t160019 : CertTree := (.conflictDup 1 4 4 6)
theorem t160019_ok : checkTreeNode 12 85 13 [1,5,12,2,9,10,0,8,0,3,4] [] [] t160019 = true := by
  decide +kernel
def t160018 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t160018_ok : checkTreeNode 12 85 13 [1,5,0,2,9,10,0,8,0,3,4] [12] [] t160018 = true := by
  decide +kernel
def t160017 : CertTree := (.branch false t187554 [(2,t187555),(4,t187556)])
theorem t160017_ok : checkTreeNode 12 85 13 [1,5,0,2,0,10,8,11,9,3,4] [] [] t160017 = true := by
  dsimp only [t160017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187554_ok,t187555_ok,t187556_ok]
  decide +kernel
def t160016 : CertTree := (.advance 3 5 t187553)
theorem t160016_ok : checkTreeNode 12 85 13 [1,5,0,2,11,10,8,0,9,3,4] [] [] t160016 = true := by
  dsimp only [t160016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187553_ok]
  decide +kernel
def t160015 : CertTree := (.conflictDup 4 6 7 9)
theorem t160015_ok : checkTreeNode 12 85 13 [1,5,0,2,11,10,8,9,12,3,4] [] [] t160015 = true := by
  decide +kernel
def t160014 : CertTree := (.conflictDup 1 3 6 8)
theorem t160014_ok : checkTreeNode 12 85 13 [1,5,12,2,11,10,8,9,0,3,4] [] [] t160014 = true := by
  decide +kernel
def t160013 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t160013_ok : checkTreeNode 12 85 13 [1,5,0,2,11,10,8,9,0,3,4] [12] [] t160013 = true := by
  decide +kernel
def t160012 : CertTree := (.branch false t187550 [(2,t187551),(5,t187552)])
theorem t160012_ok : checkTreeNode 12 85 13 [1,5,0,2,10,0,8,9,11,3,4] [] [] t160012 = true := by
  dsimp only [t160012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187550_ok,t187551_ok,t187552_ok]
  decide +kernel
def t160011 : CertTree := (.branch false t187547 [(2,t187548),(8,t187549)])
theorem t160011_ok : checkTreeNode 12 85 13 [1,5,0,2,10,11,8,9,0,3,4] [] [] t160011 = true := by
  dsimp only [t160011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187547_ok,t187548_ok,t187549_ok]
  decide +kernel
def t160010 : CertTree := (.conflictDup 3 6 7 9)
theorem t160010_ok : checkTreeNode 12 85 13 [1,5,0,2,11,9,8,10,12,3,4] [] [] t160010 = true := by
  decide +kernel
def t160009 : CertTree := (.conflictDup 0 3 6 8)
theorem t160009_ok : checkTreeNode 12 85 13 [1,5,12,2,11,9,8,10,0,3,4] [] [] t160009 = true := by
  decide +kernel
def t160008 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t160008_ok : checkTreeNode 12 85 13 [1,5,0,2,11,9,8,10,0,3,4] [12] [] t160008 = true := by
  decide +kernel
def t160007 : CertTree := (.branch false t187544 [(2,t187545),(7,t187546)])
theorem t160007_ok : checkTreeNode 12 85 13 [1,5,0,2,10,9,8,0,11,3,4] [] [] t160007 = true := by
  dsimp only [t160007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187544_ok,t187545_ok,t187546_ok]
  decide +kernel
def t160006 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t160006_ok : checkTreeNode 12 85 13 [1,5,0,2,9,0,8,12,10,3,4] [] [] t160006 = true := by
  decide +kernel
def t160005 : CertTree := (.advance 8 10 t187543)
theorem t160005_ok : checkTreeNode 12 85 13 [1,5,0,2,9,12,8,0,10,3,4] [] [] t160005 = true := by
  dsimp only [t160005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187543_ok]
  decide +kernel
def t160004 : CertTree := (.conflictDup 1 3 8 11)
theorem t160004_ok : checkTreeNode 12 85 13 [1,5,12,2,9,0,8,0,10,3,4] [] [] t160004 = true := by
  decide +kernel
def t160003 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t160003_ok : checkTreeNode 12 85 13 [1,5,0,2,9,0,8,0,10,3,4] [12] [] t160003 = true := by
  decide +kernel
def t160002 : CertTree := (.branch false t187540 [(2,t187541),(5,t187542)])
theorem t160002_ok : checkTreeNode 12 85 13 [1,5,0,2,9,0,8,10,12,3,4] [] [] t160002 = true := by
  dsimp only [t160002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187540_ok,t187541_ok,t187542_ok]
  decide +kernel
def t160001 : CertTree := (.branch false t187537 [(2,t187538),(8,t187539)])
theorem t160001_ok : checkTreeNode 12 85 13 [1,5,0,2,9,12,8,10,0,3,4] [] [] t160001 = true := by
  dsimp only [t160001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187537_ok,t187538_ok,t187539_ok]
  decide +kernel
def t160000 : CertTree := (.conflictDup 0 3 6 8)
theorem t160000_ok : checkTreeNode 12 85 13 [1,5,12,2,9,0,8,10,0,3,4] [] [] t160000 = true := by
  decide +kernel
def t159999 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t159999_ok : checkTreeNode 12 85 13 [1,5,0,2,9,0,8,10,0,3,4] [12] [] t159999 = true := by
  decide +kernel
def t159998 : CertTree := (.conflictDup 4 6 8 11)
theorem t159998_ok : checkTreeNode 12 85 13 [1,5,0,2,9,10,8,0,12,3,4] [] [] t159998 = true := by
  decide +kernel
def t159997 : CertTree := (.branch false t187534 [(2,t187535),(8,t187536)])
theorem t159997_ok : checkTreeNode 12 85 13 [1,5,0,2,9,10,8,12,0,3,4] [] [] t159997 = true := by
  dsimp only [t159997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187534_ok,t187535_ok,t187536_ok]
  decide +kernel
def t159996 : CertTree := (.conflictDup 0 3 5 7)
theorem t159996_ok : checkTreeNode 12 85 13 [1,5,12,2,9,10,8,0,0,3,4] [] [] t159996 = true := by
  decide +kernel
def t159995 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t159995_ok : checkTreeNode 12 85 13 [1,5,0,2,9,10,8,0,0,3,4] [12] [] t159995 = true := by
  decide +kernel
def t121962 : CertTree := (.branch false t160351 [(2,t160352),(5,t160353),(6,t160354)])
theorem t121962_ok : checkTreeNode 12 85 12 [1,5,0,2,8,0,0,9,11,4,3] [] [] t121962 = true := by
  dsimp only [t121962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160351_ok,t160352_ok,t160353_ok,t160354_ok]
  decide +kernel
def t121961 : CertTree := (.branch false t160347 [(2,t160348),(5,t160349),(8,t160350)])
theorem t121961_ok : checkTreeNode 12 85 12 [1,5,0,2,8,0,11,9,0,4,3] [] [] t121961 = true := by
  dsimp only [t121961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160347_ok,t160348_ok,t160349_ok,t160350_ok]
  decide +kernel
def t121960 : CertTree := (.branch false t160343 [(2,t160344),(6,t160345),(8,t160346)])
theorem t121960_ok : checkTreeNode 12 85 12 [1,5,0,2,8,11,0,9,0,4,3] [] [] t121960 = true := by
  dsimp only [t121960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160343_ok,t160344_ok,t160345_ok,t160346_ok]
  decide +kernel
def t121959 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t121959_ok : checkTreeNode 12 85 12 [1,5,11,2,8,0,0,9,0,4,3] [] [] t121959 = true := by
  decide +kernel
def t121958 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t121958_ok : checkTreeNode 12 85 12 [1,5,0,2,8,0,0,9,0,4,3] [11] [] t121958 = true := by
  decide +kernel
def t121957 : CertTree := (.branch false t160339 [(2,t160340),(5,t160341),(7,t160342)])
theorem t121957_ok : checkTreeNode 12 85 12 [1,5,0,2,8,0,9,0,11,4,3] [] [] t121957 = true := by
  dsimp only [t121957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160339_ok,t160340_ok,t160341_ok,t160342_ok]
  decide +kernel
def t121956 : CertTree := (.branch false t160335 [(2,t160336),(5,t160337),(8,t160338)])
theorem t121956_ok : checkTreeNode 12 85 12 [1,5,0,2,8,0,9,11,0,4,3] [] [] t121956 = true := by
  dsimp only [t121956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160335_ok,t160336_ok,t160337_ok,t160338_ok]
  decide +kernel
def t121955 : CertTree := (.branch false t160331 [(2,t160332),(7,t160333),(8,t160334)])
theorem t121955_ok : checkTreeNode 12 85 12 [1,5,0,2,8,11,9,0,0,4,3] [] [] t121955 = true := by
  dsimp only [t121955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160331_ok,t160332_ok,t160333_ok,t160334_ok]
  decide +kernel
def t121954 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t121954_ok : checkTreeNode 12 85 12 [1,5,11,2,8,0,9,0,0,4,3] [] [] t121954 = true := by
  decide +kernel
def t121953 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t121953_ok : checkTreeNode 12 85 12 [1,5,0,2,8,0,9,0,0,4,3] [11] [] t121953 = true := by
  decide +kernel
def t121952 : CertTree := (.branch false t160327 [(2,t160328),(6,t160329),(7,t160330)])
theorem t121952_ok : checkTreeNode 12 85 12 [1,5,0,2,8,9,0,0,11,4,3] [] [] t121952 = true := by
  dsimp only [t121952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160327_ok,t160328_ok,t160329_ok,t160330_ok]
  decide +kernel
def t121951 : CertTree := (.branch false t160323 [(2,t160324),(6,t160325),(8,t160326)])
theorem t121951_ok : checkTreeNode 12 85 12 [1,5,0,2,8,9,0,11,0,4,3] [] [] t121951 = true := by
  dsimp only [t121951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160323_ok,t160324_ok,t160325_ok,t160326_ok]
  decide +kernel
def t121950 : CertTree := (.branch false t160319 [(2,t160320),(7,t160321),(8,t160322)])
theorem t121950_ok : checkTreeNode 12 85 12 [1,5,0,2,8,9,11,0,0,4,3] [] [] t121950 = true := by
  dsimp only [t121950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160319_ok,t160320_ok,t160321_ok,t160322_ok]
  decide +kernel
def t121949 : CertTree := (.conflictDup 0 3 4 6)
theorem t121949_ok : checkTreeNode 12 85 12 [1,5,11,2,8,9,0,0,0,4,3] [] [] t121949 = true := by
  decide +kernel
def t121948 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t121948_ok : checkTreeNode 12 85 12 [1,5,0,2,8,9,0,0,0,4,3] [11] [] t121948 = true := by
  decide +kernel
def t121465 : CertTree := (.branch false t160041 [(2,t160042),(4,t160043),(7,t160044)])
theorem t121465_ok : checkTreeNode 12 85 12 [1,5,0,2,0,10,9,0,8,3,4] [] [] t121465 = true := by
  dsimp only [t121465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160041_ok,t160042_ok,t160043_ok,t160044_ok]
  decide +kernel
def t121464 : CertTree := (.branch false t160037 [(2,t160038),(4,t160039),(7,t160040)])
theorem t121464_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,10,0,8,3,4] [] [] t121464 = true := by
  dsimp only [t121464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160037_ok,t160038_ok,t160039_ok,t160040_ok]
  decide +kernel
def t121463 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t121463_ok : checkTreeNode 12 85 12 [1,5,0,2,0,10,11,8,9,3,4] [] [] t121463 = true := by
  decide +kernel
def t121462 : CertTree := (.dual 10003 [(1429,p 0x2239cc2c418820c2),(4285,p 0x39ce)] [])
theorem t121462_ok : checkTreeNode 12 85 12 [1,5,0,2,11,10,0,8,9,3,4] [] [] t121462 = true := by
  decide +kernel
def t121461 : CertTree := (.conflictDup 1 3 8 11)
theorem t121461_ok : checkTreeNode 12 85 12 [1,5,11,2,0,10,0,8,9,3,4] [] [] t121461 = true := by
  decide +kernel
def t121460 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121460_ok : checkTreeNode 12 85 12 [1,5,0,2,0,10,0,8,9,3,4] [11] [] t121460 = true := by
  decide +kernel
def t121459 : CertTree := (.conflictDup 5 7 7 9)
theorem t121459_ok : checkTreeNode 12 85 12 [1,5,0,2,0,10,9,8,11,3,4] [] [] t121459 = true := by
  decide +kernel
def t121458 : CertTree := (.branch false t160034 [(2,t160035),(8,t160036)])
theorem t121458_ok : checkTreeNode 12 85 12 [1,5,0,2,11,10,9,8,0,3,4] [] [] t121458 = true := by
  dsimp only [t121458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160034_ok,t160035_ok,t160036_ok]
  decide +kernel
def t121457 : CertTree := (.conflictDup 0 3 6 8)
theorem t121457_ok : checkTreeNode 12 85 12 [1,5,11,2,0,10,9,8,0,3,4] [] [] t121457 = true := by
  decide +kernel
def t121456 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121456_ok : checkTreeNode 12 85 12 [1,5,0,2,0,10,9,8,0,3,4] [11] [] t121456 = true := by
  decide +kernel
def t121455 : CertTree := (.advance 3 5 t160033)
theorem t121455_ok : checkTreeNode 12 85 12 [1,5,0,2,10,0,9,8,11,3,4] [] [] t121455 = true := by
  dsimp only [t121455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160033_ok]
  decide +kernel
def t121454 : CertTree := (.advance 3 5 t160032)
theorem t121454_ok : checkTreeNode 12 85 12 [1,5,0,2,10,11,9,8,0,3,4] [] [] t121454 = true := by
  dsimp only [t121454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160032_ok]
  decide +kernel
def t121453 : CertTree := (.conflictDup 0 3 6 8)
theorem t121453_ok : checkTreeNode 12 85 12 [1,5,11,2,10,0,9,8,0,3,4] [] [] t121453 = true := by
  decide +kernel
def t121452 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t121452_ok : checkTreeNode 12 85 12 [1,5,0,2,10,0,9,8,0,3,4] [11] [] t121452 = true := by
  decide +kernel
def t121451 : CertTree := (.branch false t160029 [(2,t160030),(4,t160031)])
theorem t121451_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,11,8,10,3,4] [] [] t121451 = true := by
  dsimp only [t121451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160029_ok,t160030_ok,t160031_ok]
  decide +kernel
def t121450 : CertTree := (.conflictDup 3 5 8 10)
theorem t121450_ok : checkTreeNode 12 85 12 [1,5,0,2,11,9,0,8,10,3,4] [] [] t121450 = true := by
  decide +kernel
def t121449 : CertTree := (.conflictDup 0 3 8 11)
theorem t121449_ok : checkTreeNode 12 85 12 [1,5,11,2,0,9,0,8,10,3,4] [] [] t121449 = true := by
  decide +kernel
def t121448 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121448_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,0,8,10,3,4] [11] [] t121448 = true := by
  decide +kernel
def t121447 : CertTree := (.conflictDup 6 8 8 11)
theorem t121447_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,10,8,11,3,4] [] [] t121447 = true := by
  decide +kernel
def t121446 : CertTree := (.branch false t160026 [(2,t160027),(8,t160028)])
theorem t121446_ok : checkTreeNode 12 85 12 [1,5,0,2,11,9,10,8,0,3,4] [] [] t121446 = true := by
  dsimp only [t121446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160026_ok,t160027_ok,t160028_ok]
  decide +kernel
def t121445 : CertTree := (.conflictDup 1 4 6 8)
theorem t121445_ok : checkTreeNode 12 85 12 [1,5,11,2,0,9,10,8,0,3,4] [] [] t121445 = true := by
  decide +kernel
def t121444 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121444_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,10,8,0,3,4] [11] [] t121444 = true := by
  decide +kernel
def t121443 : CertTree := (.conflictDup 4 6 7 9)
theorem t121443_ok : checkTreeNode 12 85 12 [1,5,0,2,10,9,0,8,11,3,4] [] [] t121443 = true := by
  decide +kernel
def t121442 : CertTree := (.conflictDup 4 6 6 8)
theorem t121442_ok : checkTreeNode 12 85 12 [1,5,0,2,10,9,11,8,0,3,4] [] [] t121442 = true := by
  decide +kernel
def t121441 : CertTree := (.conflictDup 0 4 4 6)
theorem t121441_ok : checkTreeNode 12 85 12 [1,5,11,2,10,9,0,8,0,3,4] [] [] t121441 = true := by
  decide +kernel
def t121440 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t121440_ok : checkTreeNode 12 85 12 [1,5,0,2,10,9,0,8,0,3,4] [11] [] t121440 = true := by
  decide +kernel
def t121439 : CertTree := (.branch false t160022 [(2,t160023),(5,t160024),(8,t160025)])
theorem t121439_ok : checkTreeNode 12 85 12 [1,5,0,2,9,0,10,8,0,3,4] [] [] t121439 = true := by
  dsimp only [t121439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160022_ok,t160023_ok,t160024_ok,t160025_ok]
  decide +kernel
def t121438 : CertTree := (.branch false t160018 [(2,t160019),(6,t160020),(8,t160021)])
theorem t121438_ok : checkTreeNode 12 85 12 [1,5,0,2,9,10,0,8,0,3,4] [] [] t121438 = true := by
  dsimp only [t121438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160018_ok,t160019_ok,t160020_ok,t160021_ok]
  decide +kernel
def t121437 : CertTree := (.conflictDup 5 7 7 9)
theorem t121437_ok : checkTreeNode 12 85 12 [1,5,0,2,0,11,8,10,9,3,4] [] [] t121437 = true := by
  decide +kernel
def t121436 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t121436_ok : checkTreeNode 12 85 12 [1,5,0,2,11,0,8,10,9,3,4] [] [] t121436 = true := by
  decide +kernel
def t121435 : CertTree := (.conflictDup 1 3 8 11)
theorem t121435_ok : checkTreeNode 12 85 12 [1,5,11,2,0,0,8,10,9,3,4] [] [] t121435 = true := by
  decide +kernel
def t121434 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t121434_ok : checkTreeNode 12 85 12 [1,5,0,2,0,0,8,10,9,3,4] [11] [] t121434 = true := by
  decide +kernel
def t121433 : CertTree := (.advance 8 10 t160017)
theorem t121433_ok : checkTreeNode 12 85 12 [1,5,0,2,0,10,8,11,9,3,4] [] [] t121433 = true := by
  dsimp only [t121433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160017_ok]
  decide +kernel
def t121432 : CertTree := (.advance 8 10 t160016)
theorem t121432_ok : checkTreeNode 12 85 12 [1,5,0,2,11,10,8,0,9,3,4] [] [] t121432 = true := by
  dsimp only [t121432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160016_ok]
  decide +kernel
def t121431 : CertTree := (.conflictDup 1 3 8 11)
theorem t121431_ok : checkTreeNode 12 85 12 [1,5,11,2,0,10,8,0,9,3,4] [] [] t121431 = true := by
  decide +kernel
def t121430 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121430_ok : checkTreeNode 12 85 12 [1,5,0,2,0,10,8,0,9,3,4] [11] [] t121430 = true := by
  decide +kernel
def t121429 : CertTree := (.conflictDup 5 7 8 11)
theorem t121429_ok : checkTreeNode 12 85 12 [1,5,0,2,0,10,8,9,11,3,4] [] [] t121429 = true := by
  decide +kernel
def t121428 : CertTree := (.branch false t160013 [(2,t160014),(8,t160015)])
theorem t121428_ok : checkTreeNode 12 85 12 [1,5,0,2,11,10,8,9,0,3,4] [] [] t121428 = true := by
  dsimp only [t121428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160013_ok,t160014_ok,t160015_ok]
  decide +kernel
def t121427 : CertTree := (.conflictDup 0 3 6 8)
theorem t121427_ok : checkTreeNode 12 85 12 [1,5,11,2,0,10,8,9,0,3,4] [] [] t121427 = true := by
  decide +kernel
def t121426 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121426_ok : checkTreeNode 12 85 12 [1,5,0,2,0,10,8,9,0,3,4] [11] [] t121426 = true := by
  decide +kernel
def t121425 : CertTree := (.advance 3 5 t160012)
theorem t121425_ok : checkTreeNode 12 85 12 [1,5,0,2,10,0,8,9,11,3,4] [] [] t121425 = true := by
  dsimp only [t121425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160012_ok]
  decide +kernel
def t121424 : CertTree := (.advance 3 5 t160011)
theorem t121424_ok : checkTreeNode 12 85 12 [1,5,0,2,10,11,8,9,0,3,4] [] [] t121424 = true := by
  dsimp only [t121424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160011_ok]
  decide +kernel
def t121423 : CertTree := (.conflictDup 0 3 6 8)
theorem t121423_ok : checkTreeNode 12 85 12 [1,5,11,2,10,0,8,9,0,3,4] [] [] t121423 = true := by
  decide +kernel
def t121422 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t121422_ok : checkTreeNode 12 85 12 [1,5,0,2,10,0,8,9,0,3,4] [11] [] t121422 = true := by
  decide +kernel
def t121421 : CertTree := (.conflictDup 6 8 8 11)
theorem t121421_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,8,10,11,3,4] [] [] t121421 = true := by
  decide +kernel
def t121420 : CertTree := (.branch false t160008 [(2,t160009),(8,t160010)])
theorem t121420_ok : checkTreeNode 12 85 12 [1,5,0,2,11,9,8,10,0,3,4] [] [] t121420 = true := by
  dsimp only [t121420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160008_ok,t160009_ok,t160010_ok]
  decide +kernel
def t121419 : CertTree := (.conflictDup 1 4 6 8)
theorem t121419_ok : checkTreeNode 12 85 12 [1,5,11,2,0,9,8,10,0,3,4] [] [] t121419 = true := by
  decide +kernel
def t121418 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121418_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,8,10,0,3,4] [11] [] t121418 = true := by
  decide +kernel
def t121417 : CertTree := (.advance 3 5 t160007)
theorem t121417_ok : checkTreeNode 12 85 12 [1,5,0,2,10,9,8,0,11,3,4] [] [] t121417 = true := by
  dsimp only [t121417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160007_ok]
  decide +kernel
def t121416 : CertTree := (.conflictDup 4 6 6 8)
theorem t121416_ok : checkTreeNode 12 85 12 [1,5,0,2,10,9,8,11,0,3,4] [] [] t121416 = true := by
  decide +kernel
def t121415 : CertTree := (.conflictDup 0 3 5 7)
theorem t121415_ok : checkTreeNode 12 85 12 [1,5,11,2,10,9,8,0,0,3,4] [] [] t121415 = true := by
  decide +kernel
def t121414 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t121414_ok : checkTreeNode 12 85 12 [1,5,0,2,10,9,8,0,0,3,4] [11] [] t121414 = true := by
  decide +kernel
def t121413 : CertTree := (.branch false t160003 [(2,t160004),(5,t160005),(7,t160006)])
theorem t121413_ok : checkTreeNode 12 85 12 [1,5,0,2,9,0,8,0,10,3,4] [] [] t121413 = true := by
  dsimp only [t121413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160003_ok,t160004_ok,t160005_ok,t160006_ok]
  decide +kernel
def t121412 : CertTree := (.branch false t159999 [(2,t160000),(5,t160001),(8,t160002)])
theorem t121412_ok : checkTreeNode 12 85 12 [1,5,0,2,9,0,8,10,0,3,4] [] [] t121412 = true := by
  dsimp only [t121412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159999_ok,t160000_ok,t160001_ok,t160002_ok]
  decide +kernel
def t121411 : CertTree := (.branch false t159995 [(2,t159996),(7,t159997),(8,t159998)])
theorem t121411_ok : checkTreeNode 12 85 12 [1,5,0,2,9,10,8,0,0,3,4] [] [] t121411 = true := by
  dsimp only [t121411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159995_ok,t159996_ok,t159997_ok,t159998_ok]
  decide +kernel
def t85001 : CertTree := (.branch false t121958 [(2,t121959),(5,t121960),(6,t121961),(8,t121962)])
theorem t85001_ok : checkTreeNode 12 85 11 [1,5,0,2,8,0,0,9,0,4,3] [] [] t85001 = true := by
  dsimp only [t85001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121958_ok,t121959_ok,t121960_ok,t121961_ok,t121962_ok]
  decide +kernel
def t85000 : CertTree := (.branch false t121953 [(2,t121954),(5,t121955),(7,t121956),(8,t121957)])
theorem t85000_ok : checkTreeNode 12 85 11 [1,5,0,2,8,0,9,0,0,4,3] [] [] t85000 = true := by
  dsimp only [t85000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121953_ok,t121954_ok,t121955_ok,t121956_ok,t121957_ok]
  decide +kernel
def t84999 : CertTree := (.branch false t121948 [(2,t121949),(6,t121950),(7,t121951),(8,t121952)])
theorem t84999_ok : checkTreeNode 12 85 11 [1,5,0,2,8,9,0,0,0,4,3] [] [] t84999 = true := by
  dsimp only [t84999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121948_ok,t121949_ok,t121950_ok,t121951_ok,t121952_ok]
  decide +kernel
def t84453 : CertTree := (.dual 10003 [(1429,p 0x89a31482c418820c2),(2857,p 0x1a294a)] [])
theorem t84453_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,9,10,8,3,4] [] [] t84453 = true := by
  decide +kernel
def t84452 : CertTree := (.advance 8 10 t121465)
theorem t84452_ok : checkTreeNode 12 85 11 [1,5,0,2,0,10,9,0,8,3,4] [] [] t84452 = true := by
  dsimp only [t84452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121465_ok]
  decide +kernel
def t84451 : CertTree := (.dual 2 [(1,p 0x10840631820c6),(1,p 0x8420318c)] [])
theorem t84451_ok : checkTreeNode 12 85 11 [1,5,0,2,10,0,9,0,8,3,4] [] [] t84451 = true := by
  decide +kernel
def t84450 : CertTree := (.conflictDup 1 3 8 11)
theorem t84450_ok : checkTreeNode 12 85 11 [1,5,10,2,0,0,9,0,8,3,4] [] [] t84450 = true := by
  decide +kernel
def t84449 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t84449_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,9,0,8,3,4] [10] [] t84449 = true := by
  decide +kernel
def t84448 : CertTree := (.dual 10002 [(833,p 0x1320e61a314824418820c2),(834,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t84448_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,0,10,8,3,4] [] [] t84448 = true := by
  decide +kernel
def t84447 : CertTree := (.advance 8 10 t121464)
theorem t84447_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,10,0,8,3,4] [] [] t84447 = true := by
  dsimp only [t84447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121464_ok]
  decide +kernel
def t84446 : CertTree := (.dual 10003 [(1429,p 0xaa239cc2c418820c2),(4285,p 0x2239ce),(1429,p 0x39ce)] [])
theorem t84446_ok : checkTreeNode 12 85 11 [1,5,0,2,10,9,0,0,8,3,4] [] [] t84446 = true := by
  decide +kernel
def t84445 : CertTree := (.conflictDup 1 3 8 11)
theorem t84445_ok : checkTreeNode 12 85 11 [1,5,10,2,0,9,0,0,8,3,4] [] [] t84445 = true := by
  decide +kernel
def t84444 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t84444_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,0,0,8,3,4] [10] [] t84444 = true := by
  decide +kernel
def t84443 : CertTree := (.dual 10003 [(1429,p 0x89a31482c418820c2),(2857,p 0x1a294a)] [])
theorem t84443_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,10,8,9,3,4] [] [] t84443 = true := by
  decide +kernel
def t84442 : CertTree := (.branch false t121460 [(2,t121461),(4,t121462),(6,t121463)])
theorem t84442_ok : checkTreeNode 12 85 11 [1,5,0,2,0,10,0,8,9,3,4] [] [] t84442 = true := by
  dsimp only [t84442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121460_ok,t121461_ok,t121462_ok,t121463_ok]
  decide +kernel
def t84441 : CertTree := (.conflictDup 3 5 8 10)
theorem t84441_ok : checkTreeNode 12 85 11 [1,5,0,2,10,0,0,8,9,3,4] [] [] t84441 = true := by
  decide +kernel
def t84440 : CertTree := (.conflictDup 0 3 8 11)
theorem t84440_ok : checkTreeNode 12 85 11 [1,5,10,2,0,0,0,8,9,3,4] [] [] t84440 = true := by
  decide +kernel
def t84439 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t84439_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,0,8,9,3,4] [10] [] t84439 = true := by
  decide +kernel
def t84438 : CertTree := (.conflictDup 6 8 8 11)
theorem t84438_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,9,8,10,3,4] [] [] t84438 = true := by
  decide +kernel
def t84437 : CertTree := (.branch false t121456 [(2,t121457),(4,t121458),(8,t121459)])
theorem t84437_ok : checkTreeNode 12 85 11 [1,5,0,2,0,10,9,8,0,3,4] [] [] t84437 = true := by
  dsimp only [t84437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121456_ok,t121457_ok,t121458_ok,t121459_ok]
  decide +kernel
def t84436 : CertTree := (.branch false t121452 [(2,t121453),(5,t121454),(8,t121455)])
theorem t84436_ok : checkTreeNode 12 85 11 [1,5,0,2,10,0,9,8,0,3,4] [] [] t84436 = true := by
  dsimp only [t84436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121452_ok,t121453_ok,t121454_ok,t121455_ok]
  decide +kernel
def t84435 : CertTree := (.conflictDup 1 4 6 8)
theorem t84435_ok : checkTreeNode 12 85 11 [1,5,10,2,0,0,9,8,0,3,4] [] [] t84435 = true := by
  decide +kernel
def t84434 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t84434_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,9,8,0,3,4] [10] [] t84434 = true := by
  decide +kernel
def t84433 : CertTree := (.branch false t121448 [(2,t121449),(4,t121450),(6,t121451)])
theorem t84433_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,0,8,10,3,4] [] [] t84433 = true := by
  dsimp only [t84433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121448_ok,t121449_ok,t121450_ok,t121451_ok]
  decide +kernel
def t84432 : CertTree := (.branch false t121444 [(2,t121445),(4,t121446),(8,t121447)])
theorem t84432_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,10,8,0,3,4] [] [] t84432 = true := by
  dsimp only [t84432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121444_ok,t121445_ok,t121446_ok,t121447_ok]
  decide +kernel
def t84431 : CertTree := (.branch false t121440 [(2,t121441),(6,t121442),(8,t121443)])
theorem t84431_ok : checkTreeNode 12 85 11 [1,5,0,2,10,9,0,8,0,3,4] [] [] t84431 = true := by
  dsimp only [t84431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121440_ok,t121441_ok,t121442_ok,t121443_ok]
  decide +kernel
def t84430 : CertTree := (.dual 5 [(1,p 0xb94941120e61a3148),(1,p 0x739c294a)] [])
theorem t84430_ok : checkTreeNode 12 85 11 [1,5,10,2,0,9,0,8,0,3,4] [] [] t84430 = true := by
  decide +kernel
def t84429 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84429_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,0,8,0,3,4] [10] [] t84429 = true := by
  decide +kernel
def t84428 : CertTree := (.dual 10003 [(1429,p 0x133c631431882c418820c2),(4285,p 0x1e318c)] [])
theorem t84428_ok : checkTreeNode 12 85 11 [1,5,0,2,9,0,0,8,10,3,4] [] [] t84428 = true := by
  decide +kernel
def t84427 : CertTree := (.advance 3 5 t121439)
theorem t84427_ok : checkTreeNode 12 85 11 [1,5,0,2,9,0,10,8,0,3,4] [] [] t84427 = true := by
  dsimp only [t84427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121439_ok]
  decide +kernel
def t84426 : CertTree := (.advance 3 5 t121438)
theorem t84426_ok : checkTreeNode 12 85 11 [1,5,0,2,9,10,0,8,0,3,4] [] [] t84426 = true := by
  dsimp only [t84426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121438_ok]
  decide +kernel
def t84425 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t84425_ok : checkTreeNode 12 85 11 [1,5,10,2,9,0,0,8,0,3,4] [] [] t84425 = true := by
  decide +kernel
def t84424 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t84424_ok : checkTreeNode 12 85 11 [1,5,0,2,9,0,0,8,0,3,4] [10] [] t84424 = true := by
  decide +kernel
def t84423 : CertTree := (.branch false t121434 [(2,t121435),(4,t121436),(5,t121437)])
theorem t84423_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,8,10,9,3,4] [] [] t84423 = true := by
  dsimp only [t84423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121434_ok,t121435_ok,t121436_ok,t121437_ok]
  decide +kernel
def t84422 : CertTree := (.branch false t121430 [(2,t121431),(4,t121432),(7,t121433)])
theorem t84422_ok : checkTreeNode 12 85 11 [1,5,0,2,0,10,8,0,9,3,4] [] [] t84422 = true := by
  dsimp only [t84422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121430_ok,t121431_ok,t121432_ok,t121433_ok]
  decide +kernel
def t84421 : CertTree := (.conflictDup 3 5 8 10)
theorem t84421_ok : checkTreeNode 12 85 11 [1,5,0,2,10,0,8,0,9,3,4] [] [] t84421 = true := by
  decide +kernel
def t84420 : CertTree := (.conflictDup 0 3 8 11)
theorem t84420_ok : checkTreeNode 12 85 11 [1,5,10,2,0,0,8,0,9,3,4] [] [] t84420 = true := by
  decide +kernel
def t84419 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t84419_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,8,0,9,3,4] [10] [] t84419 = true := by
  decide +kernel
def t84418 : CertTree := (.conflictDup 6 8 8 11)
theorem t84418_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,8,9,10,3,4] [] [] t84418 = true := by
  decide +kernel
def t84417 : CertTree := (.branch false t121426 [(2,t121427),(4,t121428),(8,t121429)])
theorem t84417_ok : checkTreeNode 12 85 11 [1,5,0,2,0,10,8,9,0,3,4] [] [] t84417 = true := by
  dsimp only [t84417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121426_ok,t121427_ok,t121428_ok,t121429_ok]
  decide +kernel
def t84416 : CertTree := (.branch false t121422 [(2,t121423),(5,t121424),(8,t121425)])
theorem t84416_ok : checkTreeNode 12 85 11 [1,5,0,2,10,0,8,9,0,3,4] [] [] t84416 = true := by
  dsimp only [t84416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121422_ok,t121423_ok,t121424_ok,t121425_ok]
  decide +kernel
def t84415 : CertTree := (.conflictDup 1 4 6 8)
theorem t84415_ok : checkTreeNode 12 85 11 [1,5,10,2,0,0,8,9,0,3,4] [] [] t84415 = true := by
  decide +kernel
def t84414 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t84414_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,8,9,0,3,4] [10] [] t84414 = true := by
  decide +kernel
def t84413 : CertTree := (.conflictDup 5 7 8 11)
theorem t84413_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,8,0,10,3,4] [] [] t84413 = true := by
  decide +kernel
def t84412 : CertTree := (.branch false t121418 [(2,t121419),(4,t121420),(8,t121421)])
theorem t84412_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,8,10,0,3,4] [] [] t84412 = true := by
  dsimp only [t84412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121418_ok,t121419_ok,t121420_ok,t121421_ok]
  decide +kernel
def t84411 : CertTree := (.branch false t121414 [(2,t121415),(7,t121416),(8,t121417)])
theorem t84411_ok : checkTreeNode 12 85 11 [1,5,0,2,10,9,8,0,0,3,4] [] [] t84411 = true := by
  dsimp only [t84411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121414_ok,t121415_ok,t121416_ok,t121417_ok]
  decide +kernel
def t84410 : CertTree := (.conflictDup 1 4 5 7)
theorem t84410_ok : checkTreeNode 12 85 11 [1,5,10,2,0,9,8,0,0,3,4] [] [] t84410 = true := by
  decide +kernel
def t84409 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84409_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,8,0,0,3,4] [10] [] t84409 = true := by
  decide +kernel
def t84408 : CertTree := (.advance 3 5 t121413)
theorem t84408_ok : checkTreeNode 12 85 11 [1,5,0,2,9,0,8,0,10,3,4] [] [] t84408 = true := by
  dsimp only [t84408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121413_ok]
  decide +kernel
def t84407 : CertTree := (.advance 3 5 t121412)
theorem t84407_ok : checkTreeNode 12 85 11 [1,5,0,2,9,0,8,10,0,3,4] [] [] t84407 = true := by
  dsimp only [t84407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121412_ok]
  decide +kernel
def t84406 : CertTree := (.advance 3 5 t121411)
theorem t84406_ok : checkTreeNode 12 85 11 [1,5,0,2,9,10,8,0,0,3,4] [] [] t84406 = true := by
  dsimp only [t84406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121411_ok]
  decide +kernel
def t84405 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t84405_ok : checkTreeNode 12 85 11 [1,5,10,2,9,0,8,0,0,3,4] [] [] t84405 = true := by
  decide +kernel
def t84404 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t84404_ok : checkTreeNode 12 85 11 [1,5,0,2,9,0,8,0,0,3,4] [10] [] t84404 = true := by
  decide +kernel
def t49040 : CertTree := (.dual 10003 [(1429,p 0x5513c631431882c418820c2),(4285,p 0x89e318c),(1429,p 0x39ce)] [])
theorem t49040_ok : checkTreeNode 12 85 10 [1,5,0,2,8,0,0,0,9,4,3] [] [] t49040 = true := by
  decide +kernel
def t49039 : CertTree := (.advance 3 5 t85001)
theorem t49039_ok : checkTreeNode 12 85 10 [1,5,0,2,8,0,0,9,0,4,3] [] [] t49039 = true := by
  dsimp only [t49039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85001_ok]
  decide +kernel
def t49038 : CertTree := (.advance 3 5 t85000)
theorem t49038_ok : checkTreeNode 12 85 10 [1,5,0,2,8,0,9,0,0,4,3] [] [] t49038 = true := by
  dsimp only [t49038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85000_ok]
  decide +kernel
def t49037 : CertTree := (.advance 3 5 t84999)
theorem t49037_ok : checkTreeNode 12 85 10 [1,5,0,2,8,9,0,0,0,4,3] [] [] t49037 = true := by
  dsimp only [t49037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84999_ok]
  decide +kernel
def t49036 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t49036_ok : checkTreeNode 12 85 10 [1,5,9,2,8,0,0,0,0,4,3] [] [] t49036 = true := by
  decide +kernel
def t49035 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t49035_ok : checkTreeNode 12 85 10 [1,5,0,2,8,0,0,0,0,4,3] [9] [] t49035 = true := by
  decide +kernel
def t48452 : CertTree := (.dual 25 [(1,p 0x2a89a31482c418820c2),(1,p 0x2a79a314824418820c2),(2,p 0x2279a314824418820c2),(8,p 0x79a294a)] [])
theorem t48452_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,0,9,8,3,4] [] [] t48452 = true := by
  decide +kernel
def t48451 : CertTree := (.branch false t84449 [(2,t84450),(4,t84451),(5,t84452),(7,t84453)])
theorem t48451_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,9,0,8,3,4] [] [] t48451 = true := by
  dsimp only [t48451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84449_ok,t84450_ok,t84451_ok,t84452_ok,t84453_ok]
  decide +kernel
def t48450 : CertTree := (.branch false t84444 [(2,t84445),(4,t84446),(6,t84447),(7,t84448)])
theorem t48450_ok : checkTreeNode 12 85 10 [1,5,0,2,0,9,0,0,8,3,4] [] [] t48450 = true := by
  dsimp only [t48450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84444_ok,t84445_ok,t84446_ok,t84447_ok,t84448_ok]
  decide +kernel
def t48449 : CertTree := (.conflictDup 3 5 8 10)
theorem t48449_ok : checkTreeNode 12 85 10 [1,5,0,2,9,0,0,0,8,3,4] [] [] t48449 = true := by
  decide +kernel
def t48448 : CertTree := (.conflictDup 0 3 8 11)
theorem t48448_ok : checkTreeNode 12 85 10 [1,5,9,2,0,0,0,0,8,3,4] [] [] t48448 = true := by
  decide +kernel
def t48447 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t48447_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,0,0,8,3,4] [9] [] t48447 = true := by
  decide +kernel
def t48446 : CertTree := (.branch false t84439 [(2,t84440),(4,t84441),(5,t84442),(6,t84443)])
theorem t48446_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,0,8,9,3,4] [] [] t48446 = true := by
  dsimp only [t48446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84439_ok,t84440_ok,t84441_ok,t84442_ok,t84443_ok]
  decide +kernel
def t48445 : CertTree := (.branch false t84434 [(2,t84435),(4,t84436),(5,t84437),(8,t84438)])
theorem t48445_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,9,8,0,3,4] [] [] t48445 = true := by
  dsimp only [t48445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84434_ok,t84435_ok,t84436_ok,t84437_ok,t84438_ok]
  decide +kernel
def t48444 : CertTree := (.branch false t84429 [(2,t84430),(4,t84431),(6,t84432),(8,t84433)])
theorem t48444_ok : checkTreeNode 12 85 10 [1,5,0,2,0,9,0,8,0,3,4] [] [] t48444 = true := by
  dsimp only [t48444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84429_ok,t84430_ok,t84431_ok,t84432_ok,t84433_ok]
  decide +kernel
def t48443 : CertTree := (.branch false t84424 [(2,t84425),(5,t84426),(6,t84427),(8,t84428)])
theorem t48443_ok : checkTreeNode 12 85 10 [1,5,0,2,9,0,0,8,0,3,4] [] [] t48443 = true := by
  dsimp only [t48443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84424_ok,t84425_ok,t84426_ok,t84427_ok,t84428_ok]
  decide +kernel
def t48442 : CertTree := (.dual 3 [(1,p 0x2d292279a2948)] [])
theorem t48442_ok : checkTreeNode 12 85 10 [1,5,9,2,0,0,0,8,0,3,4] [] [] t48442 = true := by
  decide +kernel
def t48441 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t48441_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,0,8,0,3,4] [9] [] t48441 = true := by
  decide +kernel
def t48440 : CertTree := (.branch false t84419 [(2,t84420),(4,t84421),(5,t84422),(7,t84423)])
theorem t48440_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,8,0,9,3,4] [] [] t48440 = true := by
  dsimp only [t48440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84419_ok,t84420_ok,t84421_ok,t84422_ok,t84423_ok]
  decide +kernel
def t48439 : CertTree := (.branch false t84414 [(2,t84415),(4,t84416),(5,t84417),(8,t84418)])
theorem t48439_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,8,9,0,3,4] [] [] t48439 = true := by
  dsimp only [t48439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84414_ok,t84415_ok,t84416_ok,t84417_ok,t84418_ok]
  decide +kernel
def t48438 : CertTree := (.branch false t84409 [(2,t84410),(4,t84411),(7,t84412),(8,t84413)])
theorem t48438_ok : checkTreeNode 12 85 10 [1,5,0,2,0,9,8,0,0,3,4] [] [] t48438 = true := by
  dsimp only [t48438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84409_ok,t84410_ok,t84411_ok,t84412_ok,t84413_ok]
  decide +kernel
def t48437 : CertTree := (.branch false t84404 [(2,t84405),(5,t84406),(7,t84407),(8,t84408)])
theorem t48437_ok : checkTreeNode 12 85 10 [1,5,0,2,9,0,8,0,0,3,4] [] [] t48437 = true := by
  dsimp only [t48437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84404_ok,t84405_ok,t84406_ok,t84407_ok,t84408_ok]
  decide +kernel
def t48436 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t48436_ok : checkTreeNode 12 85 10 [1,5,9,2,0,0,8,0,0,3,4] [] [] t48436 = true := by
  decide +kernel
def t48435 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t48435_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,8,0,0,3,4] [9] [] t48435 = true := by
  decide +kernel
def t25223 : CertTree := (.branch false t49035 [(2,t49036),(5,t49037),(6,t49038),(7,t49039),(8,t49040)])
theorem t25223_ok : checkTreeNode 12 85 9 [1,5,0,2,8,0,0,0,0,4,3] [] [] t25223 = true := by
  dsimp only [t25223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49035_ok,t49036_ok,t49037_ok,t49038_ok,t49039_ok,t49040_ok]
  decide +kernel
def t25222 : CertTree := (.dual 10000 [(64,p 0x175d344f18a40c51852882942),(1019,p 0x5d74d13c62902946),(63,p 0x5d34d13c62902946),(128,p 0x2e9a289e2948),(382,p 0x2e8a279a2948),(446,p 0x9a279a314a),(382,p 0x2279a294a)] [])
theorem t25222_ok : checkTreeNode 12 85 9 [1,5,8,2,0,0,0,0,0,4,3] [] [] t25222 = true := by
  decide +kernel
def t25221 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t25221_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,0,0,0,4,3] [8] [] t25221 = true := by
  decide +kernel
def t24862 : CertTree := (.branch false t48447 [(2,t48448),(4,t48449),(5,t48450),(6,t48451),(7,t48452)])
theorem t24862_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,0,0,8,3,4] [] [] t24862 = true := by
  dsimp only [t24862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48447_ok,t48448_ok,t48449_ok,t48450_ok,t48451_ok,t48452_ok]
  decide +kernel
def t24861 : CertTree := (.branch false t48441 [(2,t48442),(4,t48443),(5,t48444),(6,t48445),(8,t48446)])
theorem t24861_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,0,8,0,3,4] [] [] t24861 = true := by
  dsimp only [t24861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48441_ok,t48442_ok,t48443_ok,t48444_ok,t48445_ok,t48446_ok]
  decide +kernel
def t24860 : CertTree := (.branch false t48435 [(2,t48436),(4,t48437),(5,t48438),(7,t48439),(8,t48440)])
theorem t24860_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,8,0,0,3,4] [] [] t24860 = true := by
  dsimp only [t24860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48435_ok,t48436_ok,t48437_ok,t48438_ok,t48439_ok,t48440_ok]
  decide +kernel
end Pure12L85
