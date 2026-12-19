import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t186702 : CertTree := (.conflictDup 4 6 7 9)
theorem t186702_ok : checkTreeNode 12 85 14 [1,2,0,10,9,8,6,13,4,7,5] [] [] t186702 = true := by
  decide +kernel
def t186701 : CertTree := (.conflictDup 0 3 8 11)
theorem t186701_ok : checkTreeNode 12 85 14 [1,2,13,10,9,8,6,0,4,7,5] [] [] t186701 = true := by
  decide +kernel
def t186700 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186700_ok : checkTreeNode 12 85 14 [1,2,0,10,9,8,6,0,4,7,5] [13] [] t186700 = true := by
  decide +kernel
def t186699 : CertTree := (.conflictDup 4 7 7 10)
theorem t186699_ok : checkTreeNode 12 85 14 [1,2,0,9,10,8,6,13,4,7,5] [] [] t186699 = true := by
  decide +kernel
def t186698 : CertTree := (.conflictDup 0 3 8 11)
theorem t186698_ok : checkTreeNode 12 85 14 [1,2,13,9,10,8,6,0,4,7,5] [] [] t186698 = true := by
  decide +kernel
def t186697 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186697_ok : checkTreeNode 12 85 14 [1,2,0,9,10,8,6,0,4,7,5] [13] [] t186697 = true := by
  decide +kernel
def t186696 : CertTree := (.conflictDup 4 6 7 9)
theorem t186696_ok : checkTreeNode 12 85 14 [1,2,0,10,8,9,6,13,4,7,5] [] [] t186696 = true := by
  decide +kernel
def t186695 : CertTree := (.conflictDup 0 3 8 11)
theorem t186695_ok : checkTreeNode 12 85 14 [1,2,13,10,8,9,6,0,4,7,5] [] [] t186695 = true := by
  decide +kernel
def t186694 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186694_ok : checkTreeNode 12 85 14 [1,2,0,10,8,9,6,0,4,7,5] [13] [] t186694 = true := by
  decide +kernel
def t186693 : CertTree := (.conflictDup 4 6 6 8)
theorem t186693_ok : checkTreeNode 12 85 14 [1,2,0,8,10,9,6,13,4,7,5] [] [] t186693 = true := by
  decide +kernel
def t186692 : CertTree := (.conflictDup 0 3 8 11)
theorem t186692_ok : checkTreeNode 12 85 14 [1,2,13,8,10,9,6,0,4,7,5] [] [] t186692 = true := by
  decide +kernel
def t186691 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186691_ok : checkTreeNode 12 85 14 [1,2,0,8,10,9,6,0,4,7,5] [13] [] t186691 = true := by
  decide +kernel
def t157895 : CertTree := (.branch false t186700 [(2,t186701),(7,t186702)])
theorem t157895_ok : checkTreeNode 12 85 13 [1,2,0,10,9,8,6,0,4,7,5] [] [] t157895 = true := by
  dsimp only [t157895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186700_ok,t186701_ok,t186702_ok]
  decide +kernel
def t157894 : CertTree := (.branch false t186697 [(2,t186698),(7,t186699)])
theorem t157894_ok : checkTreeNode 12 85 13 [1,2,0,9,10,8,6,0,4,7,5] [] [] t157894 = true := by
  dsimp only [t157894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186697_ok,t186698_ok,t186699_ok]
  decide +kernel
def t157893 : CertTree := (.branch false t186694 [(2,t186695),(7,t186696)])
theorem t157893_ok : checkTreeNode 12 85 13 [1,2,0,10,8,9,6,0,4,7,5] [] [] t157893 = true := by
  dsimp only [t157893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186694_ok,t186695_ok,t186696_ok]
  decide +kernel
def t157892 : CertTree := (.branch false t186691 [(2,t186692),(7,t186693)])
theorem t157892_ok : checkTreeNode 12 85 13 [1,2,0,8,10,9,6,0,4,7,5] [] [] t157892 = true := by
  dsimp only [t157892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186691_ok,t186692_ok,t186693_ok]
  decide +kernel
def t118062 : CertTree := (.advance 9 11 t157895)
theorem t118062_ok : checkTreeNode 12 85 12 [1,2,0,10,9,8,6,0,4,7,5] [] [] t118062 = true := by
  dsimp only [t118062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157895_ok]
  decide +kernel
def t118061 : CertTree := (.advance 9 11 t157894)
theorem t118061_ok : checkTreeNode 12 85 12 [1,2,0,9,10,8,6,0,4,7,5] [] [] t118061 = true := by
  dsimp only [t118061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157894_ok]
  decide +kernel
def t118060 : CertTree := (.advance 9 11 t157893)
theorem t118060_ok : checkTreeNode 12 85 12 [1,2,0,10,8,9,6,0,4,7,5] [] [] t118060 = true := by
  dsimp only [t118060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157893_ok]
  decide +kernel
def t118059 : CertTree := (.advance 9 11 t157892)
theorem t118059_ok : checkTreeNode 12 85 12 [1,2,0,8,10,9,6,0,4,7,5] [] [] t118059 = true := by
  dsimp only [t118059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157892_ok]
  decide +kernel
def t118058 : CertTree := (.conflictDup 7 9 9 11)
theorem t118058_ok : checkTreeNode 12 85 12 [1,2,0,8,9,7,6,11,4,10,5] [] [] t118058 = true := by
  decide +kernel
def t118057 : CertTree := (.conflictDup 2 4 8 11)
theorem t118057_ok : checkTreeNode 12 85 12 [1,2,11,8,9,7,6,0,4,10,5] [] [] t118057 = true := by
  decide +kernel
def t118056 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t118056_ok : checkTreeNode 12 85 12 [1,2,0,8,9,7,6,0,4,10,5] [11] [] t118056 = true := by
  decide +kernel
def t118055 : CertTree := (.conflictDup 3 5 7 9)
theorem t118055_ok : checkTreeNode 12 85 12 [1,2,0,8,7,10,6,11,4,9,5] [] [] t118055 = true := by
  decide +kernel
def t118054 : CertTree := (.conflictDup 0 3 9 11)
theorem t118054_ok : checkTreeNode 12 85 12 [1,2,11,8,7,10,6,0,4,9,5] [] [] t118054 = true := by
  decide +kernel
def t118053 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t118053_ok : checkTreeNode 12 85 12 [1,2,0,8,7,10,6,0,4,9,5] [11] [] t118053 = true := by
  decide +kernel
def t80633 : CertTree := (.conflictDup 6 8 8 11)
theorem t80633_ok : checkTreeNode 12 85 11 [1,2,0,0,9,8,6,10,4,7,5] [] [] t80633 = true := by
  decide +kernel
def t80632 : CertTree := (.advance 8 10 t118062)
theorem t80632_ok : checkTreeNode 12 85 11 [1,2,0,10,9,8,6,0,4,7,5] [] [] t80632 = true := by
  dsimp only [t80632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118062_ok]
  decide +kernel
def t80631 : CertTree := (.conflictDup 1 3 9 11)
theorem t80631_ok : checkTreeNode 12 85 11 [1,2,10,0,9,8,6,0,4,7,5] [] [] t80631 = true := by
  decide +kernel
def t80630 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t80630_ok : checkTreeNode 12 85 11 [1,2,0,0,9,8,6,0,4,7,5] [10] [] t80630 = true := by
  decide +kernel
def t80629 : CertTree := (.conflictDup 6 8 8 11)
theorem t80629_ok : checkTreeNode 12 85 11 [1,2,0,9,0,8,6,10,4,7,5] [] [] t80629 = true := by
  decide +kernel
def t80628 : CertTree := (.advance 8 10 t118061)
theorem t80628_ok : checkTreeNode 12 85 11 [1,2,0,9,10,8,6,0,4,7,5] [] [] t80628 = true := by
  dsimp only [t80628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118061_ok]
  decide +kernel
def t80627 : CertTree := (.conflictDup 1 3 9 11)
theorem t80627_ok : checkTreeNode 12 85 11 [1,2,10,9,0,8,6,0,4,7,5] [] [] t80627 = true := by
  decide +kernel
def t80626 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80626_ok : checkTreeNode 12 85 11 [1,2,0,9,0,8,6,0,4,7,5] [10] [] t80626 = true := by
  decide +kernel
def t80625 : CertTree := (.conflictDup 6 8 8 11)
theorem t80625_ok : checkTreeNode 12 85 11 [1,2,0,0,8,9,6,10,4,7,5] [] [] t80625 = true := by
  decide +kernel
def t80624 : CertTree := (.advance 8 10 t118060)
theorem t80624_ok : checkTreeNode 12 85 11 [1,2,0,10,8,9,6,0,4,7,5] [] [] t80624 = true := by
  dsimp only [t80624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118060_ok]
  decide +kernel
def t80623 : CertTree := (.conflictDup 1 3 9 11)
theorem t80623_ok : checkTreeNode 12 85 11 [1,2,10,0,8,9,6,0,4,7,5] [] [] t80623 = true := by
  decide +kernel
def t80622 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t80622_ok : checkTreeNode 12 85 11 [1,2,0,0,8,9,6,0,4,7,5] [10] [] t80622 = true := by
  decide +kernel
def t80621 : CertTree := (.conflictDup 6 8 8 11)
theorem t80621_ok : checkTreeNode 12 85 11 [1,2,0,9,8,0,6,10,4,7,5] [] [] t80621 = true := by
  decide +kernel
def t80620 : CertTree := (.conflictDup 5 7 8 11)
theorem t80620_ok : checkTreeNode 12 85 11 [1,2,0,9,8,10,6,0,4,7,5] [] [] t80620 = true := by
  decide +kernel
def t80619 : CertTree := (.conflictDup 1 3 9 11)
theorem t80619_ok : checkTreeNode 12 85 11 [1,2,10,9,8,0,6,0,4,7,5] [] [] t80619 = true := by
  decide +kernel
def t80618 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80618_ok : checkTreeNode 12 85 11 [1,2,0,9,8,0,6,0,4,7,5] [10] [] t80618 = true := by
  decide +kernel
def t80617 : CertTree := (.conflictDup 6 8 8 11)
theorem t80617_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,6,10,4,7,5] [] [] t80617 = true := by
  decide +kernel
def t80616 : CertTree := (.advance 8 10 t118059)
theorem t80616_ok : checkTreeNode 12 85 11 [1,2,0,8,10,9,6,0,4,7,5] [] [] t80616 = true := by
  dsimp only [t80616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118059_ok]
  decide +kernel
def t80615 : CertTree := (.conflictDup 1 3 9 11)
theorem t80615_ok : checkTreeNode 12 85 11 [1,2,10,8,0,9,6,0,4,7,5] [] [] t80615 = true := by
  decide +kernel
def t80614 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80614_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,6,0,4,7,5] [10] [] t80614 = true := by
  decide +kernel
def t80613 : CertTree := (.conflictDup 6 8 8 11)
theorem t80613_ok : checkTreeNode 12 85 11 [1,2,0,8,9,0,6,10,4,7,5] [] [] t80613 = true := by
  decide +kernel
def t80612 : CertTree := (.conflictDup 5 7 8 11)
theorem t80612_ok : checkTreeNode 12 85 11 [1,2,0,8,9,10,6,0,4,7,5] [] [] t80612 = true := by
  decide +kernel
def t80611 : CertTree := (.conflictDup 1 3 9 11)
theorem t80611_ok : checkTreeNode 12 85 11 [1,2,10,8,9,0,6,0,4,7,5] [] [] t80611 = true := by
  decide +kernel
def t80610 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80610_ok : checkTreeNode 12 85 11 [1,2,0,8,9,0,6,0,4,7,5] [10] [] t80610 = true := by
  decide +kernel
def t80609 : CertTree := (.conflictDup 4 6 9 11)
theorem t80609_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,6,0,4,10,5] [] [] t80609 = true := by
  decide +kernel
def t80608 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t80608_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,6,10,4,0,5] [] [] t80608 = true := by
  decide +kernel
def t80607 : CertTree := (.conflictDup 0 3 5 7)
theorem t80607_ok : checkTreeNode 12 85 11 [1,2,10,9,8,7,6,0,4,0,5] [] [] t80607 = true := by
  decide +kernel
def t80606 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t80606_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,6,0,4,0,5] [10] [] t80606 = true := by
  decide +kernel
def t80605 : CertTree := (.conflictDup 4 6 9 11)
theorem t80605_ok : checkTreeNode 12 85 11 [1,2,9,0,8,7,6,0,4,10,5] [] [] t80605 = true := by
  decide +kernel
def t80604 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t80604_ok : checkTreeNode 12 85 11 [1,2,9,0,8,7,6,10,4,0,5] [] [] t80604 = true := by
  decide +kernel
def t80603 : CertTree := (.conflictDup 1 4 4 7)
theorem t80603_ok : checkTreeNode 12 85 11 [1,2,9,10,8,7,6,0,4,0,5] [] [] t80603 = true := by
  decide +kernel
def t80602 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t80602_ok : checkTreeNode 12 85 11 [1,2,9,0,8,7,6,0,4,0,5] [10] [] t80602 = true := by
  decide +kernel
def t80601 : CertTree := (.branch false t118056 [(2,t118057),(7,t118058)])
theorem t80601_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,6,0,4,10,5] [] [] t80601 = true := by
  dsimp only [t80601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118056_ok,t118057_ok,t118058_ok]
  decide +kernel
def t80600 : CertTree := (.conflictDup 4 6 6 8)
theorem t80600_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,6,10,4,0,5] [] [] t80600 = true := by
  decide +kernel
def t80599 : CertTree := (.conflictDup 0 3 5 7)
theorem t80599_ok : checkTreeNode 12 85 11 [1,2,10,8,9,7,6,0,4,0,5] [] [] t80599 = true := by
  decide +kernel
def t80598 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t80598_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,6,0,4,0,5] [10] [] t80598 = true := by
  decide +kernel
def t80597 : CertTree := (.conflictDup 4 7 7 10)
theorem t80597_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,6,10,4,8,5] [] [] t80597 = true := by
  decide +kernel
def t80596 : CertTree := (.conflictDup 3 5 8 11)
theorem t80596_ok : checkTreeNode 12 85 11 [1,2,0,10,7,9,6,0,4,8,5] [] [] t80596 = true := by
  decide +kernel
def t80595 : CertTree := (.conflictDup 0 3 9 11)
theorem t80595_ok : checkTreeNode 12 85 11 [1,2,10,0,7,9,6,0,4,8,5] [] [] t80595 = true := by
  decide +kernel
def t80594 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t80594_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,6,0,4,8,5] [10] [] t80594 = true := by
  decide +kernel
def t80593 : CertTree := (.conflictDup 3 5 6 8)
theorem t80593_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,6,10,4,8,5] [] [] t80593 = true := by
  decide +kernel
def t80592 : CertTree := (.conflictDup 4 6 8 11)
theorem t80592_ok : checkTreeNode 12 85 11 [1,2,0,9,7,10,6,0,4,8,5] [] [] t80592 = true := by
  decide +kernel
def t80591 : CertTree := (.conflictDup 0 3 9 11)
theorem t80591_ok : checkTreeNode 12 85 11 [1,2,10,9,7,0,6,0,4,8,5] [] [] t80591 = true := by
  decide +kernel
def t80590 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80590_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,6,0,4,8,5] [10] [] t80590 = true := by
  decide +kernel
def t80589 : CertTree := (.conflictDup 4 6 9 11)
theorem t80589_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,6,0,4,10,5] [] [] t80589 = true := by
  decide +kernel
def t80588 : CertTree := (.conflictDup 5 7 7 9)
theorem t80588_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,6,10,4,0,5] [] [] t80588 = true := by
  decide +kernel
def t80587 : CertTree := (.conflictDup 1 4 4 7)
theorem t80587_ok : checkTreeNode 12 85 11 [1,2,10,9,7,8,6,0,4,0,5] [] [] t80587 = true := by
  decide +kernel
def t80586 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t80586_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,6,0,4,0,5] [10] [] t80586 = true := by
  decide +kernel
def t80585 : CertTree := (.conflictDup 4 6 9 11)
theorem t80585_ok : checkTreeNode 12 85 11 [1,2,9,0,7,8,6,0,4,10,5] [] [] t80585 = true := by
  decide +kernel
def t80584 : CertTree := (.conflictDup 5 7 7 9)
theorem t80584_ok : checkTreeNode 12 85 11 [1,2,9,0,7,8,6,10,4,0,5] [] [] t80584 = true := by
  decide +kernel
def t80583 : CertTree := (.conflictDup 1 4 4 7)
theorem t80583_ok : checkTreeNode 12 85 11 [1,2,9,10,7,8,6,0,4,0,5] [] [] t80583 = true := by
  decide +kernel
def t80582 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t80582_ok : checkTreeNode 12 85 11 [1,2,9,0,7,8,6,0,4,0,5] [10] [] t80582 = true := by
  decide +kernel
def t80581 : CertTree := (.conflictDup 7 9 9 11)
theorem t80581_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,6,10,4,9,5] [] [] t80581 = true := by
  decide +kernel
def t80580 : CertTree := (.branch false t118053 [(2,t118054),(7,t118055)])
theorem t80580_ok : checkTreeNode 12 85 11 [1,2,0,8,7,10,6,0,4,9,5] [] [] t80580 = true := by
  dsimp only [t80580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118053_ok,t118054_ok,t118055_ok]
  decide +kernel
def t80579 : CertTree := (.conflictDup 2 4 8 11)
theorem t80579_ok : checkTreeNode 12 85 11 [1,2,10,8,7,0,6,0,4,9,5] [] [] t80579 = true := by
  decide +kernel
def t80578 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80578_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,6,0,4,9,5] [10] [] t80578 = true := by
  decide +kernel
def t80577 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t80577_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,6,10,4,8,5] [] [] t80577 = true := by
  decide +kernel
def t80576 : CertTree := (.conflictDup 3 5 8 11)
theorem t80576_ok : checkTreeNode 12 85 11 [1,2,0,7,10,9,6,0,4,8,5] [] [] t80576 = true := by
  decide +kernel
def t80575 : CertTree := (.conflictDup 0 3 9 11)
theorem t80575_ok : checkTreeNode 12 85 11 [1,2,10,7,0,9,6,0,4,8,5] [] [] t80575 = true := by
  decide +kernel
def t80574 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80574_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,6,0,4,8,5] [10] [] t80574 = true := by
  decide +kernel
def t80573 : CertTree := (.conflictDup 3 5 6 8)
theorem t80573_ok : checkTreeNode 12 85 11 [1,2,0,7,9,0,6,10,4,8,5] [] [] t80573 = true := by
  decide +kernel
def t80572 : CertTree := (.conflictDup 3 5 5 7)
theorem t80572_ok : checkTreeNode 12 85 11 [1,2,0,7,9,10,6,0,4,8,5] [] [] t80572 = true := by
  decide +kernel
def t80571 : CertTree := (.conflictDup 0 3 9 11)
theorem t80571_ok : checkTreeNode 12 85 11 [1,2,10,7,9,0,6,0,4,8,5] [] [] t80571 = true := by
  decide +kernel
def t80570 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80570_ok : checkTreeNode 12 85 11 [1,2,0,7,9,0,6,0,4,8,5] [10] [] t80570 = true := by
  decide +kernel
def t80569 : CertTree := (.conflictDup 5 7 8 10)
theorem t80569_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,6,0,4,10,5] [] [] t80569 = true := by
  decide +kernel
def t80568 : CertTree := (.conflictDup 5 7 7 9)
theorem t80568_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,6,10,4,0,5] [] [] t80568 = true := by
  decide +kernel
def t80567 : CertTree := (.conflictDup 2 4 4 6)
theorem t80567_ok : checkTreeNode 12 85 11 [1,2,10,7,9,8,6,0,4,0,5] [] [] t80567 = true := by
  decide +kernel
def t80566 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t80566_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,6,0,4,0,5] [10] [] t80566 = true := by
  decide +kernel
def t80565 : CertTree := (.conflictDup 7 9 9 11)
theorem t80565_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,6,10,4,9,5] [] [] t80565 = true := by
  decide +kernel
def t80564 : CertTree := (.conflictDup 4 6 8 11)
theorem t80564_ok : checkTreeNode 12 85 11 [1,2,0,7,8,10,6,0,4,9,5] [] [] t80564 = true := by
  decide +kernel
def t80563 : CertTree := (.conflictDup 0 3 8 10)
theorem t80563_ok : checkTreeNode 12 85 11 [1,2,10,7,8,0,6,0,4,9,5] [] [] t80563 = true := by
  decide +kernel
def t80562 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80562_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,6,0,4,9,5] [10] [] t80562 = true := by
  decide +kernel
def t44802 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t44802_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,6,9,4,7,5] [] [] t44802 = true := by
  decide +kernel
def t44801 : CertTree := (.branch false t80630 [(2,t80631),(3,t80632),(7,t80633)])
theorem t44801_ok : checkTreeNode 12 85 10 [1,2,0,0,9,8,6,0,4,7,5] [] [] t44801 = true := by
  dsimp only [t44801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80630_ok,t80631_ok,t80632_ok,t80633_ok]
  decide +kernel
def t44800 : CertTree := (.branch false t80626 [(2,t80627),(4,t80628),(7,t80629)])
theorem t44800_ok : checkTreeNode 12 85 10 [1,2,0,9,0,8,6,0,4,7,5] [] [] t44800 = true := by
  dsimp only [t44800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80626_ok,t80627_ok,t80628_ok,t80629_ok]
  decide +kernel
def t44799 : CertTree := (.conflictDup 0 3 9 11)
theorem t44799_ok : checkTreeNode 12 85 10 [1,2,9,0,0,8,6,0,4,7,5] [] [] t44799 = true := by
  decide +kernel
def t44798 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t44798_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,6,0,4,7,5] [9] [] t44798 = true := by
  decide +kernel
def t44797 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44797_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,6,9,4,7,5] [] [] t44797 = true := by
  decide +kernel
def t44796 : CertTree := (.branch false t80622 [(2,t80623),(3,t80624),(7,t80625)])
theorem t44796_ok : checkTreeNode 12 85 10 [1,2,0,0,8,9,6,0,4,7,5] [] [] t44796 = true := by
  dsimp only [t44796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80622_ok,t80623_ok,t80624_ok,t80625_ok]
  decide +kernel
def t44795 : CertTree := (.branch false t80618 [(2,t80619),(5,t80620),(7,t80621)])
theorem t44795_ok : checkTreeNode 12 85 10 [1,2,0,9,8,0,6,0,4,7,5] [] [] t44795 = true := by
  dsimp only [t44795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80618_ok,t80619_ok,t80620_ok,t80621_ok]
  decide +kernel
def t44794 : CertTree := (.conflictDup 0 3 9 11)
theorem t44794_ok : checkTreeNode 12 85 10 [1,2,9,0,8,0,6,0,4,7,5] [] [] t44794 = true := by
  decide +kernel
def t44793 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44793_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,6,0,4,7,5] [9] [] t44793 = true := by
  decide +kernel
def t44792 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44792_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,6,9,4,7,5] [] [] t44792 = true := by
  decide +kernel
def t44791 : CertTree := (.branch false t80614 [(2,t80615),(4,t80616),(7,t80617)])
theorem t44791_ok : checkTreeNode 12 85 10 [1,2,0,8,0,9,6,0,4,7,5] [] [] t44791 = true := by
  dsimp only [t44791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80614_ok,t80615_ok,t80616_ok,t80617_ok]
  decide +kernel
def t44790 : CertTree := (.branch false t80610 [(2,t80611),(5,t80612),(7,t80613)])
theorem t44790_ok : checkTreeNode 12 85 10 [1,2,0,8,9,0,6,0,4,7,5] [] [] t44790 = true := by
  dsimp only [t44790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80610_ok,t80611_ok,t80612_ok,t80613_ok]
  decide +kernel
def t44789 : CertTree := (.conflictDup 0 3 9 11)
theorem t44789_ok : checkTreeNode 12 85 10 [1,2,9,8,0,0,6,0,4,7,5] [] [] t44789 = true := by
  decide +kernel
def t44788 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t44788_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,6,0,4,7,5] [9] [] t44788 = true := by
  decide +kernel
def t44787 : CertTree := (.conflictDup 5 7 8 10)
theorem t44787_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,6,0,4,9,5] [] [] t44787 = true := by
  decide +kernel
def t44786 : CertTree := (.conflictDup 5 7 7 9)
theorem t44786_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,6,9,4,0,5] [] [] t44786 = true := by
  decide +kernel
def t44785 : CertTree := (.branch false t80606 [(2,t80607),(7,t80608),(9,t80609)])
theorem t44785_ok : checkTreeNode 12 85 10 [1,2,0,9,8,7,6,0,4,0,5] [] [] t44785 = true := by
  dsimp only [t44785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80606_ok,t80607_ok,t80608_ok,t80609_ok]
  decide +kernel
def t44784 : CertTree := (.branch false t80602 [(3,t80603),(7,t80604),(9,t80605)])
theorem t44784_ok : checkTreeNode 12 85 10 [1,2,9,0,8,7,6,0,4,0,5] [] [] t44784 = true := by
  dsimp only [t44784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80602_ok,t80603_ok,t80604_ok,t80605_ok]
  decide +kernel
def t44783 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t44783_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,6,0,4,0,5] [9] [] t44783 = true := by
  decide +kernel
def t44782 : CertTree := (.conflictDup 5 7 8 10)
theorem t44782_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,6,0,4,9,5] [] [] t44782 = true := by
  decide +kernel
def t44781 : CertTree := (.conflictDup 5 7 7 9)
theorem t44781_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,6,9,4,0,5] [] [] t44781 = true := by
  decide +kernel
def t44780 : CertTree := (.branch false t80598 [(2,t80599),(7,t80600),(9,t80601)])
theorem t44780_ok : checkTreeNode 12 85 10 [1,2,0,8,9,7,6,0,4,0,5] [] [] t44780 = true := by
  dsimp only [t44780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80598_ok,t80599_ok,t80600_ok,t80601_ok]
  decide +kernel
def t44779 : CertTree := (.dual 10000 [(833,p 0x2e5a925c941c420c3c62902946),(834,p 0x172d4926420e21061e3148),(416,p 0xb96a489420314a)] [])
theorem t44779_ok : checkTreeNode 12 85 10 [1,2,9,8,0,7,6,0,4,0,5] [] [] t44779 = true := by
  decide +kernel
def t44778 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t44778_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,6,0,4,0,5] [9] [] t44778 = true := by
  decide +kernel
def t44777 : CertTree := (.conflictDup 7 9 9 11)
theorem t44777_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,6,9,4,8,5] [] [] t44777 = true := by
  decide +kernel
def t44776 : CertTree := (.branch false t80594 [(2,t80595),(3,t80596),(7,t80597)])
theorem t44776_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,6,0,4,8,5] [] [] t44776 = true := by
  dsimp only [t44776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80594_ok,t80595_ok,t80596_ok,t80597_ok]
  decide +kernel
def t44775 : CertTree := (.branch false t80590 [(2,t80591),(5,t80592),(7,t80593)])
theorem t44775_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,6,0,4,8,5] [] [] t44775 = true := by
  dsimp only [t44775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80590_ok,t80591_ok,t80592_ok,t80593_ok]
  decide +kernel
def t44774 : CertTree := (.conflictDup 0 3 8 10)
theorem t44774_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,6,0,4,8,5] [] [] t44774 = true := by
  decide +kernel
def t44773 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44773_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,6,0,4,8,5] [9] [] t44773 = true := by
  decide +kernel
def t44772 : CertTree := (.conflictDup 5 7 9 11)
theorem t44772_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,6,0,4,9,5] [] [] t44772 = true := by
  decide +kernel
def t44771 : CertTree := (.conflictDup 4 6 6 8)
theorem t44771_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,6,9,4,0,5] [] [] t44771 = true := by
  decide +kernel
def t44770 : CertTree := (.branch false t80586 [(2,t80587),(7,t80588),(9,t80589)])
theorem t44770_ok : checkTreeNode 12 85 10 [1,2,0,9,7,8,6,0,4,0,5] [] [] t44770 = true := by
  dsimp only [t44770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80586_ok,t80587_ok,t80588_ok,t80589_ok]
  decide +kernel
def t44769 : CertTree := (.branch false t80582 [(3,t80583),(7,t80584),(9,t80585)])
theorem t44769_ok : checkTreeNode 12 85 10 [1,2,9,0,7,8,6,0,4,0,5] [] [] t44769 = true := by
  dsimp only [t44769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80582_ok,t80583_ok,t80584_ok,t80585_ok]
  decide +kernel
def t44768 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t44768_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,6,0,4,0,5] [9] [] t44768 = true := by
  decide +kernel
def t44767 : CertTree := (.branch false t80578 [(2,t80579),(5,t80580),(7,t80581)])
theorem t44767_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,6,0,4,9,5] [] [] t44767 = true := by
  dsimp only [t44767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80578_ok,t80579_ok,t80580_ok,t80581_ok]
  decide +kernel
def t44766 : CertTree := (.conflictDup 3 5 6 8)
theorem t44766_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,6,9,4,0,5] [] [] t44766 = true := by
  decide +kernel
def t44765 : CertTree := (.conflictDup 3 5 5 7)
theorem t44765_ok : checkTreeNode 12 85 10 [1,2,0,8,7,9,6,0,4,0,5] [] [] t44765 = true := by
  decide +kernel
def t44764 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t44764_ok : checkTreeNode 12 85 10 [1,2,9,8,7,0,6,0,4,0,5] [] [] t44764 = true := by
  decide +kernel
def t44763 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t44763_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,6,0,4,0,5] [9] [] t44763 = true := by
  decide +kernel
def t44762 : CertTree := (.conflictDup 7 9 9 11)
theorem t44762_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,6,9,4,8,5] [] [] t44762 = true := by
  decide +kernel
def t44761 : CertTree := (.branch false t80574 [(2,t80575),(4,t80576),(7,t80577)])
theorem t44761_ok : checkTreeNode 12 85 10 [1,2,0,7,0,9,6,0,4,8,5] [] [] t44761 = true := by
  dsimp only [t44761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80574_ok,t80575_ok,t80576_ok,t80577_ok]
  decide +kernel
def t44760 : CertTree := (.branch false t80570 [(2,t80571),(5,t80572),(7,t80573)])
theorem t44760_ok : checkTreeNode 12 85 10 [1,2,0,7,9,0,6,0,4,8,5] [] [] t44760 = true := by
  dsimp only [t44760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80570_ok,t80571_ok,t80572_ok,t80573_ok]
  decide +kernel
def t44759 : CertTree := (.conflictDup 0 3 8 10)
theorem t44759_ok : checkTreeNode 12 85 10 [1,2,9,7,0,0,6,0,4,8,5] [] [] t44759 = true := by
  decide +kernel
def t44758 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t44758_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,6,0,4,8,5] [9] [] t44758 = true := by
  decide +kernel
def t44757 : CertTree := (.conflictDup 5 7 9 11)
theorem t44757_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,6,0,4,9,5] [] [] t44757 = true := by
  decide +kernel
def t44756 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t44756_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,6,9,4,0,5] [] [] t44756 = true := by
  decide +kernel
def t44755 : CertTree := (.branch false t80566 [(2,t80567),(7,t80568),(9,t80569)])
theorem t44755_ok : checkTreeNode 12 85 10 [1,2,0,7,9,8,6,0,4,0,5] [] [] t44755 = true := by
  dsimp only [t44755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80566_ok,t80567_ok,t80568_ok,t80569_ok]
  decide +kernel
def t44754 : CertTree := (.dual 10000 [(833,p 0x2e5a925c941c420c3c62902946),(834,p 0x172d4926420e21061e3148),(416,p 0xb96a489420314a)] [])
theorem t44754_ok : checkTreeNode 12 85 10 [1,2,9,7,0,8,6,0,4,0,5] [] [] t44754 = true := by
  decide +kernel
def t44753 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t44753_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,6,0,4,0,5] [9] [] t44753 = true := by
  decide +kernel
def t44752 : CertTree := (.branch false t80562 [(2,t80563),(5,t80564),(7,t80565)])
theorem t44752_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,6,0,4,9,5] [] [] t44752 = true := by
  dsimp only [t44752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80562_ok,t80563_ok,t80564_ok,t80565_ok]
  decide +kernel
def t44751 : CertTree := (.conflictDup 3 5 6 8)
theorem t44751_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,6,9,4,0,5] [] [] t44751 = true := by
  decide +kernel
def t44750 : CertTree := (.conflictDup 3 5 5 7)
theorem t44750_ok : checkTreeNode 12 85 10 [1,2,0,7,8,9,6,0,4,0,5] [] [] t44750 = true := by
  decide +kernel
def t44749 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t44749_ok : checkTreeNode 12 85 10 [1,2,9,7,8,0,6,0,4,0,5] [] [] t44749 = true := by
  decide +kernel
def t44748 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t44748_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,6,0,4,0,5] [9] [] t44748 = true := by
  decide +kernel
def t22724 : CertTree := (.conflictDup 7 9 9 11)
theorem t22724_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,6,8,4,7,5] [] [] t22724 = true := by
  decide +kernel
def t22723 : CertTree := (.branch false t44798 [(2,t44799),(3,t44800),(4,t44801),(7,t44802)])
theorem t22723_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,6,0,4,7,5] [] [] t22723 = true := by
  dsimp only [t22723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44798_ok,t44799_ok,t44800_ok,t44801_ok,t44802_ok]
  decide +kernel
def t22722 : CertTree := (.branch false t44793 [(2,t44794),(3,t44795),(5,t44796),(7,t44797)])
theorem t22722_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,6,0,4,7,5] [] [] t22722 = true := by
  dsimp only [t22722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44793_ok,t44794_ok,t44795_ok,t44796_ok,t44797_ok]
  decide +kernel
def t22721 : CertTree := (.branch false t44788 [(2,t44789),(4,t44790),(5,t44791),(7,t44792)])
theorem t22721_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,6,0,4,7,5] [] [] t22721 = true := by
  dsimp only [t22721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44788_ok,t44789_ok,t44790_ok,t44791_ok,t44792_ok]
  decide +kernel
def t22720 : CertTree := (.conflictDup 0 3 8 10)
theorem t22720_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,6,0,4,7,5] [] [] t22720 = true := by
  decide +kernel
def t22719 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t22719_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,6,0,4,7,5] [8] [] t22719 = true := by
  decide +kernel
def t22718 : CertTree := (.conflictDup 5 7 9 11)
theorem t22718_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,6,0,4,8,5] [] [] t22718 = true := by
  decide +kernel
def t22717 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t22717_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,6,8,4,0,5] [] [] t22717 = true := by
  decide +kernel
def t22716 : CertTree := (.branch false t44783 [(2,t44784),(3,t44785),(7,t44786),(9,t44787)])
theorem t22716_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,6,0,4,0,5] [] [] t22716 = true := by
  dsimp only [t22716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44783_ok,t44784_ok,t44785_ok,t44786_ok,t44787_ok]
  decide +kernel
def t22715 : CertTree := (.branch false t44778 [(2,t44779),(4,t44780),(7,t44781),(9,t44782)])
theorem t22715_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,6,0,4,0,5] [] [] t22715 = true := by
  dsimp only [t22715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44778_ok,t44779_ok,t44780_ok,t44781_ok,t44782_ok]
  decide +kernel
def t22714 : CertTree := (.dual 11 [(2,p 0x172d49264a0e21061e58841842082102),(1,p 0x2e529221081a2108)] [])
theorem t22714_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,6,0,4,0,5] [] [] t22714 = true := by
  decide +kernel
def t22713 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t22713_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,6,0,4,0,5] [8] [] t22713 = true := by
  decide +kernel
def t22712 : CertTree := (.branch false t44773 [(2,t44774),(3,t44775),(5,t44776),(7,t44777)])
theorem t22712_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,6,0,4,8,5] [] [] t22712 = true := by
  dsimp only [t22712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44773_ok,t44774_ok,t44775_ok,t44776_ok,t44777_ok]
  decide +kernel
def t22711 : CertTree := (.dual 33 [(2,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0x172d4916a40b51c890628d2c518828c2),(2,p 0x5cb52478c628b1c318818c2)] [])
theorem t22711_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,6,8,4,0,5] [] [] t22711 = true := by
  decide +kernel
def t22710 : CertTree := (.branch false t44768 [(2,t44769),(3,t44770),(7,t44771),(9,t44772)])
theorem t22710_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,6,0,4,0,5] [] [] t22710 = true := by
  dsimp only [t22710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44768_ok,t44769_ok,t44770_ok,t44771_ok,t44772_ok]
  decide +kernel
def t22709 : CertTree := (.branch false t44763 [(2,t44764),(5,t44765),(7,t44766),(9,t44767)])
theorem t22709_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,6,0,4,0,5] [] [] t22709 = true := by
  dsimp only [t22709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44763_ok,t44764_ok,t44765_ok,t44766_ok,t44767_ok]
  decide +kernel
def t22708 : CertTree := (.dual 16 [(3,p 0x172d49264a0e3c731458841842082102),(1,p 0x172d49264a0e3c73142108)] [])
theorem t22708_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,6,0,4,0,5] [] [] t22708 = true := by
  decide +kernel
def t22707 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t22707_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,6,0,4,0,5] [8] [] t22707 = true := by
  decide +kernel
def t22706 : CertTree := (.branch false t44758 [(2,t44759),(4,t44760),(5,t44761),(7,t44762)])
theorem t22706_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,6,0,4,8,5] [] [] t22706 = true := by
  dsimp only [t22706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44758_ok,t44759_ok,t44760_ok,t44761_ok,t44762_ok]
  decide +kernel
def t22705 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e314824418820c2)] [])
theorem t22705_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,6,8,4,0,5] [] [] t22705 = true := by
  decide +kernel
def t22704 : CertTree := (.branch false t44753 [(2,t44754),(4,t44755),(7,t44756),(9,t44757)])
theorem t22704_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,6,0,4,0,5] [] [] t22704 = true := by
  dsimp only [t22704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44753_ok,t44754_ok,t44755_ok,t44756_ok,t44757_ok]
  decide +kernel
def t22703 : CertTree := (.branch false t44748 [(2,t44749),(5,t44750),(7,t44751),(9,t44752)])
theorem t22703_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,6,0,4,0,5] [] [] t22703 = true := by
  dsimp only [t22703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44748_ok,t44749_ok,t44750_ok,t44751_ok,t44752_ok]
  decide +kernel
def t22702 : CertTree := (.dual 10000 [(64,p 0x172d492e4a0e44f18a40c51852882942),(1019,p 0x5cb524b9283913c62902946),(63,p 0x5cb52499283913c62902946),(128,p 0x2e5a924c841c89e2948),(382,p 0x2e5a9244841c79a2948),(382,p 0x5a9421081a314a),(64,p 0x529421081a314a),(382,p 0x529421081a294a)] [])
theorem t22702_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,6,0,4,0,5] [] [] t22702 = true := by
  decide +kernel
def t22701 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t22701_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,6,0,4,0,5] [8] [] t22701 = true := by
  decide +kernel
def t10979 : CertTree := (.branch false t22719 [(2,t22720),(3,t22721),(4,t22722),(5,t22723),(7,t22724)])
theorem t10979_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,0,4,7,5] [] [] t10979 = true := by
  dsimp only [t10979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22719_ok,t22720_ok,t22721_ok,t22722_ok,t22723_ok,t22724_ok]
  decide +kernel
def t10978 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t10978_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,7,4,0,5] [] [] t10978 = true := by
  decide +kernel
def t10977 : CertTree := (.branch false t22713 [(2,t22714),(3,t22715),(4,t22716),(7,t22717),(9,t22718)])
theorem t10977_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,6,0,4,0,5] [] [] t10977 = true := by
  dsimp only [t10977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22713_ok,t22714_ok,t22715_ok,t22716_ok,t22717_ok,t22718_ok]
  decide +kernel
def t10976 : CertTree := (.branch false t22707 [(2,t22708),(3,t22709),(5,t22710),(7,t22711),(9,t22712)])
theorem t10976_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,6,0,4,0,5] [] [] t10976 = true := by
  dsimp only [t10976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22707_ok,t22708_ok,t22709_ok,t22710_ok,t22711_ok,t22712_ok]
  decide +kernel
def t10975 : CertTree := (.branch false t22701 [(2,t22702),(4,t22703),(5,t22704),(7,t22705),(9,t22706)])
theorem t10975_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,6,0,4,0,5] [] [] t10975 = true := by
  dsimp only [t10975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22701_ok,t22702_ok,t22703_ok,t22704_ok,t22705_ok,t22706_ok]
  decide +kernel
def t10974 : CertTree := (.dual 10000 [(1951,p 0x2e5a924c941c79e58841842082102),(244,p 0x2e52924c941c79a2108),(244,p 0xb94a49325071e314a),(244,p 0x2e529221081e294a)] [])
theorem t10974_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,6,0,4,0,5] [] [] t10974 = true := by
  decide +kernel
def t10973 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t10973_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,0,4,0,5] [7] [] t10973 = true := by
  decide +kernel
def t4490 : CertTree := (.dual 6 [(1,p 0x5cb5245a904d13cd24418820c2)] [])
theorem t4490_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,6,4,0,5] [] [] t4490 = true := by
  decide +kernel
def t4489 : CertTree := (.branch false t10973 [(2,t10974),(3,t10975),(4,t10976),(5,t10977),(7,t10978),(9,t10979)])
theorem t4489_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,6,0,4,0,5] [] [] t4489 = true := by
  dsimp only [t4489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10973_ok,t10974_ok,t10975_ok,t10976_ok,t10977_ok,t10978_ok,t10979_ok]
  decide +kernel
end Pure12L85
