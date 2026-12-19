import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208573 : CertTree := (.conflictDup 3 7 7 11)
theorem t208573_ok : checkTreeNode 12 85 16 [1,4,14,8,12,9,2,15,6,7,3] [] [] t208573 = true := by
  decide +kernel
def t208572 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t208572_ok : checkTreeNode 12 85 16 [1,4,14,8,12,9,2,0,6,7,3] [15] [] t208572 = true := by
  decide +kernel
def t202655 : CertTree := (.conflictDup 6 8 8 11)
theorem t202655_ok : checkTreeNode 12 85 15 [1,4,0,12,8,9,2,14,6,7,3] [] [] t202655 = true := by
  decide +kernel
def t202654 : CertTree := (.conflictDup 0 3 4 7)
theorem t202654_ok : checkTreeNode 12 85 15 [1,4,14,12,8,9,2,0,6,7,3] [] [] t202654 = true := by
  decide +kernel
def t202653 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202653_ok : checkTreeNode 12 85 15 [1,4,0,12,8,9,2,0,6,7,3] [14] [] t202653 = true := by
  decide +kernel
def t202652 : CertTree := (.conflictDup 6 8 8 11)
theorem t202652_ok : checkTreeNode 12 85 15 [1,4,0,8,12,9,2,14,6,7,3] [] [] t202652 = true := by
  decide +kernel
def t202651 : CertTree := (.branch false t208572 [(7,t208573)])
theorem t202651_ok : checkTreeNode 12 85 15 [1,4,14,8,12,9,2,0,6,7,3] [] [] t202651 = true := by
  dsimp only [t202651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208572_ok,t208573_ok]
  decide +kernel
def t202650 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202650_ok : checkTreeNode 12 85 15 [1,4,0,8,12,9,2,0,6,7,3] [14] [] t202650 = true := by
  decide +kernel
def t189238 : CertTree := (.branch false t202653 [(2,t202654),(7,t202655)])
theorem t189238_ok : checkTreeNode 12 85 14 [1,4,0,12,8,9,2,0,6,7,3] [] [] t189238 = true := by
  dsimp only [t189238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202653_ok,t202654_ok,t202655_ok]
  decide +kernel
def t189237 : CertTree := (.branch false t202650 [(2,t202651),(7,t202652)])
theorem t189237_ok : checkTreeNode 12 85 14 [1,4,0,8,12,9,2,0,6,7,3] [] [] t189237 = true := by
  dsimp only [t189237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202650_ok,t202651_ok,t202652_ok]
  decide +kernel
def t189236 : CertTree := (.conflictDup 4 6 7 9)
theorem t189236_ok : checkTreeNode 12 85 14 [1,4,0,10,12,7,2,13,6,8,3] [] [] t189236 = true := by
  decide +kernel
def t189235 : CertTree := (.conflictDup 1 3 8 11)
theorem t189235_ok : checkTreeNode 12 85 14 [1,4,13,10,12,7,2,0,6,8,3] [] [] t189235 = true := by
  decide +kernel
def t189234 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189234_ok : checkTreeNode 12 85 14 [1,4,0,10,12,7,2,0,6,8,3] [13] [] t189234 = true := by
  decide +kernel
def t189233 : CertTree := (.conflictDup 4 6 7 9)
theorem t189233_ok : checkTreeNode 12 85 14 [1,4,0,7,9,10,2,13,6,8,3] [] [] t189233 = true := by
  decide +kernel
def t189232 : CertTree := (.conflictDup 1 3 8 11)
theorem t189232_ok : checkTreeNode 12 85 14 [1,4,13,7,9,10,2,0,6,8,3] [] [] t189232 = true := by
  decide +kernel
def t189231 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189231_ok : checkTreeNode 12 85 14 [1,4,0,7,9,10,2,0,6,8,3] [13] [] t189231 = true := by
  decide +kernel
def t162739 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t162739_ok : checkTreeNode 12 85 13 [1,4,0,0,8,9,2,12,6,7,3] [] [] t162739 = true := by
  decide +kernel
def t162738 : CertTree := (.advance 8 10 t189238)
theorem t162738_ok : checkTreeNode 12 85 13 [1,4,0,12,8,9,2,0,6,7,3] [] [] t162738 = true := by
  dsimp only [t162738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189238_ok]
  decide +kernel
def t162737 : CertTree := (.conflictDup 1 3 8 11)
theorem t162737_ok : checkTreeNode 12 85 13 [1,4,12,0,8,9,2,0,6,7,3] [] [] t162737 = true := by
  decide +kernel
def t162736 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t162736_ok : checkTreeNode 12 85 13 [1,4,0,0,8,9,2,0,6,7,3] [12] [] t162736 = true := by
  decide +kernel
def t162735 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t162735_ok : checkTreeNode 12 85 13 [1,4,0,8,0,9,2,12,6,7,3] [] [] t162735 = true := by
  decide +kernel
def t162734 : CertTree := (.advance 8 10 t189237)
theorem t162734_ok : checkTreeNode 12 85 13 [1,4,0,8,12,9,2,0,6,7,3] [] [] t162734 = true := by
  dsimp only [t162734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189237_ok]
  decide +kernel
def t162733 : CertTree := (.conflictDup 1 3 8 11)
theorem t162733_ok : checkTreeNode 12 85 13 [1,4,12,8,0,9,2,0,6,7,3] [] [] t162733 = true := by
  decide +kernel
def t162732 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162732_ok : checkTreeNode 12 85 13 [1,4,0,8,0,9,2,0,6,7,3] [12] [] t162732 = true := by
  decide +kernel
def t162731 : CertTree := (.conflictDup 6 8 8 10)
theorem t162731_ok : checkTreeNode 12 85 13 [1,4,0,10,0,7,2,12,6,8,3] [] [] t162731 = true := by
  decide +kernel
def t162730 : CertTree := (.branch false t189234 [(2,t189235),(7,t189236)])
theorem t162730_ok : checkTreeNode 12 85 13 [1,4,0,10,12,7,2,0,6,8,3] [] [] t162730 = true := by
  dsimp only [t162730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189234_ok,t189235_ok,t189236_ok]
  decide +kernel
def t162729 : CertTree := (.conflictDup 0 3 8 11)
theorem t162729_ok : checkTreeNode 12 85 13 [1,4,12,10,0,7,2,0,6,8,3] [] [] t162729 = true := by
  decide +kernel
def t162728 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162728_ok : checkTreeNode 12 85 13 [1,4,0,10,0,7,2,0,6,8,3] [12] [] t162728 = true := by
  decide +kernel
def t162727 : CertTree := (.branch false t189231 [(2,t189232),(7,t189233)])
theorem t162727_ok : checkTreeNode 12 85 13 [1,4,0,7,9,10,2,0,6,8,3] [] [] t162727 = true := by
  dsimp only [t162727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189231_ok,t189232_ok,t189233_ok]
  decide +kernel
def t124788 : CertTree := (.branch false t162736 [(2,t162737),(3,t162738),(7,t162739)])
theorem t124788_ok : checkTreeNode 12 85 12 [1,4,0,0,8,9,2,0,6,7,3] [] [] t124788 = true := by
  dsimp only [t124788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162736_ok,t162737_ok,t162738_ok,t162739_ok]
  decide +kernel
def t124787 : CertTree := (.conflictDup 6 8 8 10)
theorem t124787_ok : checkTreeNode 12 85 12 [1,4,0,9,8,0,2,11,6,7,3] [] [] t124787 = true := by
  decide +kernel
def t124786 : CertTree := (.conflictDup 5 7 8 10)
theorem t124786_ok : checkTreeNode 12 85 12 [1,4,0,9,8,11,2,0,6,7,3] [] [] t124786 = true := by
  decide +kernel
def t124785 : CertTree := (.conflictDup 0 3 8 11)
theorem t124785_ok : checkTreeNode 12 85 12 [1,4,11,9,8,0,2,0,6,7,3] [] [] t124785 = true := by
  decide +kernel
def t124784 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t124784_ok : checkTreeNode 12 85 12 [1,4,0,9,8,0,2,0,6,7,3] [11] [] t124784 = true := by
  decide +kernel
def t124783 : CertTree := (.branch false t162732 [(2,t162733),(4,t162734),(7,t162735)])
theorem t124783_ok : checkTreeNode 12 85 12 [1,4,0,8,0,9,2,0,6,7,3] [] [] t124783 = true := by
  dsimp only [t124783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162732_ok,t162733_ok,t162734_ok,t162735_ok]
  decide +kernel
def t124782 : CertTree := (.conflictDup 6 8 8 10)
theorem t124782_ok : checkTreeNode 12 85 12 [1,4,0,8,9,0,2,11,6,7,3] [] [] t124782 = true := by
  decide +kernel
def t124781 : CertTree := (.conflictDup 5 7 8 10)
theorem t124781_ok : checkTreeNode 12 85 12 [1,4,0,8,9,11,2,0,6,7,3] [] [] t124781 = true := by
  decide +kernel
def t124780 : CertTree := (.conflictDup 0 3 8 11)
theorem t124780_ok : checkTreeNode 12 85 12 [1,4,11,8,9,0,2,0,6,7,3] [] [] t124780 = true := by
  decide +kernel
def t124779 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t124779_ok : checkTreeNode 12 85 12 [1,4,0,8,9,0,2,0,6,7,3] [11] [] t124779 = true := by
  decide +kernel
def t124778 : CertTree := (.branch false t162728 [(2,t162729),(4,t162730),(7,t162731)])
theorem t124778_ok : checkTreeNode 12 85 12 [1,4,0,10,0,7,2,0,6,8,3] [] [] t124778 = true := by
  dsimp only [t124778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162728_ok,t162729_ok,t162730_ok,t162731_ok]
  decide +kernel
def t124777 : CertTree := (.conflictDup 6 8 9 11)
theorem t124777_ok : checkTreeNode 12 85 12 [1,4,0,0,8,7,2,11,6,10,3] [] [] t124777 = true := by
  decide +kernel
def t124776 : CertTree := (.conflictDup 3 5 8 11)
theorem t124776_ok : checkTreeNode 12 85 12 [1,4,0,11,8,7,2,0,6,10,3] [] [] t124776 = true := by
  decide +kernel
def t124775 : CertTree := (.conflictDup 0 3 8 10)
theorem t124775_ok : checkTreeNode 12 85 12 [1,4,11,0,8,7,2,0,6,10,3] [] [] t124775 = true := by
  decide +kernel
def t124774 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t124774_ok : checkTreeNode 12 85 12 [1,4,0,0,8,7,2,0,6,10,3] [11] [] t124774 = true := by
  decide +kernel
def t124773 : CertTree := (.conflictDup 6 8 9 11)
theorem t124773_ok : checkTreeNode 12 85 12 [1,4,0,8,0,7,2,11,6,10,3] [] [] t124773 = true := by
  decide +kernel
def t124772 : CertTree := (.conflictDup 3 5 8 11)
theorem t124772_ok : checkTreeNode 12 85 12 [1,4,0,8,11,7,2,0,6,10,3] [] [] t124772 = true := by
  decide +kernel
def t124771 : CertTree := (.conflictDup 2 4 8 11)
theorem t124771_ok : checkTreeNode 12 85 12 [1,4,11,8,0,7,2,0,6,10,3] [] [] t124771 = true := by
  decide +kernel
def t124770 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124770_ok : checkTreeNode 12 85 12 [1,4,0,8,0,7,2,0,6,10,3] [11] [] t124770 = true := by
  decide +kernel
def t124769 : CertTree := (.conflictDup 4 6 8 10)
theorem t124769_ok : checkTreeNode 12 85 12 [1,4,0,8,10,7,2,0,6,11,3] [] [] t124769 = true := by
  decide +kernel
def t124768 : CertTree := (.conflictDup 4 6 7 9)
theorem t124768_ok : checkTreeNode 12 85 12 [1,4,0,8,10,7,2,11,6,0,3] [] [] t124768 = true := by
  decide +kernel
def t124767 : CertTree := (.conflictDup 2 4 4 7)
theorem t124767_ok : checkTreeNode 12 85 12 [1,4,11,8,10,7,2,0,6,0,3] [] [] t124767 = true := by
  decide +kernel
def t124766 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t124766_ok : checkTreeNode 12 85 12 [1,4,0,8,10,7,2,0,6,0,3] [11] [] t124766 = true := by
  decide +kernel
def t124765 : CertTree := (.conflictDup 0 3 9 11)
theorem t124765_ok : checkTreeNode 12 85 12 [1,4,9,0,7,8,2,0,6,11,3] [] [] t124765 = true := by
  decide +kernel
def t124764 : CertTree := (.conflictDup 4 7 7 9)
theorem t124764_ok : checkTreeNode 12 85 12 [1,4,9,0,7,8,2,11,6,0,3] [] [] t124764 = true := by
  decide +kernel
def t124763 : CertTree := (.dual 11 [(1,p 0x5cb524b968389418420a)] [])
theorem t124763_ok : checkTreeNode 12 85 12 [1,4,9,11,7,8,2,0,6,0,3] [] [] t124763 = true := by
  decide +kernel
def t124762 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t124762_ok : checkTreeNode 12 85 12 [1,4,9,0,7,8,2,0,6,0,3] [11] [] t124762 = true := by
  decide +kernel
def t124761 : CertTree := (.advance 5 7 t162727)
theorem t124761_ok : checkTreeNode 12 85 12 [1,4,0,7,9,10,2,0,6,8,3] [] [] t124761 = true := by
  dsimp only [t124761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162727_ok]
  decide +kernel
def t124760 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t124760_ok : checkTreeNode 12 85 12 [1,4,0,7,0,8,2,11,6,9,3] [] [] t124760 = true := by
  decide +kernel
def t124759 : CertTree := (.conflictDup 3 5 8 11)
theorem t124759_ok : checkTreeNode 12 85 12 [1,4,0,7,11,8,2,0,6,9,3] [] [] t124759 = true := by
  decide +kernel
def t124758 : CertTree := (.conflictDup 2 4 8 11)
theorem t124758_ok : checkTreeNode 12 85 12 [1,4,11,7,0,8,2,0,6,9,3] [] [] t124758 = true := by
  decide +kernel
def t124757 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124757_ok : checkTreeNode 12 85 12 [1,4,0,7,0,8,2,0,6,9,3] [11] [] t124757 = true := by
  decide +kernel
def t88369 : CertTree := (.conflictDup 7 9 9 11)
theorem t88369_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,0,2,10,7,5] [] [] t88369 = true := by
  decide +kernel
def t88368 : CertTree := (.conflictDup 6 8 9 11)
theorem t88368_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,10,2,0,7,5] [] [] t88368 = true := by
  decide +kernel
def t88367 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t88367_ok : checkTreeNode 12 85 11 [1,3,10,6,9,8,0,2,0,7,5] [] [] t88367 = true := by
  decide +kernel
def t88366 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88366_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,0,2,0,7,5] [10] [] t88366 = true := by
  decide +kernel
def t88365 : CertTree := (.conflictDup 7 9 9 11)
theorem t88365_ok : checkTreeNode 12 85 11 [1,3,0,6,8,9,0,2,10,7,5] [] [] t88365 = true := by
  decide +kernel
def t88364 : CertTree := (.conflictDup 6 8 9 11)
theorem t88364_ok : checkTreeNode 12 85 11 [1,3,0,6,8,9,10,2,0,7,5] [] [] t88364 = true := by
  decide +kernel
def t88363 : CertTree := (.conflictDup 0 3 3 5)
theorem t88363_ok : checkTreeNode 12 85 11 [1,3,10,6,8,9,0,2,0,7,5] [] [] t88363 = true := by
  decide +kernel
def t88362 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88362_ok : checkTreeNode 12 85 11 [1,3,0,6,8,9,0,2,0,7,5] [10] [] t88362 = true := by
  decide +kernel
def t87876 : CertTree := (.advance 5 7 t124788)
theorem t87876_ok : checkTreeNode 12 85 11 [1,4,0,0,8,9,2,0,6,7,3] [] [] t87876 = true := by
  dsimp only [t87876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124788_ok]
  decide +kernel
def t87875 : CertTree := (.branch false t124784 [(2,t124785),(5,t124786),(7,t124787)])
theorem t87875_ok : checkTreeNode 12 85 11 [1,4,0,9,8,0,2,0,6,7,3] [] [] t87875 = true := by
  dsimp only [t87875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124784_ok,t124785_ok,t124786_ok,t124787_ok]
  decide +kernel
def t87874 : CertTree := (.advance 5 7 t124783)
theorem t87874_ok : checkTreeNode 12 85 11 [1,4,0,8,0,9,2,0,6,7,3] [] [] t87874 = true := by
  dsimp only [t87874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124783_ok]
  decide +kernel
def t87873 : CertTree := (.branch false t124779 [(2,t124780),(5,t124781),(7,t124782)])
theorem t87873_ok : checkTreeNode 12 85 11 [1,4,0,8,9,0,2,0,6,7,3] [] [] t87873 = true := by
  dsimp only [t87873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124779_ok,t124780_ok,t124781_ok,t124782_ok]
  decide +kernel
def t87872 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t87872_ok : checkTreeNode 12 85 11 [1,4,0,0,0,7,2,10,6,8,3] [] [] t87872 = true := by
  decide +kernel
def t87871 : CertTree := (.conflictDup 4 6 8 11)
theorem t87871_ok : checkTreeNode 12 85 11 [1,4,0,0,10,7,2,0,6,8,3] [] [] t87871 = true := by
  decide +kernel
def t87870 : CertTree := (.advance 9 11 t124778)
theorem t87870_ok : checkTreeNode 12 85 11 [1,4,0,10,0,7,2,0,6,8,3] [] [] t87870 = true := by
  dsimp only [t87870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124778_ok]
  decide +kernel
def t87869 : CertTree := (.conflictDup 1 3 8 10)
theorem t87869_ok : checkTreeNode 12 85 11 [1,4,10,0,0,7,2,0,6,8,3] [] [] t87869 = true := by
  decide +kernel
def t87868 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t87868_ok : checkTreeNode 12 85 11 [1,4,0,0,0,7,2,0,6,8,3] [10] [] t87868 = true := by
  decide +kernel
def t87867 : CertTree := (.branch false t124774 [(2,t124775),(3,t124776),(7,t124777)])
theorem t87867_ok : checkTreeNode 12 85 11 [1,4,0,0,8,7,2,0,6,10,3] [] [] t87867 = true := by
  dsimp only [t87867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124774_ok,t124775_ok,t124776_ok,t124777_ok]
  decide +kernel
def t87866 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t87866_ok : checkTreeNode 12 85 11 [1,4,0,0,8,7,2,10,6,0,3] [] [] t87866 = true := by
  decide +kernel
def t87865 : CertTree := (.dual 15 [(1,p 0xb96a4972d0716830941442083c718838c2)] [])
theorem t87865_ok : checkTreeNode 12 85 11 [1,4,0,10,8,7,2,0,6,0,3] [] [] t87865 = true := by
  decide +kernel
def t87864 : CertTree := (.conflictDup 0 3 4 6)
theorem t87864_ok : checkTreeNode 12 85 11 [1,4,10,0,8,7,2,0,6,0,3] [] [] t87864 = true := by
  decide +kernel
def t87863 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t87863_ok : checkTreeNode 12 85 11 [1,4,0,0,8,7,2,0,6,0,3] [10] [] t87863 = true := by
  decide +kernel
def t87862 : CertTree := (.branch false t124770 [(2,t124771),(4,t124772),(7,t124773)])
theorem t87862_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,2,0,6,10,3] [] [] t87862 = true := by
  dsimp only [t87862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124770_ok,t124771_ok,t124772_ok,t124773_ok]
  decide +kernel
def t87861 : CertTree := (.dual 10003 [(556,p 0x2e5a922d4822414824418820c2),(1111,p 0x2e5a922d481e314824418820c2)] [])
theorem t87861_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,2,10,6,0,3] [] [] t87861 = true := by
  decide +kernel
def t87860 : CertTree := (.branch false t124766 [(2,t124767),(7,t124768),(9,t124769)])
theorem t87860_ok : checkTreeNode 12 85 11 [1,4,0,8,10,7,2,0,6,0,3] [] [] t87860 = true := by
  dsimp only [t87860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124766_ok,t124767_ok,t124768_ok,t124769_ok]
  decide +kernel
def t87859 : CertTree := (.dual 11 [(1,p 0x2e5a924c941c4a0c3c72902946),(1,p 0x172d49264a0e21061e2948)] [])
theorem t87859_ok : checkTreeNode 12 85 11 [1,4,10,8,0,7,2,0,6,0,3] [] [] t87859 = true := by
  decide +kernel
def t87858 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t87858_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,2,0,6,0,3] [10] [] t87858 = true := by
  decide +kernel
def t87857 : CertTree := (.conflictDup 3 5 7 9)
theorem t87857_ok : checkTreeNode 12 85 11 [1,4,0,9,7,0,2,10,6,8,3] [] [] t87857 = true := by
  decide +kernel
def t87856 : CertTree := (.conflictDup 4 6 8 11)
theorem t87856_ok : checkTreeNode 12 85 11 [1,4,0,9,7,10,2,0,6,8,3] [] [] t87856 = true := by
  decide +kernel
def t87855 : CertTree := (.conflictDup 1 3 8 10)
theorem t87855_ok : checkTreeNode 12 85 11 [1,4,10,9,7,0,2,0,6,8,3] [] [] t87855 = true := by
  decide +kernel
def t87854 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87854_ok : checkTreeNode 12 85 11 [1,4,0,9,7,0,2,0,6,8,3] [10] [] t87854 = true := by
  decide +kernel
def t87853 : CertTree := (.branch false t124762 [(3,t124763),(7,t124764),(9,t124765)])
theorem t87853_ok : checkTreeNode 12 85 11 [1,4,9,0,7,8,2,0,6,0,3] [] [] t87853 = true := by
  dsimp only [t87853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124762_ok,t124763_ok,t124764_ok,t124765_ok]
  decide +kernel
def t87852 : CertTree := (.conflictDup 4 6 8 10)
theorem t87852_ok : checkTreeNode 12 85 11 [1,4,0,8,7,9,2,0,6,10,3] [] [] t87852 = true := by
  decide +kernel
def t87851 : CertTree := (.conflictDup 4 6 7 9)
theorem t87851_ok : checkTreeNode 12 85 11 [1,4,0,8,7,9,2,10,6,0,3] [] [] t87851 = true := by
  decide +kernel
def t87850 : CertTree := (.conflictDup 2 4 4 7)
theorem t87850_ok : checkTreeNode 12 85 11 [1,4,10,8,7,9,2,0,6,0,3] [] [] t87850 = true := by
  decide +kernel
def t87849 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t87849_ok : checkTreeNode 12 85 11 [1,4,0,8,7,9,2,0,6,0,3] [10] [] t87849 = true := by
  decide +kernel
def t87848 : CertTree := (.conflictDup 0 3 9 11)
theorem t87848_ok : checkTreeNode 12 85 11 [1,4,8,0,7,9,2,0,6,10,3] [] [] t87848 = true := by
  decide +kernel
def t87847 : CertTree := (.conflictDup 4 6 7 9)
theorem t87847_ok : checkTreeNode 12 85 11 [1,4,8,0,7,9,2,10,6,0,3] [] [] t87847 = true := by
  decide +kernel
def t87846 : CertTree := (.conflictDup 2 4 4 7)
theorem t87846_ok : checkTreeNode 12 85 11 [1,4,8,10,7,9,2,0,6,0,3] [] [] t87846 = true := by
  decide +kernel
def t87845 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t87845_ok : checkTreeNode 12 85 11 [1,4,8,0,7,9,2,0,6,0,3] [10] [] t87845 = true := by
  decide +kernel
def t87844 : CertTree := (.conflictDup 3 5 7 9)
theorem t87844_ok : checkTreeNode 12 85 11 [1,4,0,7,9,0,2,10,6,8,3] [] [] t87844 = true := by
  decide +kernel
def t87843 : CertTree := (.advance 9 11 t124761)
theorem t87843_ok : checkTreeNode 12 85 11 [1,4,0,7,9,10,2,0,6,8,3] [] [] t87843 = true := by
  dsimp only [t87843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124761_ok]
  decide +kernel
def t87842 : CertTree := (.conflictDup 2 4 8 11)
theorem t87842_ok : checkTreeNode 12 85 11 [1,4,10,7,9,0,2,0,6,8,3] [] [] t87842 = true := by
  decide +kernel
def t87841 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87841_ok : checkTreeNode 12 85 11 [1,4,0,7,9,0,2,0,6,8,3] [10] [] t87841 = true := by
  decide +kernel
def t87840 : CertTree := (.branch false t124757 [(2,t124758),(4,t124759),(7,t124760)])
theorem t87840_ok : checkTreeNode 12 85 11 [1,4,0,7,0,8,2,0,6,9,3] [] [] t87840 = true := by
  dsimp only [t87840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124757_ok,t124758_ok,t124759_ok,t124760_ok]
  decide +kernel
def t87839 : CertTree := (.conflictDup 4 7 8 11)
theorem t87839_ok : checkTreeNode 12 85 11 [1,4,0,7,8,9,2,0,6,10,3] [] [] t87839 = true := by
  decide +kernel
def t87838 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t87838_ok : checkTreeNode 12 85 11 [1,4,0,7,8,9,2,10,6,0,3] [] [] t87838 = true := by
  decide +kernel
def t87837 : CertTree := (.conflictDup 2 4 4 6)
theorem t87837_ok : checkTreeNode 12 85 11 [1,4,10,7,8,9,2,0,6,0,3] [] [] t87837 = true := by
  decide +kernel
def t87836 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t87836_ok : checkTreeNode 12 85 11 [1,4,0,7,8,9,2,0,6,0,3] [10] [] t87836 = true := by
  decide +kernel
def t52457 : CertTree := (.dual 10002 [(1667,p 0x1320e61e314824418820c2),(833,p 0x314a)] [])
theorem t52457_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,0,2,9,7,5] [] [] t52457 = true := by
  decide +kernel
def t52456 : CertTree := (.dual 10000 [(652,p 0x5cb4a05a4e252622414834518828c2),(435,p 0x2e5a5025271a314824418820c2),(145,p 0x1525281a294824418820c2)] [])
theorem t52456_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,9,2,0,7,5] [] [] t52456 = true := by
  decide +kernel
def t52455 : CertTree := (.branch false t88366 [(2,t88367),(6,t88368),(8,t88369)])
theorem t52455_ok : checkTreeNode 12 85 10 [1,3,0,6,9,8,0,2,0,7,5] [] [] t52455 = true := by
  dsimp only [t52455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88366_ok,t88367_ok,t88368_ok,t88369_ok]
  decide +kernel
def t52454 : CertTree := (.conflictDup 1 3 9 11)
theorem t52454_ok : checkTreeNode 12 85 10 [1,3,9,6,0,8,0,2,0,7,5] [] [] t52454 = true := by
  decide +kernel
def t52453 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t52453_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,0,2,0,7,5] [9] [] t52453 = true := by
  decide +kernel
def t52452 : CertTree := (.dual 9996 [(370,p 0x174c831441882c518828c2),(1111,p 0x13446314318824418820c2)] [])
theorem t52452_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,0,2,9,7,5] [] [] t52452 = true := by
  decide +kernel
def t52451 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t52451_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,9,2,0,7,5] [] [] t52451 = true := by
  decide +kernel
def t52450 : CertTree := (.branch false t88362 [(2,t88363),(6,t88364),(8,t88365)])
theorem t52450_ok : checkTreeNode 12 85 10 [1,3,0,6,8,9,0,2,0,7,5] [] [] t52450 = true := by
  dsimp only [t52450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88362_ok,t88363_ok,t88364_ok,t88365_ok]
  decide +kernel
def t52449 : CertTree := (.conflictDup 1 3 9 11)
theorem t52449_ok : checkTreeNode 12 85 10 [1,3,9,6,8,0,0,2,0,7,5] [] [] t52449 = true := by
  decide +kernel
def t52448 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t52448_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,0,2,0,7,5] [9] [] t52448 = true := by
  decide +kernel
def t51941 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t51941_ok : checkTreeNode 12 85 10 [1,4,0,0,8,0,2,9,6,7,3] [] [] t51941 = true := by
  decide +kernel
def t51940 : CertTree := (.advance 9 11 t87876)
theorem t51940_ok : checkTreeNode 12 85 10 [1,4,0,0,8,9,2,0,6,7,3] [] [] t51940 = true := by
  dsimp only [t51940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87876_ok]
  decide +kernel
def t51939 : CertTree := (.advance 9 11 t87875)
theorem t51939_ok : checkTreeNode 12 85 10 [1,4,0,9,8,0,2,0,6,7,3] [] [] t51939 = true := by
  dsimp only [t51939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87875_ok]
  decide +kernel
def t51938 : CertTree := (.conflictDup 1 3 8 10)
theorem t51938_ok : checkTreeNode 12 85 10 [1,4,9,0,8,0,2,0,6,7,3] [] [] t51938 = true := by
  decide +kernel
def t51937 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51937_ok : checkTreeNode 12 85 10 [1,4,0,0,8,0,2,0,6,7,3] [9] [] t51937 = true := by
  decide +kernel
def t51936 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t51936_ok : checkTreeNode 12 85 10 [1,4,0,8,0,0,2,9,6,7,3] [] [] t51936 = true := by
  decide +kernel
def t51935 : CertTree := (.advance 9 11 t87874)
theorem t51935_ok : checkTreeNode 12 85 10 [1,4,0,8,0,9,2,0,6,7,3] [] [] t51935 = true := by
  dsimp only [t51935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87874_ok]
  decide +kernel
def t51934 : CertTree := (.advance 9 11 t87873)
theorem t51934_ok : checkTreeNode 12 85 10 [1,4,0,8,9,0,2,0,6,7,3] [] [] t51934 = true := by
  dsimp only [t51934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87873_ok]
  decide +kernel
def t51933 : CertTree := (.conflictDup 1 3 8 10)
theorem t51933_ok : checkTreeNode 12 85 10 [1,4,9,8,0,0,2,0,6,7,3] [] [] t51933 = true := by
  decide +kernel
def t51932 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t51932_ok : checkTreeNode 12 85 10 [1,4,0,8,0,0,2,0,6,7,3] [9] [] t51932 = true := by
  decide +kernel
def t51931 : CertTree := (.branch false t87868 [(2,t87869),(3,t87870),(4,t87871),(7,t87872)])
theorem t51931_ok : checkTreeNode 12 85 10 [1,4,0,0,0,7,2,0,6,8,3] [] [] t51931 = true := by
  dsimp only [t51931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87868_ok,t87869_ok,t87870_ok,t87871_ok,t87872_ok]
  decide +kernel
def t51930 : CertTree := (.branch false t87863 [(2,t87864),(3,t87865),(7,t87866),(9,t87867)])
theorem t51930_ok : checkTreeNode 12 85 10 [1,4,0,0,8,7,2,0,6,0,3] [] [] t51930 = true := by
  dsimp only [t51930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87863_ok,t87864_ok,t87865_ok,t87866_ok,t87867_ok]
  decide +kernel
def t51929 : CertTree := (.branch false t87858 [(2,t87859),(4,t87860),(7,t87861),(9,t87862)])
theorem t51929_ok : checkTreeNode 12 85 10 [1,4,0,8,0,7,2,0,6,0,3] [] [] t51929 = true := by
  dsimp only [t51929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87858_ok,t87859_ok,t87860_ok,t87861_ok,t87862_ok]
  decide +kernel
def t51928 : CertTree := (.conflictDup 6 8 9 11)
theorem t51928_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,2,9,6,8,3] [] [] t51928 = true := by
  decide +kernel
def t51927 : CertTree := (.conflictDup 5 7 9 11)
theorem t51927_ok : checkTreeNode 12 85 10 [1,4,0,0,7,9,2,0,6,8,3] [] [] t51927 = true := by
  decide +kernel
def t51926 : CertTree := (.branch false t87854 [(2,t87855),(5,t87856),(7,t87857)])
theorem t51926_ok : checkTreeNode 12 85 10 [1,4,0,9,7,0,2,0,6,8,3] [] [] t51926 = true := by
  dsimp only [t51926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87854_ok,t87855_ok,t87856_ok,t87857_ok]
  decide +kernel
def t51925 : CertTree := (.conflictDup 0 3 8 10)
theorem t51925_ok : checkTreeNode 12 85 10 [1,4,9,0,7,0,2,0,6,8,3] [] [] t51925 = true := by
  decide +kernel
def t51924 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51924_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,2,0,6,8,3] [9] [] t51924 = true := by
  decide +kernel
def t51923 : CertTree := (.conflictDup 4 6 8 10)
theorem t51923_ok : checkTreeNode 12 85 10 [1,4,0,0,7,8,2,0,6,9,3] [] [] t51923 = true := by
  decide +kernel
def t51922 : CertTree := (.conflictDup 4 6 7 9)
theorem t51922_ok : checkTreeNode 12 85 10 [1,4,0,0,7,8,2,9,6,0,3] [] [] t51922 = true := by
  decide +kernel
def t51921 : CertTree := (.dual 4999 [(238,p 0xb96a4972d071683094144a083c718838c2),(238,p 0x2e5a924c941c420c24418820c2),(1667,p 0x5294)] [])
theorem t51921_ok : checkTreeNode 12 85 10 [1,4,0,9,7,8,2,0,6,0,3] [] [] t51921 = true := by
  decide +kernel
def t51920 : CertTree := (.advance 5 7 t87853)
theorem t51920_ok : checkTreeNode 12 85 10 [1,4,9,0,7,8,2,0,6,0,3] [] [] t51920 = true := by
  dsimp only [t51920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87853_ok]
  decide +kernel
def t51919 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t51919_ok : checkTreeNode 12 85 10 [1,4,0,0,7,8,2,0,6,0,3] [9] [] t51919 = true := by
  decide +kernel
def t51918 : CertTree := (.conflictDup 3 5 8 10)
theorem t51918_ok : checkTreeNode 12 85 10 [1,4,0,8,7,0,2,0,6,9,3] [] [] t51918 = true := by
  decide +kernel
def t51917 : CertTree := (.conflictDup 3 5 7 9)
theorem t51917_ok : checkTreeNode 12 85 10 [1,4,0,8,7,0,2,9,6,0,3] [] [] t51917 = true := by
  decide +kernel
def t51916 : CertTree := (.branch false t87849 [(2,t87850),(7,t87851),(9,t87852)])
theorem t51916_ok : checkTreeNode 12 85 10 [1,4,0,8,7,9,2,0,6,0,3] [] [] t51916 = true := by
  dsimp only [t51916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87849_ok,t87850_ok,t87851_ok,t87852_ok]
  decide +kernel
def t51915 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t51915_ok : checkTreeNode 12 85 10 [1,4,9,8,7,0,2,0,6,0,3] [] [] t51915 = true := by
  decide +kernel
def t51914 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t51914_ok : checkTreeNode 12 85 10 [1,4,0,8,7,0,2,0,6,0,3] [9] [] t51914 = true := by
  decide +kernel
def t51913 : CertTree := (.conflictDup 1 3 9 11)
theorem t51913_ok : checkTreeNode 12 85 10 [1,4,8,0,7,0,2,0,6,9,3] [] [] t51913 = true := by
  decide +kernel
def t51912 : CertTree := (.dual 10001 [(417,p 0xb96a48b5205a8e4c831478c41852082902),(833,p 0xb96a48b5205a8e4c831458a41842082102)] [])
theorem t51912_ok : checkTreeNode 12 85 10 [1,4,8,0,7,0,2,9,6,0,3] [] [] t51912 = true := by
  decide +kernel
def t51911 : CertTree := (.branch false t87845 [(3,t87846),(7,t87847),(9,t87848)])
theorem t51911_ok : checkTreeNode 12 85 10 [1,4,8,0,7,9,2,0,6,0,3] [] [] t51911 = true := by
  dsimp only [t51911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87845_ok,t87846_ok,t87847_ok,t87848_ok]
  decide +kernel
def t51910 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t51910_ok : checkTreeNode 12 85 10 [1,4,8,9,7,0,2,0,6,0,3] [] [] t51910 = true := by
  decide +kernel
def t51909 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t51909_ok : checkTreeNode 12 85 10 [1,4,8,0,7,0,2,0,6,0,3] [9] [] t51909 = true := by
  decide +kernel
def t51908 : CertTree := (.conflictDup 6 8 9 11)
theorem t51908_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,2,9,6,8,3] [] [] t51908 = true := by
  decide +kernel
def t51907 : CertTree := (.conflictDup 5 7 9 11)
theorem t51907_ok : checkTreeNode 12 85 10 [1,4,0,7,0,9,2,0,6,8,3] [] [] t51907 = true := by
  decide +kernel
def t51906 : CertTree := (.branch false t87841 [(2,t87842),(5,t87843),(7,t87844)])
theorem t51906_ok : checkTreeNode 12 85 10 [1,4,0,7,9,0,2,0,6,8,3] [] [] t51906 = true := by
  dsimp only [t51906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87841_ok,t87842_ok,t87843_ok,t87844_ok]
  decide +kernel
def t51905 : CertTree := (.conflictDup 0 3 8 10)
theorem t51905_ok : checkTreeNode 12 85 10 [1,4,9,7,0,0,2,0,6,8,3] [] [] t51905 = true := by
  decide +kernel
def t51904 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t51904_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,2,0,6,8,3] [9] [] t51904 = true := by
  decide +kernel
def t51903 : CertTree := (.advance 5 7 t87840)
theorem t51903_ok : checkTreeNode 12 85 10 [1,4,0,7,0,8,2,0,6,9,3] [] [] t51903 = true := by
  dsimp only [t51903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87840_ok]
  decide +kernel
def t51902 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t51902_ok : checkTreeNode 12 85 10 [1,4,0,7,0,8,2,9,6,0,3] [] [] t51902 = true := by
  decide +kernel
def t51901 : CertTree := (.dual 4999 [(238,p 0xb96a4972d071683094144a083c718838c2),(238,p 0x2e5a924c941c420c24418820c2),(1667,p 0x5294)] [])
theorem t51901_ok : checkTreeNode 12 85 10 [1,4,0,7,9,8,2,0,6,0,3] [] [] t51901 = true := by
  decide +kernel
def t51900 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t51900_ok : checkTreeNode 12 85 10 [1,4,9,7,0,8,2,0,6,0,3] [] [] t51900 = true := by
  decide +kernel
def t51899 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t51899_ok : checkTreeNode 12 85 10 [1,4,0,7,0,8,2,0,6,0,3] [9] [] t51899 = true := by
  decide +kernel
def t51898 : CertTree := (.conflictDup 3 5 8 10)
theorem t51898_ok : checkTreeNode 12 85 10 [1,4,0,7,8,0,2,0,6,9,3] [] [] t51898 = true := by
  decide +kernel
def t51897 : CertTree := (.conflictDup 3 5 7 9)
theorem t51897_ok : checkTreeNode 12 85 10 [1,4,0,7,8,0,2,9,6,0,3] [] [] t51897 = true := by
  decide +kernel
def t51896 : CertTree := (.branch false t87836 [(2,t87837),(7,t87838),(9,t87839)])
theorem t51896_ok : checkTreeNode 12 85 10 [1,4,0,7,8,9,2,0,6,0,3] [] [] t51896 = true := by
  dsimp only [t51896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87836_ok,t87837_ok,t87838_ok,t87839_ok]
  decide +kernel
def t51895 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t51895_ok : checkTreeNode 12 85 10 [1,4,9,7,8,0,2,0,6,0,3] [] [] t51895 = true := by
  decide +kernel
def t51894 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t51894_ok : checkTreeNode 12 85 10 [1,4,0,7,8,0,2,0,6,0,3] [9] [] t51894 = true := by
  decide +kernel
def t51893 : CertTree := (.conflictDup 0 3 9 11)
theorem t51893_ok : checkTreeNode 12 85 10 [1,4,7,0,8,0,2,0,6,9,3] [] [] t51893 = true := by
  decide +kernel
def t51892 : CertTree := (.conflictDup 1 3 6 8)
theorem t51892_ok : checkTreeNode 12 85 10 [1,4,7,0,8,0,2,9,6,0,3] [] [] t51892 = true := by
  decide +kernel
def t51891 : CertTree := (.conflictDup 1 3 5 7)
theorem t51891_ok : checkTreeNode 12 85 10 [1,4,7,0,8,9,2,0,6,0,3] [] [] t51891 = true := by
  decide +kernel
def t51890 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t51890_ok : checkTreeNode 12 85 10 [1,4,7,9,8,0,2,0,6,0,3] [] [] t51890 = true := by
  decide +kernel
def t51889 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t51889_ok : checkTreeNode 12 85 10 [1,4,7,0,8,0,2,0,6,0,3] [9] [] t51889 = true := by
  decide +kernel
def t27635 : CertTree := (.dual 10003 [(357,p 0x2e9a231482c418820c2),(1072,p 0x2689e31482c418820c2),(357,p 0x1a314a),(357,p 0x294a)] [])
theorem t27635_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,0,2,8,7,5] [] [] t27635 = true := by
  decide +kernel
def t27634 : CertTree := (.dual 25 [(1,p 0xb96940b49c9a2414834518828c2),(1,p 0xb96940b49c9a239482c518828c2),(1,p 0xa94940949c89a294824418820c2)] [])
theorem t27634_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,8,2,0,7,5] [] [] t27634 = true := by
  decide +kernel
def t27633 : CertTree := (.branch false t52453 [(2,t52454),(4,t52455),(6,t52456),(8,t52457)])
theorem t27633_ok : checkTreeNode 12 85 9 [1,3,0,6,0,8,0,2,0,7,5] [] [] t27633 = true := by
  dsimp only [t27633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52453_ok,t52454_ok,t52455_ok,t52456_ok,t52457_ok]
  decide +kernel
def t27632 : CertTree := (.branch false t52448 [(2,t52449),(5,t52450),(6,t52451),(8,t52452)])
theorem t27632_ok : checkTreeNode 12 85 9 [1,3,0,6,8,0,0,2,0,7,5] [] [] t27632 = true := by
  dsimp only [t27632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52448_ok,t52449_ok,t52450_ok,t52451_ok,t52452_ok]
  decide +kernel
def t27631 : CertTree := (.conflictDup 0 3 9 11)
theorem t27631_ok : checkTreeNode 12 85 9 [1,3,8,6,0,0,0,2,0,7,5] [] [] t27631 = true := by
  decide +kernel
def t27630 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t27630_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,0,2,0,7,5] [8] [] t27630 = true := by
  decide +kernel
def t27309 : CertTree := (.conflictDup 6 8 9 11)
theorem t27309_ok : checkTreeNode 12 85 9 [1,4,0,0,0,0,2,8,6,7,3] [] [] t27309 = true := by
  decide +kernel
def t27308 : CertTree := (.conflictDup 5 7 9 11)
theorem t27308_ok : checkTreeNode 12 85 9 [1,4,0,0,0,8,2,0,6,7,3] [] [] t27308 = true := by
  decide +kernel
def t27307 : CertTree := (.branch false t51937 [(2,t51938),(3,t51939),(5,t51940),(7,t51941)])
theorem t27307_ok : checkTreeNode 12 85 9 [1,4,0,0,8,0,2,0,6,7,3] [] [] t27307 = true := by
  dsimp only [t27307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51937_ok,t51938_ok,t51939_ok,t51940_ok,t51941_ok]
  decide +kernel
def t27306 : CertTree := (.branch false t51932 [(2,t51933),(4,t51934),(5,t51935),(7,t51936)])
theorem t27306_ok : checkTreeNode 12 85 9 [1,4,0,8,0,0,2,0,6,7,3] [] [] t27306 = true := by
  dsimp only [t27306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51932_ok,t51933_ok,t51934_ok,t51935_ok,t51936_ok]
  decide +kernel
def t27305 : CertTree := (.conflictDup 0 3 8 10)
theorem t27305_ok : checkTreeNode 12 85 9 [1,4,8,0,0,0,2,0,6,7,3] [] [] t27305 = true := by
  decide +kernel
def t27304 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t27304_ok : checkTreeNode 12 85 9 [1,4,0,0,0,0,2,0,6,7,3] [8] [] t27304 = true := by
  decide +kernel
def t27303 : CertTree := (.advance 5 7 t51931)
theorem t27303_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,2,0,6,8,3] [] [] t27303 = true := by
  dsimp only [t27303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51931_ok]
  decide +kernel
def t27302 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t27302_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,2,8,6,0,3] [] [] t27302 = true := by
  decide +kernel
def t27301 : CertTree := (.advance 5 7 t51930)
theorem t27301_ok : checkTreeNode 12 85 9 [1,4,0,0,8,7,2,0,6,0,3] [] [] t27301 = true := by
  dsimp only [t27301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51930_ok]
  decide +kernel
def t27300 : CertTree := (.advance 5 7 t51929)
theorem t27300_ok : checkTreeNode 12 85 9 [1,4,0,8,0,7,2,0,6,0,3] [] [] t27300 = true := by
  dsimp only [t27300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51929_ok]
  decide +kernel
def t27299 : CertTree := (.dual 10000 [(1818,p 0x172d49264a0e21061e58841842082102),(455,p 0xb96a49121071e2108),(454,p 0x2d4a162108),(909,p 0x294a)] [])
theorem t27299_ok : checkTreeNode 12 85 9 [1,4,8,0,0,7,2,0,6,0,3] [] [] t27299 = true := by
  decide +kernel
def t27298 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t27298_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,2,0,6,0,3] [8] [] t27298 = true := by
  decide +kernel
def t27297 : CertTree := (.branch false t51924 [(2,t51925),(3,t51926),(5,t51927),(7,t51928)])
theorem t27297_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,2,0,6,8,3] [] [] t27297 = true := by
  dsimp only [t27297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51924_ok,t51925_ok,t51926_ok,t51927_ok,t51928_ok]
  decide +kernel
def t27296 : CertTree := (.dual 10000 [(667,p 0x172d4916a40b51c992628f2c518828c2),(333,p 0x172d4916a40b51c890628b2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t27296_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,2,8,6,0,3] [] [] t27296 = true := by
  decide +kernel
def t27295 : CertTree := (.branch false t51919 [(2,t51920),(3,t51921),(7,t51922),(9,t51923)])
theorem t27295_ok : checkTreeNode 12 85 9 [1,4,0,0,7,8,2,0,6,0,3] [] [] t27295 = true := by
  dsimp only [t27295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51919_ok,t51920_ok,t51921_ok,t51922_ok,t51923_ok]
  decide +kernel
def t27294 : CertTree := (.branch false t51914 [(2,t51915),(5,t51916),(7,t51917),(9,t51918)])
theorem t27294_ok : checkTreeNode 12 85 9 [1,4,0,8,7,0,2,0,6,0,3] [] [] t27294 = true := by
  dsimp only [t27294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51914_ok,t51915_ok,t51916_ok,t51917_ok,t51918_ok]
  decide +kernel
def t27293 : CertTree := (.branch false t51909 [(3,t51910),(5,t51911),(7,t51912),(9,t51913)])
theorem t27293_ok : checkTreeNode 12 85 9 [1,4,8,0,7,0,2,0,6,0,3] [] [] t27293 = true := by
  dsimp only [t27293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51909_ok,t51910_ok,t51911_ok,t51912_ok,t51913_ok]
  decide +kernel
def t27292 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t27292_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,2,0,6,0,3] [8] [] t27292 = true := by
  decide +kernel
def t27291 : CertTree := (.branch false t51904 [(2,t51905),(4,t51906),(5,t51907),(7,t51908)])
theorem t27291_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,2,0,6,8,3] [] [] t27291 = true := by
  dsimp only [t27291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51904_ok,t51905_ok,t51906_ok,t51907_ok,t51908_ok]
  decide +kernel
def t27290 : CertTree := (.dual 10002 [(417,p 0x172d4916a40b51c9a2394834518828c2),(500,p 0x172d4916a40b51c9a239482c418820c2),(333,p 0x172d4916a40b51c89a29482c418820c2)] [])
theorem t27290_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,2,8,6,0,3] [] [] t27290 = true := by
  decide +kernel
def t27289 : CertTree := (.branch false t51899 [(2,t51900),(4,t51901),(7,t51902),(9,t51903)])
theorem t27289_ok : checkTreeNode 12 85 9 [1,4,0,7,0,8,2,0,6,0,3] [] [] t27289 = true := by
  dsimp only [t27289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51899_ok,t51900_ok,t51901_ok,t51902_ok,t51903_ok]
  decide +kernel
def t27288 : CertTree := (.branch false t51894 [(2,t51895),(5,t51896),(7,t51897),(9,t51898)])
theorem t27288_ok : checkTreeNode 12 85 9 [1,4,0,7,8,0,2,0,6,0,3] [] [] t27288 = true := by
  dsimp only [t27288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51894_ok,t51895_ok,t51896_ok,t51897_ok,t51898_ok]
  decide +kernel
def t27287 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t27287_ok : checkTreeNode 12 85 9 [1,4,8,7,0,0,2,0,6,0,3] [] [] t27287 = true := by
  decide +kernel
def t27286 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t27286_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,2,0,6,0,3] [8] [] t27286 = true := by
  decide +kernel
def t27285 : CertTree := (.conflictDup 1 3 9 11)
theorem t27285_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,2,0,6,8,3] [] [] t27285 = true := by
  decide +kernel
def t27284 : CertTree := (.dual 9998 [(526,p 0x172d4916a40b51c9a278c41852082902),(181,p 0x172d4916a40b51c9a258a41852082902),(115,p 0x172d4916a40b51c9a258a41842082102),(181,p 0x172d4916a40b51c8a258a41842082102),(148,p 0x2d4a225922106),(148,p 0xb5288962108),(543,p 0xb5286962108),(148,p 0x2d4a1a294a)] [])
theorem t27284_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,2,8,6,0,3] [] [] t27284 = true := by
  decide +kernel
def t27283 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e58841842082102),(1,p 0x2e5a924c841c7962106)] [])
theorem t27283_ok : checkTreeNode 12 85 9 [1,4,7,0,0,8,2,0,6,0,3] [] [] t27283 = true := by
  decide +kernel
def t27282 : CertTree := (.branch false t51889 [(3,t51890),(5,t51891),(7,t51892),(9,t51893)])
theorem t27282_ok : checkTreeNode 12 85 9 [1,4,7,0,8,0,2,0,6,0,3] [] [] t27282 = true := by
  dsimp only [t27282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51889_ok,t51890_ok,t51891_ok,t51892_ok,t51893_ok]
  decide +kernel
def t27281 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t27281_ok : checkTreeNode 12 85 9 [1,4,7,8,0,0,2,0,6,0,3] [] [] t27281 = true := by
  decide +kernel
def t27280 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t27280_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,2,0,6,0,3] [8] [] t27280 = true := by
  decide +kernel
def t13910 : CertTree := (.branch false t27630 [(2,t27631),(4,t27632),(5,t27633),(6,t27634),(8,t27635)])
theorem t13910_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,0,2,0,7,5] [] [] t13910 = true := by
  dsimp only [t13910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27630_ok,t27631_ok,t27632_ok,t27633_ok,t27634_ok,t27635_ok]
  decide +kernel
def t13909 : CertTree := (.dual 10005 [(455,p 0x2e5a922d482e9a2414834518828c2),(909,p 0x2e5a922d482689a314824418820c2),(454,p 0xb5286962948)] [])
theorem t13909_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,0,2,7,0,5] [] [] t13909 = true := by
  decide +kernel
def t13908 : CertTree := (.dual 51 [(5,p 0x2eb96940b49c9a239482c518828c2),(1,p 0x17252922294a24418820c2)] [])
theorem t13908_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,7,2,0,0,5] [] [] t13908 = true := by
  decide +kernel
def t13907 : CertTree := (.dual 16 [(1,p 0x2eb96941524e62239482c518828c2),(1,p 0x2eb96941320e61e31482c418820c2)] [])
theorem t13907_ok : checkTreeNode 12 85 8 [1,3,0,6,0,7,0,2,0,0,5] [] [] t13907 = true := by
  decide +kernel
def t13906 : CertTree := (.dual 10000 [(615,p 0x2eb9694174c8314418834518828c2),(308,p 0x2eb96941344731431882c518828c2),(154,p 0x2eb96941344631431882c418820c2),(615,p 0x5c94a4318c)] [])
theorem t13906_ok : checkTreeNode 12 85 8 [1,3,0,6,7,0,0,2,0,0,5] [] [] t13906 = true := by
  decide +kernel
def t13905 : CertTree := (.dual 10000 [(64,p 0x2eb96941344f18a40c51852882942),(1019,p 0xbae5a504d13c62902946),(63,p 0xbae4a504d13c62902946),(128,p 0x5d725282289e2948),(382,p 0x172d292279a2948),(382,p 0x5c94a479a314a),(64,p 0x5494a479a314a),(382,p 0xa52879a294a)] [])
theorem t13905_ok : checkTreeNode 12 85 8 [1,3,7,6,0,0,0,2,0,0,5] [] [] t13905 = true := by
  decide +kernel
def t13904 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t13904_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,0,2,0,0,5] [7] [] t13904 = true := by
  decide +kernel
def t13664 : CertTree := (.branch false t27304 [(2,t27305),(3,t27306),(4,t27307),(5,t27308),(7,t27309)])
theorem t13664_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,2,0,6,7,3] [] [] t13664 = true := by
  dsimp only [t13664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27304_ok,t27305_ok,t27306_ok,t27307_ok,t27308_ok,t27309_ok]
  decide +kernel
def t13663 : CertTree := (.dual 10002 [(194,p 0x2e5a922d4816a39544f34518828c2),(387,p 0x2e5a922d4816a39344f34518828c2),(193,p 0x2e5a922d4816a39344f2c418820c2),(32,p 0x2e5a922d4816a39134b2c418820c2),(194,p 0x2e5a922d4816a39134b24418820c2),(452,p 0xb96a48f34b1c318818c2)] [])
theorem t13663_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,2,7,6,0,3] [] [] t13663 = true := by
  decide +kernel
def t13662 : CertTree := (.branch false t27298 [(2,t27299),(3,t27300),(4,t27301),(7,t27302),(9,t27303)])
theorem t13662_ok : checkTreeNode 12 85 8 [1,4,0,0,0,7,2,0,6,0,3] [] [] t13662 = true := by
  dsimp only [t13662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27298_ok,t27299_ok,t27300_ok,t27301_ok,t27302_ok,t27303_ok]
  decide +kernel
def t13661 : CertTree := (.branch false t27292 [(2,t27293),(3,t27294),(5,t27295),(7,t27296),(9,t27297)])
theorem t13661_ok : checkTreeNode 12 85 8 [1,4,0,0,7,0,2,0,6,0,3] [] [] t13661 = true := by
  dsimp only [t13661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27292_ok,t27293_ok,t27294_ok,t27295_ok,t27296_ok,t27297_ok]
  decide +kernel
def t13660 : CertTree := (.branch false t27286 [(2,t27287),(4,t27288),(5,t27289),(7,t27290),(9,t27291)])
theorem t13660_ok : checkTreeNode 12 85 8 [1,4,0,7,0,0,2,0,6,0,3] [] [] t13660 = true := by
  dsimp only [t13660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27286_ok,t27287_ok,t27288_ok,t27289_ok,t27290_ok,t27291_ok]
  decide +kernel
def t13659 : CertTree := (.branch false t27280 [(3,t27281),(4,t27282),(5,t27283),(7,t27284),(9,t27285)])
theorem t13659_ok : checkTreeNode 12 85 8 [1,4,7,0,0,0,2,0,6,0,3] [] [] t13659 = true := by
  dsimp only [t13659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27280_ok,t27281_ok,t27282_ok,t27283_ok,t27284_ok,t27285_ok]
  decide +kernel
def t13658 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t13658_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,2,0,6,0,3] [7] [] t13658 = true := by
  decide +kernel
def t6310 : CertTree := (.branch false t13904 [(2,t13905),(4,t13906),(5,t13907),(6,t13908),(8,t13909),(9,t13910)])
theorem t6310_ok : checkTreeNode 12 85 7 [1,3,0,6,0,0,0,2,0,0,5] [] [] t6310 = true := by
  dsimp only [t6310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13904_ok,t13905_ok,t13906_ok,t13907_ok,t13908_ok,t13909_ok,t13910_ok]
  decide +kernel
def t6309 : CertTree := (.dual 10003 [(732,p 0x5d72d282a9a268a41852082902),(488,p 0x5d729282289a58841842082102),(487,p 0x5d325282269a2108),(488,p 0x2d4a1e6962108),(488,p 0x294a1a294a)] [])
theorem t6309_ok : checkTreeNode 12 85 7 [1,3,6,0,0,0,0,2,0,0,5] [] [] t6309 = true := by
  decide +kernel
def t6308 : CertTree := (.dual 48 [(2,p 0xbae5a505d344f34518828c2),(1,p 0xbae5a504d13cd2c418820c2),(2,p 0xbae5a504513cd24418820c2),(3,p 0x2e5a5244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t6308_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,2,0,0,5] [6] [] t6308 = true := by
  decide +kernel
def t6158 : CertTree := (.branch false t13658 [(2,t13659),(3,t13660),(4,t13661),(5,t13662),(7,t13663),(9,t13664)])
theorem t6158_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,2,0,6,0,3] [] [] t6158 = true := by
  dsimp only [t6158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13658_ok,t13659_ok,t13660_ok,t13661_ok,t13662_ok,t13663_ok,t13664_ok]
  decide +kernel
end Pure12L85
