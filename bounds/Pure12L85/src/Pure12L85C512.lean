import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202635 : CertTree := (.conflictDup 3 6 7 9)
theorem t202635_ok : checkTreeNode 12 85 15 [1,4,0,7,6,10,2,14,9,8,3] [] [] t202635 = true := by
  decide +kernel
def t202634 : CertTree := (.conflictDup 1 3 4 7)
theorem t202634_ok : checkTreeNode 12 85 15 [1,4,14,7,6,10,2,0,9,8,3] [] [] t202634 = true := by
  decide +kernel
def t202633 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202633_ok : checkTreeNode 12 85 15 [1,4,0,7,6,10,2,0,9,8,3] [14] [] t202633 = true := by
  decide +kernel
def t189199 : CertTree := (.conflictDup 3 7 7 9)
theorem t189199_ok : checkTreeNode 12 85 14 [1,4,0,8,6,9,2,13,12,7,3] [] [] t189199 = true := by
  decide +kernel
def t189198 : CertTree := (.conflictDup 1 3 4 7)
theorem t189198_ok : checkTreeNode 12 85 14 [1,4,13,8,6,9,2,0,12,7,3] [] [] t189198 = true := by
  decide +kernel
def t189197 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189197_ok : checkTreeNode 12 85 14 [1,4,0,8,6,9,2,0,12,7,3] [13] [] t189197 = true := by
  decide +kernel
def t189196 : CertTree := (.conflictDup 4 6 7 9)
theorem t189196_ok : checkTreeNode 12 85 14 [1,4,10,0,6,13,2,7,12,8,3] [] [] t189196 = true := by
  decide +kernel
def t189195 : CertTree := (.conflictDup 2 4 8 11)
theorem t189195_ok : checkTreeNode 12 85 14 [1,4,10,13,6,0,2,7,12,8,3] [] [] t189195 = true := by
  decide +kernel
def t189194 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t189194_ok : checkTreeNode 12 85 14 [1,4,10,0,6,0,2,7,12,8,3] [13] [] t189194 = true := by
  decide +kernel
def t189193 : CertTree := (.conflictDup 2 5 7 10)
theorem t189193_ok : checkTreeNode 12 85 14 [1,4,10,12,6,0,2,7,13,8,3] [] [] t189193 = true := by
  decide +kernel
def t189192 : CertTree := (.conflictDup 2 4 5 8)
theorem t189192_ok : checkTreeNode 12 85 14 [1,4,10,12,6,13,2,7,0,8,3] [] [] t189192 = true := by
  decide +kernel
def t189191 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189191_ok : checkTreeNode 12 85 14 [1,4,10,12,6,0,2,7,0,8,3] [13] [] t189191 = true := by
  decide +kernel
def t189190 : CertTree := (.branch false t202633 [(2,t202634),(7,t202635)])
theorem t189190_ok : checkTreeNode 12 85 14 [1,4,0,7,6,10,2,0,9,8,3] [] [] t189190 = true := by
  dsimp only [t189190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202633_ok,t202634_ok,t202635_ok]
  decide +kernel
def t162669 : CertTree := (.conflictDup 1 5 7 11)
theorem t162669_ok : checkTreeNode 12 85 13 [1,4,9,11,6,0,2,12,8,7,3] [] [] t162669 = true := by
  decide +kernel
def t162668 : CertTree := (.conflictDup 4 6 8 11)
theorem t162668_ok : checkTreeNode 12 85 13 [1,4,9,11,6,12,2,0,8,7,3] [] [] t162668 = true := by
  decide +kernel
def t162667 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t162667_ok : checkTreeNode 12 85 13 [1,4,9,11,6,0,2,0,8,7,3] [12] [] t162667 = true := by
  decide +kernel
def t162666 : CertTree := (.branch false t189197 [(2,t189198),(7,t189199)])
theorem t162666_ok : checkTreeNode 12 85 13 [1,4,0,8,6,9,2,0,12,7,3] [] [] t162666 = true := by
  dsimp only [t162666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189197_ok,t189198_ok,t189199_ok]
  decide +kernel
def t162665 : CertTree := (.conflictDup 3 5 6 8)
theorem t162665_ok : checkTreeNode 12 85 13 [1,4,0,8,6,9,2,12,0,7,3] [] [] t162665 = true := by
  decide +kernel
def t162664 : CertTree := (.conflictDup 0 3 4 7)
theorem t162664_ok : checkTreeNode 12 85 13 [1,4,12,8,6,9,2,0,0,7,3] [] [] t162664 = true := by
  decide +kernel
def t162663 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t162663_ok : checkTreeNode 12 85 13 [1,4,0,8,6,9,2,0,0,7,3] [12] [] t162663 = true := by
  decide +kernel
def t162662 : CertTree := (.branch false t189194 [(3,t189195),(5,t189196)])
theorem t162662_ok : checkTreeNode 12 85 13 [1,4,10,0,6,0,2,7,12,8,3] [] [] t162662 = true := by
  dsimp only [t162662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189194_ok,t189195_ok,t189196_ok]
  decide +kernel
def t162661 : CertTree := (.conflictDup 1 3 5 7)
theorem t162661_ok : checkTreeNode 12 85 13 [1,4,10,0,6,12,2,7,0,8,3] [] [] t162661 = true := by
  decide +kernel
def t162660 : CertTree := (.branch false t189191 [(5,t189192),(8,t189193)])
theorem t162660_ok : checkTreeNode 12 85 13 [1,4,10,12,6,0,2,7,0,8,3] [] [] t162660 = true := by
  dsimp only [t162660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189191_ok,t189192_ok,t189193_ok]
  decide +kernel
def t162659 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t162659_ok : checkTreeNode 12 85 13 [1,4,10,0,6,0,2,7,0,8,3] [12] [] t162659 = true := by
  decide +kernel
def t162658 : CertTree := (.advance 3 5 t189190)
theorem t162658_ok : checkTreeNode 12 85 13 [1,4,0,7,6,10,2,0,9,8,3] [] [] t162658 = true := by
  dsimp only [t162658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189190_ok]
  decide +kernel
def t124706 : CertTree := (.conflictDup 1 3 6 8)
theorem t124706_ok : checkTreeNode 12 85 12 [1,4,9,0,6,0,2,11,8,7,3] [] [] t124706 = true := by
  decide +kernel
def t124705 : CertTree := (.conflictDup 1 3 5 7)
theorem t124705_ok : checkTreeNode 12 85 12 [1,4,9,0,6,11,2,0,8,7,3] [] [] t124705 = true := by
  decide +kernel
def t124704 : CertTree := (.branch false t162667 [(5,t162668),(7,t162669)])
theorem t124704_ok : checkTreeNode 12 85 12 [1,4,9,11,6,0,2,0,8,7,3] [] [] t124704 = true := by
  dsimp only [t124704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162667_ok,t162668_ok,t162669_ok]
  decide +kernel
def t124703 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t124703_ok : checkTreeNode 12 85 12 [1,4,9,0,6,0,2,0,8,7,3] [11] [] t124703 = true := by
  decide +kernel
def t124702 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t124702_ok : checkTreeNode 12 85 12 [1,4,0,8,6,0,2,11,9,7,3] [] [] t124702 = true := by
  decide +kernel
def t124701 : CertTree := (.conflictDup 4 7 8 11)
theorem t124701_ok : checkTreeNode 12 85 12 [1,4,0,8,6,11,2,0,9,7,3] [] [] t124701 = true := by
  decide +kernel
def t124700 : CertTree := (.conflictDup 2 4 8 11)
theorem t124700_ok : checkTreeNode 12 85 12 [1,4,11,8,6,0,2,0,9,7,3] [] [] t124700 = true := by
  decide +kernel
def t124699 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t124699_ok : checkTreeNode 12 85 12 [1,4,0,8,6,0,2,0,9,7,3] [11] [] t124699 = true := by
  decide +kernel
def t124698 : CertTree := (.branch false t162663 [(2,t162664),(7,t162665),(8,t162666)])
theorem t124698_ok : checkTreeNode 12 85 12 [1,4,0,8,6,9,2,0,0,7,3] [] [] t124698 = true := by
  dsimp only [t124698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162663_ok,t162664_ok,t162665_ok,t162666_ok]
  decide +kernel
def t124697 : CertTree := (.conflictDup 0 3 6 8)
theorem t124697_ok : checkTreeNode 12 85 12 [1,4,8,0,6,0,2,11,9,7,3] [] [] t124697 = true := by
  decide +kernel
def t124696 : CertTree := (.conflictDup 4 7 8 11)
theorem t124696_ok : checkTreeNode 12 85 12 [1,4,8,0,6,11,2,0,9,7,3] [] [] t124696 = true := by
  decide +kernel
def t124695 : CertTree := (.conflictDup 2 4 8 11)
theorem t124695_ok : checkTreeNode 12 85 12 [1,4,8,11,6,0,2,0,9,7,3] [] [] t124695 = true := by
  decide +kernel
def t124694 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t124694_ok : checkTreeNode 12 85 12 [1,4,8,0,6,0,2,0,9,7,3] [11] [] t124694 = true := by
  decide +kernel
def t124693 : CertTree := (.branch false t162659 [(3,t162660),(5,t162661),(8,t162662)])
theorem t124693_ok : checkTreeNode 12 85 12 [1,4,10,0,6,0,2,7,0,8,3] [] [] t124693 = true := by
  dsimp only [t124693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162659_ok,t162660_ok,t162661_ok,t162662_ok]
  decide +kernel
def t124692 : CertTree := (.advance 5 7 t162658)
theorem t124692_ok : checkTreeNode 12 85 12 [1,4,0,7,6,10,2,0,9,8,3] [] [] t124692 = true := by
  dsimp only [t124692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162658_ok]
  decide +kernel
def t87785 : CertTree := (.branch false t124703 [(3,t124704),(5,t124705),(7,t124706)])
theorem t87785_ok : checkTreeNode 12 85 11 [1,4,9,0,6,0,2,0,8,7,3] [] [] t87785 = true := by
  dsimp only [t87785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124703_ok,t124704_ok,t124705_ok,t124706_ok]
  decide +kernel
def t87784 : CertTree := (.branch false t124699 [(2,t124700),(5,t124701),(7,t124702)])
theorem t87784_ok : checkTreeNode 12 85 11 [1,4,0,8,6,0,2,0,9,7,3] [] [] t87784 = true := by
  dsimp only [t87784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124699_ok,t124700_ok,t124701_ok,t124702_ok]
  decide +kernel
def t87783 : CertTree := (.advance 5 7 t124698)
theorem t87783_ok : checkTreeNode 12 85 11 [1,4,0,8,6,9,2,0,0,7,3] [] [] t87783 = true := by
  dsimp only [t87783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124698_ok]
  decide +kernel
def t87782 : CertTree := (.branch false t124694 [(3,t124695),(5,t124696),(7,t124697)])
theorem t87782_ok : checkTreeNode 12 85 11 [1,4,8,0,6,0,2,0,9,7,3] [] [] t87782 = true := by
  dsimp only [t87782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124694_ok,t124695_ok,t124696_ok,t124697_ok]
  decide +kernel
def t87781 : CertTree := (.dual 16 [(1,p 0x4c831478a41852082902),(1,p 0x4c831458a41842082102)] [])
theorem t87781_ok : checkTreeNode 12 85 11 [1,4,9,0,6,0,2,10,7,8,3] [] [] t87781 = true := by
  decide +kernel
def t87780 : CertTree := (.conflictDup 4 7 8 11)
theorem t87780_ok : checkTreeNode 12 85 11 [1,4,9,0,6,10,2,0,7,8,3] [] [] t87780 = true := by
  decide +kernel
def t87779 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t87779_ok : checkTreeNode 12 85 11 [1,4,9,10,6,0,2,0,7,8,3] [] [] t87779 = true := by
  decide +kernel
def t87778 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t87778_ok : checkTreeNode 12 85 11 [1,4,9,0,6,0,2,0,7,8,3] [10] [] t87778 = true := by
  decide +kernel
def t87777 : CertTree := (.conflictDup 6 8 9 11)
theorem t87777_ok : checkTreeNode 12 85 11 [1,4,0,8,6,0,2,10,7,9,3] [] [] t87777 = true := by
  decide +kernel
def t87776 : CertTree := (.conflictDup 5 7 9 11)
theorem t87776_ok : checkTreeNode 12 85 11 [1,4,0,8,6,10,2,0,7,9,3] [] [] t87776 = true := by
  decide +kernel
def t87775 : CertTree := (.conflictDup 1 3 3 5)
theorem t87775_ok : checkTreeNode 12 85 11 [1,4,10,8,6,0,2,0,7,9,3] [] [] t87775 = true := by
  decide +kernel
def t87774 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87774_ok : checkTreeNode 12 85 11 [1,4,0,8,6,0,2,0,7,9,3] [10] [] t87774 = true := by
  decide +kernel
def t87773 : CertTree := (.conflictDup 4 7 8 10)
theorem t87773_ok : checkTreeNode 12 85 11 [1,4,0,8,6,9,2,0,7,10,3] [] [] t87773 = true := by
  decide +kernel
def t87772 : CertTree := (.conflictDup 4 7 7 9)
theorem t87772_ok : checkTreeNode 12 85 11 [1,4,0,8,6,9,2,10,7,0,3] [] [] t87772 = true := by
  decide +kernel
def t87771 : CertTree := (.conflictDup 0 3 4 6)
theorem t87771_ok : checkTreeNode 12 85 11 [1,4,10,8,6,9,2,0,7,0,3] [] [] t87771 = true := by
  decide +kernel
def t87770 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t87770_ok : checkTreeNode 12 85 11 [1,4,0,8,6,9,2,0,7,0,3] [10] [] t87770 = true := by
  decide +kernel
def t87769 : CertTree := (.conflictDup 0 3 9 11)
theorem t87769_ok : checkTreeNode 12 85 11 [1,4,8,0,6,9,2,0,7,10,3] [] [] t87769 = true := by
  decide +kernel
def t87768 : CertTree := (.conflictDup 4 7 7 9)
theorem t87768_ok : checkTreeNode 12 85 11 [1,4,8,0,6,9,2,10,7,0,3] [] [] t87768 = true := by
  decide +kernel
def t87767 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t87767_ok : checkTreeNode 12 85 11 [1,4,8,10,6,9,2,0,7,0,3] [] [] t87767 = true := by
  decide +kernel
def t87766 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t87766_ok : checkTreeNode 12 85 11 [1,4,8,0,6,9,2,0,7,0,3] [10] [] t87766 = true := by
  decide +kernel
def t87765 : CertTree := (.dual 16 [(1,p 0x990628f2c518828c2),(1,p 0x990628b2c418820c2)] [])
theorem t87765_ok : checkTreeNode 12 85 11 [1,4,0,0,6,0,2,7,10,8,3] [] [] t87765 = true := by
  decide +kernel
def t87764 : CertTree := (.dual 10003 [(667,p 0x5cb4a05a4e25261292912c518828c2),(333,p 0x17252812938b1c318818c2),(1000,p 0x12948b1c318818c2)] [])
theorem t87764_ok : checkTreeNode 12 85 11 [1,4,0,0,6,10,2,7,0,8,3] [] [] t87764 = true := by
  decide +kernel
def t87763 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t87763_ok : checkTreeNode 12 85 11 [1,4,0,10,6,0,2,7,0,8,3] [] [] t87763 = true := by
  decide +kernel
def t87762 : CertTree := (.advance 9 11 t124693)
theorem t87762_ok : checkTreeNode 12 85 11 [1,4,10,0,6,0,2,7,0,8,3] [] [] t87762 = true := by
  dsimp only [t87762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124693_ok]
  decide +kernel
def t87761 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t87761_ok : checkTreeNode 12 85 11 [1,4,0,0,6,0,2,7,0,8,3] [10] [] t87761 = true := by
  decide +kernel
def t87760 : CertTree := (.dual 4 [(1,p 0x890838b1c318818c2),(1,p 0x1121071618c6)] [])
theorem t87760_ok : checkTreeNode 12 85 11 [1,4,0,0,6,7,2,0,10,8,3] [] [] t87760 = true := by
  decide +kernel
def t87759 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292614929134618830c2),(277,p 0xb92940b1c318818c2),(834,p 0x14948b1c318818c2)] [])
theorem t87759_ok : checkTreeNode 12 85 11 [1,4,0,0,6,7,2,10,0,8,3] [] [] t87759 = true := by
  decide +kernel
def t87758 : CertTree := (.dual 10005 [(667,p 0x5d72d0716830941442083c718838c2),(1333,p 0x4a52)] [])
theorem t87758_ok : checkTreeNode 12 85 11 [1,4,0,10,6,7,2,0,0,8,3] [] [] t87758 = true := by
  decide +kernel
def t87757 : CertTree := (.conflictDup 0 3 4 7)
theorem t87757_ok : checkTreeNode 12 85 11 [1,4,10,0,6,7,2,0,0,8,3] [] [] t87757 = true := by
  decide +kernel
def t87756 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t87756_ok : checkTreeNode 12 85 11 [1,4,0,0,6,7,2,0,0,8,3] [10] [] t87756 = true := by
  decide +kernel
def t87755 : CertTree := (.dual 51 [(2,p 0x4c8314418834518828c2),(3,p 0x4c831439882c518828c2),(1,p 0x398c24318818c2)] [])
theorem t87755_ok : checkTreeNode 12 85 11 [1,4,0,7,6,0,2,10,9,8,3] [] [] t87755 = true := by
  decide +kernel
def t87754 : CertTree := (.advance 9 11 t124692)
theorem t87754_ok : checkTreeNode 12 85 11 [1,4,0,7,6,10,2,0,9,8,3] [] [] t87754 = true := by
  dsimp only [t87754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124692_ok]
  decide +kernel
def t87753 : CertTree := (.conflictDup 2 4 8 10)
theorem t87753_ok : checkTreeNode 12 85 11 [1,4,10,7,6,0,2,0,9,8,3] [] [] t87753 = true := by
  decide +kernel
def t87752 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87752_ok : checkTreeNode 12 85 11 [1,4,0,7,6,0,2,0,9,8,3] [10] [] t87752 = true := by
  decide +kernel
def t87751 : CertTree := (.conflictDup 6 8 9 11)
theorem t87751_ok : checkTreeNode 12 85 11 [1,4,0,7,6,0,2,10,8,9,3] [] [] t87751 = true := by
  decide +kernel
def t87750 : CertTree := (.conflictDup 5 7 9 11)
theorem t87750_ok : checkTreeNode 12 85 11 [1,4,0,7,6,10,2,0,8,9,3] [] [] t87750 = true := by
  decide +kernel
def t87749 : CertTree := (.conflictDup 2 4 8 10)
theorem t87749_ok : checkTreeNode 12 85 11 [1,4,10,7,6,0,2,0,8,9,3] [] [] t87749 = true := by
  decide +kernel
def t87748 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87748_ok : checkTreeNode 12 85 11 [1,4,0,7,6,0,2,0,8,9,3] [10] [] t87748 = true := by
  decide +kernel
def t51852 : CertTree := (.dual 11 [(1,p 0x88e628d2c418820c2),(1,p 0x88e628b24318818c2),(1,p 0x2108)] [])
theorem t51852_ok : checkTreeNode 12 85 10 [1,4,0,0,6,0,2,9,8,7,3] [] [] t51852 = true := by
  decide +kernel
def t51851 : CertTree := (.conflictDup 4 6 8 10)
theorem t51851_ok : checkTreeNode 12 85 10 [1,4,0,0,6,9,2,0,8,7,3] [] [] t51851 = true := by
  decide +kernel
def t51850 : CertTree := (.conflictDup 3 5 8 10)
theorem t51850_ok : checkTreeNode 12 85 10 [1,4,0,9,6,0,2,0,8,7,3] [] [] t51850 = true := by
  decide +kernel
def t51849 : CertTree := (.advance 9 11 t87785)
theorem t51849_ok : checkTreeNode 12 85 10 [1,4,9,0,6,0,2,0,8,7,3] [] [] t51849 = true := by
  dsimp only [t51849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87785_ok]
  decide +kernel
def t51848 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51848_ok : checkTreeNode 12 85 10 [1,4,0,0,6,0,2,0,8,7,3] [9] [] t51848 = true := by
  decide +kernel
def t51847 : CertTree := (.advance 9 11 t87784)
theorem t51847_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,2,0,9,7,3] [] [] t51847 = true := by
  dsimp only [t51847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87784_ok]
  decide +kernel
def t51846 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t51846_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,2,9,0,7,3] [] [] t51846 = true := by
  decide +kernel
def t51845 : CertTree := (.advance 9 11 t87783)
theorem t51845_ok : checkTreeNode 12 85 10 [1,4,0,8,6,9,2,0,0,7,3] [] [] t51845 = true := by
  dsimp only [t51845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87783_ok]
  decide +kernel
def t51844 : CertTree := (.conflictDup 0 3 3 5)
theorem t51844_ok : checkTreeNode 12 85 10 [1,4,9,8,6,0,2,0,0,7,3] [] [] t51844 = true := by
  decide +kernel
def t51843 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t51843_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,2,0,0,7,3] [9] [] t51843 = true := by
  decide +kernel
def t51842 : CertTree := (.advance 9 11 t87782)
theorem t51842_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,2,0,9,7,3] [] [] t51842 = true := by
  dsimp only [t51842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87782_ok]
  decide +kernel
def t51841 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t51841_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,2,9,0,7,3] [] [] t51841 = true := by
  decide +kernel
def t51840 : CertTree := (.dual 2 [(1,p 0x1544841c2108),(1,p 0x2108)] [])
theorem t51840_ok : checkTreeNode 12 85 10 [1,4,8,0,6,9,2,0,0,7,3] [] [] t51840 = true := by
  decide +kernel
def t51839 : CertTree := (.dual 11 [(1,p 0xbae4a0e4473143188),(1,p 0x5d121071e318a),(1,p 0x1344841c398c)] [])
theorem t51839_ok : checkTreeNode 12 85 10 [1,4,8,9,6,0,2,0,0,7,3] [] [] t51839 = true := by
  decide +kernel
def t51838 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t51838_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,2,0,0,7,3] [9] [] t51838 = true := by
  decide +kernel
def t51837 : CertTree := (.conflictDup 6 8 9 11)
theorem t51837_ok : checkTreeNode 12 85 10 [1,4,0,0,6,0,2,9,7,8,3] [] [] t51837 = true := by
  decide +kernel
def t51836 : CertTree := (.conflictDup 5 7 9 11)
theorem t51836_ok : checkTreeNode 12 85 10 [1,4,0,0,6,9,2,0,7,8,3] [] [] t51836 = true := by
  decide +kernel
def t51835 : CertTree := (.conflictDup 3 5 8 10)
theorem t51835_ok : checkTreeNode 12 85 10 [1,4,0,9,6,0,2,0,7,8,3] [] [] t51835 = true := by
  decide +kernel
def t51834 : CertTree := (.branch false t87778 [(3,t87779),(5,t87780),(7,t87781)])
theorem t51834_ok : checkTreeNode 12 85 10 [1,4,9,0,6,0,2,0,7,8,3] [] [] t51834 = true := by
  dsimp only [t51834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87778_ok,t87779_ok,t87780_ok,t87781_ok]
  decide +kernel
def t51833 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51833_ok : checkTreeNode 12 85 10 [1,4,0,0,6,0,2,0,7,8,3] [9] [] t51833 = true := by
  decide +kernel
def t51832 : CertTree := (.conflictDup 4 7 8 10)
theorem t51832_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,2,0,7,9,3] [] [] t51832 = true := by
  decide +kernel
def t51831 : CertTree := (.conflictDup 4 7 7 9)
theorem t51831_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,2,9,7,0,3] [] [] t51831 = true := by
  decide +kernel
def t51830 : CertTree := (.dual 10005 [(222,p 0xb96a4972d0716830a4144a083c718838c2),(445,p 0xb96a4972d0714830941442083c718838c2),(3555,p 0x5294)] [])
theorem t51830_ok : checkTreeNode 12 85 10 [1,4,0,9,6,8,2,0,7,0,3] [] [] t51830 = true := by
  decide +kernel
def t51829 : CertTree := (.conflictDup 0 3 4 6)
theorem t51829_ok : checkTreeNode 12 85 10 [1,4,9,0,6,8,2,0,7,0,3] [] [] t51829 = true := by
  decide +kernel
def t51828 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t51828_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,2,0,7,0,3] [9] [] t51828 = true := by
  decide +kernel
def t51827 : CertTree := (.branch false t87774 [(2,t87775),(5,t87776),(7,t87777)])
theorem t51827_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,2,0,7,9,3] [] [] t51827 = true := by
  dsimp only [t51827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87774_ok,t87775_ok,t87776_ok,t87777_ok]
  decide +kernel
def t51826 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t51826_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,2,9,7,0,3] [] [] t51826 = true := by
  decide +kernel
def t51825 : CertTree := (.branch false t87770 [(2,t87771),(7,t87772),(9,t87773)])
theorem t51825_ok : checkTreeNode 12 85 10 [1,4,0,8,6,9,2,0,7,0,3] [] [] t51825 = true := by
  dsimp only [t51825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87770_ok,t87771_ok,t87772_ok,t87773_ok]
  decide +kernel
def t51824 : CertTree := (.conflictDup 0 3 3 5)
theorem t51824_ok : checkTreeNode 12 85 10 [1,4,9,8,6,0,2,0,7,0,3] [] [] t51824 = true := by
  decide +kernel
def t51823 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t51823_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,2,0,7,0,3] [9] [] t51823 = true := by
  decide +kernel
def t51822 : CertTree := (.conflictDup 1 3 9 11)
theorem t51822_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,2,0,7,9,3] [] [] t51822 = true := by
  decide +kernel
def t51821 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831468a41852082902),(834,p 0xb96a48f1cc5162106)] [])
theorem t51821_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,2,9,7,0,3] [] [] t51821 = true := by
  decide +kernel
def t51820 : CertTree := (.branch false t87766 [(3,t87767),(7,t87768),(9,t87769)])
theorem t51820_ok : checkTreeNode 12 85 10 [1,4,8,0,6,9,2,0,7,0,3] [] [] t51820 = true := by
  dsimp only [t51820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87766_ok,t87767_ok,t87768_ok,t87769_ok]
  decide +kernel
def t51819 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t51819_ok : checkTreeNode 12 85 10 [1,4,8,9,6,0,2,0,7,0,3] [] [] t51819 = true := by
  decide +kernel
def t51818 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t51818_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,2,0,7,0,3] [9] [] t51818 = true := by
  decide +kernel
def t51817 : CertTree := (.branch false t87761 [(2,t87762),(3,t87763),(5,t87764),(8,t87765)])
theorem t51817_ok : checkTreeNode 12 85 10 [1,4,0,0,6,0,2,7,0,8,3] [] [] t51817 = true := by
  dsimp only [t51817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87761_ok,t87762_ok,t87763_ok,t87764_ok,t87765_ok]
  decide +kernel
def t51816 : CertTree := (.branch false t87756 [(2,t87757),(3,t87758),(7,t87759),(8,t87760)])
theorem t51816_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,2,0,0,8,3] [] [] t51816 = true := by
  dsimp only [t51816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87756_ok,t87757_ok,t87758_ok,t87759_ok,t87760_ok]
  decide +kernel
def t51815 : CertTree := (.branch false t87752 [(2,t87753),(5,t87754),(7,t87755)])
theorem t51815_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,2,0,9,8,3] [] [] t51815 = true := by
  dsimp only [t51815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87752_ok,t87753_ok,t87754_ok,t87755_ok]
  decide +kernel
def t51814 : CertTree := (.conflictDup 6 8 9 11)
theorem t51814_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,2,9,0,8,3] [] [] t51814 = true := by
  decide +kernel
def t51813 : CertTree := (.conflictDup 5 7 9 11)
theorem t51813_ok : checkTreeNode 12 85 10 [1,4,0,7,6,9,2,0,0,8,3] [] [] t51813 = true := by
  decide +kernel
def t51812 : CertTree := (.conflictDup 1 3 3 5)
theorem t51812_ok : checkTreeNode 12 85 10 [1,4,9,7,6,0,2,0,0,8,3] [] [] t51812 = true := by
  decide +kernel
def t51811 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t51811_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,2,0,0,8,3] [9] [] t51811 = true := by
  decide +kernel
def t51810 : CertTree := (.branch false t87748 [(2,t87749),(5,t87750),(7,t87751)])
theorem t51810_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,2,0,8,9,3] [] [] t51810 = true := by
  dsimp only [t51810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87748_ok,t87749_ok,t87750_ok,t87751_ok]
  decide +kernel
def t51809 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t51809_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,2,9,8,0,3] [] [] t51809 = true := by
  decide +kernel
def t51808 : CertTree := (.dual 10005 [(222,p 0xb96a4972d0716830a4144a083c718838c2),(445,p 0xb96a4972d0714830941442083c718838c2),(3555,p 0x5294)] [])
theorem t51808_ok : checkTreeNode 12 85 10 [1,4,0,7,6,9,2,0,8,0,3] [] [] t51808 = true := by
  decide +kernel
def t51807 : CertTree := (.conflictDup 1 3 3 5)
theorem t51807_ok : checkTreeNode 12 85 10 [1,4,9,7,6,0,2,0,8,0,3] [] [] t51807 = true := by
  decide +kernel
def t51806 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t51806_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,2,0,8,0,3] [9] [] t51806 = true := by
  decide +kernel
def t51805 : CertTree := (.conflictDup 0 3 9 11)
theorem t51805_ok : checkTreeNode 12 85 10 [1,4,7,0,6,0,2,0,8,9,3] [] [] t51805 = true := by
  decide +kernel
def t51804 : CertTree := (.conflictDup 1 3 6 8)
theorem t51804_ok : checkTreeNode 12 85 10 [1,4,7,0,6,0,2,9,8,0,3] [] [] t51804 = true := by
  decide +kernel
def t51803 : CertTree := (.conflictDup 1 3 5 7)
theorem t51803_ok : checkTreeNode 12 85 10 [1,4,7,0,6,9,2,0,8,0,3] [] [] t51803 = true := by
  decide +kernel
def t51802 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t51802_ok : checkTreeNode 12 85 10 [1,4,7,9,6,0,2,0,8,0,3] [] [] t51802 = true := by
  decide +kernel
def t51801 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t51801_ok : checkTreeNode 12 85 10 [1,4,7,0,6,0,2,0,8,0,3] [9] [] t51801 = true := by
  decide +kernel
def t27273 : CertTree := (.branch false t51848 [(2,t51849),(3,t51850),(5,t51851),(7,t51852)])
theorem t27273_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,2,0,8,7,3] [] [] t27273 = true := by
  dsimp only [t27273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51848_ok,t51849_ok,t51850_ok,t51851_ok,t51852_ok]
  decide +kernel
def t27272 : CertTree := (.conflictDup 6 8 9 11)
theorem t27272_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,2,8,0,7,3] [] [] t27272 = true := by
  decide +kernel
def t27271 : CertTree := (.conflictDup 5 7 9 11)
theorem t27271_ok : checkTreeNode 12 85 9 [1,4,0,0,6,8,2,0,0,7,3] [] [] t27271 = true := by
  decide +kernel
def t27270 : CertTree := (.branch false t51843 [(2,t51844),(5,t51845),(7,t51846),(8,t51847)])
theorem t27270_ok : checkTreeNode 12 85 9 [1,4,0,8,6,0,2,0,0,7,3] [] [] t27270 = true := by
  dsimp only [t27270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51843_ok,t51844_ok,t51845_ok,t51846_ok,t51847_ok]
  decide +kernel
def t27269 : CertTree := (.branch false t51838 [(3,t51839),(5,t51840),(7,t51841),(8,t51842)])
theorem t27269_ok : checkTreeNode 12 85 9 [1,4,8,0,6,0,2,0,0,7,3] [] [] t27269 = true := by
  dsimp only [t27269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51838_ok,t51839_ok,t51840_ok,t51841_ok,t51842_ok]
  decide +kernel
def t27268 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t27268_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,2,0,0,7,3] [8] [] t27268 = true := by
  decide +kernel
def t27267 : CertTree := (.branch false t51833 [(2,t51834),(3,t51835),(5,t51836),(7,t51837)])
theorem t27267_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,2,0,7,8,3] [] [] t27267 = true := by
  dsimp only [t27267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51833_ok,t51834_ok,t51835_ok,t51836_ok,t51837_ok]
  decide +kernel
def t27266 : CertTree := (.dual 10000 [(667,p 0x172d4916a40b51c992628f2c518828c2),(333,p 0x172d4916a40b51c890628b2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t27266_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,2,8,7,0,3] [] [] t27266 = true := by
  decide +kernel
def t27265 : CertTree := (.branch false t51828 [(2,t51829),(3,t51830),(7,t51831),(9,t51832)])
theorem t27265_ok : checkTreeNode 12 85 9 [1,4,0,0,6,8,2,0,7,0,3] [] [] t27265 = true := by
  dsimp only [t27265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51828_ok,t51829_ok,t51830_ok,t51831_ok,t51832_ok]
  decide +kernel
def t27264 : CertTree := (.branch false t51823 [(2,t51824),(5,t51825),(7,t51826),(9,t51827)])
theorem t27264_ok : checkTreeNode 12 85 9 [1,4,0,8,6,0,2,0,7,0,3] [] [] t27264 = true := by
  dsimp only [t27264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51823_ok,t51824_ok,t51825_ok,t51826_ok,t51827_ok]
  decide +kernel
def t27263 : CertTree := (.branch false t51818 [(3,t51819),(5,t51820),(7,t51821),(9,t51822)])
theorem t27263_ok : checkTreeNode 12 85 9 [1,4,8,0,6,0,2,0,7,0,3] [] [] t27263 = true := by
  dsimp only [t27263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51818_ok,t51819_ok,t51820_ok,t51821_ok,t51822_ok]
  decide +kernel
def t27262 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t27262_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,2,0,7,0,3] [8] [] t27262 = true := by
  decide +kernel
def t27261 : CertTree := (.advance 6 8 t51817)
theorem t27261_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,2,7,0,8,3] [] [] t27261 = true := by
  dsimp only [t27261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51817_ok]
  decide +kernel
def t27260 : CertTree := (.dual 10000 [(667,p 0x172d4916a40b51c992628f2c518828c2),(333,p 0x172d4916a40b51c890628b2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t27260_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,2,7,8,0,3] [] [] t27260 = true := by
  decide +kernel
def t27259 : CertTree := (.dual 10006 [(364,p 0x175cb4a05a4e2d2616929344718838c2),(545,p 0x5d5252812938b1c318818c2),(2000,p 0x1725291218c6)] [])
theorem t27259_ok : checkTreeNode 12 85 9 [1,4,0,0,6,8,2,7,0,0,3] [] [] t27259 = true := by
  decide +kernel
def t27258 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t27258_ok : checkTreeNode 12 85 9 [1,4,0,8,6,0,2,7,0,0,3] [] [] t27258 = true := by
  decide +kernel
def t27257 : CertTree := (.dual 10000 [(909,p 0x175cb4a05a4e4c831478a41852082902),(909,p 0xb9294873182108),(455,p 0x5a94)] [])
theorem t27257_ok : checkTreeNode 12 85 9 [1,4,8,0,6,0,2,7,0,0,3] [] [] t27257 = true := by
  decide +kernel
def t27256 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t27256_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,2,7,0,0,3] [8] [] t27256 = true := by
  decide +kernel
def t27255 : CertTree := (.advance 5 7 t51816)
theorem t27255_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,2,0,0,8,3] [] [] t27255 = true := by
  dsimp only [t27255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51816_ok]
  decide +kernel
def t27254 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d061682933c718838c2),(1250,p 0x5cb524890838b1c318818c2)] [])
theorem t27254_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,2,0,8,0,3] [] [] t27254 = true := by
  decide +kernel
def t27253 : CertTree := (.dual 9998 [(294,p 0x175cb4a05a4e29261492913c618830c2),(294,p 0x175cb4a0524e252612928f34618830c2),(588,p 0x2eb92940d1c318818c2),(883,p 0x5c94a418c6),(882,p 0x5294)] [])
theorem t27253_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,2,8,0,0,3] [] [] t27253 = true := by
  decide +kernel
def t27252 : CertTree := (.dual 10006 [(541,p 0x175d72d071683094144a083c718838c2),(270,p 0x5d74c941c420c2c418820c2),(1081,p 0x2a4a52)] [])
theorem t27252_ok : checkTreeNode 12 85 9 [1,4,0,8,6,7,2,0,0,0,3] [] [] t27252 = true := by
  decide +kernel
def t27251 : CertTree := (.conflictDup 0 3 4 6)
theorem t27251_ok : checkTreeNode 12 85 9 [1,4,8,0,6,7,2,0,0,0,3] [] [] t27251 = true := by
  decide +kernel
def t27250 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t27250_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,2,0,0,0,3] [8] [] t27250 = true := by
  decide +kernel
def t27249 : CertTree := (.branch false t51811 [(2,t51812),(5,t51813),(7,t51814),(8,t51815)])
theorem t27249_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,2,0,0,8,3] [] [] t27249 = true := by
  dsimp only [t27249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51811_ok,t51812_ok,t51813_ok,t51814_ok,t51815_ok]
  decide +kernel
def t27248 : CertTree := (.branch false t51806 [(2,t51807),(5,t51808),(7,t51809),(9,t51810)])
theorem t27248_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,2,0,8,0,3] [] [] t27248 = true := by
  dsimp only [t27248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51806_ok,t51807_ok,t51808_ok,t51809_ok,t51810_ok]
  decide +kernel
def t27247 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t27247_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,2,8,0,0,3] [] [] t27247 = true := by
  decide +kernel
def t27246 : CertTree := (.dual 10006 [(541,p 0x175d72d071683094144a083c718838c2),(270,p 0x5d74c941c420c2c418820c2),(1081,p 0x2a4a52)] [])
theorem t27246_ok : checkTreeNode 12 85 9 [1,4,0,7,6,8,2,0,0,0,3] [] [] t27246 = true := by
  decide +kernel
def t27245 : CertTree := (.conflictDup 0 3 3 5)
theorem t27245_ok : checkTreeNode 12 85 9 [1,4,8,7,6,0,2,0,0,0,3] [] [] t27245 = true := by
  decide +kernel
def t27244 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t27244_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,2,0,0,0,3] [8] [] t27244 = true := by
  decide +kernel
def t27243 : CertTree := (.conflictDup 1 3 9 11)
theorem t27243_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,2,0,0,8,3] [] [] t27243 = true := by
  decide +kernel
def t27242 : CertTree := (.branch false t51801 [(3,t51802),(5,t51803),(7,t51804),(9,t51805)])
theorem t27242_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,2,0,8,0,3] [] [] t27242 = true := by
  dsimp only [t27242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51801_ok,t51802_ok,t51803_ok,t51804_ok,t51805_ok]
  decide +kernel
def t27241 : CertTree := (.dual 10000 [(909,p 0x175cb4a05a4e4c831478a41852082902),(909,p 0xb9294873182108),(455,p 0x5a94)] [])
theorem t27241_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,2,8,0,0,3] [] [] t27241 = true := by
  decide +kernel
def t27240 : CertTree := (.dual 16 [(1,p 0x175d3250710830841478a41852082902),(1,p 0x5d744841c2908),(4,p 0x5d344841c2108)] [])
theorem t27240_ok : checkTreeNode 12 85 9 [1,4,7,0,6,8,2,0,0,0,3] [] [] t27240 = true := by
  decide +kernel
def t27239 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t27239_ok : checkTreeNode 12 85 9 [1,4,7,8,6,0,2,0,0,0,3] [] [] t27239 = true := by
  decide +kernel
def t27238 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t27238_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,2,0,0,0,3] [8] [] t27238 = true := by
  decide +kernel
def t13643 : CertTree := (.branch false t27268 [(2,t27269),(3,t27270),(5,t27271),(7,t27272),(8,t27273)])
theorem t13643_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,2,0,0,7,3] [] [] t13643 = true := by
  dsimp only [t13643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27268_ok,t27269_ok,t27270_ok,t27271_ok,t27272_ok,t27273_ok]
  decide +kernel
def t13642 : CertTree := (.branch false t27262 [(2,t27263),(3,t27264),(5,t27265),(7,t27266),(9,t27267)])
theorem t13642_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,2,0,7,0,3] [] [] t13642 = true := by
  dsimp only [t13642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27262_ok,t27263_ok,t27264_ok,t27265_ok,t27266_ok,t27267_ok]
  decide +kernel
def t13641 : CertTree := (.branch false t27256 [(2,t27257),(3,t27258),(5,t27259),(8,t27260),(9,t27261)])
theorem t13641_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,2,7,0,0,3] [] [] t13641 = true := by
  dsimp only [t13641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27256_ok,t27257_ok,t27258_ok,t27259_ok,t27260_ok,t27261_ok]
  decide +kernel
def t13640 : CertTree := (.branch false t27250 [(2,t27251),(3,t27252),(7,t27253),(8,t27254),(9,t27255)])
theorem t13640_ok : checkTreeNode 12 85 8 [1,4,0,0,6,7,2,0,0,0,3] [] [] t13640 = true := by
  dsimp only [t13640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27250_ok,t27251_ok,t27252_ok,t27253_ok,t27254_ok,t27255_ok]
  decide +kernel
def t13639 : CertTree := (.branch false t27244 [(2,t27245),(5,t27246),(7,t27247),(8,t27248),(9,t27249)])
theorem t13639_ok : checkTreeNode 12 85 8 [1,4,0,7,6,0,2,0,0,0,3] [] [] t13639 = true := by
  dsimp only [t13639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27244_ok,t27245_ok,t27246_ok,t27247_ok,t27248_ok,t27249_ok]
  decide +kernel
def t13638 : CertTree := (.branch false t27238 [(3,t27239),(5,t27240),(7,t27241),(8,t27242),(9,t27243)])
theorem t13638_ok : checkTreeNode 12 85 8 [1,4,7,0,6,0,2,0,0,0,3] [] [] t13638 = true := by
  dsimp only [t13638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27238_ok,t27239_ok,t27240_ok,t27241_ok,t27242_ok,t27243_ok]
  decide +kernel
def t13637 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t13637_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,2,0,0,0,3] [7] [] t13637 = true := by
  decide +kernel
def t6155 : CertTree := (.branch false t13637 [(2,t13638),(3,t13639),(5,t13640),(7,t13641),(8,t13642),(9,t13643)])
theorem t6155_ok : checkTreeNode 12 85 7 [1,4,0,0,6,0,2,0,0,0,3] [] [] t6155 = true := by
  dsimp only [t6155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13637_ok,t13638_ok,t13639_ok,t13640_ok,t13641_ok,t13642_ok,t13643_ok]
  decide +kernel
end Pure12L85
