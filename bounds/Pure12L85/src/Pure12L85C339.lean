import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211243 : CertTree := (.conflictDup 2 6 7 11)
theorem t211243_ok : checkTreeNode 12 85 20 [1,5,15,8,4,10,3,19,7,9,2] [] [] t211243 = true := by
  decide +kernel
def t211242 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t211242_ok : checkTreeNode 12 85 20 [1,5,15,8,4,10,3,0,7,9,2] [19] [] t211242 = true := by
  decide +kernel
def t211183 : CertTree := (.branch false t211242 [(7,t211243)])
theorem t211183_ok : checkTreeNode 12 85 19 [1,5,15,8,4,10,3,0,7,9,2] [] [] t211183 = true := by
  dsimp only [t211183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211242_ok,t211243_ok]
  decide +kernel
def t211048 : CertTree := (.advance 8 11 t211183)
theorem t211048_ok : checkTreeNode 12 85 18 [1,5,15,8,4,10,3,0,7,9,2] [] [] t211048 = true := by
  dsimp only [t211048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211183_ok]
  decide +kernel
def t210661 : CertTree := (.conflictDup 3 6 8 10)
theorem t210661_ok : checkTreeNode 12 85 17 [1,5,0,8,4,11,3,10,16,7,2] [] [] t210661 = true := by
  decide +kernel
def t210660 : CertTree := (.conflictDup 2 4 5 8)
theorem t210660_ok : checkTreeNode 12 85 17 [1,5,16,8,4,11,3,10,0,7,2] [] [] t210660 = true := by
  decide +kernel
def t210659 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t210659_ok : checkTreeNode 12 85 17 [1,5,0,8,4,11,3,10,0,7,2] [16] [] t210659 = true := by
  decide +kernel
def t210658 : CertTree := (.advance 4 7 t211048)
theorem t210658_ok : checkTreeNode 12 85 17 [1,5,15,8,4,10,3,0,7,9,2] [] [] t210658 = true := by
  dsimp only [t210658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211048_ok]
  decide +kernel
def t209543 : CertTree := (.branch false t210659 [(2,t210660),(8,t210661)])
theorem t209543_ok : checkTreeNode 12 85 16 [1,5,0,8,4,11,3,10,0,7,2] [] [] t209543 = true := by
  dsimp only [t209543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210659_ok,t210660_ok,t210661_ok]
  decide +kernel
def t209542 : CertTree := (.conflictDup 6 8 8 10)
theorem t209542_ok : checkTreeNode 12 85 16 [1,5,0,8,4,10,3,15,11,7,2] [] [] t209542 = true := by
  decide +kernel
def t209541 : CertTree := (.conflictDup 1 3 8 11)
theorem t209541_ok : checkTreeNode 12 85 16 [1,5,15,8,4,10,3,0,11,7,2] [] [] t209541 = true := by
  decide +kernel
def t209540 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209540_ok : checkTreeNode 12 85 16 [1,5,0,8,4,10,3,0,11,7,2] [15] [] t209540 = true := by
  decide +kernel
def t209539 : CertTree := (.conflictDup 6 8 8 11)
theorem t209539_ok : checkTreeNode 12 85 16 [1,5,0,8,4,10,3,15,7,9,2] [] [] t209539 = true := by
  decide +kernel
def t209538 : CertTree := (.advance 8 10 t210658)
theorem t209538_ok : checkTreeNode 12 85 16 [1,5,15,8,4,10,3,0,7,9,2] [] [] t209538 = true := by
  dsimp only [t209538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210658_ok]
  decide +kernel
def t209537 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209537_ok : checkTreeNode 12 85 16 [1,5,0,8,4,10,3,0,7,9,2] [15] [] t209537 = true := by
  decide +kernel
def t209536 : CertTree := (.conflictDup 4 6 7 9)
theorem t209536_ok : checkTreeNode 12 85 16 [1,5,8,0,4,15,3,7,12,9,2] [] [] t209536 = true := by
  decide +kernel
def t209535 : CertTree := (.conflictDup 2 4 8 11)
theorem t209535_ok : checkTreeNode 12 85 16 [1,5,8,15,4,0,3,7,12,9,2] [] [] t209535 = true := by
  decide +kernel
def t209534 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t209534_ok : checkTreeNode 12 85 16 [1,5,8,0,4,0,3,7,12,9,2] [15] [] t209534 = true := by
  decide +kernel
def t209533 : CertTree := (.conflictDup 4 6 8 11)
theorem t209533_ok : checkTreeNode 12 85 16 [1,5,7,0,4,15,3,11,9,8,2] [] [] t209533 = true := by
  decide +kernel
def t209532 : CertTree := (.conflictDup 3 5 8 11)
theorem t209532_ok : checkTreeNode 12 85 16 [1,5,7,15,4,0,3,11,9,8,2] [] [] t209532 = true := by
  decide +kernel
def t209531 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t209531_ok : checkTreeNode 12 85 16 [1,5,7,0,4,0,3,11,9,8,2] [15] [] t209531 = true := by
  decide +kernel
def t205754 : CertTree := (.conflictDup 4 6 8 10)
theorem t205754_ok : checkTreeNode 12 85 15 [1,5,0,8,4,14,3,10,11,7,2] [] [] t205754 = true := by
  decide +kernel
def t205753 : CertTree := (.conflictDup 0 3 8 11)
theorem t205753_ok : checkTreeNode 12 85 15 [1,5,14,8,4,0,3,10,11,7,2] [] [] t205753 = true := by
  decide +kernel
def t205752 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205752_ok : checkTreeNode 12 85 15 [1,5,0,8,4,0,3,10,11,7,2] [14] [] t205752 = true := by
  decide +kernel
def t205751 : CertTree := (.advance 4 6 t209543)
theorem t205751_ok : checkTreeNode 12 85 15 [1,5,0,8,4,11,3,10,0,7,2] [] [] t205751 = true := by
  dsimp only [t205751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209543_ok]
  decide +kernel
def t205750 : CertTree := (.branch false t209540 [(2,t209541),(7,t209542)])
theorem t205750_ok : checkTreeNode 12 85 15 [1,5,0,8,4,10,3,0,11,7,2] [] [] t205750 = true := by
  dsimp only [t205750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209540_ok,t209541_ok,t209542_ok]
  decide +kernel
def t205749 : CertTree := (.branch false t209537 [(2,t209538),(7,t209539)])
theorem t205749_ok : checkTreeNode 12 85 15 [1,5,0,8,4,10,3,0,7,9,2] [] [] t205749 = true := by
  dsimp only [t205749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209537_ok,t209538_ok,t209539_ok]
  decide +kernel
def t205748 : CertTree := (.branch false t209534 [(3,t209535),(5,t209536)])
theorem t205748_ok : checkTreeNode 12 85 15 [1,5,8,0,4,0,3,7,12,9,2] [] [] t205748 = true := by
  dsimp only [t205748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209534_ok,t209535_ok,t209536_ok]
  decide +kernel
def t205747 : CertTree := (.branch false t209531 [(3,t209532),(5,t209533)])
theorem t205747_ok : checkTreeNode 12 85 15 [1,5,7,0,4,0,3,11,9,8,2] [] [] t205747 = true := by
  dsimp only [t205747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209531_ok,t209532_ok,t209533_ok]
  decide +kernel
def t195779 : CertTree := (.conflictDup 4 6 8 10)
theorem t195779_ok : checkTreeNode 12 85 14 [1,5,0,12,4,13,3,8,10,7,2] [] [] t195779 = true := by
  decide +kernel
def t195778 : CertTree := (.conflictDup 0 3 8 11)
theorem t195778_ok : checkTreeNode 12 85 14 [1,5,13,12,4,0,3,8,10,7,2] [] [] t195778 = true := by
  decide +kernel
def t195777 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t195777_ok : checkTreeNode 12 85 14 [1,5,0,12,4,0,3,8,10,7,2] [13] [] t195777 = true := by
  decide +kernel
def t195776 : CertTree := (.conflictDup 3 6 7 10)
theorem t195776_ok : checkTreeNode 12 85 14 [1,5,0,10,4,13,3,8,12,7,2] [] [] t195776 = true := by
  decide +kernel
def t195775 : CertTree := (.conflictDup 0 3 8 10)
theorem t195775_ok : checkTreeNode 12 85 14 [1,5,13,10,4,0,3,8,12,7,2] [] [] t195775 = true := by
  decide +kernel
def t195774 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t195774_ok : checkTreeNode 12 85 14 [1,5,0,10,4,0,3,8,12,7,2] [13] [] t195774 = true := by
  decide +kernel
def t195773 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t195773_ok : checkTreeNode 12 85 14 [1,5,0,10,4,12,3,8,13,7,2] [] [] t195773 = true := by
  decide +kernel
def t195772 : CertTree := (.conflictDup 2 4 5 8)
theorem t195772_ok : checkTreeNode 12 85 14 [1,5,13,10,4,12,3,8,0,7,2] [] [] t195772 = true := by
  decide +kernel
def t195771 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195771_ok : checkTreeNode 12 85 14 [1,5,0,10,4,12,3,8,0,7,2] [13] [] t195771 = true := by
  decide +kernel
def t195770 : CertTree := (.conflictDup 2 4 8 11)
theorem t195770_ok : checkTreeNode 12 85 14 [1,5,12,10,4,0,3,8,13,7,2] [] [] t195770 = true := by
  decide +kernel
def t195769 : CertTree := (.conflictDup 0 4 4 8)
theorem t195769_ok : checkTreeNode 12 85 14 [1,5,12,10,4,13,3,8,0,7,2] [] [] t195769 = true := by
  decide +kernel
def t195768 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195768_ok : checkTreeNode 12 85 14 [1,5,12,10,4,0,3,8,0,7,2] [13] [] t195768 = true := by
  decide +kernel
def t195767 : CertTree := (.conflictDup 4 7 7 9)
theorem t195767_ok : checkTreeNode 12 85 14 [1,5,10,0,4,13,3,8,12,7,2] [] [] t195767 = true := by
  decide +kernel
def t195766 : CertTree := (.conflictDup 0 4 7 11)
theorem t195766_ok : checkTreeNode 12 85 14 [1,5,10,13,4,0,3,8,12,7,2] [] [] t195766 = true := by
  decide +kernel
def t195765 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t195765_ok : checkTreeNode 12 85 14 [1,5,10,0,4,0,3,8,12,7,2] [13] [] t195765 = true := by
  decide +kernel
def t195764 : CertTree := (.conflictDup 4 6 8 10)
theorem t195764_ok : checkTreeNode 12 85 14 [1,5,0,8,4,13,3,11,10,7,2] [] [] t195764 = true := by
  decide +kernel
def t195763 : CertTree := (.conflictDup 0 3 8 11)
theorem t195763_ok : checkTreeNode 12 85 14 [1,5,13,8,4,0,3,11,10,7,2] [] [] t195763 = true := by
  decide +kernel
def t195762 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t195762_ok : checkTreeNode 12 85 14 [1,5,0,8,4,0,3,11,10,7,2] [13] [] t195762 = true := by
  decide +kernel
def t195761 : CertTree := (.conflictDup 3 6 7 9)
theorem t195761_ok : checkTreeNode 12 85 14 [1,5,0,8,4,11,3,13,10,7,2] [] [] t195761 = true := by
  decide +kernel
def t195760 : CertTree := (.conflictDup 0 3 8 11)
theorem t195760_ok : checkTreeNode 12 85 14 [1,5,13,8,4,11,3,0,10,7,2] [] [] t195760 = true := by
  decide +kernel
def t195759 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t195759_ok : checkTreeNode 12 85 14 [1,5,0,8,4,11,3,0,10,7,2] [13] [] t195759 = true := by
  decide +kernel
def t195758 : CertTree := (.branch false t205752 [(2,t205753),(5,t205754)])
theorem t195758_ok : checkTreeNode 12 85 14 [1,5,0,8,4,0,3,10,11,7,2] [] [] t195758 = true := by
  dsimp only [t195758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205752_ok,t205753_ok,t205754_ok]
  decide +kernel
def t195757 : CertTree := (.advance 5 7 t205751)
theorem t195757_ok : checkTreeNode 12 85 14 [1,5,0,8,4,11,3,10,0,7,2] [] [] t195757 = true := by
  dsimp only [t195757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205751_ok]
  decide +kernel
def t195756 : CertTree := (.advance 4 6 t205750)
theorem t195756_ok : checkTreeNode 12 85 14 [1,5,0,8,4,10,3,0,11,7,2] [] [] t195756 = true := by
  dsimp only [t195756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205750_ok]
  decide +kernel
def t195755 : CertTree := (.advance 4 6 t205749)
theorem t195755_ok : checkTreeNode 12 85 14 [1,5,0,8,4,10,3,0,7,9,2] [] [] t195755 = true := by
  dsimp only [t195755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205749_ok]
  decide +kernel
def t195754 : CertTree := (.advance 0 3 t205748)
theorem t195754_ok : checkTreeNode 12 85 14 [1,5,8,0,4,0,3,7,12,9,2] [] [] t195754 = true := by
  dsimp only [t195754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205748_ok]
  decide +kernel
def t195753 : CertTree := (.conflictDup 4 6 8 10)
theorem t195753_ok : checkTreeNode 12 85 14 [1,5,0,7,4,13,3,12,9,8,2] [] [] t195753 = true := by
  decide +kernel
def t195752 : CertTree := (.conflictDup 0 3 8 11)
theorem t195752_ok : checkTreeNode 12 85 14 [1,5,13,7,4,0,3,12,9,8,2] [] [] t195752 = true := by
  decide +kernel
def t195751 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t195751_ok : checkTreeNode 12 85 14 [1,5,0,7,4,0,3,12,9,8,2] [13] [] t195751 = true := by
  decide +kernel
def t195750 : CertTree := (.advance 6 8 t205747)
theorem t195750_ok : checkTreeNode 12 85 14 [1,5,7,0,4,0,3,11,9,8,2] [] [] t195750 = true := by
  dsimp only [t195750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205747_ok]
  decide +kernel
def t175206 : CertTree := (.conflictDup 4 7 8 11)
theorem t175206_ok : checkTreeNode 12 85 13 [1,5,0,0,4,12,3,8,10,7,2] [] [] t175206 = true := by
  decide +kernel
def t175205 : CertTree := (.branch false t195777 [(2,t195778),(5,t195779)])
theorem t175205_ok : checkTreeNode 12 85 13 [1,5,0,12,4,0,3,8,10,7,2] [] [] t175205 = true := by
  dsimp only [t175205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195777_ok,t195778_ok,t195779_ok]
  decide +kernel
def t175204 : CertTree := (.conflictDup 1 3 8 10)
theorem t175204_ok : checkTreeNode 12 85 13 [1,5,12,0,4,0,3,8,10,7,2] [] [] t175204 = true := by
  decide +kernel
def t175203 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t175203_ok : checkTreeNode 12 85 13 [1,5,0,0,4,0,3,8,10,7,2] [12] [] t175203 = true := by
  decide +kernel
def t175202 : CertTree := (.conflictDup 5 8 8 11)
theorem t175202_ok : checkTreeNode 12 85 13 [1,5,0,0,4,10,3,8,12,7,2] [] [] t175202 = true := by
  decide +kernel
def t175201 : CertTree := (.dual 1 [(1,p 0x94a418c6)] [])
theorem t175201_ok : checkTreeNode 12 85 13 [1,5,0,12,4,10,3,8,0,7,2] [] [] t175201 = true := by
  decide +kernel
def t175200 : CertTree := (.conflictDup 1 3 4 7)
theorem t175200_ok : checkTreeNode 12 85 13 [1,5,12,0,4,10,3,8,0,7,2] [] [] t175200 = true := by
  decide +kernel
def t175199 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t175199_ok : checkTreeNode 12 85 13 [1,5,0,0,4,10,3,8,0,7,2] [12] [] t175199 = true := by
  decide +kernel
def t175198 : CertTree := (.branch false t195774 [(2,t195775),(5,t195776)])
theorem t175198_ok : checkTreeNode 12 85 13 [1,5,0,10,4,0,3,8,12,7,2] [] [] t175198 = true := by
  dsimp only [t175198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195774_ok,t195775_ok,t195776_ok]
  decide +kernel
def t175197 : CertTree := (.branch false t195771 [(2,t195772),(8,t195773)])
theorem t175197_ok : checkTreeNode 12 85 13 [1,5,0,10,4,12,3,8,0,7,2] [] [] t175197 = true := by
  dsimp only [t175197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195771_ok,t195772_ok,t195773_ok]
  decide +kernel
def t175196 : CertTree := (.branch false t195768 [(5,t195769),(8,t195770)])
theorem t175196_ok : checkTreeNode 12 85 13 [1,5,12,10,4,0,3,8,0,7,2] [] [] t175196 = true := by
  dsimp only [t175196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195768_ok,t195769_ok,t195770_ok]
  decide +kernel
def t175195 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t175195_ok : checkTreeNode 12 85 13 [1,5,0,10,4,0,3,8,0,7,2] [12] [] t175195 = true := by
  decide +kernel
def t175194 : CertTree := (.branch false t195765 [(3,t195766),(5,t195767)])
theorem t175194_ok : checkTreeNode 12 85 13 [1,5,10,0,4,0,3,8,12,7,2] [] [] t175194 = true := by
  dsimp only [t175194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195765_ok,t195766_ok,t195767_ok]
  decide +kernel
def t175193 : CertTree := (.conflictDup 1 3 5 7)
theorem t175193_ok : checkTreeNode 12 85 13 [1,5,10,0,4,12,3,8,0,7,2] [] [] t175193 = true := by
  decide +kernel
def t175192 : CertTree := (.conflictDup 0 3 3 5)
theorem t175192_ok : checkTreeNode 12 85 13 [1,5,10,12,4,0,3,8,0,7,2] [] [] t175192 = true := by
  decide +kernel
def t175191 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175191_ok : checkTreeNode 12 85 13 [1,5,10,0,4,0,3,8,0,7,2] [12] [] t175191 = true := by
  decide +kernel
def t175190 : CertTree := (.branch false t195762 [(2,t195763),(5,t195764)])
theorem t175190_ok : checkTreeNode 12 85 13 [1,5,0,8,4,0,3,11,10,7,2] [] [] t175190 = true := by
  dsimp only [t175190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195762_ok,t195763_ok,t195764_ok]
  decide +kernel
def t175189 : CertTree := (.branch false t195759 [(2,t195760),(7,t195761)])
theorem t175189_ok : checkTreeNode 12 85 13 [1,5,0,8,4,11,3,0,10,7,2] [] [] t175189 = true := by
  dsimp only [t175189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195759_ok,t195760_ok,t195761_ok]
  decide +kernel
def t175188 : CertTree := (.advance 6 8 t195758)
theorem t175188_ok : checkTreeNode 12 85 13 [1,5,0,8,4,0,3,10,11,7,2] [] [] t175188 = true := by
  dsimp only [t175188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195758_ok]
  decide +kernel
def t175187 : CertTree := (.advance 6 8 t195757)
theorem t175187_ok : checkTreeNode 12 85 13 [1,5,0,8,4,11,3,10,0,7,2] [] [] t175187 = true := by
  dsimp only [t175187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195757_ok]
  decide +kernel
def t175186 : CertTree := (.advance 5 7 t195756)
theorem t175186_ok : checkTreeNode 12 85 13 [1,5,0,8,4,10,3,0,11,7,2] [] [] t175186 = true := by
  dsimp only [t175186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195756_ok]
  decide +kernel
def t175185 : CertTree := (.advance 5 7 t195755)
theorem t175185_ok : checkTreeNode 12 85 13 [1,5,0,8,4,10,3,0,7,9,2] [] [] t175185 = true := by
  dsimp only [t175185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195755_ok]
  decide +kernel
def t175184 : CertTree := (.advance 1 3 t195754)
theorem t175184_ok : checkTreeNode 12 85 13 [1,5,8,0,4,0,3,7,12,9,2] [] [] t175184 = true := by
  dsimp only [t175184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195754_ok]
  decide +kernel
def t175183 : CertTree := (.dual 2 [(1,p 0x94a42908),(1,p 0x4a52)] [])
theorem t175183_ok : checkTreeNode 12 85 13 [1,5,8,0,4,12,3,7,0,9,2] [] [] t175183 = true := by
  decide +kernel
def t175182 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x5cb4a04a4e4483143988)] [])
theorem t175182_ok : checkTreeNode 12 85 13 [1,5,8,12,4,0,3,7,0,9,2] [] [] t175182 = true := by
  decide +kernel
def t175181 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175181_ok : checkTreeNode 12 85 13 [1,5,8,0,4,0,3,7,0,9,2] [12] [] t175181 = true := by
  decide +kernel
def t175180 : CertTree := (.branch false t195751 [(2,t195752),(5,t195753)])
theorem t175180_ok : checkTreeNode 12 85 13 [1,5,0,7,4,0,3,12,9,8,2] [] [] t175180 = true := by
  dsimp only [t175180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195751_ok,t195752_ok,t195753_ok]
  decide +kernel
def t175179 : CertTree := (.conflictDup 4 7 8 11)
theorem t175179_ok : checkTreeNode 12 85 13 [1,5,0,7,4,12,3,0,9,8,2] [] [] t175179 = true := by
  decide +kernel
def t175178 : CertTree := (.conflictDup 2 4 8 11)
theorem t175178_ok : checkTreeNode 12 85 13 [1,5,12,7,4,0,3,0,9,8,2] [] [] t175178 = true := by
  decide +kernel
def t175177 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t175177_ok : checkTreeNode 12 85 13 [1,5,0,7,4,0,3,0,9,8,2] [12] [] t175177 = true := by
  decide +kernel
def t175176 : CertTree := (.advance 0 3 t195750)
theorem t175176_ok : checkTreeNode 12 85 13 [1,5,7,0,4,0,3,11,9,8,2] [] [] t175176 = true := by
  dsimp only [t175176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195750_ok]
  decide +kernel
def t141518 : CertTree := (.conflictDup 4 6 8 10)
theorem t141518_ok : checkTreeNode 12 85 12 [1,5,0,0,4,11,3,10,8,7,2] [] [] t141518 = true := by
  decide +kernel
def t141517 : CertTree := (.conflictDup 3 5 8 10)
theorem t141517_ok : checkTreeNode 12 85 12 [1,5,0,11,4,0,3,10,8,7,2] [] [] t141517 = true := by
  decide +kernel
def t141516 : CertTree := (.conflictDup 0 3 8 11)
theorem t141516_ok : checkTreeNode 12 85 12 [1,5,11,0,4,0,3,10,8,7,2] [] [] t141516 = true := by
  decide +kernel
def t141515 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t141515_ok : checkTreeNode 12 85 12 [1,5,0,0,4,0,3,10,8,7,2] [11] [] t141515 = true := by
  decide +kernel
def t141514 : CertTree := (.conflictDup 3 5 6 8)
theorem t141514_ok : checkTreeNode 12 85 12 [1,5,0,10,4,0,3,11,8,7,2] [] [] t141514 = true := by
  decide +kernel
def t141513 : CertTree := (.conflictDup 4 6 8 10)
theorem t141513_ok : checkTreeNode 12 85 12 [1,5,0,10,4,11,3,0,8,7,2] [] [] t141513 = true := by
  decide +kernel
def t141512 : CertTree := (.conflictDup 0 3 8 11)
theorem t141512_ok : checkTreeNode 12 85 12 [1,5,11,10,4,0,3,0,8,7,2] [] [] t141512 = true := by
  decide +kernel
def t141511 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141511_ok : checkTreeNode 12 85 12 [1,5,0,10,4,0,3,0,8,7,2] [11] [] t141511 = true := by
  decide +kernel
def t141510 : CertTree := (.branch false t175203 [(2,t175204),(3,t175205),(5,t175206)])
theorem t141510_ok : checkTreeNode 12 85 12 [1,5,0,0,4,0,3,8,10,7,2] [] [] t141510 = true := by
  dsimp only [t141510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175203_ok,t175204_ok,t175205_ok,t175206_ok]
  decide +kernel
def t141509 : CertTree := (.branch false t175199 [(2,t175200),(3,t175201),(8,t175202)])
theorem t141509_ok : checkTreeNode 12 85 12 [1,5,0,0,4,10,3,8,0,7,2] [] [] t141509 = true := by
  dsimp only [t141509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175199_ok,t175200_ok,t175201_ok,t175202_ok]
  decide +kernel
def t141508 : CertTree := (.branch false t175195 [(2,t175196),(5,t175197),(8,t175198)])
theorem t141508_ok : checkTreeNode 12 85 12 [1,5,0,10,4,0,3,8,0,7,2] [] [] t141508 = true := by
  dsimp only [t141508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175195_ok,t175196_ok,t175197_ok,t175198_ok]
  decide +kernel
def t141507 : CertTree := (.branch false t175191 [(3,t175192),(5,t175193),(8,t175194)])
theorem t141507_ok : checkTreeNode 12 85 12 [1,5,10,0,4,0,3,8,0,7,2] [] [] t141507 = true := by
  dsimp only [t141507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175191_ok,t175192_ok,t175193_ok,t175194_ok]
  decide +kernel
def t141506 : CertTree := (.advance 3 5 t175190)
theorem t141506_ok : checkTreeNode 12 85 12 [1,5,0,8,4,0,3,11,10,7,2] [] [] t141506 = true := by
  dsimp only [t141506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175190_ok]
  decide +kernel
def t141505 : CertTree := (.advance 3 5 t175189)
theorem t141505_ok : checkTreeNode 12 85 12 [1,5,0,8,4,11,3,0,10,7,2] [] [] t141505 = true := by
  dsimp only [t141505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175189_ok]
  decide +kernel
def t141504 : CertTree := (.conflictDup 2 4 8 11)
theorem t141504_ok : checkTreeNode 12 85 12 [1,5,11,8,4,0,3,0,10,7,2] [] [] t141504 = true := by
  decide +kernel
def t141503 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141503_ok : checkTreeNode 12 85 12 [1,5,0,8,4,0,3,0,10,7,2] [11] [] t141503 = true := by
  decide +kernel
def t141502 : CertTree := (.advance 3 5 t175188)
theorem t141502_ok : checkTreeNode 12 85 12 [1,5,0,8,4,0,3,10,11,7,2] [] [] t141502 = true := by
  dsimp only [t141502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175188_ok]
  decide +kernel
def t141501 : CertTree := (.advance 3 5 t175187)
theorem t141501_ok : checkTreeNode 12 85 12 [1,5,0,8,4,11,3,10,0,7,2] [] [] t141501 = true := by
  dsimp only [t141501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175187_ok]
  decide +kernel
def t141500 : CertTree := (.dual 10000 [(833,p 0x5cb4a05a4e4483143988),(417,p 0x5ca4a04a4e4483143988)] [])
theorem t141500_ok : checkTreeNode 12 85 12 [1,5,11,8,4,0,3,10,0,7,2] [] [] t141500 = true := by
  decide +kernel
def t141499 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t141499_ok : checkTreeNode 12 85 12 [1,5,0,8,4,0,3,10,0,7,2] [11] [] t141499 = true := by
  decide +kernel
def t141498 : CertTree := (.advance 3 5 t175186)
theorem t141498_ok : checkTreeNode 12 85 12 [1,5,0,8,4,10,3,0,11,7,2] [] [] t141498 = true := by
  dsimp only [t141498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175186_ok]
  decide +kernel
def t141497 : CertTree := (.conflictDup 4 6 6 8)
theorem t141497_ok : checkTreeNode 12 85 12 [1,5,0,8,4,10,3,11,0,7,2] [] [] t141497 = true := by
  decide +kernel
def t141496 : CertTree := (.conflictDup 0 3 4 7)
theorem t141496_ok : checkTreeNode 12 85 12 [1,5,11,8,4,10,3,0,0,7,2] [] [] t141496 = true := by
  decide +kernel
def t141495 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t141495_ok : checkTreeNode 12 85 12 [1,5,0,8,4,10,3,0,0,7,2] [11] [] t141495 = true := by
  decide +kernel
def t141494 : CertTree := (.conflictDup 2 4 8 10)
theorem t141494_ok : checkTreeNode 12 85 12 [1,5,10,8,4,0,3,0,11,7,2] [] [] t141494 = true := by
  decide +kernel
def t141493 : CertTree := (.dual 10000 [(833,p 0x5cb4a05a4e4483143988),(417,p 0x5ca4a04a4e4483143988)] [])
theorem t141493_ok : checkTreeNode 12 85 12 [1,5,10,8,4,0,3,11,0,7,2] [] [] t141493 = true := by
  decide +kernel
def t141492 : CertTree := (.conflictDup 2 4 4 7)
theorem t141492_ok : checkTreeNode 12 85 12 [1,5,10,8,4,11,3,0,0,7,2] [] [] t141492 = true := by
  decide +kernel
def t141491 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t141491_ok : checkTreeNode 12 85 12 [1,5,10,8,4,0,3,0,0,7,2] [11] [] t141491 = true := by
  decide +kernel
def t141490 : CertTree := (.conflictDup 0 3 6 8)
theorem t141490_ok : checkTreeNode 12 85 12 [1,5,8,0,4,0,3,11,10,7,2] [] [] t141490 = true := by
  decide +kernel
def t141489 : CertTree := (.conflictDup 0 3 5 7)
theorem t141489_ok : checkTreeNode 12 85 12 [1,5,8,0,4,11,3,0,10,7,2] [] [] t141489 = true := by
  decide +kernel
def t141488 : CertTree := (.conflictDup 2 4 8 11)
theorem t141488_ok : checkTreeNode 12 85 12 [1,5,8,11,4,0,3,0,10,7,2] [] [] t141488 = true := by
  decide +kernel
def t141487 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t141487_ok : checkTreeNode 12 85 12 [1,5,8,0,4,0,3,0,10,7,2] [11] [] t141487 = true := by
  decide +kernel
def t141486 : CertTree := (.conflictDup 4 6 8 10)
theorem t141486_ok : checkTreeNode 12 85 12 [1,5,0,0,4,11,3,9,7,8,2] [] [] t141486 = true := by
  decide +kernel
def t141485 : CertTree := (.conflictDup 3 5 8 10)
theorem t141485_ok : checkTreeNode 12 85 12 [1,5,0,11,4,0,3,9,7,8,2] [] [] t141485 = true := by
  decide +kernel
def t141484 : CertTree := (.conflictDup 0 3 8 11)
theorem t141484_ok : checkTreeNode 12 85 12 [1,5,11,0,4,0,3,9,7,8,2] [] [] t141484 = true := by
  decide +kernel
def t141483 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t141483_ok : checkTreeNode 12 85 12 [1,5,0,0,4,0,3,9,7,8,2] [11] [] t141483 = true := by
  decide +kernel
def t141482 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t141482_ok : checkTreeNode 12 85 12 [1,5,0,9,4,0,3,11,7,8,2] [] [] t141482 = true := by
  decide +kernel
def t141481 : CertTree := (.conflictDup 4 6 8 10)
theorem t141481_ok : checkTreeNode 12 85 12 [1,5,0,9,4,11,3,0,7,8,2] [] [] t141481 = true := by
  decide +kernel
def t141480 : CertTree := (.conflictDup 0 3 8 11)
theorem t141480_ok : checkTreeNode 12 85 12 [1,5,11,9,4,0,3,0,7,8,2] [] [] t141480 = true := by
  decide +kernel
def t141479 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141479_ok : checkTreeNode 12 85 12 [1,5,0,9,4,0,3,0,7,8,2] [11] [] t141479 = true := by
  decide +kernel
def t141478 : CertTree := (.advance 3 5 t175185)
theorem t141478_ok : checkTreeNode 12 85 12 [1,5,0,8,4,10,3,0,7,9,2] [] [] t141478 = true := by
  dsimp only [t141478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175185_ok]
  decide +kernel
def t141477 : CertTree := (.branch false t175181 [(3,t175182),(5,t175183),(8,t175184)])
theorem t141477_ok : checkTreeNode 12 85 12 [1,5,8,0,4,0,3,7,0,9,2] [] [] t141477 = true := by
  dsimp only [t141477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175181_ok,t175182_ok,t175183_ok,t175184_ok]
  decide +kernel
def t141476 : CertTree := (.branch false t175177 [(2,t175178),(5,t175179),(7,t175180)])
theorem t141476_ok : checkTreeNode 12 85 12 [1,5,0,7,4,0,3,0,9,8,2] [] [] t141476 = true := by
  dsimp only [t141476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175177_ok,t175178_ok,t175179_ok,t175180_ok]
  decide +kernel
def t141475 : CertTree := (.advance 1 3 t175176)
theorem t141475_ok : checkTreeNode 12 85 12 [1,5,7,0,4,0,3,11,9,8,2] [] [] t141475 = true := by
  dsimp only [t141475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175176_ok]
  decide +kernel
def t141474 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t141474_ok : checkTreeNode 12 85 12 [1,5,7,0,4,11,3,0,9,8,2] [] [] t141474 = true := by
  decide +kernel
def t141473 : CertTree := (.dual 10 [(1,p 0x1325071e398a),(2,p 0x1321071e318a)] [])
theorem t141473_ok : checkTreeNode 12 85 12 [1,5,7,11,4,0,3,0,9,8,2] [] [] t141473 = true := by
  decide +kernel
def t141472 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t141472_ok : checkTreeNode 12 85 12 [1,5,7,0,4,0,3,0,9,8,2] [11] [] t141472 = true := by
  decide +kernel
def t102544 : CertTree := (.branch false t141515 [(2,t141516),(3,t141517),(5,t141518)])
theorem t102544_ok : checkTreeNode 12 85 11 [1,5,0,0,4,0,3,10,8,7,2] [] [] t102544 = true := by
  dsimp only [t102544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141515_ok,t141516_ok,t141517_ok,t141518_ok]
  decide +kernel
def t102543 : CertTree := (.conflictDup 4 7 8 11)
theorem t102543_ok : checkTreeNode 12 85 11 [1,5,0,0,4,10,3,0,8,7,2] [] [] t102543 = true := by
  decide +kernel
def t102542 : CertTree := (.branch false t141511 [(2,t141512),(5,t141513),(7,t141514)])
theorem t102542_ok : checkTreeNode 12 85 11 [1,5,0,10,4,0,3,0,8,7,2] [] [] t102542 = true := by
  dsimp only [t102542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141511_ok,t141512_ok,t141513_ok,t141514_ok]
  decide +kernel
def t102541 : CertTree := (.conflictDup 1 3 8 10)
theorem t102541_ok : checkTreeNode 12 85 11 [1,5,10,0,4,0,3,0,8,7,2] [] [] t102541 = true := by
  decide +kernel
def t102540 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t102540_ok : checkTreeNode 12 85 11 [1,5,0,0,4,0,3,0,8,7,2] [10] [] t102540 = true := by
  decide +kernel
def t102539 : CertTree := (.advance 6 8 t141510)
theorem t102539_ok : checkTreeNode 12 85 11 [1,5,0,0,4,0,3,8,10,7,2] [] [] t102539 = true := by
  dsimp only [t102539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141510_ok]
  decide +kernel
def t102538 : CertTree := (.advance 6 8 t141509)
theorem t102538_ok : checkTreeNode 12 85 11 [1,5,0,0,4,10,3,8,0,7,2] [] [] t102538 = true := by
  dsimp only [t102538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141509_ok]
  decide +kernel
def t102537 : CertTree := (.advance 6 8 t141508)
theorem t102537_ok : checkTreeNode 12 85 11 [1,5,0,10,4,0,3,8,0,7,2] [] [] t102537 = true := by
  dsimp only [t102537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141508_ok]
  decide +kernel
def t102536 : CertTree := (.advance 6 8 t141507)
theorem t102536_ok : checkTreeNode 12 85 11 [1,5,10,0,4,0,3,8,0,7,2] [] [] t102536 = true := by
  dsimp only [t102536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141507_ok]
  decide +kernel
def t102535 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t102535_ok : checkTreeNode 12 85 11 [1,5,0,0,4,0,3,8,0,7,2] [10] [] t102535 = true := by
  decide +kernel
def t102534 : CertTree := (.branch false t141503 [(2,t141504),(5,t141505),(7,t141506)])
theorem t102534_ok : checkTreeNode 12 85 11 [1,5,0,8,4,0,3,0,10,7,2] [] [] t102534 = true := by
  dsimp only [t102534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141503_ok,t141504_ok,t141505_ok,t141506_ok]
  decide +kernel
def t102533 : CertTree := (.branch false t141499 [(2,t141500),(5,t141501),(8,t141502)])
theorem t102533_ok : checkTreeNode 12 85 11 [1,5,0,8,4,0,3,10,0,7,2] [] [] t102533 = true := by
  dsimp only [t102533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141499_ok,t141500_ok,t141501_ok,t141502_ok]
  decide +kernel
def t102532 : CertTree := (.branch false t141495 [(2,t141496),(7,t141497),(8,t141498)])
theorem t102532_ok : checkTreeNode 12 85 11 [1,5,0,8,4,10,3,0,0,7,2] [] [] t102532 = true := by
  dsimp only [t102532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141495_ok,t141496_ok,t141497_ok,t141498_ok]
  decide +kernel
def t102531 : CertTree := (.branch false t141491 [(5,t141492),(7,t141493),(8,t141494)])
theorem t102531_ok : checkTreeNode 12 85 11 [1,5,10,8,4,0,3,0,0,7,2] [] [] t102531 = true := by
  dsimp only [t102531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141491_ok,t141492_ok,t141493_ok,t141494_ok]
  decide +kernel
def t102530 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t102530_ok : checkTreeNode 12 85 11 [1,5,0,8,4,0,3,0,0,7,2] [10] [] t102530 = true := by
  decide +kernel
def t102529 : CertTree := (.branch false t141487 [(3,t141488),(5,t141489),(7,t141490)])
theorem t102529_ok : checkTreeNode 12 85 11 [1,5,8,0,4,0,3,0,10,7,2] [] [] t102529 = true := by
  dsimp only [t102529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141487_ok,t141488_ok,t141489_ok,t141490_ok]
  decide +kernel
def t102528 : CertTree := (.conflictDup 1 3 6 8)
theorem t102528_ok : checkTreeNode 12 85 11 [1,5,8,0,4,0,3,10,0,7,2] [] [] t102528 = true := by
  decide +kernel
def t102527 : CertTree := (.conflictDup 1 3 5 7)
theorem t102527_ok : checkTreeNode 12 85 11 [1,5,8,0,4,10,3,0,0,7,2] [] [] t102527 = true := by
  decide +kernel
def t102526 : CertTree := (.conflictDup 0 3 3 5)
theorem t102526_ok : checkTreeNode 12 85 11 [1,5,8,10,4,0,3,0,0,7,2] [] [] t102526 = true := by
  decide +kernel
def t102525 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t102525_ok : checkTreeNode 12 85 11 [1,5,8,0,4,0,3,0,0,7,2] [10] [] t102525 = true := by
  decide +kernel
def t102524 : CertTree := (.branch false t141483 [(2,t141484),(3,t141485),(5,t141486)])
theorem t102524_ok : checkTreeNode 12 85 11 [1,5,0,0,4,0,3,9,7,8,2] [] [] t102524 = true := by
  dsimp only [t102524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141483_ok,t141484_ok,t141485_ok,t141486_ok]
  decide +kernel
def t102523 : CertTree := (.branch false t141479 [(2,t141480),(5,t141481),(7,t141482)])
theorem t102523_ok : checkTreeNode 12 85 11 [1,5,0,9,4,0,3,0,7,8,2] [] [] t102523 = true := by
  dsimp only [t102523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141479_ok,t141480_ok,t141481_ok,t141482_ok]
  decide +kernel
def t102522 : CertTree := (.dual 9999 [(370,p 0x4c931441882c518828c2),(741,p 0x44831439882c518828c2)] [])
theorem t102522_ok : checkTreeNode 12 85 11 [1,5,0,8,4,0,3,10,7,9,2] [] [] t102522 = true := by
  decide +kernel
def t102521 : CertTree := (.advance 9 11 t141478)
theorem t102521_ok : checkTreeNode 12 85 11 [1,5,0,8,4,10,3,0,7,9,2] [] [] t102521 = true := by
  dsimp only [t102521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141478_ok]
  decide +kernel
def t102520 : CertTree := (.conflictDup 2 4 8 11)
theorem t102520_ok : checkTreeNode 12 85 11 [1,5,10,8,4,0,3,0,7,9,2] [] [] t102520 = true := by
  decide +kernel
def t102519 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t102519_ok : checkTreeNode 12 85 11 [1,5,0,8,4,0,3,0,7,9,2] [10] [] t102519 = true := by
  decide +kernel
def t102518 : CertTree := (.conflictDup 1 3 6 8)
theorem t102518_ok : checkTreeNode 12 85 11 [1,5,8,0,4,0,3,10,7,9,2] [] [] t102518 = true := by
  decide +kernel
def t102517 : CertTree := (.conflictDup 1 3 5 7)
theorem t102517_ok : checkTreeNode 12 85 11 [1,5,8,0,4,10,3,0,7,9,2] [] [] t102517 = true := by
  decide +kernel
def t102516 : CertTree := (.conflictDup 2 4 8 11)
theorem t102516_ok : checkTreeNode 12 85 11 [1,5,8,10,4,0,3,0,7,9,2] [] [] t102516 = true := by
  decide +kernel
def t102515 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t102515_ok : checkTreeNode 12 85 11 [1,5,8,0,4,0,3,0,7,9,2] [10] [] t102515 = true := by
  decide +kernel
def t102514 : CertTree := (.advance 9 11 t141477)
theorem t102514_ok : checkTreeNode 12 85 11 [1,5,8,0,4,0,3,7,0,9,2] [] [] t102514 = true := by
  dsimp only [t102514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141477_ok]
  decide +kernel
def t102513 : CertTree := (.advance 3 5 t141476)
theorem t102513_ok : checkTreeNode 12 85 11 [1,5,0,7,4,0,3,0,9,8,2] [] [] t102513 = true := by
  dsimp only [t102513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141476_ok]
  decide +kernel
def t102512 : CertTree := (.branch false t141472 [(3,t141473),(5,t141474),(7,t141475)])
theorem t102512_ok : checkTreeNode 12 85 11 [1,5,7,0,4,0,3,0,9,8,2] [] [] t102512 = true := by
  dsimp only [t102512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141472_ok,t141473_ok,t141474_ok,t141475_ok]
  decide +kernel
def t102511 : CertTree := (.conflictDup 0 3 6 8)
theorem t102511_ok : checkTreeNode 12 85 11 [1,5,7,0,4,0,3,10,8,9,2] [] [] t102511 = true := by
  decide +kernel
def t102510 : CertTree := (.conflictDup 4 7 8 10)
theorem t102510_ok : checkTreeNode 12 85 11 [1,5,7,0,4,10,3,0,8,9,2] [] [] t102510 = true := by
  decide +kernel
def t102509 : CertTree := (.conflictDup 2 4 8 10)
theorem t102509_ok : checkTreeNode 12 85 11 [1,5,7,10,4,0,3,0,8,9,2] [] [] t102509 = true := by
  decide +kernel
def t102508 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t102508_ok : checkTreeNode 12 85 11 [1,5,7,0,4,0,3,0,8,9,2] [10] [] t102508 = true := by
  decide +kernel
def t102507 : CertTree := (.conflictDup 1 3 9 11)
theorem t102507_ok : checkTreeNode 12 85 11 [1,5,7,0,4,0,3,8,9,10,2] [] [] t102507 = true := by
  decide +kernel
def t102506 : CertTree := (.conflictDup 4 7 7 9)
theorem t102506_ok : checkTreeNode 12 85 11 [1,5,7,0,4,10,3,8,9,0,2] [] [] t102506 = true := by
  decide +kernel
def t102505 : CertTree := (.conflictDup 2 4 7 9)
theorem t102505_ok : checkTreeNode 12 85 11 [1,5,7,10,4,0,3,8,9,0,2] [] [] t102505 = true := by
  decide +kernel
def t102504 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t102504_ok : checkTreeNode 12 85 11 [1,5,7,0,4,0,3,8,9,0,2] [10] [] t102504 = true := by
  decide +kernel
def t64529 : CertTree := (.branch false t102540 [(2,t102541),(3,t102542),(5,t102543),(7,t102544)])
theorem t64529_ok : checkTreeNode 12 85 10 [1,5,0,0,4,0,3,0,8,7,2] [] [] t64529 = true := by
  dsimp only [t64529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102540_ok,t102541_ok,t102542_ok,t102543_ok,t102544_ok]
  decide +kernel
def t64528 : CertTree := (.branch false t102535 [(2,t102536),(3,t102537),(5,t102538),(8,t102539)])
theorem t64528_ok : checkTreeNode 12 85 10 [1,5,0,0,4,0,3,8,0,7,2] [] [] t64528 = true := by
  dsimp only [t64528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102535_ok,t102536_ok,t102537_ok,t102538_ok,t102539_ok]
  decide +kernel
def t64527 : CertTree := (.branch false t102530 [(2,t102531),(5,t102532),(7,t102533),(8,t102534)])
theorem t64527_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,3,0,0,7,2] [] [] t64527 = true := by
  dsimp only [t64527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102530_ok,t102531_ok,t102532_ok,t102533_ok,t102534_ok]
  decide +kernel
def t64526 : CertTree := (.branch false t102525 [(3,t102526),(5,t102527),(7,t102528),(8,t102529)])
theorem t64526_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,3,0,0,7,2] [] [] t64526 = true := by
  dsimp only [t64526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102525_ok,t102526_ok,t102527_ok,t102528_ok,t102529_ok]
  decide +kernel
def t64525 : CertTree := (.advance 9 11 t102524)
theorem t64525_ok : checkTreeNode 12 85 10 [1,5,0,0,4,0,3,9,7,8,2] [] [] t64525 = true := by
  dsimp only [t64525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102524_ok]
  decide +kernel
def t64524 : CertTree := (.dual 4 [(1,p 0x890838b1c318818c2),(1,p 0x1121071618c6)] [])
theorem t64524_ok : checkTreeNode 12 85 10 [1,5,0,0,4,9,3,0,7,8,2] [] [] t64524 = true := by
  decide +kernel
def t64523 : CertTree := (.advance 9 11 t102523)
theorem t64523_ok : checkTreeNode 12 85 10 [1,5,0,9,4,0,3,0,7,8,2] [] [] t64523 = true := by
  dsimp only [t64523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102523_ok]
  decide +kernel
def t64522 : CertTree := (.conflictDup 0 3 8 10)
theorem t64522_ok : checkTreeNode 12 85 10 [1,5,9,0,4,0,3,0,7,8,2] [] [] t64522 = true := by
  decide +kernel
def t64521 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t64521_ok : checkTreeNode 12 85 10 [1,5,0,0,4,0,3,0,7,8,2] [9] [] t64521 = true := by
  decide +kernel
def t64520 : CertTree := (.conflictDup 5 7 9 11)
theorem t64520_ok : checkTreeNode 12 85 10 [1,5,0,0,4,8,3,0,7,9,2] [] [] t64520 = true := by
  decide +kernel
def t64519 : CertTree := (.conflictDup 4 6 6 8)
theorem t64519_ok : checkTreeNode 12 85 10 [1,5,0,0,4,8,3,9,7,0,2] [] [] t64519 = true := by
  decide +kernel
def t64518 : CertTree := (.dual 10005 [(417,p 0xb96a4972d0716830b4144a083c718838c2),(833,p 0x172d4926420e24318818c2),(417,p 0x5cb52418c6)] [])
theorem t64518_ok : checkTreeNode 12 85 10 [1,5,0,9,4,8,3,0,7,0,2] [] [] t64518 = true := by
  decide +kernel
def t64517 : CertTree := (.conflictDup 0 3 4 7)
theorem t64517_ok : checkTreeNode 12 85 10 [1,5,9,0,4,8,3,0,7,0,2] [] [] t64517 = true := by
  decide +kernel
def t64516 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t64516_ok : checkTreeNode 12 85 10 [1,5,0,0,4,8,3,0,7,0,2] [9] [] t64516 = true := by
  decide +kernel
def t64515 : CertTree := (.branch false t102519 [(2,t102520),(5,t102521),(7,t102522)])
theorem t64515_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,3,0,7,9,2] [] [] t64515 = true := by
  dsimp only [t64515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102519_ok,t102520_ok,t102521_ok,t102522_ok]
  decide +kernel
def t64514 : CertTree := (.conflictDup 3 5 6 8)
theorem t64514_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,3,9,7,0,2] [] [] t64514 = true := by
  decide +kernel
def t64513 : CertTree := (.conflictDup 3 5 5 7)
theorem t64513_ok : checkTreeNode 12 85 10 [1,5,0,8,4,9,3,0,7,0,2] [] [] t64513 = true := by
  decide +kernel
def t64512 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t64512_ok : checkTreeNode 12 85 10 [1,5,9,8,4,0,3,0,7,0,2] [] [] t64512 = true := by
  decide +kernel
def t64511 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t64511_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,3,0,7,0,2] [9] [] t64511 = true := by
  decide +kernel
def t64510 : CertTree := (.branch false t102515 [(3,t102516),(5,t102517),(7,t102518)])
theorem t64510_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,3,0,7,9,2] [] [] t64510 = true := by
  dsimp only [t64510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102515_ok,t102516_ok,t102517_ok,t102518_ok]
  decide +kernel
def t64509 : CertTree := (.dual 10000 [(357,p 0xb96a48b5205a8e4c931468a41852082902),(714,p 0xb96a48b5205a8e4c831468a41852082902),(358,p 0x2e5a923c63142108)] [])
theorem t64509_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,3,9,7,0,2] [] [] t64509 = true := by
  decide +kernel
def t64508 : CertTree := (.conflictDup 1 3 4 6)
theorem t64508_ok : checkTreeNode 12 85 10 [1,5,8,0,4,9,3,0,7,0,2] [] [] t64508 = true := by
  decide +kernel
def t64507 : CertTree := (.conflictDup 1 3 3 5)
theorem t64507_ok : checkTreeNode 12 85 10 [1,5,8,9,4,0,3,0,7,0,2] [] [] t64507 = true := by
  decide +kernel
def t64506 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64506_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,3,0,7,0,2] [9] [] t64506 = true := by
  decide +kernel
def t64505 : CertTree := (.advance 6 8 t102514)
theorem t64505_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,3,7,0,9,2] [] [] t64505 = true := by
  dsimp only [t64505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102514_ok]
  decide +kernel
def t64504 : CertTree := (.dual 10001 [(147,p 0xb96a48b5205a8e4c931478c41852082902),(882,p 0xb96a48b5205a8e4c831458a41852082902),(442,p 0xb96a4911cc5162106)] [])
theorem t64504_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,3,7,9,0,2] [] [] t64504 = true := by
  decide +kernel
def t64503 : CertTree := (.conflictDup 1 3 4 6)
theorem t64503_ok : checkTreeNode 12 85 10 [1,5,8,0,4,9,3,7,0,0,2] [] [] t64503 = true := by
  decide +kernel
def t64502 : CertTree := (.conflictDup 1 3 3 5)
theorem t64502_ok : checkTreeNode 12 85 10 [1,5,8,9,4,0,3,7,0,0,2] [] [] t64502 = true := by
  decide +kernel
def t64501 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t64501_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,3,7,0,0,2] [9] [] t64501 = true := by
  decide +kernel
def t64500 : CertTree := (.advance 9 11 t102513)
theorem t64500_ok : checkTreeNode 12 85 10 [1,5,0,7,4,0,3,0,9,8,2] [] [] t64500 = true := by
  dsimp only [t64500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102513_ok]
  decide +kernel
def t64499 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418834518828c2),(527,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t64499_ok : checkTreeNode 12 85 10 [1,5,0,7,4,0,3,9,0,8,2] [] [] t64499 = true := by
  decide +kernel
def t64498 : CertTree := (.dual 40 [(2,p 0x5d72d071683094144a083c718838c2),(1,p 0x174c841c420c24418820c2),(4,p 0x4c842018c6),(4,p 0x4a52)] [])
theorem t64498_ok : checkTreeNode 12 85 10 [1,5,0,7,4,9,3,0,0,8,2] [] [] t64498 = true := by
  decide +kernel
def t64497 : CertTree := (.dual 10001 [(241,p 0x175c941c88e62873103986),(964,p 0xbae4a0e4473143188),(60,p 0xbaa4a0e4473143188),(181,p 0xba6420e4473143188),(120,p 0x5d121071e318a),(121,p 0x1344841c398c)] [])
theorem t64497_ok : checkTreeNode 12 85 10 [1,5,9,7,4,0,3,0,0,8,2] [] [] t64497 = true := by
  decide +kernel
def t64496 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t64496_ok : checkTreeNode 12 85 10 [1,5,0,7,4,0,3,0,0,8,2] [9] [] t64496 = true := by
  decide +kernel
def t64495 : CertTree := (.conflictDup 3 5 9 11)
theorem t64495_ok : checkTreeNode 12 85 10 [1,5,0,7,4,0,3,0,8,9,2] [] [] t64495 = true := by
  decide +kernel
def t64494 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t64494_ok : checkTreeNode 12 85 10 [1,5,0,7,4,0,3,9,8,0,2] [] [] t64494 = true := by
  decide +kernel
def t64493 : CertTree := (.dual 10005 [(333,p 0xb96a4972d071683094144a083c718838c2),(334,p 0xb96a4972d0714830941442083c718838c2),(3666,p 0x5294)] [])
theorem t64493_ok : checkTreeNode 12 85 10 [1,5,0,7,4,9,3,0,8,0,2] [] [] t64493 = true := by
  decide +kernel
def t64492 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t64492_ok : checkTreeNode 12 85 10 [1,5,9,7,4,0,3,0,8,0,2] [] [] t64492 = true := by
  decide +kernel
def t64491 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t64491_ok : checkTreeNode 12 85 10 [1,5,0,7,4,0,3,0,8,0,2] [9] [] t64491 = true := by
  decide +kernel
def t64490 : CertTree := (.advance 9 11 t102512)
theorem t64490_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,3,0,9,8,2] [] [] t64490 = true := by
  dsimp only [t64490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102512_ok]
  decide +kernel
def t64489 : CertTree := (.conflictDup 1 3 6 8)
theorem t64489_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,3,9,0,8,2] [] [] t64489 = true := by
  decide +kernel
def t64488 : CertTree := (.conflictDup 1 3 5 7)
theorem t64488_ok : checkTreeNode 12 85 10 [1,5,7,0,4,9,3,0,0,8,2] [] [] t64488 = true := by
  decide +kernel
def t64487 : CertTree := (.conflictDup 0 3 3 5)
theorem t64487_ok : checkTreeNode 12 85 10 [1,5,7,9,4,0,3,0,0,8,2] [] [] t64487 = true := by
  decide +kernel
def t64486 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t64486_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,3,0,0,8,2] [9] [] t64486 = true := by
  decide +kernel
def t64485 : CertTree := (.branch false t102508 [(3,t102509),(5,t102510),(7,t102511)])
theorem t64485_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,3,0,8,9,2] [] [] t64485 = true := by
  dsimp only [t64485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102508_ok,t102509_ok,t102510_ok,t102511_ok]
  decide +kernel
def t64484 : CertTree := (.conflictDup 1 3 6 8)
theorem t64484_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,3,9,8,0,2] [] [] t64484 = true := by
  decide +kernel
def t64483 : CertTree := (.conflictDup 1 3 5 7)
theorem t64483_ok : checkTreeNode 12 85 10 [1,5,7,0,4,9,3,0,8,0,2] [] [] t64483 = true := by
  decide +kernel
def t64482 : CertTree := (.conflictDup 0 3 3 5)
theorem t64482_ok : checkTreeNode 12 85 10 [1,5,7,9,4,0,3,0,8,0,2] [] [] t64482 = true := by
  decide +kernel
def t64481 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64481_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,3,0,8,0,2] [9] [] t64481 = true := by
  decide +kernel
def t64480 : CertTree := (.conflictDup 6 8 9 11)
theorem t64480_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,3,8,0,9,2] [] [] t64480 = true := by
  decide +kernel
def t64479 : CertTree := (.branch false t102504 [(3,t102505),(5,t102506),(9,t102507)])
theorem t64479_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,3,8,9,0,2] [] [] t64479 = true := by
  dsimp only [t64479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102504_ok,t102505_ok,t102506_ok,t102507_ok]
  decide +kernel
def t64478 : CertTree := (.conflictDup 1 3 5 7)
theorem t64478_ok : checkTreeNode 12 85 10 [1,5,7,0,4,9,3,8,0,0,2] [] [] t64478 = true := by
  decide +kernel
def t64477 : CertTree := (.conflictDup 0 3 3 5)
theorem t64477_ok : checkTreeNode 12 85 10 [1,5,7,9,4,0,3,8,0,0,2] [] [] t64477 = true := by
  decide +kernel
def t64476 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t64476_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,3,8,0,0,2] [9] [] t64476 = true := by
  decide +kernel
def t34537 : CertTree := (.advance 9 11 t64529)
theorem t34537_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,3,0,8,7,2] [] [] t34537 = true := by
  dsimp only [t34537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64529_ok]
  decide +kernel
def t34536 : CertTree := (.advance 9 11 t64528)
theorem t34536_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,3,8,0,7,2] [] [] t34536 = true := by
  dsimp only [t34536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64528_ok]
  decide +kernel
def t34535 : CertTree := (.dual 4 [(1,p 0x2e890838b1c318818c2),(1,p 0x4d121071618c6)] [])
theorem t34535_ok : checkTreeNode 12 85 9 [1,5,0,0,4,8,3,0,0,7,2] [] [] t34535 = true := by
  decide +kernel
def t34534 : CertTree := (.advance 9 11 t64527)
theorem t34534_ok : checkTreeNode 12 85 9 [1,5,0,8,4,0,3,0,0,7,2] [] [] t34534 = true := by
  dsimp only [t34534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64527_ok]
  decide +kernel
def t34533 : CertTree := (.advance 9 11 t64526)
theorem t34533_ok : checkTreeNode 12 85 9 [1,5,8,0,4,0,3,0,0,7,2] [] [] t34533 = true := by
  dsimp only [t34533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64526_ok]
  decide +kernel
def t34532 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t34532_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,3,0,0,7,2] [8] [] t34532 = true := by
  decide +kernel
def t34531 : CertTree := (.branch false t64521 [(2,t64522),(3,t64523),(5,t64524),(7,t64525)])
theorem t34531_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,3,0,7,8,2] [] [] t34531 = true := by
  dsimp only [t34531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64521_ok,t64522_ok,t64523_ok,t64524_ok,t64525_ok]
  decide +kernel
def t34530 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t34530_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,3,8,7,0,2] [] [] t34530 = true := by
  decide +kernel
def t34529 : CertTree := (.branch false t64516 [(2,t64517),(3,t64518),(7,t64519),(9,t64520)])
theorem t34529_ok : checkTreeNode 12 85 9 [1,5,0,0,4,8,3,0,7,0,2] [] [] t34529 = true := by
  dsimp only [t34529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64516_ok,t64517_ok,t64518_ok,t64519_ok,t64520_ok]
  decide +kernel
def t34528 : CertTree := (.branch false t64511 [(2,t64512),(5,t64513),(7,t64514),(9,t64515)])
theorem t34528_ok : checkTreeNode 12 85 9 [1,5,0,8,4,0,3,0,7,0,2] [] [] t34528 = true := by
  dsimp only [t34528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64511_ok,t64512_ok,t64513_ok,t64514_ok,t64515_ok]
  decide +kernel
def t34527 : CertTree := (.branch false t64506 [(3,t64507),(5,t64508),(7,t64509),(9,t64510)])
theorem t34527_ok : checkTreeNode 12 85 9 [1,5,8,0,4,0,3,0,7,0,2] [] [] t34527 = true := by
  dsimp only [t34527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64506_ok,t64507_ok,t64508_ok,t64509_ok,t64510_ok]
  decide +kernel
def t34526 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t34526_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,3,0,7,0,2] [8] [] t34526 = true := by
  decide +kernel
def t34525 : CertTree := (.conflictDup 6 8 9 11)
theorem t34525_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,3,7,0,8,2] [] [] t34525 = true := by
  decide +kernel
def t34524 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t34524_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,3,7,8,0,2] [] [] t34524 = true := by
  decide +kernel
def t34523 : CertTree := (.dual 9998 [(89,p 0x175cb4a05a4e2d2616929344718838c2),(268,p 0x175cb4a05a4e2d2612929134518828c2),(1964,p 0x2e992940b1c318818c2),(1161,p 0x5c94a42108)] [])
theorem t34523_ok : checkTreeNode 12 85 9 [1,5,0,0,4,8,3,7,0,0,2] [] [] t34523 = true := by
  decide +kernel
def t34522 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t34522_ok : checkTreeNode 12 85 9 [1,5,0,8,4,0,3,7,0,0,2] [] [] t34522 = true := by
  decide +kernel
def t34521 : CertTree := (.branch false t64501 [(3,t64502),(5,t64503),(8,t64504),(9,t64505)])
theorem t34521_ok : checkTreeNode 12 85 9 [1,5,8,0,4,0,3,7,0,0,2] [] [] t34521 = true := by
  dsimp only [t34521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64501_ok,t64502_ok,t64503_ok,t64504_ok,t64505_ok]
  decide +kernel
def t34520 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t34520_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,3,7,0,0,2] [8] [] t34520 = true := by
  decide +kernel
def t34519 : CertTree := (.branch false t64496 [(2,t64497),(5,t64498),(7,t64499),(8,t64500)])
theorem t34519_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,3,0,0,8,2] [] [] t34519 = true := by
  dsimp only [t34519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64496_ok,t64497_ok,t64498_ok,t64499_ok,t64500_ok]
  decide +kernel
def t34518 : CertTree := (.branch false t64491 [(2,t64492),(5,t64493),(7,t64494),(9,t64495)])
theorem t34518_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,3,0,8,0,2] [] [] t34518 = true := by
  dsimp only [t34518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64491_ok,t64492_ok,t64493_ok,t64494_ok,t64495_ok]
  decide +kernel
def t34517 : CertTree := (.conflictDup 3 5 6 8)
theorem t34517_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,3,8,0,0,2] [] [] t34517 = true := by
  decide +kernel
def t34516 : CertTree := (.conflictDup 3 5 5 7)
theorem t34516_ok : checkTreeNode 12 85 9 [1,5,0,7,4,8,3,0,0,0,2] [] [] t34516 = true := by
  decide +kernel
def t34515 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t34515_ok : checkTreeNode 12 85 9 [1,5,8,7,4,0,3,0,0,0,2] [] [] t34515 = true := by
  decide +kernel
def t34514 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t34514_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,3,0,0,0,2] [8] [] t34514 = true := by
  decide +kernel
def t34513 : CertTree := (.branch false t64486 [(3,t64487),(5,t64488),(7,t64489),(8,t64490)])
theorem t34513_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,3,0,0,8,2] [] [] t34513 = true := by
  dsimp only [t34513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64486_ok,t64487_ok,t64488_ok,t64489_ok,t64490_ok]
  decide +kernel
def t34512 : CertTree := (.branch false t64481 [(3,t64482),(5,t64483),(7,t64484),(9,t64485)])
theorem t34512_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,3,0,8,0,2] [] [] t34512 = true := by
  dsimp only [t34512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64481_ok,t64482_ok,t64483_ok,t64484_ok,t64485_ok]
  decide +kernel
def t34511 : CertTree := (.branch false t64476 [(3,t64477),(5,t64478),(8,t64479),(9,t64480)])
theorem t34511_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,3,8,0,0,2] [] [] t34511 = true := by
  dsimp only [t34511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64476_ok,t64477_ok,t64478_ok,t64479_ok,t64480_ok]
  decide +kernel
def t34510 : CertTree := (.conflictDup 1 3 4 6)
theorem t34510_ok : checkTreeNode 12 85 9 [1,5,7,0,4,8,3,0,0,0,2] [] [] t34510 = true := by
  decide +kernel
def t34509 : CertTree := (.conflictDup 1 3 3 5)
theorem t34509_ok : checkTreeNode 12 85 9 [1,5,7,8,4,0,3,0,0,0,2] [] [] t34509 = true := by
  decide +kernel
def t34508 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t34508_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,3,0,0,0,2] [8] [] t34508 = true := by
  decide +kernel
def t17447 : CertTree := (.branch false t34532 [(2,t34533),(3,t34534),(5,t34535),(7,t34536),(8,t34537)])
theorem t17447_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,3,0,0,7,2] [] [] t17447 = true := by
  dsimp only [t17447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34532_ok,t34533_ok,t34534_ok,t34535_ok,t34536_ok,t34537_ok]
  decide +kernel
def t17446 : CertTree := (.branch false t34526 [(2,t34527),(3,t34528),(5,t34529),(7,t34530),(9,t34531)])
theorem t17446_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,3,0,7,0,2] [] [] t17446 = true := by
  dsimp only [t17446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34526_ok,t34527_ok,t34528_ok,t34529_ok,t34530_ok,t34531_ok]
  decide +kernel
def t17445 : CertTree := (.branch false t34520 [(2,t34521),(3,t34522),(5,t34523),(8,t34524),(9,t34525)])
theorem t17445_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,3,7,0,0,2] [] [] t17445 = true := by
  dsimp only [t17445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34520_ok,t34521_ok,t34522_ok,t34523_ok,t34524_ok,t34525_ok]
  decide +kernel
def t17444 : CertTree := (.dual 5003 [(195,p 0x2ebae5a0e2d061682933c718838c2),(552,p 0xbae890838b1c318818c2),(97,p 0xba6890838b1c318818c2),(65,p 0x174d121071618c6),(65,p 0x5d321081218c6)] [])
theorem t17444_ok : checkTreeNode 12 85 8 [1,5,0,0,4,7,3,0,0,0,2] [] [] t17444 = true := by
  decide +kernel
def t17443 : CertTree := (.branch false t34514 [(2,t34515),(5,t34516),(7,t34517),(8,t34518),(9,t34519)])
theorem t17443_ok : checkTreeNode 12 85 8 [1,5,0,7,4,0,3,0,0,0,2] [] [] t17443 = true := by
  dsimp only [t17443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34514_ok,t34515_ok,t34516_ok,t34517_ok,t34518_ok,t34519_ok]
  decide +kernel
def t17442 : CertTree := (.branch false t34508 [(3,t34509),(5,t34510),(7,t34511),(8,t34512),(9,t34513)])
theorem t17442_ok : checkTreeNode 12 85 8 [1,5,7,0,4,0,3,0,0,0,2] [] [] t17442 = true := by
  dsimp only [t17442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34508_ok,t34509_ok,t34510_ok,t34511_ok,t34512_ok,t34513_ok]
  decide +kernel
def t17441 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t17441_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,3,0,0,0,2] [7] [] t17441 = true := by
  decide +kernel
def t8129 : CertTree := (.branch false t17441 [(2,t17442),(3,t17443),(5,t17444),(7,t17445),(8,t17446),(9,t17447)])
theorem t8129_ok : checkTreeNode 12 85 7 [1,5,0,0,4,0,3,0,0,0,2] [] [] t8129 = true := by
  dsimp only [t8129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17441_ok,t17442_ok,t17443_ok,t17444_ok,t17445_ok,t17446_ok,t17447_ok]
  decide +kernel
def t3085 : CertTree := (.advance 0 2 t8129)
theorem t3085_ok : checkTreeNode 12 85 6 [1,5,0,0,4,0,3,0,0,0,2] [] [] t3085 = true := by
  dsimp only [t3085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8129_ok]
  decide +kernel
end Pure12L85
