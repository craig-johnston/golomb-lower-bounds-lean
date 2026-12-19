import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t191281 : CertTree := (.dual 4 [(1,p 0xf1cc5162906)] [])
theorem t191281_ok : checkTreeNode 12 85 14 [1,10,6,0,4,0,8,13,7,2,3] [] [] t191281 = true := by
  decide +kernel
def t191280 : CertTree := (.conflictDup 0 3 4 6)
theorem t191280_ok : checkTreeNode 12 85 14 [1,10,6,0,4,13,8,0,7,2,3] [] [] t191280 = true := by
  decide +kernel
def t191279 : CertTree := (.conflictDup 0 3 3 5)
theorem t191279_ok : checkTreeNode 12 85 14 [1,10,6,13,4,0,8,0,7,2,3] [] [] t191279 = true := by
  decide +kernel
def t191278 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t191278_ok : checkTreeNode 12 85 14 [1,10,6,0,4,0,8,0,7,2,3] [13] [] t191278 = true := by
  decide +kernel
def t191277 : CertTree := (.conflictDup 6 8 8 11)
theorem t191277_ok : checkTreeNode 12 85 14 [1,9,6,0,4,8,11,7,13,2,3] [] [] t191277 = true := by
  decide +kernel
def t191276 : CertTree := (.conflictDup 2 4 5 7)
theorem t191276_ok : checkTreeNode 12 85 14 [1,9,6,13,4,8,11,7,0,2,3] [] [] t191276 = true := by
  decide +kernel
def t191275 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191275_ok : checkTreeNode 12 85 14 [1,9,6,0,4,8,11,7,0,2,3] [13] [] t191275 = true := by
  decide +kernel
def t191274 : CertTree := (.conflictDup 5 7 7 9)
theorem t191274_ok : checkTreeNode 12 85 14 [1,9,6,0,4,7,13,8,12,2,3] [] [] t191274 = true := by
  decide +kernel
def t191273 : CertTree := (.conflictDup 3 5 8 11)
theorem t191273_ok : checkTreeNode 12 85 14 [1,9,6,13,4,7,0,8,12,2,3] [] [] t191273 = true := by
  decide +kernel
def t191272 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t191272_ok : checkTreeNode 12 85 14 [1,9,6,0,4,7,0,8,12,2,3] [13] [] t191272 = true := by
  decide +kernel
def t191271 : CertTree := (.conflictDup 1 3 8 10)
theorem t191271_ok : checkTreeNode 12 85 14 [1,9,6,0,4,7,12,8,13,2,3] [] [] t191271 = true := by
  decide +kernel
def t191270 : CertTree := (.conflictDup 2 4 5 7)
theorem t191270_ok : checkTreeNode 12 85 14 [1,9,6,13,4,7,12,8,0,2,3] [] [] t191270 = true := by
  decide +kernel
def t191269 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191269_ok : checkTreeNode 12 85 14 [1,9,6,0,4,7,12,8,0,2,3] [13] [] t191269 = true := by
  decide +kernel
def t191268 : CertTree := (.conflictDup 0 3 8 10)
theorem t191268_ok : checkTreeNode 12 85 14 [1,8,6,0,4,7,12,10,13,2,3] [] [] t191268 = true := by
  decide +kernel
def t191267 : CertTree := (.conflictDup 2 4 5 7)
theorem t191267_ok : checkTreeNode 12 85 14 [1,8,6,13,4,7,12,10,0,2,3] [] [] t191267 = true := by
  decide +kernel
def t191266 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191266_ok : checkTreeNode 12 85 14 [1,8,6,0,4,7,12,10,0,2,3] [13] [] t191266 = true := by
  decide +kernel
def t191265 : CertTree := (.conflictDup 0 3 8 10)
theorem t191265_ok : checkTreeNode 12 85 14 [1,8,6,0,4,7,10,12,13,2,3] [] [] t191265 = true := by
  decide +kernel
def t191264 : CertTree := (.conflictDup 3 5 5 7)
theorem t191264_ok : checkTreeNode 12 85 14 [1,8,6,13,4,7,10,12,0,2,3] [] [] t191264 = true := by
  decide +kernel
def t191263 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191263_ok : checkTreeNode 12 85 14 [1,8,6,0,4,7,10,12,0,2,3] [13] [] t191263 = true := by
  decide +kernel
def t166634 : CertTree := (.branch false t191278 [(3,t191279),(5,t191280),(7,t191281)])
theorem t166634_ok : checkTreeNode 12 85 13 [1,10,6,0,4,0,8,0,7,2,3] [] [] t166634 = true := by
  dsimp only [t166634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191278_ok,t191279_ok,t191280_ok,t191281_ok]
  decide +kernel
def t166633 : CertTree := (.branch false t191275 [(3,t191276),(8,t191277)])
theorem t166633_ok : checkTreeNode 12 85 13 [1,9,6,0,4,8,11,7,0,2,3] [] [] t166633 = true := by
  dsimp only [t166633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191275_ok,t191276_ok,t191277_ok]
  decide +kernel
def t166632 : CertTree := (.conflictDup 4 6 8 11)
theorem t166632_ok : checkTreeNode 12 85 13 [1,8,6,0,4,12,7,10,11,2,3] [] [] t166632 = true := by
  decide +kernel
def t166631 : CertTree := (.conflictDup 3 5 8 11)
theorem t166631_ok : checkTreeNode 12 85 13 [1,8,6,12,4,0,7,10,11,2,3] [] [] t166631 = true := by
  decide +kernel
def t166630 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t166630_ok : checkTreeNode 12 85 13 [1,8,6,0,4,0,7,10,11,2,3] [12] [] t166630 = true := by
  decide +kernel
def t166629 : CertTree := (.conflictDup 4 7 7 9)
theorem t166629_ok : checkTreeNode 12 85 13 [1,0,6,0,4,7,9,12,8,2,3] [] [] t166629 = true := by
  decide +kernel
def t166628 : CertTree := (.conflictDup 3 5 5 7)
theorem t166628_ok : checkTreeNode 12 85 13 [1,0,6,12,4,7,9,0,8,2,3] [] [] t166628 = true := by
  decide +kernel
def t166627 : CertTree := (.conflictDup 0 2 8 11)
theorem t166627_ok : checkTreeNode 12 85 13 [1,12,6,0,4,7,9,0,8,2,3] [] [] t166627 = true := by
  decide +kernel
def t166626 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t166626_ok : checkTreeNode 12 85 13 [1,0,6,0,4,7,9,0,8,2,3] [12] [] t166626 = true := by
  decide +kernel
def t166625 : CertTree := (.branch false t191272 [(3,t191273),(6,t191274)])
theorem t166625_ok : checkTreeNode 12 85 13 [1,9,6,0,4,7,0,8,12,2,3] [] [] t166625 = true := by
  dsimp only [t166625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191272_ok,t191273_ok,t191274_ok]
  decide +kernel
def t166624 : CertTree := (.branch false t191269 [(3,t191270),(8,t191271)])
theorem t166624_ok : checkTreeNode 12 85 13 [1,9,6,0,4,7,12,8,0,2,3] [] [] t166624 = true := by
  dsimp only [t166624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191269_ok,t191270_ok,t191271_ok]
  decide +kernel
def t166623 : CertTree := (.conflictDup 0 3 3 5)
theorem t166623_ok : checkTreeNode 12 85 13 [1,9,6,12,4,7,0,8,0,2,3] [] [] t166623 = true := by
  decide +kernel
def t166622 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t166622_ok : checkTreeNode 12 85 13 [1,9,6,0,4,7,0,8,0,2,3] [12] [] t166622 = true := by
  decide +kernel
def t166621 : CertTree := (.conflictDup 1 3 8 10)
theorem t166621_ok : checkTreeNode 12 85 13 [1,8,6,0,4,7,0,10,12,2,3] [] [] t166621 = true := by
  decide +kernel
def t166620 : CertTree := (.branch false t191266 [(3,t191267),(8,t191268)])
theorem t166620_ok : checkTreeNode 12 85 13 [1,8,6,0,4,7,12,10,0,2,3] [] [] t166620 = true := by
  dsimp only [t166620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191266_ok,t191267_ok,t191268_ok]
  decide +kernel
def t166619 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t166619_ok : checkTreeNode 12 85 13 [1,8,6,12,4,7,0,10,0,2,3] [] [] t166619 = true := by
  decide +kernel
def t166618 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t166618_ok : checkTreeNode 12 85 13 [1,8,6,0,4,7,0,10,0,2,3] [12] [] t166618 = true := by
  decide +kernel
def t166617 : CertTree := (.conflictDup 5 7 8 11)
theorem t166617_ok : checkTreeNode 12 85 13 [1,8,6,0,4,7,10,0,12,2,3] [] [] t166617 = true := by
  decide +kernel
def t166616 : CertTree := (.branch false t191263 [(3,t191264),(8,t191265)])
theorem t166616_ok : checkTreeNode 12 85 13 [1,8,6,0,4,7,10,12,0,2,3] [] [] t166616 = true := by
  dsimp only [t166616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191263_ok,t191264_ok,t191265_ok]
  decide +kernel
def t166615 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t166615_ok : checkTreeNode 12 85 13 [1,8,6,12,4,7,10,0,0,2,3] [] [] t166615 = true := by
  decide +kernel
def t166614 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t166614_ok : checkTreeNode 12 85 13 [1,8,6,0,4,7,10,0,0,2,3] [12] [] t166614 = true := by
  decide +kernel
def t166613 : CertTree := (.conflictDup 0 3 8 10)
theorem t166613_ok : checkTreeNode 12 85 13 [1,7,6,0,4,11,10,9,12,2,3] [] [] t166613 = true := by
  decide +kernel
def t166612 : CertTree := (.conflictDup 0 5 5 8)
theorem t166612_ok : checkTreeNode 12 85 13 [1,7,6,12,4,11,10,9,0,2,3] [] [] t166612 = true := by
  decide +kernel
def t166611 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t166611_ok : checkTreeNode 12 85 13 [1,7,6,0,4,11,10,9,0,2,3] [12] [] t166611 = true := by
  decide +kernel
def t166610 : CertTree := (.conflictDup 0 3 8 10)
theorem t166610_ok : checkTreeNode 12 85 13 [1,7,6,0,4,11,9,10,12,2,3] [] [] t166610 = true := by
  decide +kernel
def t166609 : CertTree := (.conflictDup 0 5 5 8)
theorem t166609_ok : checkTreeNode 12 85 13 [1,7,6,12,4,11,9,10,0,2,3] [] [] t166609 = true := by
  decide +kernel
def t166608 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t166608_ok : checkTreeNode 12 85 13 [1,7,6,0,4,11,9,10,0,2,3] [12] [] t166608 = true := by
  decide +kernel
def t166607 : CertTree := (.conflictDup 2 4 8 11)
theorem t166607_ok : checkTreeNode 12 85 13 [1,7,6,11,4,0,9,10,12,2,3] [] [] t166607 = true := by
  decide +kernel
def t166606 : CertTree := (.conflictDup 2 5 5 7)
theorem t166606_ok : checkTreeNode 12 85 13 [1,7,6,11,4,12,9,10,0,2,3] [] [] t166606 = true := by
  decide +kernel
def t166605 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t166605_ok : checkTreeNode 12 85 13 [1,7,6,11,4,0,9,10,0,2,3] [12] [] t166605 = true := by
  decide +kernel
def t130781 : CertTree := (.conflictDup 5 7 7 9)
theorem t130781_ok : checkTreeNode 12 85 12 [1,0,6,0,4,10,8,11,7,2,3] [] [] t130781 = true := by
  decide +kernel
def t130780 : CertTree := (.dual 4 [(1,p 0x1521070e1882)] [])
theorem t130780_ok : checkTreeNode 12 85 12 [1,0,6,11,4,10,8,0,7,2,3] [] [] t130780 = true := by
  decide +kernel
def t130779 : CertTree := (.conflictDup 0 2 8 11)
theorem t130779_ok : checkTreeNode 12 85 12 [1,11,6,0,4,10,8,0,7,2,3] [] [] t130779 = true := by
  decide +kernel
def t130778 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t130778_ok : checkTreeNode 12 85 12 [1,0,6,0,4,10,8,0,7,2,3] [11] [] t130778 = true := by
  decide +kernel
def t130777 : CertTree := (.conflictDup 2 5 7 10)
theorem t130777_ok : checkTreeNode 12 85 12 [1,0,6,10,4,0,8,11,7,2,3] [] [] t130777 = true := by
  decide +kernel
def t130776 : CertTree := (.dual 4 [(1,p 0x1521070e1882)] [])
theorem t130776_ok : checkTreeNode 12 85 12 [1,0,6,10,4,11,8,0,7,2,3] [] [] t130776 = true := by
  decide +kernel
def t130775 : CertTree := (.conflictDup 0 2 8 11)
theorem t130775_ok : checkTreeNode 12 85 12 [1,11,6,10,4,0,8,0,7,2,3] [] [] t130775 = true := by
  decide +kernel
def t130774 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t130774_ok : checkTreeNode 12 85 12 [1,0,6,10,4,0,8,0,7,2,3] [11] [] t130774 = true := by
  decide +kernel
def t130773 : CertTree := (.advance 8 11 t166634)
theorem t130773_ok : checkTreeNode 12 85 12 [1,10,6,0,4,0,8,0,7,2,3] [] [] t130773 = true := by
  dsimp only [t130773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166634_ok]
  decide +kernel
def t130772 : CertTree := (.conflictDup 0 3 8 11)
theorem t130772_ok : checkTreeNode 12 85 12 [1,9,6,0,4,8,0,7,11,2,3] [] [] t130772 = true := by
  decide +kernel
def t130771 : CertTree := (.advance 4 6 t166633)
theorem t130771_ok : checkTreeNode 12 85 12 [1,9,6,0,4,8,11,7,0,2,3] [] [] t130771 = true := by
  dsimp only [t130771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166633_ok]
  decide +kernel
def t130770 : CertTree := (.conflictDup 1 3 3 5)
theorem t130770_ok : checkTreeNode 12 85 12 [1,9,6,11,4,8,0,7,0,2,3] [] [] t130770 = true := by
  decide +kernel
def t130769 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t130769_ok : checkTreeNode 12 85 12 [1,9,6,0,4,8,0,7,0,2,3] [11] [] t130769 = true := by
  decide +kernel
def t130768 : CertTree := (.dual 5 [(1,p 0xf18c5162106),(2,p 0x63182108)] [])
theorem t130768_ok : checkTreeNode 12 85 12 [1,8,6,0,4,0,10,7,11,2,3] [] [] t130768 = true := by
  decide +kernel
def t130767 : CertTree := (.conflictDup 0 3 4 6)
theorem t130767_ok : checkTreeNode 12 85 12 [1,8,6,0,4,11,10,7,0,2,3] [] [] t130767 = true := by
  decide +kernel
def t130766 : CertTree := (.conflictDup 2 4 6 8)
theorem t130766_ok : checkTreeNode 12 85 12 [1,8,6,11,4,0,10,7,0,2,3] [] [] t130766 = true := by
  decide +kernel
def t130765 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t130765_ok : checkTreeNode 12 85 12 [1,8,6,0,4,0,10,7,0,2,3] [11] [] t130765 = true := by
  decide +kernel
def t130764 : CertTree := (.branch false t166630 [(3,t166631),(5,t166632)])
theorem t130764_ok : checkTreeNode 12 85 12 [1,8,6,0,4,0,7,10,11,2,3] [] [] t130764 = true := by
  dsimp only [t130764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166630_ok,t166631_ok,t166632_ok]
  decide +kernel
def t130763 : CertTree := (.conflictDup 0 3 4 6)
theorem t130763_ok : checkTreeNode 12 85 12 [1,8,6,0,4,11,7,10,0,2,3] [] [] t130763 = true := by
  decide +kernel
def t130762 : CertTree := (.conflictDup 2 4 6 8)
theorem t130762_ok : checkTreeNode 12 85 12 [1,8,6,11,4,0,7,10,0,2,3] [] [] t130762 = true := by
  decide +kernel
def t130761 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t130761_ok : checkTreeNode 12 85 12 [1,8,6,0,4,0,7,10,0,2,3] [11] [] t130761 = true := by
  decide +kernel
def t130760 : CertTree := (.branch false t166626 [(1,t166627),(3,t166628),(7,t166629)])
theorem t130760_ok : checkTreeNode 12 85 12 [1,0,6,0,4,7,9,0,8,2,3] [] [] t130760 = true := by
  dsimp only [t130760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166626_ok,t166627_ok,t166628_ok,t166629_ok]
  decide +kernel
def t130759 : CertTree := (.branch false t166622 [(3,t166623),(6,t166624),(8,t166625)])
theorem t130759_ok : checkTreeNode 12 85 12 [1,9,6,0,4,7,0,8,0,2,3] [] [] t130759 = true := by
  dsimp only [t130759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166622_ok,t166623_ok,t166624_ok,t166625_ok]
  decide +kernel
def t130758 : CertTree := (.branch false t166618 [(3,t166619),(6,t166620),(8,t166621)])
theorem t130758_ok : checkTreeNode 12 85 12 [1,8,6,0,4,7,0,10,0,2,3] [] [] t130758 = true := by
  dsimp only [t130758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166618_ok,t166619_ok,t166620_ok,t166621_ok]
  decide +kernel
def t130757 : CertTree := (.branch false t166614 [(3,t166615),(7,t166616),(8,t166617)])
theorem t130757_ok : checkTreeNode 12 85 12 [1,8,6,0,4,7,10,0,0,2,3] [] [] t130757 = true := by
  dsimp only [t130757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166614_ok,t166615_ok,t166616_ok,t166617_ok]
  decide +kernel
def t130756 : CertTree := (.conflictDup 1 3 8 10)
theorem t130756_ok : checkTreeNode 12 85 12 [1,7,6,0,4,0,10,9,11,2,3] [] [] t130756 = true := by
  decide +kernel
def t130755 : CertTree := (.branch false t166611 [(3,t166612),(8,t166613)])
theorem t130755_ok : checkTreeNode 12 85 12 [1,7,6,0,4,11,10,9,0,2,3] [] [] t130755 = true := by
  dsimp only [t130755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166611_ok,t166612_ok,t166613_ok]
  decide +kernel
def t130754 : CertTree := (.dual 6 [(1,p 0x2e5a504473143188)] [])
theorem t130754_ok : checkTreeNode 12 85 12 [1,7,6,11,4,0,10,9,0,2,3] [] [] t130754 = true := by
  decide +kernel
def t130753 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t130753_ok : checkTreeNode 12 85 12 [1,7,6,0,4,0,10,9,0,2,3] [11] [] t130753 = true := by
  decide +kernel
def t130752 : CertTree := (.conflictDup 1 3 8 10)
theorem t130752_ok : checkTreeNode 12 85 12 [1,7,6,0,4,0,9,10,11,2,3] [] [] t130752 = true := by
  decide +kernel
def t130751 : CertTree := (.branch false t166608 [(3,t166609),(8,t166610)])
theorem t130751_ok : checkTreeNode 12 85 12 [1,7,6,0,4,11,9,10,0,2,3] [] [] t130751 = true := by
  dsimp only [t130751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166608_ok,t166609_ok,t166610_ok]
  decide +kernel
def t130750 : CertTree := (.branch false t166605 [(5,t166606),(8,t166607)])
theorem t130750_ok : checkTreeNode 12 85 12 [1,7,6,11,4,0,9,10,0,2,3] [] [] t130750 = true := by
  dsimp only [t130750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166605_ok,t166606_ok,t166607_ok]
  decide +kernel
def t130749 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t130749_ok : checkTreeNode 12 85 12 [1,7,6,0,4,0,9,10,0,2,3] [11] [] t130749 = true := by
  decide +kernel
def t92940 : CertTree := (.dual 16 [(2,p 0x88e628d1483122082),(1,p 0x1e318a14840e1882)] [])
theorem t92940_ok : checkTreeNode 12 85 11 [1,0,6,0,4,0,8,10,7,2,3] [] [] t92940 = true := by
  decide +kernel
def t92939 : CertTree := (.branch false t130778 [(1,t130779),(3,t130780),(7,t130781)])
theorem t92939_ok : checkTreeNode 12 85 11 [1,0,6,0,4,10,8,0,7,2,3] [] [] t92939 = true := by
  dsimp only [t92939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130778_ok,t130779_ok,t130780_ok,t130781_ok]
  decide +kernel
def t92938 : CertTree := (.branch false t130774 [(1,t130775),(5,t130776),(7,t130777)])
theorem t92938_ok : checkTreeNode 12 85 11 [1,0,6,10,4,0,8,0,7,2,3] [] [] t92938 = true := by
  dsimp only [t92938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130774_ok,t130775_ok,t130776_ok,t130777_ok]
  decide +kernel
def t92937 : CertTree := (.advance 0 2 t130773)
theorem t92937_ok : checkTreeNode 12 85 11 [1,10,6,0,4,0,8,0,7,2,3] [] [] t92937 = true := by
  dsimp only [t92937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130773_ok]
  decide +kernel
def t92936 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t92936_ok : checkTreeNode 12 85 11 [1,0,6,0,4,0,8,0,7,2,3] [10] [] t92936 = true := by
  decide +kernel
def t92935 : CertTree := (.conflictDup 6 8 8 11)
theorem t92935_ok : checkTreeNode 12 85 11 [1,0,6,0,4,9,8,7,10,2,3] [] [] t92935 = true := by
  decide +kernel
def t92934 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t92934_ok : checkTreeNode 12 85 11 [1,0,6,10,4,9,8,7,0,2,3] [] [] t92934 = true := by
  decide +kernel
def t92933 : CertTree := (.conflictDup 0 3 5 7)
theorem t92933_ok : checkTreeNode 12 85 11 [1,10,6,0,4,9,8,7,0,2,3] [] [] t92933 = true := by
  decide +kernel
def t92932 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92932_ok : checkTreeNode 12 85 11 [1,0,6,0,4,9,8,7,0,2,3] [10] [] t92932 = true := by
  decide +kernel
def t92931 : CertTree := (.conflictDup 4 6 8 10)
theorem t92931_ok : checkTreeNode 12 85 11 [1,0,6,0,4,8,9,7,10,2,3] [] [] t92931 = true := by
  decide +kernel
def t92930 : CertTree := (.conflictDup 2 4 6 8)
theorem t92930_ok : checkTreeNode 12 85 11 [1,0,6,10,4,8,9,7,0,2,3] [] [] t92930 = true := by
  decide +kernel
def t92929 : CertTree := (.conflictDup 1 3 6 8)
theorem t92929_ok : checkTreeNode 12 85 11 [1,10,6,0,4,8,9,7,0,2,3] [] [] t92929 = true := by
  decide +kernel
def t92928 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92928_ok : checkTreeNode 12 85 11 [1,0,6,0,4,8,9,7,0,2,3] [10] [] t92928 = true := by
  decide +kernel
def t92927 : CertTree := (.branch false t130769 [(3,t130770),(6,t130771),(8,t130772)])
theorem t92927_ok : checkTreeNode 12 85 11 [1,9,6,0,4,8,0,7,0,2,3] [] [] t92927 = true := by
  dsimp only [t92927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130769_ok,t130770_ok,t130771_ok,t130772_ok]
  decide +kernel
def t92926 : CertTree := (.conflictDup 0 3 8 11)
theorem t92926_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,0,7,10,2,3] [] [] t92926 = true := by
  decide +kernel
def t92925 : CertTree := (.branch false t130765 [(3,t130766),(5,t130767),(8,t130768)])
theorem t92925_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,10,7,0,2,3] [] [] t92925 = true := by
  dsimp only [t92925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130765_ok,t130766_ok,t130767_ok,t130768_ok]
  decide +kernel
def t92924 : CertTree := (.conflictDup 1 3 4 6)
theorem t92924_ok : checkTreeNode 12 85 11 [1,8,6,0,4,10,0,7,0,2,3] [] [] t92924 = true := by
  decide +kernel
def t92923 : CertTree := (.conflictDup 1 3 3 5)
theorem t92923_ok : checkTreeNode 12 85 11 [1,8,6,10,4,0,0,7,0,2,3] [] [] t92923 = true := by
  decide +kernel
def t92922 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t92922_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,0,7,0,2,3] [10] [] t92922 = true := by
  decide +kernel
def t92921 : CertTree := (.conflictDup 6 8 8 11)
theorem t92921_ok : checkTreeNode 12 85 11 [1,0,6,0,4,9,7,8,10,2,3] [] [] t92921 = true := by
  decide +kernel
def t92920 : CertTree := (.conflictDup 2 4 5 7)
theorem t92920_ok : checkTreeNode 12 85 11 [1,0,6,10,4,9,7,8,0,2,3] [] [] t92920 = true := by
  decide +kernel
def t92919 : CertTree := (.conflictDup 1 3 5 7)
theorem t92919_ok : checkTreeNode 12 85 11 [1,10,6,0,4,9,7,8,0,2,3] [] [] t92919 = true := by
  decide +kernel
def t92918 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92918_ok : checkTreeNode 12 85 11 [1,0,6,0,4,9,7,8,0,2,3] [10] [] t92918 = true := by
  decide +kernel
def t92917 : CertTree := (.conflictDup 4 7 7 9)
theorem t92917_ok : checkTreeNode 12 85 11 [1,0,6,0,4,8,7,10,9,2,3] [] [] t92917 = true := by
  decide +kernel
def t92916 : CertTree := (.conflictDup 3 5 8 11)
theorem t92916_ok : checkTreeNode 12 85 11 [1,0,6,10,4,8,7,0,9,2,3] [] [] t92916 = true := by
  decide +kernel
def t92915 : CertTree := (.conflictDup 0 2 8 10)
theorem t92915_ok : checkTreeNode 12 85 11 [1,10,6,0,4,8,7,0,9,2,3] [] [] t92915 = true := by
  decide +kernel
def t92914 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t92914_ok : checkTreeNode 12 85 11 [1,0,6,0,4,8,7,0,9,2,3] [10] [] t92914 = true := by
  decide +kernel
def t92913 : CertTree := (.conflictDup 5 7 8 11)
theorem t92913_ok : checkTreeNode 12 85 11 [1,0,6,0,4,8,7,9,10,2,3] [] [] t92913 = true := by
  decide +kernel
def t92912 : CertTree := (.conflictDup 2 4 6 8)
theorem t92912_ok : checkTreeNode 12 85 11 [1,0,6,10,4,8,7,9,0,2,3] [] [] t92912 = true := by
  decide +kernel
def t92911 : CertTree := (.conflictDup 1 3 6 8)
theorem t92911_ok : checkTreeNode 12 85 11 [1,10,6,0,4,8,7,9,0,2,3] [] [] t92911 = true := by
  decide +kernel
def t92910 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92910_ok : checkTreeNode 12 85 11 [1,0,6,0,4,8,7,9,0,2,3] [10] [] t92910 = true := by
  decide +kernel
def t92909 : CertTree := (.conflictDup 0 3 8 11)
theorem t92909_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,7,0,10,2,3] [] [] t92909 = true := by
  decide +kernel
def t92908 : CertTree := (.branch false t130761 [(3,t130762),(5,t130763),(8,t130764)])
theorem t92908_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,7,10,0,2,3] [] [] t92908 = true := by
  dsimp only [t92908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130761_ok,t130762_ok,t130763_ok,t130764_ok]
  decide +kernel
def t92907 : CertTree := (.conflictDup 1 3 4 6)
theorem t92907_ok : checkTreeNode 12 85 11 [1,8,6,0,4,10,7,0,0,2,3] [] [] t92907 = true := by
  decide +kernel
def t92906 : CertTree := (.conflictDup 1 3 3 5)
theorem t92906_ok : checkTreeNode 12 85 11 [1,8,6,10,4,0,7,0,0,2,3] [] [] t92906 = true := by
  decide +kernel
def t92905 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t92905_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,7,0,0,2,3] [10] [] t92905 = true := by
  decide +kernel
def t92904 : CertTree := (.advance 4 6 t130760)
theorem t92904_ok : checkTreeNode 12 85 11 [1,0,6,0,4,7,9,0,8,2,3] [] [] t92904 = true := by
  dsimp only [t92904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130760_ok]
  decide +kernel
def t92903 : CertTree := (.conflictDup 4 7 7 10)
theorem t92903_ok : checkTreeNode 12 85 11 [1,0,6,0,4,7,9,8,10,2,3] [] [] t92903 = true := by
  decide +kernel
def t92902 : CertTree := (.conflictDup 2 4 5 7)
theorem t92902_ok : checkTreeNode 12 85 11 [1,0,6,10,4,7,9,8,0,2,3] [] [] t92902 = true := by
  decide +kernel
def t92901 : CertTree := (.conflictDup 0 3 6 8)
theorem t92901_ok : checkTreeNode 12 85 11 [1,10,6,0,4,7,9,8,0,2,3] [] [] t92901 = true := by
  decide +kernel
def t92900 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92900_ok : checkTreeNode 12 85 11 [1,0,6,0,4,7,9,8,0,2,3] [10] [] t92900 = true := by
  decide +kernel
def t92899 : CertTree := (.advance 4 6 t130759)
theorem t92899_ok : checkTreeNode 12 85 11 [1,9,6,0,4,7,0,8,0,2,3] [] [] t92899 = true := by
  dsimp only [t92899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130759_ok]
  decide +kernel
def t92898 : CertTree := (.conflictDup 5 7 8 11)
theorem t92898_ok : checkTreeNode 12 85 11 [1,0,6,0,4,7,8,9,10,2,3] [] [] t92898 = true := by
  decide +kernel
def t92897 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t92897_ok : checkTreeNode 12 85 11 [1,0,6,10,4,7,8,9,0,2,3] [] [] t92897 = true := by
  decide +kernel
def t92896 : CertTree := (.conflictDup 0 3 6 8)
theorem t92896_ok : checkTreeNode 12 85 11 [1,10,6,0,4,7,8,9,0,2,3] [] [] t92896 = true := by
  decide +kernel
def t92895 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92895_ok : checkTreeNode 12 85 11 [1,0,6,0,4,7,8,9,0,2,3] [10] [] t92895 = true := by
  decide +kernel
def t92894 : CertTree := (.conflictDup 0 3 8 11)
theorem t92894_ok : checkTreeNode 12 85 11 [1,8,6,0,4,7,0,0,10,2,3] [] [] t92894 = true := by
  decide +kernel
def t92893 : CertTree := (.advance 4 6 t130758)
theorem t92893_ok : checkTreeNode 12 85 11 [1,8,6,0,4,7,0,10,0,2,3] [] [] t92893 = true := by
  dsimp only [t92893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130758_ok]
  decide +kernel
def t92892 : CertTree := (.advance 4 6 t130757)
theorem t92892_ok : checkTreeNode 12 85 11 [1,8,6,0,4,7,10,0,0,2,3] [] [] t92892 = true := by
  dsimp only [t92892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130757_ok]
  decide +kernel
def t92891 : CertTree := (.conflictDup 1 3 3 5)
theorem t92891_ok : checkTreeNode 12 85 11 [1,8,6,10,4,7,0,0,0,2,3] [] [] t92891 = true := by
  decide +kernel
def t92890 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t92890_ok : checkTreeNode 12 85 11 [1,8,6,0,4,7,0,0,0,2,3] [10] [] t92890 = true := by
  decide +kernel
def t92889 : CertTree := (.dual 9999 [(714,p 0x113c631458a41842082102),(2143,p 0x113c63142908),(714,p 0x113463142908)] [])
theorem t92889_ok : checkTreeNode 12 85 11 [1,7,6,0,4,0,0,9,10,2,3] [] [] t92889 = true := by
  decide +kernel
def t92888 : CertTree := (.branch false t130753 [(3,t130754),(5,t130755),(8,t130756)])
theorem t92888_ok : checkTreeNode 12 85 11 [1,7,6,0,4,0,10,9,0,2,3] [] [] t92888 = true := by
  dsimp only [t92888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130753_ok,t130754_ok,t130755_ok,t130756_ok]
  decide +kernel
def t92887 : CertTree := (.conflictDup 0 3 4 6)
theorem t92887_ok : checkTreeNode 12 85 11 [1,7,6,0,4,10,0,9,0,2,3] [] [] t92887 = true := by
  decide +kernel
def t92886 : CertTree := (.conflictDup 0 3 3 5)
theorem t92886_ok : checkTreeNode 12 85 11 [1,7,6,10,4,0,0,9,0,2,3] [] [] t92886 = true := by
  decide +kernel
def t92885 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t92885_ok : checkTreeNode 12 85 11 [1,7,6,0,4,0,0,9,0,2,3] [10] [] t92885 = true := by
  decide +kernel
def t92884 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t92884_ok : checkTreeNode 12 85 11 [1,7,6,0,4,0,9,0,10,2,3] [] [] t92884 = true := by
  decide +kernel
def t92883 : CertTree := (.branch false t130749 [(3,t130750),(5,t130751),(8,t130752)])
theorem t92883_ok : checkTreeNode 12 85 11 [1,7,6,0,4,0,9,10,0,2,3] [] [] t92883 = true := by
  dsimp only [t92883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130749_ok,t130750_ok,t130751_ok,t130752_ok]
  decide +kernel
def t92882 : CertTree := (.conflictDup 0 3 4 6)
theorem t92882_ok : checkTreeNode 12 85 11 [1,7,6,0,4,10,9,0,0,2,3] [] [] t92882 = true := by
  decide +kernel
def t92881 : CertTree := (.conflictDup 0 3 3 5)
theorem t92881_ok : checkTreeNode 12 85 11 [1,7,6,10,4,0,9,0,0,2,3] [] [] t92881 = true := by
  decide +kernel
def t92880 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t92880_ok : checkTreeNode 12 85 11 [1,7,6,0,4,0,9,0,0,2,3] [10] [] t92880 = true := by
  decide +kernel
def t56325 : CertTree := (.branch false t92936 [(1,t92937),(3,t92938),(5,t92939),(7,t92940)])
theorem t56325_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,8,0,7,2,3] [] [] t56325 = true := by
  dsimp only [t56325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92936_ok,t92937_ok,t92938_ok,t92939_ok,t92940_ok]
  decide +kernel
def t56324 : CertTree := (.dual 9998 [(1129,p 0x88e628d1483122082),(161,p 0x88e628d14830e1882),(645,p 0x1e318a14840e1882)] [])
theorem t56324_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,8,7,9,2,3] [] [] t56324 = true := by
  decide +kernel
def t56323 : CertTree := (.branch false t92932 [(1,t92933),(3,t92934),(8,t92935)])
theorem t56323_ok : checkTreeNode 12 85 10 [1,0,6,0,4,9,8,7,0,2,3] [] [] t56323 = true := by
  dsimp only [t56323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92932_ok,t92933_ok,t92934_ok,t92935_ok]
  decide +kernel
def t56322 : CertTree := (.conflictDup 2 4 6 8)
theorem t56322_ok : checkTreeNode 12 85 10 [1,0,6,9,4,0,8,7,0,2,3] [] [] t56322 = true := by
  decide +kernel
def t56321 : CertTree := (.conflictDup 1 3 6 8)
theorem t56321_ok : checkTreeNode 12 85 10 [1,9,6,0,4,0,8,7,0,2,3] [] [] t56321 = true := by
  decide +kernel
def t56320 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t56320_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,8,7,0,2,3] [9] [] t56320 = true := by
  decide +kernel
def t56319 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t56319_ok : checkTreeNode 12 85 10 [1,0,6,0,4,8,0,7,9,2,3] [] [] t56319 = true := by
  decide +kernel
def t56318 : CertTree := (.branch false t92928 [(1,t92929),(3,t92930),(8,t92931)])
theorem t56318_ok : checkTreeNode 12 85 10 [1,0,6,0,4,8,9,7,0,2,3] [] [] t56318 = true := by
  dsimp only [t56318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92928_ok,t92929_ok,t92930_ok,t92931_ok]
  decide +kernel
def t56317 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56317_ok : checkTreeNode 12 85 10 [1,0,6,9,4,8,0,7,0,2,3] [] [] t56317 = true := by
  decide +kernel
def t56316 : CertTree := (.advance 0 2 t92927)
theorem t56316_ok : checkTreeNode 12 85 10 [1,9,6,0,4,8,0,7,0,2,3] [] [] t56316 = true := by
  dsimp only [t56316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92927_ok]
  decide +kernel
def t56315 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t56315_ok : checkTreeNode 12 85 10 [1,0,6,0,4,8,0,7,0,2,3] [9] [] t56315 = true := by
  decide +kernel
def t56314 : CertTree := (.branch false t92922 [(3,t92923),(5,t92924),(6,t92925),(8,t92926)])
theorem t56314_ok : checkTreeNode 12 85 10 [1,8,6,0,4,0,0,7,0,2,3] [] [] t56314 = true := by
  dsimp only [t56314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92922_ok,t92923_ok,t92924_ok,t92925_ok,t92926_ok]
  decide +kernel
def t56313 : CertTree := (.dual 9998 [(1129,p 0x88e628d1483122082),(161,p 0x88e628d14830e1882),(645,p 0x1e318a14840e1882)] [])
theorem t56313_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,7,9,8,2,3] [] [] t56313 = true := by
  decide +kernel
def t56312 : CertTree := (.conflictDup 4 6 8 11)
theorem t56312_ok : checkTreeNode 12 85 10 [1,0,6,0,4,9,7,0,8,2,3] [] [] t56312 = true := by
  decide +kernel
def t56311 : CertTree := (.conflictDup 3 5 8 11)
theorem t56311_ok : checkTreeNode 12 85 10 [1,0,6,9,4,0,7,0,8,2,3] [] [] t56311 = true := by
  decide +kernel
def t56310 : CertTree := (.conflictDup 0 2 8 10)
theorem t56310_ok : checkTreeNode 12 85 10 [1,9,6,0,4,0,7,0,8,2,3] [] [] t56310 = true := by
  decide +kernel
def t56309 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t56309_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,7,0,8,2,3] [9] [] t56309 = true := by
  decide +kernel
def t56308 : CertTree := (.dual 9998 [(1129,p 0x88e628d1483122082),(161,p 0x88e628d14830e1882),(645,p 0x1e318a14840e1882)] [])
theorem t56308_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,7,8,9,2,3] [] [] t56308 = true := by
  decide +kernel
def t56307 : CertTree := (.branch false t92918 [(1,t92919),(3,t92920),(8,t92921)])
theorem t56307_ok : checkTreeNode 12 85 10 [1,0,6,0,4,9,7,8,0,2,3] [] [] t56307 = true := by
  dsimp only [t56307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92918_ok,t92919_ok,t92920_ok,t92921_ok]
  decide +kernel
def t56306 : CertTree := (.conflictDup 2 4 6 8)
theorem t56306_ok : checkTreeNode 12 85 10 [1,0,6,9,4,0,7,8,0,2,3] [] [] t56306 = true := by
  decide +kernel
def t56305 : CertTree := (.conflictDup 1 3 6 8)
theorem t56305_ok : checkTreeNode 12 85 10 [1,9,6,0,4,0,7,8,0,2,3] [] [] t56305 = true := by
  decide +kernel
def t56304 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t56304_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,7,8,0,2,3] [9] [] t56304 = true := by
  decide +kernel
def t56303 : CertTree := (.branch false t92914 [(1,t92915),(3,t92916),(7,t92917)])
theorem t56303_ok : checkTreeNode 12 85 10 [1,0,6,0,4,8,7,0,9,2,3] [] [] t56303 = true := by
  dsimp only [t56303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92914_ok,t92915_ok,t92916_ok,t92917_ok]
  decide +kernel
def t56302 : CertTree := (.branch false t92910 [(1,t92911),(3,t92912),(8,t92913)])
theorem t56302_ok : checkTreeNode 12 85 10 [1,0,6,0,4,8,7,9,0,2,3] [] [] t56302 = true := by
  dsimp only [t56302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92910_ok,t92911_ok,t92912_ok,t92913_ok]
  decide +kernel
def t56301 : CertTree := (.conflictDup 2 4 5 7)
theorem t56301_ok : checkTreeNode 12 85 10 [1,0,6,9,4,8,7,0,0,2,3] [] [] t56301 = true := by
  decide +kernel
def t56300 : CertTree := (.conflictDup 1 3 5 7)
theorem t56300_ok : checkTreeNode 12 85 10 [1,9,6,0,4,8,7,0,0,2,3] [] [] t56300 = true := by
  decide +kernel
def t56299 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t56299_ok : checkTreeNode 12 85 10 [1,0,6,0,4,8,7,0,0,2,3] [9] [] t56299 = true := by
  decide +kernel
def t56298 : CertTree := (.branch false t92905 [(3,t92906),(5,t92907),(7,t92908),(8,t92909)])
theorem t56298_ok : checkTreeNode 12 85 10 [1,8,6,0,4,0,7,0,0,2,3] [] [] t56298 = true := by
  dsimp only [t56298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92905_ok,t92906_ok,t92907_ok,t92908_ok,t92909_ok]
  decide +kernel
def t56297 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t56297_ok : checkTreeNode 12 85 10 [1,0,6,0,4,7,0,9,8,2,3] [] [] t56297 = true := by
  decide +kernel
def t56296 : CertTree := (.advance 8 10 t92904)
theorem t56296_ok : checkTreeNode 12 85 10 [1,0,6,0,4,7,9,0,8,2,3] [] [] t56296 = true := by
  dsimp only [t56296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92904_ok]
  decide +kernel
def t56295 : CertTree := (.conflictDup 3 5 8 11)
theorem t56295_ok : checkTreeNode 12 85 10 [1,0,6,9,4,7,0,0,8,2,3] [] [] t56295 = true := by
  decide +kernel
def t56294 : CertTree := (.conflictDup 0 2 8 10)
theorem t56294_ok : checkTreeNode 12 85 10 [1,9,6,0,4,7,0,0,8,2,3] [] [] t56294 = true := by
  decide +kernel
def t56293 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t56293_ok : checkTreeNode 12 85 10 [1,0,6,0,4,7,0,0,8,2,3] [9] [] t56293 = true := by
  decide +kernel
def t56292 : CertTree := (.conflictDup 4 6 8 10)
theorem t56292_ok : checkTreeNode 12 85 10 [1,0,6,0,4,7,0,8,9,2,3] [] [] t56292 = true := by
  decide +kernel
def t56291 : CertTree := (.branch false t92900 [(1,t92901),(3,t92902),(8,t92903)])
theorem t56291_ok : checkTreeNode 12 85 10 [1,0,6,0,4,7,9,8,0,2,3] [] [] t56291 = true := by
  dsimp only [t56291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92900_ok,t92901_ok,t92902_ok,t92903_ok]
  decide +kernel
def t56290 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56290_ok : checkTreeNode 12 85 10 [1,0,6,9,4,7,0,8,0,2,3] [] [] t56290 = true := by
  decide +kernel
def t56289 : CertTree := (.advance 0 2 t92899)
theorem t56289_ok : checkTreeNode 12 85 10 [1,9,6,0,4,7,0,8,0,2,3] [] [] t56289 = true := by
  dsimp only [t56289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92899_ok]
  decide +kernel
def t56288 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t56288_ok : checkTreeNode 12 85 10 [1,0,6,0,4,7,0,8,0,2,3] [9] [] t56288 = true := by
  decide +kernel
def t56287 : CertTree := (.conflictDup 4 6 8 10)
theorem t56287_ok : checkTreeNode 12 85 10 [1,0,6,0,4,7,8,0,9,2,3] [] [] t56287 = true := by
  decide +kernel
def t56286 : CertTree := (.branch false t92895 [(1,t92896),(3,t92897),(8,t92898)])
theorem t56286_ok : checkTreeNode 12 85 10 [1,0,6,0,4,7,8,9,0,2,3] [] [] t56286 = true := by
  dsimp only [t56286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92895_ok,t92896_ok,t92897_ok,t92898_ok]
  decide +kernel
def t56285 : CertTree := (.conflictDup 2 4 5 7)
theorem t56285_ok : checkTreeNode 12 85 10 [1,0,6,9,4,7,8,0,0,2,3] [] [] t56285 = true := by
  decide +kernel
def t56284 : CertTree := (.conflictDup 1 3 5 7)
theorem t56284_ok : checkTreeNode 12 85 10 [1,9,6,0,4,7,8,0,0,2,3] [] [] t56284 = true := by
  decide +kernel
def t56283 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t56283_ok : checkTreeNode 12 85 10 [1,0,6,0,4,7,8,0,0,2,3] [9] [] t56283 = true := by
  decide +kernel
def t56282 : CertTree := (.branch false t92890 [(3,t92891),(6,t92892),(7,t92893),(8,t92894)])
theorem t56282_ok : checkTreeNode 12 85 10 [1,8,6,0,4,7,0,0,0,2,3] [] [] t56282 = true := by
  dsimp only [t56282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92890_ok,t92891_ok,t92892_ok,t92893_ok,t92894_ok]
  decide +kernel
def t56281 : CertTree := (.conflictDup 0 3 8 11)
theorem t56281_ok : checkTreeNode 12 85 10 [1,7,6,0,4,0,0,0,9,2,3] [] [] t56281 = true := by
  decide +kernel
def t56280 : CertTree := (.branch false t92885 [(3,t92886),(5,t92887),(6,t92888),(8,t92889)])
theorem t56280_ok : checkTreeNode 12 85 10 [1,7,6,0,4,0,0,9,0,2,3] [] [] t56280 = true := by
  dsimp only [t56280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92885_ok,t92886_ok,t92887_ok,t92888_ok,t92889_ok]
  decide +kernel
def t56279 : CertTree := (.branch false t92880 [(3,t92881),(5,t92882),(7,t92883),(8,t92884)])
theorem t56279_ok : checkTreeNode 12 85 10 [1,7,6,0,4,0,9,0,0,2,3] [] [] t56279 = true := by
  dsimp only [t56279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92880_ok,t92881_ok,t92882_ok,t92883_ok,t92884_ok]
  decide +kernel
def t56278 : CertTree := (.conflictDup 1 3 4 6)
theorem t56278_ok : checkTreeNode 12 85 10 [1,7,6,0,4,9,0,0,0,2,3] [] [] t56278 = true := by
  decide +kernel
def t56277 : CertTree := (.conflictDup 1 3 3 5)
theorem t56277_ok : checkTreeNode 12 85 10 [1,7,6,9,4,0,0,0,0,2,3] [] [] t56277 = true := by
  decide +kernel
def t56276 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t56276_ok : checkTreeNode 12 85 10 [1,7,6,0,4,0,0,0,0,2,3] [9] [] t56276 = true := by
  decide +kernel
def t30123 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t30123_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,0,8,7,2,3] [] [] t30123 = true := by
  decide +kernel
def t30122 : CertTree := (.advance 8 10 t56325)
theorem t30122_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,8,0,7,2,3] [] [] t30122 = true := by
  dsimp only [t30122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56325_ok]
  decide +kernel
def t30121 : CertTree := (.conflictDup 4 6 8 11)
theorem t30121_ok : checkTreeNode 12 85 9 [1,0,6,0,4,8,0,0,7,2,3] [] [] t30121 = true := by
  decide +kernel
def t30120 : CertTree := (.conflictDup 3 5 8 11)
theorem t30120_ok : checkTreeNode 12 85 9 [1,0,6,8,4,0,0,0,7,2,3] [] [] t30120 = true := by
  decide +kernel
def t30119 : CertTree := (.conflictDup 0 2 8 10)
theorem t30119_ok : checkTreeNode 12 85 9 [1,8,6,0,4,0,0,0,7,2,3] [] [] t30119 = true := by
  decide +kernel
def t30118 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t30118_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,0,0,7,2,3] [8] [] t30118 = true := by
  decide +kernel
def t30117 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t30117_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,0,7,8,2,3] [] [] t30117 = true := by
  decide +kernel
def t30116 : CertTree := (.branch false t56320 [(1,t56321),(3,t56322),(5,t56323),(8,t56324)])
theorem t30116_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,8,7,0,2,3] [] [] t30116 = true := by
  dsimp only [t30116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56320_ok,t56321_ok,t56322_ok,t56323_ok,t56324_ok]
  decide +kernel
def t30115 : CertTree := (.branch false t56315 [(1,t56316),(3,t56317),(6,t56318),(8,t56319)])
theorem t30115_ok : checkTreeNode 12 85 9 [1,0,6,0,4,8,0,7,0,2,3] [] [] t30115 = true := by
  dsimp only [t30115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56315_ok,t56316_ok,t56317_ok,t56318_ok,t56319_ok]
  decide +kernel
def t30114 : CertTree := (.dual 10000 [(114,p 0xb9694174c8314398818c3162882),(454,p 0xb969417448314398818c3162882),(227,p 0xb969417447314318818c3162882),(455,p 0xb969411447314318818c3162882)] [])
theorem t30114_ok : checkTreeNode 12 85 9 [1,0,6,8,4,0,0,7,0,2,3] [] [] t30114 = true := by
  decide +kernel
def t30113 : CertTree := (.advance 0 2 t56314)
theorem t30113_ok : checkTreeNode 12 85 9 [1,8,6,0,4,0,0,7,0,2,3] [] [] t30113 = true := by
  dsimp only [t30113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56314_ok]
  decide +kernel
def t30112 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t30112_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,0,7,0,2,3] [8] [] t30112 = true := by
  decide +kernel
def t30111 : CertTree := (.branch false t56309 [(1,t56310),(3,t56311),(5,t56312),(7,t56313)])
theorem t30111_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,7,0,8,2,3] [] [] t30111 = true := by
  dsimp only [t30111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56309_ok,t56310_ok,t56311_ok,t56312_ok,t56313_ok]
  decide +kernel
def t30110 : CertTree := (.branch false t56304 [(1,t56305),(3,t56306),(5,t56307),(8,t56308)])
theorem t30110_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,7,8,0,2,3] [] [] t30110 = true := by
  dsimp only [t30110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56304_ok,t56305_ok,t56306_ok,t56307_ok,t56308_ok]
  decide +kernel
def t30109 : CertTree := (.branch false t56299 [(1,t56300),(3,t56301),(7,t56302),(8,t56303)])
theorem t30109_ok : checkTreeNode 12 85 9 [1,0,6,0,4,8,7,0,0,2,3] [] [] t30109 = true := by
  dsimp only [t30109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56299_ok,t56300_ok,t56301_ok,t56302_ok,t56303_ok]
  decide +kernel
def t30108 : CertTree := (.dual 10000 [(833,p 0xbae5a0e448314398818c3162882),(834,p 0x2e890838f18c50e1882)] [])
theorem t30108_ok : checkTreeNode 12 85 9 [1,0,6,8,4,0,7,0,0,2,3] [] [] t30108 = true := by
  decide +kernel
def t30107 : CertTree := (.advance 0 2 t56298)
theorem t30107_ok : checkTreeNode 12 85 9 [1,8,6,0,4,0,7,0,0,2,3] [] [] t30107 = true := by
  dsimp only [t30107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56298_ok]
  decide +kernel
def t30106 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t30106_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,7,0,0,2,3] [8] [] t30106 = true := by
  decide +kernel
def t30105 : CertTree := (.branch false t56293 [(1,t56294),(3,t56295),(6,t56296),(7,t56297)])
theorem t30105_ok : checkTreeNode 12 85 9 [1,0,6,0,4,7,0,0,8,2,3] [] [] t30105 = true := by
  dsimp only [t30105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56293_ok,t56294_ok,t56295_ok,t56296_ok,t56297_ok]
  decide +kernel
def t30104 : CertTree := (.branch false t56288 [(1,t56289),(3,t56290),(6,t56291),(8,t56292)])
theorem t30104_ok : checkTreeNode 12 85 9 [1,0,6,0,4,7,0,8,0,2,3] [] [] t30104 = true := by
  dsimp only [t30104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56288_ok,t56289_ok,t56290_ok,t56291_ok,t56292_ok]
  decide +kernel
def t30103 : CertTree := (.branch false t56283 [(1,t56284),(3,t56285),(7,t56286),(8,t56287)])
theorem t30103_ok : checkTreeNode 12 85 9 [1,0,6,0,4,7,8,0,0,2,3] [] [] t30103 = true := by
  dsimp only [t30103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56283_ok,t56284_ok,t56285_ok,t56286_ok,t56287_ok]
  decide +kernel
def t30102 : CertTree := (.dual 10000 [(769,p 0x2eba641cc20e5122082),(385,p 0x2eba241cc1ce5122082),(384,p 0x2e8a241cc1ce50e1882),(385,p 0x1744f1ce60e1882)] [])
theorem t30102_ok : checkTreeNode 12 85 9 [1,0,6,8,4,7,0,0,0,2,3] [] [] t30102 = true := by
  decide +kernel
def t30101 : CertTree := (.advance 0 2 t56282)
theorem t30101_ok : checkTreeNode 12 85 9 [1,8,6,0,4,7,0,0,0,2,3] [] [] t30101 = true := by
  dsimp only [t30101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56282_ok]
  decide +kernel
def t30100 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t30100_ok : checkTreeNode 12 85 9 [1,0,6,0,4,7,0,0,0,2,3] [8] [] t30100 = true := by
  decide +kernel
def t30099 : CertTree := (.branch false t56276 [(3,t56277),(5,t56278),(6,t56279),(7,t56280),(8,t56281)])
theorem t30099_ok : checkTreeNode 12 85 9 [1,7,6,0,4,0,0,0,0,2,3] [] [] t30099 = true := by
  dsimp only [t30099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56276_ok,t56277_ok,t56278_ok,t56279_ok,t56280_ok,t56281_ok]
  decide +kernel
def t15256 : CertTree := (.branch false t30118 [(1,t30119),(3,t30120),(5,t30121),(6,t30122),(7,t30123)])
theorem t15256_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,0,0,7,2,3] [] [] t15256 = true := by
  dsimp only [t15256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30118_ok,t30119_ok,t30120_ok,t30121_ok,t30122_ok,t30123_ok]
  decide +kernel
def t15255 : CertTree := (.branch false t30112 [(1,t30113),(3,t30114),(5,t30115),(6,t30116),(8,t30117)])
theorem t15255_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,0,7,0,2,3] [] [] t15255 = true := by
  dsimp only [t15255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30112_ok,t30113_ok,t30114_ok,t30115_ok,t30116_ok,t30117_ok]
  decide +kernel
def t15254 : CertTree := (.branch false t30106 [(1,t30107),(3,t30108),(5,t30109),(7,t30110),(8,t30111)])
theorem t15254_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,7,0,0,2,3] [] [] t15254 = true := by
  dsimp only [t15254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30106_ok,t30107_ok,t30108_ok,t30109_ok,t30110_ok,t30111_ok]
  decide +kernel
def t15253 : CertTree := (.branch false t30100 [(1,t30101),(3,t30102),(6,t30103),(7,t30104),(8,t30105)])
theorem t15253_ok : checkTreeNode 12 85 8 [1,0,6,0,4,7,0,0,0,2,3] [] [] t15253 = true := by
  dsimp only [t15253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30100_ok,t30101_ok,t30102_ok,t30103_ok,t30104_ok,t30105_ok]
  decide +kernel
def t15252 : CertTree := (.dual 10001 [(156,p 0x175d744831439881cc3162882),(313,p 0x175d744731439881cc3162882),(312,p 0x175d5447314398818c3162882),(157,p 0x175d5447314318818c3162882),(156,p 0x175d3447314318818c3162882),(156,p 0x175d13c7314318818c3162882)] [])
theorem t15252_ok : checkTreeNode 12 85 8 [1,0,6,7,4,0,0,0,0,2,3] [] [] t15252 = true := by
  decide +kernel
def t15251 : CertTree := (.advance 0 2 t30099)
theorem t15251_ok : checkTreeNode 12 85 8 [1,7,6,0,4,0,0,0,0,2,3] [] [] t15251 = true := by
  dsimp only [t15251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30099_ok]
  decide +kernel
def t15250 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t15250_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,0,0,0,2,3] [7] [] t15250 = true := by
  decide +kernel
def t7163 : CertTree := (.branch false t15250 [(1,t15251),(3,t15252),(5,t15253),(6,t15254),(7,t15255),(8,t15256)])
theorem t7163_ok : checkTreeNode 12 85 7 [1,0,6,0,4,0,0,0,0,2,3] [] [] t7163 = true := by
  dsimp only [t7163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15250_ok,t15251_ok,t15252_ok,t15253_ok,t15254_ok,t15255_ok,t15256_ok]
  decide +kernel
end Pure12L85
