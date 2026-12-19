import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210927 : CertTree := (.conflictDup 0 3 8 11)
theorem t210927_ok : checkTreeNode 12 85 18 [1,2,17,10,5,8,6,12,9,7,4] [] [] t210927 = true := by
  decide +kernel
def t210926 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210926_ok : checkTreeNode 12 85 18 [1,2,0,10,5,8,6,12,9,7,4] [17] [] t210926 = true := by
  decide +kernel
def t210220 : CertTree := (.branch false t210926 [(2,t210927)])
theorem t210220_ok : checkTreeNode 12 85 17 [1,2,0,10,5,8,6,12,9,7,4] [] [] t210220 = true := by
  dsimp only [t210220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210926_ok,t210927_ok]
  decide +kernel
def t208186 : CertTree := (.advance 8 10 t210220)
theorem t208186_ok : checkTreeNode 12 85 16 [1,2,0,10,5,8,6,12,9,7,4] [] [] t208186 = true := by
  dsimp only [t208186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210220_ok]
  decide +kernel
def t201767 : CertTree := (.advance 3 5 t208186)
theorem t201767_ok : checkTreeNode 12 85 15 [1,2,0,10,5,8,6,12,9,7,4] [] [] t201767 = true := by
  dsimp only [t201767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208186_ok]
  decide +kernel
def t201766 : CertTree := (.conflictDup 5 7 8 11)
theorem t201766_ok : checkTreeNode 12 85 15 [1,2,8,0,5,14,6,12,7,9,4] [] [] t201766 = true := by
  decide +kernel
def t201765 : CertTree := (.conflictDup 3 5 7 9)
theorem t201765_ok : checkTreeNode 12 85 15 [1,2,8,14,5,0,6,12,7,9,4] [] [] t201765 = true := by
  decide +kernel
def t201764 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t201764_ok : checkTreeNode 12 85 15 [1,2,8,0,5,0,6,12,7,9,4] [14] [] t201764 = true := by
  decide +kernel
def t201763 : CertTree := (.conflictDup 6 8 8 11)
theorem t201763_ok : checkTreeNode 12 85 15 [1,2,8,0,5,12,6,14,7,9,4] [] [] t201763 = true := by
  decide +kernel
def t201762 : CertTree := (.dual 3 [(1,p 0x26420e)] [])
theorem t201762_ok : checkTreeNode 12 85 15 [1,2,8,14,5,12,6,0,7,9,4] [] [] t201762 = true := by
  decide +kernel
def t201761 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t201761_ok : checkTreeNode 12 85 15 [1,2,8,0,5,12,6,0,7,9,4] [14] [] t201761 = true := by
  decide +kernel
def t186976 : CertTree := (.advance 5 7 t201767)
theorem t186976_ok : checkTreeNode 12 85 14 [1,2,0,10,5,8,6,12,9,7,4] [] [] t186976 = true := by
  dsimp only [t186976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201767_ok]
  decide +kernel
def t186975 : CertTree := (.branch false t201764 [(3,t201765),(5,t201766)])
theorem t186975_ok : checkTreeNode 12 85 14 [1,2,8,0,5,0,6,12,7,9,4] [] [] t186975 = true := by
  dsimp only [t186975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201764_ok,t201765_ok,t201766_ok]
  decide +kernel
def t186974 : CertTree := (.branch false t201761 [(3,t201762),(7,t201763)])
theorem t186974_ok : checkTreeNode 12 85 14 [1,2,8,0,5,12,6,0,7,9,4] [] [] t186974 = true := by
  dsimp only [t186974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201761_ok,t201762_ok,t201763_ok]
  decide +kernel
def t186973 : CertTree := (.conflictDup 6 8 8 10)
theorem t186973_ok : checkTreeNode 12 85 14 [1,2,8,0,5,9,6,13,7,12,4] [] [] t186973 = true := by
  decide +kernel
def t186972 : CertTree := (.conflictDup 1 4 8 11)
theorem t186972_ok : checkTreeNode 12 85 14 [1,2,8,13,5,9,6,0,7,12,4] [] [] t186972 = true := by
  decide +kernel
def t186971 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t186971_ok : checkTreeNode 12 85 14 [1,2,8,0,5,9,6,0,7,12,4] [13] [] t186971 = true := by
  decide +kernel
def t186970 : CertTree := (.conflictDup 4 7 8 10)
theorem t186970_ok : checkTreeNode 12 85 14 [1,2,8,0,5,9,6,12,7,13,4] [] [] t186970 = true := by
  decide +kernel
def t186969 : CertTree := (.conflictDup 3 5 6 8)
theorem t186969_ok : checkTreeNode 12 85 14 [1,2,8,13,5,9,6,12,7,0,4] [] [] t186969 = true := by
  decide +kernel
def t186968 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t186968_ok : checkTreeNode 12 85 14 [1,2,8,0,5,9,6,12,7,0,4] [13] [] t186968 = true := by
  decide +kernel
def t158792 : CertTree := (.conflictDup 5 7 7 9)
theorem t158792_ok : checkTreeNode 12 85 13 [1,2,0,9,5,12,6,10,8,7,4] [] [] t158792 = true := by
  decide +kernel
def t158791 : CertTree := (.conflictDup 0 3 8 10)
theorem t158791_ok : checkTreeNode 12 85 13 [1,2,12,9,5,0,6,10,8,7,4] [] [] t158791 = true := by
  decide +kernel
def t158790 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158790_ok : checkTreeNode 12 85 13 [1,2,0,9,5,0,6,10,8,7,4] [12] [] t158790 = true := by
  decide +kernel
def t158789 : CertTree := (.advance 4 6 t186976)
theorem t158789_ok : checkTreeNode 12 85 13 [1,2,0,10,5,8,6,12,9,7,4] [] [] t158789 = true := by
  dsimp only [t158789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186976_ok]
  decide +kernel
def t158788 : CertTree := (.conflictDup 1 3 5 7)
theorem t158788_ok : checkTreeNode 12 85 13 [1,2,12,10,5,8,6,0,9,7,4] [] [] t158788 = true := by
  decide +kernel
def t158787 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158787_ok : checkTreeNode 12 85 13 [1,2,0,10,5,8,6,0,9,7,4] [12] [] t158787 = true := by
  decide +kernel
def t158786 : CertTree := (.conflictDup 4 6 8 10)
theorem t158786_ok : checkTreeNode 12 85 13 [1,2,0,8,5,12,6,9,10,7,4] [] [] t158786 = true := by
  decide +kernel
def t158785 : CertTree := (.conflictDup 2 5 6 9)
theorem t158785_ok : checkTreeNode 12 85 13 [1,2,12,8,5,0,6,9,10,7,4] [] [] t158785 = true := by
  decide +kernel
def t158784 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158784_ok : checkTreeNode 12 85 13 [1,2,0,8,5,0,6,9,10,7,4] [12] [] t158784 = true := by
  decide +kernel
def t158783 : CertTree := (.conflictDup 3 6 7 9)
theorem t158783_ok : checkTreeNode 12 85 13 [1,2,0,8,5,9,6,12,10,7,4] [] [] t158783 = true := by
  decide +kernel
def t158782 : CertTree := (.conflictDup 0 3 5 7)
theorem t158782_ok : checkTreeNode 12 85 13 [1,2,12,8,5,9,6,0,10,7,4] [] [] t158782 = true := by
  decide +kernel
def t158781 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158781_ok : checkTreeNode 12 85 13 [1,2,0,8,5,9,6,0,10,7,4] [12] [] t158781 = true := by
  decide +kernel
def t158780 : CertTree := (.conflictDup 3 6 7 9)
theorem t158780_ok : checkTreeNode 12 85 13 [1,2,0,8,5,9,6,10,12,7,4] [] [] t158780 = true := by
  decide +kernel
def t158779 : CertTree := (.conflictDup 2 5 5 8)
theorem t158779_ok : checkTreeNode 12 85 13 [1,2,12,8,5,9,6,10,0,7,4] [] [] t158779 = true := by
  decide +kernel
def t158778 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158778_ok : checkTreeNode 12 85 13 [1,2,0,8,5,9,6,10,0,7,4] [12] [] t158778 = true := by
  decide +kernel
def t158777 : CertTree := (.advance 9 11 t186975)
theorem t158777_ok : checkTreeNode 12 85 13 [1,2,8,0,5,0,6,12,7,9,4] [] [] t158777 = true := by
  dsimp only [t158777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186975_ok]
  decide +kernel
def t158776 : CertTree := (.advance 9 11 t186974)
theorem t158776_ok : checkTreeNode 12 85 13 [1,2,8,0,5,12,6,0,7,9,4] [] [] t158776 = true := by
  dsimp only [t158776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186974_ok]
  decide +kernel
def t158775 : CertTree := (.conflictDup 2 4 8 11)
theorem t158775_ok : checkTreeNode 12 85 13 [1,2,8,12,5,0,6,0,7,9,4] [] [] t158775 = true := by
  decide +kernel
def t158774 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t158774_ok : checkTreeNode 12 85 13 [1,2,8,0,5,0,6,0,7,9,4] [12] [] t158774 = true := by
  decide +kernel
def t158773 : CertTree := (.branch false t186971 [(3,t186972),(7,t186973)])
theorem t158773_ok : checkTreeNode 12 85 13 [1,2,8,0,5,9,6,0,7,12,4] [] [] t158773 = true := by
  dsimp only [t158773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186971_ok,t186972_ok,t186973_ok]
  decide +kernel
def t158772 : CertTree := (.branch false t186968 [(3,t186969),(9,t186970)])
theorem t158772_ok : checkTreeNode 12 85 13 [1,2,8,0,5,9,6,12,7,0,4] [] [] t158772 = true := by
  dsimp only [t158772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186968_ok,t186969_ok,t186970_ok]
  decide +kernel
def t158771 : CertTree := (.conflictDup 2 4 4 7)
theorem t158771_ok : checkTreeNode 12 85 13 [1,2,8,12,5,9,6,0,7,0,4] [] [] t158771 = true := by
  decide +kernel
def t158770 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t158770_ok : checkTreeNode 12 85 13 [1,2,8,0,5,9,6,0,7,0,4] [12] [] t158770 = true := by
  decide +kernel
def t119578 : CertTree := (.branch false t158790 [(2,t158791),(5,t158792)])
theorem t119578_ok : checkTreeNode 12 85 12 [1,2,0,9,5,0,6,10,8,7,4] [] [] t119578 = true := by
  dsimp only [t119578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158790_ok,t158791_ok,t158792_ok]
  decide +kernel
def t119577 : CertTree := (.branch false t158787 [(2,t158788),(7,t158789)])
theorem t119577_ok : checkTreeNode 12 85 12 [1,2,0,10,5,8,6,0,9,7,4] [] [] t119577 = true := by
  dsimp only [t119577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158787_ok,t158788_ok,t158789_ok]
  decide +kernel
def t119576 : CertTree := (.branch false t158784 [(2,t158785),(5,t158786)])
theorem t119576_ok : checkTreeNode 12 85 12 [1,2,0,8,5,0,6,9,10,7,4] [] [] t119576 = true := by
  dsimp only [t119576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158784_ok,t158785_ok,t158786_ok]
  decide +kernel
def t119575 : CertTree := (.branch false t158781 [(2,t158782),(7,t158783)])
theorem t119575_ok : checkTreeNode 12 85 12 [1,2,0,8,5,9,6,0,10,7,4] [] [] t119575 = true := by
  dsimp only [t119575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158781_ok,t158782_ok,t158783_ok]
  decide +kernel
def t119574 : CertTree := (.branch false t158778 [(2,t158779),(8,t158780)])
theorem t119574_ok : checkTreeNode 12 85 12 [1,2,0,8,5,9,6,10,0,7,4] [] [] t119574 = true := by
  dsimp only [t119574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158778_ok,t158779_ok,t158780_ok]
  decide +kernel
def t119573 : CertTree := (.branch false t158774 [(3,t158775),(5,t158776),(7,t158777)])
theorem t119573_ok : checkTreeNode 12 85 12 [1,2,8,0,5,0,6,0,7,9,4] [] [] t119573 = true := by
  dsimp only [t119573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158774_ok,t158775_ok,t158776_ok,t158777_ok]
  decide +kernel
def t119572 : CertTree := (.branch false t158770 [(3,t158771),(7,t158772),(9,t158773)])
theorem t119572_ok : checkTreeNode 12 85 12 [1,2,8,0,5,9,6,0,7,0,4] [] [] t119572 = true := by
  dsimp only [t119572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158770_ok,t158771_ok,t158772_ok,t158773_ok]
  decide +kernel
def t81869 : CertTree := (.advance 9 11 t119578)
theorem t81869_ok : checkTreeNode 12 85 11 [1,2,0,9,5,0,6,10,8,7,4] [] [] t81869 = true := by
  dsimp only [t81869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119578_ok]
  decide +kernel
def t81868 : CertTree := (.conflictDup 4 6 8 10)
theorem t81868_ok : checkTreeNode 12 85 11 [1,2,0,9,5,10,6,0,8,7,4] [] [] t81868 = true := by
  decide +kernel
def t81867 : CertTree := (.conflictDup 2 4 8 11)
theorem t81867_ok : checkTreeNode 12 85 11 [1,2,10,9,5,0,6,0,8,7,4] [] [] t81867 = true := by
  decide +kernel
def t81866 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81866_ok : checkTreeNode 12 85 11 [1,2,0,9,5,0,6,0,8,7,4] [10] [] t81866 = true := by
  decide +kernel
def t81865 : CertTree := (.conflictDup 5 7 8 10)
theorem t81865_ok : checkTreeNode 12 85 11 [1,2,0,0,5,10,6,8,9,7,4] [] [] t81865 = true := by
  decide +kernel
def t81864 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t81864_ok : checkTreeNode 12 85 11 [1,2,0,10,5,0,6,8,9,7,4] [] [] t81864 = true := by
  decide +kernel
def t81863 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t81863_ok : checkTreeNode 12 85 11 [1,2,10,0,5,0,6,8,9,7,4] [] [] t81863 = true := by
  decide +kernel
def t81862 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t81862_ok : checkTreeNode 12 85 11 [1,2,0,0,5,0,6,8,9,7,4] [10] [] t81862 = true := by
  decide +kernel
def t81861 : CertTree := (.conflictDup 6 8 8 10)
theorem t81861_ok : checkTreeNode 12 85 11 [1,2,0,0,5,8,6,10,9,7,4] [] [] t81861 = true := by
  decide +kernel
def t81860 : CertTree := (.advance 9 11 t119577)
theorem t81860_ok : checkTreeNode 12 85 11 [1,2,0,10,5,8,6,0,9,7,4] [] [] t81860 = true := by
  dsimp only [t81860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119577_ok]
  decide +kernel
def t81859 : CertTree := (.conflictDup 0 3 4 6)
theorem t81859_ok : checkTreeNode 12 85 11 [1,2,10,0,5,8,6,0,9,7,4] [] [] t81859 = true := by
  decide +kernel
def t81858 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t81858_ok : checkTreeNode 12 85 11 [1,2,0,0,5,8,6,0,9,7,4] [10] [] t81858 = true := by
  decide +kernel
def t81857 : CertTree := (.conflictDup 4 7 7 9)
theorem t81857_ok : checkTreeNode 12 85 11 [1,2,0,0,5,8,6,9,10,7,4] [] [] t81857 = true := by
  decide +kernel
def t81856 : CertTree := (.conflictDup 3 5 6 8)
theorem t81856_ok : checkTreeNode 12 85 11 [1,2,0,10,5,8,6,9,0,7,4] [] [] t81856 = true := by
  decide +kernel
def t81855 : CertTree := (.conflictDup 0 3 4 6)
theorem t81855_ok : checkTreeNode 12 85 11 [1,2,10,0,5,8,6,9,0,7,4] [] [] t81855 = true := by
  decide +kernel
def t81854 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t81854_ok : checkTreeNode 12 85 11 [1,2,0,0,5,8,6,9,0,7,4] [10] [] t81854 = true := by
  decide +kernel
def t81853 : CertTree := (.conflictDup 6 8 8 10)
theorem t81853_ok : checkTreeNode 12 85 11 [1,2,0,8,5,0,6,10,9,7,4] [] [] t81853 = true := by
  decide +kernel
def t81852 : CertTree := (.conflictDup 5 7 8 10)
theorem t81852_ok : checkTreeNode 12 85 11 [1,2,0,8,5,10,6,0,9,7,4] [] [] t81852 = true := by
  decide +kernel
def t81851 : CertTree := (.conflictDup 1 4 8 11)
theorem t81851_ok : checkTreeNode 12 85 11 [1,2,10,8,5,0,6,0,9,7,4] [] [] t81851 = true := by
  decide +kernel
def t81850 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81850_ok : checkTreeNode 12 85 11 [1,2,0,8,5,0,6,0,9,7,4] [10] [] t81850 = true := by
  decide +kernel
def t81849 : CertTree := (.advance 9 11 t119576)
theorem t81849_ok : checkTreeNode 12 85 11 [1,2,0,8,5,0,6,9,10,7,4] [] [] t81849 = true := by
  dsimp only [t81849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119576_ok]
  decide +kernel
def t81848 : CertTree := (.conflictDup 4 6 6 8)
theorem t81848_ok : checkTreeNode 12 85 11 [1,2,0,8,5,10,6,9,0,7,4] [] [] t81848 = true := by
  decide +kernel
def t81847 : CertTree := (.conflictDup 0 3 3 5)
theorem t81847_ok : checkTreeNode 12 85 11 [1,2,10,8,5,0,6,9,0,7,4] [] [] t81847 = true := by
  decide +kernel
def t81846 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t81846_ok : checkTreeNode 12 85 11 [1,2,0,8,5,0,6,9,0,7,4] [10] [] t81846 = true := by
  decide +kernel
def t81845 : CertTree := (.advance 9 11 t119575)
theorem t81845_ok : checkTreeNode 12 85 11 [1,2,0,8,5,9,6,0,10,7,4] [] [] t81845 = true := by
  dsimp only [t81845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119575_ok]
  decide +kernel
def t81844 : CertTree := (.advance 9 11 t119574)
theorem t81844_ok : checkTreeNode 12 85 11 [1,2,0,8,5,9,6,10,0,7,4] [] [] t81844 = true := by
  dsimp only [t81844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119574_ok]
  decide +kernel
def t81843 : CertTree := (.conflictDup 1 4 4 7)
theorem t81843_ok : checkTreeNode 12 85 11 [1,2,10,8,5,9,6,0,0,7,4] [] [] t81843 = true := by
  decide +kernel
def t81842 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t81842_ok : checkTreeNode 12 85 11 [1,2,0,8,5,9,6,0,0,7,4] [10] [] t81842 = true := by
  decide +kernel
def t81841 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t81841_ok : checkTreeNode 12 85 11 [1,2,0,9,5,0,6,10,7,8,4] [] [] t81841 = true := by
  decide +kernel
def t81840 : CertTree := (.conflictDup 4 6 8 10)
theorem t81840_ok : checkTreeNode 12 85 11 [1,2,0,9,5,10,6,0,7,8,4] [] [] t81840 = true := by
  decide +kernel
def t81839 : CertTree := (.conflictDup 1 3 9 11)
theorem t81839_ok : checkTreeNode 12 85 11 [1,2,10,9,5,0,6,0,7,8,4] [] [] t81839 = true := by
  decide +kernel
def t81838 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81838_ok : checkTreeNode 12 85 11 [1,2,0,9,5,0,6,0,7,8,4] [10] [] t81838 = true := by
  decide +kernel
def t81837 : CertTree := (.conflictDup 5 7 9 11)
theorem t81837_ok : checkTreeNode 12 85 11 [1,2,9,0,5,8,6,0,7,10,4] [] [] t81837 = true := by
  decide +kernel
def t81836 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t81836_ok : checkTreeNode 12 85 11 [1,2,9,0,5,8,6,10,7,0,4] [] [] t81836 = true := by
  decide +kernel
def t81835 : CertTree := (.conflictDup 2 4 4 7)
theorem t81835_ok : checkTreeNode 12 85 11 [1,2,9,10,5,8,6,0,7,0,4] [] [] t81835 = true := by
  decide +kernel
def t81834 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t81834_ok : checkTreeNode 12 85 11 [1,2,9,0,5,8,6,0,7,0,4] [10] [] t81834 = true := by
  decide +kernel
def t81833 : CertTree := (.conflictDup 4 6 9 11)
theorem t81833_ok : checkTreeNode 12 85 11 [1,2,0,8,5,9,6,0,7,10,4] [] [] t81833 = true := by
  decide +kernel
def t81832 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t81832_ok : checkTreeNode 12 85 11 [1,2,0,8,5,9,6,10,7,0,4] [] [] t81832 = true := by
  decide +kernel
def t81831 : CertTree := (.conflictDup 1 4 4 7)
theorem t81831_ok : checkTreeNode 12 85 11 [1,2,10,8,5,9,6,0,7,0,4] [] [] t81831 = true := by
  decide +kernel
def t81830 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t81830_ok : checkTreeNode 12 85 11 [1,2,0,8,5,9,6,0,7,0,4] [10] [] t81830 = true := by
  decide +kernel
def t81829 : CertTree := (.advance 0 3 t119573)
theorem t81829_ok : checkTreeNode 12 85 11 [1,2,8,0,5,0,6,0,7,9,4] [] [] t81829 = true := by
  dsimp only [t81829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119573_ok]
  decide +kernel
def t81828 : CertTree := (.advance 0 3 t119572)
theorem t81828_ok : checkTreeNode 12 85 11 [1,2,8,0,5,9,6,0,7,0,4] [] [] t81828 = true := by
  dsimp only [t81828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119572_ok]
  decide +kernel
def t81827 : CertTree := (.conflictDup 4 7 8 11)
theorem t81827_ok : checkTreeNode 12 85 11 [1,2,0,0,5,10,6,7,9,8,4] [] [] t81827 = true := by
  decide +kernel
def t81826 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t81826_ok : checkTreeNode 12 85 11 [1,2,0,10,5,0,6,7,9,8,4] [] [] t81826 = true := by
  decide +kernel
def t81825 : CertTree := (.conflictDup 1 3 9 11)
theorem t81825_ok : checkTreeNode 12 85 11 [1,2,10,0,5,0,6,7,9,8,4] [] [] t81825 = true := by
  decide +kernel
def t81824 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t81824_ok : checkTreeNode 12 85 11 [1,2,0,0,5,0,6,7,9,8,4] [10] [] t81824 = true := by
  decide +kernel
def t81823 : CertTree := (.conflictDup 5 8 8 11)
theorem t81823_ok : checkTreeNode 12 85 11 [1,2,0,0,5,9,6,7,10,8,4] [] [] t81823 = true := by
  decide +kernel
def t81822 : CertTree := (.conflictDup 3 5 5 7)
theorem t81822_ok : checkTreeNode 12 85 11 [1,2,0,10,5,9,6,7,0,8,4] [] [] t81822 = true := by
  decide +kernel
def t81821 : CertTree := (.conflictDup 1 3 9 11)
theorem t81821_ok : checkTreeNode 12 85 11 [1,2,10,0,5,9,6,7,0,8,4] [] [] t81821 = true := by
  decide +kernel
def t81820 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t81820_ok : checkTreeNode 12 85 11 [1,2,0,0,5,9,6,7,0,8,4] [10] [] t81820 = true := by
  decide +kernel
def t81819 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t81819_ok : checkTreeNode 12 85 11 [1,2,0,7,5,0,6,10,8,9,4] [] [] t81819 = true := by
  decide +kernel
def t81818 : CertTree := (.conflictDup 4 7 8 11)
theorem t81818_ok : checkTreeNode 12 85 11 [1,2,0,7,5,10,6,0,8,9,4] [] [] t81818 = true := by
  decide +kernel
def t81817 : CertTree := (.conflictDup 0 3 9 11)
theorem t81817_ok : checkTreeNode 12 85 11 [1,2,10,7,5,0,6,0,8,9,4] [] [] t81817 = true := by
  decide +kernel
def t81816 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81816_ok : checkTreeNode 12 85 11 [1,2,0,7,5,0,6,0,8,9,4] [10] [] t81816 = true := by
  decide +kernel
def t46043 : CertTree := (.conflictDup 6 8 8 10)
theorem t46043_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,6,9,8,7,4] [] [] t46043 = true := by
  decide +kernel
def t46042 : CertTree := (.conflictDup 5 7 8 10)
theorem t46042_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,6,0,8,7,4] [] [] t46042 = true := by
  decide +kernel
def t46041 : CertTree := (.branch false t81866 [(2,t81867),(5,t81868),(7,t81869)])
theorem t46041_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,6,0,8,7,4] [] [] t46041 = true := by
  dsimp only [t46041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81866_ok,t81867_ok,t81868_ok,t81869_ok]
  decide +kernel
def t46040 : CertTree := (.conflictDup 1 3 9 11)
theorem t46040_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,6,0,8,7,4] [] [] t46040 = true := by
  decide +kernel
def t46039 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t46039_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,6,0,8,7,4] [9] [] t46039 = true := by
  decide +kernel
def t46038 : CertTree := (.branch false t81862 [(2,t81863),(3,t81864),(5,t81865)])
theorem t46038_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,6,8,9,7,4] [] [] t46038 = true := by
  dsimp only [t46038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81862_ok,t81863_ok,t81864_ok,t81865_ok]
  decide +kernel
def t46037 : CertTree := (.conflictDup 4 6 6 8)
theorem t46037_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,6,8,0,7,4] [] [] t46037 = true := by
  decide +kernel
def t46036 : CertTree := (.conflictDup 3 5 6 8)
theorem t46036_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,6,8,0,7,4] [] [] t46036 = true := by
  decide +kernel
def t46035 : CertTree := (.conflictDup 1 3 9 11)
theorem t46035_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,6,8,0,7,4] [] [] t46035 = true := by
  decide +kernel
def t46034 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t46034_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,6,8,0,7,4] [9] [] t46034 = true := by
  decide +kernel
def t46033 : CertTree := (.branch false t81858 [(2,t81859),(3,t81860),(7,t81861)])
theorem t46033_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,6,0,9,7,4] [] [] t46033 = true := by
  dsimp only [t46033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81858_ok,t81859_ok,t81860_ok,t81861_ok]
  decide +kernel
def t46032 : CertTree := (.branch false t81854 [(2,t81855),(3,t81856),(8,t81857)])
theorem t46032_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,6,9,0,7,4] [] [] t46032 = true := by
  dsimp only [t46032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81854_ok,t81855_ok,t81856_ok,t81857_ok]
  decide +kernel
def t46031 : CertTree := (.conflictDup 3 5 5 7)
theorem t46031_ok : checkTreeNode 12 85 10 [1,2,0,9,5,8,6,0,0,7,4] [] [] t46031 = true := by
  decide +kernel
def t46030 : CertTree := (.conflictDup 1 3 9 11)
theorem t46030_ok : checkTreeNode 12 85 10 [1,2,9,0,5,8,6,0,0,7,4] [] [] t46030 = true := by
  decide +kernel
def t46029 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t46029_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,6,0,0,7,4] [9] [] t46029 = true := by
  decide +kernel
def t46028 : CertTree := (.branch false t81850 [(2,t81851),(5,t81852),(7,t81853)])
theorem t46028_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,6,0,9,7,4] [] [] t46028 = true := by
  dsimp only [t46028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81850_ok,t81851_ok,t81852_ok,t81853_ok]
  decide +kernel
def t46027 : CertTree := (.branch false t81846 [(2,t81847),(5,t81848),(8,t81849)])
theorem t46027_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,6,9,0,7,4] [] [] t46027 = true := by
  dsimp only [t46027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81846_ok,t81847_ok,t81848_ok,t81849_ok]
  decide +kernel
def t46026 : CertTree := (.branch false t81842 [(2,t81843),(7,t81844),(8,t81845)])
theorem t46026_ok : checkTreeNode 12 85 10 [1,2,0,8,5,9,6,0,0,7,4] [] [] t46026 = true := by
  dsimp only [t46026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81842_ok,t81843_ok,t81844_ok,t81845_ok]
  decide +kernel
def t46025 : CertTree := (.conflictDup 1 3 9 11)
theorem t46025_ok : checkTreeNode 12 85 10 [1,2,9,8,5,0,6,0,0,7,4] [] [] t46025 = true := by
  decide +kernel
def t46024 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t46024_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,6,0,0,7,4] [9] [] t46024 = true := by
  decide +kernel
def t46023 : CertTree := (.conflictDup 6 8 8 10)
theorem t46023_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,6,9,7,8,4] [] [] t46023 = true := by
  decide +kernel
def t46022 : CertTree := (.conflictDup 5 7 8 10)
theorem t46022_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,6,0,7,8,4] [] [] t46022 = true := by
  decide +kernel
def t46021 : CertTree := (.branch false t81838 [(2,t81839),(5,t81840),(7,t81841)])
theorem t46021_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,6,0,7,8,4] [] [] t46021 = true := by
  dsimp only [t46021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81838_ok,t81839_ok,t81840_ok,t81841_ok]
  decide +kernel
def t46020 : CertTree := (.conflictDup 0 3 9 11)
theorem t46020_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,6,0,7,8,4] [] [] t46020 = true := by
  decide +kernel
def t46019 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t46019_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,6,0,7,8,4] [9] [] t46019 = true := by
  decide +kernel
def t46018 : CertTree := (.conflictDup 4 6 9 11)
theorem t46018_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,6,0,7,9,4] [] [] t46018 = true := by
  decide +kernel
def t46017 : CertTree := (.dual 10003 [(105,p 0x5cb5245a902d4716a30f3c718838c2),(93,p 0x5cb5245a902d4714a30f2c518828c2),(513,p 0x2e5a922d4816a38f2c518828c2),(93,p 0x2e5a922d4816a38f24418820c2),(24,p 0xb96a48f24418820c2),(652,p 0xb96a48b1c318818c2),(105,p 0xb96a4891c318818c2),(35,p 0x5cb5242108)] [])
theorem t46017_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,6,9,7,0,4] [] [] t46017 = true := by
  decide +kernel
def t46016 : CertTree := (.conflictDup 3 5 5 7)
theorem t46016_ok : checkTreeNode 12 85 10 [1,2,0,9,5,8,6,0,7,0,4] [] [] t46016 = true := by
  decide +kernel
def t46015 : CertTree := (.branch false t81834 [(3,t81835),(7,t81836),(9,t81837)])
theorem t46015_ok : checkTreeNode 12 85 10 [1,2,9,0,5,8,6,0,7,0,4] [] [] t46015 = true := by
  dsimp only [t46015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81834_ok,t81835_ok,t81836_ok,t81837_ok]
  decide +kernel
def t46014 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t46014_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,6,0,7,0,4] [9] [] t46014 = true := by
  decide +kernel
def t46013 : CertTree := (.conflictDup 3 5 9 11)
theorem t46013_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,6,0,7,9,4] [] [] t46013 = true := by
  decide +kernel
def t46012 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t46012_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,6,9,7,0,4] [] [] t46012 = true := by
  decide +kernel
def t46011 : CertTree := (.branch false t81830 [(2,t81831),(7,t81832),(9,t81833)])
theorem t46011_ok : checkTreeNode 12 85 10 [1,2,0,8,5,9,6,0,7,0,4] [] [] t46011 = true := by
  dsimp only [t46011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81830_ok,t81831_ok,t81832_ok,t81833_ok]
  decide +kernel
def t46010 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t46010_ok : checkTreeNode 12 85 10 [1,2,9,8,5,0,6,0,7,0,4] [] [] t46010 = true := by
  decide +kernel
def t46009 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t46009_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,6,0,7,0,4] [9] [] t46009 = true := by
  decide +kernel
def t46008 : CertTree := (.advance 1 3 t81829)
theorem t46008_ok : checkTreeNode 12 85 10 [1,2,8,0,5,0,6,0,7,9,4] [] [] t46008 = true := by
  dsimp only [t46008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81829_ok]
  decide +kernel
def t46007 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0xa528318c)] [])
theorem t46007_ok : checkTreeNode 12 85 10 [1,2,8,0,5,0,6,9,7,0,4] [] [] t46007 = true := by
  decide +kernel
def t46006 : CertTree := (.advance 1 3 t81828)
theorem t46006_ok : checkTreeNode 12 85 10 [1,2,8,0,5,9,6,0,7,0,4] [] [] t46006 = true := by
  dsimp only [t46006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81828_ok]
  decide +kernel
def t46005 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t46005_ok : checkTreeNode 12 85 10 [1,2,8,9,5,0,6,0,7,0,4] [] [] t46005 = true := by
  decide +kernel
def t46004 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t46004_ok : checkTreeNode 12 85 10 [1,2,8,0,5,0,6,0,7,0,4] [9] [] t46004 = true := by
  decide +kernel
def t46003 : CertTree := (.branch false t81824 [(2,t81825),(3,t81826),(5,t81827)])
theorem t46003_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,6,7,9,8,4] [] [] t46003 = true := by
  dsimp only [t46003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81824_ok,t81825_ok,t81826_ok,t81827_ok]
  decide +kernel
def t46002 : CertTree := (.branch false t81820 [(2,t81821),(3,t81822),(8,t81823)])
theorem t46002_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,6,7,0,8,4] [] [] t46002 = true := by
  dsimp only [t46002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81820_ok,t81821_ok,t81822_ok,t81823_ok]
  decide +kernel
def t46001 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t46001_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,6,7,0,8,4] [] [] t46001 = true := by
  decide +kernel
def t46000 : CertTree := (.conflictDup 0 3 9 11)
theorem t46000_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,6,7,0,8,4] [] [] t46000 = true := by
  decide +kernel
def t45999 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t45999_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,6,7,0,8,4] [9] [] t45999 = true := by
  decide +kernel
def t45998 : CertTree := (.conflictDup 6 8 9 11)
theorem t45998_ok : checkTreeNode 12 85 10 [1,2,8,0,5,0,6,7,0,9,4] [] [] t45998 = true := by
  decide +kernel
def t45997 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c931468a41852082902),(1,p 0x16a5063182108)] [])
theorem t45997_ok : checkTreeNode 12 85 10 [1,2,8,0,5,0,6,7,9,0,4] [] [] t45997 = true := by
  decide +kernel
def t45996 : CertTree := (.dual 2 [(1,p 0x174c94a02908)] [])
theorem t45996_ok : checkTreeNode 12 85 10 [1,2,8,0,5,9,6,7,0,0,4] [] [] t45996 = true := by
  decide +kernel
def t45995 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c99062873103186),(1,p 0x175cb4a04a4e4473143188),(2,p 0xbae5a504473143188),(3,p 0x172d291e318a),(1,p 0xb528318c)] [])
theorem t45995_ok : checkTreeNode 12 85 10 [1,2,8,9,5,0,6,7,0,0,4] [] [] t45995 = true := by
  decide +kernel
def t45994 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t45994_ok : checkTreeNode 12 85 10 [1,2,8,0,5,0,6,7,0,0,4] [9] [] t45994 = true := by
  decide +kernel
def t45993 : CertTree := (.conflictDup 5 7 9 11)
theorem t45993_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,6,0,8,9,4] [] [] t45993 = true := by
  decide +kernel
def t45992 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t45992_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,6,9,8,0,4] [] [] t45992 = true := by
  decide +kernel
def t45991 : CertTree := (.dual 13 [(1,p 0xb96a4972d0712830941442083c618830c2)] [])
theorem t45991_ok : checkTreeNode 12 85 10 [1,2,0,9,5,7,6,0,8,0,4] [] [] t45991 = true := by
  decide +kernel
def t45990 : CertTree := (.conflictDup 0 3 4 6)
theorem t45990_ok : checkTreeNode 12 85 10 [1,2,9,0,5,7,6,0,8,0,4] [] [] t45990 = true := by
  decide +kernel
def t45989 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t45989_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,6,0,8,0,4] [9] [] t45989 = true := by
  decide +kernel
def t45988 : CertTree := (.branch false t81816 [(2,t81817),(5,t81818),(7,t81819)])
theorem t45988_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,6,0,8,9,4] [] [] t45988 = true := by
  dsimp only [t45988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81816_ok,t81817_ok,t81818_ok,t81819_ok]
  decide +kernel
def t45987 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t45987_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,6,9,8,0,4] [] [] t45987 = true := by
  decide +kernel
def t45986 : CertTree := (.dual 13 [(1,p 0xb96a4972d0712830941442083c618830c2)] [])
theorem t45986_ok : checkTreeNode 12 85 10 [1,2,0,7,5,9,6,0,8,0,4] [] [] t45986 = true := by
  decide +kernel
def t45985 : CertTree := (.conflictDup 0 3 3 5)
theorem t45985_ok : checkTreeNode 12 85 10 [1,2,9,7,5,0,6,0,8,0,4] [] [] t45985 = true := by
  decide +kernel
def t45984 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t45984_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,6,0,8,0,4] [9] [] t45984 = true := by
  decide +kernel
def t23420 : CertTree := (.branch false t46039 [(2,t46040),(3,t46041),(5,t46042),(7,t46043)])
theorem t23420_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,6,0,8,7,4] [] [] t23420 = true := by
  dsimp only [t23420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46039_ok,t46040_ok,t46041_ok,t46042_ok,t46043_ok]
  decide +kernel
def t23419 : CertTree := (.branch false t46034 [(2,t46035),(3,t46036),(5,t46037),(8,t46038)])
theorem t23419_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,6,8,0,7,4] [] [] t23419 = true := by
  dsimp only [t23419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46034_ok,t46035_ok,t46036_ok,t46037_ok,t46038_ok]
  decide +kernel
def t23418 : CertTree := (.branch false t46029 [(2,t46030),(3,t46031),(7,t46032),(8,t46033)])
theorem t23418_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,6,0,0,7,4] [] [] t23418 = true := by
  dsimp only [t23418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46029_ok,t46030_ok,t46031_ok,t46032_ok,t46033_ok]
  decide +kernel
def t23417 : CertTree := (.branch false t46024 [(2,t46025),(5,t46026),(7,t46027),(8,t46028)])
theorem t23417_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,6,0,0,7,4] [] [] t23417 = true := by
  dsimp only [t23417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46024_ok,t46025_ok,t46026_ok,t46027_ok,t46028_ok]
  decide +kernel
def t23416 : CertTree := (.conflictDup 0 3 9 11)
theorem t23416_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,6,0,0,7,4] [] [] t23416 = true := by
  decide +kernel
def t23415 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t23415_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,6,0,0,7,4] [8] [] t23415 = true := by
  decide +kernel
def t23414 : CertTree := (.branch false t46019 [(2,t46020),(3,t46021),(5,t46022),(7,t46023)])
theorem t23414_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,6,0,7,8,4] [] [] t23414 = true := by
  dsimp only [t23414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46019_ok,t46020_ok,t46021_ok,t46022_ok,t46023_ok]
  decide +kernel
def t23413 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t23413_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,6,8,7,0,4] [] [] t23413 = true := by
  decide +kernel
def t23412 : CertTree := (.branch false t46014 [(2,t46015),(3,t46016),(7,t46017),(9,t46018)])
theorem t23412_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,6,0,7,0,4] [] [] t23412 = true := by
  dsimp only [t23412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46014_ok,t46015_ok,t46016_ok,t46017_ok,t46018_ok]
  decide +kernel
def t23411 : CertTree := (.branch false t46009 [(2,t46010),(5,t46011),(7,t46012),(9,t46013)])
theorem t23411_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,6,0,7,0,4] [] [] t23411 = true := by
  dsimp only [t23411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46009_ok,t46010_ok,t46011_ok,t46012_ok,t46013_ok]
  decide +kernel
def t23410 : CertTree := (.branch false t46004 [(3,t46005),(5,t46006),(7,t46007),(9,t46008)])
theorem t23410_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,6,0,7,0,4] [] [] t23410 = true := by
  dsimp only [t23410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46004_ok,t46005_ok,t46006_ok,t46007_ok,t46008_ok]
  decide +kernel
def t23409 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t23409_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,6,0,7,0,4] [8] [] t23409 = true := by
  decide +kernel
def t23408 : CertTree := (.branch false t45999 [(2,t46000),(3,t46001),(5,t46002),(8,t46003)])
theorem t23408_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,6,7,0,8,4] [] [] t23408 = true := by
  dsimp only [t23408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45999_ok,t46000_ok,t46001_ok,t46002_ok,t46003_ok]
  decide +kernel
def t23407 : CertTree := (.dual 5001 [(104,p 0x172d4916a40b51ca92628f2c518828c2),(417,p 0x172d4916a40b51c990628d2c518828c2),(104,p 0xb96a48a52088e628b1c318818c2)] [])
theorem t23407_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,6,7,8,0,4] [] [] t23407 = true := by
  decide +kernel
def t23406 : CertTree := (.conflictDup 4 6 6 8)
theorem t23406_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,6,7,0,0,4] [] [] t23406 = true := by
  decide +kernel
def t23405 : CertTree := (.conflictDup 3 5 6 8)
theorem t23405_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,6,7,0,0,4] [] [] t23405 = true := by
  decide +kernel
def t23404 : CertTree := (.branch false t45994 [(3,t45995),(5,t45996),(8,t45997),(9,t45998)])
theorem t23404_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,6,7,0,0,4] [] [] t23404 = true := by
  dsimp only [t23404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45994_ok,t45995_ok,t45996_ok,t45997_ok,t45998_ok]
  decide +kernel
def t23403 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t23403_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,6,7,0,0,4] [8] [] t23403 = true := by
  decide +kernel
def t23402 : CertTree := (.conflictDup 4 6 9 11)
theorem t23402_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,6,0,0,8,4] [] [] t23402 = true := by
  decide +kernel
def t23401 : CertTree := (.branch false t45989 [(2,t45990),(3,t45991),(7,t45992),(9,t45993)])
theorem t23401_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,6,0,8,0,4] [] [] t23401 = true := by
  dsimp only [t23401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45989_ok,t45990_ok,t45991_ok,t45992_ok,t45993_ok]
  decide +kernel
def t23400 : CertTree := (.dual 10006 [(556,p 0x175cb4a05a4e292612929134618830c2),(1111,p 0x2ea92940b1c318818c2)] [])
theorem t23400_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,6,8,0,0,4] [] [] t23400 = true := by
  decide +kernel
def t23399 : CertTree := (.conflictDup 3 5 5 7)
theorem t23399_ok : checkTreeNode 12 85 9 [1,2,0,8,5,7,6,0,0,0,4] [] [] t23399 = true := by
  decide +kernel
def t23398 : CertTree := (.dual 3335 [(139,p 0x175d72d0712830941478e41872083902),(1111,p 0x174c84202108)] [])
theorem t23398_ok : checkTreeNode 12 85 9 [1,2,8,0,5,7,6,0,0,0,4] [] [] t23398 = true := by
  decide +kernel
def t23397 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t23397_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,6,0,0,0,4] [8] [] t23397 = true := by
  decide +kernel
def t23396 : CertTree := (.conflictDup 3 5 9 11)
theorem t23396_ok : checkTreeNode 12 85 9 [1,2,0,7,5,0,6,0,0,8,4] [] [] t23396 = true := by
  decide +kernel
def t23395 : CertTree := (.branch false t45984 [(2,t45985),(5,t45986),(7,t45987),(9,t45988)])
theorem t23395_ok : checkTreeNode 12 85 9 [1,2,0,7,5,0,6,0,8,0,4] [] [] t23395 = true := by
  dsimp only [t23395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45984_ok,t45985_ok,t45986_ok,t45987_ok,t45988_ok]
  decide +kernel
def t23394 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t23394_ok : checkTreeNode 12 85 9 [1,2,0,7,5,0,6,8,0,0,4] [] [] t23394 = true := by
  decide +kernel
def t23393 : CertTree := (.dual 10003 [(370,p 0x175d72d0714830941442083c718838c2),(371,p 0x175d72d07128309414420834618830c2),(1481,p 0x2a4a52)] [])
theorem t23393_ok : checkTreeNode 12 85 9 [1,2,0,7,5,8,6,0,0,0,4] [] [] t23393 = true := by
  decide +kernel
def t23392 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t23392_ok : checkTreeNode 12 85 9 [1,2,8,7,5,0,6,0,0,0,4] [] [] t23392 = true := by
  decide +kernel
def t23391 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t23391_ok : checkTreeNode 12 85 9 [1,2,0,7,5,0,6,0,0,0,4] [8] [] t23391 = true := by
  decide +kernel
def t23390 : CertTree := (.dual 1 [(1,p 0x99084063182108)] [])
theorem t23390_ok : checkTreeNode 12 85 9 [1,2,7,0,5,0,6,0,0,8,4] [] [] t23390 = true := by
  decide +kernel
def t23389 : CertTree := (.dual 10000 [(1111,p 0x172d492a4a0e44731468a41852082902),(3333,p 0x14a508420318c),(1112,p 0x5294)] [])
theorem t23389_ok : checkTreeNode 12 85 9 [1,2,7,0,5,0,6,0,8,0,4] [] [] t23389 = true := by
  decide +kernel
def t23388 : CertTree := (.dual 10000 [(1111,p 0x175cb4a04a4e44831468a41852082902),(1667,p 0x5c94a4318c),(555,p 0x94a4318c)] [])
theorem t23388_ok : checkTreeNode 12 85 9 [1,2,7,0,5,0,6,8,0,0,4] [] [] t23388 = true := by
  decide +kernel
def t23387 : CertTree := (.dual 3335 [(139,p 0x175d72d0712830941478e41872083902),(1111,p 0x174c84202108)] [])
theorem t23387_ok : checkTreeNode 12 85 9 [1,2,7,0,5,8,6,0,0,0,4] [] [] t23387 = true := by
  decide +kernel
def t23386 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t23386_ok : checkTreeNode 12 85 9 [1,2,7,8,5,0,6,0,0,0,4] [] [] t23386 = true := by
  decide +kernel
def t23385 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t23385_ok : checkTreeNode 12 85 9 [1,2,7,0,5,0,6,0,0,0,4] [8] [] t23385 = true := by
  decide +kernel
def t11273 : CertTree := (.branch false t23415 [(2,t23416),(3,t23417),(5,t23418),(7,t23419),(8,t23420)])
theorem t11273_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,6,0,0,7,4] [] [] t11273 = true := by
  dsimp only [t11273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23415_ok,t23416_ok,t23417_ok,t23418_ok,t23419_ok,t23420_ok]
  decide +kernel
def t11272 : CertTree := (.branch false t23409 [(2,t23410),(3,t23411),(5,t23412),(7,t23413),(9,t23414)])
theorem t11272_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,6,0,7,0,4] [] [] t11272 = true := by
  dsimp only [t11272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23409_ok,t23410_ok,t23411_ok,t23412_ok,t23413_ok,t23414_ok]
  decide +kernel
def t11271 : CertTree := (.branch false t23403 [(2,t23404),(3,t23405),(5,t23406),(8,t23407),(9,t23408)])
theorem t11271_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,6,7,0,0,4] [] [] t11271 = true := by
  dsimp only [t11271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23403_ok,t23404_ok,t23405_ok,t23406_ok,t23407_ok,t23408_ok]
  decide +kernel
def t11270 : CertTree := (.branch false t23397 [(2,t23398),(3,t23399),(7,t23400),(8,t23401),(9,t23402)])
theorem t11270_ok : checkTreeNode 12 85 8 [1,2,0,0,5,7,6,0,0,0,4] [] [] t11270 = true := by
  dsimp only [t11270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23397_ok,t23398_ok,t23399_ok,t23400_ok,t23401_ok,t23402_ok]
  decide +kernel
def t11269 : CertTree := (.branch false t23391 [(2,t23392),(5,t23393),(7,t23394),(8,t23395),(9,t23396)])
theorem t11269_ok : checkTreeNode 12 85 8 [1,2,0,7,5,0,6,0,0,0,4] [] [] t11269 = true := by
  dsimp only [t11269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23391_ok,t23392_ok,t23393_ok,t23394_ok,t23395_ok,t23396_ok]
  decide +kernel
def t11268 : CertTree := (.branch false t23385 [(3,t23386),(5,t23387),(7,t23388),(8,t23389),(9,t23390)])
theorem t11268_ok : checkTreeNode 12 85 8 [1,2,7,0,5,0,6,0,0,0,4] [] [] t11268 = true := by
  dsimp only [t11268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23385_ok,t23386_ok,t23387_ok,t23388_ok,t23389_ok,t23390_ok]
  decide +kernel
def t11267 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t11267_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,6,0,0,0,4] [7] [] t11267 = true := by
  decide +kernel
def t4560 : CertTree := (.branch false t11267 [(2,t11268),(3,t11269),(5,t11270),(7,t11271),(8,t11272),(9,t11273)])
theorem t4560_ok : checkTreeNode 12 85 7 [1,2,0,0,5,0,6,0,0,0,4] [] [] t4560 = true := by
  dsimp only [t4560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11267_ok,t11268_ok,t11269_ok,t11270_ok,t11271_ok,t11272_ok,t11273_ok]
  decide +kernel
end Pure12L85
