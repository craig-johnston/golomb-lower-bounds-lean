import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203476 : CertTree := (.conflictDup 2 5 7 10)
theorem t203476_ok : checkTreeNode 12 85 15 [1,11,8,10,5,0,3,14,7,2,4] [] [] t203476 = true := by
  decide +kernel
def t203475 : CertTree := (.conflictDup 1 3 4 6)
theorem t203475_ok : checkTreeNode 12 85 15 [1,11,8,10,5,14,3,0,7,2,4] [] [] t203475 = true := by
  decide +kernel
def t203474 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203474_ok : checkTreeNode 12 85 15 [1,11,8,10,5,0,3,0,7,2,4] [14] [] t203474 = true := by
  decide +kernel
def t203473 : CertTree := (.conflictDup 1 4 6 11)
theorem t203473_ok : checkTreeNode 12 85 15 [1,10,8,12,5,0,3,14,7,2,4] [] [] t203473 = true := by
  decide +kernel
def t203472 : CertTree := (.conflictDup 3 5 5 7)
theorem t203472_ok : checkTreeNode 12 85 15 [1,10,8,12,5,14,3,0,7,2,4] [] [] t203472 = true := by
  decide +kernel
def t203471 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203471_ok : checkTreeNode 12 85 15 [1,10,8,12,5,0,3,0,7,2,4] [14] [] t203471 = true := by
  decide +kernel
def t203470 : CertTree := (.conflictDup 3 5 8 10)
theorem t203470_ok : checkTreeNode 12 85 15 [1,7,0,11,5,10,3,9,14,2,4] [] [] t203470 = true := by
  decide +kernel
def t203469 : CertTree := (.conflictDup 0 3 5 8)
theorem t203469_ok : checkTreeNode 12 85 15 [1,7,14,11,5,10,3,9,0,2,4] [] [] t203469 = true := by
  decide +kernel
def t203468 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203468_ok : checkTreeNode 12 85 15 [1,7,0,11,5,10,3,9,0,2,4] [14] [] t203468 = true := by
  decide +kernel
def t190854 : CertTree := (.branch false t203474 [(5,t203475),(7,t203476)])
theorem t190854_ok : checkTreeNode 12 85 14 [1,11,8,10,5,0,3,0,7,2,4] [] [] t190854 = true := by
  dsimp only [t190854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203474_ok,t203475_ok,t203476_ok]
  decide +kernel
def t190853 : CertTree := (.branch false t203471 [(5,t203472),(7,t203473)])
theorem t190853_ok : checkTreeNode 12 85 14 [1,10,8,12,5,0,3,0,7,2,4] [] [] t190853 = true := by
  dsimp only [t190853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203471_ok,t203472_ok,t203473_ok]
  decide +kernel
def t190852 : CertTree := (.branch false t203468 [(2,t203469),(8,t203470)])
theorem t190852_ok : checkTreeNode 12 85 14 [1,7,0,11,5,10,3,9,0,2,4] [] [] t190852 = true := by
  dsimp only [t190852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203468_ok,t203469_ok,t203470_ok]
  decide +kernel
def t190851 : CertTree := (.conflictDup 4 7 8 11)
theorem t190851_ok : checkTreeNode 12 85 14 [1,7,0,10,5,11,3,9,13,2,4] [] [] t190851 = true := by
  decide +kernel
def t190850 : CertTree := (.conflictDup 2 4 5 8)
theorem t190850_ok : checkTreeNode 12 85 14 [1,7,13,10,5,11,3,9,0,2,4] [] [] t190850 = true := by
  decide +kernel
def t190849 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190849_ok : checkTreeNode 12 85 14 [1,7,0,10,5,11,3,9,0,2,4] [13] [] t190849 = true := by
  decide +kernel
def t190848 : CertTree := (.conflictDup 0 3 8 11)
theorem t190848_ok : checkTreeNode 12 85 14 [1,7,11,10,5,0,3,9,13,2,4] [] [] t190848 = true := by
  decide +kernel
def t190847 : CertTree := (.conflictDup 2 4 4 7)
theorem t190847_ok : checkTreeNode 12 85 14 [1,7,11,10,5,13,3,9,0,2,4] [] [] t190847 = true := by
  decide +kernel
def t190846 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t190846_ok : checkTreeNode 12 85 14 [1,7,11,10,5,0,3,9,0,2,4] [13] [] t190846 = true := by
  decide +kernel
def t190845 : CertTree := (.conflictDup 4 7 8 11)
theorem t190845_ok : checkTreeNode 12 85 14 [1,7,10,0,5,11,3,9,13,2,4] [] [] t190845 = true := by
  decide +kernel
def t190844 : CertTree := (.conflictDup 2 4 5 8)
theorem t190844_ok : checkTreeNode 12 85 14 [1,7,10,13,5,11,3,9,0,2,4] [] [] t190844 = true := by
  decide +kernel
def t190843 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190843_ok : checkTreeNode 12 85 14 [1,7,10,0,5,11,3,9,0,2,4] [13] [] t190843 = true := by
  decide +kernel
def t190842 : CertTree := (.conflictDup 1 4 7 11)
theorem t190842_ok : checkTreeNode 12 85 14 [1,7,10,11,5,0,3,9,13,2,4] [] [] t190842 = true := by
  decide +kernel
def t190841 : CertTree := (.conflictDup 3 5 5 7)
theorem t190841_ok : checkTreeNode 12 85 14 [1,7,10,11,5,13,3,9,0,2,4] [] [] t190841 = true := by
  decide +kernel
def t190840 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t190840_ok : checkTreeNode 12 85 14 [1,7,10,11,5,0,3,9,0,2,4] [13] [] t190840 = true := by
  decide +kernel
def t190839 : CertTree := (.conflictDup 6 8 8 11)
theorem t190839_ok : checkTreeNode 12 85 14 [1,7,11,9,5,0,3,13,10,2,4] [] [] t190839 = true := by
  decide +kernel
def t190838 : CertTree := (.conflictDup 5 7 8 11)
theorem t190838_ok : checkTreeNode 12 85 14 [1,7,11,9,5,13,3,0,10,2,4] [] [] t190838 = true := by
  decide +kernel
def t190837 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t190837_ok : checkTreeNode 12 85 14 [1,7,11,9,5,0,3,0,10,2,4] [13] [] t190837 = true := by
  decide +kernel
def t165835 : CertTree := (.advance 8 11 t190854)
theorem t165835_ok : checkTreeNode 12 85 13 [1,11,8,10,5,0,3,0,7,2,4] [] [] t165835 = true := by
  dsimp only [t165835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190854_ok]
  decide +kernel
def t165834 : CertTree := (.conflictDup 0 3 7 9)
theorem t165834_ok : checkTreeNode 12 85 13 [1,10,8,0,5,0,3,12,7,2,4] [] [] t165834 = true := by
  decide +kernel
def t165833 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t165833_ok : checkTreeNode 12 85 13 [1,10,8,0,5,12,3,0,7,2,4] [] [] t165833 = true := by
  decide +kernel
def t165832 : CertTree := (.advance 8 11 t190853)
theorem t165832_ok : checkTreeNode 12 85 13 [1,10,8,12,5,0,3,0,7,2,4] [] [] t165832 = true := by
  dsimp only [t165832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190853_ok]
  decide +kernel
def t165831 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t165831_ok : checkTreeNode 12 85 13 [1,10,8,0,5,0,3,0,7,2,4] [12] [] t165831 = true := by
  decide +kernel
def t165830 : CertTree := (.conflictDup 5 7 8 10)
theorem t165830_ok : checkTreeNode 12 85 13 [1,8,0,0,5,11,3,7,12,2,4] [] [] t165830 = true := by
  decide +kernel
def t165829 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c34518828c2)] [])
theorem t165829_ok : checkTreeNode 12 85 13 [1,8,0,12,5,11,3,7,0,2,4] [] [] t165829 = true := by
  decide +kernel
def t165828 : CertTree := (.conflictDup 0 3 5 8)
theorem t165828_ok : checkTreeNode 12 85 13 [1,8,12,0,5,11,3,7,0,2,4] [] [] t165828 = true := by
  decide +kernel
def t165827 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t165827_ok : checkTreeNode 12 85 13 [1,8,0,0,5,11,3,7,0,2,4] [12] [] t165827 = true := by
  decide +kernel
def t165826 : CertTree := (.conflictDup 1 3 7 9)
theorem t165826_ok : checkTreeNode 12 85 13 [1,8,11,0,5,0,3,7,12,2,4] [] [] t165826 = true := by
  decide +kernel
def t165825 : CertTree := (.conflictDup 0 3 4 7)
theorem t165825_ok : checkTreeNode 12 85 13 [1,8,11,0,5,12,3,7,0,2,4] [] [] t165825 = true := by
  decide +kernel
def t165824 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988)] [])
theorem t165824_ok : checkTreeNode 12 85 13 [1,8,11,12,5,0,3,7,0,2,4] [] [] t165824 = true := by
  decide +kernel
def t165823 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t165823_ok : checkTreeNode 12 85 13 [1,8,11,0,5,0,3,7,0,2,4] [12] [] t165823 = true := by
  decide +kernel
def t165822 : CertTree := (.dual 13 [(1,p 0x44831468a41852082902),(1,p 0x1120c5162906)] [])
theorem t165822_ok : checkTreeNode 12 85 13 [1,9,7,0,5,0,3,8,12,2,4] [] [] t165822 = true := by
  decide +kernel
def t165821 : CertTree := (.conflictDup 0 3 4 6)
theorem t165821_ok : checkTreeNode 12 85 13 [1,9,7,0,5,12,3,8,0,2,4] [] [] t165821 = true := by
  decide +kernel
def t165820 : CertTree := (.conflictDup 0 3 3 5)
theorem t165820_ok : checkTreeNode 12 85 13 [1,9,7,12,5,0,3,8,0,2,4] [] [] t165820 = true := by
  decide +kernel
def t165819 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t165819_ok : checkTreeNode 12 85 13 [1,9,7,0,5,0,3,8,0,2,4] [12] [] t165819 = true := by
  decide +kernel
def t165818 : CertTree := (.conflictDup 6 8 8 11)
theorem t165818_ok : checkTreeNode 12 85 13 [1,7,10,0,5,0,3,12,9,2,4] [] [] t165818 = true := by
  decide +kernel
def t165817 : CertTree := (.conflictDup 5 7 8 11)
theorem t165817_ok : checkTreeNode 12 85 13 [1,7,10,0,5,12,3,0,9,2,4] [] [] t165817 = true := by
  decide +kernel
def t165816 : CertTree := (.conflictDup 1 3 3 5)
theorem t165816_ok : checkTreeNode 12 85 13 [1,7,10,12,5,0,3,0,9,2,4] [] [] t165816 = true := by
  decide +kernel
def t165815 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t165815_ok : checkTreeNode 12 85 13 [1,7,10,0,5,0,3,0,9,2,4] [12] [] t165815 = true := by
  decide +kernel
def t165814 : CertTree := (.advance 5 7 t190852)
theorem t165814_ok : checkTreeNode 12 85 13 [1,7,0,11,5,10,3,9,0,2,4] [] [] t165814 = true := by
  dsimp only [t165814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190852_ok]
  decide +kernel
def t165813 : CertTree := (.branch false t190849 [(2,t190850),(8,t190851)])
theorem t165813_ok : checkTreeNode 12 85 13 [1,7,0,10,5,11,3,9,0,2,4] [] [] t165813 = true := by
  dsimp only [t165813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190849_ok,t190850_ok,t190851_ok]
  decide +kernel
def t165812 : CertTree := (.branch false t190846 [(5,t190847),(8,t190848)])
theorem t165812_ok : checkTreeNode 12 85 13 [1,7,11,10,5,0,3,9,0,2,4] [] [] t165812 = true := by
  dsimp only [t165812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190846_ok,t190847_ok,t190848_ok]
  decide +kernel
def t165811 : CertTree := (.branch false t190843 [(3,t190844),(8,t190845)])
theorem t165811_ok : checkTreeNode 12 85 13 [1,7,10,0,5,11,3,9,0,2,4] [] [] t165811 = true := by
  dsimp only [t165811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190843_ok,t190844_ok,t190845_ok]
  decide +kernel
def t165810 : CertTree := (.branch false t190840 [(5,t190841),(8,t190842)])
theorem t165810_ok : checkTreeNode 12 85 13 [1,7,10,11,5,0,3,9,0,2,4] [] [] t165810 = true := by
  dsimp only [t165810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190840_ok,t190841_ok,t190842_ok]
  decide +kernel
def t165809 : CertTree := (.branch false t190837 [(5,t190838),(7,t190839)])
theorem t165809_ok : checkTreeNode 12 85 13 [1,7,11,9,5,0,3,0,10,2,4] [] [] t165809 = true := by
  dsimp only [t165809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190837_ok,t190838_ok,t190839_ok]
  decide +kernel
def t165808 : CertTree := (.conflictDup 6 8 8 10)
theorem t165808_ok : checkTreeNode 12 85 13 [1,7,9,10,5,0,3,11,12,2,4] [] [] t165808 = true := by
  decide +kernel
def t165807 : CertTree := (.conflictDup 1 4 5 8)
theorem t165807_ok : checkTreeNode 12 85 13 [1,7,9,10,5,12,3,11,0,2,4] [] [] t165807 = true := by
  decide +kernel
def t165806 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t165806_ok : checkTreeNode 12 85 13 [1,7,9,10,5,0,3,11,0,2,4] [12] [] t165806 = true := by
  decide +kernel
def t129472 : CertTree := (.conflictDup 2 4 7 9)
theorem t129472_ok : checkTreeNode 12 85 12 [1,0,8,10,5,0,3,11,7,2,4] [] [] t129472 = true := by
  decide +kernel
def t129471 : CertTree := (.dual 9998 [(833,p 0x5cb41c520c2105162882),(1667,p 0xa1082)] [])
theorem t129471_ok : checkTreeNode 12 85 12 [1,0,8,10,5,11,3,0,7,2,4] [] [] t129471 = true := by
  decide +kernel
def t129470 : CertTree := (.advance 0 2 t165835)
theorem t129470_ok : checkTreeNode 12 85 12 [1,11,8,10,5,0,3,0,7,2,4] [] [] t129470 = true := by
  dsimp only [t129470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165835_ok]
  decide +kernel
def t129469 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t129469_ok : checkTreeNode 12 85 12 [1,0,8,10,5,0,3,0,7,2,4] [11] [] t129469 = true := by
  decide +kernel
def t129468 : CertTree := (.branch false t165831 [(3,t165832),(5,t165833),(7,t165834)])
theorem t129468_ok : checkTreeNode 12 85 12 [1,10,8,0,5,0,3,0,7,2,4] [] [] t129468 = true := by
  dsimp only [t129468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165831_ok,t165832_ok,t165833_ok,t165834_ok]
  decide +kernel
def t129467 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t129467_ok : checkTreeNode 12 85 12 [1,8,0,0,5,0,3,7,11,2,4] [] [] t129467 = true := by
  decide +kernel
def t129466 : CertTree := (.branch false t165827 [(2,t165828),(3,t165829),(8,t165830)])
theorem t129466_ok : checkTreeNode 12 85 12 [1,8,0,0,5,11,3,7,0,2,4] [] [] t129466 = true := by
  dsimp only [t129466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165827_ok,t165828_ok,t165829_ok,t165830_ok]
  decide +kernel
def t129465 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t129465_ok : checkTreeNode 12 85 12 [1,8,0,11,5,0,3,7,0,2,4] [] [] t129465 = true := by
  decide +kernel
def t129464 : CertTree := (.branch false t165823 [(3,t165824),(5,t165825),(8,t165826)])
theorem t129464_ok : checkTreeNode 12 85 12 [1,8,11,0,5,0,3,7,0,2,4] [] [] t129464 = true := by
  dsimp only [t129464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165823_ok,t165824_ok,t165825_ok,t165826_ok]
  decide +kernel
def t129463 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t129463_ok : checkTreeNode 12 85 12 [1,8,0,0,5,0,3,7,0,2,4] [11] [] t129463 = true := by
  decide +kernel
def t129462 : CertTree := (.conflictDup 5 7 8 10)
theorem t129462_ok : checkTreeNode 12 85 12 [1,8,0,7,5,10,3,0,11,2,4] [] [] t129462 = true := by
  decide +kernel
def t129461 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c2c518828c2),(1,p 0x18c6)] [])
theorem t129461_ok : checkTreeNode 12 85 12 [1,8,0,7,5,10,3,11,0,2,4] [] [] t129461 = true := by
  decide +kernel
def t129460 : CertTree := (.conflictDup 2 4 4 7)
theorem t129460_ok : checkTreeNode 12 85 12 [1,8,11,7,5,10,3,0,0,2,4] [] [] t129460 = true := by
  decide +kernel
def t129459 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t129459_ok : checkTreeNode 12 85 12 [1,8,0,7,5,10,3,0,0,2,4] [11] [] t129459 = true := by
  decide +kernel
def t129458 : CertTree := (.branch false t165819 [(3,t165820),(5,t165821),(8,t165822)])
theorem t129458_ok : checkTreeNode 12 85 12 [1,9,7,0,5,0,3,8,0,2,4] [] [] t129458 = true := by
  dsimp only [t129458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165819_ok,t165820_ok,t165821_ok,t165822_ok]
  decide +kernel
def t129457 : CertTree := (.conflictDup 6 8 8 10)
theorem t129457_ok : checkTreeNode 12 85 12 [1,8,7,0,5,0,3,10,11,2,4] [] [] t129457 = true := by
  decide +kernel
def t129456 : CertTree := (.conflictDup 0 3 4 6)
theorem t129456_ok : checkTreeNode 12 85 12 [1,8,7,0,5,11,3,10,0,2,4] [] [] t129456 = true := by
  decide +kernel
def t129455 : CertTree := (.conflictDup 0 3 3 5)
theorem t129455_ok : checkTreeNode 12 85 12 [1,8,7,11,5,0,3,10,0,2,4] [] [] t129455 = true := by
  decide +kernel
def t129454 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t129454_ok : checkTreeNode 12 85 12 [1,8,7,0,5,0,3,10,0,2,4] [11] [] t129454 = true := by
  decide +kernel
def t129453 : CertTree := (.branch false t165815 [(3,t165816),(5,t165817),(7,t165818)])
theorem t129453_ok : checkTreeNode 12 85 12 [1,7,10,0,5,0,3,0,9,2,4] [] [] t129453 = true := by
  dsimp only [t129453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165815_ok,t165816_ok,t165817_ok,t165818_ok]
  decide +kernel
def t129452 : CertTree := (.conflictDup 5 7 8 10)
theorem t129452_ok : checkTreeNode 12 85 12 [1,7,0,0,5,10,3,9,11,2,4] [] [] t129452 = true := by
  decide +kernel
def t129451 : CertTree := (.advance 6 8 t165814)
theorem t129451_ok : checkTreeNode 12 85 12 [1,7,0,11,5,10,3,9,0,2,4] [] [] t129451 = true := by
  dsimp only [t129451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165814_ok]
  decide +kernel
def t129450 : CertTree := (.conflictDup 1 3 4 7)
theorem t129450_ok : checkTreeNode 12 85 12 [1,7,11,0,5,10,3,9,0,2,4] [] [] t129450 = true := by
  decide +kernel
def t129449 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t129449_ok : checkTreeNode 12 85 12 [1,7,0,0,5,10,3,9,0,2,4] [11] [] t129449 = true := by
  decide +kernel
def t129448 : CertTree := (.dual 10 [(1,p 0x4c831439882c518828c2),(1,p 0x631818c6)] [])
theorem t129448_ok : checkTreeNode 12 85 12 [1,7,0,10,5,0,3,9,11,2,4] [] [] t129448 = true := by
  decide +kernel
def t129447 : CertTree := (.advance 6 8 t165813)
theorem t129447_ok : checkTreeNode 12 85 12 [1,7,0,10,5,11,3,9,0,2,4] [] [] t129447 = true := by
  dsimp only [t129447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165813_ok]
  decide +kernel
def t129446 : CertTree := (.advance 6 8 t165812)
theorem t129446_ok : checkTreeNode 12 85 12 [1,7,11,10,5,0,3,9,0,2,4] [] [] t129446 = true := by
  dsimp only [t129446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165812_ok]
  decide +kernel
def t129445 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t129445_ok : checkTreeNode 12 85 12 [1,7,0,10,5,0,3,9,0,2,4] [11] [] t129445 = true := by
  decide +kernel
def t129444 : CertTree := (.conflictDup 1 3 8 11)
theorem t129444_ok : checkTreeNode 12 85 12 [1,7,10,0,5,0,3,9,11,2,4] [] [] t129444 = true := by
  decide +kernel
def t129443 : CertTree := (.advance 6 8 t165811)
theorem t129443_ok : checkTreeNode 12 85 12 [1,7,10,0,5,11,3,9,0,2,4] [] [] t129443 = true := by
  dsimp only [t129443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165811_ok]
  decide +kernel
def t129442 : CertTree := (.advance 6 8 t165810)
theorem t129442_ok : checkTreeNode 12 85 12 [1,7,10,11,5,0,3,9,0,2,4] [] [] t129442 = true := by
  dsimp only [t129442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165810_ok]
  decide +kernel
def t129441 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t129441_ok : checkTreeNode 12 85 12 [1,7,10,0,5,0,3,9,0,2,4] [11] [] t129441 = true := by
  decide +kernel
def t129440 : CertTree := (.conflictDup 4 7 8 11)
theorem t129440_ok : checkTreeNode 12 85 12 [1,7,0,0,5,9,3,10,11,2,4] [] [] t129440 = true := by
  decide +kernel
def t129439 : CertTree := (.dual 2 [(1,p 0xa4a418c6),(1,p 0x18c6)] [])
theorem t129439_ok : checkTreeNode 12 85 12 [1,7,0,11,5,9,3,10,0,2,4] [] [] t129439 = true := by
  decide +kernel
def t129438 : CertTree := (.dual 2 [(1,p 0xa4a42908)] [])
theorem t129438_ok : checkTreeNode 12 85 12 [1,7,11,0,5,9,3,10,0,2,4] [] [] t129438 = true := by
  decide +kernel
def t129437 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t129437_ok : checkTreeNode 12 85 12 [1,7,0,0,5,9,3,10,0,2,4] [11] [] t129437 = true := by
  decide +kernel
def t129436 : CertTree := (.conflictDup 4 7 8 11)
theorem t129436_ok : checkTreeNode 12 85 12 [1,7,0,10,5,9,3,0,11,2,4] [] [] t129436 = true := by
  decide +kernel
def t129435 : CertTree := (.conflictDup 4 6 6 8)
theorem t129435_ok : checkTreeNode 12 85 12 [1,7,0,10,5,9,3,11,0,2,4] [] [] t129435 = true := by
  decide +kernel
def t129434 : CertTree := (.dual 10001 [(1429,p 0x1744841c420c),(2857,p 0xaa2420e)] [])
theorem t129434_ok : checkTreeNode 12 85 12 [1,7,11,10,5,9,3,0,0,2,4] [] [] t129434 = true := by
  decide +kernel
def t129433 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t129433_ok : checkTreeNode 12 85 12 [1,7,0,10,5,9,3,0,0,2,4] [11] [] t129433 = true := by
  decide +kernel
def t129432 : CertTree := (.conflictDup 3 5 6 8)
theorem t129432_ok : checkTreeNode 12 85 12 [1,7,0,9,5,0,3,11,10,2,4] [] [] t129432 = true := by
  decide +kernel
def t129431 : CertTree := (.conflictDup 4 6 8 11)
theorem t129431_ok : checkTreeNode 12 85 12 [1,7,0,9,5,11,3,0,10,2,4] [] [] t129431 = true := by
  decide +kernel
def t129430 : CertTree := (.advance 8 10 t165809)
theorem t129430_ok : checkTreeNode 12 85 12 [1,7,11,9,5,0,3,0,10,2,4] [] [] t129430 = true := by
  dsimp only [t129430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165809_ok]
  decide +kernel
def t129429 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t129429_ok : checkTreeNode 12 85 12 [1,7,0,9,5,0,3,0,10,2,4] [11] [] t129429 = true := by
  decide +kernel
def t129428 : CertTree := (.conflictDup 6 8 8 10)
theorem t129428_ok : checkTreeNode 12 85 12 [1,7,0,9,5,0,3,10,11,2,4] [] [] t129428 = true := by
  decide +kernel
def t129427 : CertTree := (.conflictDup 3 5 5 7)
theorem t129427_ok : checkTreeNode 12 85 12 [1,7,0,9,5,11,3,10,0,2,4] [] [] t129427 = true := by
  decide +kernel
def t129426 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t129426_ok : checkTreeNode 12 85 12 [1,7,11,9,5,0,3,10,0,2,4] [] [] t129426 = true := by
  decide +kernel
def t129425 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t129425_ok : checkTreeNode 12 85 12 [1,7,0,9,5,0,3,10,0,2,4] [11] [] t129425 = true := by
  decide +kernel
def t129424 : CertTree := (.conflictDup 5 7 8 10)
theorem t129424_ok : checkTreeNode 12 85 12 [1,7,0,9,5,10,3,0,11,2,4] [] [] t129424 = true := by
  decide +kernel
def t129423 : CertTree := (.conflictDup 3 5 6 8)
theorem t129423_ok : checkTreeNode 12 85 12 [1,7,0,9,5,10,3,11,0,2,4] [] [] t129423 = true := by
  decide +kernel
def t129422 : CertTree := (.conflictDup 1 3 4 7)
theorem t129422_ok : checkTreeNode 12 85 12 [1,7,11,9,5,10,3,0,0,2,4] [] [] t129422 = true := by
  decide +kernel
def t129421 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t129421_ok : checkTreeNode 12 85 12 [1,7,0,9,5,10,3,0,0,2,4] [11] [] t129421 = true := by
  decide +kernel
def t129420 : CertTree := (.conflictDup 1 3 8 11)
theorem t129420_ok : checkTreeNode 12 85 12 [1,7,10,9,5,0,3,0,11,2,4] [] [] t129420 = true := by
  decide +kernel
def t129419 : CertTree := (.conflictDup 3 5 6 8)
theorem t129419_ok : checkTreeNode 12 85 12 [1,7,10,9,5,0,3,11,0,2,4] [] [] t129419 = true := by
  decide +kernel
def t129418 : CertTree := (.conflictDup 3 5 5 7)
theorem t129418_ok : checkTreeNode 12 85 12 [1,7,10,9,5,11,3,0,0,2,4] [] [] t129418 = true := by
  decide +kernel
def t129417 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t129417_ok : checkTreeNode 12 85 12 [1,7,10,9,5,0,3,0,0,2,4] [11] [] t129417 = true := by
  decide +kernel
def t129416 : CertTree := (.conflictDup 0 3 8 11)
theorem t129416_ok : checkTreeNode 12 85 12 [1,7,9,0,5,0,3,10,11,2,4] [] [] t129416 = true := by
  decide +kernel
def t129415 : CertTree := (.conflictDup 1 3 4 6)
theorem t129415_ok : checkTreeNode 12 85 12 [1,7,9,0,5,11,3,10,0,2,4] [] [] t129415 = true := by
  decide +kernel
def t129414 : CertTree := (.conflictDup 1 3 3 5)
theorem t129414_ok : checkTreeNode 12 85 12 [1,7,9,11,5,0,3,10,0,2,4] [] [] t129414 = true := by
  decide +kernel
def t129413 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t129413_ok : checkTreeNode 12 85 12 [1,7,9,0,5,0,3,10,0,2,4] [11] [] t129413 = true := by
  decide +kernel
def t129412 : CertTree := (.conflictDup 0 3 8 11)
theorem t129412_ok : checkTreeNode 12 85 12 [1,7,9,10,5,0,3,0,11,2,4] [] [] t129412 = true := by
  decide +kernel
def t129411 : CertTree := (.branch false t165806 [(5,t165807),(8,t165808)])
theorem t129411_ok : checkTreeNode 12 85 12 [1,7,9,10,5,0,3,11,0,2,4] [] [] t129411 = true := by
  dsimp only [t129411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165806_ok,t165807_ok,t165808_ok]
  decide +kernel
def t129410 : CertTree := (.conflictDup 2 4 4 7)
theorem t129410_ok : checkTreeNode 12 85 12 [1,7,9,10,5,11,3,0,0,2,4] [] [] t129410 = true := by
  decide +kernel
def t129409 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t129409_ok : checkTreeNode 12 85 12 [1,7,9,10,5,0,3,0,0,2,4] [11] [] t129409 = true := by
  decide +kernel
def t91896 : CertTree := (.conflictDup 6 8 8 11)
theorem t91896_ok : checkTreeNode 12 85 11 [1,0,8,0,5,0,3,10,7,2,4] [] [] t91896 = true := by
  decide +kernel
def t91895 : CertTree := (.conflictDup 5 7 8 11)
theorem t91895_ok : checkTreeNode 12 85 11 [1,0,8,0,5,10,3,0,7,2,4] [] [] t91895 = true := by
  decide +kernel
def t91894 : CertTree := (.branch false t129469 [(1,t129470),(5,t129471),(7,t129472)])
theorem t91894_ok : checkTreeNode 12 85 11 [1,0,8,10,5,0,3,0,7,2,4] [] [] t91894 = true := by
  dsimp only [t91894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129469_ok,t129470_ok,t129471_ok,t129472_ok]
  decide +kernel
def t91893 : CertTree := (.advance 0 2 t129468)
theorem t91893_ok : checkTreeNode 12 85 11 [1,10,8,0,5,0,3,0,7,2,4] [] [] t91893 = true := by
  dsimp only [t91893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129468_ok]
  decide +kernel
def t91892 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t91892_ok : checkTreeNode 12 85 11 [1,0,8,0,5,0,3,0,7,2,4] [10] [] t91892 = true := by
  decide +kernel
def t91891 : CertTree := (.branch false t129463 [(2,t129464),(3,t129465),(5,t129466),(8,t129467)])
theorem t91891_ok : checkTreeNode 12 85 11 [1,8,0,0,5,0,3,7,0,2,4] [] [] t91891 = true := by
  dsimp only [t91891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129463_ok,t129464_ok,t129465_ok,t129466_ok,t129467_ok]
  decide +kernel
def t91890 : CertTree := (.conflictDup 3 5 8 10)
theorem t91890_ok : checkTreeNode 12 85 11 [1,8,0,7,5,0,3,0,10,2,4] [] [] t91890 = true := by
  decide +kernel
def t91889 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91889_ok : checkTreeNode 12 85 11 [1,8,0,7,5,0,3,10,0,2,4] [] [] t91889 = true := by
  decide +kernel
def t91888 : CertTree := (.branch false t129459 [(2,t129460),(7,t129461),(8,t129462)])
theorem t91888_ok : checkTreeNode 12 85 11 [1,8,0,7,5,10,3,0,0,2,4] [] [] t91888 = true := by
  dsimp only [t91888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129459_ok,t129460_ok,t129461_ok,t129462_ok]
  decide +kernel
def t91887 : CertTree := (.dual 8 [(1,p 0x175ca41c88e62873103186)] [])
theorem t91887_ok : checkTreeNode 12 85 11 [1,8,10,7,5,0,3,0,0,2,4] [] [] t91887 = true := by
  decide +kernel
def t91886 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t91886_ok : checkTreeNode 12 85 11 [1,8,0,7,5,0,3,0,0,2,4] [10] [] t91886 = true := by
  decide +kernel
def t91885 : CertTree := (.advance 6 8 t129458)
theorem t91885_ok : checkTreeNode 12 85 11 [1,9,7,0,5,0,3,8,0,2,4] [] [] t91885 = true := by
  dsimp only [t91885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129458_ok]
  decide +kernel
def t91884 : CertTree := (.conflictDup 0 3 8 11)
theorem t91884_ok : checkTreeNode 12 85 11 [1,8,7,0,5,0,3,0,10,2,4] [] [] t91884 = true := by
  decide +kernel
def t91883 : CertTree := (.branch false t129454 [(3,t129455),(5,t129456),(8,t129457)])
theorem t91883_ok : checkTreeNode 12 85 11 [1,8,7,0,5,0,3,10,0,2,4] [] [] t91883 = true := by
  dsimp only [t91883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129454_ok,t129455_ok,t129456_ok,t129457_ok]
  decide +kernel
def t91882 : CertTree := (.conflictDup 1 3 4 6)
theorem t91882_ok : checkTreeNode 12 85 11 [1,8,7,0,5,10,3,0,0,2,4] [] [] t91882 = true := by
  decide +kernel
def t91881 : CertTree := (.conflictDup 1 3 3 5)
theorem t91881_ok : checkTreeNode 12 85 11 [1,8,7,10,5,0,3,0,0,2,4] [] [] t91881 = true := by
  decide +kernel
def t91880 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t91880_ok : checkTreeNode 12 85 11 [1,8,7,0,5,0,3,0,0,2,4] [10] [] t91880 = true := by
  decide +kernel
def t91879 : CertTree := (.dual 7 [(1,p 0x890628d2c418820c2)] [])
theorem t91879_ok : checkTreeNode 12 85 11 [1,7,0,0,5,0,3,10,9,2,4] [] [] t91879 = true := by
  decide +kernel
def t91878 : CertTree := (.conflictDup 4 6 8 11)
theorem t91878_ok : checkTreeNode 12 85 11 [1,7,0,0,5,10,3,0,9,2,4] [] [] t91878 = true := by
  decide +kernel
def t91877 : CertTree := (.conflictDup 3 5 8 11)
theorem t91877_ok : checkTreeNode 12 85 11 [1,7,0,10,5,0,3,0,9,2,4] [] [] t91877 = true := by
  decide +kernel
def t91876 : CertTree := (.advance 8 10 t129453)
theorem t91876_ok : checkTreeNode 12 85 11 [1,7,10,0,5,0,3,0,9,2,4] [] [] t91876 = true := by
  dsimp only [t91876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129453_ok]
  decide +kernel
def t91875 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t91875_ok : checkTreeNode 12 85 11 [1,7,0,0,5,0,3,0,9,2,4] [10] [] t91875 = true := by
  decide +kernel
def t91874 : CertTree := (.conflictDup 6 8 8 10)
theorem t91874_ok : checkTreeNode 12 85 11 [1,7,0,0,5,0,3,9,10,2,4] [] [] t91874 = true := by
  decide +kernel
def t91873 : CertTree := (.branch false t129449 [(2,t129450),(3,t129451),(8,t129452)])
theorem t91873_ok : checkTreeNode 12 85 11 [1,7,0,0,5,10,3,9,0,2,4] [] [] t91873 = true := by
  dsimp only [t91873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129449_ok,t129450_ok,t129451_ok,t129452_ok]
  decide +kernel
def t91872 : CertTree := (.branch false t129445 [(2,t129446),(5,t129447),(8,t129448)])
theorem t91872_ok : checkTreeNode 12 85 11 [1,7,0,10,5,0,3,9,0,2,4] [] [] t91872 = true := by
  dsimp only [t91872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129445_ok,t129446_ok,t129447_ok,t129448_ok]
  decide +kernel
def t91871 : CertTree := (.branch false t129441 [(3,t129442),(5,t129443),(8,t129444)])
theorem t91871_ok : checkTreeNode 12 85 11 [1,7,10,0,5,0,3,9,0,2,4] [] [] t91871 = true := by
  dsimp only [t91871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129441_ok,t129442_ok,t129443_ok,t129444_ok]
  decide +kernel
def t91870 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t91870_ok : checkTreeNode 12 85 11 [1,7,0,0,5,0,3,9,0,2,4] [10] [] t91870 = true := by
  decide +kernel
def t91869 : CertTree := (.conflictDup 5 7 8 10)
theorem t91869_ok : checkTreeNode 12 85 11 [1,7,0,0,5,9,3,0,10,2,4] [] [] t91869 = true := by
  decide +kernel
def t91868 : CertTree := (.branch false t129437 [(2,t129438),(3,t129439),(8,t129440)])
theorem t91868_ok : checkTreeNode 12 85 11 [1,7,0,0,5,9,3,10,0,2,4] [] [] t91868 = true := by
  dsimp only [t91868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129437_ok,t129438_ok,t129439_ok,t129440_ok]
  decide +kernel
def t91867 : CertTree := (.branch false t129433 [(2,t129434),(7,t129435),(8,t129436)])
theorem t91867_ok : checkTreeNode 12 85 11 [1,7,0,10,5,9,3,0,0,2,4] [] [] t91867 = true := by
  dsimp only [t91867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129433_ok,t129434_ok,t129435_ok,t129436_ok]
  decide +kernel
def t91866 : CertTree := (.conflictDup 1 3 4 7)
theorem t91866_ok : checkTreeNode 12 85 11 [1,7,10,0,5,9,3,0,0,2,4] [] [] t91866 = true := by
  decide +kernel
def t91865 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t91865_ok : checkTreeNode 12 85 11 [1,7,0,0,5,9,3,0,0,2,4] [10] [] t91865 = true := by
  decide +kernel
def t91864 : CertTree := (.branch false t129429 [(2,t129430),(5,t129431),(7,t129432)])
theorem t91864_ok : checkTreeNode 12 85 11 [1,7,0,9,5,0,3,0,10,2,4] [] [] t91864 = true := by
  dsimp only [t91864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129429_ok,t129430_ok,t129431_ok,t129432_ok]
  decide +kernel
def t91863 : CertTree := (.branch false t129425 [(2,t129426),(5,t129427),(8,t129428)])
theorem t91863_ok : checkTreeNode 12 85 11 [1,7,0,9,5,0,3,10,0,2,4] [] [] t91863 = true := by
  dsimp only [t91863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129425_ok,t129426_ok,t129427_ok,t129428_ok]
  decide +kernel
def t91862 : CertTree := (.branch false t129421 [(2,t129422),(7,t129423),(8,t129424)])
theorem t91862_ok : checkTreeNode 12 85 11 [1,7,0,9,5,10,3,0,0,2,4] [] [] t91862 = true := by
  dsimp only [t91862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129421_ok,t129422_ok,t129423_ok,t129424_ok]
  decide +kernel
def t91861 : CertTree := (.branch false t129417 [(5,t129418),(7,t129419),(8,t129420)])
theorem t91861_ok : checkTreeNode 12 85 11 [1,7,10,9,5,0,3,0,0,2,4] [] [] t91861 = true := by
  dsimp only [t91861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129417_ok,t129418_ok,t129419_ok,t129420_ok]
  decide +kernel
def t91860 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t91860_ok : checkTreeNode 12 85 11 [1,7,0,9,5,0,3,0,0,2,4] [10] [] t91860 = true := by
  decide +kernel
def t91859 : CertTree := (.conflictDup 1 3 8 11)
theorem t91859_ok : checkTreeNode 12 85 11 [1,7,9,0,5,0,3,0,10,2,4] [] [] t91859 = true := by
  decide +kernel
def t91858 : CertTree := (.branch false t129413 [(3,t129414),(5,t129415),(8,t129416)])
theorem t91858_ok : checkTreeNode 12 85 11 [1,7,9,0,5,0,3,10,0,2,4] [] [] t91858 = true := by
  dsimp only [t91858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129413_ok,t129414_ok,t129415_ok,t129416_ok]
  decide +kernel
def t91857 : CertTree := (.dual 2 [(1,p 0x1544841c2908)] [])
theorem t91857_ok : checkTreeNode 12 85 11 [1,7,9,0,5,10,3,0,0,2,4] [] [] t91857 = true := by
  decide +kernel
def t91856 : CertTree := (.branch false t129409 [(5,t129410),(7,t129411),(8,t129412)])
theorem t91856_ok : checkTreeNode 12 85 11 [1,7,9,10,5,0,3,0,0,2,4] [] [] t91856 = true := by
  dsimp only [t91856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129409_ok,t129410_ok,t129411_ok,t129412_ok]
  decide +kernel
def t91855 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t91855_ok : checkTreeNode 12 85 11 [1,7,9,0,5,0,3,0,0,2,4] [10] [] t91855 = true := by
  decide +kernel
def t55468 : CertTree := (.branch false t91892 [(1,t91893),(3,t91894),(5,t91895),(7,t91896)])
theorem t55468_ok : checkTreeNode 12 85 10 [1,0,8,0,5,0,3,0,7,2,4] [] [] t55468 = true := by
  dsimp only [t55468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91892_ok,t91893_ok,t91894_ok,t91895_ok,t91896_ok]
  decide +kernel
def t55467 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55467_ok : checkTreeNode 12 85 10 [1,0,8,0,5,0,3,7,9,2,4] [] [] t55467 = true := by
  decide +kernel
def t55466 : CertTree := (.dual 9998 [(714,p 0x5cb4a05a4e2d261492911c83162882),(715,p 0x10840a1082),(1428,p 0xa1082)] [])
theorem t55466_ok : checkTreeNode 12 85 10 [1,0,8,0,5,9,3,7,0,2,4] [] [] t55466 = true := by
  decide +kernel
def t55465 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55465_ok : checkTreeNode 12 85 10 [1,0,8,9,5,0,3,7,0,2,4] [] [] t55465 = true := by
  decide +kernel
def t55464 : CertTree := (.conflictDup 0 2 6 8)
theorem t55464_ok : checkTreeNode 12 85 10 [1,9,8,0,5,0,3,7,0,2,4] [] [] t55464 = true := by
  decide +kernel
def t55463 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55463_ok : checkTreeNode 12 85 10 [1,0,8,0,5,0,3,7,0,2,4] [9] [] t55463 = true := by
  decide +kernel
def t55462 : CertTree := (.advance 6 8 t91891)
theorem t55462_ok : checkTreeNode 12 85 10 [1,8,0,0,5,0,3,7,0,2,4] [] [] t55462 = true := by
  dsimp only [t55462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91891_ok]
  decide +kernel
def t55461 : CertTree := (.conflictDup 3 5 6 8)
theorem t55461_ok : checkTreeNode 12 85 10 [1,0,0,7,5,0,3,9,8,2,4] [] [] t55461 = true := by
  decide +kernel
def t55460 : CertTree := (.conflictDup 4 6 8 11)
theorem t55460_ok : checkTreeNode 12 85 10 [1,0,0,7,5,9,3,0,8,2,4] [] [] t55460 = true := by
  decide +kernel
def t55459 : CertTree := (.dual 20 [(2,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f1cc50e1882)] [])
theorem t55459_ok : checkTreeNode 12 85 10 [1,0,9,7,5,0,3,0,8,2,4] [] [] t55459 = true := by
  decide +kernel
def t55458 : CertTree := (.conflictDup 0 2 8 10)
theorem t55458_ok : checkTreeNode 12 85 10 [1,9,0,7,5,0,3,0,8,2,4] [] [] t55458 = true := by
  decide +kernel
def t55457 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t55457_ok : checkTreeNode 12 85 10 [1,0,0,7,5,0,3,0,8,2,4] [9] [] t55457 = true := by
  decide +kernel
def t55456 : CertTree := (.branch false t91886 [(2,t91887),(5,t91888),(7,t91889),(8,t91890)])
theorem t55456_ok : checkTreeNode 12 85 10 [1,8,0,7,5,0,3,0,0,2,4] [] [] t55456 = true := by
  dsimp only [t55456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91886_ok,t91887_ok,t91888_ok,t91889_ok,t91890_ok]
  decide +kernel
def t55455 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55455_ok : checkTreeNode 12 85 10 [1,0,7,0,5,0,3,9,8,2,4] [] [] t55455 = true := by
  decide +kernel
def t55454 : CertTree := (.conflictDup 4 6 8 11)
theorem t55454_ok : checkTreeNode 12 85 10 [1,0,7,0,5,9,3,0,8,2,4] [] [] t55454 = true := by
  decide +kernel
def t55453 : CertTree := (.conflictDup 3 5 8 11)
theorem t55453_ok : checkTreeNode 12 85 10 [1,0,7,9,5,0,3,0,8,2,4] [] [] t55453 = true := by
  decide +kernel
def t55452 : CertTree := (.conflictDup 0 2 8 10)
theorem t55452_ok : checkTreeNode 12 85 10 [1,9,7,0,5,0,3,0,8,2,4] [] [] t55452 = true := by
  decide +kernel
def t55451 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t55451_ok : checkTreeNode 12 85 10 [1,0,7,0,5,0,3,0,8,2,4] [9] [] t55451 = true := by
  decide +kernel
def t55450 : CertTree := (.conflictDup 6 8 8 10)
theorem t55450_ok : checkTreeNode 12 85 10 [1,0,7,0,5,0,3,8,9,2,4] [] [] t55450 = true := by
  decide +kernel
def t55449 : CertTree := (.dual 9998 [(714,p 0x5cb4a05a4e2d261492911c83162882),(715,p 0x10840a1082),(1428,p 0xa1082)] [])
theorem t55449_ok : checkTreeNode 12 85 10 [1,0,7,0,5,9,3,8,0,2,4] [] [] t55449 = true := by
  decide +kernel
def t55448 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55448_ok : checkTreeNode 12 85 10 [1,0,7,9,5,0,3,8,0,2,4] [] [] t55448 = true := by
  decide +kernel
def t55447 : CertTree := (.advance 0 2 t91885)
theorem t55447_ok : checkTreeNode 12 85 10 [1,9,7,0,5,0,3,8,0,2,4] [] [] t55447 = true := by
  dsimp only [t55447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91885_ok]
  decide +kernel
def t55446 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55446_ok : checkTreeNode 12 85 10 [1,0,7,0,5,0,3,8,0,2,4] [9] [] t55446 = true := by
  decide +kernel
def t55445 : CertTree := (.branch false t91880 [(3,t91881),(5,t91882),(7,t91883),(8,t91884)])
theorem t55445_ok : checkTreeNode 12 85 10 [1,8,7,0,5,0,3,0,0,2,4] [] [] t55445 = true := by
  dsimp only [t55445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91880_ok,t91881_ok,t91882_ok,t91883_ok,t91884_ok]
  decide +kernel
def t55444 : CertTree := (.branch false t91875 [(2,t91876),(3,t91877),(5,t91878),(7,t91879)])
theorem t55444_ok : checkTreeNode 12 85 10 [1,7,0,0,5,0,3,0,9,2,4] [] [] t55444 = true := by
  dsimp only [t55444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91875_ok,t91876_ok,t91877_ok,t91878_ok,t91879_ok]
  decide +kernel
def t55443 : CertTree := (.branch false t91870 [(2,t91871),(3,t91872),(5,t91873),(8,t91874)])
theorem t55443_ok : checkTreeNode 12 85 10 [1,7,0,0,5,0,3,9,0,2,4] [] [] t55443 = true := by
  dsimp only [t55443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91870_ok,t91871_ok,t91872_ok,t91873_ok,t91874_ok]
  decide +kernel
def t55442 : CertTree := (.branch false t91865 [(2,t91866),(3,t91867),(7,t91868),(8,t91869)])
theorem t55442_ok : checkTreeNode 12 85 10 [1,7,0,0,5,9,3,0,0,2,4] [] [] t55442 = true := by
  dsimp only [t55442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91865_ok,t91866_ok,t91867_ok,t91868_ok,t91869_ok]
  decide +kernel
def t55441 : CertTree := (.branch false t91860 [(2,t91861),(5,t91862),(7,t91863),(8,t91864)])
theorem t55441_ok : checkTreeNode 12 85 10 [1,7,0,9,5,0,3,0,0,2,4] [] [] t55441 = true := by
  dsimp only [t55441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91860_ok,t91861_ok,t91862_ok,t91863_ok,t91864_ok]
  decide +kernel
def t55440 : CertTree := (.branch false t91855 [(3,t91856),(5,t91857),(7,t91858),(8,t91859)])
theorem t55440_ok : checkTreeNode 12 85 10 [1,7,9,0,5,0,3,0,0,2,4] [] [] t55440 = true := by
  dsimp only [t55440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91855_ok,t91856_ok,t91857_ok,t91858_ok,t91859_ok]
  decide +kernel
def t55439 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t55439_ok : checkTreeNode 12 85 10 [1,7,0,0,5,0,3,0,0,2,4] [9] [] t55439 = true := by
  decide +kernel
def t29679 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t29679_ok : checkTreeNode 12 85 9 [1,0,0,0,5,0,3,8,7,2,4] [] [] t29679 = true := by
  decide +kernel
def t29678 : CertTree := (.conflictDup 4 6 8 11)
theorem t29678_ok : checkTreeNode 12 85 9 [1,0,0,0,5,8,3,0,7,2,4] [] [] t29678 = true := by
  decide +kernel
def t29677 : CertTree := (.conflictDup 3 5 8 11)
theorem t29677_ok : checkTreeNode 12 85 9 [1,0,0,8,5,0,3,0,7,2,4] [] [] t29677 = true := by
  decide +kernel
def t29676 : CertTree := (.advance 8 10 t55468)
theorem t29676_ok : checkTreeNode 12 85 9 [1,0,8,0,5,0,3,0,7,2,4] [] [] t29676 = true := by
  dsimp only [t29676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55468_ok]
  decide +kernel
def t29675 : CertTree := (.conflictDup 0 2 8 10)
theorem t29675_ok : checkTreeNode 12 85 9 [1,8,0,0,5,0,3,0,7,2,4] [] [] t29675 = true := by
  decide +kernel
def t29674 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t29674_ok : checkTreeNode 12 85 9 [1,0,0,0,5,0,3,0,7,2,4] [8] [] t29674 = true := by
  decide +kernel
def t29673 : CertTree := (.conflictDup 6 8 8 10)
theorem t29673_ok : checkTreeNode 12 85 9 [1,0,0,0,5,0,3,7,8,2,4] [] [] t29673 = true := by
  decide +kernel
def t29672 : CertTree := (.dual 10005 [(556,p 0xb96940b49c5a4c2d25227962882),(555,p 0x2d291638e1882),(1667,p 0x10840a1082)] [])
theorem t29672_ok : checkTreeNode 12 85 9 [1,0,0,0,5,8,3,7,0,2,4] [] [] t29672 = true := by
  decide +kernel
def t29671 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t29671_ok : checkTreeNode 12 85 9 [1,0,0,8,5,0,3,7,0,2,4] [] [] t29671 = true := by
  decide +kernel
def t29670 : CertTree := (.branch false t55463 [(1,t55464),(3,t55465),(5,t55466),(8,t55467)])
theorem t29670_ok : checkTreeNode 12 85 9 [1,0,8,0,5,0,3,7,0,2,4] [] [] t29670 = true := by
  dsimp only [t29670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55463_ok,t55464_ok,t55465_ok,t55466_ok,t55467_ok]
  decide +kernel
def t29669 : CertTree := (.advance 0 2 t55462)
theorem t29669_ok : checkTreeNode 12 85 9 [1,8,0,0,5,0,3,7,0,2,4] [] [] t29669 = true := by
  dsimp only [t29669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55462_ok]
  decide +kernel
def t29668 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t29668_ok : checkTreeNode 12 85 9 [1,0,0,0,5,0,3,7,0,2,4] [8] [] t29668 = true := by
  decide +kernel
def t29667 : CertTree := (.branch false t55457 [(1,t55458),(2,t55459),(5,t55460),(7,t55461)])
theorem t29667_ok : checkTreeNode 12 85 9 [1,0,0,7,5,0,3,0,8,2,4] [] [] t29667 = true := by
  dsimp only [t29667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55457_ok,t55458_ok,t55459_ok,t55460_ok,t55461_ok]
  decide +kernel
def t29666 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t29666_ok : checkTreeNode 12 85 9 [1,0,0,7,5,0,3,8,0,2,4] [] [] t29666 = true := by
  decide +kernel
def t29665 : CertTree := (.dual 10003 [(244,p 0xbae5a0e290610828841079a3082),(244,p 0xbae5a0e29061082884107962882),(244,p 0xbae5a0e25061082884107962882),(731,p 0x5c842048a1082),(1098,p 0xa1082)] [])
theorem t29665_ok : checkTreeNode 12 85 9 [1,0,0,7,5,8,3,0,0,2,4] [] [] t29665 = true := by
  decide +kernel
def t29664 : CertTree := (.dual 5001 [(469,p 0xbae520e44731439881cc3162882),(156,p 0x5d729071e398a18c4162882)] [])
theorem t29664_ok : checkTreeNode 12 85 9 [1,0,8,7,5,0,3,0,0,2,4] [] [] t29664 = true := by
  decide +kernel
def t29663 : CertTree := (.advance 0 2 t55456)
theorem t29663_ok : checkTreeNode 12 85 9 [1,8,0,7,5,0,3,0,0,2,4] [] [] t29663 = true := by
  dsimp only [t29663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55456_ok]
  decide +kernel
def t29662 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t29662_ok : checkTreeNode 12 85 9 [1,0,0,7,5,0,3,0,0,2,4] [8] [] t29662 = true := by
  decide +kernel
def t29661 : CertTree := (.branch false t55451 [(1,t55452),(3,t55453),(5,t55454),(7,t55455)])
theorem t29661_ok : checkTreeNode 12 85 9 [1,0,7,0,5,0,3,0,8,2,4] [] [] t29661 = true := by
  dsimp only [t29661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55451_ok,t55452_ok,t55453_ok,t55454_ok,t55455_ok]
  decide +kernel
def t29660 : CertTree := (.branch false t55446 [(1,t55447),(3,t55448),(5,t55449),(8,t55450)])
theorem t29660_ok : checkTreeNode 12 85 9 [1,0,7,0,5,0,3,8,0,2,4] [] [] t29660 = true := by
  dsimp only [t29660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55446_ok,t55447_ok,t55448_ok,t55449_ok,t55450_ok]
  decide +kernel
def t29659 : CertTree := (.dual 10003 [(139,p 0xbae5a0e2d0614828f1c83162882),(278,p 0xbae5a0e290610828f1c83162882),(1250,p 0x5d1210710830b10830e1882),(416,p 0x2e890838b10830e1882)] [])
theorem t29659_ok : checkTreeNode 12 85 9 [1,0,7,0,5,8,3,0,0,2,4] [] [] t29659 = true := by
  decide +kernel
def t29658 : CertTree := (.dual 5001 [(469,p 0xbae520e44731439881cc3162882),(156,p 0x5d729071e398a18c4162882)] [])
theorem t29658_ok : checkTreeNode 12 85 9 [1,0,7,8,5,0,3,0,0,2,4] [] [] t29658 = true := by
  decide +kernel
def t29657 : CertTree := (.advance 0 2 t55445)
theorem t29657_ok : checkTreeNode 12 85 9 [1,8,7,0,5,0,3,0,0,2,4] [] [] t29657 = true := by
  dsimp only [t29657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55445_ok]
  decide +kernel
def t29656 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t29656_ok : checkTreeNode 12 85 9 [1,0,7,0,5,0,3,0,0,2,4] [8] [] t29656 = true := by
  decide +kernel
def t29655 : CertTree := (.branch false t55439 [(2,t55440),(3,t55441),(5,t55442),(7,t55443),(8,t55444)])
theorem t29655_ok : checkTreeNode 12 85 9 [1,7,0,0,5,0,3,0,0,2,4] [] [] t29655 = true := by
  dsimp only [t29655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55439_ok,t55440_ok,t55441_ok,t55442_ok,t55443_ok,t55444_ok]
  decide +kernel
def t15107 : CertTree := (.branch false t29674 [(1,t29675),(2,t29676),(3,t29677),(5,t29678),(7,t29679)])
theorem t15107_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,3,0,7,2,4] [] [] t15107 = true := by
  dsimp only [t15107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29674_ok,t29675_ok,t29676_ok,t29677_ok,t29678_ok,t29679_ok]
  decide +kernel
def t15106 : CertTree := (.branch false t29668 [(1,t29669),(2,t29670),(3,t29671),(5,t29672),(8,t29673)])
theorem t15106_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,3,7,0,2,4] [] [] t15106 = true := by
  dsimp only [t15106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29668_ok,t29669_ok,t29670_ok,t29671_ok,t29672_ok,t29673_ok]
  decide +kernel
def t15105 : CertTree := (.dual 10000 [(51,p 0x175cb41c5a0c2d052a89e3882),(306,p 0x175cb41c5a0c2d052289e3882),(51,p 0x175cb41c5a0c2d052279a3082),(51,p 0x5d121071a38e1882),(1157,p 0x5d121071638e1882),(51,p 0x2e421014840a1082),(136,p 0x421010840a1082)] [])
theorem t15105_ok : checkTreeNode 12 85 8 [1,0,0,0,5,7,3,0,0,2,4] [] [] t15105 = true := by
  decide +kernel
def t15104 : CertTree := (.branch false t29662 [(1,t29663),(2,t29664),(5,t29665),(7,t29666),(8,t29667)])
theorem t15104_ok : checkTreeNode 12 85 8 [1,0,0,7,5,0,3,0,0,2,4] [] [] t15104 = true := by
  dsimp only [t15104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29662_ok,t29663_ok,t29664_ok,t29665_ok,t29666_ok,t29667_ok]
  decide +kernel
def t15103 : CertTree := (.branch false t29656 [(1,t29657),(3,t29658),(5,t29659),(7,t29660),(8,t29661)])
theorem t15103_ok : checkTreeNode 12 85 8 [1,0,7,0,5,0,3,0,0,2,4] [] [] t15103 = true := by
  dsimp only [t15103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29656_ok,t29657_ok,t29658_ok,t29659_ok,t29660_ok,t29661_ok]
  decide +kernel
def t15102 : CertTree := (.advance 0 2 t29655)
theorem t15102_ok : checkTreeNode 12 85 8 [1,7,0,0,5,0,3,0,0,2,4] [] [] t15102 = true := by
  dsimp only [t15102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29655_ok]
  decide +kernel
def t15101 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t15101_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,3,0,0,2,4] [7] [] t15101 = true := by
  decide +kernel
def t7103 : CertTree := (.branch false t15101 [(1,t15102),(2,t15103),(3,t15104),(5,t15105),(7,t15106),(8,t15107)])
theorem t7103_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,3,0,0,2,4] [] [] t7103 = true := by
  dsimp only [t7103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15101_ok,t15102_ok,t15103_ok,t15104_ok,t15105_ok,t15106_ok,t15107_ok]
  decide +kernel
def t2780 : CertTree := (.advance 9 11 t7103)
theorem t2780_ok : checkTreeNode 12 85 6 [1,0,0,0,5,0,3,0,0,2,4] [] [] t2780 = true := by
  dsimp only [t2780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7103_ok]
  decide +kernel
end Pure12L85
