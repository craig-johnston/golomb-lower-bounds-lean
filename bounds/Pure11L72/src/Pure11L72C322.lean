import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205721 : CertTree := (.conflictDup 3 6 7 9)
theorem t205721_ok : checkTreeNode 11 72 13 [2,3,0,8,1,10,4,12,7,6] [] [] t205721 = true := by
  decide +kernel
def t205720 : CertTree := (.conflictDup 1 3 4 7)
theorem t205720_ok : checkTreeNode 11 72 13 [2,3,12,8,1,10,4,0,7,6] [] [] t205720 = true := by
  decide +kernel
def t205719 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205719_ok : checkTreeNode 11 72 13 [2,3,0,8,1,10,4,0,7,6] [12] [] t205719 = true := by
  decide +kernel
def t205718 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t205718_ok : checkTreeNode 11 72 13 [2,3,0,9,1,12,4,7,8,6] [] [] t205718 = true := by
  decide +kernel
def t205717 : CertTree := (.conflictDup 2 4 7 10)
theorem t205717_ok : checkTreeNode 11 72 13 [2,3,12,9,1,0,4,7,8,6] [] [] t205717 = true := by
  decide +kernel
def t205716 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205716_ok : checkTreeNode 11 72 13 [2,3,0,9,1,0,4,7,8,6] [12] [] t205716 = true := by
  decide +kernel
def t205715 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t205715_ok : checkTreeNode 11 72 13 [2,3,6,0,1,12,4,10,8,7] [] [] t205715 = true := by
  decide +kernel
def t205714 : CertTree := (.conflictDup 2 4 7 9)
theorem t205714_ok : checkTreeNode 11 72 13 [2,3,6,12,1,0,4,10,8,7] [] [] t205714 = true := by
  decide +kernel
def t205713 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t205713_ok : checkTreeNode 11 72 13 [2,3,6,0,1,0,4,10,8,7] [12] [] t205713 = true := by
  decide +kernel
def t180842 : CertTree := (.conflictDup 3 6 7 10)
theorem t180842_ok : checkTreeNode 11 72 12 [2,3,0,9,1,11,4,8,7,6] [] [] t180842 = true := by
  decide +kernel
def t180841 : CertTree := (.conflictDup 2 5 7 10)
theorem t180841_ok : checkTreeNode 11 72 12 [2,3,11,9,1,0,4,8,7,6] [] [] t180841 = true := by
  decide +kernel
def t180840 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180840_ok : checkTreeNode 11 72 12 [2,3,0,9,1,0,4,8,7,6] [11] [] t180840 = true := by
  decide +kernel
def t180839 : CertTree := (.dual 9999 [(1111,p 0x2c518828c2)] [])
theorem t180839_ok : checkTreeNode 11 72 12 [2,3,0,8,1,11,4,10,7,6] [] [] t180839 = true := by
  decide +kernel
def t180838 : CertTree := (.conflictDup 1 5 7 10)
theorem t180838_ok : checkTreeNode 11 72 12 [2,3,11,8,1,0,4,10,7,6] [] [] t180838 = true := by
  decide +kernel
def t180837 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180837_ok : checkTreeNode 11 72 12 [2,3,0,8,1,0,4,10,7,6] [11] [] t180837 = true := by
  decide +kernel
def t180836 : CertTree := (.branch false t205719 [(2,t205720),(7,t205721)])
theorem t180836_ok : checkTreeNode 11 72 12 [2,3,0,8,1,10,4,0,7,6] [] [] t180836 = true := by
  dsimp only [t180836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205719_ok,t205720_ok,t205721_ok]
  decide +kernel
def t180835 : CertTree := (.branch false t205716 [(2,t205717),(5,t205718)])
theorem t180835_ok : checkTreeNode 11 72 12 [2,3,0,9,1,0,4,7,8,6] [] [] t180835 = true := by
  dsimp only [t180835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205716_ok,t205717_ok,t205718_ok]
  decide +kernel
def t180834 : CertTree := (.conflictDup 0 3 4 6)
theorem t180834_ok : checkTreeNode 11 72 12 [2,3,7,0,1,11,4,9,8,6] [] [] t180834 = true := by
  decide +kernel
def t180833 : CertTree := (.conflictDup 0 4 7 10)
theorem t180833_ok : checkTreeNode 11 72 12 [2,3,7,11,1,0,4,9,8,6] [] [] t180833 = true := by
  decide +kernel
def t180832 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t180832_ok : checkTreeNode 11 72 12 [2,3,7,0,1,0,4,9,8,6] [11] [] t180832 = true := by
  decide +kernel
def t180831 : CertTree := (.conflictDup 3 6 7 10)
theorem t180831_ok : checkTreeNode 11 72 12 [2,3,0,9,1,11,4,8,6,7] [] [] t180831 = true := by
  decide +kernel
def t180830 : CertTree := (.conflictDup 2 5 7 10)
theorem t180830_ok : checkTreeNode 11 72 12 [2,3,11,9,1,0,4,8,6,7] [] [] t180830 = true := by
  decide +kernel
def t180829 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180829_ok : checkTreeNode 11 72 12 [2,3,0,9,1,0,4,8,6,7] [11] [] t180829 = true := by
  decide +kernel
def t180828 : CertTree := (.branch false t205713 [(3,t205714),(5,t205715)])
theorem t180828_ok : checkTreeNode 11 72 12 [2,3,6,0,1,0,4,10,8,7] [] [] t180828 = true := by
  dsimp only [t180828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205713_ok,t205714_ok,t205715_ok]
  decide +kernel
def t147202 : CertTree := (.branch false t180840 [(2,t180841),(5,t180842)])
theorem t147202_ok : checkTreeNode 11 72 11 [2,3,0,9,1,0,4,8,7,6] [] [] t147202 = true := by
  dsimp only [t147202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180840_ok,t180841_ok,t180842_ok]
  decide +kernel
def t147201 : CertTree := (.branch false t180837 [(2,t180838),(5,t180839)])
theorem t147201_ok : checkTreeNode 11 72 11 [2,3,0,8,1,0,4,10,7,6] [] [] t147201 = true := by
  dsimp only [t147201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180837_ok,t180838_ok,t180839_ok]
  decide +kernel
def t147200 : CertTree := (.advance 4 6 t180836)
theorem t147200_ok : checkTreeNode 11 72 11 [2,3,0,8,1,10,4,0,7,6] [] [] t147200 = true := by
  dsimp only [t147200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180836_ok]
  decide +kernel
def t147199 : CertTree := (.conflictDup 1 3 8 10)
theorem t147199_ok : checkTreeNode 11 72 11 [2,3,10,8,1,0,4,0,7,6] [] [] t147199 = true := by
  decide +kernel
def t147198 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t147198_ok : checkTreeNode 11 72 11 [2,3,0,8,1,0,4,0,7,6] [10] [] t147198 = true := by
  decide +kernel
def t147197 : CertTree := (.advance 6 8 t180835)
theorem t147197_ok : checkTreeNode 11 72 11 [2,3,0,9,1,0,4,7,8,6] [] [] t147197 = true := by
  dsimp only [t147197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180835_ok]
  decide +kernel
def t147196 : CertTree := (.branch false t180832 [(3,t180833),(5,t180834)])
theorem t147196_ok : checkTreeNode 11 72 11 [2,3,7,0,1,0,4,9,8,6] [] [] t147196 = true := by
  dsimp only [t147196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180832_ok,t180833_ok,t180834_ok]
  decide +kernel
def t147195 : CertTree := (.branch false t180829 [(2,t180830),(5,t180831)])
theorem t147195_ok : checkTreeNode 11 72 11 [2,3,0,9,1,0,4,8,6,7] [] [] t147195 = true := by
  dsimp only [t147195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180829_ok,t180830_ok,t180831_ok]
  decide +kernel
def t147194 : CertTree := (.advance 0 3 t180828)
theorem t147194_ok : checkTreeNode 11 72 11 [2,3,6,0,1,0,4,10,8,7] [] [] t147194 = true := by
  dsimp only [t147194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180828_ok]
  decide +kernel
def t147193 : CertTree := (.conflictDup 4 7 8 10)
theorem t147193_ok : checkTreeNode 11 72 11 [2,3,6,0,1,10,4,0,8,7] [] [] t147193 = true := by
  decide +kernel
def t147192 : CertTree := (.conflictDup 0 3 3 5)
theorem t147192_ok : checkTreeNode 11 72 11 [2,3,6,10,1,0,4,0,8,7] [] [] t147192 = true := by
  decide +kernel
def t147191 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t147191_ok : checkTreeNode 11 72 11 [2,3,6,0,1,0,4,0,8,7] [10] [] t147191 = true := by
  decide +kernel
def t107920 : CertTree := (.conflictDup 5 7 8 10)
theorem t107920_ok : checkTreeNode 11 72 10 [2,3,0,0,1,9,4,8,7,6] [] [] t107920 = true := by
  decide +kernel
def t107919 : CertTree := (.advance 3 5 t147202)
theorem t107919_ok : checkTreeNode 11 72 10 [2,3,0,9,1,0,4,8,7,6] [] [] t107919 = true := by
  dsimp only [t107919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147202_ok]
  decide +kernel
def t107918 : CertTree := (.conflictDup 1 3 6 8)
theorem t107918_ok : checkTreeNode 11 72 10 [2,3,9,0,1,0,4,8,7,6] [] [] t107918 = true := by
  decide +kernel
def t107917 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t107917_ok : checkTreeNode 11 72 10 [2,3,0,0,1,0,4,8,7,6] [9] [] t107917 = true := by
  decide +kernel
def t107916 : CertTree := (.branch false t147198 [(2,t147199),(5,t147200),(7,t147201)])
theorem t107916_ok : checkTreeNode 11 72 10 [2,3,0,8,1,0,4,0,7,6] [] [] t107916 = true := by
  dsimp only [t107916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147198_ok,t147199_ok,t147200_ok,t147201_ok]
  decide +kernel
def t107915 : CertTree := (.conflictDup 4 7 8 10)
theorem t107915_ok : checkTreeNode 11 72 10 [2,3,0,0,1,9,4,7,8,6] [] [] t107915 = true := by
  decide +kernel
def t107914 : CertTree := (.advance 3 5 t147197)
theorem t107914_ok : checkTreeNode 11 72 10 [2,3,0,9,1,0,4,7,8,6] [] [] t107914 = true := by
  dsimp only [t107914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147197_ok]
  decide +kernel
def t107913 : CertTree := (.conflictDup 0 3 8 10)
theorem t107913_ok : checkTreeNode 11 72 10 [2,3,9,0,1,0,4,7,8,6] [] [] t107913 = true := by
  decide +kernel
def t107912 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t107912_ok : checkTreeNode 11 72 10 [2,3,0,0,1,0,4,7,8,6] [9] [] t107912 = true := by
  decide +kernel
def t107911 : CertTree := (.advance 1 3 t147196)
theorem t107911_ok : checkTreeNode 11 72 10 [2,3,7,0,1,0,4,9,8,6] [] [] t107911 = true := by
  dsimp only [t107911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147196_ok]
  decide +kernel
def t107910 : CertTree := (.conflictDup 4 7 8 10)
theorem t107910_ok : checkTreeNode 11 72 10 [2,3,7,0,1,9,4,0,8,6] [] [] t107910 = true := by
  decide +kernel
def t107909 : CertTree := (.conflictDup 1 3 3 5)
theorem t107909_ok : checkTreeNode 11 72 10 [2,3,7,9,1,0,4,0,8,6] [] [] t107909 = true := by
  decide +kernel
def t107908 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t107908_ok : checkTreeNode 11 72 10 [2,3,7,0,1,0,4,0,8,6] [9] [] t107908 = true := by
  decide +kernel
def t107907 : CertTree := (.conflictDup 5 7 8 10)
theorem t107907_ok : checkTreeNode 11 72 10 [2,3,0,0,1,9,4,8,6,7] [] [] t107907 = true := by
  decide +kernel
def t107906 : CertTree := (.advance 3 5 t147195)
theorem t107906_ok : checkTreeNode 11 72 10 [2,3,0,9,1,0,4,8,6,7] [] [] t107906 = true := by
  dsimp only [t107906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147195_ok]
  decide +kernel
def t107905 : CertTree := (.conflictDup 0 3 7 9)
theorem t107905_ok : checkTreeNode 11 72 10 [2,3,9,0,1,0,4,8,6,7] [] [] t107905 = true := by
  decide +kernel
def t107904 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t107904_ok : checkTreeNode 11 72 10 [2,3,0,0,1,0,4,8,6,7] [9] [] t107904 = true := by
  decide +kernel
def t107903 : CertTree := (.dual 11 [(1,p 0x44831468a41852082902),(1,p 0x3c73142908)] [])
theorem t107903_ok : checkTreeNode 11 72 10 [2,3,7,0,1,0,4,9,6,8] [] [] t107903 = true := by
  decide +kernel
def t107902 : CertTree := (.conflictDup 4 7 8 10)
theorem t107902_ok : checkTreeNode 11 72 10 [2,3,7,0,1,9,4,0,6,8] [] [] t107902 = true := by
  decide +kernel
def t107901 : CertTree := (.conflictDup 1 3 3 5)
theorem t107901_ok : checkTreeNode 11 72 10 [2,3,7,9,1,0,4,0,6,8] [] [] t107901 = true := by
  decide +kernel
def t107900 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t107900_ok : checkTreeNode 11 72 10 [2,3,7,0,1,0,4,0,6,8] [9] [] t107900 = true := by
  decide +kernel
def t107899 : CertTree := (.conflictDup 4 7 7 9)
theorem t107899_ok : checkTreeNode 11 72 10 [2,3,0,0,1,9,4,6,8,7] [] [] t107899 = true := by
  decide +kernel
def t107898 : CertTree := (.conflictDup 3 5 6 8)
theorem t107898_ok : checkTreeNode 11 72 10 [2,3,0,9,1,0,4,6,8,7] [] [] t107898 = true := by
  decide +kernel
def t107897 : CertTree := (.conflictDup 0 3 7 9)
theorem t107897_ok : checkTreeNode 11 72 10 [2,3,9,0,1,0,4,6,8,7] [] [] t107897 = true := by
  decide +kernel
def t107896 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t107896_ok : checkTreeNode 11 72 10 [2,3,0,0,1,0,4,6,8,7] [9] [] t107896 = true := by
  decide +kernel
def t107895 : CertTree := (.branch false t147191 [(3,t147192),(5,t147193),(7,t147194)])
theorem t107895_ok : checkTreeNode 11 72 10 [2,3,6,0,1,0,4,0,8,7] [] [] t107895 = true := by
  dsimp only [t107895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147191_ok,t147192_ok,t147193_ok,t147194_ok]
  decide +kernel
def t68487 : CertTree := (.branch false t107917 [(2,t107918),(3,t107919),(5,t107920)])
theorem t68487_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,4,8,7,6] [] [] t68487 = true := by
  dsimp only [t68487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107917_ok,t107918_ok,t107919_ok,t107920_ok]
  decide +kernel
def t68486 : CertTree := (.conflictDup 4 7 8 10)
theorem t68486_ok : checkTreeNode 11 72 9 [2,3,0,0,1,8,4,0,7,6] [] [] t68486 = true := by
  decide +kernel
def t68485 : CertTree := (.advance 3 5 t107916)
theorem t68485_ok : checkTreeNode 11 72 9 [2,3,0,8,1,0,4,0,7,6] [] [] t68485 = true := by
  dsimp only [t68485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107916_ok]
  decide +kernel
def t68484 : CertTree := (.conflictDup 0 3 8 10)
theorem t68484_ok : checkTreeNode 11 72 9 [2,3,8,0,1,0,4,0,7,6] [] [] t68484 = true := by
  decide +kernel
def t68483 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t68483_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,4,0,7,6] [8] [] t68483 = true := by
  decide +kernel
def t68482 : CertTree := (.branch false t107912 [(2,t107913),(3,t107914),(5,t107915)])
theorem t68482_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,4,7,8,6] [] [] t68482 = true := by
  dsimp only [t68482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107912_ok,t107913_ok,t107914_ok,t107915_ok]
  decide +kernel
def t68481 : CertTree := (.dual 9998 [(571,p 0x54a4a0524e292614928f34618830c2),(858,p 0xa94940d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t68481_ok : checkTreeNode 11 72 9 [2,3,0,0,1,8,4,7,0,6] [] [] t68481 = true := by
  decide +kernel
def t68480 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t68480_ok : checkTreeNode 11 72 9 [2,3,0,8,1,0,4,7,0,6] [] [] t68480 = true := by
  decide +kernel
def t68479 : CertTree := (.conflictDup 1 3 6 8)
theorem t68479_ok : checkTreeNode 11 72 9 [2,3,8,0,1,0,4,7,0,6] [] [] t68479 = true := by
  decide +kernel
def t68478 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t68478_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,4,7,0,6] [8] [] t68478 = true := by
  decide +kernel
def t68477 : CertTree := (.branch false t107908 [(3,t107909),(5,t107910),(7,t107911)])
theorem t68477_ok : checkTreeNode 11 72 9 [2,3,7,0,1,0,4,0,8,6] [] [] t68477 = true := by
  dsimp only [t68477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107908_ok,t107909_ok,t107910_ok,t107911_ok]
  decide +kernel
def t68476 : CertTree := (.conflictDup 0 3 6 8)
theorem t68476_ok : checkTreeNode 11 72 9 [2,3,7,0,1,0,4,8,0,6] [] [] t68476 = true := by
  decide +kernel
def t68475 : CertTree := (.conflictDup 0 3 5 7)
theorem t68475_ok : checkTreeNode 11 72 9 [2,3,7,0,1,8,4,0,0,6] [] [] t68475 = true := by
  decide +kernel
def t68474 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t68474_ok : checkTreeNode 11 72 9 [2,3,7,8,1,0,4,0,0,6] [] [] t68474 = true := by
  decide +kernel
def t68473 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t68473_ok : checkTreeNode 11 72 9 [2,3,7,0,1,0,4,0,0,6] [8] [] t68473 = true := by
  decide +kernel
def t68472 : CertTree := (.branch false t107904 [(2,t107905),(3,t107906),(5,t107907)])
theorem t68472_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,4,8,6,7] [] [] t68472 = true := by
  dsimp only [t68472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107904_ok,t107905_ok,t107906_ok,t107907_ok]
  decide +kernel
def t68471 : CertTree := (.conflictDup 4 7 8 10)
theorem t68471_ok : checkTreeNode 11 72 9 [2,3,0,0,1,8,4,0,6,7] [] [] t68471 = true := by
  decide +kernel
def t68470 : CertTree := (.dual 10000 [(556,p 0x2a520e4c931439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] [])
theorem t68470_ok : checkTreeNode 11 72 9 [2,3,0,8,1,0,4,0,6,7] [] [] t68470 = true := by
  decide +kernel
def t68469 : CertTree := (.conflictDup 0 3 8 10)
theorem t68469_ok : checkTreeNode 11 72 9 [2,3,8,0,1,0,4,0,6,7] [] [] t68469 = true := by
  decide +kernel
def t68468 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t68468_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,4,0,6,7] [8] [] t68468 = true := by
  decide +kernel
def t68467 : CertTree := (.branch false t107900 [(3,t107901),(5,t107902),(7,t107903)])
theorem t68467_ok : checkTreeNode 11 72 9 [2,3,7,0,1,0,4,0,6,8] [] [] t68467 = true := by
  dsimp only [t68467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107900_ok,t107901_ok,t107902_ok,t107903_ok]
  decide +kernel
def t68466 : CertTree := (.conflictDup 0 3 6 8)
theorem t68466_ok : checkTreeNode 11 72 9 [2,3,7,0,1,0,4,8,6,0] [] [] t68466 = true := by
  decide +kernel
def t68465 : CertTree := (.conflictDup 0 3 5 7)
theorem t68465_ok : checkTreeNode 11 72 9 [2,3,7,0,1,8,4,0,6,0] [] [] t68465 = true := by
  decide +kernel
def t68464 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t68464_ok : checkTreeNode 11 72 9 [2,3,7,8,1,0,4,0,6,0] [] [] t68464 = true := by
  decide +kernel
def t68463 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t68463_ok : checkTreeNode 11 72 9 [2,3,7,0,1,0,4,0,6,0] [8] [] t68463 = true := by
  decide +kernel
def t68462 : CertTree := (.branch false t107896 [(2,t107897),(3,t107898),(5,t107899)])
theorem t68462_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,4,6,8,7] [] [] t68462 = true := by
  dsimp only [t68462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107896_ok,t107897_ok,t107898_ok,t107899_ok]
  decide +kernel
def t68461 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t68461_ok : checkTreeNode 11 72 9 [2,3,0,0,1,8,4,6,0,7] [] [] t68461 = true := by
  decide +kernel
def t68460 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t68460_ok : checkTreeNode 11 72 9 [2,3,0,8,1,0,4,6,0,7] [] [] t68460 = true := by
  decide +kernel
def t68459 : CertTree := (.dual 11 [(1,p 0x54a4a0524e44831468a41852082902),(1,p 0x5494a04a4e3c73142908)] [])
theorem t68459_ok : checkTreeNode 11 72 9 [2,3,8,0,1,0,4,6,0,7] [] [] t68459 = true := by
  decide +kernel
def t68458 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t68458_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,4,6,0,7] [8] [] t68458 = true := by
  decide +kernel
def t68457 : CertTree := (.advance 1 3 t107895)
theorem t68457_ok : checkTreeNode 11 72 9 [2,3,6,0,1,0,4,0,8,7] [] [] t68457 = true := by
  dsimp only [t68457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107895_ok]
  decide +kernel
def t68456 : CertTree := (.dual 10001 [(1111,p 0x54a4a0524e44831468a41852082902),(556,p 0x25291e398a),(2777,p 0x4a52)] [])
theorem t68456_ok : checkTreeNode 11 72 9 [2,3,6,0,1,0,4,8,0,7] [] [] t68456 = true := by
  decide +kernel
def t68455 : CertTree := (.conflictDup 1 3 4 6)
theorem t68455_ok : checkTreeNode 11 72 9 [2,3,6,0,1,8,4,0,0,7] [] [] t68455 = true := by
  decide +kernel
def t68454 : CertTree := (.conflictDup 1 3 3 5)
theorem t68454_ok : checkTreeNode 11 72 9 [2,3,6,8,1,0,4,0,0,7] [] [] t68454 = true := by
  decide +kernel
def t68453 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t68453_ok : checkTreeNode 11 72 9 [2,3,6,0,1,0,4,0,0,7] [8] [] t68453 = true := by
  decide +kernel
def t36853 : CertTree := (.branch false t68483 [(2,t68484),(3,t68485),(5,t68486),(7,t68487)])
theorem t36853_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,4,0,7,6] [] [] t36853 = true := by
  dsimp only [t36853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68483_ok,t68484_ok,t68485_ok,t68486_ok,t68487_ok]
  decide +kernel
def t36852 : CertTree := (.branch false t68478 [(2,t68479),(3,t68480),(5,t68481),(8,t68482)])
theorem t36852_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,4,7,0,6] [] [] t36852 = true := by
  dsimp only [t36852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68478_ok,t68479_ok,t68480_ok,t68481_ok,t68482_ok]
  decide +kernel
def t36851 : CertTree := (.dual 9998 [(526,p 0xaaa520e29061482913c618830c2),(1053,p 0x2a990838b1c318818c2),(1579,p 0x4a52)] [])
theorem t36851_ok : checkTreeNode 11 72 8 [2,3,0,0,1,7,4,0,0,6] [] [] t36851 = true := by
  decide +kernel
def t36850 : CertTree := (.dual 9998 [(169,p 0xaaa520e54a31449883c718830c2),(848,p 0xaaa520e44831439882c518828c2),(847,p 0x264210)] [])
theorem t36850_ok : checkTreeNode 11 72 8 [2,3,0,7,1,0,4,0,0,6] [] [] t36850 = true := by
  decide +kernel
def t36849 : CertTree := (.branch false t68473 [(3,t68474),(5,t68475),(7,t68476),(8,t68477)])
theorem t36849_ok : checkTreeNode 11 72 8 [2,3,7,0,1,0,4,0,0,6] [] [] t36849 = true := by
  dsimp only [t36849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68473_ok,t68474_ok,t68475_ok,t68476_ok,t68477_ok]
  decide +kernel
def t36848 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t36848_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,4,0,0,6] [7] [] t36848 = true := by
  decide +kernel
def t36847 : CertTree := (.branch false t68468 [(2,t68469),(3,t68470),(5,t68471),(7,t68472)])
theorem t36847_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,4,0,6,7] [] [] t36847 = true := by
  dsimp only [t36847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68468_ok,t68469_ok,t68470_ok,t68471_ok,t68472_ok]
  decide +kernel
def t36846 : CertTree := (.dual 10000 [(667,p 0x15294914a40a51c992628f2c518828c2),(333,p 0x15294914a40a51c890628b2c518828c2),(333,p 0xa94a48a52078e628b1c318818c2)] [])
theorem t36846_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,4,7,6,0] [] [] t36846 = true := by
  decide +kernel
def t36845 : CertTree := (.dual 10000 [(909,p 0x1529492a520e250612828f34518828c2),(303,p 0x15294926420e1c318818c2),(5758,p 0x5294)] [])
theorem t36845_ok : checkTreeNode 11 72 8 [2,3,0,0,1,7,4,0,6,0] [] [] t36845 = true := by
  decide +kernel
def t36844 : CertTree := (.dual 9999 [(667,p 0x1529492a520e4c731439882c518820c2),(666,p 0x1529492a520e44731439882c418820c2),(4667,p 0x5294)] [])
theorem t36844_ok : checkTreeNode 11 72 8 [2,3,0,7,1,0,4,0,6,0] [] [] t36844 = true := by
  decide +kernel
def t36843 : CertTree := (.branch false t68463 [(3,t68464),(5,t68465),(7,t68466),(9,t68467)])
theorem t36843_ok : checkTreeNode 11 72 8 [2,3,7,0,1,0,4,0,6,0] [] [] t36843 = true := by
  dsimp only [t36843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68463_ok,t68464_ok,t68465_ok,t68466_ok,t68467_ok]
  decide +kernel
def t36842 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t36842_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,4,0,6,0] [7] [] t36842 = true := by
  decide +kernel
def t36841 : CertTree := (.branch false t68458 [(2,t68459),(3,t68460),(5,t68461),(8,t68462)])
theorem t36841_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,4,6,0,7] [] [] t36841 = true := by
  dsimp only [t36841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68458_ok,t68459_ok,t68460_ok,t68461_ok,t68462_ok]
  decide +kernel
def t36840 : CertTree := (.dual 10 [(1,p 0x15294914a40a51c992628f2c518828c2)] [])
theorem t36840_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,4,6,7,0] [] [] t36840 = true := by
  decide +kernel
def t36839 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t36839_ok : checkTreeNode 11 72 8 [2,3,0,0,1,7,4,6,0,0] [] [] t36839 = true := by
  decide +kernel
def t36838 : CertTree := (.dual 9999 [(667,p 0x1554a4a0524e4c731439882c518820c2),(666,p 0x1554a4a0524e44731439882c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t36838_ok : checkTreeNode 11 72 8 [2,3,0,7,1,0,4,6,0,0] [] [] t36838 = true := by
  decide +kernel
def t36837 : CertTree := (.conflictDup 1 3 6 8)
theorem t36837_ok : checkTreeNode 11 72 8 [2,3,7,0,1,0,4,6,0,0] [] [] t36837 = true := by
  decide +kernel
def t36836 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t36836_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,4,6,0,0] [7] [] t36836 = true := by
  decide +kernel
def t36835 : CertTree := (.branch false t68453 [(3,t68454),(5,t68455),(7,t68456),(8,t68457)])
theorem t36835_ok : checkTreeNode 11 72 8 [2,3,6,0,1,0,4,0,0,7] [] [] t36835 = true := by
  dsimp only [t36835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68453_ok,t68454_ok,t68455_ok,t68456_ok,t68457_ok]
  decide +kernel
def t36834 : CertTree := (.dual 11 [(1,p 0x1529492a520e44831468a41852082902),(1,p 0x15294926420e3c73142908)] [])
theorem t36834_ok : checkTreeNode 11 72 8 [2,3,6,0,1,0,4,0,7,0] [] [] t36834 = true := by
  decide +kernel
def t36833 : CertTree := (.conflictDup 0 3 6 8)
theorem t36833_ok : checkTreeNode 11 72 8 [2,3,6,0,1,0,4,7,0,0] [] [] t36833 = true := by
  decide +kernel
def t36832 : CertTree := (.conflictDup 0 3 5 7)
theorem t36832_ok : checkTreeNode 11 72 8 [2,3,6,0,1,7,4,0,0,0] [] [] t36832 = true := by
  decide +kernel
def t36831 : CertTree := (.dual 30 [(1,p 0x55554a41ca9062873103186),(2,p 0x2aaaa520e4473143188),(2,p 0x55529081e318a),(1,p 0x54a4a4318c),(9,p 0x5294)] [])
theorem t36831_ok : checkTreeNode 11 72 8 [2,3,6,7,1,0,4,0,0,0] [] [] t36831 = true := by
  decide +kernel
def t36830 : CertTree := (.dual 30 [(1,p 0x2aaaa520e54831478c41852082902),(2,p 0x2aaaa520e44731468a41842082102),(2,p 0xaaa52103c63142908),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t36830_ok : checkTreeNode 11 72 8 [2,3,6,0,1,0,4,0,0,0] [7] [] t36830 = true := by
  decide +kernel
def t17164 : CertTree := (.branch false t36848 [(2,t36849),(3,t36850),(5,t36851),(7,t36852),(8,t36853)])
theorem t17164_ok : checkTreeNode 11 72 7 [2,3,0,0,1,0,4,0,0,6] [] [] t17164 = true := by
  dsimp only [t17164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36848_ok,t36849_ok,t36850_ok,t36851_ok,t36852_ok,t36853_ok]
  decide +kernel
def t17163 : CertTree := (.branch false t36842 [(2,t36843),(3,t36844),(5,t36845),(7,t36846),(9,t36847)])
theorem t17163_ok : checkTreeNode 11 72 7 [2,3,0,0,1,0,4,0,6,0] [] [] t17163 = true := by
  dsimp only [t17163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36842_ok,t36843_ok,t36844_ok,t36845_ok,t36846_ok,t36847_ok]
  decide +kernel
def t17162 : CertTree := (.branch false t36836 [(2,t36837),(3,t36838),(5,t36839),(8,t36840),(9,t36841)])
theorem t17162_ok : checkTreeNode 11 72 7 [2,3,0,0,1,0,4,6,0,0] [] [] t17162 = true := by
  dsimp only [t17162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36836_ok,t36837_ok,t36838_ok,t36839_ok,t36840_ok,t36841_ok]
  decide +kernel
def t17161 : CertTree := (.dual 9999 [(588,p 0x2aaaa520e29061482913c718838c2),(392,p 0x2aaa2420e1c318818c2),(589,p 0x2a9a2420e),(392,p 0xaa64210),(4706,p 0x5294)] [])
theorem t17161_ok : checkTreeNode 11 72 7 [2,3,0,0,1,6,4,0,0,0] [] [] t17161 = true := by
  decide +kernel
def t17160 : CertTree := (.dual 9999 [(667,p 0x2aaaa520e4c731439882c518820c2),(666,p 0x2aaaa520e44731439882c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t17160_ok : checkTreeNode 11 72 7 [2,3,0,6,1,0,4,0,0,0] [] [] t17160 = true := by
  decide +kernel
def t17159 : CertTree := (.branch false t36830 [(3,t36831),(5,t36832),(7,t36833),(8,t36834),(9,t36835)])
theorem t17159_ok : checkTreeNode 11 72 7 [2,3,6,0,1,0,4,0,0,0] [] [] t17159 = true := by
  dsimp only [t17159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36830_ok,t36831_ok,t36832_ok,t36833_ok,t36834_ok,t36835_ok]
  decide +kernel
def t17158 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f34518828c2),(2,p 0x55554a41c88e628d2c418820c2),(2,p 0x1554a42078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t17158_ok : checkTreeNode 11 72 7 [2,3,0,0,1,0,4,0,0,0] [6] [] t17158 = true := by
  decide +kernel
def t6062 : CertTree := (.branch false t17158 [(2,t17159),(3,t17160),(5,t17161),(7,t17162),(8,t17163),(9,t17164)])
theorem t6062_ok : checkTreeNode 11 72 6 [2,3,0,0,1,0,4,0,0,0] [] [] t6062 = true := by
  dsimp only [t6062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17158_ok,t17159_ok,t17160_ok,t17161_ok,t17162_ok,t17163_ok,t17164_ok]
  decide +kernel
def t1687 : CertTree := (.advance 0 2 t6062)
theorem t1687_ok : checkTreeNode 11 72 5 [2,3,0,0,1,0,4,0,0,0] [] [] t1687 = true := by
  dsimp only [t1687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6062_ok]
  decide +kernel
end Pure11L72
