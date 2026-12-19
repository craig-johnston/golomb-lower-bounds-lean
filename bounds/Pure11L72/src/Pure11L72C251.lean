import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227981 : CertTree := (.conflictDup 4 6 7 10)
theorem t227981_ok : checkTreeNode 11 72 16 [4,6,1,0,2,15,8,5,9,3] [] [] t227981 = true := by
  decide +kernel
def t227980 : CertTree := (.conflictDup 3 5 7 10)
theorem t227980_ok : checkTreeNode 11 72 16 [4,6,1,15,2,0,8,5,9,3] [] [] t227980 = true := by
  decide +kernel
def t227979 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t227979_ok : checkTreeNode 11 72 16 [4,6,1,0,2,0,8,5,9,3] [15] [] t227979 = true := by
  decide +kernel
def t227978 : CertTree := (.conflictDup 3 5 7 9)
theorem t227978_ok : checkTreeNode 11 72 16 [4,6,1,15,2,14,5,8,9,3] [] [] t227978 = true := by
  decide +kernel
def t227977 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227977_ok : checkTreeNode 11 72 16 [4,6,1,0,2,14,5,8,9,3] [15] [] t227977 = true := by
  decide +kernel
def t224835 : CertTree := (.conflictDup 2 5 7 9)
theorem t224835_ok : checkTreeNode 11 72 15 [4,6,1,14,2,13,9,12,5,3] [] [] t224835 = true := by
  decide +kernel
def t224834 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224834_ok : checkTreeNode 11 72 15 [4,6,1,0,2,13,9,12,5,3] [14] [] t224834 = true := by
  decide +kernel
def t224833 : CertTree := (.branch false t227979 [(3,t227980),(5,t227981)])
theorem t224833_ok : checkTreeNode 11 72 15 [4,6,1,0,2,0,8,5,9,3] [] [] t224833 = true := by
  dsimp only [t224833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227979_ok,t227980_ok,t227981_ok]
  decide +kernel
def t224832 : CertTree := (.branch false t227977 [(3,t227978)])
theorem t224832_ok : checkTreeNode 11 72 15 [4,6,1,0,2,14,5,8,9,3] [] [] t224832 = true := by
  dsimp only [t224832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227977_ok,t227978_ok]
  decide +kernel
def t224831 : CertTree := (.conflictDup 2 5 7 9)
theorem t224831_ok : checkTreeNode 11 72 15 [4,6,1,14,2,0,5,8,9,3] [] [] t224831 = true := by
  decide +kernel
def t224830 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t224830_ok : checkTreeNode 11 72 15 [4,6,1,0,2,0,5,8,9,3] [14] [] t224830 = true := by
  decide +kernel
def t217818 : CertTree := (.branch false t224834 [(3,t224835)])
theorem t217818_ok : checkTreeNode 11 72 14 [4,6,1,0,2,13,9,12,5,3] [] [] t217818 = true := by
  dsimp only [t217818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224834_ok,t224835_ok]
  decide +kernel
def t217817 : CertTree := (.conflictDup 1 4 7 10)
theorem t217817_ok : checkTreeNode 11 72 14 [4,6,1,13,2,0,9,12,5,3] [] [] t217817 = true := by
  decide +kernel
def t217816 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t217816_ok : checkTreeNode 11 72 14 [4,6,1,0,2,0,9,12,5,3] [13] [] t217816 = true := by
  decide +kernel
def t217815 : CertTree := (.conflictDup 5 7 7 10)
theorem t217815_ok : checkTreeNode 11 72 14 [4,6,1,0,2,12,9,13,5,3] [] [] t217815 = true := by
  decide +kernel
def t217814 : CertTree := (.conflictDup 2 4 4 6)
theorem t217814_ok : checkTreeNode 11 72 14 [4,6,1,13,2,12,9,0,5,3] [] [] t217814 = true := by
  decide +kernel
def t217813 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t217813_ok : checkTreeNode 11 72 14 [4,6,1,0,2,12,9,0,5,3] [13] [] t217813 = true := by
  decide +kernel
def t217812 : CertTree := (.advance 7 9 t224833)
theorem t217812_ok : checkTreeNode 11 72 14 [4,6,1,0,2,0,8,5,9,3] [] [] t217812 = true := by
  dsimp only [t217812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224833_ok]
  decide +kernel
def t217811 : CertTree := (.conflictDup 4 6 6 8)
theorem t217811_ok : checkTreeNode 11 72 14 [4,7,1,0,2,13,5,10,6,3] [] [] t217811 = true := by
  decide +kernel
def t217810 : CertTree := (.conflictDup 2 5 7 9)
theorem t217810_ok : checkTreeNode 11 72 14 [4,7,1,13,2,0,5,10,6,3] [] [] t217810 = true := by
  decide +kernel
def t217809 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t217809_ok : checkTreeNode 11 72 14 [4,7,1,0,2,0,5,10,6,3] [13] [] t217809 = true := by
  decide +kernel
def t217808 : CertTree := (.branch false t224830 [(3,t224831),(5,t224832)])
theorem t217808_ok : checkTreeNode 11 72 14 [4,6,1,0,2,0,5,8,9,3] [] [] t217808 = true := by
  dsimp only [t217808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224830_ok,t224831_ok,t224832_ok]
  decide +kernel
def t217807 : CertTree := (.conflictDup 5 7 7 9)
theorem t217807_ok : checkTreeNode 11 72 14 [4,5,1,0,2,13,7,12,8,3] [] [] t217807 = true := by
  decide +kernel
def t217806 : CertTree := (.conflictDup 0 4 7 10)
theorem t217806_ok : checkTreeNode 11 72 14 [4,5,1,13,2,0,7,12,8,3] [] [] t217806 = true := by
  decide +kernel
def t217805 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t217805_ok : checkTreeNode 11 72 14 [4,5,1,0,2,0,7,12,8,3] [13] [] t217805 = true := by
  decide +kernel
def t217804 : CertTree := (.conflictDup 4 7 7 9)
theorem t217804_ok : checkTreeNode 11 72 14 [4,5,1,0,2,12,7,13,8,3] [] [] t217804 = true := by
  decide +kernel
def t217803 : CertTree := (.conflictDup 1 4 5 7)
theorem t217803_ok : checkTreeNode 11 72 14 [4,5,1,13,2,12,7,0,8,3] [] [] t217803 = true := by
  decide +kernel
def t217802 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t217802_ok : checkTreeNode 11 72 14 [4,5,1,0,2,12,7,0,8,3] [13] [] t217802 = true := by
  decide +kernel
def t203431 : CertTree := (.branch false t217816 [(3,t217817),(5,t217818)])
theorem t203431_ok : checkTreeNode 11 72 13 [4,6,1,0,2,0,9,12,5,3] [] [] t203431 = true := by
  dsimp only [t203431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217816_ok,t217817_ok,t217818_ok]
  decide +kernel
def t203430 : CertTree := (.branch false t217813 [(3,t217814),(7,t217815)])
theorem t203430_ok : checkTreeNode 11 72 13 [4,6,1,0,2,12,9,0,5,3] [] [] t203430 = true := by
  dsimp only [t203430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217813_ok,t217814_ok,t217815_ok]
  decide +kernel
def t203429 : CertTree := (.dual 2 [(1,p 0x9420318c)] [])
theorem t203429_ok : checkTreeNode 11 72 13 [4,6,1,12,2,0,9,0,5,3] [] [] t203429 = true := by
  decide +kernel
def t203428 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t203428_ok : checkTreeNode 11 72 13 [4,6,1,0,2,0,9,0,5,3] [12] [] t203428 = true := by
  decide +kernel
def t203427 : CertTree := (.advance 6 8 t217812)
theorem t203427_ok : checkTreeNode 11 72 13 [4,6,1,0,2,0,8,5,9,3] [] [] t203427 = true := by
  dsimp only [t203427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217812_ok]
  decide +kernel
def t203426 : CertTree := (.branch false t217809 [(3,t217810),(5,t217811)])
theorem t203426_ok : checkTreeNode 11 72 13 [4,7,1,0,2,0,5,10,6,3] [] [] t203426 = true := by
  dsimp only [t203426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217809_ok,t217810_ok,t217811_ok]
  decide +kernel
def t203425 : CertTree := (.advance 6 8 t217808)
theorem t203425_ok : checkTreeNode 11 72 13 [4,6,1,0,2,0,5,8,9,3] [] [] t203425 = true := by
  dsimp only [t203425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217808_ok]
  decide +kernel
def t203424 : CertTree := (.conflictDup 4 6 8 10)
theorem t203424_ok : checkTreeNode 11 72 13 [4,5,1,0,2,12,8,7,11,3] [] [] t203424 = true := by
  decide +kernel
def t203423 : CertTree := (.conflictDup 3 5 8 10)
theorem t203423_ok : checkTreeNode 11 72 13 [4,5,1,12,2,0,8,7,11,3] [] [] t203423 = true := by
  decide +kernel
def t203422 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203422_ok : checkTreeNode 11 72 13 [4,5,1,0,2,0,8,7,11,3] [12] [] t203422 = true := by
  decide +kernel
def t203421 : CertTree := (.conflictDup 6 8 8 10)
theorem t203421_ok : checkTreeNode 11 72 13 [4,5,1,0,2,11,8,7,12,3] [] [] t203421 = true := by
  decide +kernel
def t203420 : CertTree := (.conflictDup 2 5 6 8)
theorem t203420_ok : checkTreeNode 11 72 13 [4,5,1,12,2,11,8,7,0,3] [] [] t203420 = true := by
  decide +kernel
def t203419 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203419_ok : checkTreeNode 11 72 13 [4,5,1,0,2,11,8,7,0,3] [12] [] t203419 = true := by
  decide +kernel
def t203418 : CertTree := (.branch false t217805 [(3,t217806),(5,t217807)])
theorem t203418_ok : checkTreeNode 11 72 13 [4,5,1,0,2,0,7,12,8,3] [] [] t203418 = true := by
  dsimp only [t203418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217805_ok,t217806_ok,t217807_ok]
  decide +kernel
def t203417 : CertTree := (.branch false t217802 [(3,t217803),(7,t217804)])
theorem t203417_ok : checkTreeNode 11 72 13 [4,5,1,0,2,12,7,0,8,3] [] [] t203417 = true := by
  dsimp only [t203417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217802_ok,t217803_ok,t217804_ok]
  decide +kernel
def t203416 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t203416_ok : checkTreeNode 11 72 13 [4,5,1,12,2,0,7,0,8,3] [] [] t203416 = true := by
  decide +kernel
def t203415 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t203415_ok : checkTreeNode 11 72 13 [4,5,1,0,2,0,7,0,8,3] [12] [] t203415 = true := by
  decide +kernel
def t203414 : CertTree := (.conflictDup 4 6 8 10)
theorem t203414_ok : checkTreeNode 11 72 13 [4,5,1,0,2,12,7,8,11,3] [] [] t203414 = true := by
  decide +kernel
def t203413 : CertTree := (.conflictDup 3 5 8 10)
theorem t203413_ok : checkTreeNode 11 72 13 [4,5,1,12,2,0,7,8,11,3] [] [] t203413 = true := by
  decide +kernel
def t203412 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203412_ok : checkTreeNode 11 72 13 [4,5,1,0,2,0,7,8,11,3] [12] [] t203412 = true := by
  decide +kernel
def t203411 : CertTree := (.conflictDup 6 8 8 10)
theorem t203411_ok : checkTreeNode 11 72 13 [4,5,1,0,2,11,7,8,12,3] [] [] t203411 = true := by
  decide +kernel
def t203410 : CertTree := (.conflictDup 2 5 6 8)
theorem t203410_ok : checkTreeNode 11 72 13 [4,5,1,12,2,11,7,8,0,3] [] [] t203410 = true := by
  decide +kernel
def t203409 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203409_ok : checkTreeNode 11 72 13 [4,5,1,0,2,11,7,8,0,3] [12] [] t203409 = true := by
  decide +kernel
def t177359 : CertTree := (.branch false t203428 [(3,t203429),(5,t203430),(7,t203431)])
theorem t177359_ok : checkTreeNode 11 72 12 [4,6,1,0,2,0,9,0,5,3] [] [] t177359 = true := by
  dsimp only [t177359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203428_ok,t203429_ok,t203430_ok,t203431_ok]
  decide +kernel
def t177358 : CertTree := (.advance 8 10 t203427)
theorem t177358_ok : checkTreeNode 11 72 12 [4,6,1,0,2,0,8,5,9,3] [] [] t177358 = true := by
  dsimp only [t177358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203427_ok]
  decide +kernel
def t177357 : CertTree := (.advance 0 3 t203426)
theorem t177357_ok : checkTreeNode 11 72 12 [4,7,1,0,2,0,5,10,6,3] [] [] t177357 = true := by
  dsimp only [t177357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203426_ok]
  decide +kernel
def t177356 : CertTree := (.advance 8 10 t203425)
theorem t177356_ok : checkTreeNode 11 72 12 [4,6,1,0,2,0,5,8,9,3] [] [] t177356 = true := by
  dsimp only [t177356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203425_ok]
  decide +kernel
def t177355 : CertTree := (.branch false t203422 [(3,t203423),(5,t203424)])
theorem t177355_ok : checkTreeNode 11 72 12 [4,5,1,0,2,0,8,7,11,3] [] [] t177355 = true := by
  dsimp only [t177355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203422_ok,t203423_ok,t203424_ok]
  decide +kernel
def t177354 : CertTree := (.branch false t203419 [(3,t203420),(8,t203421)])
theorem t177354_ok : checkTreeNode 11 72 12 [4,5,1,0,2,11,8,7,0,3] [] [] t177354 = true := by
  dsimp only [t177354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203419_ok,t203420_ok,t203421_ok]
  decide +kernel
def t177353 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t177353_ok : checkTreeNode 11 72 12 [4,5,1,11,2,0,8,7,0,3] [] [] t177353 = true := by
  decide +kernel
def t177352 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177352_ok : checkTreeNode 11 72 12 [4,5,1,0,2,0,8,7,0,3] [11] [] t177352 = true := by
  decide +kernel
def t177351 : CertTree := (.branch false t203415 [(3,t203416),(5,t203417),(7,t203418)])
theorem t177351_ok : checkTreeNode 11 72 12 [4,5,1,0,2,0,7,0,8,3] [] [] t177351 = true := by
  dsimp only [t177351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203415_ok,t203416_ok,t203417_ok,t203418_ok]
  decide +kernel
def t177350 : CertTree := (.branch false t203412 [(3,t203413),(5,t203414)])
theorem t177350_ok : checkTreeNode 11 72 12 [4,5,1,0,2,0,7,8,11,3] [] [] t177350 = true := by
  dsimp only [t177350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203412_ok,t203413_ok,t203414_ok]
  decide +kernel
def t177349 : CertTree := (.branch false t203409 [(3,t203410),(8,t203411)])
theorem t177349_ok : checkTreeNode 11 72 12 [4,5,1,0,2,11,7,8,0,3] [] [] t177349 = true := by
  dsimp only [t177349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203409_ok,t203410_ok,t203411_ok]
  decide +kernel
def t177348 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t177348_ok : checkTreeNode 11 72 12 [4,5,1,11,2,0,7,8,0,3] [] [] t177348 = true := by
  decide +kernel
def t177347 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177347_ok : checkTreeNode 11 72 12 [4,5,1,0,2,0,7,8,0,3] [11] [] t177347 = true := by
  decide +kernel
def t143023 : CertTree := (.dual 10000 [(714,p 0xd1883122082),(1429,p 0xb10830e1882)] [])
theorem t143023_ok : checkTreeNode 11 72 11 [4,0,1,0,2,7,10,6,5,3] [] [] t143023 = true := by
  decide +kernel
def t143022 : CertTree := (.conflictDup 2 4 7 9)
theorem t143022_ok : checkTreeNode 11 72 11 [4,0,1,10,2,7,0,6,5,3] [] [] t143022 = true := by
  decide +kernel
def t143021 : CertTree := (.conflictDup 0 2 7 10)
theorem t143021_ok : checkTreeNode 11 72 11 [4,10,1,0,2,7,0,6,5,3] [] [] t143021 = true := by
  decide +kernel
def t143020 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143020_ok : checkTreeNode 11 72 11 [4,0,1,0,2,7,0,6,5,3] [10] [] t143020 = true := by
  decide +kernel
def t143019 : CertTree := (.conflictDup 4 7 7 9)
theorem t143019_ok : checkTreeNode 11 72 11 [4,0,1,0,2,7,6,10,5,3] [] [] t143019 = true := by
  decide +kernel
def t143018 : CertTree := (.conflictDup 2 5 5 7)
theorem t143018_ok : checkTreeNode 11 72 11 [4,0,1,10,2,7,6,0,5,3] [] [] t143018 = true := by
  decide +kernel
def t143017 : CertTree := (.conflictDup 0 3 4 7)
theorem t143017_ok : checkTreeNode 11 72 11 [4,10,1,0,2,7,6,0,5,3] [] [] t143017 = true := by
  decide +kernel
def t143016 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143016_ok : checkTreeNode 11 72 11 [4,0,1,0,2,7,6,0,5,3] [10] [] t143016 = true := by
  decide +kernel
def t143015 : CertTree := (.advance 0 3 t177359)
theorem t143015_ok : checkTreeNode 11 72 11 [4,6,1,0,2,0,9,0,5,3] [] [] t143015 = true := by
  dsimp only [t143015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177359_ok]
  decide +kernel
def t143014 : CertTree := (.advance 0 3 t177358)
theorem t143014_ok : checkTreeNode 11 72 11 [4,6,1,0,2,0,8,5,9,3] [] [] t143014 = true := by
  dsimp only [t143014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177358_ok]
  decide +kernel
def t143013 : CertTree := (.advance 0 2 t177357)
theorem t143013_ok : checkTreeNode 11 72 11 [4,7,1,0,2,0,5,10,6,3] [] [] t143013 = true := by
  dsimp only [t143013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177357_ok]
  decide +kernel
def t143012 : CertTree := (.conflictDup 0 3 4 6)
theorem t143012_ok : checkTreeNode 11 72 11 [4,7,1,0,2,10,5,0,6,3] [] [] t143012 = true := by
  decide +kernel
def t143011 : CertTree := (.conflictDup 0 3 3 5)
theorem t143011_ok : checkTreeNode 11 72 11 [4,7,1,10,2,0,5,0,6,3] [] [] t143011 = true := by
  decide +kernel
def t143010 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143010_ok : checkTreeNode 11 72 11 [4,7,1,0,2,0,5,0,6,3] [10] [] t143010 = true := by
  decide +kernel
def t143009 : CertTree := (.advance 0 3 t177356)
theorem t143009_ok : checkTreeNode 11 72 11 [4,6,1,0,2,0,5,8,9,3] [] [] t143009 = true := by
  dsimp only [t143009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177356_ok]
  decide +kernel
def t143008 : CertTree := (.conflictDup 4 7 7 10)
theorem t143008_ok : checkTreeNode 11 72 11 [4,0,1,0,2,5,10,8,6,3] [] [] t143008 = true := by
  decide +kernel
def t143007 : CertTree := (.conflictDup 3 6 7 10)
theorem t143007_ok : checkTreeNode 11 72 11 [4,0,1,10,2,5,0,8,6,3] [] [] t143007 = true := by
  decide +kernel
def t143006 : CertTree := (.conflictDup 0 2 7 9)
theorem t143006_ok : checkTreeNode 11 72 11 [4,10,1,0,2,5,0,8,6,3] [] [] t143006 = true := by
  decide +kernel
def t143005 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143005_ok : checkTreeNode 11 72 11 [4,0,1,0,2,5,0,8,6,3] [10] [] t143005 = true := by
  decide +kernel
def t143004 : CertTree := (.dual 13 [(1,p 0xf1c831a2882)] [])
theorem t143004_ok : checkTreeNode 11 72 11 [4,0,1,0,2,5,8,10,6,3] [] [] t143004 = true := by
  decide +kernel
def t143003 : CertTree := (.conflictDup 2 5 5 7)
theorem t143003_ok : checkTreeNode 11 72 11 [4,0,1,10,2,5,8,0,6,3] [] [] t143003 = true := by
  decide +kernel
def t143002 : CertTree := (.conflictDup 0 3 4 7)
theorem t143002_ok : checkTreeNode 11 72 11 [4,10,1,0,2,5,8,0,6,3] [] [] t143002 = true := by
  decide +kernel
def t143001 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143001_ok : checkTreeNode 11 72 11 [4,0,1,0,2,5,8,0,6,3] [10] [] t143001 = true := by
  decide +kernel
def t143000 : CertTree := (.conflictDup 0 3 8 10)
theorem t143000_ok : checkTreeNode 11 72 11 [4,8,1,0,2,5,0,6,10,3] [] [] t143000 = true := by
  decide +kernel
def t142999 : CertTree := (.dual 4 [(1,p 0x152928162906)] [])
theorem t142999_ok : checkTreeNode 11 72 11 [4,8,1,0,2,5,10,6,0,3] [] [] t142999 = true := by
  decide +kernel
def t142998 : CertTree := (.conflictDup 0 2 3 5)
theorem t142998_ok : checkTreeNode 11 72 11 [4,8,1,10,2,5,0,6,0,3] [] [] t142998 = true := by
  decide +kernel
def t142997 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t142997_ok : checkTreeNode 11 72 11 [4,8,1,0,2,5,0,6,0,3] [10] [] t142997 = true := by
  decide +kernel
def t142996 : CertTree := (.branch false t177352 [(3,t177353),(5,t177354),(8,t177355)])
theorem t142996_ok : checkTreeNode 11 72 11 [4,5,1,0,2,0,8,7,0,3] [] [] t142996 = true := by
  dsimp only [t142996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177352_ok,t177353_ok,t177354_ok,t177355_ok]
  decide +kernel
def t142995 : CertTree := (.advance 8 10 t177351)
theorem t142995_ok : checkTreeNode 11 72 11 [4,5,1,0,2,0,7,0,8,3] [] [] t142995 = true := by
  dsimp only [t142995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177351_ok]
  decide +kernel
def t142994 : CertTree := (.branch false t177347 [(3,t177348),(5,t177349),(8,t177350)])
theorem t142994_ok : checkTreeNode 11 72 11 [4,5,1,0,2,0,7,8,0,3] [] [] t142994 = true := by
  dsimp only [t142994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177347_ok,t177348_ok,t177349_ok,t177350_ok]
  decide +kernel
def t103571 : CertTree := (.branch false t143020 [(1,t143021),(3,t143022),(6,t143023)])
theorem t103571_ok : checkTreeNode 11 72 10 [4,0,1,0,2,7,0,6,5,3] [] [] t103571 = true := by
  dsimp only [t103571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143020_ok,t143021_ok,t143022_ok,t143023_ok]
  decide +kernel
def t103570 : CertTree := (.branch false t143016 [(1,t143017),(3,t143018),(7,t143019)])
theorem t103570_ok : checkTreeNode 11 72 10 [4,0,1,0,2,7,6,0,5,3] [] [] t103570 = true := by
  dsimp only [t103570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143016_ok,t143017_ok,t143018_ok,t143019_ok]
  decide +kernel
def t103569 : CertTree := (.dual 4 [(1,p 0x44d18c5162906),(1,p 0x79a318a),(1,p 0x39ce)] [])
theorem t103569_ok : checkTreeNode 11 72 10 [4,6,1,0,2,0,0,9,5,3] [] [] t103569 = true := by
  decide +kernel
def t103568 : CertTree := (.advance 0 2 t143015)
theorem t103568_ok : checkTreeNode 11 72 10 [4,6,1,0,2,0,9,0,5,3] [] [] t103568 = true := by
  dsimp only [t103568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143015_ok]
  decide +kernel
def t103567 : CertTree := (.conflictDup 0 3 4 6)
theorem t103567_ok : checkTreeNode 11 72 10 [4,6,1,0,2,9,0,0,5,3] [] [] t103567 = true := by
  decide +kernel
def t103566 : CertTree := (.conflictDup 0 3 3 5)
theorem t103566_ok : checkTreeNode 11 72 10 [4,6,1,9,2,0,0,0,5,3] [] [] t103566 = true := by
  decide +kernel
def t103565 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t103565_ok : checkTreeNode 11 72 10 [4,6,1,0,2,0,0,0,5,3] [9] [] t103565 = true := by
  decide +kernel
def t103564 : CertTree := (.conflictDup 5 7 7 10)
theorem t103564_ok : checkTreeNode 11 72 10 [4,0,1,0,2,6,9,5,7,3] [] [] t103564 = true := by
  decide +kernel
def t103563 : CertTree := (.conflictDup 2 4 8 10)
theorem t103563_ok : checkTreeNode 11 72 10 [4,0,1,9,2,6,0,5,7,3] [] [] t103563 = true := by
  decide +kernel
def t103562 : CertTree := (.conflictDup 1 3 8 10)
theorem t103562_ok : checkTreeNode 11 72 10 [4,9,1,0,2,6,0,5,7,3] [] [] t103562 = true := by
  decide +kernel
def t103561 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103561_ok : checkTreeNode 11 72 10 [4,0,1,0,2,6,0,5,7,3] [9] [] t103561 = true := by
  decide +kernel
def t103560 : CertTree := (.advance 0 2 t143014)
theorem t103560_ok : checkTreeNode 11 72 10 [4,6,1,0,2,0,8,5,9,3] [] [] t103560 = true := by
  dsimp only [t103560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143014_ok]
  decide +kernel
def t103559 : CertTree := (.conflictDup 0 3 4 6)
theorem t103559_ok : checkTreeNode 11 72 10 [4,6,1,0,2,9,8,5,0,3] [] [] t103559 = true := by
  decide +kernel
def t103558 : CertTree := (.conflictDup 0 3 3 5)
theorem t103558_ok : checkTreeNode 11 72 10 [4,6,1,9,2,0,8,5,0,3] [] [] t103558 = true := by
  decide +kernel
def t103557 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t103557_ok : checkTreeNode 11 72 10 [4,6,1,0,2,0,8,5,0,3] [9] [] t103557 = true := by
  decide +kernel
def t103556 : CertTree := (.branch false t143010 [(3,t143011),(5,t143012),(7,t143013)])
theorem t103556_ok : checkTreeNode 11 72 10 [4,7,1,0,2,0,5,0,6,3] [] [] t103556 = true := by
  dsimp only [t103556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143010_ok,t143011_ok,t143012_ok,t143013_ok]
  decide +kernel
def t103555 : CertTree := (.advance 0 2 t143009)
theorem t103555_ok : checkTreeNode 11 72 10 [4,6,1,0,2,0,5,8,9,3] [] [] t103555 = true := by
  dsimp only [t103555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143009_ok]
  decide +kernel
def t103554 : CertTree := (.conflictDup 0 3 4 6)
theorem t103554_ok : checkTreeNode 11 72 10 [4,6,1,0,2,9,5,8,0,3] [] [] t103554 = true := by
  decide +kernel
def t103553 : CertTree := (.conflictDup 0 3 3 5)
theorem t103553_ok : checkTreeNode 11 72 10 [4,6,1,9,2,0,5,8,0,3] [] [] t103553 = true := by
  decide +kernel
def t103552 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t103552_ok : checkTreeNode 11 72 10 [4,6,1,0,2,0,5,8,0,3] [9] [] t103552 = true := by
  decide +kernel
def t103551 : CertTree := (.branch false t143005 [(1,t143006),(3,t143007),(6,t143008)])
theorem t103551_ok : checkTreeNode 11 72 10 [4,0,1,0,2,5,0,8,6,3] [] [] t103551 = true := by
  dsimp only [t103551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143005_ok,t143006_ok,t143007_ok,t143008_ok]
  decide +kernel
def t103550 : CertTree := (.branch false t143001 [(1,t143002),(3,t143003),(7,t143004)])
theorem t103550_ok : checkTreeNode 11 72 10 [4,0,1,0,2,5,8,0,6,3] [] [] t103550 = true := by
  dsimp only [t103550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143001_ok,t143002_ok,t143003_ok,t143004_ok]
  decide +kernel
def t103549 : CertTree := (.conflictDup 5 7 7 9)
theorem t103549_ok : checkTreeNode 11 72 10 [4,0,1,0,2,5,9,6,8,3] [] [] t103549 = true := by
  decide +kernel
def t103548 : CertTree := (.conflictDup 3 5 8 10)
theorem t103548_ok : checkTreeNode 11 72 10 [4,0,1,9,2,5,0,6,8,3] [] [] t103548 = true := by
  decide +kernel
def t103547 : CertTree := (.conflictDup 0 3 7 9)
theorem t103547_ok : checkTreeNode 11 72 10 [4,9,1,0,2,5,0,6,8,3] [] [] t103547 = true := by
  decide +kernel
def t103546 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103546_ok : checkTreeNode 11 72 10 [4,0,1,0,2,5,0,6,8,3] [9] [] t103546 = true := by
  decide +kernel
def t103545 : CertTree := (.branch false t142997 [(3,t142998),(6,t142999),(8,t143000)])
theorem t103545_ok : checkTreeNode 11 72 10 [4,8,1,0,2,5,0,6,0,3] [] [] t103545 = true := by
  dsimp only [t103545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142997_ok,t142998_ok,t142999_ok,t143000_ok]
  decide +kernel
def t103544 : CertTree := (.advance 0 3 t142996)
theorem t103544_ok : checkTreeNode 11 72 10 [4,5,1,0,2,0,8,7,0,3] [] [] t103544 = true := by
  dsimp only [t103544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142996_ok]
  decide +kernel
def t103543 : CertTree := (.advance 0 3 t142995)
theorem t103543_ok : checkTreeNode 11 72 10 [4,5,1,0,2,0,7,0,8,3] [] [] t103543 = true := by
  dsimp only [t103543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142995_ok]
  decide +kernel
def t103542 : CertTree := (.advance 0 3 t142994)
theorem t103542_ok : checkTreeNode 11 72 10 [4,5,1,0,2,0,7,8,0,3] [] [] t103542 = true := by
  dsimp only [t103542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142994_ok]
  decide +kernel
def t64424 : CertTree := (.conflictDup 0 3 8 10)
theorem t64424_ok : checkTreeNode 11 72 9 [6,4,1,0,2,0,0,7,8,3] [] [] t64424 = true := by
  decide +kernel
def t64423 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e44831458a41852082102),(714,p 0x29291a318a)] [])
theorem t64423_ok : checkTreeNode 11 72 9 [6,4,1,0,2,0,8,7,0,3] [] [] t64423 = true := by
  decide +kernel
def t64422 : CertTree := (.conflictDup 0 2 4 6)
theorem t64422_ok : checkTreeNode 11 72 9 [6,4,1,0,2,8,0,7,0,3] [] [] t64422 = true := by
  decide +kernel
def t64421 : CertTree := (.conflictDup 0 2 3 5)
theorem t64421_ok : checkTreeNode 11 72 9 [6,4,1,8,2,0,0,7,0,3] [] [] t64421 = true := by
  decide +kernel
def t64420 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t64420_ok : checkTreeNode 11 72 9 [6,4,1,0,2,0,0,7,0,3] [8] [] t64420 = true := by
  decide +kernel
def t64419 : CertTree := (.conflictDup 0 3 8 10)
theorem t64419_ok : checkTreeNode 11 72 9 [6,4,1,0,2,0,7,0,8,3] [] [] t64419 = true := by
  decide +kernel
def t64418 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e44831458a41852082102),(714,p 0x29291a318a)] [])
theorem t64418_ok : checkTreeNode 11 72 9 [6,4,1,0,2,0,7,8,0,3] [] [] t64418 = true := by
  decide +kernel
def t64417 : CertTree := (.conflictDup 0 2 4 6)
theorem t64417_ok : checkTreeNode 11 72 9 [6,4,1,0,2,8,7,0,0,3] [] [] t64417 = true := by
  decide +kernel
def t64416 : CertTree := (.conflictDup 0 2 3 5)
theorem t64416_ok : checkTreeNode 11 72 9 [6,4,1,8,2,0,7,0,0,3] [] [] t64416 = true := by
  decide +kernel
def t64415 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t64415_ok : checkTreeNode 11 72 9 [6,4,1,0,2,0,7,0,0,3] [8] [] t64415 = true := by
  decide +kernel
def t64414 : CertTree := (.advance 4 6 t103571)
theorem t64414_ok : checkTreeNode 11 72 9 [4,0,1,0,2,7,0,6,5,3] [] [] t64414 = true := by
  dsimp only [t64414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103571_ok]
  decide +kernel
def t64413 : CertTree := (.advance 4 6 t103570)
theorem t64413_ok : checkTreeNode 11 72 9 [4,0,1,0,2,7,6,0,5,3] [] [] t64413 = true := by
  dsimp only [t64413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103570_ok]
  decide +kernel
def t64412 : CertTree := (.branch false t103565 [(3,t103566),(5,t103567),(6,t103568),(7,t103569)])
theorem t64412_ok : checkTreeNode 11 72 9 [4,6,1,0,2,0,0,0,5,3] [] [] t64412 = true := by
  dsimp only [t64412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103565_ok,t103566_ok,t103567_ok,t103568_ok,t103569_ok]
  decide +kernel
def t64411 : CertTree := (.branch false t103561 [(1,t103562),(3,t103563),(6,t103564)])
theorem t64411_ok : checkTreeNode 11 72 9 [4,0,1,0,2,6,0,5,7,3] [] [] t64411 = true := by
  dsimp only [t64411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103561_ok,t103562_ok,t103563_ok,t103564_ok]
  decide +kernel
def t64410 : CertTree := (.conflictDup 0 3 8 10)
theorem t64410_ok : checkTreeNode 11 72 9 [4,6,1,0,2,0,0,5,8,3] [] [] t64410 = true := by
  decide +kernel
def t64409 : CertTree := (.branch false t103557 [(3,t103558),(5,t103559),(8,t103560)])
theorem t64409_ok : checkTreeNode 11 72 9 [4,6,1,0,2,0,8,5,0,3] [] [] t64409 = true := by
  dsimp only [t64409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103557_ok,t103558_ok,t103559_ok,t103560_ok]
  decide +kernel
def t64408 : CertTree := (.conflictDup 0 2 4 6)
theorem t64408_ok : checkTreeNode 11 72 9 [4,6,1,0,2,8,0,5,0,3] [] [] t64408 = true := by
  decide +kernel
def t64407 : CertTree := (.conflictDup 0 2 3 5)
theorem t64407_ok : checkTreeNode 11 72 9 [4,6,1,8,2,0,0,5,0,3] [] [] t64407 = true := by
  decide +kernel
def t64406 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t64406_ok : checkTreeNode 11 72 9 [4,6,1,0,2,0,0,5,0,3] [8] [] t64406 = true := by
  decide +kernel
def t64405 : CertTree := (.advance 8 10 t103556)
theorem t64405_ok : checkTreeNode 11 72 9 [4,7,1,0,2,0,5,0,6,3] [] [] t64405 = true := by
  dsimp only [t64405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103556_ok]
  decide +kernel
def t64404 : CertTree := (.conflictDup 0 3 8 10)
theorem t64404_ok : checkTreeNode 11 72 9 [4,6,1,0,2,0,5,0,8,3] [] [] t64404 = true := by
  decide +kernel
def t64403 : CertTree := (.branch false t103552 [(3,t103553),(5,t103554),(8,t103555)])
theorem t64403_ok : checkTreeNode 11 72 9 [4,6,1,0,2,0,5,8,0,3] [] [] t64403 = true := by
  dsimp only [t64403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103552_ok,t103553_ok,t103554_ok,t103555_ok]
  decide +kernel
def t64402 : CertTree := (.conflictDup 0 2 4 6)
theorem t64402_ok : checkTreeNode 11 72 9 [4,6,1,0,2,8,5,0,0,3] [] [] t64402 = true := by
  decide +kernel
def t64401 : CertTree := (.conflictDup 0 2 3 5)
theorem t64401_ok : checkTreeNode 11 72 9 [4,6,1,8,2,0,5,0,0,3] [] [] t64401 = true := by
  decide +kernel
def t64400 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t64400_ok : checkTreeNode 11 72 9 [4,6,1,0,2,0,5,0,0,3] [8] [] t64400 = true := by
  decide +kernel
def t64399 : CertTree := (.advance 8 10 t103551)
theorem t64399_ok : checkTreeNode 11 72 9 [4,0,1,0,2,5,0,8,6,3] [] [] t64399 = true := by
  dsimp only [t64399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103551_ok]
  decide +kernel
def t64398 : CertTree := (.advance 8 10 t103550)
theorem t64398_ok : checkTreeNode 11 72 9 [4,0,1,0,2,5,8,0,6,3] [] [] t64398 = true := by
  dsimp only [t64398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103550_ok]
  decide +kernel
def t64397 : CertTree := (.conflictDup 2 4 8 10)
theorem t64397_ok : checkTreeNode 11 72 9 [4,0,1,8,2,5,0,0,6,3] [] [] t64397 = true := by
  decide +kernel
def t64396 : CertTree := (.conflictDup 1 3 8 10)
theorem t64396_ok : checkTreeNode 11 72 9 [4,8,1,0,2,5,0,0,6,3] [] [] t64396 = true := by
  decide +kernel
def t64395 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64395_ok : checkTreeNode 11 72 9 [4,0,1,0,2,5,0,0,6,3] [8] [] t64395 = true := by
  decide +kernel
def t64394 : CertTree := (.branch false t103546 [(1,t103547),(3,t103548),(6,t103549)])
theorem t64394_ok : checkTreeNode 11 72 9 [4,0,1,0,2,5,0,6,8,3] [] [] t64394 = true := by
  dsimp only [t64394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103546_ok,t103547_ok,t103548_ok,t103549_ok]
  decide +kernel
def t64393 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e292614928f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t64393_ok : checkTreeNode 11 72 9 [4,0,1,0,2,5,8,6,0,3] [] [] t64393 = true := by
  decide +kernel
def t64392 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t64392_ok : checkTreeNode 11 72 9 [4,0,1,8,2,5,0,6,0,3] [] [] t64392 = true := by
  decide +kernel
def t64391 : CertTree := (.advance 1 3 t103545)
theorem t64391_ok : checkTreeNode 11 72 9 [4,8,1,0,2,5,0,6,0,3] [] [] t64391 = true := by
  dsimp only [t64391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103545_ok]
  decide +kernel
def t64390 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t64390_ok : checkTreeNode 11 72 9 [4,0,1,0,2,5,0,6,0,3] [8] [] t64390 = true := by
  decide +kernel
def t64389 : CertTree := (.dual 5 [(1,p 0x89a318a2c520c2104),(3,p 0x1e318c)] [])
theorem t64389_ok : checkTreeNode 11 72 9 [4,5,1,0,2,0,0,7,8,3] [] [] t64389 = true := by
  decide +kernel
def t64388 : CertTree := (.advance 0 2 t103544)
theorem t64388_ok : checkTreeNode 11 72 9 [4,5,1,0,2,0,8,7,0,3] [] [] t64388 = true := by
  dsimp only [t64388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103544_ok]
  decide +kernel
def t64387 : CertTree := (.conflictDup 0 3 4 6)
theorem t64387_ok : checkTreeNode 11 72 9 [4,5,1,0,2,8,0,7,0,3] [] [] t64387 = true := by
  decide +kernel
def t64386 : CertTree := (.conflictDup 0 3 3 5)
theorem t64386_ok : checkTreeNode 11 72 9 [4,5,1,8,2,0,0,7,0,3] [] [] t64386 = true := by
  decide +kernel
def t64385 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t64385_ok : checkTreeNode 11 72 9 [4,5,1,0,2,0,0,7,0,3] [8] [] t64385 = true := by
  decide +kernel
def t64384 : CertTree := (.advance 0 2 t103543)
theorem t64384_ok : checkTreeNode 11 72 9 [4,5,1,0,2,0,7,0,8,3] [] [] t64384 = true := by
  dsimp only [t64384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103543_ok]
  decide +kernel
def t64383 : CertTree := (.advance 0 2 t103542)
theorem t64383_ok : checkTreeNode 11 72 9 [4,5,1,0,2,0,7,8,0,3] [] [] t64383 = true := by
  dsimp only [t64383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103542_ok]
  decide +kernel
def t64382 : CertTree := (.conflictDup 0 3 4 6)
theorem t64382_ok : checkTreeNode 11 72 9 [4,5,1,0,2,8,7,0,0,3] [] [] t64382 = true := by
  decide +kernel
def t64381 : CertTree := (.conflictDup 0 3 3 5)
theorem t64381_ok : checkTreeNode 11 72 9 [4,5,1,8,2,0,7,0,0,3] [] [] t64381 = true := by
  decide +kernel
def t64380 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t64380_ok : checkTreeNode 11 72 9 [4,5,1,0,2,0,7,0,0,3] [8] [] t64380 = true := by
  decide +kernel
def t33438 : CertTree := (.conflictDup 0 2 8 10)
theorem t33438_ok : checkTreeNode 11 72 8 [6,4,1,0,2,0,0,0,7,3] [] [] t33438 = true := by
  decide +kernel
def t33437 : CertTree := (.branch false t64420 [(3,t64421),(5,t64422),(6,t64423),(8,t64424)])
theorem t33437_ok : checkTreeNode 11 72 8 [6,4,1,0,2,0,0,7,0,3] [] [] t33437 = true := by
  dsimp only [t33437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64420_ok,t64421_ok,t64422_ok,t64423_ok,t64424_ok]
  decide +kernel
def t33436 : CertTree := (.branch false t64415 [(3,t64416),(5,t64417),(7,t64418),(8,t64419)])
theorem t33436_ok : checkTreeNode 11 72 8 [6,4,1,0,2,0,7,0,0,3] [] [] t33436 = true := by
  dsimp only [t33436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64415_ok,t64416_ok,t64417_ok,t64418_ok,t64419_ok]
  decide +kernel
def t33435 : CertTree := (.dual 11 [(1,p 0xaaa990730839468c41862082902),(3,p 0xaa239ce)] [])
theorem t33435_ok : checkTreeNode 11 72 8 [6,4,1,0,2,7,0,0,0,3] [] [] t33435 = true := by
  decide +kernel
def t33434 : CertTree := (.conflictDup 0 2 2 5)
theorem t33434_ok : checkTreeNode 11 72 8 [6,4,1,7,2,0,0,0,0,3] [] [] t33434 = true := by
  decide +kernel
def t33433 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t33433_ok : checkTreeNode 11 72 8 [6,4,1,0,2,0,0,0,0,3] [7] [] t33433 = true := by
  decide +kernel
def t33432 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33432_ok : checkTreeNode 11 72 8 [4,0,1,0,2,0,7,6,5,3] [] [] t33432 = true := by
  decide +kernel
def t33431 : CertTree := (.advance 8 10 t64414)
theorem t33431_ok : checkTreeNode 11 72 8 [4,0,1,0,2,7,0,6,5,3] [] [] t33431 = true := by
  dsimp only [t33431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64414_ok]
  decide +kernel
def t33430 : CertTree := (.conflictDup 2 4 8 10)
theorem t33430_ok : checkTreeNode 11 72 8 [4,0,1,7,2,0,0,6,5,3] [] [] t33430 = true := by
  decide +kernel
def t33429 : CertTree := (.conflictDup 1 3 8 10)
theorem t33429_ok : checkTreeNode 11 72 8 [4,7,1,0,2,0,0,6,5,3] [] [] t33429 = true := by
  decide +kernel
def t33428 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33428_ok : checkTreeNode 11 72 8 [4,0,1,0,2,0,0,6,5,3] [7] [] t33428 = true := by
  decide +kernel
def t33427 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33427_ok : checkTreeNode 11 72 8 [4,0,1,0,2,0,6,7,5,3] [] [] t33427 = true := by
  decide +kernel
def t33426 : CertTree := (.advance 8 10 t64413)
theorem t33426_ok : checkTreeNode 11 72 8 [4,0,1,0,2,7,6,0,5,3] [] [] t33426 = true := by
  dsimp only [t33426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64413_ok]
  decide +kernel
def t33425 : CertTree := (.conflictDup 2 4 8 10)
theorem t33425_ok : checkTreeNode 11 72 8 [4,0,1,7,2,0,6,0,5,3] [] [] t33425 = true := by
  decide +kernel
def t33424 : CertTree := (.conflictDup 1 3 8 10)
theorem t33424_ok : checkTreeNode 11 72 8 [4,7,1,0,2,0,6,0,5,3] [] [] t33424 = true := by
  decide +kernel
def t33423 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33423_ok : checkTreeNode 11 72 8 [4,0,1,0,2,0,6,0,5,3] [7] [] t33423 = true := by
  decide +kernel
def t33422 : CertTree := (.advance 8 10 t64412)
theorem t33422_ok : checkTreeNode 11 72 8 [4,6,1,0,2,0,0,0,5,3] [] [] t33422 = true := by
  dsimp only [t33422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64412_ok]
  decide +kernel
def t33421 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33421_ok : checkTreeNode 11 72 8 [4,0,1,0,2,0,7,5,6,3] [] [] t33421 = true := by
  decide +kernel
def t33420 : CertTree := (.conflictDup 4 6 8 10)
theorem t33420_ok : checkTreeNode 11 72 8 [4,0,1,0,2,7,0,5,6,3] [] [] t33420 = true := by
  decide +kernel
def t33419 : CertTree := (.conflictDup 3 5 8 10)
theorem t33419_ok : checkTreeNode 11 72 8 [4,0,1,7,2,0,0,5,6,3] [] [] t33419 = true := by
  decide +kernel
def t33418 : CertTree := (.conflictDup 0 2 7 9)
theorem t33418_ok : checkTreeNode 11 72 8 [4,7,1,0,2,0,0,5,6,3] [] [] t33418 = true := by
  decide +kernel
def t33417 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33417_ok : checkTreeNode 11 72 8 [4,0,1,0,2,0,0,5,6,3] [7] [] t33417 = true := by
  decide +kernel
def t33416 : CertTree := (.advance 4 6 t64411)
theorem t33416_ok : checkTreeNode 11 72 8 [4,0,1,0,2,6,0,5,7,3] [] [] t33416 = true := by
  dsimp only [t33416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64411_ok]
  decide +kernel
def t33415 : CertTree := (.dual 9999 [(909,p 0x15292814938d1483122082),(909,p 0x15292812938b14830e1882),(227,p 0xe1882)] [])
theorem t33415_ok : checkTreeNode 11 72 8 [4,0,1,0,2,6,7,5,0,3] [] [] t33415 = true := by
  decide +kernel
def t33414 : CertTree := (.conflictDup 2 4 4 6)
theorem t33414_ok : checkTreeNode 11 72 8 [4,0,1,7,2,6,0,5,0,3] [] [] t33414 = true := by
  decide +kernel
def t33413 : CertTree := (.conflictDup 1 3 4 6)
theorem t33413_ok : checkTreeNode 11 72 8 [4,7,1,0,2,6,0,5,0,3] [] [] t33413 = true := by
  decide +kernel
def t33412 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33412_ok : checkTreeNode 11 72 8 [4,0,1,0,2,6,0,5,0,3] [7] [] t33412 = true := by
  decide +kernel
def t33411 : CertTree := (.branch false t64406 [(3,t64407),(5,t64408),(6,t64409),(8,t64410)])
theorem t33411_ok : checkTreeNode 11 72 8 [4,6,1,0,2,0,0,5,0,3] [] [] t33411 = true := by
  dsimp only [t33411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64406_ok,t64407_ok,t64408_ok,t64409_ok,t64410_ok]
  decide +kernel
def t33410 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33410_ok : checkTreeNode 11 72 8 [4,0,1,0,2,0,5,7,6,3] [] [] t33410 = true := by
  decide +kernel
def t33409 : CertTree := (.conflictDup 4 6 8 10)
theorem t33409_ok : checkTreeNode 11 72 8 [4,0,1,0,2,7,5,0,6,3] [] [] t33409 = true := by
  decide +kernel
def t33408 : CertTree := (.conflictDup 3 5 8 10)
theorem t33408_ok : checkTreeNode 11 72 8 [4,0,1,7,2,0,5,0,6,3] [] [] t33408 = true := by
  decide +kernel
def t33407 : CertTree := (.advance 1 3 t64405)
theorem t33407_ok : checkTreeNode 11 72 8 [4,7,1,0,2,0,5,0,6,3] [] [] t33407 = true := by
  dsimp only [t33407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64405_ok]
  decide +kernel
def t33406 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33406_ok : checkTreeNode 11 72 8 [4,0,1,0,2,0,5,0,6,3] [7] [] t33406 = true := by
  decide +kernel
def t33405 : CertTree := (.branch false t64400 [(3,t64401),(5,t64402),(7,t64403),(8,t64404)])
theorem t33405_ok : checkTreeNode 11 72 8 [4,6,1,0,2,0,5,0,0,3] [] [] t33405 = true := by
  dsimp only [t33405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64400_ok,t64401_ok,t64402_ok,t64403_ok,t64404_ok]
  decide +kernel
def t33404 : CertTree := (.branch false t64395 [(1,t64396),(3,t64397),(6,t64398),(7,t64399)])
theorem t33404_ok : checkTreeNode 11 72 8 [4,0,1,0,2,5,0,0,6,3] [] [] t33404 = true := by
  dsimp only [t33404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64395_ok,t64396_ok,t64397_ok,t64398_ok,t64399_ok]
  decide +kernel
def t33403 : CertTree := (.branch false t64390 [(1,t64391),(3,t64392),(6,t64393),(8,t64394)])
theorem t33403_ok : checkTreeNode 11 72 8 [4,0,1,0,2,5,0,6,0,3] [] [] t33403 = true := by
  dsimp only [t33403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64390_ok,t64391_ok,t64392_ok,t64393_ok,t64394_ok]
  decide +kernel
def t33402 : CertTree := (.conflictDup 0 3 8 10)
theorem t33402_ok : checkTreeNode 11 72 8 [4,5,1,0,2,0,0,0,7,3] [] [] t33402 = true := by
  decide +kernel
def t33401 : CertTree := (.branch false t64385 [(3,t64386),(5,t64387),(6,t64388),(8,t64389)])
theorem t33401_ok : checkTreeNode 11 72 8 [4,5,1,0,2,0,0,7,0,3] [] [] t33401 = true := by
  dsimp only [t33401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64385_ok,t64386_ok,t64387_ok,t64388_ok,t64389_ok]
  decide +kernel
def t33400 : CertTree := (.branch false t64380 [(3,t64381),(5,t64382),(7,t64383),(8,t64384)])
theorem t33400_ok : checkTreeNode 11 72 8 [4,5,1,0,2,0,7,0,0,3] [] [] t33400 = true := by
  dsimp only [t33400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64380_ok,t64381_ok,t64382_ok,t64383_ok,t64384_ok]
  decide +kernel
def t33399 : CertTree := (.conflictDup 0 2 4 6)
theorem t33399_ok : checkTreeNode 11 72 8 [4,5,1,0,2,7,0,0,0,3] [] [] t33399 = true := by
  decide +kernel
def t33398 : CertTree := (.conflictDup 0 2 3 5)
theorem t33398_ok : checkTreeNode 11 72 8 [4,5,1,7,2,0,0,0,0,3] [] [] t33398 = true := by
  decide +kernel
def t33397 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t33397_ok : checkTreeNode 11 72 8 [4,5,1,0,2,0,0,0,0,3] [7] [] t33397 = true := by
  decide +kernel
def t14519 : CertTree := (.dual 10002 [(1667,p 0xaa678e628b14830a4107),(1666,p 0x89e68c6287)] [])
theorem t14519_ok : checkTreeNode 11 72 7 [0,4,1,0,2,0,0,0,6,3] [] [] t14519 = true := by
  decide +kernel
def t14518 : CertTree := (.dual 10001 [(625,p 0x1529282a890628d18830a410b),(312,p 0x1529282a890628b14830a4107),(313,p 0x1529282678e628b14830a4107),(938,p 0x1525281e68c6287)] [])
theorem t14518_ok : checkTreeNode 11 72 7 [0,4,1,0,2,0,0,6,0,3] [] [] t14518 = true := by
  decide +kernel
def t14517 : CertTree := (.dual 10004 [(455,p 0x1554a41c890628d18830a410b),(303,p 0x1554a41c88e628b14830a4107),(606,p 0x1554941c78e628b14830a4107),(1212,p 0x54842068c6287)] [])
theorem t14517_ok : checkTreeNode 11 72 7 [0,4,1,0,2,0,6,0,0,3] [] [] t14517 = true := by
  decide +kernel
def t14516 : CertTree := (.dual 11 [(1,p 0x1555524e610728d18830c410b),(2,p 0x2a88e7387)] [])
theorem t14516_ok : checkTreeNode 11 72 7 [0,4,1,0,2,6,0,0,0,3] [] [] t14516 = true := by
  decide +kernel
def t14515 : CertTree := (.dual 30 [(1,p 0xaaaaaa418a1cc40c618b),(2,p 0x5555511cc50c6209),(2,p 0x2aa9e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t14515_ok : checkTreeNode 11 72 7 [0,4,1,6,2,0,0,0,0,3] [] [] t14515 = true := by
  decide +kernel
def t14514 : CertTree := (.branch false t33433 [(3,t33434),(5,t33435),(6,t33436),(7,t33437),(8,t33438)])
theorem t14514_ok : checkTreeNode 11 72 7 [6,4,1,0,2,0,0,0,0,3] [] [] t14514 = true := by
  dsimp only [t14514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33433_ok,t33434_ok,t33435_ok,t33436_ok,t33437_ok,t33438_ok]
  decide +kernel
def t14513 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f18830a410b),(2,p 0x2aaaa88e628d1483084109),(2,p 0x5553cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t14513_ok : checkTreeNode 11 72 7 [0,4,1,0,2,0,0,0,0,3] [6] [] t14513 = true := by
  decide +kernel
def t14512 : CertTree := (.branch false t33428 [(1,t33429),(3,t33430),(5,t33431),(6,t33432)])
theorem t14512_ok : checkTreeNode 11 72 7 [4,0,1,0,2,0,0,6,5,3] [] [] t14512 = true := by
  dsimp only [t14512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33428_ok,t33429_ok,t33430_ok,t33431_ok,t33432_ok]
  decide +kernel
def t14511 : CertTree := (.branch false t33423 [(1,t33424),(3,t33425),(5,t33426),(7,t33427)])
theorem t14511_ok : checkTreeNode 11 72 7 [4,0,1,0,2,0,6,0,5,3] [] [] t14511 = true := by
  dsimp only [t14511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33423_ok,t33424_ok,t33425_ok,t33426_ok,t33427_ok]
  decide +kernel
def t14510 : CertTree := (.conflictDup 4 6 8 10)
theorem t14510_ok : checkTreeNode 11 72 7 [4,0,1,0,2,6,0,0,5,3] [] [] t14510 = true := by
  decide +kernel
def t14509 : CertTree := (.conflictDup 3 5 8 10)
theorem t14509_ok : checkTreeNode 11 72 7 [4,0,1,6,2,0,0,0,5,3] [] [] t14509 = true := by
  decide +kernel
def t14508 : CertTree := (.advance 1 3 t33422)
theorem t14508_ok : checkTreeNode 11 72 7 [4,6,1,0,2,0,0,0,5,3] [] [] t14508 = true := by
  dsimp only [t14508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33422_ok]
  decide +kernel
def t14507 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t14507_ok : checkTreeNode 11 72 7 [4,0,1,0,2,0,0,0,5,3] [6] [] t14507 = true := by
  decide +kernel
def t14506 : CertTree := (.branch false t33417 [(1,t33418),(3,t33419),(5,t33420),(6,t33421)])
theorem t14506_ok : checkTreeNode 11 72 7 [4,0,1,0,2,0,0,5,6,3] [] [] t14506 = true := by
  dsimp only [t14506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33417_ok,t33418_ok,t33419_ok,t33420_ok,t33421_ok]
  decide +kernel
def t14505 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14505_ok : checkTreeNode 11 72 7 [4,0,1,0,2,0,6,5,0,3] [] [] t14505 = true := by
  decide +kernel
def t14504 : CertTree := (.branch false t33412 [(1,t33413),(3,t33414),(6,t33415),(8,t33416)])
theorem t14504_ok : checkTreeNode 11 72 7 [4,0,1,0,2,6,0,5,0,3] [] [] t14504 = true := by
  dsimp only [t14504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33412_ok,t33413_ok,t33414_ok,t33415_ok,t33416_ok]
  decide +kernel
def t14503 : CertTree := (.dual 10002 [(313,p 0xa949415548314398818c3162882),(937,p 0xa949415447314318818c3162882),(1875,p 0x4a52)] [])
theorem t14503_ok : checkTreeNode 11 72 7 [4,0,1,6,2,0,0,5,0,3] [] [] t14503 = true := by
  decide +kernel
def t14502 : CertTree := (.advance 1 3 t33411)
theorem t14502_ok : checkTreeNode 11 72 7 [4,6,1,0,2,0,0,5,0,3] [] [] t14502 = true := by
  dsimp only [t14502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33411_ok]
  decide +kernel
def t14501 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t14501_ok : checkTreeNode 11 72 7 [4,0,1,0,2,0,0,5,0,3] [6] [] t14501 = true := by
  decide +kernel
def t14500 : CertTree := (.branch false t33406 [(1,t33407),(3,t33408),(5,t33409),(7,t33410)])
theorem t14500_ok : checkTreeNode 11 72 7 [4,0,1,0,2,0,5,0,6,3] [] [] t14500 = true := by
  dsimp only [t14500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33406_ok,t33407_ok,t33408_ok,t33409_ok,t33410_ok]
  decide +kernel
def t14499 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14499_ok : checkTreeNode 11 72 7 [4,0,1,0,2,0,5,6,0,3] [] [] t14499 = true := by
  decide +kernel
def t14498 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14498_ok : checkTreeNode 11 72 7 [4,0,1,0,2,6,5,0,0,3] [] [] t14498 = true := by
  decide +kernel
def t14497 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882)] [])
theorem t14497_ok : checkTreeNode 11 72 7 [4,0,1,6,2,0,5,0,0,3] [] [] t14497 = true := by
  decide +kernel
def t14496 : CertTree := (.advance 1 3 t33405)
theorem t14496_ok : checkTreeNode 11 72 7 [4,6,1,0,2,0,5,0,0,3] [] [] t14496 = true := by
  dsimp only [t14496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33405_ok]
  decide +kernel
def t14495 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t14495_ok : checkTreeNode 11 72 7 [4,0,1,0,2,0,5,0,0,3] [6] [] t14495 = true := by
  decide +kernel
def t14494 : CertTree := (.advance 4 6 t33404)
theorem t14494_ok : checkTreeNode 11 72 7 [4,0,1,0,2,5,0,0,6,3] [] [] t14494 = true := by
  dsimp only [t14494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33404_ok]
  decide +kernel
def t14493 : CertTree := (.advance 4 6 t33403)
theorem t14493_ok : checkTreeNode 11 72 7 [4,0,1,0,2,5,0,6,0,3] [] [] t14493 = true := by
  dsimp only [t14493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33403_ok]
  decide +kernel
def t14492 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14492_ok : checkTreeNode 11 72 7 [4,0,1,0,2,5,6,0,0,3] [] [] t14492 = true := by
  decide +kernel
def t14491 : CertTree := (.conflictDup 2 4 4 6)
theorem t14491_ok : checkTreeNode 11 72 7 [4,0,1,6,2,5,0,0,0,3] [] [] t14491 = true := by
  decide +kernel
def t14490 : CertTree := (.conflictDup 1 3 4 6)
theorem t14490_ok : checkTreeNode 11 72 7 [4,6,1,0,2,5,0,0,0,3] [] [] t14490 = true := by
  decide +kernel
def t14489 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t14489_ok : checkTreeNode 11 72 7 [4,0,1,0,2,5,0,0,0,3] [6] [] t14489 = true := by
  decide +kernel
def t14488 : CertTree := (.branch false t33397 [(3,t33398),(5,t33399),(6,t33400),(7,t33401),(8,t33402)])
theorem t14488_ok : checkTreeNode 11 72 7 [4,5,1,0,2,0,0,0,0,3] [] [] t14488 = true := by
  dsimp only [t14488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33397_ok,t33398_ok,t33399_ok,t33400_ok,t33401_ok,t33402_ok]
  decide +kernel
def t4794 : CertTree := (.branch false t14513 [(0,t14514),(3,t14515),(5,t14516),(6,t14517),(7,t14518),(8,t14519)])
theorem t4794_ok : checkTreeNode 11 72 6 [0,4,1,0,2,0,0,0,0,3] [] [] t4794 = true := by
  dsimp only [t4794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14513_ok,t14514_ok,t14515_ok,t14516_ok,t14517_ok,t14518_ok,t14519_ok]
  decide +kernel
def t4793 : CertTree := (.branch false t14507 [(1,t14508),(3,t14509),(5,t14510),(6,t14511),(7,t14512)])
theorem t4793_ok : checkTreeNode 11 72 6 [4,0,1,0,2,0,0,0,5,3] [] [] t4793 = true := by
  dsimp only [t4793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14507_ok,t14508_ok,t14509_ok,t14510_ok,t14511_ok,t14512_ok]
  decide +kernel
def t4792 : CertTree := (.branch false t14501 [(1,t14502),(3,t14503),(5,t14504),(6,t14505),(8,t14506)])
theorem t4792_ok : checkTreeNode 11 72 6 [4,0,1,0,2,0,0,5,0,3] [] [] t4792 = true := by
  dsimp only [t4792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14501_ok,t14502_ok,t14503_ok,t14504_ok,t14505_ok,t14506_ok]
  decide +kernel
def t4791 : CertTree := (.branch false t14495 [(1,t14496),(3,t14497),(5,t14498),(7,t14499),(8,t14500)])
theorem t4791_ok : checkTreeNode 11 72 6 [4,0,1,0,2,0,5,0,0,3] [] [] t4791 = true := by
  dsimp only [t4791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14495_ok,t14496_ok,t14497_ok,t14498_ok,t14499_ok,t14500_ok]
  decide +kernel
def t4790 : CertTree := (.branch false t14489 [(1,t14490),(3,t14491),(6,t14492),(7,t14493),(8,t14494)])
theorem t4790_ok : checkTreeNode 11 72 6 [4,0,1,0,2,5,0,0,0,3] [] [] t4790 = true := by
  dsimp only [t4790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14489_ok,t14490_ok,t14491_ok,t14492_ok,t14493_ok,t14494_ok]
  decide +kernel
def t4789 : CertTree := (.dual 10001 [(114,p 0x155554c831439881cc3162882),(1136,p 0x155553c7314398818c3162882),(795,p 0x2a99e318c)] [])
theorem t4789_ok : checkTreeNode 11 72 6 [4,0,1,5,2,0,0,0,0,3] [] [] t4789 = true := by
  decide +kernel
def t4788 : CertTree := (.advance 1 3 t14488)
theorem t4788_ok : checkTreeNode 11 72 6 [4,5,1,0,2,0,0,0,0,3] [] [] t4788 = true := by
  dsimp only [t4788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14488_ok]
  decide +kernel
def t4787 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f1883162882),(2,p 0x2aaaa88e628d1483122082),(2,p 0xaaa79e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t4787_ok : checkTreeNode 11 72 6 [4,0,1,0,2,0,0,0,0,3] [5] [] t4787 = true := by
  decide +kernel
def t1220 : CertTree := (.dual 9998 [(714,p 0x2aaaa51cc28e51e390634d),(1429,p 0x2a42101c3)] [])
theorem t1220_ok : checkTreeNode 11 72 5 [0,0,1,0,2,4,0,0,0,3] [] [] t1220 = true := by
  decide +kernel
def t1219 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628731031862cb),(2,p 0x155554473143188249),(2,p 0xaaa79e318a1c7),(1,p 0x29291e318c145),(9,p 0x3)] [])
theorem t1219_ok : checkTreeNode 11 72 5 [0,0,1,4,2,0,0,0,0,3] [] [] t1219 = true := by
  decide +kernel
def t1218 : CertTree := (.advance 1 3 t4794)
theorem t1218_ok : checkTreeNode 11 72 5 [0,4,1,0,2,0,0,0,0,3] [] [] t1218 = true := by
  dsimp only [t1218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4794_ok]
  decide +kernel
def t1217 : CertTree := (.branch false t4787 [(1,t4788),(3,t4789),(5,t4790),(6,t4791),(7,t4792),(8,t4793)])
theorem t1217_ok : checkTreeNode 11 72 5 [4,0,1,0,2,0,0,0,0,3] [] [] t1217 = true := by
  dsimp only [t1217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4787_ok,t4788_ok,t4789_ok,t4790_ok,t4791_ok,t4792_ok,t4793_ok]
  decide +kernel
end Pure11L72
