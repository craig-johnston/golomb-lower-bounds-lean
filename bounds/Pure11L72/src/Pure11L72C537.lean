import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227468 : CertTree := (.conflictDup 3 5 8 10)
theorem t227468_ok : checkTreeNode 11 72 16 [2,1,8,15,4,10,7,5,13,6] [] [] t227468 = true := by
  decide +kernel
def t227467 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227467_ok : checkTreeNode 11 72 16 [2,1,8,0,4,10,7,5,13,6] [15] [] t227467 = true := by
  decide +kernel
def t223885 : CertTree := (.conflictDup 2 4 6 9)
theorem t223885_ok : checkTreeNode 11 72 15 [2,1,8,14,4,13,7,5,10,6] [] [] t223885 = true := by
  decide +kernel
def t223884 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t223884_ok : checkTreeNode 11 72 15 [2,1,8,0,4,13,7,5,10,6] [14] [] t223884 = true := by
  decide +kernel
def t223883 : CertTree := (.branch false t227467 [(3,t227468)])
theorem t223883_ok : checkTreeNode 11 72 15 [2,1,8,0,4,10,7,5,13,6] [] [] t223883 = true := by
  dsimp only [t223883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227467_ok,t227468_ok]
  decide +kernel
def t223882 : CertTree := (.conflictDup 3 5 8 10)
theorem t223882_ok : checkTreeNode 11 72 15 [2,1,7,14,4,9,11,5,12,6] [] [] t223882 = true := by
  decide +kernel
def t223881 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t223881_ok : checkTreeNode 11 72 15 [2,1,7,0,4,9,11,5,12,6] [14] [] t223881 = true := by
  decide +kernel
def t223880 : CertTree := (.conflictDup 1 3 8 10)
theorem t223880_ok : checkTreeNode 11 72 15 [2,1,14,9,4,6,11,5,7,8] [] [] t223880 = true := by
  decide +kernel
def t223879 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223879_ok : checkTreeNode 11 72 15 [2,1,0,9,4,6,11,5,7,8] [14] [] t223879 = true := by
  decide +kernel
def t215360 : CertTree := (.branch false t223884 [(3,t223885)])
theorem t215360_ok : checkTreeNode 11 72 14 [2,1,8,0,4,13,7,5,10,6] [] [] t215360 = true := by
  dsimp only [t215360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223884_ok,t223885_ok]
  decide +kernel
def t215359 : CertTree := (.conflictDup 2 4 7 10)
theorem t215359_ok : checkTreeNode 11 72 14 [2,1,8,13,4,0,7,5,10,6] [] [] t215359 = true := by
  decide +kernel
def t215358 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t215358_ok : checkTreeNode 11 72 14 [2,1,8,0,4,0,7,5,10,6] [13] [] t215358 = true := by
  decide +kernel
def t215357 : CertTree := (.advance 4 6 t223883)
theorem t215357_ok : checkTreeNode 11 72 14 [2,1,8,0,4,10,7,5,13,6] [] [] t215357 = true := by
  dsimp only [t215357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223883_ok]
  decide +kernel
def t215356 : CertTree := (.conflictDup 1 4 5 8)
theorem t215356_ok : checkTreeNode 11 72 14 [2,1,8,13,4,10,7,5,0,6] [] [] t215356 = true := by
  decide +kernel
def t215355 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t215355_ok : checkTreeNode 11 72 14 [2,1,8,0,4,10,7,5,0,6] [13] [] t215355 = true := by
  decide +kernel
def t215354 : CertTree := (.conflictDup 0 4 7 10)
theorem t215354_ok : checkTreeNode 11 72 14 [2,1,7,13,4,11,9,5,12,6] [] [] t215354 = true := by
  decide +kernel
def t215353 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t215353_ok : checkTreeNode 11 72 14 [2,1,7,0,4,11,9,5,12,6] [13] [] t215353 = true := by
  decide +kernel
def t215352 : CertTree := (.branch false t223881 [(3,t223882)])
theorem t215352_ok : checkTreeNode 11 72 14 [2,1,7,0,4,9,11,5,12,6] [] [] t215352 = true := by
  dsimp only [t215352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223881_ok,t223882_ok]
  decide +kernel
def t215351 : CertTree := (.branch false t223879 [(2,t223880)])
theorem t215351_ok : checkTreeNode 11 72 14 [2,1,0,9,4,6,11,5,7,8] [] [] t215351 = true := by
  dsimp only [t215351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223879_ok,t223880_ok]
  decide +kernel
def t197877 : CertTree := (.branch false t215358 [(3,t215359),(5,t215360)])
theorem t197877_ok : checkTreeNode 11 72 13 [2,1,8,0,4,0,7,5,10,6] [] [] t197877 = true := by
  dsimp only [t197877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215358_ok,t215359_ok,t215360_ok]
  decide +kernel
def t197876 : CertTree := (.branch false t215355 [(3,t215356),(8,t215357)])
theorem t197876_ok : checkTreeNode 11 72 13 [2,1,8,0,4,10,7,5,0,6] [] [] t197876 = true := by
  dsimp only [t197876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215355_ok,t215356_ok,t215357_ok]
  decide +kernel
def t197875 : CertTree := (.conflictDup 4 6 6 8)
theorem t197875_ok : checkTreeNode 11 72 13 [2,1,7,0,4,12,11,5,9,6] [] [] t197875 = true := by
  decide +kernel
def t197874 : CertTree := (.conflictDup 1 4 7 10)
theorem t197874_ok : checkTreeNode 11 72 13 [2,1,7,12,4,0,11,5,9,6] [] [] t197874 = true := by
  decide +kernel
def t197873 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t197873_ok : checkTreeNode 11 72 13 [2,1,7,0,4,0,11,5,9,6] [12] [] t197873 = true := by
  decide +kernel
def t197872 : CertTree := (.conflictDup 4 6 7 9)
theorem t197872_ok : checkTreeNode 11 72 13 [2,1,7,0,4,12,9,5,11,6] [] [] t197872 = true := by
  decide +kernel
def t197871 : CertTree := (.conflictDup 0 4 7 10)
theorem t197871_ok : checkTreeNode 11 72 13 [2,1,7,12,4,0,9,5,11,6] [] [] t197871 = true := by
  decide +kernel
def t197870 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t197870_ok : checkTreeNode 11 72 13 [2,1,7,0,4,0,9,5,11,6] [12] [] t197870 = true := by
  decide +kernel
def t197869 : CertTree := (.branch false t215353 [(3,t215354)])
theorem t197869_ok : checkTreeNode 11 72 13 [2,1,7,0,4,11,9,5,12,6] [] [] t197869 = true := by
  dsimp only [t197869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215353_ok,t215354_ok]
  decide +kernel
def t197868 : CertTree := (.conflictDup 1 4 5 7)
theorem t197868_ok : checkTreeNode 11 72 13 [2,1,7,12,4,11,9,5,0,6] [] [] t197868 = true := by
  decide +kernel
def t197867 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t197867_ok : checkTreeNode 11 72 13 [2,1,7,0,4,11,9,5,0,6] [12] [] t197867 = true := by
  decide +kernel
def t197866 : CertTree := (.conflictDup 6 8 8 10)
theorem t197866_ok : checkTreeNode 11 72 13 [2,1,7,0,4,9,12,5,11,6] [] [] t197866 = true := by
  decide +kernel
def t197865 : CertTree := (.conflictDup 0 4 7 10)
theorem t197865_ok : checkTreeNode 11 72 13 [2,1,7,12,4,9,0,5,11,6] [] [] t197865 = true := by
  decide +kernel
def t197864 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t197864_ok : checkTreeNode 11 72 13 [2,1,7,0,4,9,0,5,11,6] [12] [] t197864 = true := by
  decide +kernel
def t197863 : CertTree := (.advance 4 6 t215352)
theorem t197863_ok : checkTreeNode 11 72 13 [2,1,7,0,4,9,11,5,12,6] [] [] t197863 = true := by
  dsimp only [t197863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215352_ok]
  decide +kernel
def t197862 : CertTree := (.conflictDup 3 5 6 8)
theorem t197862_ok : checkTreeNode 11 72 13 [2,1,7,12,4,9,11,5,0,6] [] [] t197862 = true := by
  decide +kernel
def t197861 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t197861_ok : checkTreeNode 11 72 13 [2,1,7,0,4,9,11,5,0,6] [12] [] t197861 = true := by
  decide +kernel
def t197860 : CertTree := (.advance 3 5 t215351)
theorem t197860_ok : checkTreeNode 11 72 13 [2,1,0,9,4,6,11,5,7,8] [] [] t197860 = true := by
  dsimp only [t197860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215351_ok]
  decide +kernel
def t169857 : CertTree := (.advance 6 8 t197877)
theorem t169857_ok : checkTreeNode 11 72 12 [2,1,8,0,4,0,7,5,10,6] [] [] t169857 = true := by
  dsimp only [t169857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197877_ok]
  decide +kernel
def t169856 : CertTree := (.advance 6 8 t197876)
theorem t169856_ok : checkTreeNode 11 72 12 [2,1,8,0,4,10,7,5,0,6] [] [] t169856 = true := by
  dsimp only [t169856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197876_ok]
  decide +kernel
def t169855 : CertTree := (.branch false t197873 [(3,t197874),(5,t197875)])
theorem t169855_ok : checkTreeNode 11 72 12 [2,1,7,0,4,0,11,5,9,6] [] [] t169855 = true := by
  dsimp only [t169855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197873_ok,t197874_ok,t197875_ok]
  decide +kernel
def t169854 : CertTree := (.conflictDup 4 6 8 10)
theorem t169854_ok : checkTreeNode 11 72 12 [2,1,7,0,4,11,0,5,9,6] [] [] t169854 = true := by
  decide +kernel
def t169853 : CertTree := (.conflictDup 3 5 8 10)
theorem t169853_ok : checkTreeNode 11 72 12 [2,1,7,11,4,0,0,5,9,6] [] [] t169853 = true := by
  decide +kernel
def t169852 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t169852_ok : checkTreeNode 11 72 12 [2,1,7,0,4,0,0,5,9,6] [11] [] t169852 = true := by
  decide +kernel
def t169851 : CertTree := (.branch false t197870 [(3,t197871),(5,t197872)])
theorem t169851_ok : checkTreeNode 11 72 12 [2,1,7,0,4,0,9,5,11,6] [] [] t169851 = true := by
  dsimp only [t169851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197870_ok,t197871_ok,t197872_ok]
  decide +kernel
def t169850 : CertTree := (.branch false t197867 [(3,t197868),(8,t197869)])
theorem t169850_ok : checkTreeNode 11 72 12 [2,1,7,0,4,11,9,5,0,6] [] [] t169850 = true := by
  dsimp only [t169850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197867_ok,t197868_ok,t197869_ok]
  decide +kernel
def t169849 : CertTree := (.dual 10000 [(1429,p 0x1529281e398a),(1428,p 0x1525281e318a)] [])
theorem t169849_ok : checkTreeNode 11 72 12 [2,1,7,11,4,0,9,5,0,6] [] [] t169849 = true := by
  decide +kernel
def t169848 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t169848_ok : checkTreeNode 11 72 12 [2,1,7,0,4,0,9,5,0,6] [11] [] t169848 = true := by
  decide +kernel
def t169847 : CertTree := (.branch false t197864 [(3,t197865),(6,t197866)])
theorem t169847_ok : checkTreeNode 11 72 12 [2,1,7,0,4,9,0,5,11,6] [] [] t169847 = true := by
  dsimp only [t169847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197864_ok,t197865_ok,t197866_ok]
  decide +kernel
def t169846 : CertTree := (.branch false t197861 [(3,t197862),(8,t197863)])
theorem t169846_ok : checkTreeNode 11 72 12 [2,1,7,0,4,9,11,5,0,6] [] [] t169846 = true := by
  dsimp only [t169846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197861_ok,t197862_ok,t197863_ok]
  decide +kernel
def t169845 : CertTree := (.dual 10001 [(1667,p 0x2a525044839839ca),(833,p 0x1529281e39cc)] [])
theorem t169845_ok : checkTreeNode 11 72 12 [2,1,7,11,4,9,0,5,0,6] [] [] t169845 = true := by
  decide +kernel
def t169844 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t169844_ok : checkTreeNode 11 72 12 [2,1,7,0,4,9,0,5,0,6] [11] [] t169844 = true := by
  decide +kernel
def t169843 : CertTree := (.conflictDup 6 8 8 10)
theorem t169843_ok : checkTreeNode 11 72 12 [2,1,0,8,4,6,11,5,9,7] [] [] t169843 = true := by
  decide +kernel
def t169842 : CertTree := (.conflictDup 0 3 7 9)
theorem t169842_ok : checkTreeNode 11 72 12 [2,1,11,8,4,6,0,5,9,7] [] [] t169842 = true := by
  decide +kernel
def t169841 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t169841_ok : checkTreeNode 11 72 12 [2,1,0,8,4,6,0,5,9,7] [11] [] t169841 = true := by
  decide +kernel
def t169840 : CertTree := (.advance 7 9 t197860)
theorem t169840_ok : checkTreeNode 11 72 12 [2,1,0,9,4,6,11,5,7,8] [] [] t169840 = true := by
  dsimp only [t169840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197860_ok]
  decide +kernel
def t169839 : CertTree := (.conflictDup 2 4 7 10)
theorem t169839_ok : checkTreeNode 11 72 12 [2,1,11,9,4,6,0,5,7,8] [] [] t169839 = true := by
  decide +kernel
def t169838 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t169838_ok : checkTreeNode 11 72 12 [2,1,0,9,4,6,0,5,7,8] [11] [] t169838 = true := by
  decide +kernel
def t169837 : CertTree := (.conflictDup 4 6 8 10)
theorem t169837_ok : checkTreeNode 11 72 12 [2,1,0,6,4,11,9,5,8,7] [] [] t169837 = true := by
  decide +kernel
def t169836 : CertTree := (.conflictDup 0 4 7 10)
theorem t169836_ok : checkTreeNode 11 72 12 [2,1,11,6,4,0,9,5,8,7] [] [] t169836 = true := by
  decide +kernel
def t169835 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169835_ok : checkTreeNode 11 72 12 [2,1,0,6,4,0,9,5,8,7] [11] [] t169835 = true := by
  decide +kernel
def t169834 : CertTree := (.conflictDup 3 6 7 10)
theorem t169834_ok : checkTreeNode 11 72 12 [2,1,0,6,4,11,8,5,9,7] [] [] t169834 = true := by
  decide +kernel
def t169833 : CertTree := (.conflictDup 2 5 7 10)
theorem t169833_ok : checkTreeNode 11 72 12 [2,1,11,6,4,0,8,5,9,7] [] [] t169833 = true := by
  decide +kernel
def t169832 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169832_ok : checkTreeNode 11 72 12 [2,1,0,6,4,0,8,5,9,7] [11] [] t169832 = true := by
  decide +kernel
def t169831 : CertTree := (.conflictDup 6 8 8 10)
theorem t169831_ok : checkTreeNode 11 72 12 [2,1,0,6,4,8,11,5,9,7] [] [] t169831 = true := by
  decide +kernel
def t169830 : CertTree := (.conflictDup 2 5 7 10)
theorem t169830_ok : checkTreeNode 11 72 12 [2,1,11,6,4,8,0,5,9,7] [] [] t169830 = true := by
  decide +kernel
def t169829 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t169829_ok : checkTreeNode 11 72 12 [2,1,0,6,4,8,0,5,9,7] [11] [] t169829 = true := by
  decide +kernel
def t169828 : CertTree := (.conflictDup 4 6 8 10)
theorem t169828_ok : checkTreeNode 11 72 12 [2,1,0,6,4,11,9,5,7,8] [] [] t169828 = true := by
  decide +kernel
def t169827 : CertTree := (.conflictDup 0 4 7 10)
theorem t169827_ok : checkTreeNode 11 72 12 [2,1,11,6,4,0,9,5,7,8] [] [] t169827 = true := by
  decide +kernel
def t169826 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169826_ok : checkTreeNode 11 72 12 [2,1,0,6,4,0,9,5,7,8] [11] [] t169826 = true := by
  decide +kernel
def t169825 : CertTree := (.conflictDup 5 7 7 10)
theorem t169825_ok : checkTreeNode 11 72 12 [2,1,0,6,4,9,11,5,7,8] [] [] t169825 = true := by
  decide +kernel
def t169824 : CertTree := (.conflictDup 0 4 7 10)
theorem t169824_ok : checkTreeNode 11 72 12 [2,1,11,6,4,9,0,5,7,8] [] [] t169824 = true := by
  decide +kernel
def t169823 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t169823_ok : checkTreeNode 11 72 12 [2,1,0,6,4,9,0,5,7,8] [11] [] t169823 = true := by
  decide +kernel
def t133334 : CertTree := (.advance 0 3 t169857)
theorem t133334_ok : checkTreeNode 11 72 11 [2,1,8,0,4,0,7,5,10,6] [] [] t133334 = true := by
  dsimp only [t133334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169857_ok]
  decide +kernel
def t133333 : CertTree := (.advance 0 3 t169856)
theorem t133333_ok : checkTreeNode 11 72 11 [2,1,8,0,4,10,7,5,0,6] [] [] t133333 = true := by
  dsimp only [t133333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169856_ok]
  decide +kernel
def t133332 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t133332_ok : checkTreeNode 11 72 11 [2,1,8,10,4,0,7,5,0,6] [] [] t133332 = true := by
  decide +kernel
def t133331 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t133331_ok : checkTreeNode 11 72 11 [2,1,8,0,4,0,7,5,0,6] [10] [] t133331 = true := by
  decide +kernel
def t133330 : CertTree := (.conflictDup 6 8 8 10)
theorem t133330_ok : checkTreeNode 11 72 11 [2,1,0,8,4,7,10,5,9,6] [] [] t133330 = true := by
  decide +kernel
def t133329 : CertTree := (.conflictDup 1 3 4 6)
theorem t133329_ok : checkTreeNode 11 72 11 [2,1,10,8,4,7,0,5,9,6] [] [] t133329 = true := by
  decide +kernel
def t133328 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133328_ok : checkTreeNode 11 72 11 [2,1,0,8,4,7,0,5,9,6] [10] [] t133328 = true := by
  decide +kernel
def t133327 : CertTree := (.conflictDup 5 7 8 10)
theorem t133327_ok : checkTreeNode 11 72 11 [2,1,0,8,4,7,9,5,10,6] [] [] t133327 = true := by
  decide +kernel
def t133326 : CertTree := (.conflictDup 0 4 5 8)
theorem t133326_ok : checkTreeNode 11 72 11 [2,1,10,8,4,7,9,5,0,6] [] [] t133326 = true := by
  decide +kernel
def t133325 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133325_ok : checkTreeNode 11 72 11 [2,1,0,8,4,7,9,5,0,6] [10] [] t133325 = true := by
  decide +kernel
def t133324 : CertTree := (.conflictDup 4 6 7 9)
theorem t133324_ok : checkTreeNode 11 72 11 [2,1,0,7,4,10,8,5,9,6] [] [] t133324 = true := by
  decide +kernel
def t133323 : CertTree := (.conflictDup 0 4 7 10)
theorem t133323_ok : checkTreeNode 11 72 11 [2,1,10,7,4,0,8,5,9,6] [] [] t133323 = true := by
  decide +kernel
def t133322 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133322_ok : checkTreeNode 11 72 11 [2,1,0,7,4,0,8,5,9,6] [10] [] t133322 = true := by
  decide +kernel
def t133321 : CertTree := (.conflictDup 6 8 8 10)
theorem t133321_ok : checkTreeNode 11 72 11 [2,1,0,7,4,8,10,5,9,6] [] [] t133321 = true := by
  decide +kernel
def t133320 : CertTree := (.conflictDup 0 4 7 10)
theorem t133320_ok : checkTreeNode 11 72 11 [2,1,10,7,4,8,0,5,9,6] [] [] t133320 = true := by
  decide +kernel
def t133319 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133319_ok : checkTreeNode 11 72 11 [2,1,0,7,4,8,0,5,9,6] [10] [] t133319 = true := by
  decide +kernel
def t133318 : CertTree := (.conflictDup 4 7 7 10)
theorem t133318_ok : checkTreeNode 11 72 11 [2,1,0,7,4,8,9,5,10,6] [] [] t133318 = true := by
  decide +kernel
def t133317 : CertTree := (.conflictDup 1 5 5 8)
theorem t133317_ok : checkTreeNode 11 72 11 [2,1,10,7,4,8,9,5,0,6] [] [] t133317 = true := by
  decide +kernel
def t133316 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133316_ok : checkTreeNode 11 72 11 [2,1,0,7,4,8,9,5,0,6] [10] [] t133316 = true := by
  decide +kernel
def t133315 : CertTree := (.branch false t169852 [(3,t169853),(5,t169854),(6,t169855)])
theorem t133315_ok : checkTreeNode 11 72 11 [2,1,7,0,4,0,0,5,9,6] [] [] t133315 = true := by
  dsimp only [t133315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169852_ok,t169853_ok,t169854_ok,t169855_ok]
  decide +kernel
def t133314 : CertTree := (.branch false t169848 [(3,t169849),(5,t169850),(8,t169851)])
theorem t133314_ok : checkTreeNode 11 72 11 [2,1,7,0,4,0,9,5,0,6] [] [] t133314 = true := by
  dsimp only [t133314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169848_ok,t169849_ok,t169850_ok,t169851_ok]
  decide +kernel
def t133313 : CertTree := (.branch false t169844 [(3,t169845),(6,t169846),(8,t169847)])
theorem t133313_ok : checkTreeNode 11 72 11 [2,1,7,0,4,9,0,5,0,6] [] [] t133313 = true := by
  dsimp only [t133313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169844_ok,t169845_ok,t169846_ok,t169847_ok]
  decide +kernel
def t133312 : CertTree := (.conflictDup 3 5 6 8)
theorem t133312_ok : checkTreeNode 11 72 11 [2,1,0,10,4,8,9,5,6,7] [] [] t133312 = true := by
  decide +kernel
def t133311 : CertTree := (.conflictDup 0 3 8 10)
theorem t133311_ok : checkTreeNode 11 72 11 [2,1,10,0,4,8,9,5,6,7] [] [] t133311 = true := by
  decide +kernel
def t133310 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t133310_ok : checkTreeNode 11 72 11 [2,1,0,0,4,8,9,5,6,7] [10] [] t133310 = true := by
  decide +kernel
def t133309 : CertTree := (.conflictDup 4 6 6 8)
theorem t133309_ok : checkTreeNode 11 72 11 [2,1,0,8,4,10,9,5,6,7] [] [] t133309 = true := by
  decide +kernel
def t133308 : CertTree := (.conflictDup 0 3 8 10)
theorem t133308_ok : checkTreeNode 11 72 11 [2,1,10,8,4,0,9,5,6,7] [] [] t133308 = true := by
  decide +kernel
def t133307 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133307_ok : checkTreeNode 11 72 11 [2,1,0,8,4,0,9,5,6,7] [10] [] t133307 = true := by
  decide +kernel
def t133306 : CertTree := (.conflictDup 4 6 8 10)
theorem t133306_ok : checkTreeNode 11 72 11 [2,1,0,9,4,10,7,5,6,8] [] [] t133306 = true := by
  decide +kernel
def t133305 : CertTree := (.conflictDup 2 4 7 10)
theorem t133305_ok : checkTreeNode 11 72 11 [2,1,10,9,4,0,7,5,6,8] [] [] t133305 = true := by
  decide +kernel
def t133304 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133304_ok : checkTreeNode 11 72 11 [2,1,0,9,4,0,7,5,6,8] [10] [] t133304 = true := by
  decide +kernel
def t133303 : CertTree := (.conflictDup 5 7 8 10)
theorem t133303_ok : checkTreeNode 11 72 11 [2,1,0,8,4,10,6,5,9,7] [] [] t133303 = true := by
  decide +kernel
def t133302 : CertTree := (.conflictDup 0 4 7 10)
theorem t133302_ok : checkTreeNode 11 72 11 [2,1,10,8,4,0,6,5,9,7] [] [] t133302 = true := by
  decide +kernel
def t133301 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133301_ok : checkTreeNode 11 72 11 [2,1,0,8,4,0,6,5,9,7] [10] [] t133301 = true := by
  decide +kernel
def t133300 : CertTree := (.conflictDup 4 7 7 10)
theorem t133300_ok : checkTreeNode 11 72 11 [2,1,0,9,4,10,6,5,7,8] [] [] t133300 = true := by
  decide +kernel
def t133299 : CertTree := (.conflictDup 1 4 7 10)
theorem t133299_ok : checkTreeNode 11 72 11 [2,1,10,9,4,0,6,5,7,8] [] [] t133299 = true := by
  decide +kernel
def t133298 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133298_ok : checkTreeNode 11 72 11 [2,1,0,9,4,0,6,5,7,8] [10] [] t133298 = true := by
  decide +kernel
def t133297 : CertTree := (.branch false t169841 [(2,t169842),(6,t169843)])
theorem t133297_ok : checkTreeNode 11 72 11 [2,1,0,8,4,6,0,5,9,7] [] [] t133297 = true := by
  dsimp only [t133297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169841_ok,t169842_ok,t169843_ok]
  decide +kernel
def t133296 : CertTree := (.branch false t169838 [(2,t169839),(6,t169840)])
theorem t133296_ok : checkTreeNode 11 72 11 [2,1,0,9,4,6,0,5,7,8] [] [] t133296 = true := by
  dsimp only [t133296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169838_ok,t169839_ok,t169840_ok]
  decide +kernel
def t133295 : CertTree := (.branch false t169835 [(2,t169836),(5,t169837)])
theorem t133295_ok : checkTreeNode 11 72 11 [2,1,0,6,4,0,9,5,8,7] [] [] t133295 = true := by
  dsimp only [t133295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169835_ok,t169836_ok,t169837_ok]
  decide +kernel
def t133294 : CertTree := (.branch false t169832 [(2,t169833),(5,t169834)])
theorem t133294_ok : checkTreeNode 11 72 11 [2,1,0,6,4,0,8,5,9,7] [] [] t133294 = true := by
  dsimp only [t133294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169832_ok,t169833_ok,t169834_ok]
  decide +kernel
def t133293 : CertTree := (.branch false t169829 [(2,t169830),(6,t169831)])
theorem t133293_ok : checkTreeNode 11 72 11 [2,1,0,6,4,8,0,5,9,7] [] [] t133293 = true := by
  dsimp only [t133293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169829_ok,t169830_ok,t169831_ok]
  decide +kernel
def t133292 : CertTree := (.branch false t169826 [(2,t169827),(5,t169828)])
theorem t133292_ok : checkTreeNode 11 72 11 [2,1,0,6,4,0,9,5,7,8] [] [] t133292 = true := by
  dsimp only [t133292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169826_ok,t169827_ok,t169828_ok]
  decide +kernel
def t133291 : CertTree := (.branch false t169823 [(2,t169824),(6,t169825)])
theorem t133291_ok : checkTreeNode 11 72 11 [2,1,0,6,4,9,0,5,7,8] [] [] t133291 = true := by
  dsimp only [t133291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169823_ok,t169824_ok,t169825_ok]
  decide +kernel
def t93688 : CertTree := (.conflictDup 4 6 7 9)
theorem t93688_ok : checkTreeNode 11 72 10 [2,1,0,0,4,9,7,5,8,6] [] [] t93688 = true := by
  decide +kernel
def t93687 : CertTree := (.conflictDup 3 5 7 9)
theorem t93687_ok : checkTreeNode 11 72 10 [2,1,0,9,4,0,7,5,8,6] [] [] t93687 = true := by
  decide +kernel
def t93686 : CertTree := (.conflictDup 0 3 6 8)
theorem t93686_ok : checkTreeNode 11 72 10 [2,1,9,0,4,0,7,5,8,6] [] [] t93686 = true := by
  decide +kernel
def t93685 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93685_ok : checkTreeNode 11 72 10 [2,1,0,0,4,0,7,5,8,6] [9] [] t93685 = true := by
  decide +kernel
def t93684 : CertTree := (.branch false t133331 [(3,t133332),(5,t133333),(8,t133334)])
theorem t93684_ok : checkTreeNode 11 72 10 [2,1,8,0,4,0,7,5,0,6] [] [] t93684 = true := by
  dsimp only [t93684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133331_ok,t133332_ok,t133333_ok,t133334_ok]
  decide +kernel
def t93683 : CertTree := (.conflictDup 6 8 8 10)
theorem t93683_ok : checkTreeNode 11 72 10 [2,1,0,0,4,7,9,5,8,6] [] [] t93683 = true := by
  decide +kernel
def t93682 : CertTree := (.conflictDup 3 5 7 9)
theorem t93682_ok : checkTreeNode 11 72 10 [2,1,0,9,4,7,0,5,8,6] [] [] t93682 = true := by
  decide +kernel
def t93681 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t93681_ok : checkTreeNode 11 72 10 [2,1,9,0,4,7,0,5,8,6] [] [] t93681 = true := by
  decide +kernel
def t93680 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t93680_ok : checkTreeNode 11 72 10 [2,1,0,0,4,7,0,5,8,6] [9] [] t93680 = true := by
  decide +kernel
def t93679 : CertTree := (.conflictDup 5 7 8 10)
theorem t93679_ok : checkTreeNode 11 72 10 [2,1,0,0,4,7,8,5,9,6] [] [] t93679 = true := by
  decide +kernel
def t93678 : CertTree := (.conflictDup 3 5 6 8)
theorem t93678_ok : checkTreeNode 11 72 10 [2,1,0,9,4,7,8,5,0,6] [] [] t93678 = true := by
  decide +kernel
def t93677 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t93677_ok : checkTreeNode 11 72 10 [2,1,9,0,4,7,8,5,0,6] [] [] t93677 = true := by
  decide +kernel
def t93676 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t93676_ok : checkTreeNode 11 72 10 [2,1,0,0,4,7,8,5,0,6] [9] [] t93676 = true := by
  decide +kernel
def t93675 : CertTree := (.branch false t133328 [(2,t133329),(6,t133330)])
theorem t93675_ok : checkTreeNode 11 72 10 [2,1,0,8,4,7,0,5,9,6] [] [] t93675 = true := by
  dsimp only [t93675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133328_ok,t133329_ok,t133330_ok]
  decide +kernel
def t93674 : CertTree := (.branch false t133325 [(2,t133326),(8,t133327)])
theorem t93674_ok : checkTreeNode 11 72 10 [2,1,0,8,4,7,9,5,0,6] [] [] t93674 = true := by
  dsimp only [t93674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133325_ok,t133326_ok,t133327_ok]
  decide +kernel
def t93673 : CertTree := (.conflictDup 0 3 3 5)
theorem t93673_ok : checkTreeNode 11 72 10 [2,1,9,8,4,7,0,5,0,6] [] [] t93673 = true := by
  decide +kernel
def t93672 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93672_ok : checkTreeNode 11 72 10 [2,1,0,8,4,7,0,5,0,6] [9] [] t93672 = true := by
  decide +kernel
def t93671 : CertTree := (.conflictDup 6 8 8 10)
theorem t93671_ok : checkTreeNode 11 72 10 [2,1,0,7,4,0,9,5,8,6] [] [] t93671 = true := by
  decide +kernel
def t93670 : CertTree := (.conflictDup 4 6 7 9)
theorem t93670_ok : checkTreeNode 11 72 10 [2,1,0,7,4,9,0,5,8,6] [] [] t93670 = true := by
  decide +kernel
def t93669 : CertTree := (.conflictDup 0 4 7 10)
theorem t93669_ok : checkTreeNode 11 72 10 [2,1,9,7,4,0,0,5,8,6] [] [] t93669 = true := by
  decide +kernel
def t93668 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93668_ok : checkTreeNode 11 72 10 [2,1,0,7,4,0,0,5,8,6] [9] [] t93668 = true := by
  decide +kernel
def t93667 : CertTree := (.branch false t133322 [(2,t133323),(5,t133324)])
theorem t93667_ok : checkTreeNode 11 72 10 [2,1,0,7,4,0,8,5,9,6] [] [] t93667 = true := by
  dsimp only [t93667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133322_ok,t133323_ok,t133324_ok]
  decide +kernel
def t93666 : CertTree := (.conflictDup 4 6 6 8)
theorem t93666_ok : checkTreeNode 11 72 10 [2,1,0,7,4,9,8,5,0,6] [] [] t93666 = true := by
  decide +kernel
def t93665 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t93665_ok : checkTreeNode 11 72 10 [2,1,9,7,4,0,8,5,0,6] [] [] t93665 = true := by
  decide +kernel
def t93664 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t93664_ok : checkTreeNode 11 72 10 [2,1,0,7,4,0,8,5,0,6] [9] [] t93664 = true := by
  decide +kernel
def t93663 : CertTree := (.branch false t133319 [(2,t133320),(6,t133321)])
theorem t93663_ok : checkTreeNode 11 72 10 [2,1,0,7,4,8,0,5,9,6] [] [] t93663 = true := by
  dsimp only [t93663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133319_ok,t133320_ok,t133321_ok]
  decide +kernel
def t93662 : CertTree := (.branch false t133316 [(2,t133317),(8,t133318)])
theorem t93662_ok : checkTreeNode 11 72 10 [2,1,0,7,4,8,9,5,0,6] [] [] t93662 = true := by
  dsimp only [t93662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133316_ok,t133317_ok,t133318_ok]
  decide +kernel
def t93661 : CertTree := (.conflictDup 0 3 4 6)
theorem t93661_ok : checkTreeNode 11 72 10 [2,1,9,7,4,8,0,5,0,6] [] [] t93661 = true := by
  decide +kernel
def t93660 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93660_ok : checkTreeNode 11 72 10 [2,1,0,7,4,8,0,5,0,6] [9] [] t93660 = true := by
  decide +kernel
def t93659 : CertTree := (.advance 0 3 t133315)
theorem t93659_ok : checkTreeNode 11 72 10 [2,1,7,0,4,0,0,5,9,6] [] [] t93659 = true := by
  dsimp only [t93659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133315_ok]
  decide +kernel
def t93658 : CertTree := (.advance 0 3 t133314)
theorem t93658_ok : checkTreeNode 11 72 10 [2,1,7,0,4,0,9,5,0,6] [] [] t93658 = true := by
  dsimp only [t93658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133314_ok]
  decide +kernel
def t93657 : CertTree := (.advance 0 3 t133313)
theorem t93657_ok : checkTreeNode 11 72 10 [2,1,7,0,4,9,0,5,0,6] [] [] t93657 = true := by
  dsimp only [t93657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133313_ok]
  decide +kernel
def t93656 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t93656_ok : checkTreeNode 11 72 10 [2,1,7,9,4,0,0,5,0,6] [] [] t93656 = true := by
  decide +kernel
def t93655 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t93655_ok : checkTreeNode 11 72 10 [2,1,7,0,4,0,0,5,0,6] [9] [] t93655 = true := by
  decide +kernel
def t93654 : CertTree := (.branch false t133310 [(2,t133311),(3,t133312)])
theorem t93654_ok : checkTreeNode 11 72 10 [2,1,0,0,4,8,9,5,6,7] [] [] t93654 = true := by
  dsimp only [t93654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133310_ok,t133311_ok,t133312_ok]
  decide +kernel
def t93653 : CertTree := (.conflictDup 3 5 8 10)
theorem t93653_ok : checkTreeNode 11 72 10 [2,1,0,9,4,8,0,5,6,7] [] [] t93653 = true := by
  decide +kernel
def t93652 : CertTree := (.conflictDup 0 3 4 6)
theorem t93652_ok : checkTreeNode 11 72 10 [2,1,9,0,4,8,0,5,6,7] [] [] t93652 = true := by
  decide +kernel
def t93651 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t93651_ok : checkTreeNode 11 72 10 [2,1,0,0,4,8,0,5,6,7] [9] [] t93651 = true := by
  decide +kernel
def t93650 : CertTree := (.branch false t133307 [(2,t133308),(5,t133309)])
theorem t93650_ok : checkTreeNode 11 72 10 [2,1,0,8,4,0,9,5,6,7] [] [] t93650 = true := by
  dsimp only [t93650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133307_ok,t133308_ok,t133309_ok]
  decide +kernel
def t93649 : CertTree := (.conflictDup 4 6 8 10)
theorem t93649_ok : checkTreeNode 11 72 10 [2,1,0,8,4,9,0,5,6,7] [] [] t93649 = true := by
  decide +kernel
def t93648 : CertTree := (.conflictDup 1 4 7 10)
theorem t93648_ok : checkTreeNode 11 72 10 [2,1,9,8,4,0,0,5,6,7] [] [] t93648 = true := by
  decide +kernel
def t93647 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93647_ok : checkTreeNode 11 72 10 [2,1,0,8,4,0,0,5,6,7] [9] [] t93647 = true := by
  decide +kernel
def t93646 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t93646_ok : checkTreeNode 11 72 10 [2,1,0,0,4,9,7,5,6,8] [] [] t93646 = true := by
  decide +kernel
def t93645 : CertTree := (.branch false t133304 [(2,t133305),(5,t133306)])
theorem t93645_ok : checkTreeNode 11 72 10 [2,1,0,9,4,0,7,5,6,8] [] [] t93645 = true := by
  dsimp only [t93645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133304_ok,t133305_ok,t133306_ok]
  decide +kernel
def t93644 : CertTree := (.conflictDup 0 3 6 8)
theorem t93644_ok : checkTreeNode 11 72 10 [2,1,9,0,4,0,7,5,6,8] [] [] t93644 = true := by
  decide +kernel
def t93643 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93643_ok : checkTreeNode 11 72 10 [2,1,0,0,4,0,7,5,6,8] [9] [] t93643 = true := by
  decide +kernel
def t93642 : CertTree := (.conflictDup 5 7 8 10)
theorem t93642_ok : checkTreeNode 11 72 10 [2,1,0,0,4,9,6,5,8,7] [] [] t93642 = true := by
  decide +kernel
def t93641 : CertTree := (.conflictDup 3 5 7 9)
theorem t93641_ok : checkTreeNode 11 72 10 [2,1,0,9,4,0,6,5,8,7] [] [] t93641 = true := by
  decide +kernel
def t93640 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t93640_ok : checkTreeNode 11 72 10 [2,1,9,0,4,0,6,5,8,7] [] [] t93640 = true := by
  decide +kernel
def t93639 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93639_ok : checkTreeNode 11 72 10 [2,1,0,0,4,0,6,5,8,7] [9] [] t93639 = true := by
  decide +kernel
def t93638 : CertTree := (.branch false t133301 [(2,t133302),(5,t133303)])
theorem t93638_ok : checkTreeNode 11 72 10 [2,1,0,8,4,0,6,5,9,7] [] [] t93638 = true := by
  dsimp only [t93638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133301_ok,t133302_ok,t133303_ok]
  decide +kernel
def t93637 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c34518828c2)] [])
theorem t93637_ok : checkTreeNode 11 72 10 [2,1,0,8,4,9,6,5,0,7] [] [] t93637 = true := by
  decide +kernel
def t93636 : CertTree := (.conflictDup 0 3 3 5)
theorem t93636_ok : checkTreeNode 11 72 10 [2,1,9,8,4,0,6,5,0,7] [] [] t93636 = true := by
  decide +kernel
def t93635 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t93635_ok : checkTreeNode 11 72 10 [2,1,0,8,4,0,6,5,0,7] [9] [] t93635 = true := by
  decide +kernel
def t93634 : CertTree := (.conflictDup 5 7 8 10)
theorem t93634_ok : checkTreeNode 11 72 10 [2,1,0,0,4,9,6,5,7,8] [] [] t93634 = true := by
  decide +kernel
def t93633 : CertTree := (.branch false t133298 [(2,t133299),(5,t133300)])
theorem t93633_ok : checkTreeNode 11 72 10 [2,1,0,9,4,0,6,5,7,8] [] [] t93633 = true := by
  dsimp only [t93633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133298_ok,t133299_ok,t133300_ok]
  decide +kernel
def t93632 : CertTree := (.conflictDup 0 3 7 9)
theorem t93632_ok : checkTreeNode 11 72 10 [2,1,9,0,4,0,6,5,7,8] [] [] t93632 = true := by
  decide +kernel
def t93631 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93631_ok : checkTreeNode 11 72 10 [2,1,0,0,4,0,6,5,7,8] [9] [] t93631 = true := by
  decide +kernel
def t93630 : CertTree := (.conflictDup 5 7 8 10)
theorem t93630_ok : checkTreeNode 11 72 10 [2,1,0,0,4,6,9,5,8,7] [] [] t93630 = true := by
  decide +kernel
def t93629 : CertTree := (.conflictDup 3 5 7 9)
theorem t93629_ok : checkTreeNode 11 72 10 [2,1,0,9,4,6,0,5,8,7] [] [] t93629 = true := by
  decide +kernel
def t93628 : CertTree := (.conflictDup 1 3 4 6)
theorem t93628_ok : checkTreeNode 11 72 10 [2,1,9,0,4,6,0,5,8,7] [] [] t93628 = true := by
  decide +kernel
def t93627 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t93627_ok : checkTreeNode 11 72 10 [2,1,0,0,4,6,0,5,8,7] [9] [] t93627 = true := by
  decide +kernel
def t93626 : CertTree := (.advance 4 6 t133297)
theorem t93626_ok : checkTreeNode 11 72 10 [2,1,0,8,4,6,0,5,9,7] [] [] t93626 = true := by
  dsimp only [t93626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133297_ok]
  decide +kernel
def t93625 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c34518828c2)] [])
theorem t93625_ok : checkTreeNode 11 72 10 [2,1,0,8,4,6,9,5,0,7] [] [] t93625 = true := by
  decide +kernel
def t93624 : CertTree := (.conflictDup 1 3 4 6)
theorem t93624_ok : checkTreeNode 11 72 10 [2,1,9,8,4,6,0,5,0,7] [] [] t93624 = true := by
  decide +kernel
def t93623 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93623_ok : checkTreeNode 11 72 10 [2,1,0,8,4,6,0,5,0,7] [9] [] t93623 = true := by
  decide +kernel
def t93622 : CertTree := (.conflictDup 5 7 8 10)
theorem t93622_ok : checkTreeNode 11 72 10 [2,1,0,0,4,6,9,5,7,8] [] [] t93622 = true := by
  decide +kernel
def t93621 : CertTree := (.advance 4 6 t133296)
theorem t93621_ok : checkTreeNode 11 72 10 [2,1,0,9,4,6,0,5,7,8] [] [] t93621 = true := by
  dsimp only [t93621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133296_ok]
  decide +kernel
def t93620 : CertTree := (.conflictDup 0 3 7 9)
theorem t93620_ok : checkTreeNode 11 72 10 [2,1,9,0,4,6,0,5,7,8] [] [] t93620 = true := by
  decide +kernel
def t93619 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t93619_ok : checkTreeNode 11 72 10 [2,1,0,0,4,6,0,5,7,8] [9] [] t93619 = true := by
  decide +kernel
def t93618 : CertTree := (.advance 3 5 t133295)
theorem t93618_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,9,5,8,7] [] [] t93618 = true := by
  dsimp only [t93618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133295_ok]
  decide +kernel
def t93617 : CertTree := (.conflictDup 4 6 7 9)
theorem t93617_ok : checkTreeNode 11 72 10 [2,1,0,6,4,9,0,5,8,7] [] [] t93617 = true := by
  decide +kernel
def t93616 : CertTree := (.conflictDup 2 4 8 10)
theorem t93616_ok : checkTreeNode 11 72 10 [2,1,9,6,4,0,0,5,8,7] [] [] t93616 = true := by
  decide +kernel
def t93615 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93615_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,0,5,8,7] [9] [] t93615 = true := by
  decide +kernel
def t93614 : CertTree := (.advance 3 5 t133294)
theorem t93614_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,8,5,9,7] [] [] t93614 = true := by
  dsimp only [t93614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133294_ok]
  decide +kernel
def t93613 : CertTree := (.conflictDup 4 6 6 8)
theorem t93613_ok : checkTreeNode 11 72 10 [2,1,0,6,4,9,8,5,0,7] [] [] t93613 = true := by
  decide +kernel
def t93612 : CertTree := (.conflictDup 1 3 3 5)
theorem t93612_ok : checkTreeNode 11 72 10 [2,1,9,6,4,0,8,5,0,7] [] [] t93612 = true := by
  decide +kernel
def t93611 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t93611_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,8,5,0,7] [9] [] t93611 = true := by
  decide +kernel
def t93610 : CertTree := (.advance 3 5 t133293)
theorem t93610_ok : checkTreeNode 11 72 10 [2,1,0,6,4,8,0,5,9,7] [] [] t93610 = true := by
  dsimp only [t93610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133293_ok]
  decide +kernel
def t93609 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c34518828c2)] [])
theorem t93609_ok : checkTreeNode 11 72 10 [2,1,0,6,4,8,9,5,0,7] [] [] t93609 = true := by
  decide +kernel
def t93608 : CertTree := (.conflictDup 0 3 4 6)
theorem t93608_ok : checkTreeNode 11 72 10 [2,1,9,6,4,8,0,5,0,7] [] [] t93608 = true := by
  decide +kernel
def t93607 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93607_ok : checkTreeNode 11 72 10 [2,1,0,6,4,8,0,5,0,7] [9] [] t93607 = true := by
  decide +kernel
def t93606 : CertTree := (.advance 3 5 t133292)
theorem t93606_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,9,5,7,8] [] [] t93606 = true := by
  dsimp only [t93606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133292_ok]
  decide +kernel
def t93605 : CertTree := (.advance 3 5 t133291)
theorem t93605_ok : checkTreeNode 11 72 10 [2,1,0,6,4,9,0,5,7,8] [] [] t93605 = true := by
  dsimp only [t93605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133291_ok]
  decide +kernel
def t93604 : CertTree := (.conflictDup 2 4 8 10)
theorem t93604_ok : checkTreeNode 11 72 10 [2,1,9,6,4,0,0,5,7,8] [] [] t93604 = true := by
  decide +kernel
def t93603 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93603_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,0,5,7,8] [9] [] t93603 = true := by
  decide +kernel
def t56811 : CertTree := (.conflictDup 6 8 8 10)
theorem t56811_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,8,5,7,6] [] [] t56811 = true := by
  decide +kernel
def t56810 : CertTree := (.conflictDup 4 6 7 9)
theorem t56810_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,0,5,7,6] [] [] t56810 = true := by
  decide +kernel
def t56809 : CertTree := (.conflictDup 3 5 7 9)
theorem t56809_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,0,5,7,6] [] [] t56809 = true := by
  decide +kernel
def t56808 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t56808_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,0,5,7,6] [] [] t56808 = true := by
  decide +kernel
def t56807 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t56807_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,0,5,7,6] [8] [] t56807 = true := by
  decide +kernel
def t56806 : CertTree := (.branch false t93685 [(2,t93686),(3,t93687),(5,t93688)])
theorem t56806_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,7,5,8,6] [] [] t56806 = true := by
  dsimp only [t56806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93685_ok,t93686_ok,t93687_ok,t93688_ok]
  decide +kernel
def t56805 : CertTree := (.conflictDup 4 6 6 8)
theorem t56805_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,7,5,0,6] [] [] t56805 = true := by
  decide +kernel
def t56804 : CertTree := (.conflictDup 3 5 6 8)
theorem t56804_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,7,5,0,6] [] [] t56804 = true := by
  decide +kernel
def t56803 : CertTree := (.advance 1 3 t93684)
theorem t56803_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,7,5,0,6] [] [] t56803 = true := by
  dsimp only [t56803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93684_ok]
  decide +kernel
def t56802 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t56802_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,7,5,0,6] [8] [] t56802 = true := by
  decide +kernel
def t56801 : CertTree := (.branch false t93680 [(2,t93681),(3,t93682),(6,t93683)])
theorem t56801_ok : checkTreeNode 11 72 9 [2,1,0,0,4,7,0,5,8,6] [] [] t56801 = true := by
  dsimp only [t56801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93680_ok,t93681_ok,t93682_ok,t93683_ok]
  decide +kernel
def t56800 : CertTree := (.branch false t93676 [(2,t93677),(3,t93678),(8,t93679)])
theorem t56800_ok : checkTreeNode 11 72 9 [2,1,0,0,4,7,8,5,0,6] [] [] t56800 = true := by
  dsimp only [t56800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93676_ok,t93677_ok,t93678_ok,t93679_ok]
  decide +kernel
def t56799 : CertTree := (.branch false t93672 [(2,t93673),(6,t93674),(8,t93675)])
theorem t56799_ok : checkTreeNode 11 72 9 [2,1,0,8,4,7,0,5,0,6] [] [] t56799 = true := by
  dsimp only [t56799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93672_ok,t93673_ok,t93674_ok,t93675_ok]
  decide +kernel
def t56798 : CertTree := (.conflictDup 0 3 4 6)
theorem t56798_ok : checkTreeNode 11 72 9 [2,1,8,0,4,7,0,5,0,6] [] [] t56798 = true := by
  decide +kernel
def t56797 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t56797_ok : checkTreeNode 11 72 9 [2,1,0,0,4,7,0,5,0,6] [8] [] t56797 = true := by
  decide +kernel
def t56796 : CertTree := (.branch false t93668 [(2,t93669),(5,t93670),(6,t93671)])
theorem t56796_ok : checkTreeNode 11 72 9 [2,1,0,7,4,0,0,5,8,6] [] [] t56796 = true := by
  dsimp only [t56796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93668_ok,t93669_ok,t93670_ok,t93671_ok]
  decide +kernel
def t56795 : CertTree := (.branch false t93664 [(2,t93665),(5,t93666),(8,t93667)])
theorem t56795_ok : checkTreeNode 11 72 9 [2,1,0,7,4,0,8,5,0,6] [] [] t56795 = true := by
  dsimp only [t56795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93664_ok,t93665_ok,t93666_ok,t93667_ok]
  decide +kernel
def t56794 : CertTree := (.branch false t93660 [(2,t93661),(6,t93662),(8,t93663)])
theorem t56794_ok : checkTreeNode 11 72 9 [2,1,0,7,4,8,0,5,0,6] [] [] t56794 = true := by
  dsimp only [t56794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93660_ok,t93661_ok,t93662_ok,t93663_ok]
  decide +kernel
def t56793 : CertTree := (.conflictDup 0 3 3 5)
theorem t56793_ok : checkTreeNode 11 72 9 [2,1,8,7,4,0,0,5,0,6] [] [] t56793 = true := by
  decide +kernel
def t56792 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t56792_ok : checkTreeNode 11 72 9 [2,1,0,7,4,0,0,5,0,6] [8] [] t56792 = true := by
  decide +kernel
def t56791 : CertTree := (.branch false t93655 [(3,t93656),(5,t93657),(6,t93658),(8,t93659)])
theorem t56791_ok : checkTreeNode 11 72 9 [2,1,7,0,4,0,0,5,0,6] [] [] t56791 = true := by
  dsimp only [t56791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93655_ok,t93656_ok,t93657_ok,t93658_ok,t93659_ok]
  decide +kernel
def t56790 : CertTree := (.conflictDup 6 8 8 10)
theorem t56790_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,8,5,6,7] [] [] t56790 = true := by
  decide +kernel
def t56789 : CertTree := (.branch false t93651 [(2,t93652),(3,t93653),(6,t93654)])
theorem t56789_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,0,5,6,7] [] [] t56789 = true := by
  dsimp only [t56789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93651_ok,t93652_ok,t93653_ok,t93654_ok]
  decide +kernel
def t56788 : CertTree := (.branch false t93647 [(2,t93648),(5,t93649),(6,t93650)])
theorem t56788_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,0,5,6,7] [] [] t56788 = true := by
  dsimp only [t56788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93647_ok,t93648_ok,t93649_ok,t93650_ok]
  decide +kernel
def t56787 : CertTree := (.conflictDup 0 3 7 9)
theorem t56787_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,0,5,6,7] [] [] t56787 = true := by
  decide +kernel
def t56786 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t56786_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,0,5,6,7] [8] [] t56786 = true := by
  decide +kernel
def t56785 : CertTree := (.branch false t93643 [(2,t93644),(3,t93645),(5,t93646)])
theorem t56785_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,7,5,6,8] [] [] t56785 = true := by
  dsimp only [t56785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93643_ok,t93644_ok,t93645_ok,t93646_ok]
  decide +kernel
def t56784 : CertTree := (.conflictDup 4 6 6 8)
theorem t56784_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,7,5,6,0] [] [] t56784 = true := by
  decide +kernel
def t56783 : CertTree := (.conflictDup 3 5 6 8)
theorem t56783_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,7,5,6,0] [] [] t56783 = true := by
  decide +kernel
def t56782 : CertTree := (.conflictDup 0 3 7 9)
theorem t56782_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,7,5,6,0] [] [] t56782 = true := by
  decide +kernel
def t56781 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t56781_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,7,5,6,0] [8] [] t56781 = true := by
  decide +kernel
def t56780 : CertTree := (.branch false t93639 [(2,t93640),(3,t93641),(5,t93642)])
theorem t56780_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,6,5,8,7] [] [] t56780 = true := by
  dsimp only [t56780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93639_ok,t93640_ok,t93641_ok,t93642_ok]
  decide +kernel
def t56779 : CertTree := (.dual 10002 [(741,p 0x54a4a0524e252612928f2c518828c2),(370,p 0x15292812938d1c318818c2),(741,p 0xa92940b1c318818c2)] [])
theorem t56779_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,6,5,0,7] [] [] t56779 = true := by
  decide +kernel
def t56778 : CertTree := (.branch false t93635 [(2,t93636),(5,t93637),(8,t93638)])
theorem t56778_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,6,5,0,7] [] [] t56778 = true := by
  dsimp only [t56778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93635_ok,t93636_ok,t93637_ok,t93638_ok]
  decide +kernel
def t56777 : CertTree := (.conflictDup 0 3 6 8)
theorem t56777_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,6,5,0,7] [] [] t56777 = true := by
  decide +kernel
def t56776 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t56776_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,6,5,0,7] [8] [] t56776 = true := by
  decide +kernel
def t56775 : CertTree := (.branch false t93631 [(2,t93632),(3,t93633),(5,t93634)])
theorem t56775_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,6,5,7,8] [] [] t56775 = true := by
  dsimp only [t56775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93631_ok,t93632_ok,t93633_ok,t93634_ok]
  decide +kernel
def t56774 : CertTree := (.conflictDup 4 6 7 9)
theorem t56774_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,6,5,7,0] [] [] t56774 = true := by
  decide +kernel
def t56773 : CertTree := (.conflictDup 3 5 7 9)
theorem t56773_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,6,5,7,0] [] [] t56773 = true := by
  decide +kernel
def t56772 : CertTree := (.conflictDup 0 3 6 8)
theorem t56772_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,6,5,7,0] [] [] t56772 = true := by
  decide +kernel
def t56771 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t56771_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,6,5,7,0] [8] [] t56771 = true := by
  decide +kernel
def t56770 : CertTree := (.branch false t93627 [(2,t93628),(3,t93629),(6,t93630)])
theorem t56770_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,0,5,8,7] [] [] t56770 = true := by
  dsimp only [t56770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93627_ok,t93628_ok,t93629_ok,t93630_ok]
  decide +kernel
def t56769 : CertTree := (.dual 9998 [(444,p 0x54a4a0524e292612929134618830c2),(667,p 0x15292812938d1c318818c2),(889,p 0xa92940b1c318818c2)] [])
theorem t56769_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,8,5,0,7] [] [] t56769 = true := by
  decide +kernel
def t56768 : CertTree := (.branch false t93623 [(2,t93624),(6,t93625),(8,t93626)])
theorem t56768_ok : checkTreeNode 11 72 9 [2,1,0,8,4,6,0,5,0,7] [] [] t56768 = true := by
  dsimp only [t56768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93623_ok,t93624_ok,t93625_ok,t93626_ok]
  decide +kernel
def t56767 : CertTree := (.dual 9999 [(833,p 0x54a4a0990730839468c41862083102),(4167,p 0x94a439ce),(1667,p 0x4a52)] [])
theorem t56767_ok : checkTreeNode 11 72 9 [2,1,8,0,4,6,0,5,0,7] [] [] t56767 = true := by
  decide +kernel
def t56766 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t56766_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,0,5,0,7] [8] [] t56766 = true := by
  decide +kernel
def t56765 : CertTree := (.branch false t93619 [(2,t93620),(3,t93621),(6,t93622)])
theorem t56765_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,0,5,7,8] [] [] t56765 = true := by
  dsimp only [t56765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93619_ok,t93620_ok,t93621_ok,t93622_ok]
  decide +kernel
def t56764 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t56764_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,8,5,7,0] [] [] t56764 = true := by
  decide +kernel
def t56763 : CertTree := (.conflictDup 3 5 7 9)
theorem t56763_ok : checkTreeNode 11 72 9 [2,1,0,8,4,6,0,5,7,0] [] [] t56763 = true := by
  decide +kernel
def t56762 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839478c41852082902),(2,p 0xa94a48a520a90730739468a41842082102),(2,p 0x54a52452903c73982908),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t56762_ok : checkTreeNode 11 72 9 [2,1,8,0,4,6,0,5,7,0] [] [] t56762 = true := by
  decide +kernel
def t56761 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t56761_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,0,5,7,0] [8] [] t56761 = true := by
  decide +kernel
def t56760 : CertTree := (.branch false t93615 [(2,t93616),(5,t93617),(6,t93618)])
theorem t56760_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,0,5,8,7] [] [] t56760 = true := by
  dsimp only [t56760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93615_ok,t93616_ok,t93617_ok,t93618_ok]
  decide +kernel
def t56759 : CertTree := (.branch false t93611 [(2,t93612),(5,t93613),(8,t93614)])
theorem t56759_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,8,5,0,7] [] [] t56759 = true := by
  dsimp only [t56759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93611_ok,t93612_ok,t93613_ok,t93614_ok]
  decide +kernel
def t56758 : CertTree := (.branch false t93607 [(2,t93608),(6,t93609),(8,t93610)])
theorem t56758_ok : checkTreeNode 11 72 9 [2,1,0,6,4,8,0,5,0,7] [] [] t56758 = true := by
  dsimp only [t56758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93607_ok,t93608_ok,t93609_ok,t93610_ok]
  decide +kernel
def t56757 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t56757_ok : checkTreeNode 11 72 9 [2,1,8,6,4,0,0,5,0,7] [] [] t56757 = true := by
  decide +kernel
def t56756 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t56756_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,0,5,0,7] [8] [] t56756 = true := by
  decide +kernel
def t56755 : CertTree := (.branch false t93603 [(2,t93604),(5,t93605),(6,t93606)])
theorem t56755_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,0,5,7,8] [] [] t56755 = true := by
  dsimp only [t56755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93603_ok,t93604_ok,t93605_ok,t93606_ok]
  decide +kernel
def t56754 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t56754_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,8,5,7,0] [] [] t56754 = true := by
  decide +kernel
def t56753 : CertTree := (.conflictDup 4 6 7 9)
theorem t56753_ok : checkTreeNode 11 72 9 [2,1,0,6,4,8,0,5,7,0] [] [] t56753 = true := by
  decide +kernel
def t56752 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t56752_ok : checkTreeNode 11 72 9 [2,1,8,6,4,0,0,5,7,0] [] [] t56752 = true := by
  decide +kernel
def t56751 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t56751_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,0,5,7,0] [8] [] t56751 = true := by
  decide +kernel
def t29219 : CertTree := (.branch false t56807 [(2,t56808),(3,t56809),(5,t56810),(6,t56811)])
theorem t29219_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,0,5,7,6] [] [] t29219 = true := by
  dsimp only [t29219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56807_ok,t56808_ok,t56809_ok,t56810_ok,t56811_ok]
  decide +kernel
def t29218 : CertTree := (.branch false t56802 [(2,t56803),(3,t56804),(5,t56805),(8,t56806)])
theorem t29218_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,7,5,0,6] [] [] t29218 = true := by
  dsimp only [t29218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56802_ok,t56803_ok,t56804_ok,t56805_ok,t56806_ok]
  decide +kernel
def t29217 : CertTree := (.branch false t56797 [(2,t56798),(3,t56799),(6,t56800),(8,t56801)])
theorem t29217_ok : checkTreeNode 11 72 8 [2,1,0,0,4,7,0,5,0,6] [] [] t29217 = true := by
  dsimp only [t29217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56797_ok,t56798_ok,t56799_ok,t56800_ok,t56801_ok]
  decide +kernel
def t29216 : CertTree := (.branch false t56792 [(2,t56793),(5,t56794),(6,t56795),(8,t56796)])
theorem t29216_ok : checkTreeNode 11 72 8 [2,1,0,7,4,0,0,5,0,6] [] [] t29216 = true := by
  dsimp only [t29216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56792_ok,t56793_ok,t56794_ok,t56795_ok,t56796_ok]
  decide +kernel
def t29215 : CertTree := (.advance 1 3 t56791)
theorem t29215_ok : checkTreeNode 11 72 8 [2,1,7,0,4,0,0,5,0,6] [] [] t29215 = true := by
  dsimp only [t29215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56791_ok]
  decide +kernel
def t29214 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t29214_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,0,5,0,6] [7] [] t29214 = true := by
  decide +kernel
def t29213 : CertTree := (.branch false t56786 [(2,t56787),(3,t56788),(5,t56789),(6,t56790)])
theorem t29213_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,0,5,6,7] [] [] t29213 = true := by
  dsimp only [t29213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56786_ok,t56787_ok,t56788_ok,t56789_ok,t56790_ok]
  decide +kernel
def t29212 : CertTree := (.branch false t56781 [(2,t56782),(3,t56783),(5,t56784),(9,t56785)])
theorem t29212_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,7,5,6,0] [] [] t29212 = true := by
  dsimp only [t29212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56781_ok,t56782_ok,t56783_ok,t56784_ok,t56785_ok]
  decide +kernel
def t29211 : CertTree := (.conflictDup 4 6 7 9)
theorem t29211_ok : checkTreeNode 11 72 8 [2,1,0,0,4,7,0,5,6,0] [] [] t29211 = true := by
  decide +kernel
def t29210 : CertTree := (.conflictDup 3 5 7 9)
theorem t29210_ok : checkTreeNode 11 72 8 [2,1,0,7,4,0,0,5,6,0] [] [] t29210 = true := by
  decide +kernel
def t29209 : CertTree := (.dual 16 [(1,p 0x15294914a4134c831468a41852082902),(1,p 0xa94a48f3463142108),(5,p 0x2a52923c63182108),(1,p 0x52943c63182108)] [])
theorem t29209_ok : checkTreeNode 11 72 8 [2,1,7,0,4,0,0,5,6,0] [] [] t29209 = true := by
  decide +kernel
def t29208 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t29208_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,0,5,6,0] [7] [] t29208 = true := by
  decide +kernel
def t29207 : CertTree := (.branch false t56776 [(2,t56777),(3,t56778),(5,t56779),(8,t56780)])
theorem t29207_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,6,5,0,7] [] [] t29207 = true := by
  dsimp only [t29207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56776_ok,t56777_ok,t56778_ok,t56779_ok,t56780_ok]
  decide +kernel
def t29206 : CertTree := (.branch false t56771 [(2,t56772),(3,t56773),(5,t56774),(9,t56775)])
theorem t29206_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,6,5,7,0] [] [] t29206 = true := by
  dsimp only [t29206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56771_ok,t56772_ok,t56773_ok,t56774_ok,t56775_ok]
  decide +kernel
def t29205 : CertTree := (.conflictDup 4 6 6 8)
theorem t29205_ok : checkTreeNode 11 72 8 [2,1,0,0,4,7,6,5,0,0] [] [] t29205 = true := by
  decide +kernel
def t29204 : CertTree := (.conflictDup 3 5 6 8)
theorem t29204_ok : checkTreeNode 11 72 8 [2,1,0,7,4,0,6,5,0,0] [] [] t29204 = true := by
  decide +kernel
def t29203 : CertTree := (.dual 10000 [(1111,p 0x1554a4a0524e4c831468a41852082902),(1111,p 0x5494a4318c),(4445,p 0x5294)] [])
theorem t29203_ok : checkTreeNode 11 72 8 [2,1,7,0,4,0,6,5,0,0] [] [] t29203 = true := by
  decide +kernel
def t29202 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t29202_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,6,5,0,0] [7] [] t29202 = true := by
  decide +kernel
def t29201 : CertTree := (.branch false t56766 [(2,t56767),(3,t56768),(6,t56769),(8,t56770)])
theorem t29201_ok : checkTreeNode 11 72 8 [2,1,0,0,4,6,0,5,0,7] [] [] t29201 = true := by
  dsimp only [t29201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56766_ok,t56767_ok,t56768_ok,t56769_ok,t56770_ok]
  decide +kernel
def t29200 : CertTree := (.branch false t56761 [(2,t56762),(3,t56763),(6,t56764),(9,t56765)])
theorem t29200_ok : checkTreeNode 11 72 8 [2,1,0,0,4,6,0,5,7,0] [] [] t29200 = true := by
  dsimp only [t29200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56761_ok,t56762_ok,t56763_ok,t56764_ok,t56765_ok]
  decide +kernel
def t29199 : CertTree := (.dual 9998 [(571,p 0x1554a4a0524e292614928f34618830c2),(858,p 0x2aa94940d1c318818c2),(285,p 0x1529290e18c4),(286,p 0x2a4a52),(2857,p 0x5294)] [])
theorem t29199_ok : checkTreeNode 11 72 8 [2,1,0,0,4,6,7,5,0,0] [] [] t29199 = true := by
  decide +kernel
def t29198 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t29198_ok : checkTreeNode 11 72 8 [2,1,0,7,4,6,0,5,0,0] [] [] t29198 = true := by
  decide +kernel
def t29197 : CertTree := (.conflictDup 0 3 4 6)
theorem t29197_ok : checkTreeNode 11 72 8 [2,1,7,0,4,6,0,5,0,0] [] [] t29197 = true := by
  decide +kernel
def t29196 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t29196_ok : checkTreeNode 11 72 8 [2,1,0,0,4,6,0,5,0,0] [7] [] t29196 = true := by
  decide +kernel
def t29195 : CertTree := (.branch false t56756 [(2,t56757),(5,t56758),(6,t56759),(8,t56760)])
theorem t29195_ok : checkTreeNode 11 72 8 [2,1,0,6,4,0,0,5,0,7] [] [] t29195 = true := by
  dsimp only [t29195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56756_ok,t56757_ok,t56758_ok,t56759_ok,t56760_ok]
  decide +kernel
def t29194 : CertTree := (.branch false t56751 [(2,t56752),(5,t56753),(6,t56754),(9,t56755)])
theorem t29194_ok : checkTreeNode 11 72 8 [2,1,0,6,4,0,0,5,7,0] [] [] t29194 = true := by
  dsimp only [t29194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56751_ok,t56752_ok,t56753_ok,t56754_ok,t56755_ok]
  decide +kernel
def t29193 : CertTree := (.dual 16 [(1,p 0x1554a4a0524e4c831441882c518828c2),(1,p 0x1554a4a0524e44731431882c418820c2),(3,p 0x2a4a52)] [])
theorem t29193_ok : checkTreeNode 11 72 8 [2,1,0,6,4,0,7,5,0,0] [] [] t29193 = true := by
  decide +kernel
def t29192 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t29192_ok : checkTreeNode 11 72 8 [2,1,0,6,4,7,0,5,0,0] [] [] t29192 = true := by
  decide +kernel
def t29191 : CertTree := (.conflictDup 0 3 3 5)
theorem t29191_ok : checkTreeNode 11 72 8 [2,1,7,6,4,0,0,5,0,0] [] [] t29191 = true := by
  decide +kernel
def t29190 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t29190_ok : checkTreeNode 11 72 8 [2,1,0,6,4,0,0,5,0,0] [7] [] t29190 = true := by
  decide +kernel
def t12157 : CertTree := (.branch false t29214 [(2,t29215),(3,t29216),(5,t29217),(6,t29218),(8,t29219)])
theorem t12157_ok : checkTreeNode 11 72 7 [2,1,0,0,4,0,0,5,0,6] [] [] t12157 = true := by
  dsimp only [t12157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29214_ok,t29215_ok,t29216_ok,t29217_ok,t29218_ok,t29219_ok]
  decide +kernel
def t12156 : CertTree := (.branch false t29208 [(2,t29209),(3,t29210),(5,t29211),(6,t29212),(9,t29213)])
theorem t12156_ok : checkTreeNode 11 72 7 [2,1,0,0,4,0,0,5,6,0] [] [] t12156 = true := by
  dsimp only [t12156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29208_ok,t29209_ok,t29210_ok,t29211_ok,t29212_ok,t29213_ok]
  decide +kernel
def t12155 : CertTree := (.branch false t29202 [(2,t29203),(3,t29204),(5,t29205),(8,t29206),(9,t29207)])
theorem t12155_ok : checkTreeNode 11 72 7 [2,1,0,0,4,0,6,5,0,0] [] [] t12155 = true := by
  dsimp only [t12155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29202_ok,t29203_ok,t29204_ok,t29205_ok,t29206_ok,t29207_ok]
  decide +kernel
def t12154 : CertTree := (.branch false t29196 [(2,t29197),(3,t29198),(6,t29199),(8,t29200),(9,t29201)])
theorem t12154_ok : checkTreeNode 11 72 7 [2,1,0,0,4,6,0,5,0,0] [] [] t12154 = true := by
  dsimp only [t12154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29196_ok,t29197_ok,t29198_ok,t29199_ok,t29200_ok,t29201_ok]
  decide +kernel
def t12153 : CertTree := (.branch false t29190 [(2,t29191),(5,t29192),(6,t29193),(8,t29194),(9,t29195)])
theorem t12153_ok : checkTreeNode 11 72 7 [2,1,0,6,4,0,0,5,0,0] [] [] t12153 = true := by
  dsimp only [t12153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29190_ok,t29191_ok,t29192_ok,t29193_ok,t29194_ok,t29195_ok]
  decide +kernel
def t12152 : CertTree := (.dual 10003 [(870,p 0x2aa94941344731468a41852082902),(1304,p 0x2a99294113463142108),(869,p 0xaa64a503c63182108),(1305,p 0x1525291e318c),(3913,p 0x5294)] [])
theorem t12152_ok : checkTreeNode 11 72 7 [2,1,6,0,4,0,0,5,0,0] [] [] t12152 = true := by
  decide +kernel
def t12151 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f34518828c2),(2,p 0x55529282a88e628d2c418820c2),(2,p 0x55529281e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t12151_ok : checkTreeNode 11 72 7 [2,1,0,0,4,0,0,5,0,0] [6] [] t12151 = true := by
  decide +kernel
def t3815 : CertTree := (.branch false t12151 [(2,t12152),(3,t12153),(5,t12154),(6,t12155),(8,t12156),(9,t12157)])
theorem t3815_ok : checkTreeNode 11 72 6 [2,1,0,0,4,0,0,5,0,0] [] [] t3815 = true := by
  dsimp only [t3815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12151_ok,t12152_ok,t12153_ok,t12154_ok,t12155_ok,t12156_ok,t12157_ok]
  decide +kernel
end Pure11L72
