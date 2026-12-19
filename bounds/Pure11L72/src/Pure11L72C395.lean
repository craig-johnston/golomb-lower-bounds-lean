import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t183651 : CertTree := (.conflictDup 5 7 7 10)
theorem t183651_ok : checkTreeNode 11 72 13 [1,2,0,10,8,12,5,4,7,6] [] [] t183651 = true := by
  decide +kernel
def t183650 : CertTree := (.conflictDup 2 4 6 10)
theorem t183650_ok : checkTreeNode 11 72 13 [1,2,12,10,8,0,5,4,7,6] [] [] t183650 = true := by
  decide +kernel
def t183649 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183649_ok : checkTreeNode 11 72 13 [1,2,0,10,8,0,5,4,7,6] [12] [] t183649 = true := by
  decide +kernel
def t183648 : CertTree := (.conflictDup 5 7 7 10)
theorem t183648_ok : checkTreeNode 11 72 13 [1,2,0,8,10,12,5,4,7,6] [] [] t183648 = true := by
  decide +kernel
def t183647 : CertTree := (.conflictDup 1 4 6 10)
theorem t183647_ok : checkTreeNode 11 72 13 [1,2,12,8,10,0,5,4,7,6] [] [] t183647 = true := by
  decide +kernel
def t183646 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183646_ok : checkTreeNode 11 72 13 [1,2,0,8,10,0,5,4,7,6] [12] [] t183646 = true := by
  decide +kernel
def t151339 : CertTree := (.branch false t183649 [(2,t183650),(5,t183651)])
theorem t151339_ok : checkTreeNode 11 72 12 [1,2,0,10,8,0,5,4,7,6] [] [] t151339 = true := by
  dsimp only [t151339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183649_ok,t183650_ok,t183651_ok]
  decide +kernel
def t151338 : CertTree := (.branch false t183646 [(2,t183647),(5,t183648)])
theorem t151338_ok : checkTreeNode 11 72 12 [1,2,0,8,10,0,5,4,7,6] [] [] t151338 = true := by
  dsimp only [t151338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183646_ok,t183647_ok,t183648_ok]
  decide +kernel
def t151337 : CertTree := (.conflictDup 4 6 7 9)
theorem t151337_ok : checkTreeNode 11 72 12 [1,2,0,10,8,7,5,4,11,6] [] [] t151337 = true := by
  decide +kernel
def t151336 : CertTree := (.conflictDup 0 4 4 8)
theorem t151336_ok : checkTreeNode 11 72 12 [1,2,11,10,8,7,5,4,0,6] [] [] t151336 = true := by
  decide +kernel
def t151335 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t151335_ok : checkTreeNode 11 72 12 [1,2,0,10,8,7,5,4,0,6] [11] [] t151335 = true := by
  decide +kernel
def t151334 : CertTree := (.conflictDup 4 6 8 10)
theorem t151334_ok : checkTreeNode 11 72 12 [1,2,0,8,10,7,5,4,11,6] [] [] t151334 = true := by
  decide +kernel
def t151333 : CertTree := (.conflictDup 0 4 4 7)
theorem t151333_ok : checkTreeNode 11 72 12 [1,2,11,8,10,7,5,4,0,6] [] [] t151333 = true := by
  decide +kernel
def t151332 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t151332_ok : checkTreeNode 11 72 12 [1,2,0,8,10,7,5,4,0,6] [11] [] t151332 = true := by
  decide +kernel
def t151331 : CertTree := (.conflictDup 5 7 8 10)
theorem t151331_ok : checkTreeNode 11 72 12 [1,2,0,8,7,11,5,4,10,6] [] [] t151331 = true := by
  decide +kernel
def t151330 : CertTree := (.conflictDup 0 3 7 9)
theorem t151330_ok : checkTreeNode 11 72 12 [1,2,11,8,7,0,5,4,10,6] [] [] t151330 = true := by
  decide +kernel
def t151329 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151329_ok : checkTreeNode 11 72 12 [1,2,0,8,7,0,5,4,10,6] [11] [] t151329 = true := by
  decide +kernel
def t151328 : CertTree := (.conflictDup 3 5 7 10)
theorem t151328_ok : checkTreeNode 11 72 12 [1,2,0,7,11,10,5,4,8,6] [] [] t151328 = true := by
  decide +kernel
def t151327 : CertTree := (.conflictDup 0 3 8 10)
theorem t151327_ok : checkTreeNode 11 72 12 [1,2,11,7,0,10,5,4,8,6] [] [] t151327 = true := by
  decide +kernel
def t151326 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151326_ok : checkTreeNode 11 72 12 [1,2,0,7,0,10,5,4,8,6] [11] [] t151326 = true := by
  decide +kernel
def t151325 : CertTree := (.conflictDup 4 6 6 9)
theorem t151325_ok : checkTreeNode 11 72 12 [1,2,0,7,11,8,5,4,10,6] [] [] t151325 = true := by
  decide +kernel
def t151324 : CertTree := (.conflictDup 1 4 7 10)
theorem t151324_ok : checkTreeNode 11 72 12 [1,2,11,7,0,8,5,4,10,6] [] [] t151324 = true := by
  decide +kernel
def t151323 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151323_ok : checkTreeNode 11 72 12 [1,2,0,7,0,8,5,4,10,6] [11] [] t151323 = true := by
  decide +kernel
def t151322 : CertTree := (.conflictDup 5 7 8 10)
theorem t151322_ok : checkTreeNode 11 72 12 [1,2,0,7,8,11,5,4,10,6] [] [] t151322 = true := by
  decide +kernel
def t151321 : CertTree := (.conflictDup 1 4 7 10)
theorem t151321_ok : checkTreeNode 11 72 12 [1,2,11,7,8,0,5,4,10,6] [] [] t151321 = true := by
  decide +kernel
def t151320 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151320_ok : checkTreeNode 11 72 12 [1,2,0,7,8,0,5,4,10,6] [11] [] t151320 = true := by
  decide +kernel
def t151319 : CertTree := (.conflictDup 4 6 6 9)
theorem t151319_ok : checkTreeNode 11 72 12 [1,2,0,10,6,11,5,4,8,7] [] [] t151319 = true := by
  decide +kernel
def t151318 : CertTree := (.conflictDup 0 4 6 10)
theorem t151318_ok : checkTreeNode 11 72 12 [1,2,11,10,6,0,5,4,8,7] [] [] t151318 = true := by
  decide +kernel
def t151317 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151317_ok : checkTreeNode 11 72 12 [1,2,0,10,6,0,5,4,8,7] [11] [] t151317 = true := by
  decide +kernel
def t151316 : CertTree := (.conflictDup 3 5 5 7)
theorem t151316_ok : checkTreeNode 11 72 12 [1,2,0,6,10,11,5,4,8,7] [] [] t151316 = true := by
  decide +kernel
def t151315 : CertTree := (.conflictDup 1 4 7 10)
theorem t151315_ok : checkTreeNode 11 72 12 [1,2,11,6,10,0,5,4,8,7] [] [] t151315 = true := by
  decide +kernel
def t151314 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151314_ok : checkTreeNode 11 72 12 [1,2,0,6,10,0,5,4,8,7] [11] [] t151314 = true := by
  decide +kernel
def t112913 : CertTree := (.dual 10000 [(5000,p 0x58e18c4)] [])
theorem t112913_ok : checkTreeNode 11 72 11 [1,2,0,0,8,10,5,4,7,6] [] [] t112913 = true := by
  decide +kernel
def t112912 : CertTree := (.advance 7 9 t151339)
theorem t112912_ok : checkTreeNode 11 72 11 [1,2,0,10,8,0,5,4,7,6] [] [] t112912 = true := by
  dsimp only [t112912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151339_ok]
  decide +kernel
def t112911 : CertTree := (.conflictDup 0 3 8 10)
theorem t112911_ok : checkTreeNode 11 72 11 [1,2,10,0,8,0,5,4,7,6] [] [] t112911 = true := by
  decide +kernel
def t112910 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t112910_ok : checkTreeNode 11 72 11 [1,2,0,0,8,0,5,4,7,6] [10] [] t112910 = true := by
  decide +kernel
def t112909 : CertTree := (.dual 3 [(1,p 0x1a29481c318818c2)] [])
theorem t112909_ok : checkTreeNode 11 72 11 [1,2,0,8,0,10,5,4,7,6] [] [] t112909 = true := by
  decide +kernel
def t112908 : CertTree := (.advance 7 9 t151338)
theorem t112908_ok : checkTreeNode 11 72 11 [1,2,0,8,10,0,5,4,7,6] [] [] t112908 = true := by
  dsimp only [t112908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151338_ok]
  decide +kernel
def t112907 : CertTree := (.conflictDup 0 3 8 10)
theorem t112907_ok : checkTreeNode 11 72 11 [1,2,10,8,0,0,5,4,7,6] [] [] t112907 = true := by
  decide +kernel
def t112906 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t112906_ok : checkTreeNode 11 72 11 [1,2,0,8,0,0,5,4,7,6] [10] [] t112906 = true := by
  decide +kernel
def t112905 : CertTree := (.conflictDup 5 8 8 10)
theorem t112905_ok : checkTreeNode 11 72 11 [1,2,0,0,8,7,5,4,10,6] [] [] t112905 = true := by
  decide +kernel
def t112904 : CertTree := (.branch false t151335 [(2,t151336),(8,t151337)])
theorem t112904_ok : checkTreeNode 11 72 11 [1,2,0,10,8,7,5,4,0,6] [] [] t112904 = true := by
  dsimp only [t112904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151335_ok,t151336_ok,t151337_ok]
  decide +kernel
def t112903 : CertTree := (.conflictDup 1 3 5 7)
theorem t112903_ok : checkTreeNode 11 72 11 [1,2,10,0,8,7,5,4,0,6] [] [] t112903 = true := by
  decide +kernel
def t112902 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t112902_ok : checkTreeNode 11 72 11 [1,2,0,0,8,7,5,4,0,6] [10] [] t112902 = true := by
  decide +kernel
def t112901 : CertTree := (.conflictDup 5 8 8 10)
theorem t112901_ok : checkTreeNode 11 72 11 [1,2,0,8,0,7,5,4,10,6] [] [] t112901 = true := by
  decide +kernel
def t112900 : CertTree := (.branch false t151332 [(2,t151333),(8,t151334)])
theorem t112900_ok : checkTreeNode 11 72 11 [1,2,0,8,10,7,5,4,0,6] [] [] t112900 = true := by
  dsimp only [t112900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151332_ok,t151333_ok,t151334_ok]
  decide +kernel
def t112899 : CertTree := (.conflictDup 1 3 5 7)
theorem t112899_ok : checkTreeNode 11 72 11 [1,2,10,8,0,7,5,4,0,6] [] [] t112899 = true := by
  decide +kernel
def t112898 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t112898_ok : checkTreeNode 11 72 11 [1,2,0,8,0,7,5,4,0,6] [10] [] t112898 = true := by
  decide +kernel
def t112897 : CertTree := (.conflictDup 4 6 6 9)
theorem t112897_ok : checkTreeNode 11 72 11 [1,2,0,0,7,10,5,4,8,6] [] [] t112897 = true := by
  decide +kernel
def t112896 : CertTree := (.conflictDup 3 5 6 9)
theorem t112896_ok : checkTreeNode 11 72 11 [1,2,0,10,7,0,5,4,8,6] [] [] t112896 = true := by
  decide +kernel
def t112895 : CertTree := (.conflictDup 1 3 7 9)
theorem t112895_ok : checkTreeNode 11 72 11 [1,2,10,0,7,0,5,4,8,6] [] [] t112895 = true := by
  decide +kernel
def t112894 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t112894_ok : checkTreeNode 11 72 11 [1,2,0,0,7,0,5,4,8,6] [10] [] t112894 = true := by
  decide +kernel
def t112893 : CertTree := (.conflictDup 4 7 7 10)
theorem t112893_ok : checkTreeNode 11 72 11 [1,2,0,0,7,8,5,4,10,6] [] [] t112893 = true := by
  decide +kernel
def t112892 : CertTree := (.conflictDup 3 5 5 8)
theorem t112892_ok : checkTreeNode 11 72 11 [1,2,0,10,7,8,5,4,0,6] [] [] t112892 = true := by
  decide +kernel
def t112891 : CertTree := (.conflictDup 0 3 5 7)
theorem t112891_ok : checkTreeNode 11 72 11 [1,2,10,0,7,8,5,4,0,6] [] [] t112891 = true := by
  decide +kernel
def t112890 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t112890_ok : checkTreeNode 11 72 11 [1,2,0,0,7,8,5,4,0,6] [10] [] t112890 = true := by
  decide +kernel
def t112889 : CertTree := (.branch false t151329 [(2,t151330),(5,t151331)])
theorem t112889_ok : checkTreeNode 11 72 11 [1,2,0,8,7,0,5,4,10,6] [] [] t112889 = true := by
  dsimp only [t112889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151329_ok,t151330_ok,t151331_ok]
  decide +kernel
def t112888 : CertTree := (.conflictDup 3 5 5 7)
theorem t112888_ok : checkTreeNode 11 72 11 [1,2,0,8,7,10,5,4,0,6] [] [] t112888 = true := by
  decide +kernel
def t112887 : CertTree := (.dual 13 [(1,p 0x54a4a0524e4483143188),(1,p 0x2a5250292722418a)] [])
theorem t112887_ok : checkTreeNode 11 72 11 [1,2,10,8,7,0,5,4,0,6] [] [] t112887 = true := by
  decide +kernel
def t112886 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t112886_ok : checkTreeNode 11 72 11 [1,2,0,8,7,0,5,4,0,6] [10] [] t112886 = true := by
  decide +kernel
def t112885 : CertTree := (.branch false t151326 [(2,t151327),(4,t151328)])
theorem t112885_ok : checkTreeNode 11 72 11 [1,2,0,7,0,10,5,4,8,6] [] [] t112885 = true := by
  dsimp only [t112885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151326_ok,t151327_ok,t151328_ok]
  decide +kernel
def t112884 : CertTree := (.conflictDup 3 5 6 9)
theorem t112884_ok : checkTreeNode 11 72 11 [1,2,0,7,10,0,5,4,8,6] [] [] t112884 = true := by
  decide +kernel
def t112883 : CertTree := (.conflictDup 1 3 7 9)
theorem t112883_ok : checkTreeNode 11 72 11 [1,2,10,7,0,0,5,4,8,6] [] [] t112883 = true := by
  decide +kernel
def t112882 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t112882_ok : checkTreeNode 11 72 11 [1,2,0,7,0,0,5,4,8,6] [10] [] t112882 = true := by
  decide +kernel
def t112881 : CertTree := (.branch false t151323 [(2,t151324),(4,t151325)])
theorem t112881_ok : checkTreeNode 11 72 11 [1,2,0,7,0,8,5,4,10,6] [] [] t112881 = true := by
  dsimp only [t112881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151323_ok,t151324_ok,t151325_ok]
  decide +kernel
def t112880 : CertTree := (.conflictDup 3 5 5 8)
theorem t112880_ok : checkTreeNode 11 72 11 [1,2,0,7,10,8,5,4,0,6] [] [] t112880 = true := by
  decide +kernel
def t112879 : CertTree := (.conflictDup 2 4 5 8)
theorem t112879_ok : checkTreeNode 11 72 11 [1,2,10,7,0,8,5,4,0,6] [] [] t112879 = true := by
  decide +kernel
def t112878 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t112878_ok : checkTreeNode 11 72 11 [1,2,0,7,0,8,5,4,0,6] [10] [] t112878 = true := by
  decide +kernel
def t112877 : CertTree := (.branch false t151320 [(2,t151321),(5,t151322)])
theorem t112877_ok : checkTreeNode 11 72 11 [1,2,0,7,8,0,5,4,10,6] [] [] t112877 = true := by
  dsimp only [t112877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151320_ok,t151321_ok,t151322_ok]
  decide +kernel
def t112876 : CertTree := (.conflictDup 3 5 5 7)
theorem t112876_ok : checkTreeNode 11 72 11 [1,2,0,7,8,10,5,4,0,6] [] [] t112876 = true := by
  decide +kernel
def t112875 : CertTree := (.dual 13 [(1,p 0x54a4a0524e4483143188),(1,p 0x2a5250292722418a)] [])
theorem t112875_ok : checkTreeNode 11 72 11 [1,2,10,7,8,0,5,4,0,6] [] [] t112875 = true := by
  decide +kernel
def t112874 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t112874_ok : checkTreeNode 11 72 11 [1,2,0,7,8,0,5,4,0,6] [10] [] t112874 = true := by
  decide +kernel
def t112873 : CertTree := (.conflictDup 5 7 8 10)
theorem t112873_ok : checkTreeNode 11 72 11 [1,2,0,0,6,10,5,4,8,7] [] [] t112873 = true := by
  decide +kernel
def t112872 : CertTree := (.branch false t151317 [(2,t151318),(5,t151319)])
theorem t112872_ok : checkTreeNode 11 72 11 [1,2,0,10,6,0,5,4,8,7] [] [] t112872 = true := by
  dsimp only [t112872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151317_ok,t151318_ok,t151319_ok]
  decide +kernel
def t112871 : CertTree := (.conflictDup 1 3 7 9)
theorem t112871_ok : checkTreeNode 11 72 11 [1,2,10,0,6,0,5,4,8,7] [] [] t112871 = true := by
  decide +kernel
def t112870 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t112870_ok : checkTreeNode 11 72 11 [1,2,0,0,6,0,5,4,8,7] [10] [] t112870 = true := by
  decide +kernel
def t112869 : CertTree := (.conflictDup 5 8 8 10)
theorem t112869_ok : checkTreeNode 11 72 11 [1,2,0,0,6,8,5,4,10,7] [] [] t112869 = true := by
  decide +kernel
def t112868 : CertTree := (.dual 9999 [(667,p 0xa94940a49c524c2c518828c2),(666,p 0xa94940a49c4a4c24418820c2)] [])
theorem t112868_ok : checkTreeNode 11 72 11 [1,2,0,10,6,8,5,4,0,7] [] [] t112868 = true := by
  decide +kernel
def t112867 : CertTree := (.conflictDup 0 3 5 7)
theorem t112867_ok : checkTreeNode 11 72 11 [1,2,10,0,6,8,5,4,0,7] [] [] t112867 = true := by
  decide +kernel
def t112866 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t112866_ok : checkTreeNode 11 72 11 [1,2,0,0,6,8,5,4,0,7] [10] [] t112866 = true := by
  decide +kernel
def t112865 : CertTree := (.conflictDup 3 5 7 9)
theorem t112865_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,5,4,10,7] [] [] t112865 = true := by
  decide +kernel
def t112864 : CertTree := (.dual 9999 [(667,p 0xa94940a49c524c2c518828c2),(666,p 0xa94940a49c4a4c24418820c2)] [])
theorem t112864_ok : checkTreeNode 11 72 11 [1,2,0,8,6,10,5,4,0,7] [] [] t112864 = true := by
  decide +kernel
def t112863 : CertTree := (.dual 13 [(1,p 0x54a4a0524e4483143188),(1,p 0x2a5250292722418a)] [])
theorem t112863_ok : checkTreeNode 11 72 11 [1,2,10,8,6,0,5,4,0,7] [] [] t112863 = true := by
  decide +kernel
def t112862 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t112862_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,5,4,0,7] [10] [] t112862 = true := by
  decide +kernel
def t112861 : CertTree := (.conflictDup 5 7 8 10)
theorem t112861_ok : checkTreeNode 11 72 11 [1,2,0,0,6,10,5,4,7,8] [] [] t112861 = true := by
  decide +kernel
def t112860 : CertTree := (.conflictDup 3 5 6 9)
theorem t112860_ok : checkTreeNode 11 72 11 [1,2,0,10,6,0,5,4,7,8] [] [] t112860 = true := by
  decide +kernel
def t112859 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t112859_ok : checkTreeNode 11 72 11 [1,2,10,0,6,0,5,4,7,8] [] [] t112859 = true := by
  decide +kernel
def t112858 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t112858_ok : checkTreeNode 11 72 11 [1,2,0,0,6,0,5,4,7,8] [10] [] t112858 = true := by
  decide +kernel
def t112857 : CertTree := (.conflictDup 5 7 8 10)
theorem t112857_ok : checkTreeNode 11 72 11 [1,2,0,6,0,10,5,4,8,7] [] [] t112857 = true := by
  decide +kernel
def t112856 : CertTree := (.branch false t151314 [(2,t151315),(5,t151316)])
theorem t112856_ok : checkTreeNode 11 72 11 [1,2,0,6,10,0,5,4,8,7] [] [] t112856 = true := by
  dsimp only [t112856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151314_ok,t151315_ok,t151316_ok]
  decide +kernel
def t112855 : CertTree := (.conflictDup 0 4 7 10)
theorem t112855_ok : checkTreeNode 11 72 11 [1,2,10,6,0,0,5,4,8,7] [] [] t112855 = true := by
  decide +kernel
def t112854 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t112854_ok : checkTreeNode 11 72 11 [1,2,0,6,0,0,5,4,8,7] [10] [] t112854 = true := by
  decide +kernel
def t112853 : CertTree := (.conflictDup 5 8 8 10)
theorem t112853_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,5,4,10,7] [] [] t112853 = true := by
  decide +kernel
def t112852 : CertTree := (.dual 9999 [(667,p 0xa94940a49c524c2c518828c2),(666,p 0xa94940a49c4a4c24418820c2)] [])
theorem t112852_ok : checkTreeNode 11 72 11 [1,2,0,6,10,8,5,4,0,7] [] [] t112852 = true := by
  decide +kernel
def t112851 : CertTree := (.conflictDup 0 3 5 7)
theorem t112851_ok : checkTreeNode 11 72 11 [1,2,10,6,0,8,5,4,0,7] [] [] t112851 = true := by
  decide +kernel
def t112850 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t112850_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,5,4,0,7] [10] [] t112850 = true := by
  decide +kernel
def t112849 : CertTree := (.conflictDup 3 5 7 9)
theorem t112849_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,5,4,10,7] [] [] t112849 = true := by
  decide +kernel
def t112848 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t112848_ok : checkTreeNode 11 72 11 [1,2,0,6,8,10,5,4,0,7] [] [] t112848 = true := by
  decide +kernel
def t112847 : CertTree := (.dual 10001 [(270,p 0xa94940a49c88e62873103186),(1081,p 0x54a4a0524e4473143188),(271,p 0x52523c73143188)] [])
theorem t112847_ok : checkTreeNode 11 72 11 [1,2,10,6,8,0,5,4,0,7] [] [] t112847 = true := by
  decide +kernel
def t112846 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t112846_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,5,4,0,7] [10] [] t112846 = true := by
  decide +kernel
def t112845 : CertTree := (.conflictDup 5 7 8 10)
theorem t112845_ok : checkTreeNode 11 72 11 [1,2,0,6,0,10,5,4,7,8] [] [] t112845 = true := by
  decide +kernel
def t112844 : CertTree := (.conflictDup 3 5 6 9)
theorem t112844_ok : checkTreeNode 11 72 11 [1,2,0,6,10,0,5,4,7,8] [] [] t112844 = true := by
  decide +kernel
def t112843 : CertTree := (.conflictDup 0 4 7 10)
theorem t112843_ok : checkTreeNode 11 72 11 [1,2,10,6,0,0,5,4,7,8] [] [] t112843 = true := by
  decide +kernel
def t112842 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t112842_ok : checkTreeNode 11 72 11 [1,2,0,6,0,0,5,4,7,8] [10] [] t112842 = true := by
  decide +kernel
def t73830 : CertTree := (.branch false t112910 [(2,t112911),(3,t112912),(5,t112913)])
theorem t73830_ok : checkTreeNode 11 72 10 [1,2,0,0,8,0,5,4,7,6] [] [] t73830 = true := by
  dsimp only [t73830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112910_ok,t112911_ok,t112912_ok,t112913_ok]
  decide +kernel
def t73829 : CertTree := (.branch false t112906 [(2,t112907),(4,t112908),(5,t112909)])
theorem t73829_ok : checkTreeNode 11 72 10 [1,2,0,8,0,0,5,4,7,6] [] [] t73829 = true := by
  dsimp only [t73829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112906_ok,t112907_ok,t112908_ok,t112909_ok]
  decide +kernel
def t73828 : CertTree := (.branch false t112902 [(2,t112903),(3,t112904),(8,t112905)])
theorem t73828_ok : checkTreeNode 11 72 10 [1,2,0,0,8,7,5,4,0,6] [] [] t73828 = true := by
  dsimp only [t73828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112902_ok,t112903_ok,t112904_ok,t112905_ok]
  decide +kernel
def t73827 : CertTree := (.branch false t112898 [(2,t112899),(4,t112900),(8,t112901)])
theorem t73827_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,5,4,0,6] [] [] t73827 = true := by
  dsimp only [t73827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112898_ok,t112899_ok,t112900_ok,t112901_ok]
  decide +kernel
def t73826 : CertTree := (.branch false t112894 [(2,t112895),(3,t112896),(5,t112897)])
theorem t73826_ok : checkTreeNode 11 72 10 [1,2,0,0,7,0,5,4,8,6] [] [] t73826 = true := by
  dsimp only [t73826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112894_ok,t112895_ok,t112896_ok,t112897_ok]
  decide +kernel
def t73825 : CertTree := (.branch false t112890 [(2,t112891),(3,t112892),(8,t112893)])
theorem t73825_ok : checkTreeNode 11 72 10 [1,2,0,0,7,8,5,4,0,6] [] [] t73825 = true := by
  dsimp only [t73825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112890_ok,t112891_ok,t112892_ok,t112893_ok]
  decide +kernel
def t73824 : CertTree := (.branch false t112886 [(2,t112887),(5,t112888),(8,t112889)])
theorem t73824_ok : checkTreeNode 11 72 10 [1,2,0,8,7,0,5,4,0,6] [] [] t73824 = true := by
  dsimp only [t73824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112886_ok,t112887_ok,t112888_ok,t112889_ok]
  decide +kernel
def t73823 : CertTree := (.branch false t112882 [(2,t112883),(4,t112884),(5,t112885)])
theorem t73823_ok : checkTreeNode 11 72 10 [1,2,0,7,0,0,5,4,8,6] [] [] t73823 = true := by
  dsimp only [t73823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112882_ok,t112883_ok,t112884_ok,t112885_ok]
  decide +kernel
def t73822 : CertTree := (.branch false t112878 [(2,t112879),(4,t112880),(8,t112881)])
theorem t73822_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,5,4,0,6] [] [] t73822 = true := by
  dsimp only [t73822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112878_ok,t112879_ok,t112880_ok,t112881_ok]
  decide +kernel
def t73821 : CertTree := (.branch false t112874 [(2,t112875),(5,t112876),(8,t112877)])
theorem t73821_ok : checkTreeNode 11 72 10 [1,2,0,7,8,0,5,4,0,6] [] [] t73821 = true := by
  dsimp only [t73821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112874_ok,t112875_ok,t112876_ok,t112877_ok]
  decide +kernel
def t73820 : CertTree := (.branch false t112870 [(2,t112871),(3,t112872),(5,t112873)])
theorem t73820_ok : checkTreeNode 11 72 10 [1,2,0,0,6,0,5,4,8,7] [] [] t73820 = true := by
  dsimp only [t73820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112870_ok,t112871_ok,t112872_ok,t112873_ok]
  decide +kernel
def t73819 : CertTree := (.branch false t112866 [(2,t112867),(3,t112868),(8,t112869)])
theorem t73819_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,5,4,0,7] [] [] t73819 = true := by
  dsimp only [t73819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112866_ok,t112867_ok,t112868_ok,t112869_ok]
  decide +kernel
def t73818 : CertTree := (.branch false t112862 [(2,t112863),(5,t112864),(8,t112865)])
theorem t73818_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,5,4,0,7] [] [] t73818 = true := by
  dsimp only [t73818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112862_ok,t112863_ok,t112864_ok,t112865_ok]
  decide +kernel
def t73817 : CertTree := (.branch false t112858 [(2,t112859),(3,t112860),(5,t112861)])
theorem t73817_ok : checkTreeNode 11 72 10 [1,2,0,0,6,0,5,4,7,8] [] [] t73817 = true := by
  dsimp only [t73817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112858_ok,t112859_ok,t112860_ok,t112861_ok]
  decide +kernel
def t73816 : CertTree := (.branch false t112854 [(2,t112855),(4,t112856),(5,t112857)])
theorem t73816_ok : checkTreeNode 11 72 10 [1,2,0,6,0,0,5,4,8,7] [] [] t73816 = true := by
  dsimp only [t73816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112854_ok,t112855_ok,t112856_ok,t112857_ok]
  decide +kernel
def t73815 : CertTree := (.branch false t112850 [(2,t112851),(4,t112852),(8,t112853)])
theorem t73815_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,5,4,0,7] [] [] t73815 = true := by
  dsimp only [t73815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112850_ok,t112851_ok,t112852_ok,t112853_ok]
  decide +kernel
def t73814 : CertTree := (.branch false t112846 [(2,t112847),(5,t112848),(8,t112849)])
theorem t73814_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,5,4,0,7] [] [] t73814 = true := by
  dsimp only [t73814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112846_ok,t112847_ok,t112848_ok,t112849_ok]
  decide +kernel
def t73813 : CertTree := (.branch false t112842 [(2,t112843),(4,t112844),(5,t112845)])
theorem t73813_ok : checkTreeNode 11 72 10 [1,2,0,6,0,0,5,4,7,8] [] [] t73813 = true := by
  dsimp only [t73813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112842_ok,t112843_ok,t112844_ok,t112845_ok]
  decide +kernel
def t41311 : CertTree := (.conflictDup 5 7 8 10)
theorem t41311_ok : checkTreeNode 11 72 9 [1,2,0,0,0,8,5,4,7,6] [] [] t41311 = true := by
  decide +kernel
def t41310 : CertTree := (.advance 6 8 t73830)
theorem t41310_ok : checkTreeNode 11 72 9 [1,2,0,0,8,0,5,4,7,6] [] [] t41310 = true := by
  dsimp only [t41310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73830_ok]
  decide +kernel
def t41309 : CertTree := (.advance 6 8 t73829)
theorem t41309_ok : checkTreeNode 11 72 9 [1,2,0,8,0,0,5,4,7,6] [] [] t41309 = true := by
  dsimp only [t41309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73829_ok]
  decide +kernel
def t41308 : CertTree := (.conflictDup 0 3 7 9)
theorem t41308_ok : checkTreeNode 11 72 9 [1,2,8,0,0,0,5,4,7,6] [] [] t41308 = true := by
  decide +kernel
def t41307 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t41307_ok : checkTreeNode 11 72 9 [1,2,0,0,0,0,5,4,7,6] [8] [] t41307 = true := by
  decide +kernel
def t41306 : CertTree := (.conflictDup 5 7 7 9)
theorem t41306_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,5,4,8,6] [] [] t41306 = true := by
  decide +kernel
def t41305 : CertTree := (.advance 6 8 t73828)
theorem t41305_ok : checkTreeNode 11 72 9 [1,2,0,0,8,7,5,4,0,6] [] [] t41305 = true := by
  dsimp only [t41305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73828_ok]
  decide +kernel
def t41304 : CertTree := (.advance 6 8 t73827)
theorem t41304_ok : checkTreeNode 11 72 9 [1,2,0,8,0,7,5,4,0,6] [] [] t41304 = true := by
  dsimp only [t41304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73827_ok]
  decide +kernel
def t41303 : CertTree := (.dual 1 [(1,p 0x2529162108)] [])
theorem t41303_ok : checkTreeNode 11 72 9 [1,2,8,0,0,7,5,4,0,6] [] [] t41303 = true := by
  decide +kernel
def t41302 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t41302_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,5,4,0,6] [8] [] t41302 = true := by
  decide +kernel
def t41301 : CertTree := (.advance 6 8 t73826)
theorem t41301_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,5,4,8,6] [] [] t41301 = true := by
  dsimp only [t41301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73826_ok]
  decide +kernel
def t41300 : CertTree := (.advance 6 8 t73825)
theorem t41300_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,5,4,0,6] [] [] t41300 = true := by
  dsimp only [t41300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73825_ok]
  decide +kernel
def t41299 : CertTree := (.advance 6 8 t73824)
theorem t41299_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,5,4,0,6] [] [] t41299 = true := by
  dsimp only [t41299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73824_ok]
  decide +kernel
def t41298 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t41298_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,5,4,0,6] [] [] t41298 = true := by
  decide +kernel
def t41297 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t41297_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,5,4,0,6] [8] [] t41297 = true := by
  decide +kernel
def t41296 : CertTree := (.advance 6 8 t73823)
theorem t41296_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,5,4,8,6] [] [] t41296 = true := by
  dsimp only [t41296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73823_ok]
  decide +kernel
def t41295 : CertTree := (.advance 6 8 t73822)
theorem t41295_ok : checkTreeNode 11 72 9 [1,2,0,7,0,8,5,4,0,6] [] [] t41295 = true := by
  dsimp only [t41295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73822_ok]
  decide +kernel
def t41294 : CertTree := (.advance 6 8 t73821)
theorem t41294_ok : checkTreeNode 11 72 9 [1,2,0,7,8,0,5,4,0,6] [] [] t41294 = true := by
  dsimp only [t41294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73821_ok]
  decide +kernel
def t41293 : CertTree := (.dual 4 [(1,p 0xa92940949c8962948),(1,p 0x1a294a)] [])
theorem t41293_ok : checkTreeNode 11 72 9 [1,2,8,7,0,0,5,4,0,6] [] [] t41293 = true := by
  decide +kernel
def t41292 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t41292_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,5,4,0,6] [8] [] t41292 = true := by
  decide +kernel
def t41291 : CertTree := (.advance 6 8 t73820)
theorem t41291_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,5,4,8,7] [] [] t41291 = true := by
  dsimp only [t41291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73820_ok]
  decide +kernel
def t41290 : CertTree := (.advance 6 8 t73819)
theorem t41290_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,5,4,0,7] [] [] t41290 = true := by
  dsimp only [t41290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73819_ok]
  decide +kernel
def t41289 : CertTree := (.advance 6 8 t73818)
theorem t41289_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,5,4,0,7] [] [] t41289 = true := by
  dsimp only [t41289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73818_ok]
  decide +kernel
def t41288 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t41288_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,5,4,0,7] [] [] t41288 = true := by
  decide +kernel
def t41287 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t41287_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,5,4,0,7] [8] [] t41287 = true := by
  decide +kernel
def t41286 : CertTree := (.advance 6 8 t73817)
theorem t41286_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,5,4,7,8] [] [] t41286 = true := by
  dsimp only [t41286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73817_ok]
  decide +kernel
def t41285 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t41285_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,5,4,7,0] [] [] t41285 = true := by
  decide +kernel
def t41284 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t41284_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,5,4,7,0] [] [] t41284 = true := by
  decide +kernel
def t41283 : CertTree := (.conflictDup 0 3 7 9)
theorem t41283_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,5,4,7,0] [] [] t41283 = true := by
  decide +kernel
def t41282 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t41282_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,5,4,7,0] [8] [] t41282 = true := by
  decide +kernel
def t41281 : CertTree := (.advance 6 8 t73816)
theorem t41281_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,5,4,8,7] [] [] t41281 = true := by
  dsimp only [t41281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73816_ok]
  decide +kernel
def t41280 : CertTree := (.advance 6 8 t73815)
theorem t41280_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,5,4,0,7] [] [] t41280 = true := by
  dsimp only [t41280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73815_ok]
  decide +kernel
def t41279 : CertTree := (.advance 6 8 t73814)
theorem t41279_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,5,4,0,7] [] [] t41279 = true := by
  dsimp only [t41279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73814_ok]
  decide +kernel
def t41278 : CertTree := (.dual 4 [(1,p 0xa92940949c8962948),(1,p 0x1a294a)] [])
theorem t41278_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,5,4,0,7] [] [] t41278 = true := by
  decide +kernel
def t41277 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t41277_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,5,4,0,7] [8] [] t41277 = true := by
  decide +kernel
def t41276 : CertTree := (.advance 6 8 t73813)
theorem t41276_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,5,4,7,8] [] [] t41276 = true := by
  dsimp only [t41276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73813_ok]
  decide +kernel
def t41275 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t41275_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,5,4,7,0] [] [] t41275 = true := by
  decide +kernel
def t41274 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t41274_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,5,4,7,0] [] [] t41274 = true := by
  decide +kernel
def t41273 : CertTree := (.conflictDup 0 3 7 9)
theorem t41273_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,5,4,7,0] [] [] t41273 = true := by
  decide +kernel
def t41272 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t41272_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,5,4,7,0] [8] [] t41272 = true := by
  decide +kernel
def t19805 : CertTree := (.branch false t41307 [(2,t41308),(3,t41309),(4,t41310),(5,t41311)])
theorem t19805_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,5,4,7,6] [] [] t19805 = true := by
  dsimp only [t19805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41307_ok,t41308_ok,t41309_ok,t41310_ok,t41311_ok]
  decide +kernel
def t19804 : CertTree := (.branch false t41302 [(2,t41303),(3,t41304),(4,t41305),(8,t41306)])
theorem t19804_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,5,4,0,6] [] [] t19804 = true := by
  dsimp only [t19804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41302_ok,t41303_ok,t41304_ok,t41305_ok,t41306_ok]
  decide +kernel
def t19803 : CertTree := (.branch false t41297 [(2,t41298),(3,t41299),(5,t41300),(8,t41301)])
theorem t19803_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,5,4,0,6] [] [] t19803 = true := by
  dsimp only [t19803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41297_ok,t41298_ok,t41299_ok,t41300_ok,t41301_ok]
  decide +kernel
def t19802 : CertTree := (.branch false t41292 [(2,t41293),(4,t41294),(5,t41295),(8,t41296)])
theorem t19802_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,5,4,0,6] [] [] t19802 = true := by
  dsimp only [t19802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41292_ok,t41293_ok,t41294_ok,t41295_ok,t41296_ok]
  decide +kernel
def t19801 : CertTree := (.conflictDup 1 3 6 8)
theorem t19801_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,5,4,0,6] [] [] t19801 = true := by
  decide +kernel
def t19800 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t19800_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,5,4,0,6] [7] [] t19800 = true := by
  decide +kernel
def t19799 : CertTree := (.branch false t41287 [(2,t41288),(3,t41289),(5,t41290),(8,t41291)])
theorem t19799_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,5,4,0,7] [] [] t19799 = true := by
  dsimp only [t19799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41287_ok,t41288_ok,t41289_ok,t41290_ok,t41291_ok]
  decide +kernel
def t19798 : CertTree := (.branch false t41282 [(2,t41283),(3,t41284),(5,t41285),(9,t41286)])
theorem t19798_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,5,4,7,0] [] [] t19798 = true := by
  dsimp only [t19798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41282_ok,t41283_ok,t41284_ok,t41285_ok,t41286_ok]
  decide +kernel
def t19797 : CertTree := (.dual 10002 [(244,p 0x1554a4a0524e292612929134518828c2),(244,p 0xaaa5250292714930f34518828c2),(244,p 0xaaa5250292714930f2c518828c2),(975,p 0x2aa94940b1c318818c2)] [])
theorem t19797_ok : checkTreeNode 11 72 8 [1,2,0,0,6,7,5,4,0,0] [] [] t19797 = true := by
  decide +kernel
def t19796 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t19796_ok : checkTreeNode 11 72 8 [1,2,0,7,6,0,5,4,0,0] [] [] t19796 = true := by
  decide +kernel
def t19795 : CertTree := (.conflictDup 1 3 6 8)
theorem t19795_ok : checkTreeNode 11 72 8 [1,2,7,0,6,0,5,4,0,0] [] [] t19795 = true := by
  decide +kernel
def t19794 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t19794_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,5,4,0,0] [7] [] t19794 = true := by
  decide +kernel
def t19793 : CertTree := (.branch false t41277 [(2,t41278),(4,t41279),(5,t41280),(8,t41281)])
theorem t19793_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,5,4,0,7] [] [] t19793 = true := by
  dsimp only [t19793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41277_ok,t41278_ok,t41279_ok,t41280_ok,t41281_ok]
  decide +kernel
def t19792 : CertTree := (.branch false t41272 [(2,t41273),(4,t41274),(5,t41275),(9,t41276)])
theorem t19792_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,5,4,7,0] [] [] t19792 = true := by
  dsimp only [t19792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41272_ok,t41273_ok,t41274_ok,t41275_ok,t41276_ok]
  decide +kernel
def t19791 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t19791_ok : checkTreeNode 11 72 8 [1,2,0,6,0,7,5,4,0,0] [] [] t19791 = true := by
  decide +kernel
def t19790 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t19790_ok : checkTreeNode 11 72 8 [1,2,0,6,7,0,5,4,0,0] [] [] t19790 = true := by
  decide +kernel
def t19789 : CertTree := (.conflictDup 1 3 6 8)
theorem t19789_ok : checkTreeNode 11 72 8 [1,2,7,6,0,0,5,4,0,0] [] [] t19789 = true := by
  decide +kernel
def t19788 : CertTree := (.dual 30 [(1,p 0x2aa94940a49caa2394834518828c2),(2,p 0x2aa94940a49c89e31482c418820c2),(2,p 0x1554a4a079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t19788_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,5,4,0,0] [7] [] t19788 = true := by
  decide +kernel
def t7114 : CertTree := (.branch false t19800 [(2,t19801),(3,t19802),(4,t19803),(5,t19804),(8,t19805)])
theorem t7114_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,5,4,0,6] [] [] t7114 = true := by
  dsimp only [t7114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19800_ok,t19801_ok,t19802_ok,t19803_ok,t19804_ok,t19805_ok]
  decide +kernel
def t7113 : CertTree := (.dual 9 [(1,p 0x2a5292294814a3933cb24418820c2),(1,p 0x15294914a40f34b1c318818c2),(2,p 0x294a162108)] [])
theorem t7113_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,5,4,6,0] [] [] t7113 = true := by
  decide +kernel
def t7112 : CertTree := (.dual 6 [(1,p 0x2aa94940949c4a4c44d24418820c2)] [])
theorem t7112_ok : checkTreeNode 11 72 7 [1,2,0,0,0,6,5,4,0,0] [] [] t7112 = true := by
  decide +kernel
def t7111 : CertTree := (.branch false t19794 [(2,t19795),(3,t19796),(5,t19797),(8,t19798),(9,t19799)])
theorem t7111_ok : checkTreeNode 11 72 7 [1,2,0,0,6,0,5,4,0,0] [] [] t7111 = true := by
  dsimp only [t7111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19794_ok,t19795_ok,t19796_ok,t19797_ok,t19798_ok,t19799_ok]
  decide +kernel
def t7110 : CertTree := (.branch false t19788 [(2,t19789),(4,t19790),(5,t19791),(8,t19792),(9,t19793)])
theorem t7110_ok : checkTreeNode 11 72 7 [1,2,0,6,0,0,5,4,0,0] [] [] t7110 = true := by
  dsimp only [t7110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19788_ok,t19789_ok,t19790_ok,t19791_ok,t19792_ok,t19793_ok]
  decide +kernel
def t7109 : CertTree := (.conflictDup 0 3 6 8)
theorem t7109_ok : checkTreeNode 11 72 7 [1,2,6,0,0,0,5,4,0,0] [] [] t7109 = true := by
  decide +kernel
def t7108 : CertTree := (.dual 30 [(1,p 0x555292814939544f34518828c2),(2,p 0x55529281493913cd2c418820c2),(2,p 0x2aa94940f34b1c318818c2),(1,p 0x54a4a46962108),(9,p 0x5294)] [])
theorem t7108_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,5,4,0,0] [6] [] t7108 = true := by
  decide +kernel
def t2012 : CertTree := (.branch false t7108 [(2,t7109),(3,t7110),(4,t7111),(5,t7112),(8,t7113),(9,t7114)])
theorem t2012_ok : checkTreeNode 11 72 6 [1,2,0,0,0,0,5,4,0,0] [] [] t2012 = true := by
  dsimp only [t2012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7108_ok,t7109_ok,t7110_ok,t7111_ok,t7112_ok,t7113_ok,t7114_ok]
  decide +kernel
end Pure11L72
