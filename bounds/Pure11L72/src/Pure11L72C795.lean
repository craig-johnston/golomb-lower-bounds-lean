import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227470 : CertTree := (.conflictDup 1 4 7 10)
theorem t227470_ok : checkTreeNode 11 72 16 [2,1,15,6,4,7,12,9,5,8] [] [] t227470 = true := by
  decide +kernel
def t227469 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227469_ok : checkTreeNode 11 72 16 [2,1,0,6,4,7,12,9,5,8] [15] [] t227469 = true := by
  decide +kernel
def t223886 : CertTree := (.branch false t227469 [(2,t227470)])
theorem t223886_ok : checkTreeNode 11 72 15 [2,1,0,6,4,7,12,9,5,8] [] [] t223886 = true := by
  dsimp only [t223886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227469_ok,t227470_ok]
  decide +kernel
def t215361 : CertTree := (.advance 7 9 t223886)
theorem t215361_ok : checkTreeNode 11 72 14 [2,1,0,6,4,7,12,9,5,8] [] [] t215361 = true := by
  dsimp only [t215361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223886_ok]
  decide +kernel
def t197889 : CertTree := (.conflictDup 4 7 7 10)
theorem t197889_ok : checkTreeNode 11 72 13 [2,1,0,7,4,6,12,9,5,8] [] [] t197889 = true := by
  decide +kernel
def t197888 : CertTree := (.conflictDup 1 3 8 10)
theorem t197888_ok : checkTreeNode 11 72 13 [2,1,12,7,4,6,0,9,5,8] [] [] t197888 = true := by
  decide +kernel
def t197887 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t197887_ok : checkTreeNode 11 72 13 [2,1,0,7,4,6,0,9,5,8] [12] [] t197887 = true := by
  decide +kernel
def t197886 : CertTree := (.conflictDup 3 6 7 9)
theorem t197886_ok : checkTreeNode 11 72 13 [2,1,0,7,4,6,9,12,5,8] [] [] t197886 = true := by
  decide +kernel
def t197885 : CertTree := (.conflictDup 1 3 8 10)
theorem t197885_ok : checkTreeNode 11 72 13 [2,1,12,7,4,6,9,0,5,8] [] [] t197885 = true := by
  decide +kernel
def t197884 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197884_ok : checkTreeNode 11 72 13 [2,1,0,7,4,6,9,0,5,8] [12] [] t197884 = true := by
  decide +kernel
def t197883 : CertTree := (.advance 8 10 t215361)
theorem t197883_ok : checkTreeNode 11 72 13 [2,1,0,6,4,7,12,9,5,8] [] [] t197883 = true := by
  dsimp only [t197883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215361_ok]
  decide +kernel
def t197882 : CertTree := (.conflictDup 1 3 8 10)
theorem t197882_ok : checkTreeNode 11 72 13 [2,1,12,6,4,7,0,9,5,8] [] [] t197882 = true := by
  decide +kernel
def t197881 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t197881_ok : checkTreeNode 11 72 13 [2,1,0,6,4,7,0,9,5,8] [12] [] t197881 = true := by
  decide +kernel
def t197880 : CertTree := (.conflictDup 3 6 7 9)
theorem t197880_ok : checkTreeNode 11 72 13 [2,1,0,6,4,7,9,12,5,8] [] [] t197880 = true := by
  decide +kernel
def t197879 : CertTree := (.conflictDup 1 3 8 10)
theorem t197879_ok : checkTreeNode 11 72 13 [2,1,12,6,4,7,9,0,5,8] [] [] t197879 = true := by
  decide +kernel
def t197878 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197878_ok : checkTreeNode 11 72 13 [2,1,0,6,4,7,9,0,5,8] [12] [] t197878 = true := by
  decide +kernel
def t197815 : CertTree := (.conflictDup 1 3 7 9)
theorem t197815_ok : checkTreeNode 11 72 13 [2,1,12,4,10,9,8,7,6,5] [] [] t197815 = true := by
  decide +kernel
def t197814 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t197814_ok : checkTreeNode 11 72 13 [2,1,0,4,10,9,8,7,6,5] [12] [] t197814 = true := by
  decide +kernel
def t197813 : CertTree := (.conflictDup 0 4 7 10)
theorem t197813_ok : checkTreeNode 11 72 13 [2,1,12,4,9,7,10,8,6,5] [] [] t197813 = true := by
  decide +kernel
def t197812 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t197812_ok : checkTreeNode 11 72 13 [2,1,0,4,9,7,10,8,6,5] [12] [] t197812 = true := by
  decide +kernel
def t169882 : CertTree := (.conflictDup 3 5 5 7)
theorem t169882_ok : checkTreeNode 11 72 12 [2,1,0,11,4,6,9,8,5,7] [] [] t169882 = true := by
  decide +kernel
def t169881 : CertTree := (.conflictDup 1 3 8 10)
theorem t169881_ok : checkTreeNode 11 72 12 [2,1,11,0,4,6,9,8,5,7] [] [] t169881 = true := by
  decide +kernel
def t169880 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t169880_ok : checkTreeNode 11 72 12 [2,1,0,0,4,6,9,8,5,7] [11] [] t169880 = true := by
  decide +kernel
def t169879 : CertTree := (.conflictDup 3 6 6 8)
theorem t169879_ok : checkTreeNode 11 72 12 [2,1,0,9,4,6,8,11,5,7] [] [] t169879 = true := by
  decide +kernel
def t169878 : CertTree := (.conflictDup 1 3 8 10)
theorem t169878_ok : checkTreeNode 11 72 12 [2,1,11,9,4,6,8,0,5,7] [] [] t169878 = true := by
  decide +kernel
def t169877 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169877_ok : checkTreeNode 11 72 12 [2,1,0,9,4,6,8,0,5,7] [11] [] t169877 = true := by
  decide +kernel
def t169876 : CertTree := (.branch false t197887 [(2,t197888),(6,t197889)])
theorem t169876_ok : checkTreeNode 11 72 12 [2,1,0,7,4,6,0,9,5,8] [] [] t169876 = true := by
  dsimp only [t169876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197887_ok,t197888_ok,t197889_ok]
  decide +kernel
def t169875 : CertTree := (.branch false t197884 [(2,t197885),(7,t197886)])
theorem t169875_ok : checkTreeNode 11 72 12 [2,1,0,7,4,6,9,0,5,8] [] [] t169875 = true := by
  dsimp only [t169875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197884_ok,t197885_ok,t197886_ok]
  decide +kernel
def t169874 : CertTree := (.conflictDup 5 7 7 10)
theorem t169874_ok : checkTreeNode 11 72 12 [2,1,0,6,4,11,9,8,5,7] [] [] t169874 = true := by
  decide +kernel
def t169873 : CertTree := (.conflictDup 1 3 8 10)
theorem t169873_ok : checkTreeNode 11 72 12 [2,1,11,6,4,0,9,8,5,7] [] [] t169873 = true := by
  decide +kernel
def t169872 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169872_ok : checkTreeNode 11 72 12 [2,1,0,6,4,0,9,8,5,7] [11] [] t169872 = true := by
  decide +kernel
def t169871 : CertTree := (.conflictDup 3 6 7 10)
theorem t169871_ok : checkTreeNode 11 72 12 [2,1,0,6,4,11,8,9,5,7] [] [] t169871 = true := by
  decide +kernel
def t169870 : CertTree := (.conflictDup 1 3 8 10)
theorem t169870_ok : checkTreeNode 11 72 12 [2,1,11,6,4,0,8,9,5,7] [] [] t169870 = true := by
  decide +kernel
def t169869 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169869_ok : checkTreeNode 11 72 12 [2,1,0,6,4,0,8,9,5,7] [11] [] t169869 = true := by
  decide +kernel
def t169868 : CertTree := (.conflictDup 3 6 6 8)
theorem t169868_ok : checkTreeNode 11 72 12 [2,1,0,6,4,9,8,11,5,7] [] [] t169868 = true := by
  decide +kernel
def t169867 : CertTree := (.conflictDup 1 3 8 10)
theorem t169867_ok : checkTreeNode 11 72 12 [2,1,11,6,4,9,8,0,5,7] [] [] t169867 = true := by
  decide +kernel
def t169866 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169866_ok : checkTreeNode 11 72 12 [2,1,0,6,4,9,8,0,5,7] [11] [] t169866 = true := by
  decide +kernel
def t169865 : CertTree := (.conflictDup 5 7 7 10)
theorem t169865_ok : checkTreeNode 11 72 12 [2,1,0,6,4,11,9,7,5,8] [] [] t169865 = true := by
  decide +kernel
def t169864 : CertTree := (.conflictDup 0 4 7 10)
theorem t169864_ok : checkTreeNode 11 72 12 [2,1,11,6,4,0,9,7,5,8] [] [] t169864 = true := by
  decide +kernel
def t169863 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169863_ok : checkTreeNode 11 72 12 [2,1,0,6,4,0,9,7,5,8] [11] [] t169863 = true := by
  decide +kernel
def t169862 : CertTree := (.conflictDup 4 7 7 10)
theorem t169862_ok : checkTreeNode 11 72 12 [2,1,0,6,4,11,7,9,5,8] [] [] t169862 = true := by
  decide +kernel
def t169861 : CertTree := (.conflictDup 1 5 7 10)
theorem t169861_ok : checkTreeNode 11 72 12 [2,1,11,6,4,0,7,9,5,8] [] [] t169861 = true := by
  decide +kernel
def t169860 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169860_ok : checkTreeNode 11 72 12 [2,1,0,6,4,0,7,9,5,8] [11] [] t169860 = true := by
  decide +kernel
def t169859 : CertTree := (.branch false t197881 [(2,t197882),(6,t197883)])
theorem t169859_ok : checkTreeNode 11 72 12 [2,1,0,6,4,7,0,9,5,8] [] [] t169859 = true := by
  dsimp only [t169859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197881_ok,t197882_ok,t197883_ok]
  decide +kernel
def t169858 : CertTree := (.branch false t197878 [(2,t197879),(7,t197880)])
theorem t169858_ok : checkTreeNode 11 72 12 [2,1,0,6,4,7,9,0,5,8] [] [] t169858 = true := by
  dsimp only [t169858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197878_ok,t197879_ok,t197880_ok]
  decide +kernel
def t169726 : CertTree := (.branch false t197814 [(2,t197815)])
theorem t169726_ok : checkTreeNode 11 72 12 [2,1,0,4,10,9,8,7,6,5] [] [] t169726 = true := by
  dsimp only [t169726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197814_ok,t197815_ok]
  decide +kernel
def t169725 : CertTree := (.branch false t197812 [(2,t197813)])
theorem t169725_ok : checkTreeNode 11 72 12 [2,1,0,4,9,7,10,8,6,5] [] [] t169725 = true := by
  dsimp only [t169725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197812_ok,t197813_ok]
  decide +kernel
def t133345 : CertTree := (.branch false t169880 [(2,t169881),(3,t169882)])
theorem t133345_ok : checkTreeNode 11 72 11 [2,1,0,0,4,6,9,8,5,7] [] [] t133345 = true := by
  dsimp only [t133345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169880_ok,t169881_ok,t169882_ok]
  decide +kernel
def t133344 : CertTree := (.branch false t169877 [(2,t169878),(7,t169879)])
theorem t133344_ok : checkTreeNode 11 72 11 [2,1,0,9,4,6,8,0,5,7] [] [] t133344 = true := by
  dsimp only [t133344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169877_ok,t169878_ok,t169879_ok]
  decide +kernel
def t133343 : CertTree := (.advance 3 5 t169876)
theorem t133343_ok : checkTreeNode 11 72 11 [2,1,0,7,4,6,0,9,5,8] [] [] t133343 = true := by
  dsimp only [t133343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169876_ok]
  decide +kernel
def t133342 : CertTree := (.advance 3 5 t169875)
theorem t133342_ok : checkTreeNode 11 72 11 [2,1,0,7,4,6,9,0,5,8] [] [] t133342 = true := by
  dsimp only [t133342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169875_ok]
  decide +kernel
def t133341 : CertTree := (.branch false t169872 [(2,t169873),(5,t169874)])
theorem t133341_ok : checkTreeNode 11 72 11 [2,1,0,6,4,0,9,8,5,7] [] [] t133341 = true := by
  dsimp only [t133341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169872_ok,t169873_ok,t169874_ok]
  decide +kernel
def t133340 : CertTree := (.branch false t169869 [(2,t169870),(5,t169871)])
theorem t133340_ok : checkTreeNode 11 72 11 [2,1,0,6,4,0,8,9,5,7] [] [] t133340 = true := by
  dsimp only [t133340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169869_ok,t169870_ok,t169871_ok]
  decide +kernel
def t133339 : CertTree := (.branch false t169866 [(2,t169867),(7,t169868)])
theorem t133339_ok : checkTreeNode 11 72 11 [2,1,0,6,4,9,8,0,5,7] [] [] t133339 = true := by
  dsimp only [t133339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169866_ok,t169867_ok,t169868_ok]
  decide +kernel
def t133338 : CertTree := (.branch false t169863 [(2,t169864),(5,t169865)])
theorem t133338_ok : checkTreeNode 11 72 11 [2,1,0,6,4,0,9,7,5,8] [] [] t133338 = true := by
  dsimp only [t133338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169863_ok,t169864_ok,t169865_ok]
  decide +kernel
def t133337 : CertTree := (.branch false t169860 [(2,t169861),(5,t169862)])
theorem t133337_ok : checkTreeNode 11 72 11 [2,1,0,6,4,0,7,9,5,8] [] [] t133337 = true := by
  dsimp only [t133337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169860_ok,t169861_ok,t169862_ok]
  decide +kernel
def t133336 : CertTree := (.advance 4 6 t169859)
theorem t133336_ok : checkTreeNode 11 72 11 [2,1,0,6,4,7,0,9,5,8] [] [] t133336 = true := by
  dsimp only [t133336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169859_ok]
  decide +kernel
def t133335 : CertTree := (.advance 4 6 t169858)
theorem t133335_ok : checkTreeNode 11 72 11 [2,1,0,6,4,7,9,0,5,8] [] [] t133335 = true := by
  dsimp only [t133335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169858_ok]
  decide +kernel
def t133139 : CertTree := (.advance 8 10 t169726)
theorem t133139_ok : checkTreeNode 11 72 11 [2,1,0,4,10,9,8,7,6,5] [] [] t133139 = true := by
  dsimp only [t133139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169726_ok]
  decide +kernel
def t133138 : CertTree := (.conflictDup 1 3 8 10)
theorem t133138_ok : checkTreeNode 11 72 11 [2,1,10,4,0,9,8,7,6,5] [] [] t133138 = true := by
  decide +kernel
def t133137 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133137_ok : checkTreeNode 11 72 11 [2,1,0,4,0,9,8,7,6,5] [10] [] t133137 = true := by
  decide +kernel
def t133136 : CertTree := (.conflictDup 4 6 7 10)
theorem t133136_ok : checkTreeNode 11 72 11 [2,1,0,4,10,8,9,7,6,5] [] [] t133136 = true := by
  decide +kernel
def t133135 : CertTree := (.conflictDup 1 3 8 10)
theorem t133135_ok : checkTreeNode 11 72 11 [2,1,10,4,0,8,9,7,6,5] [] [] t133135 = true := by
  decide +kernel
def t133134 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133134_ok : checkTreeNode 11 72 11 [2,1,0,4,0,8,9,7,6,5] [10] [] t133134 = true := by
  decide +kernel
def t133133 : CertTree := (.conflictDup 4 6 7 10)
theorem t133133_ok : checkTreeNode 11 72 11 [2,1,0,4,8,10,9,7,6,5] [] [] t133133 = true := by
  decide +kernel
def t133132 : CertTree := (.conflictDup 1 3 8 10)
theorem t133132_ok : checkTreeNode 11 72 11 [2,1,10,4,8,0,9,7,6,5] [] [] t133132 = true := by
  decide +kernel
def t133131 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133131_ok : checkTreeNode 11 72 11 [2,1,0,4,8,0,9,7,6,5] [10] [] t133131 = true := by
  decide +kernel
def t133130 : CertTree := (.conflictDup 4 6 6 8)
theorem t133130_ok : checkTreeNode 11 72 11 [2,1,0,4,8,9,10,7,6,5] [] [] t133130 = true := by
  decide +kernel
def t133129 : CertTree := (.conflictDup 1 3 8 10)
theorem t133129_ok : checkTreeNode 11 72 11 [2,1,10,4,8,9,0,7,6,5] [] [] t133129 = true := by
  decide +kernel
def t133128 : CertTree := (.dual 10 [(1,p 0x54839839ca2c518828c2),(1,p 0x739c18c6),(2,p 0x39ce)] [])
theorem t133128_ok : checkTreeNode 11 72 11 [2,1,0,4,8,9,0,7,6,5] [10] [] t133128 = true := by
  decide +kernel
def t133127 : CertTree := (.conflictDup 4 6 7 10)
theorem t133127_ok : checkTreeNode 11 72 11 [2,1,0,4,10,9,7,8,6,5] [] [] t133127 = true := by
  decide +kernel
def t133126 : CertTree := (.conflictDup 1 3 8 10)
theorem t133126_ok : checkTreeNode 11 72 11 [2,1,10,4,0,9,7,8,6,5] [] [] t133126 = true := by
  decide +kernel
def t133125 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133125_ok : checkTreeNode 11 72 11 [2,1,0,4,0,9,7,8,6,5] [10] [] t133125 = true := by
  decide +kernel
def t133124 : CertTree := (.conflictDup 4 6 7 10)
theorem t133124_ok : checkTreeNode 11 72 11 [2,1,0,4,9,10,7,8,6,5] [] [] t133124 = true := by
  decide +kernel
def t133123 : CertTree := (.conflictDup 1 3 8 10)
theorem t133123_ok : checkTreeNode 11 72 11 [2,1,10,4,9,0,7,8,6,5] [] [] t133123 = true := by
  decide +kernel
def t133122 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133122_ok : checkTreeNode 11 72 11 [2,1,0,4,9,0,7,8,6,5] [10] [] t133122 = true := by
  decide +kernel
def t133121 : CertTree := (.conflictDup 3 6 7 10)
theorem t133121_ok : checkTreeNode 11 72 11 [2,1,0,4,9,8,7,10,6,5] [] [] t133121 = true := by
  decide +kernel
def t133120 : CertTree := (.conflictDup 1 3 8 10)
theorem t133120_ok : checkTreeNode 11 72 11 [2,1,10,4,9,8,7,0,6,5] [] [] t133120 = true := by
  decide +kernel
def t133119 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t133119_ok : checkTreeNode 11 72 11 [2,1,0,4,9,8,7,0,6,5] [10] [] t133119 = true := by
  decide +kernel
def t133118 : CertTree := (.conflictDup 3 6 6 9)
theorem t133118_ok : checkTreeNode 11 72 11 [2,1,0,4,8,10,7,9,6,5] [] [] t133118 = true := by
  decide +kernel
def t133117 : CertTree := (.conflictDup 1 3 8 10)
theorem t133117_ok : checkTreeNode 11 72 11 [2,1,10,4,8,0,7,9,6,5] [] [] t133117 = true := by
  decide +kernel
def t133116 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133116_ok : checkTreeNode 11 72 11 [2,1,0,4,8,0,7,9,6,5] [10] [] t133116 = true := by
  decide +kernel
def t133115 : CertTree := (.conflictDup 3 6 7 10)
theorem t133115_ok : checkTreeNode 11 72 11 [2,1,0,4,8,9,7,10,6,5] [] [] t133115 = true := by
  decide +kernel
def t133114 : CertTree := (.conflictDup 1 3 8 10)
theorem t133114_ok : checkTreeNode 11 72 11 [2,1,10,4,8,9,7,0,6,5] [] [] t133114 = true := by
  decide +kernel
def t133113 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t133113_ok : checkTreeNode 11 72 11 [2,1,0,4,8,9,7,0,6,5] [10] [] t133113 = true := by
  decide +kernel
def t133112 : CertTree := (.conflictDup 3 5 7 9)
theorem t133112_ok : checkTreeNode 11 72 11 [2,1,0,4,10,7,9,8,6,5] [] [] t133112 = true := by
  decide +kernel
def t133111 : CertTree := (.conflictDup 1 3 8 10)
theorem t133111_ok : checkTreeNode 11 72 11 [2,1,10,4,0,7,9,8,6,5] [] [] t133111 = true := by
  decide +kernel
def t133110 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133110_ok : checkTreeNode 11 72 11 [2,1,0,4,0,7,9,8,6,5] [10] [] t133110 = true := by
  decide +kernel
def t133109 : CertTree := (.advance 8 10 t169725)
theorem t133109_ok : checkTreeNode 11 72 11 [2,1,0,4,9,7,10,8,6,5] [] [] t133109 = true := by
  dsimp only [t133109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169725_ok]
  decide +kernel
def t133108 : CertTree := (.conflictDup 1 3 8 10)
theorem t133108_ok : checkTreeNode 11 72 11 [2,1,10,4,9,7,0,8,6,5] [] [] t133108 = true := by
  decide +kernel
def t133107 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t133107_ok : checkTreeNode 11 72 11 [2,1,0,4,9,7,0,8,6,5] [10] [] t133107 = true := by
  decide +kernel
def t133106 : CertTree := (.conflictDup 4 6 7 9)
theorem t133106_ok : checkTreeNode 11 72 11 [2,1,0,4,9,7,8,10,6,5] [] [] t133106 = true := by
  decide +kernel
def t133105 : CertTree := (.conflictDup 1 3 8 10)
theorem t133105_ok : checkTreeNode 11 72 11 [2,1,10,4,9,7,8,0,6,5] [] [] t133105 = true := by
  decide +kernel
def t133104 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t133104_ok : checkTreeNode 11 72 11 [2,1,0,4,9,7,8,0,6,5] [10] [] t133104 = true := by
  decide +kernel
def t133103 : CertTree := (.conflictDup 5 7 7 9)
theorem t133103_ok : checkTreeNode 11 72 11 [2,1,0,4,8,7,9,10,6,5] [] [] t133103 = true := by
  decide +kernel
def t133102 : CertTree := (.conflictDup 1 3 8 10)
theorem t133102_ok : checkTreeNode 11 72 11 [2,1,10,4,8,7,9,0,6,5] [] [] t133102 = true := by
  decide +kernel
def t133101 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133101_ok : checkTreeNode 11 72 11 [2,1,0,4,8,7,9,0,6,5] [10] [] t133101 = true := by
  decide +kernel
def t93724 : CertTree := (.advance 4 6 t133345)
theorem t93724_ok : checkTreeNode 11 72 10 [2,1,0,0,4,6,9,8,5,7] [] [] t93724 = true := by
  dsimp only [t93724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133345_ok]
  decide +kernel
def t93723 : CertTree := (.conflictDup 3 5 7 9)
theorem t93723_ok : checkTreeNode 11 72 10 [2,1,0,9,4,6,0,8,5,7] [] [] t93723 = true := by
  decide +kernel
def t93722 : CertTree := (.conflictDup 0 3 8 10)
theorem t93722_ok : checkTreeNode 11 72 10 [2,1,9,0,4,6,0,8,5,7] [] [] t93722 = true := by
  decide +kernel
def t93721 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t93721_ok : checkTreeNode 11 72 10 [2,1,0,0,4,6,0,8,5,7] [9] [] t93721 = true := by
  decide +kernel
def t93720 : CertTree := (.conflictDup 5 7 7 9)
theorem t93720_ok : checkTreeNode 11 72 10 [2,1,0,0,4,6,8,9,5,7] [] [] t93720 = true := by
  decide +kernel
def t93719 : CertTree := (.advance 4 6 t133344)
theorem t93719_ok : checkTreeNode 11 72 10 [2,1,0,9,4,6,8,0,5,7] [] [] t93719 = true := by
  dsimp only [t93719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133344_ok]
  decide +kernel
def t93718 : CertTree := (.conflictDup 0 3 8 10)
theorem t93718_ok : checkTreeNode 11 72 10 [2,1,9,0,4,6,8,0,5,7] [] [] t93718 = true := by
  decide +kernel
def t93717 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t93717_ok : checkTreeNode 11 72 10 [2,1,0,0,4,6,8,0,5,7] [9] [] t93717 = true := by
  decide +kernel
def t93716 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t93716_ok : checkTreeNode 11 72 10 [2,1,0,0,4,6,9,7,5,8] [] [] t93716 = true := by
  decide +kernel
def t93715 : CertTree := (.conflictDup 3 5 8 10)
theorem t93715_ok : checkTreeNode 11 72 10 [2,1,0,9,4,6,0,7,5,8] [] [] t93715 = true := by
  decide +kernel
def t93714 : CertTree := (.conflictDup 0 3 7 9)
theorem t93714_ok : checkTreeNode 11 72 10 [2,1,9,0,4,6,0,7,5,8] [] [] t93714 = true := by
  decide +kernel
def t93713 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t93713_ok : checkTreeNode 11 72 10 [2,1,0,0,4,6,0,7,5,8] [9] [] t93713 = true := by
  decide +kernel
def t93712 : CertTree := (.advance 4 6 t133343)
theorem t93712_ok : checkTreeNode 11 72 10 [2,1,0,7,4,6,0,9,5,8] [] [] t93712 = true := by
  dsimp only [t93712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133343_ok]
  decide +kernel
def t93711 : CertTree := (.advance 4 6 t133342)
theorem t93711_ok : checkTreeNode 11 72 10 [2,1,0,7,4,6,9,0,5,8] [] [] t93711 = true := by
  dsimp only [t93711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133342_ok]
  decide +kernel
def t93710 : CertTree := (.conflictDup 1 3 4 6)
theorem t93710_ok : checkTreeNode 11 72 10 [2,1,9,7,4,6,0,0,5,8] [] [] t93710 = true := by
  decide +kernel
def t93709 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t93709_ok : checkTreeNode 11 72 10 [2,1,0,7,4,6,0,0,5,8] [9] [] t93709 = true := by
  decide +kernel
def t93708 : CertTree := (.advance 3 5 t133341)
theorem t93708_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,9,8,5,7] [] [] t93708 = true := by
  dsimp only [t93708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133341_ok]
  decide +kernel
def t93707 : CertTree := (.conflictDup 4 6 7 9)
theorem t93707_ok : checkTreeNode 11 72 10 [2,1,0,6,4,9,0,8,5,7] [] [] t93707 = true := by
  decide +kernel
def t93706 : CertTree := (.conflictDup 0 3 8 10)
theorem t93706_ok : checkTreeNode 11 72 10 [2,1,9,6,4,0,0,8,5,7] [] [] t93706 = true := by
  decide +kernel
def t93705 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93705_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,0,8,5,7] [9] [] t93705 = true := by
  decide +kernel
def t93704 : CertTree := (.advance 3 5 t133340)
theorem t93704_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,8,9,5,7] [] [] t93704 = true := by
  dsimp only [t93704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133340_ok]
  decide +kernel
def t93703 : CertTree := (.advance 3 5 t133339)
theorem t93703_ok : checkTreeNode 11 72 10 [2,1,0,6,4,9,8,0,5,7] [] [] t93703 = true := by
  dsimp only [t93703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133339_ok]
  decide +kernel
def t93702 : CertTree := (.conflictDup 0 3 8 10)
theorem t93702_ok : checkTreeNode 11 72 10 [2,1,9,6,4,0,8,0,5,7] [] [] t93702 = true := by
  decide +kernel
def t93701 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t93701_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,8,0,5,7] [9] [] t93701 = true := by
  decide +kernel
def t93700 : CertTree := (.advance 3 5 t133338)
theorem t93700_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,9,7,5,8] [] [] t93700 = true := by
  dsimp only [t93700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133338_ok]
  decide +kernel
def t93699 : CertTree := (.conflictDup 4 6 8 10)
theorem t93699_ok : checkTreeNode 11 72 10 [2,1,0,6,4,9,0,7,5,8] [] [] t93699 = true := by
  decide +kernel
def t93698 : CertTree := (.conflictDup 1 5 7 10)
theorem t93698_ok : checkTreeNode 11 72 10 [2,1,9,6,4,0,0,7,5,8] [] [] t93698 = true := by
  decide +kernel
def t93697 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93697_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,0,7,5,8] [9] [] t93697 = true := by
  decide +kernel
def t93696 : CertTree := (.advance 3 5 t133337)
theorem t93696_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,7,9,5,8] [] [] t93696 = true := by
  dsimp only [t93696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133337_ok]
  decide +kernel
def t93695 : CertTree := (.conflictDup 4 6 8 10)
theorem t93695_ok : checkTreeNode 11 72 10 [2,1,0,6,4,9,7,0,5,8] [] [] t93695 = true := by
  decide +kernel
def t93694 : CertTree := (.conflictDup 1 3 3 5)
theorem t93694_ok : checkTreeNode 11 72 10 [2,1,9,6,4,0,7,0,5,8] [] [] t93694 = true := by
  decide +kernel
def t93693 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t93693_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,7,0,5,8] [9] [] t93693 = true := by
  decide +kernel
def t93692 : CertTree := (.advance 3 5 t133336)
theorem t93692_ok : checkTreeNode 11 72 10 [2,1,0,6,4,7,0,9,5,8] [] [] t93692 = true := by
  dsimp only [t93692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133336_ok]
  decide +kernel
def t93691 : CertTree := (.advance 3 5 t133335)
theorem t93691_ok : checkTreeNode 11 72 10 [2,1,0,6,4,7,9,0,5,8] [] [] t93691 = true := by
  dsimp only [t93691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133335_ok]
  decide +kernel
def t93690 : CertTree := (.conflictDup 1 3 3 5)
theorem t93690_ok : checkTreeNode 11 72 10 [2,1,9,6,4,7,0,0,5,8] [] [] t93690 = true := by
  decide +kernel
def t93689 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t93689_ok : checkTreeNode 11 72 10 [2,1,0,6,4,7,0,0,5,8] [9] [] t93689 = true := by
  decide +kernel
def t93518 : CertTree := (.branch false t133137 [(2,t133138),(4,t133139)])
theorem t93518_ok : checkTreeNode 11 72 10 [2,1,0,4,0,9,8,7,6,5] [] [] t93518 = true := by
  dsimp only [t93518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133137_ok,t133138_ok,t133139_ok]
  decide +kernel
def t93517 : CertTree := (.conflictDup 3 5 7 9)
theorem t93517_ok : checkTreeNode 11 72 10 [2,1,0,4,9,0,8,7,6,5] [] [] t93517 = true := by
  decide +kernel
def t93516 : CertTree := (.conflictDup 2 4 7 9)
theorem t93516_ok : checkTreeNode 11 72 10 [2,1,9,4,0,0,8,7,6,5] [] [] t93516 = true := by
  decide +kernel
def t93515 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93515_ok : checkTreeNode 11 72 10 [2,1,0,4,0,0,8,7,6,5] [9] [] t93515 = true := by
  decide +kernel
def t93514 : CertTree := (.branch false t133134 [(2,t133135),(4,t133136)])
theorem t93514_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,9,7,6,5] [] [] t93514 = true := by
  dsimp only [t93514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133134_ok,t133135_ok,t133136_ok]
  decide +kernel
def t93513 : CertTree := (.conflictDup 3 5 7 9)
theorem t93513_ok : checkTreeNode 11 72 10 [2,1,0,4,9,8,0,7,6,5] [] [] t93513 = true := by
  decide +kernel
def t93512 : CertTree := (.conflictDup 2 4 7 9)
theorem t93512_ok : checkTreeNode 11 72 10 [2,1,9,4,0,8,0,7,6,5] [] [] t93512 = true := by
  decide +kernel
def t93511 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93511_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,0,7,6,5] [9] [] t93511 = true := by
  decide +kernel
def t93510 : CertTree := (.branch false t133131 [(2,t133132),(5,t133133)])
theorem t93510_ok : checkTreeNode 11 72 10 [2,1,0,4,8,0,9,7,6,5] [] [] t93510 = true := by
  dsimp only [t93510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133131_ok,t133132_ok,t133133_ok]
  decide +kernel
def t93509 : CertTree := (.branch false t133128 [(2,t133129),(6,t133130)])
theorem t93509_ok : checkTreeNode 11 72 10 [2,1,0,4,8,9,0,7,6,5] [] [] t93509 = true := by
  dsimp only [t93509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133128_ok,t133129_ok,t133130_ok]
  decide +kernel
def t93508 : CertTree := (.conflictDup 2 4 7 9)
theorem t93508_ok : checkTreeNode 11 72 10 [2,1,9,4,8,0,0,7,6,5] [] [] t93508 = true := by
  decide +kernel
def t93507 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93507_ok : checkTreeNode 11 72 10 [2,1,0,4,8,0,0,7,6,5] [9] [] t93507 = true := by
  decide +kernel
def t93506 : CertTree := (.branch false t133125 [(2,t133126),(4,t133127)])
theorem t93506_ok : checkTreeNode 11 72 10 [2,1,0,4,0,9,7,8,6,5] [] [] t93506 = true := by
  dsimp only [t93506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133125_ok,t133126_ok,t133127_ok]
  decide +kernel
def t93505 : CertTree := (.branch false t133122 [(2,t133123),(5,t133124)])
theorem t93505_ok : checkTreeNode 11 72 10 [2,1,0,4,9,0,7,8,6,5] [] [] t93505 = true := by
  dsimp only [t93505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133122_ok,t133123_ok,t133124_ok]
  decide +kernel
def t93504 : CertTree := (.conflictDup 1 4 7 9)
theorem t93504_ok : checkTreeNode 11 72 10 [2,1,9,4,0,0,7,8,6,5] [] [] t93504 = true := by
  decide +kernel
def t93503 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93503_ok : checkTreeNode 11 72 10 [2,1,0,4,0,0,7,8,6,5] [9] [] t93503 = true := by
  decide +kernel
def t93502 : CertTree := (.conflictDup 5 7 7 9)
theorem t93502_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,7,9,6,5] [] [] t93502 = true := by
  decide +kernel
def t93501 : CertTree := (.branch false t133119 [(2,t133120),(7,t133121)])
theorem t93501_ok : checkTreeNode 11 72 10 [2,1,0,4,9,8,7,0,6,5] [] [] t93501 = true := by
  dsimp only [t93501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133119_ok,t133120_ok,t133121_ok]
  decide +kernel
def t93500 : CertTree := (.dual 2 [(2,p 0x8420294a)] [])
theorem t93500_ok : checkTreeNode 11 72 10 [2,1,9,4,0,8,7,0,6,5] [] [] t93500 = true := by
  decide +kernel
def t93499 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t93499_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,7,0,6,5] [9] [] t93499 = true := by
  decide +kernel
def t93498 : CertTree := (.branch false t133116 [(2,t133117),(5,t133118)])
theorem t93498_ok : checkTreeNode 11 72 10 [2,1,0,4,8,0,7,9,6,5] [] [] t93498 = true := by
  dsimp only [t93498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133116_ok,t133117_ok,t133118_ok]
  decide +kernel
def t93497 : CertTree := (.branch false t133113 [(2,t133114),(7,t133115)])
theorem t93497_ok : checkTreeNode 11 72 10 [2,1,0,4,8,9,7,0,6,5] [] [] t93497 = true := by
  dsimp only [t93497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133113_ok,t133114_ok,t133115_ok]
  decide +kernel
def t93496 : CertTree := (.conflictDup 0 3 3 5)
theorem t93496_ok : checkTreeNode 11 72 10 [2,1,9,4,8,0,7,0,6,5] [] [] t93496 = true := by
  decide +kernel
def t93495 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t93495_ok : checkTreeNode 11 72 10 [2,1,0,4,8,0,7,0,6,5] [9] [] t93495 = true := by
  decide +kernel
def t93494 : CertTree := (.branch false t133110 [(2,t133111),(4,t133112)])
theorem t93494_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,9,8,6,5] [] [] t93494 = true := by
  dsimp only [t93494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133110_ok,t133111_ok,t133112_ok]
  decide +kernel
def t93493 : CertTree := (.branch false t133107 [(2,t133108),(6,t133109)])
theorem t93493_ok : checkTreeNode 11 72 10 [2,1,0,4,9,7,0,8,6,5] [] [] t93493 = true := by
  dsimp only [t93493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133107_ok,t133108_ok,t133109_ok]
  decide +kernel
def t93492 : CertTree := (.conflictDup 1 4 7 9)
theorem t93492_ok : checkTreeNode 11 72 10 [2,1,9,4,0,7,0,8,6,5] [] [] t93492 = true := by
  decide +kernel
def t93491 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93491_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,0,8,6,5] [9] [] t93491 = true := by
  decide +kernel
def t93490 : CertTree := (.conflictDup 5 7 7 9)
theorem t93490_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,8,9,6,5] [] [] t93490 = true := by
  decide +kernel
def t93489 : CertTree := (.branch false t133104 [(2,t133105),(7,t133106)])
theorem t93489_ok : checkTreeNode 11 72 10 [2,1,0,4,9,7,8,0,6,5] [] [] t93489 = true := by
  dsimp only [t93489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133104_ok,t133105_ok,t133106_ok]
  decide +kernel
def t93488 : CertTree := (.dual 2 [(2,p 0x8420294a)] [])
theorem t93488_ok : checkTreeNode 11 72 10 [2,1,9,4,0,7,8,0,6,5] [] [] t93488 = true := by
  decide +kernel
def t93487 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t93487_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,8,0,6,5] [9] [] t93487 = true := by
  decide +kernel
def t93486 : CertTree := (.conflictDup 4 6 7 9)
theorem t93486_ok : checkTreeNode 11 72 10 [2,1,0,4,8,7,0,9,6,5] [] [] t93486 = true := by
  decide +kernel
def t93485 : CertTree := (.branch false t133101 [(2,t133102),(7,t133103)])
theorem t93485_ok : checkTreeNode 11 72 10 [2,1,0,4,8,7,9,0,6,5] [] [] t93485 = true := by
  dsimp only [t93485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133101_ok,t133102_ok,t133103_ok]
  decide +kernel
def t93484 : CertTree := (.conflictDup 0 3 3 5)
theorem t93484_ok : checkTreeNode 11 72 10 [2,1,9,4,8,7,0,0,6,5] [] [] t93484 = true := by
  decide +kernel
def t93483 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t93483_ok : checkTreeNode 11 72 10 [2,1,0,4,8,7,0,0,6,5] [9] [] t93483 = true := by
  decide +kernel
def t56851 : CertTree := (.branch false t93721 [(2,t93722),(3,t93723),(6,t93724)])
theorem t56851_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,0,8,5,7] [] [] t56851 = true := by
  dsimp only [t56851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93721_ok,t93722_ok,t93723_ok,t93724_ok]
  decide +kernel
def t56850 : CertTree := (.branch false t93717 [(2,t93718),(3,t93719),(7,t93720)])
theorem t56850_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,8,0,5,7] [] [] t56850 = true := by
  dsimp only [t56850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93717_ok,t93718_ok,t93719_ok,t93720_ok]
  decide +kernel
def t56849 : CertTree := (.conflictDup 3 5 8 10)
theorem t56849_ok : checkTreeNode 11 72 9 [2,1,0,8,4,6,0,0,5,7] [] [] t56849 = true := by
  decide +kernel
def t56848 : CertTree := (.dual 2 [(1,p 0x4c739c2108),(1,p 0x739c2108)] [])
theorem t56848_ok : checkTreeNode 11 72 9 [2,1,8,0,4,6,0,0,5,7] [] [] t56848 = true := by
  decide +kernel
def t56847 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t56847_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,0,0,5,7] [8] [] t56847 = true := by
  decide +kernel
def t56846 : CertTree := (.branch false t93713 [(2,t93714),(3,t93715),(6,t93716)])
theorem t56846_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,0,7,5,8] [] [] t56846 = true := by
  dsimp only [t56846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93713_ok,t93714_ok,t93715_ok,t93716_ok]
  decide +kernel
def t56845 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t56845_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,8,7,5,0] [] [] t56845 = true := by
  decide +kernel
def t56844 : CertTree := (.conflictDup 3 5 7 9)
theorem t56844_ok : checkTreeNode 11 72 9 [2,1,0,8,4,6,0,7,5,0] [] [] t56844 = true := by
  decide +kernel
def t56843 : CertTree := (.dual 9996 [(714,p 0xa94a48a520a94730a39478e41862083102),(715,p 0x2a5292),(3571,p 0x5294)] [])
theorem t56843_ok : checkTreeNode 11 72 9 [2,1,8,0,4,6,0,7,5,0] [] [] t56843 = true := by
  decide +kernel
def t56842 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t56842_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,0,7,5,0] [8] [] t56842 = true := by
  decide +kernel
def t56841 : CertTree := (.conflictDup 5 7 8 10)
theorem t56841_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,7,0,5,8] [] [] t56841 = true := by
  decide +kernel
def t56840 : CertTree := (.conflictDup 5 7 7 9)
theorem t56840_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,7,8,5,0] [] [] t56840 = true := by
  decide +kernel
def t56839 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t56839_ok : checkTreeNode 11 72 9 [2,1,0,8,4,6,7,0,5,0] [] [] t56839 = true := by
  decide +kernel
def t56838 : CertTree := (.dual 9998 [(714,p 0xa94a495290714830a41478e41862083102),(715,p 0x54a5244a10),(3571,p 0x5294)] [])
theorem t56838_ok : checkTreeNode 11 72 9 [2,1,8,0,4,6,7,0,5,0] [] [] t56838 = true := by
  decide +kernel
def t56837 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t56837_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,7,0,5,0] [8] [] t56837 = true := by
  decide +kernel
def t56836 : CertTree := (.branch false t93709 [(2,t93710),(6,t93711),(7,t93712)])
theorem t56836_ok : checkTreeNode 11 72 9 [2,1,0,7,4,6,0,0,5,8] [] [] t56836 = true := by
  dsimp only [t56836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93709_ok,t93710_ok,t93711_ok,t93712_ok]
  decide +kernel
def t56835 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t56835_ok : checkTreeNode 11 72 9 [2,1,0,7,4,6,0,8,5,0] [] [] t56835 = true := by
  decide +kernel
def t56834 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t56834_ok : checkTreeNode 11 72 9 [2,1,0,7,4,6,8,0,5,0] [] [] t56834 = true := by
  decide +kernel
def t56833 : CertTree := (.conflictDup 0 3 3 5)
theorem t56833_ok : checkTreeNode 11 72 9 [2,1,8,7,4,6,0,0,5,0] [] [] t56833 = true := by
  decide +kernel
def t56832 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t56832_ok : checkTreeNode 11 72 9 [2,1,0,7,4,6,0,0,5,0] [8] [] t56832 = true := by
  decide +kernel
def t56831 : CertTree := (.branch false t93705 [(2,t93706),(5,t93707),(6,t93708)])
theorem t56831_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,0,8,5,7] [] [] t56831 = true := by
  dsimp only [t56831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93705_ok,t93706_ok,t93707_ok,t93708_ok]
  decide +kernel
def t56830 : CertTree := (.branch false t93701 [(2,t93702),(5,t93703),(7,t93704)])
theorem t56830_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,8,0,5,7] [] [] t56830 = true := by
  dsimp only [t56830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93701_ok,t93702_ok,t93703_ok,t93704_ok]
  decide +kernel
def t56829 : CertTree := (.conflictDup 4 6 8 10)
theorem t56829_ok : checkTreeNode 11 72 9 [2,1,0,6,4,8,0,0,5,7] [] [] t56829 = true := by
  decide +kernel
def t56828 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t56828_ok : checkTreeNode 11 72 9 [2,1,8,6,4,0,0,0,5,7] [] [] t56828 = true := by
  decide +kernel
def t56827 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t56827_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,0,0,5,7] [8] [] t56827 = true := by
  decide +kernel
def t56826 : CertTree := (.branch false t93697 [(2,t93698),(5,t93699),(6,t93700)])
theorem t56826_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,0,7,5,8] [] [] t56826 = true := by
  dsimp only [t56826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93697_ok,t93698_ok,t93699_ok,t93700_ok]
  decide +kernel
def t56825 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t56825_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,8,7,5,0] [] [] t56825 = true := by
  decide +kernel
def t56824 : CertTree := (.conflictDup 4 6 7 9)
theorem t56824_ok : checkTreeNode 11 72 9 [2,1,0,6,4,8,0,7,5,0] [] [] t56824 = true := by
  decide +kernel
def t56823 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t56823_ok : checkTreeNode 11 72 9 [2,1,8,6,4,0,0,7,5,0] [] [] t56823 = true := by
  decide +kernel
def t56822 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t56822_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,0,7,5,0] [8] [] t56822 = true := by
  decide +kernel
def t56821 : CertTree := (.branch false t93693 [(2,t93694),(5,t93695),(7,t93696)])
theorem t56821_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,7,0,5,8] [] [] t56821 = true := by
  dsimp only [t56821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93693_ok,t93694_ok,t93695_ok,t93696_ok]
  decide +kernel
def t56820 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t56820_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,7,8,5,0] [] [] t56820 = true := by
  decide +kernel
def t56819 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t56819_ok : checkTreeNode 11 72 9 [2,1,0,6,4,8,7,0,5,0] [] [] t56819 = true := by
  decide +kernel
def t56818 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t56818_ok : checkTreeNode 11 72 9 [2,1,8,6,4,0,7,0,5,0] [] [] t56818 = true := by
  decide +kernel
def t56817 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t56817_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,7,0,5,0] [8] [] t56817 = true := by
  decide +kernel
def t56816 : CertTree := (.branch false t93689 [(2,t93690),(6,t93691),(7,t93692)])
theorem t56816_ok : checkTreeNode 11 72 9 [2,1,0,6,4,7,0,0,5,8] [] [] t56816 = true := by
  dsimp only [t56816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93689_ok,t93690_ok,t93691_ok,t93692_ok]
  decide +kernel
def t56815 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t56815_ok : checkTreeNode 11 72 9 [2,1,0,6,4,7,0,8,5,0] [] [] t56815 = true := by
  decide +kernel
def t56814 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t56814_ok : checkTreeNode 11 72 9 [2,1,0,6,4,7,8,0,5,0] [] [] t56814 = true := by
  decide +kernel
def t56813 : CertTree := (.conflictDup 0 3 4 6)
theorem t56813_ok : checkTreeNode 11 72 9 [2,1,8,6,4,7,0,0,5,0] [] [] t56813 = true := by
  decide +kernel
def t56812 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t56812_ok : checkTreeNode 11 72 9 [2,1,0,6,4,7,0,0,5,0] [8] [] t56812 = true := by
  decide +kernel
def t56609 : CertTree := (.branch false t93515 [(2,t93516),(4,t93517),(5,t93518)])
theorem t56609_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,8,7,6,5] [] [] t56609 = true := by
  dsimp only [t56609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93515_ok,t93516_ok,t93517_ok,t93518_ok]
  decide +kernel
def t56608 : CertTree := (.branch false t93511 [(2,t93512),(4,t93513),(6,t93514)])
theorem t56608_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,0,7,6,5] [] [] t56608 = true := by
  dsimp only [t56608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93511_ok,t93512_ok,t93513_ok,t93514_ok]
  decide +kernel
def t56607 : CertTree := (.branch false t93507 [(2,t93508),(5,t93509),(6,t93510)])
theorem t56607_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,0,7,6,5] [] [] t56607 = true := by
  dsimp only [t56607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93507_ok,t93508_ok,t93509_ok,t93510_ok]
  decide +kernel
def t56606 : CertTree := (.conflictDup 0 3 8 10)
theorem t56606_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,0,7,6,5] [] [] t56606 = true := by
  decide +kernel
def t56605 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t56605_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,0,7,6,5] [8] [] t56605 = true := by
  decide +kernel
def t56604 : CertTree := (.branch false t93503 [(2,t93504),(4,t93505),(5,t93506)])
theorem t56604_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,7,8,6,5] [] [] t56604 = true := by
  dsimp only [t56604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93503_ok,t93504_ok,t93505_ok,t93506_ok]
  decide +kernel
def t56603 : CertTree := (.branch false t93499 [(2,t93500),(4,t93501),(7,t93502)])
theorem t56603_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,7,0,6,5] [] [] t56603 = true := by
  dsimp only [t56603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93499_ok,t93500_ok,t93501_ok,t93502_ok]
  decide +kernel
def t56602 : CertTree := (.branch false t93495 [(2,t93496),(5,t93497),(7,t93498)])
theorem t56602_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,7,0,6,5] [] [] t56602 = true := by
  dsimp only [t56602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93495_ok,t93496_ok,t93497_ok,t93498_ok]
  decide +kernel
def t56601 : CertTree := (.conflictDup 0 3 8 10)
theorem t56601_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,7,0,6,5] [] [] t56601 = true := by
  decide +kernel
def t56600 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t56600_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,7,0,6,5] [8] [] t56600 = true := by
  decide +kernel
def t56599 : CertTree := (.branch false t93491 [(2,t93492),(4,t93493),(6,t93494)])
theorem t56599_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,0,8,6,5] [] [] t56599 = true := by
  dsimp only [t56599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93491_ok,t93492_ok,t93493_ok,t93494_ok]
  decide +kernel
def t56598 : CertTree := (.branch false t93487 [(2,t93488),(4,t93489),(7,t93490)])
theorem t56598_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,8,0,6,5] [] [] t56598 = true := by
  dsimp only [t56598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93487_ok,t93488_ok,t93489_ok,t93490_ok]
  decide +kernel
def t56597 : CertTree := (.branch false t93483 [(2,t93484),(6,t93485),(7,t93486)])
theorem t56597_ok : checkTreeNode 11 72 9 [2,1,0,4,8,7,0,0,6,5] [] [] t56597 = true := by
  dsimp only [t56597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93483_ok,t93484_ok,t93485_ok,t93486_ok]
  decide +kernel
def t56596 : CertTree := (.conflictDup 0 3 8 10)
theorem t56596_ok : checkTreeNode 11 72 9 [2,1,8,4,0,7,0,0,6,5] [] [] t56596 = true := by
  decide +kernel
def t56595 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t56595_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,0,0,6,5] [8] [] t56595 = true := by
  decide +kernel
def t29231 : CertTree := (.branch false t56847 [(2,t56848),(3,t56849),(6,t56850),(7,t56851)])
theorem t29231_ok : checkTreeNode 11 72 8 [2,1,0,0,4,6,0,0,5,7] [] [] t29231 = true := by
  dsimp only [t29231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56847_ok,t56848_ok,t56849_ok,t56850_ok,t56851_ok]
  decide +kernel
def t29230 : CertTree := (.branch false t56842 [(2,t56843),(3,t56844),(6,t56845),(9,t56846)])
theorem t29230_ok : checkTreeNode 11 72 8 [2,1,0,0,4,6,0,7,5,0] [] [] t29230 = true := by
  dsimp only [t29230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56842_ok,t56843_ok,t56844_ok,t56845_ok,t56846_ok]
  decide +kernel
def t29229 : CertTree := (.branch false t56837 [(2,t56838),(3,t56839),(7,t56840),(9,t56841)])
theorem t29229_ok : checkTreeNode 11 72 8 [2,1,0,0,4,6,7,0,5,0] [] [] t29229 = true := by
  dsimp only [t29229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56837_ok,t56838_ok,t56839_ok,t56840_ok,t56841_ok]
  decide +kernel
def t29228 : CertTree := (.branch false t56832 [(2,t56833),(6,t56834),(7,t56835),(9,t56836)])
theorem t29228_ok : checkTreeNode 11 72 8 [2,1,0,7,4,6,0,0,5,0] [] [] t29228 = true := by
  dsimp only [t29228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56832_ok,t56833_ok,t56834_ok,t56835_ok,t56836_ok]
  decide +kernel
def t29227 : CertTree := (.conflictDup 0 3 4 6)
theorem t29227_ok : checkTreeNode 11 72 8 [2,1,7,0,4,6,0,0,5,0] [] [] t29227 = true := by
  decide +kernel
def t29226 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t29226_ok : checkTreeNode 11 72 8 [2,1,0,0,4,6,0,0,5,0] [7] [] t29226 = true := by
  decide +kernel
def t29225 : CertTree := (.branch false t56827 [(2,t56828),(5,t56829),(6,t56830),(7,t56831)])
theorem t29225_ok : checkTreeNode 11 72 8 [2,1,0,6,4,0,0,0,5,7] [] [] t29225 = true := by
  dsimp only [t29225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56827_ok,t56828_ok,t56829_ok,t56830_ok,t56831_ok]
  decide +kernel
def t29224 : CertTree := (.branch false t56822 [(2,t56823),(5,t56824),(6,t56825),(9,t56826)])
theorem t29224_ok : checkTreeNode 11 72 8 [2,1,0,6,4,0,0,7,5,0] [] [] t29224 = true := by
  dsimp only [t29224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56822_ok,t56823_ok,t56824_ok,t56825_ok,t56826_ok]
  decide +kernel
def t29223 : CertTree := (.branch false t56817 [(2,t56818),(5,t56819),(7,t56820),(9,t56821)])
theorem t29223_ok : checkTreeNode 11 72 8 [2,1,0,6,4,0,7,0,5,0] [] [] t29223 = true := by
  dsimp only [t29223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56817_ok,t56818_ok,t56819_ok,t56820_ok,t56821_ok]
  decide +kernel
def t29222 : CertTree := (.branch false t56812 [(2,t56813),(6,t56814),(7,t56815),(9,t56816)])
theorem t29222_ok : checkTreeNode 11 72 8 [2,1,0,6,4,7,0,0,5,0] [] [] t29222 = true := by
  dsimp only [t29222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56812_ok,t56813_ok,t56814_ok,t56815_ok,t56816_ok]
  decide +kernel
def t29221 : CertTree := (.conflictDup 0 3 3 5)
theorem t29221_ok : checkTreeNode 11 72 8 [2,1,7,6,4,0,0,0,5,0] [] [] t29221 = true := by
  decide +kernel
def t29220 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t29220_ok : checkTreeNode 11 72 8 [2,1,0,6,4,0,0,0,5,0] [7] [] t29220 = true := by
  decide +kernel
def t29123 : CertTree := (.branch false t56605 [(2,t56606),(4,t56607),(5,t56608),(6,t56609)])
theorem t29123_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,0,7,6,5] [] [] t29123 = true := by
  dsimp only [t29123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56605_ok,t56606_ok,t56607_ok,t56608_ok,t56609_ok]
  decide +kernel
def t29122 : CertTree := (.branch false t56600 [(2,t56601),(4,t56602),(5,t56603),(7,t56604)])
theorem t29122_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,7,0,6,5] [] [] t29122 = true := by
  dsimp only [t29122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56600_ok,t56601_ok,t56602_ok,t56603_ok,t56604_ok]
  decide +kernel
def t29121 : CertTree := (.branch false t56595 [(2,t56596),(4,t56597),(6,t56598),(7,t56599)])
theorem t29121_ok : checkTreeNode 11 72 8 [2,1,0,4,0,7,0,0,6,5] [] [] t29121 = true := by
  dsimp only [t29121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56595_ok,t56596_ok,t56597_ok,t56598_ok,t56599_ok]
  decide +kernel
def t29120 : CertTree := (.conflictDup 3 5 8 10)
theorem t29120_ok : checkTreeNode 11 72 8 [2,1,0,4,7,0,0,0,6,5] [] [] t29120 = true := by
  decide +kernel
def t29119 : CertTree := (.conflictDup 2 4 8 10)
theorem t29119_ok : checkTreeNode 11 72 8 [2,1,7,4,0,0,0,0,6,5] [] [] t29119 = true := by
  decide +kernel
def t29118 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t29118_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,0,0,6,5] [7] [] t29118 = true := by
  decide +kernel
def t12161 : CertTree := (.branch false t29226 [(2,t29227),(3,t29228),(6,t29229),(7,t29230),(9,t29231)])
theorem t12161_ok : checkTreeNode 11 72 7 [2,1,0,0,4,6,0,0,5,0] [] [] t12161 = true := by
  dsimp only [t12161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29226_ok,t29227_ok,t29228_ok,t29229_ok,t29230_ok,t29231_ok]
  decide +kernel
def t12160 : CertTree := (.branch false t29220 [(2,t29221),(5,t29222),(6,t29223),(7,t29224),(9,t29225)])
theorem t12160_ok : checkTreeNode 11 72 7 [2,1,0,6,4,0,0,0,5,0] [] [] t12160 = true := by
  dsimp only [t12160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29220_ok,t29221_ok,t29222_ok,t29223_ok,t29224_ok,t29225_ok]
  decide +kernel
def t12159 : CertTree := (.dual 10000 [(1111,p 0x2a529255344731468a41852082902),(3333,p 0xa52889e318c),(3334,p 0x5294)] [])
theorem t12159_ok : checkTreeNode 11 72 7 [2,1,6,0,4,0,0,0,5,0] [] [] t12159 = true := by
  decide +kernel
def t12158 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f34518828c2),(2,p 0x54a524aaa88e628d2c418820c2),(2,p 0x54a524a9e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t12158_ok : checkTreeNode 11 72 7 [2,1,0,0,4,0,0,0,5,0] [6] [] t12158 = true := by
  decide +kernel
def t12129 : CertTree := (.branch false t29118 [(2,t29119),(4,t29120),(5,t29121),(6,t29122),(7,t29123)])
theorem t12129_ok : checkTreeNode 11 72 7 [2,1,0,4,0,0,0,0,6,5] [] [] t12129 = true := by
  dsimp only [t12129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29118_ok,t29119_ok,t29120_ok,t29121_ok,t29122_ok,t29123_ok]
  decide +kernel
end Pure11L72
