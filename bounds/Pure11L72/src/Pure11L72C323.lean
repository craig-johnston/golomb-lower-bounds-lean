import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229722 : CertTree := (.conflictDup 2 4 6 10)
theorem t229722_ok : checkTreeNode 11 72 17 [2,3,16,9,1,14,8,4,7,6] [] [] t229722 = true := by
  decide +kernel
def t229721 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229721_ok : checkTreeNode 11 72 17 [2,3,0,9,1,14,8,4,7,6] [16] [] t229721 = true := by
  decide +kernel
def t228264 : CertTree := (.branch false t229721 [(2,t229722)])
theorem t228264_ok : checkTreeNode 11 72 16 [2,3,0,9,1,14,8,4,7,6] [] [] t228264 = true := by
  dsimp only [t228264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229721_ok,t229722_ok]
  decide +kernel
def t228263 : CertTree := (.conflictDup 0 4 6 10)
theorem t228263_ok : checkTreeNode 11 72 16 [2,3,15,11,1,8,14,4,6,7] [] [] t228263 = true := by
  decide +kernel
def t228262 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228262_ok : checkTreeNode 11 72 16 [2,3,0,11,1,8,14,4,6,7] [15] [] t228262 = true := by
  decide +kernel
def t228261 : CertTree := (.conflictDup 2 5 6 9)
theorem t228261_ok : checkTreeNode 11 72 16 [2,3,15,8,1,11,14,4,6,7] [] [] t228261 = true := by
  decide +kernel
def t228260 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228260_ok : checkTreeNode 11 72 16 [2,3,0,8,1,11,14,4,6,7] [15] [] t228260 = true := by
  decide +kernel
def t225319 : CertTree := (.advance 4 6 t228264)
theorem t225319_ok : checkTreeNode 11 72 15 [2,3,0,9,1,14,8,4,7,6] [] [] t225319 = true := by
  dsimp only [t225319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228264_ok]
  decide +kernel
def t225318 : CertTree := (.conflictDup 1 3 7 10)
theorem t225318_ok : checkTreeNode 11 72 15 [2,3,14,9,1,0,8,4,7,6] [] [] t225318 = true := by
  decide +kernel
def t225317 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225317_ok : checkTreeNode 11 72 15 [2,3,0,9,1,0,8,4,7,6] [14] [] t225317 = true := by
  decide +kernel
def t225316 : CertTree := (.conflictDup 0 3 7 10)
theorem t225316_ok : checkTreeNode 11 72 15 [2,3,14,7,1,10,12,4,9,6] [] [] t225316 = true := by
  decide +kernel
def t225315 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225315_ok : checkTreeNode 11 72 15 [2,3,0,7,1,10,12,4,9,6] [14] [] t225315 = true := by
  decide +kernel
def t225314 : CertTree := (.branch false t228262 [(2,t228263)])
theorem t225314_ok : checkTreeNode 11 72 15 [2,3,0,11,1,8,14,4,6,7] [] [] t225314 = true := by
  dsimp only [t225314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228262_ok,t228263_ok]
  decide +kernel
def t225313 : CertTree := (.conflictDup 1 3 7 10)
theorem t225313_ok : checkTreeNode 11 72 15 [2,3,14,11,1,8,0,4,6,7] [] [] t225313 = true := by
  decide +kernel
def t225312 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t225312_ok : checkTreeNode 11 72 15 [2,3,0,11,1,8,0,4,6,7] [14] [] t225312 = true := by
  decide +kernel
def t225311 : CertTree := (.branch false t228260 [(2,t228261)])
theorem t225311_ok : checkTreeNode 11 72 15 [2,3,0,8,1,11,14,4,6,7] [] [] t225311 = true := by
  dsimp only [t225311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228260_ok,t228261_ok]
  decide +kernel
def t225310 : CertTree := (.conflictDup 1 3 7 10)
theorem t225310_ok : checkTreeNode 11 72 15 [2,3,14,8,1,11,0,4,6,7] [] [] t225310 = true := by
  decide +kernel
def t225309 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t225309_ok : checkTreeNode 11 72 15 [2,3,0,8,1,11,0,4,6,7] [14] [] t225309 = true := by
  decide +kernel
def t219281 : CertTree := (.conflictDup 5 7 7 9)
theorem t219281_ok : checkTreeNode 11 72 14 [2,6,3,0,1,13,4,10,7,5] [] [] t219281 = true := by
  decide +kernel
def t219280 : CertTree := (.conflictDup 1 4 7 10)
theorem t219280_ok : checkTreeNode 11 72 14 [2,6,3,13,1,0,4,10,7,5] [] [] t219280 = true := by
  decide +kernel
def t219279 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t219279_ok : checkTreeNode 11 72 14 [2,6,3,0,1,0,4,10,7,5] [13] [] t219279 = true := by
  decide +kernel
def t219193 : CertTree := (.branch false t225317 [(2,t225318),(5,t225319)])
theorem t219193_ok : checkTreeNode 11 72 14 [2,3,0,9,1,0,8,4,7,6] [] [] t219193 = true := by
  dsimp only [t219193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225317_ok,t225318_ok,t225319_ok]
  decide +kernel
def t219192 : CertTree := (.conflictDup 4 6 8 10)
theorem t219192_ok : checkTreeNode 11 72 14 [2,3,0,9,1,13,7,4,8,6] [] [] t219192 = true := by
  decide +kernel
def t219191 : CertTree := (.conflictDup 0 3 7 10)
theorem t219191_ok : checkTreeNode 11 72 14 [2,3,13,9,1,0,7,4,8,6] [] [] t219191 = true := by
  decide +kernel
def t219190 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219190_ok : checkTreeNode 11 72 14 [2,3,0,9,1,0,7,4,8,6] [13] [] t219190 = true := by
  decide +kernel
def t219189 : CertTree := (.branch false t225315 [(2,t225316)])
theorem t219189_ok : checkTreeNode 11 72 14 [2,3,0,7,1,10,12,4,9,6] [] [] t219189 = true := by
  dsimp only [t219189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225315_ok,t225316_ok]
  decide +kernel
def t219188 : CertTree := (.conflictDup 6 8 8 10)
theorem t219188_ok : checkTreeNode 11 72 14 [2,3,7,0,1,8,13,4,11,6] [] [] t219188 = true := by
  decide +kernel
def t219187 : CertTree := (.conflictDup 2 5 7 10)
theorem t219187_ok : checkTreeNode 11 72 14 [2,3,7,13,1,8,0,4,11,6] [] [] t219187 = true := by
  decide +kernel
def t219186 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t219186_ok : checkTreeNode 11 72 14 [2,3,7,0,1,8,0,4,11,6] [13] [] t219186 = true := by
  decide +kernel
def t219185 : CertTree := (.branch false t225312 [(2,t225313),(6,t225314)])
theorem t219185_ok : checkTreeNode 11 72 14 [2,3,0,11,1,8,0,4,6,7] [] [] t219185 = true := by
  dsimp only [t219185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225312_ok,t225313_ok,t225314_ok]
  decide +kernel
def t219184 : CertTree := (.branch false t225309 [(2,t225310),(6,t225311)])
theorem t219184_ok : checkTreeNode 11 72 14 [2,3,0,8,1,11,0,4,6,7] [] [] t219184 = true := by
  dsimp only [t219184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225309_ok,t225310_ok,t225311_ok]
  decide +kernel
def t205898 : CertTree := (.branch false t219279 [(3,t219280),(5,t219281)])
theorem t205898_ok : checkTreeNode 11 72 13 [2,6,3,0,1,0,4,10,7,5] [] [] t205898 = true := by
  dsimp only [t205898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219279_ok,t219280_ok,t219281_ok]
  decide +kernel
def t205738 : CertTree := (.advance 8 10 t219193)
theorem t205738_ok : checkTreeNode 11 72 13 [2,3,0,9,1,0,8,4,7,6] [] [] t205738 = true := by
  dsimp only [t205738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219193_ok]
  decide +kernel
def t205737 : CertTree := (.conflictDup 4 6 8 10)
theorem t205737_ok : checkTreeNode 11 72 13 [2,3,0,8,1,12,10,4,7,6] [] [] t205737 = true := by
  decide +kernel
def t205736 : CertTree := (.conflictDup 0 3 7 10)
theorem t205736_ok : checkTreeNode 11 72 13 [2,3,12,8,1,0,10,4,7,6] [] [] t205736 = true := by
  decide +kernel
def t205735 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205735_ok : checkTreeNode 11 72 13 [2,3,0,8,1,0,10,4,7,6] [12] [] t205735 = true := by
  decide +kernel
def t205734 : CertTree := (.branch false t219190 [(2,t219191),(5,t219192)])
theorem t205734_ok : checkTreeNode 11 72 13 [2,3,0,9,1,0,7,4,8,6] [] [] t205734 = true := by
  dsimp only [t205734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219190_ok,t219191_ok,t219192_ok]
  decide +kernel
def t205733 : CertTree := (.conflictDup 5 7 7 10)
theorem t205733_ok : checkTreeNode 11 72 13 [2,3,0,10,1,7,12,4,9,6] [] [] t205733 = true := by
  decide +kernel
def t205732 : CertTree := (.conflictDup 1 3 8 10)
theorem t205732_ok : checkTreeNode 11 72 13 [2,3,12,10,1,7,0,4,9,6] [] [] t205732 = true := by
  decide +kernel
def t205731 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t205731_ok : checkTreeNode 11 72 13 [2,3,0,10,1,7,0,4,9,6] [12] [] t205731 = true := by
  decide +kernel
def t205730 : CertTree := (.advance 7 9 t219189)
theorem t205730_ok : checkTreeNode 11 72 13 [2,3,0,7,1,10,12,4,9,6] [] [] t205730 = true := by
  dsimp only [t205730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219189_ok]
  decide +kernel
def t205729 : CertTree := (.conflictDup 1 3 8 10)
theorem t205729_ok : checkTreeNode 11 72 13 [2,3,12,7,1,10,0,4,9,6] [] [] t205729 = true := by
  decide +kernel
def t205728 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t205728_ok : checkTreeNode 11 72 13 [2,3,0,7,1,10,0,4,9,6] [12] [] t205728 = true := by
  decide +kernel
def t205727 : CertTree := (.branch false t219186 [(3,t219187),(6,t219188)])
theorem t205727_ok : checkTreeNode 11 72 13 [2,3,7,0,1,8,0,4,11,6] [] [] t205727 = true := by
  dsimp only [t205727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219186_ok,t219187_ok,t219188_ok]
  decide +kernel
def t205726 : CertTree := (.advance 8 10 t219185)
theorem t205726_ok : checkTreeNode 11 72 13 [2,3,0,11,1,8,0,4,6,7] [] [] t205726 = true := by
  dsimp only [t205726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219185_ok]
  decide +kernel
def t205725 : CertTree := (.conflictDup 4 6 8 10)
theorem t205725_ok : checkTreeNode 11 72 13 [2,3,0,8,1,12,11,4,6,7] [] [] t205725 = true := by
  decide +kernel
def t205724 : CertTree := (.conflictDup 0 3 7 10)
theorem t205724_ok : checkTreeNode 11 72 13 [2,3,12,8,1,0,11,4,6,7] [] [] t205724 = true := by
  decide +kernel
def t205723 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205723_ok : checkTreeNode 11 72 13 [2,3,0,8,1,0,11,4,6,7] [12] [] t205723 = true := by
  decide +kernel
def t205722 : CertTree := (.advance 8 10 t219184)
theorem t205722_ok : checkTreeNode 11 72 13 [2,3,0,8,1,11,0,4,6,7] [] [] t205722 = true := by
  dsimp only [t205722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219184_ok]
  decide +kernel
def t181081 : CertTree := (.advance 8 10 t205898)
theorem t181081_ok : checkTreeNode 11 72 12 [2,6,3,0,1,0,4,10,7,5] [] [] t181081 = true := by
  dsimp only [t181081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205898_ok]
  decide +kernel
def t181080 : CertTree := (.conflictDup 6 8 8 10)
theorem t181080_ok : checkTreeNode 11 72 12 [2,5,3,0,1,0,4,11,9,6] [] [] t181080 = true := by
  decide +kernel
def t181079 : CertTree := (.conflictDup 5 7 8 10)
theorem t181079_ok : checkTreeNode 11 72 12 [2,5,3,0,1,11,4,0,9,6] [] [] t181079 = true := by
  decide +kernel
def t181078 : CertTree := (.conflictDup 2 5 8 10)
theorem t181078_ok : checkTreeNode 11 72 12 [2,5,3,11,1,0,4,0,9,6] [] [] t181078 = true := by
  decide +kernel
def t181077 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t181077_ok : checkTreeNode 11 72 12 [2,5,3,0,1,0,4,0,9,6] [11] [] t181077 = true := by
  decide +kernel
def t180862 : CertTree := (.advance 6 8 t205738)
theorem t180862_ok : checkTreeNode 11 72 12 [2,3,0,9,1,0,8,4,7,6] [] [] t180862 = true := by
  dsimp only [t180862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205738_ok]
  decide +kernel
def t180861 : CertTree := (.branch false t205735 [(2,t205736),(5,t205737)])
theorem t180861_ok : checkTreeNode 11 72 12 [2,3,0,8,1,0,10,4,7,6] [] [] t180861 = true := by
  dsimp only [t180861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205735_ok,t205736_ok,t205737_ok]
  decide +kernel
def t180860 : CertTree := (.advance 7 9 t205734)
theorem t180860_ok : checkTreeNode 11 72 12 [2,3,0,9,1,0,7,4,8,6] [] [] t180860 = true := by
  dsimp only [t180860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205734_ok]
  decide +kernel
def t180859 : CertTree := (.branch false t205731 [(2,t205732),(6,t205733)])
theorem t180859_ok : checkTreeNode 11 72 12 [2,3,0,10,1,7,0,4,9,6] [] [] t180859 = true := by
  dsimp only [t180859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205731_ok,t205732_ok,t205733_ok]
  decide +kernel
def t180858 : CertTree := (.conflictDup 3 6 7 10)
theorem t180858_ok : checkTreeNode 11 72 12 [2,3,0,7,1,11,10,4,9,6] [] [] t180858 = true := by
  decide +kernel
def t180857 : CertTree := (.conflictDup 2 5 7 10)
theorem t180857_ok : checkTreeNode 11 72 12 [2,3,11,7,1,0,10,4,9,6] [] [] t180857 = true := by
  decide +kernel
def t180856 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180856_ok : checkTreeNode 11 72 12 [2,3,0,7,1,0,10,4,9,6] [11] [] t180856 = true := by
  decide +kernel
def t180855 : CertTree := (.branch false t205728 [(2,t205729),(6,t205730)])
theorem t180855_ok : checkTreeNode 11 72 12 [2,3,0,7,1,10,0,4,9,6] [] [] t180855 = true := by
  dsimp only [t180855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205728_ok,t205729_ok,t205730_ok]
  decide +kernel
def t180854 : CertTree := (.advance 0 3 t205727)
theorem t180854_ok : checkTreeNode 11 72 12 [2,3,7,0,1,8,0,4,11,6] [] [] t180854 = true := by
  dsimp only [t180854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205727_ok]
  decide +kernel
def t180853 : CertTree := (.dual 10000 [(1111,p 0xa94940949c68a41852082902),(4445,p 0x4a52)] [])
theorem t180853_ok : checkTreeNode 11 72 12 [2,3,7,0,1,8,11,4,0,6] [] [] t180853 = true := by
  decide +kernel
def t180852 : CertTree := (.conflictDup 0 3 3 5)
theorem t180852_ok : checkTreeNode 11 72 12 [2,3,7,11,1,8,0,4,0,6] [] [] t180852 = true := by
  decide +kernel
def t180851 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t180851_ok : checkTreeNode 11 72 12 [2,3,7,0,1,8,0,4,0,6] [11] [] t180851 = true := by
  decide +kernel
def t180850 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t180850_ok : checkTreeNode 11 72 12 [2,3,0,0,1,8,11,4,6,7] [] [] t180850 = true := by
  decide +kernel
def t180849 : CertTree := (.advance 3 5 t205726)
theorem t180849_ok : checkTreeNode 11 72 12 [2,3,0,11,1,8,0,4,6,7] [] [] t180849 = true := by
  dsimp only [t180849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205726_ok]
  decide +kernel
def t180848 : CertTree := (.dual 2 [(1,p 0x839c2908)] [])
theorem t180848_ok : checkTreeNode 11 72 12 [2,3,11,0,1,8,0,4,6,7] [] [] t180848 = true := by
  decide +kernel
def t180847 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t180847_ok : checkTreeNode 11 72 12 [2,3,0,0,1,8,0,4,6,7] [11] [] t180847 = true := by
  decide +kernel
def t180846 : CertTree := (.branch false t205723 [(2,t205724),(5,t205725)])
theorem t180846_ok : checkTreeNode 11 72 12 [2,3,0,8,1,0,11,4,6,7] [] [] t180846 = true := by
  dsimp only [t180846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205723_ok,t205724_ok,t205725_ok]
  decide +kernel
def t180845 : CertTree := (.advance 4 6 t205722)
theorem t180845_ok : checkTreeNode 11 72 12 [2,3,0,8,1,11,0,4,6,7] [] [] t180845 = true := by
  dsimp only [t180845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205722_ok]
  decide +kernel
def t180844 : CertTree := (.dual 10001 [(667,p 0x154483143188),(666,p 0x99e398a),(1334,p 0x79a318a)] [])
theorem t180844_ok : checkTreeNode 11 72 12 [2,3,11,8,1,0,0,4,6,7] [] [] t180844 = true := by
  decide +kernel
def t180843 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t180843_ok : checkTreeNode 11 72 12 [2,3,0,8,1,0,0,4,6,7] [11] [] t180843 = true := by
  decide +kernel
def t147446 : CertTree := (.advance 0 3 t181081)
theorem t147446_ok : checkTreeNode 11 72 11 [2,6,3,0,1,0,4,10,7,5] [] [] t147446 = true := by
  dsimp only [t147446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181081_ok]
  decide +kernel
def t147445 : CertTree := (.conflictDup 0 3 4 6)
theorem t147445_ok : checkTreeNode 11 72 11 [2,6,3,0,1,10,4,0,7,5] [] [] t147445 = true := by
  decide +kernel
def t147444 : CertTree := (.conflictDup 0 3 3 5)
theorem t147444_ok : checkTreeNode 11 72 11 [2,6,3,10,1,0,4,0,7,5] [] [] t147444 = true := by
  decide +kernel
def t147443 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t147443_ok : checkTreeNode 11 72 11 [2,6,3,0,1,0,4,0,7,5] [10] [] t147443 = true := by
  decide +kernel
def t147442 : CertTree := (.dual 4 [(1,p 0xf1cc5162906)] [])
theorem t147442_ok : checkTreeNode 11 72 11 [2,6,3,0,1,0,4,10,5,7] [] [] t147442 = true := by
  decide +kernel
def t147441 : CertTree := (.conflictDup 0 3 4 6)
theorem t147441_ok : checkTreeNode 11 72 11 [2,6,3,0,1,10,4,0,5,7] [] [] t147441 = true := by
  decide +kernel
def t147440 : CertTree := (.conflictDup 0 3 3 5)
theorem t147440_ok : checkTreeNode 11 72 11 [2,6,3,10,1,0,4,0,5,7] [] [] t147440 = true := by
  decide +kernel
def t147439 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t147439_ok : checkTreeNode 11 72 11 [2,6,3,0,1,0,4,0,5,7] [10] [] t147439 = true := by
  decide +kernel
def t147438 : CertTree := (.branch false t181077 [(3,t181078),(5,t181079),(7,t181080)])
theorem t147438_ok : checkTreeNode 11 72 11 [2,5,3,0,1,0,4,0,9,6] [] [] t147438 = true := by
  dsimp only [t147438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181077_ok,t181078_ok,t181079_ok,t181080_ok]
  decide +kernel
def t147227 : CertTree := (.advance 7 9 t180862)
theorem t147227_ok : checkTreeNode 11 72 11 [2,3,0,9,1,0,8,4,7,6] [] [] t147227 = true := by
  dsimp only [t147227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180862_ok]
  decide +kernel
def t147226 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t147226_ok : checkTreeNode 11 72 11 [2,3,0,0,1,8,10,4,7,6] [] [] t147226 = true := by
  decide +kernel
def t147225 : CertTree := (.conflictDup 3 5 7 9)
theorem t147225_ok : checkTreeNode 11 72 11 [2,3,0,10,1,8,0,4,7,6] [] [] t147225 = true := by
  decide +kernel
def t147224 : CertTree := (.conflictDup 1 3 8 10)
theorem t147224_ok : checkTreeNode 11 72 11 [2,3,10,0,1,8,0,4,7,6] [] [] t147224 = true := by
  decide +kernel
def t147223 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t147223_ok : checkTreeNode 11 72 11 [2,3,0,0,1,8,0,4,7,6] [10] [] t147223 = true := by
  decide +kernel
def t147222 : CertTree := (.advance 7 9 t180861)
theorem t147222_ok : checkTreeNode 11 72 11 [2,3,0,8,1,0,10,4,7,6] [] [] t147222 = true := by
  dsimp only [t147222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180861_ok]
  decide +kernel
def t147221 : CertTree := (.conflictDup 4 6 7 9)
theorem t147221_ok : checkTreeNode 11 72 11 [2,3,0,8,1,10,0,4,7,6] [] [] t147221 = true := by
  decide +kernel
def t147220 : CertTree := (.conflictDup 1 3 8 10)
theorem t147220_ok : checkTreeNode 11 72 11 [2,3,10,8,1,0,0,4,7,6] [] [] t147220 = true := by
  decide +kernel
def t147219 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t147219_ok : checkTreeNode 11 72 11 [2,3,0,8,1,0,0,4,7,6] [10] [] t147219 = true := by
  decide +kernel
def t147218 : CertTree := (.advance 6 8 t180860)
theorem t147218_ok : checkTreeNode 11 72 11 [2,3,0,9,1,0,7,4,8,6] [] [] t147218 = true := by
  dsimp only [t147218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180860_ok]
  decide +kernel
def t147217 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t147217_ok : checkTreeNode 11 72 11 [2,3,0,0,1,7,10,4,9,6] [] [] t147217 = true := by
  decide +kernel
def t147216 : CertTree := (.advance 3 5 t180859)
theorem t147216_ok : checkTreeNode 11 72 11 [2,3,0,10,1,7,0,4,9,6] [] [] t147216 = true := by
  dsimp only [t147216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180859_ok]
  decide +kernel
def t147215 : CertTree := (.conflictDup 0 3 8 10)
theorem t147215_ok : checkTreeNode 11 72 11 [2,3,10,0,1,7,0,4,9,6] [] [] t147215 = true := by
  decide +kernel
def t147214 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t147214_ok : checkTreeNode 11 72 11 [2,3,0,0,1,7,0,4,9,6] [10] [] t147214 = true := by
  decide +kernel
def t147213 : CertTree := (.conflictDup 0 3 7 9)
theorem t147213_ok : checkTreeNode 11 72 11 [2,3,9,0,1,7,0,4,10,6] [] [] t147213 = true := by
  decide +kernel
def t147212 : CertTree := (.conflictDup 0 3 6 8)
theorem t147212_ok : checkTreeNode 11 72 11 [2,3,9,0,1,7,10,4,0,6] [] [] t147212 = true := by
  decide +kernel
def t147211 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t147211_ok : checkTreeNode 11 72 11 [2,3,9,10,1,7,0,4,0,6] [] [] t147211 = true := by
  decide +kernel
def t147210 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t147210_ok : checkTreeNode 11 72 11 [2,3,9,0,1,7,0,4,0,6] [10] [] t147210 = true := by
  decide +kernel
def t147209 : CertTree := (.branch false t180856 [(2,t180857),(5,t180858)])
theorem t147209_ok : checkTreeNode 11 72 11 [2,3,0,7,1,0,10,4,9,6] [] [] t147209 = true := by
  dsimp only [t147209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180856_ok,t180857_ok,t180858_ok]
  decide +kernel
def t147208 : CertTree := (.advance 4 6 t180855)
theorem t147208_ok : checkTreeNode 11 72 11 [2,3,0,7,1,10,0,4,9,6] [] [] t147208 = true := by
  dsimp only [t147208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180855_ok]
  decide +kernel
def t147207 : CertTree := (.conflictDup 0 3 8 10)
theorem t147207_ok : checkTreeNode 11 72 11 [2,3,10,7,1,0,0,4,9,6] [] [] t147207 = true := by
  decide +kernel
def t147206 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t147206_ok : checkTreeNode 11 72 11 [2,3,0,7,1,0,0,4,9,6] [10] [] t147206 = true := by
  decide +kernel
def t147205 : CertTree := (.branch false t180851 [(3,t180852),(6,t180853),(8,t180854)])
theorem t147205_ok : checkTreeNode 11 72 11 [2,3,7,0,1,8,0,4,0,6] [] [] t147205 = true := by
  dsimp only [t147205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180851_ok,t180852_ok,t180853_ok,t180854_ok]
  decide +kernel
def t147204 : CertTree := (.branch false t180847 [(2,t180848),(3,t180849),(6,t180850)])
theorem t147204_ok : checkTreeNode 11 72 11 [2,3,0,0,1,8,0,4,6,7] [] [] t147204 = true := by
  dsimp only [t147204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180847_ok,t180848_ok,t180849_ok,t180850_ok]
  decide +kernel
def t147203 : CertTree := (.branch false t180843 [(2,t180844),(5,t180845),(6,t180846)])
theorem t147203_ok : checkTreeNode 11 72 11 [2,3,0,8,1,0,0,4,6,7] [] [] t147203 = true := by
  dsimp only [t147203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180843_ok,t180844_ok,t180845_ok,t180846_ok]
  decide +kernel
def t108143 : CertTree := (.branch false t147443 [(3,t147444),(5,t147445),(7,t147446)])
theorem t108143_ok : checkTreeNode 11 72 10 [2,6,3,0,1,0,4,0,7,5] [] [] t108143 = true := by
  dsimp only [t108143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147443_ok,t147444_ok,t147445_ok,t147446_ok]
  decide +kernel
def t108142 : CertTree := (.branch false t147439 [(3,t147440),(5,t147441),(7,t147442)])
theorem t108142_ok : checkTreeNode 11 72 10 [2,6,3,0,1,0,4,0,5,7] [] [] t108142 = true := by
  dsimp only [t108142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147439_ok,t147440_ok,t147441_ok,t147442_ok]
  decide +kernel
def t108141 : CertTree := (.advance 0 3 t147438)
theorem t108141_ok : checkTreeNode 11 72 10 [2,5,3,0,1,0,4,0,9,6] [] [] t108141 = true := by
  dsimp only [t108141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147438_ok]
  decide +kernel
def t108140 : CertTree := (.dual 10001 [(1111,p 0x54a4a0524e44831468a41852082902),(556,p 0x25291e398a),(2777,p 0x4a52)] [])
theorem t108140_ok : checkTreeNode 11 72 10 [2,5,3,0,1,0,4,9,0,6] [] [] t108140 = true := by
  decide +kernel
def t108139 : CertTree := (.conflictDup 0 3 4 6)
theorem t108139_ok : checkTreeNode 11 72 10 [2,5,3,0,1,9,4,0,0,6] [] [] t108139 = true := by
  decide +kernel
def t108138 : CertTree := (.conflictDup 0 3 3 5)
theorem t108138_ok : checkTreeNode 11 72 10 [2,5,3,9,1,0,4,0,0,6] [] [] t108138 = true := by
  decide +kernel
def t108137 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t108137_ok : checkTreeNode 11 72 10 [2,5,3,0,1,0,4,0,0,6] [9] [] t108137 = true := by
  decide +kernel
def t107951 : CertTree := (.conflictDup 5 7 7 10)
theorem t107951_ok : checkTreeNode 11 72 10 [2,3,0,0,1,9,8,4,7,6] [] [] t107951 = true := by
  decide +kernel
def t107950 : CertTree := (.advance 3 5 t147227)
theorem t107950_ok : checkTreeNode 11 72 10 [2,3,0,9,1,0,8,4,7,6] [] [] t107950 = true := by
  dsimp only [t107950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147227_ok]
  decide +kernel
def t107949 : CertTree := (.conflictDup 1 3 6 8)
theorem t107949_ok : checkTreeNode 11 72 10 [2,3,9,0,1,0,8,4,7,6] [] [] t107949 = true := by
  decide +kernel
def t107948 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t107948_ok : checkTreeNode 11 72 10 [2,3,0,0,1,0,8,4,7,6] [9] [] t107948 = true := by
  decide +kernel
def t107947 : CertTree := (.branch false t147223 [(2,t147224),(3,t147225),(6,t147226)])
theorem t107947_ok : checkTreeNode 11 72 10 [2,3,0,0,1,8,0,4,7,6] [] [] t107947 = true := by
  dsimp only [t107947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147223_ok,t147224_ok,t147225_ok,t147226_ok]
  decide +kernel
def t107946 : CertTree := (.branch false t147219 [(2,t147220),(5,t147221),(6,t147222)])
theorem t107946_ok : checkTreeNode 11 72 10 [2,3,0,8,1,0,0,4,7,6] [] [] t107946 = true := by
  dsimp only [t107946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147219_ok,t147220_ok,t147221_ok,t147222_ok]
  decide +kernel
def t107945 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t107945_ok : checkTreeNode 11 72 10 [2,3,0,0,1,9,7,4,8,6] [] [] t107945 = true := by
  decide +kernel
def t107944 : CertTree := (.advance 3 5 t147218)
theorem t107944_ok : checkTreeNode 11 72 10 [2,3,0,9,1,0,7,4,8,6] [] [] t107944 = true := by
  dsimp only [t107944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147218_ok]
  decide +kernel
def t107943 : CertTree := (.conflictDup 0 3 8 10)
theorem t107943_ok : checkTreeNode 11 72 10 [2,3,9,0,1,0,7,4,8,6] [] [] t107943 = true := by
  decide +kernel
def t107942 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t107942_ok : checkTreeNode 11 72 10 [2,3,0,0,1,0,7,4,8,6] [9] [] t107942 = true := by
  decide +kernel
def t107941 : CertTree := (.branch false t147214 [(2,t147215),(3,t147216),(6,t147217)])
theorem t107941_ok : checkTreeNode 11 72 10 [2,3,0,0,1,7,0,4,9,6] [] [] t107941 = true := by
  dsimp only [t107941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147214_ok,t147215_ok,t147216_ok,t147217_ok]
  decide +kernel
def t107940 : CertTree := (.dual 10005 [(556,p 0x54a4a0524e292614928f34618830c2),(555,p 0xa94940d1c318818c2),(556,p 0xa94940b1c318818c2)] [])
theorem t107940_ok : checkTreeNode 11 72 10 [2,3,0,0,1,7,9,4,0,6] [] [] t107940 = true := by
  decide +kernel
def t107939 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730939441c834618830c2),(3334,p 0x4a52)] [])
theorem t107939_ok : checkTreeNode 11 72 10 [2,3,0,9,1,7,0,4,0,6] [] [] t107939 = true := by
  decide +kernel
def t107938 : CertTree := (.branch false t147210 [(3,t147211),(6,t147212),(8,t147213)])
theorem t107938_ok : checkTreeNode 11 72 10 [2,3,9,0,1,7,0,4,0,6] [] [] t107938 = true := by
  dsimp only [t107938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147210_ok,t147211_ok,t147212_ok,t147213_ok]
  decide +kernel
def t107937 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t107937_ok : checkTreeNode 11 72 10 [2,3,0,0,1,7,0,4,0,6] [9] [] t107937 = true := by
  decide +kernel
def t107936 : CertTree := (.branch false t147206 [(2,t147207),(5,t147208),(6,t147209)])
theorem t107936_ok : checkTreeNode 11 72 10 [2,3,0,7,1,0,0,4,9,6] [] [] t107936 = true := by
  dsimp only [t107936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147206_ok,t147207_ok,t147208_ok,t147209_ok]
  decide +kernel
def t107935 : CertTree := (.dual 28 [(1,p 0x54a4a0524e4c9314418834518828c2),(2,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t107935_ok : checkTreeNode 11 72 10 [2,3,0,7,1,0,9,4,0,6] [] [] t107935 = true := by
  decide +kernel
def t107934 : CertTree := (.dual 10000 [(455,p 0x54a4a0a92730839441c834618830c2),(454,p 0x54a4a0a92730839441c834518828c2)] [])
theorem t107934_ok : checkTreeNode 11 72 10 [2,3,0,7,1,9,0,4,0,6] [] [] t107934 = true := by
  decide +kernel
def t107933 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t107933_ok : checkTreeNode 11 72 10 [2,3,9,7,1,0,0,4,0,6] [] [] t107933 = true := by
  decide +kernel
def t107932 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t107932_ok : checkTreeNode 11 72 10 [2,3,0,7,1,0,0,4,0,6] [9] [] t107932 = true := by
  decide +kernel
def t107931 : CertTree := (.advance 1 3 t147205)
theorem t107931_ok : checkTreeNode 11 72 10 [2,3,7,0,1,8,0,4,0,6] [] [] t107931 = true := by
  dsimp only [t107931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147205_ok]
  decide +kernel
def t107930 : CertTree := (.conflictDup 5 7 7 10)
theorem t107930_ok : checkTreeNode 11 72 10 [2,3,0,0,1,9,8,4,6,7] [] [] t107930 = true := by
  decide +kernel
def t107929 : CertTree := (.conflictDup 3 5 7 9)
theorem t107929_ok : checkTreeNode 11 72 10 [2,3,0,9,1,0,8,4,6,7] [] [] t107929 = true := by
  decide +kernel
def t107928 : CertTree := (.conflictDup 1 3 6 8)
theorem t107928_ok : checkTreeNode 11 72 10 [2,3,9,0,1,0,8,4,6,7] [] [] t107928 = true := by
  decide +kernel
def t107927 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t107927_ok : checkTreeNode 11 72 10 [2,3,0,0,1,0,8,4,6,7] [9] [] t107927 = true := by
  decide +kernel
def t107926 : CertTree := (.advance 7 9 t147204)
theorem t107926_ok : checkTreeNode 11 72 10 [2,3,0,0,1,8,0,4,6,7] [] [] t107926 = true := by
  dsimp only [t107926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147204_ok]
  decide +kernel
def t107925 : CertTree := (.advance 7 9 t147203)
theorem t107925_ok : checkTreeNode 11 72 10 [2,3,0,8,1,0,0,4,6,7] [] [] t107925 = true := by
  dsimp only [t107925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147203_ok]
  decide +kernel
def t107924 : CertTree := (.conflictDup 5 7 8 10)
theorem t107924_ok : checkTreeNode 11 72 10 [2,3,0,0,1,9,6,4,8,7] [] [] t107924 = true := by
  decide +kernel
def t107923 : CertTree := (.conflictDup 3 5 6 8)
theorem t107923_ok : checkTreeNode 11 72 10 [2,3,0,9,1,0,6,4,8,7] [] [] t107923 = true := by
  decide +kernel
def t107922 : CertTree := (.conflictDup 1 3 7 9)
theorem t107922_ok : checkTreeNode 11 72 10 [2,3,9,0,1,0,6,4,8,7] [] [] t107922 = true := by
  decide +kernel
def t107921 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t107921_ok : checkTreeNode 11 72 10 [2,3,0,0,1,0,6,4,8,7] [9] [] t107921 = true := by
  decide +kernel
def t68648 : CertTree := (.conflictDup 0 3 6 8)
theorem t68648_ok : checkTreeNode 11 72 9 [2,7,3,0,1,0,4,8,6,5] [] [] t68648 = true := by
  decide +kernel
def t68647 : CertTree := (.conflictDup 0 3 5 7)
theorem t68647_ok : checkTreeNode 11 72 9 [2,7,3,0,1,8,4,0,6,5] [] [] t68647 = true := by
  decide +kernel
def t68646 : CertTree := (.conflictDup 2 4 8 10)
theorem t68646_ok : checkTreeNode 11 72 9 [2,7,3,8,1,0,4,0,6,5] [] [] t68646 = true := by
  decide +kernel
def t68645 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t68645_ok : checkTreeNode 11 72 9 [2,7,3,0,1,0,4,0,6,5] [8] [] t68645 = true := by
  decide +kernel
def t68644 : CertTree := (.advance 1 3 t108143)
theorem t68644_ok : checkTreeNode 11 72 9 [2,6,3,0,1,0,4,0,7,5] [] [] t68644 = true := by
  dsimp only [t68644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108143_ok]
  decide +kernel
def t68643 : CertTree := (.conflictDup 0 3 6 8)
theorem t68643_ok : checkTreeNode 11 72 9 [2,7,3,0,1,0,4,8,5,6] [] [] t68643 = true := by
  decide +kernel
def t68642 : CertTree := (.conflictDup 0 3 5 7)
theorem t68642_ok : checkTreeNode 11 72 9 [2,7,3,0,1,8,4,0,5,6] [] [] t68642 = true := by
  decide +kernel
def t68641 : CertTree := (.conflictDup 2 4 8 10)
theorem t68641_ok : checkTreeNode 11 72 9 [2,7,3,8,1,0,4,0,5,6] [] [] t68641 = true := by
  decide +kernel
def t68640 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t68640_ok : checkTreeNode 11 72 9 [2,7,3,0,1,0,4,0,5,6] [8] [] t68640 = true := by
  decide +kernel
def t68639 : CertTree := (.advance 1 3 t108142)
theorem t68639_ok : checkTreeNode 11 72 9 [2,6,3,0,1,0,4,0,5,7] [] [] t68639 = true := by
  dsimp only [t68639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108142_ok]
  decide +kernel
def t68638 : CertTree := (.branch false t108137 [(3,t108138),(5,t108139),(7,t108140),(8,t108141)])
theorem t68638_ok : checkTreeNode 11 72 9 [2,5,3,0,1,0,4,0,0,6] [] [] t68638 = true := by
  dsimp only [t68638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108137_ok,t108138_ok,t108139_ok,t108140_ok,t108141_ok]
  decide +kernel
def t68514 : CertTree := (.branch false t107948 [(2,t107949),(3,t107950),(5,t107951)])
theorem t68514_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,8,4,7,6] [] [] t68514 = true := by
  dsimp only [t68514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107948_ok,t107949_ok,t107950_ok,t107951_ok]
  decide +kernel
def t68513 : CertTree := (.advance 4 6 t107947)
theorem t68513_ok : checkTreeNode 11 72 9 [2,3,0,0,1,8,0,4,7,6] [] [] t68513 = true := by
  dsimp only [t68513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107947_ok]
  decide +kernel
def t68512 : CertTree := (.advance 3 5 t107946)
theorem t68512_ok : checkTreeNode 11 72 9 [2,3,0,8,1,0,0,4,7,6] [] [] t68512 = true := by
  dsimp only [t68512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107946_ok]
  decide +kernel
def t68511 : CertTree := (.conflictDup 0 3 8 10)
theorem t68511_ok : checkTreeNode 11 72 9 [2,3,8,0,1,0,0,4,7,6] [] [] t68511 = true := by
  decide +kernel
def t68510 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t68510_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,0,4,7,6] [8] [] t68510 = true := by
  decide +kernel
def t68509 : CertTree := (.branch false t107942 [(2,t107943),(3,t107944),(5,t107945)])
theorem t68509_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,7,4,8,6] [] [] t68509 = true := by
  dsimp only [t68509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107942_ok,t107943_ok,t107944_ok,t107945_ok]
  decide +kernel
def t68508 : CertTree := (.dual 10005 [(556,p 0x54a4a0524e292614928f34618830c2),(555,p 0xa94940d1c318818c2),(556,p 0xa94940b1c318818c2)] [])
theorem t68508_ok : checkTreeNode 11 72 9 [2,3,0,0,1,8,7,4,0,6] [] [] t68508 = true := by
  decide +kernel
def t68507 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t68507_ok : checkTreeNode 11 72 9 [2,3,0,8,1,0,7,4,0,6] [] [] t68507 = true := by
  decide +kernel
def t68506 : CertTree := (.conflictDup 1 3 6 8)
theorem t68506_ok : checkTreeNode 11 72 9 [2,3,8,0,1,0,7,4,0,6] [] [] t68506 = true := by
  decide +kernel
def t68505 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t68505_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,7,4,0,6] [8] [] t68505 = true := by
  decide +kernel
def t68504 : CertTree := (.branch false t107937 [(2,t107938),(3,t107939),(6,t107940),(8,t107941)])
theorem t68504_ok : checkTreeNode 11 72 9 [2,3,0,0,1,7,0,4,0,6] [] [] t68504 = true := by
  dsimp only [t68504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107937_ok,t107938_ok,t107939_ok,t107940_ok,t107941_ok]
  decide +kernel
def t68503 : CertTree := (.branch false t107932 [(2,t107933),(5,t107934),(6,t107935),(8,t107936)])
theorem t68503_ok : checkTreeNode 11 72 9 [2,3,0,7,1,0,0,4,0,6] [] [] t68503 = true := by
  dsimp only [t68503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107932_ok,t107933_ok,t107934_ok,t107935_ok,t107936_ok]
  decide +kernel
def t68502 : CertTree := (.conflictDup 0 3 7 9)
theorem t68502_ok : checkTreeNode 11 72 9 [2,3,7,0,1,0,0,4,8,6] [] [] t68502 = true := by
  decide +kernel
def t68501 : CertTree := (.conflictDup 0 3 6 8)
theorem t68501_ok : checkTreeNode 11 72 9 [2,3,7,0,1,0,8,4,0,6] [] [] t68501 = true := by
  decide +kernel
def t68500 : CertTree := (.advance 4 6 t107931)
theorem t68500_ok : checkTreeNode 11 72 9 [2,3,7,0,1,8,0,4,0,6] [] [] t68500 = true := by
  dsimp only [t68500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107931_ok]
  decide +kernel
def t68499 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t68499_ok : checkTreeNode 11 72 9 [2,3,7,8,1,0,0,4,0,6] [] [] t68499 = true := by
  decide +kernel
def t68498 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t68498_ok : checkTreeNode 11 72 9 [2,3,7,0,1,0,0,4,0,6] [8] [] t68498 = true := by
  decide +kernel
def t68497 : CertTree := (.branch false t107927 [(2,t107928),(3,t107929),(5,t107930)])
theorem t68497_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,8,4,6,7] [] [] t68497 = true := by
  dsimp only [t68497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107927_ok,t107928_ok,t107929_ok,t107930_ok]
  decide +kernel
def t68496 : CertTree := (.advance 4 6 t107926)
theorem t68496_ok : checkTreeNode 11 72 9 [2,3,0,0,1,8,0,4,6,7] [] [] t68496 = true := by
  dsimp only [t68496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107926_ok]
  decide +kernel
def t68495 : CertTree := (.advance 3 5 t107925)
theorem t68495_ok : checkTreeNode 11 72 9 [2,3,0,8,1,0,0,4,6,7] [] [] t68495 = true := by
  dsimp only [t68495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107925_ok]
  decide +kernel
def t68494 : CertTree := (.conflictDup 0 3 8 10)
theorem t68494_ok : checkTreeNode 11 72 9 [2,3,8,0,1,0,0,4,6,7] [] [] t68494 = true := by
  decide +kernel
def t68493 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t68493_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,0,4,6,7] [8] [] t68493 = true := by
  decide +kernel
def t68492 : CertTree := (.branch false t107921 [(2,t107922),(3,t107923),(5,t107924)])
theorem t68492_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,6,4,8,7] [] [] t68492 = true := by
  dsimp only [t68492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107921_ok,t107922_ok,t107923_ok,t107924_ok]
  decide +kernel
def t68491 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t68491_ok : checkTreeNode 11 72 9 [2,3,0,0,1,8,6,4,0,7] [] [] t68491 = true := by
  decide +kernel
def t68490 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t68490_ok : checkTreeNode 11 72 9 [2,3,0,8,1,0,6,4,0,7] [] [] t68490 = true := by
  decide +kernel
def t68489 : CertTree := (.dual 11 [(1,p 0x54a4a0524e44831468a41852082902),(1,p 0x54a4a04a4e3c73142908)] [])
theorem t68489_ok : checkTreeNode 11 72 9 [2,3,8,0,1,0,6,4,0,7] [] [] t68489 = true := by
  decide +kernel
def t68488 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t68488_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,6,4,0,7] [8] [] t68488 = true := by
  decide +kernel
def t36944 : CertTree := (.conflictDup 6 8 8 10)
theorem t36944_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,4,7,6,5] [] [] t36944 = true := by
  decide +kernel
def t36943 : CertTree := (.conflictDup 5 7 8 10)
theorem t36943_ok : checkTreeNode 11 72 8 [2,0,3,0,1,7,4,0,6,5] [] [] t36943 = true := by
  decide +kernel
def t36942 : CertTree := (.conflictDup 2 5 8 10)
theorem t36942_ok : checkTreeNode 11 72 8 [2,0,3,7,1,0,4,0,6,5] [] [] t36942 = true := by
  decide +kernel
def t36941 : CertTree := (.branch false t68645 [(3,t68646),(5,t68647),(7,t68648)])
theorem t36941_ok : checkTreeNode 11 72 8 [2,7,3,0,1,0,4,0,6,5] [] [] t36941 = true := by
  dsimp only [t36941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68645_ok,t68646_ok,t68647_ok,t68648_ok]
  decide +kernel
def t36940 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t36940_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,4,0,6,5] [7] [] t36940 = true := by
  decide +kernel
def t36939 : CertTree := (.advance 0 2 t68644)
theorem t36939_ok : checkTreeNode 11 72 8 [2,6,3,0,1,0,4,0,7,5] [] [] t36939 = true := by
  dsimp only [t36939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68644_ok]
  decide +kernel
def t36938 : CertTree := (.conflictDup 0 3 6 8)
theorem t36938_ok : checkTreeNode 11 72 8 [2,6,3,0,1,0,4,7,0,5] [] [] t36938 = true := by
  decide +kernel
def t36937 : CertTree := (.conflictDup 0 3 5 7)
theorem t36937_ok : checkTreeNode 11 72 8 [2,6,3,0,1,7,4,0,0,5] [] [] t36937 = true := by
  decide +kernel
def t36936 : CertTree := (.conflictDup 0 2 3 5)
theorem t36936_ok : checkTreeNode 11 72 8 [2,6,3,7,1,0,4,0,0,5] [] [] t36936 = true := by
  decide +kernel
def t36935 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t36935_ok : checkTreeNode 11 72 8 [2,6,3,0,1,0,4,0,0,5] [7] [] t36935 = true := by
  decide +kernel
def t36934 : CertTree := (.conflictDup 6 8 8 10)
theorem t36934_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,4,7,5,6] [] [] t36934 = true := by
  decide +kernel
def t36933 : CertTree := (.conflictDup 5 7 8 10)
theorem t36933_ok : checkTreeNode 11 72 8 [2,0,3,0,1,7,4,0,5,6] [] [] t36933 = true := by
  decide +kernel
def t36932 : CertTree := (.conflictDup 2 5 8 10)
theorem t36932_ok : checkTreeNode 11 72 8 [2,0,3,7,1,0,4,0,5,6] [] [] t36932 = true := by
  decide +kernel
def t36931 : CertTree := (.branch false t68640 [(3,t68641),(5,t68642),(7,t68643)])
theorem t36931_ok : checkTreeNode 11 72 8 [2,7,3,0,1,0,4,0,5,6] [] [] t36931 = true := by
  dsimp only [t36931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68640_ok,t68641_ok,t68642_ok,t68643_ok]
  decide +kernel
def t36930 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t36930_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,4,0,5,6] [7] [] t36930 = true := by
  decide +kernel
def t36929 : CertTree := (.advance 0 2 t68639)
theorem t36929_ok : checkTreeNode 11 72 8 [2,6,3,0,1,0,4,0,5,7] [] [] t36929 = true := by
  dsimp only [t36929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68639_ok]
  decide +kernel
def t36928 : CertTree := (.conflictDup 0 3 6 8)
theorem t36928_ok : checkTreeNode 11 72 8 [2,6,3,0,1,0,4,7,5,0] [] [] t36928 = true := by
  decide +kernel
def t36927 : CertTree := (.conflictDup 0 3 5 7)
theorem t36927_ok : checkTreeNode 11 72 8 [2,6,3,0,1,7,4,0,5,0] [] [] t36927 = true := by
  decide +kernel
def t36926 : CertTree := (.conflictDup 0 2 3 5)
theorem t36926_ok : checkTreeNode 11 72 8 [2,6,3,7,1,0,4,0,5,0] [] [] t36926 = true := by
  decide +kernel
def t36925 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t36925_ok : checkTreeNode 11 72 8 [2,6,3,0,1,0,4,0,5,0] [7] [] t36925 = true := by
  decide +kernel
def t36924 : CertTree := (.advance 1 3 t68638)
theorem t36924_ok : checkTreeNode 11 72 8 [2,5,3,0,1,0,4,0,0,6] [] [] t36924 = true := by
  dsimp only [t36924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68638_ok]
  decide +kernel
def t36871 : CertTree := (.branch false t68510 [(2,t68511),(3,t68512),(5,t68513),(6,t68514)])
theorem t36871_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,0,4,7,6] [] [] t36871 = true := by
  dsimp only [t36871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68510_ok,t68511_ok,t68512_ok,t68513_ok,t68514_ok]
  decide +kernel
def t36870 : CertTree := (.branch false t68505 [(2,t68506),(3,t68507),(5,t68508),(8,t68509)])
theorem t36870_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,7,4,0,6] [] [] t36870 = true := by
  dsimp only [t36870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68505_ok,t68506_ok,t68507_ok,t68508_ok,t68509_ok]
  decide +kernel
def t36869 : CertTree := (.advance 4 6 t68504)
theorem t36869_ok : checkTreeNode 11 72 8 [2,3,0,0,1,7,0,4,0,6] [] [] t36869 = true := by
  dsimp only [t36869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68504_ok]
  decide +kernel
def t36868 : CertTree := (.advance 3 5 t68503)
theorem t36868_ok : checkTreeNode 11 72 8 [2,3,0,7,1,0,0,4,0,6] [] [] t36868 = true := by
  dsimp only [t36868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68503_ok]
  decide +kernel
def t36867 : CertTree := (.branch false t68498 [(3,t68499),(5,t68500),(6,t68501),(8,t68502)])
theorem t36867_ok : checkTreeNode 11 72 8 [2,3,7,0,1,0,0,4,0,6] [] [] t36867 = true := by
  dsimp only [t36867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68498_ok,t68499_ok,t68500_ok,t68501_ok,t68502_ok]
  decide +kernel
def t36866 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t36866_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,0,4,0,6] [7] [] t36866 = true := by
  decide +kernel
def t36865 : CertTree := (.branch false t68493 [(2,t68494),(3,t68495),(5,t68496),(6,t68497)])
theorem t36865_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,0,4,6,7] [] [] t36865 = true := by
  dsimp only [t36865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68493_ok,t68494_ok,t68495_ok,t68496_ok,t68497_ok]
  decide +kernel
def t36864 : CertTree := (.dual 9999 [(833,p 0x15294914a40a51c992628f2c518828c2),(834,p 0xa94a48a52068c628b1c318818c2)] [])
theorem t36864_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,7,4,6,0] [] [] t36864 = true := by
  decide +kernel
def t36863 : CertTree := (.dual 10 [(1,p 0x15294914a41524e612728d34518828c2),(6,p 0x5294)] [])
theorem t36863_ok : checkTreeNode 11 72 8 [2,3,0,0,1,7,0,4,6,0] [] [] t36863 = true := by
  decide +kernel
def t36862 : CertTree := (.dual 10000 [(230,p 0x15294914a4154c9314418834618830c2),(460,p 0x15294914a4154c931441882c518828c2),(344,p 0x15294914a4133c731431882c518828c2),(6207,p 0x5294)] [])
theorem t36862_ok : checkTreeNode 11 72 8 [2,3,0,7,1,0,0,4,6,0] [] [] t36862 = true := by
  decide +kernel
def t36861 : CertTree := (.conflictDup 1 3 7 9)
theorem t36861_ok : checkTreeNode 11 72 8 [2,3,7,0,1,0,0,4,6,0] [] [] t36861 = true := by
  decide +kernel
def t36860 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t36860_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,0,4,6,0] [7] [] t36860 = true := by
  decide +kernel
def t36859 : CertTree := (.branch false t68488 [(2,t68489),(3,t68490),(5,t68491),(8,t68492)])
theorem t36859_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,6,4,0,7] [] [] t36859 = true := by
  dsimp only [t36859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68488_ok,t68489_ok,t68490_ok,t68491_ok,t68492_ok]
  decide +kernel
def t36858 : CertTree := (.dual 9999 [(833,p 0x15294914a40a51c992628f2c518828c2),(834,p 0xa94a48a52068c628b1c318818c2)] [])
theorem t36858_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,6,4,7,0] [] [] t36858 = true := by
  decide +kernel
def t36857 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t36857_ok : checkTreeNode 11 72 8 [2,3,0,0,1,7,6,4,0,0] [] [] t36857 = true := by
  decide +kernel
def t36856 : CertTree := (.dual 9999 [(667,p 0x1554a4a0524e4c731439882c518820c2),(666,p 0x1554a4a0524e44731439882c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t36856_ok : checkTreeNode 11 72 8 [2,3,0,7,1,0,6,4,0,0] [] [] t36856 = true := by
  decide +kernel
def t36855 : CertTree := (.conflictDup 1 3 6 8)
theorem t36855_ok : checkTreeNode 11 72 8 [2,3,7,0,1,0,6,4,0,0] [] [] t36855 = true := by
  decide +kernel
def t36854 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t36854_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,6,4,0,0] [7] [] t36854 = true := by
  decide +kernel
def t17203 : CertTree := (.branch false t36940 [(1,t36941),(3,t36942),(5,t36943),(7,t36944)])
theorem t17203_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,4,0,6,5] [] [] t17203 = true := by
  dsimp only [t17203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36940_ok,t36941_ok,t36942_ok,t36943_ok,t36944_ok]
  decide +kernel
def t17202 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t17202_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,4,6,0,5] [] [] t17202 = true := by
  decide +kernel
def t17201 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1882),(385,p 0x5252)] [])
theorem t17201_ok : checkTreeNode 11 72 7 [2,0,3,0,1,6,4,0,0,5] [] [] t17201 = true := by
  decide +kernel
def t17200 : CertTree := (.dual 9 [(1,p 0x555290722418a20c4162882),(1,p 0x94a41084)] [])
theorem t17200_ok : checkTreeNode 11 72 7 [2,0,3,6,1,0,4,0,0,5] [] [] t17200 = true := by
  decide +kernel
def t17199 : CertTree := (.branch false t36935 [(3,t36936),(5,t36937),(7,t36938),(8,t36939)])
theorem t17199_ok : checkTreeNode 11 72 7 [2,6,3,0,1,0,4,0,0,5] [] [] t17199 = true := by
  dsimp only [t17199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36935_ok,t36936_ok,t36937_ok,t36938_ok,t36939_ok]
  decide +kernel
def t17198 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t17198_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,4,0,0,5] [6] [] t17198 = true := by
  decide +kernel
def t17197 : CertTree := (.branch false t36930 [(1,t36931),(3,t36932),(5,t36933),(7,t36934)])
theorem t17197_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,4,0,5,6] [] [] t17197 = true := by
  dsimp only [t17197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36930_ok,t36931_ok,t36932_ok,t36933_ok,t36934_ok]
  decide +kernel
def t17196 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t17196_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,4,6,5,0] [] [] t17196 = true := by
  decide +kernel
def t17195 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t17195_ok : checkTreeNode 11 72 7 [2,0,3,0,1,6,4,0,5,0] [] [] t17195 = true := by
  decide +kernel
def t17194 : CertTree := (.dual 9998 [(357,p 0x1529492a520e549314498818c3162882),(714,p 0xa94a495290722398a1cc4162882),(358,p 0x2a529221080a1082),(714,p 0xa5281084)] [])
theorem t17194_ok : checkTreeNode 11 72 7 [2,0,3,6,1,0,4,0,5,0] [] [] t17194 = true := by
  decide +kernel
def t17193 : CertTree := (.branch false t36925 [(3,t36926),(5,t36927),(7,t36928),(9,t36929)])
theorem t17193_ok : checkTreeNode 11 72 7 [2,6,3,0,1,0,4,0,5,0] [] [] t17193 = true := by
  dsimp only [t17193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36925_ok,t36926_ok,t36927_ok,t36928_ok,t36929_ok]
  decide +kernel
def t17192 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t17192_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,4,0,5,0] [6] [] t17192 = true := by
  decide +kernel
def t17191 : CertTree := (.advance 0 2 t36924)
theorem t17191_ok : checkTreeNode 11 72 7 [2,5,3,0,1,0,4,0,0,6] [] [] t17191 = true := by
  dsimp only [t17191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36924_ok]
  decide +kernel
def t17190 : CertTree := (.dual 10 [(1,p 0x1529492a520e4c931468c41852082902),(6,p 0x5294)] [])
theorem t17190_ok : checkTreeNode 11 72 7 [2,5,3,0,1,0,4,0,6,0] [] [] t17190 = true := by
  decide +kernel
def t17189 : CertTree := (.conflictDup 0 3 6 8)
theorem t17189_ok : checkTreeNode 11 72 7 [2,5,3,0,1,0,4,6,0,0] [] [] t17189 = true := by
  decide +kernel
def t17188 : CertTree := (.conflictDup 0 3 5 7)
theorem t17188_ok : checkTreeNode 11 72 7 [2,5,3,0,1,6,4,0,0,0] [] [] t17188 = true := by
  decide +kernel
def t17187 : CertTree := (.conflictDup 0 2 3 5)
theorem t17187_ok : checkTreeNode 11 72 7 [2,5,3,6,1,0,4,0,0,0] [] [] t17187 = true := by
  decide +kernel
def t17186 : CertTree := (.dual 30 [(1,p 0x2aaaa520e54831478c41852082902),(2,p 0x2aaaa520e44731468a41842082102),(2,p 0xaaa52103c63142908),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t17186_ok : checkTreeNode 11 72 7 [2,5,3,0,1,0,4,0,0,0] [6] [] t17186 = true := by
  decide +kernel
def t17171 : CertTree := (.branch false t36866 [(2,t36867),(3,t36868),(5,t36869),(6,t36870),(8,t36871)])
theorem t17171_ok : checkTreeNode 11 72 7 [2,3,0,0,1,0,0,4,0,6] [] [] t17171 = true := by
  dsimp only [t17171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36866_ok,t36867_ok,t36868_ok,t36869_ok,t36870_ok,t36871_ok]
  decide +kernel
def t17170 : CertTree := (.branch false t36860 [(2,t36861),(3,t36862),(5,t36863),(6,t36864),(9,t36865)])
theorem t17170_ok : checkTreeNode 11 72 7 [2,3,0,0,1,0,0,4,6,0] [] [] t17170 = true := by
  dsimp only [t17170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36860_ok,t36861_ok,t36862_ok,t36863_ok,t36864_ok,t36865_ok]
  decide +kernel
def t17169 : CertTree := (.branch false t36854 [(2,t36855),(3,t36856),(5,t36857),(8,t36858),(9,t36859)])
theorem t17169_ok : checkTreeNode 11 72 7 [2,3,0,0,1,0,6,4,0,0] [] [] t17169 = true := by
  dsimp only [t17169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36854_ok,t36855_ok,t36856_ok,t36857_ok,t36858_ok,t36859_ok]
  decide +kernel
def t17168 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614729134618830c2),(1429,p 0x5494a418c6),(4286,p 0x5294)] [])
theorem t17168_ok : checkTreeNode 11 72 7 [2,3,0,0,1,6,0,4,0,0] [] [] t17168 = true := by
  decide +kernel
def t17167 : CertTree := (.dual 10000 [(1111,p 0x2aa94941544831439882c518828c2),(3333,p 0x2a4a52),(2223,p 0x5294)] [])
theorem t17167_ok : checkTreeNode 11 72 7 [2,3,0,6,1,0,0,4,0,0] [] [] t17167 = true := by
  decide +kernel
def t17166 : CertTree := (.dual 10000 [(769,p 0x2aa94941544831468a41852082902),(1539,p 0x2aa9294113463142908),(769,p 0x5494a479a318a)] [])
theorem t17166_ok : checkTreeNode 11 72 7 [2,3,6,0,1,0,0,4,0,0] [] [] t17166 = true := by
  decide +kernel
def t17165 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f34518828c2),(2,p 0x55529282a88e628d2c418820c2),(2,p 0x55529281e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t17165_ok : checkTreeNode 11 72 7 [2,3,0,0,1,0,0,4,0,0] [6] [] t17165 = true := by
  decide +kernel
def t6072 : CertTree := (.branch false t17198 [(1,t17199),(3,t17200),(5,t17201),(7,t17202),(8,t17203)])
theorem t6072_ok : checkTreeNode 11 72 6 [2,0,3,0,1,0,4,0,0,5] [] [] t6072 = true := by
  dsimp only [t6072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17198_ok,t17199_ok,t17200_ok,t17201_ok,t17202_ok,t17203_ok]
  decide +kernel
def t6071 : CertTree := (.branch false t17192 [(1,t17193),(3,t17194),(5,t17195),(7,t17196),(9,t17197)])
theorem t6071_ok : checkTreeNode 11 72 6 [2,0,3,0,1,0,4,0,5,0] [] [] t6071 = true := by
  dsimp only [t6071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17192_ok,t17193_ok,t17194_ok,t17195_ok,t17196_ok,t17197_ok]
  decide +kernel
def t6070 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c990628d1483162882),(185,p 0x2aa94940a49c990628b1483162882),(617,p 0x2aa94940a49c990628b1483122082),(247,p 0x2aa94940a49c890628b1483122082),(185,p 0x2aa94940a49c88e628b1483122082),(62,p 0x1525290e1882)] [])
theorem t6070_ok : checkTreeNode 11 72 6 [2,0,3,0,1,0,4,5,0,0] [] [] t6070 = true := by
  decide +kernel
def t6069 : CertTree := (.dual 10000 [(714,p 0x2aaaa520e290614828f1c831a3082),(715,p 0x55525080e1882),(3571,p 0x5294)] [])
theorem t6069_ok : checkTreeNode 11 72 6 [2,0,3,0,1,5,4,0,0,0] [] [] t6069 = true := by
  decide +kernel
def t6068 : CertTree := (.dual 10000 [(263,p 0x2aaaa520e4c731439881cc3162882),(921,p 0x2aaaa520e446314318818c3122082),(132,p 0x2aaaa4a0e3c6314318818c3122082),(263,p 0x2aaa6420e1cc6122082),(658,p 0x5494a4318c),(526,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t6068_ok : checkTreeNode 11 72 6 [2,0,3,5,1,0,4,0,0,0] [] [] t6068 = true := by
  decide +kernel
def t6067 : CertTree := (.branch false t17186 [(3,t17187),(5,t17188),(7,t17189),(8,t17190),(9,t17191)])
theorem t6067_ok : checkTreeNode 11 72 6 [2,5,3,0,1,0,4,0,0,0] [] [] t6067 = true := by
  dsimp only [t6067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17186_ok,t17187_ok,t17188_ok,t17189_ok,t17190_ok,t17191_ok]
  decide +kernel
def t6066 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f1883162882),(2,p 0x55554a41c88e628d1483122082),(2,p 0x55529081e318a14840e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t6066_ok : checkTreeNode 11 72 6 [2,0,3,0,1,0,4,0,0,0] [5] [] t6066 = true := by
  decide +kernel
def t6063 : CertTree := (.branch false t17165 [(2,t17166),(3,t17167),(5,t17168),(6,t17169),(8,t17170),(9,t17171)])
theorem t6063_ok : checkTreeNode 11 72 6 [2,3,0,0,1,0,0,4,0,0] [] [] t6063 = true := by
  dsimp only [t6063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17165_ok,t17166_ok,t17167_ok,t17168_ok,t17169_ok,t17170_ok,t17171_ok]
  decide +kernel
def t1695 : CertTree := (.branch false t6066 [(1,t6067),(3,t6068),(5,t6069),(7,t6070),(8,t6071),(9,t6072)])
theorem t1695_ok : checkTreeNode 11 72 5 [2,0,3,0,1,0,4,0,0,0] [] [] t1695 = true := by
  dsimp only [t1695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6066_ok,t6067_ok,t6068_ok,t6069_ok,t6070_ok,t6071_ok,t6072_ok]
  decide +kernel
def t1694 : CertTree := (.dual 9999 [(714,p 0x55555528e614728f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t1694_ok : checkTreeNode 11 72 5 [2,0,3,0,1,4,0,0,0,0] [] [] t1694 = true := by
  decide +kernel
def t1693 : CertTree := (.dual 8 [(1,p 0x5555553c7314398818c3162882),(1,p 0x2aaa239ce)] [])
theorem t1693_ok : checkTreeNode 11 72 5 [2,0,3,4,1,0,0,0,0,0] [] [] t1693 = true := by
  decide +kernel
def t1692 : CertTree := (.dual 8 [(1,p 0x5555513c731458a41852082902),(2,p 0x2a9a279a318a),(2,p 0x2a9a239ce)] [])
theorem t1692_ok : checkTreeNode 11 72 5 [2,4,3,0,1,0,0,0,0,0] [] [] t1692 = true := by
  decide +kernel
def t1691 : CertTree := (.dual 30 [(1,p 0xaaaaaaa90628f1883162882),(2,p 0xaaaaaa88e628d1483122082),(2,p 0x2aaaa79e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t1691_ok : checkTreeNode 11 72 5 [2,0,3,0,1,0,0,0,0,0] [4] [] t1691 = true := by
  decide +kernel
def t1688 : CertTree := (.advance 0 2 t6063)
theorem t1688_ok : checkTreeNode 11 72 5 [2,3,0,0,1,0,0,4,0,0] [] [] t1688 = true := by
  dsimp only [t1688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6063_ok]
  decide +kernel
end Pure11L72
