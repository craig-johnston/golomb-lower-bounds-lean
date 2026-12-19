import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226334 : CertTree := (.conflictDup 3 6 7 10)
theorem t226334_ok : checkTreeNode 11 72 16 [1,7,11,13,9,3,2,15,6,4] [] [] t226334 = true := by
  decide +kernel
def t226333 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226333_ok : checkTreeNode 11 72 16 [1,7,11,13,9,3,2,0,6,4] [15] [] t226333 = true := by
  decide +kernel
def t221467 : CertTree := (.branch false t226333 [(7,t226334)])
theorem t221467_ok : checkTreeNode 11 72 15 [1,7,11,13,9,3,2,0,6,4] [] [] t221467 = true := by
  dsimp only [t221467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226333_ok,t226334_ok]
  decide +kernel
def t210232 : CertTree := (.conflictDup 3 6 7 10)
theorem t210232_ok : checkTreeNode 11 72 14 [1,7,0,11,9,3,2,13,6,4] [] [] t210232 = true := by
  decide +kernel
def t210231 : CertTree := (.conflictDup 1 3 3 5)
theorem t210231_ok : checkTreeNode 11 72 14 [1,7,13,11,9,3,2,0,6,4] [] [] t210231 = true := by
  decide +kernel
def t210230 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t210230_ok : checkTreeNode 11 72 14 [1,7,0,11,9,3,2,0,6,4] [13] [] t210230 = true := by
  decide +kernel
def t210229 : CertTree := (.conflictDup 0 3 7 9)
theorem t210229_ok : checkTreeNode 11 72 14 [1,7,11,0,9,3,2,13,6,4] [] [] t210229 = true := by
  decide +kernel
def t210228 : CertTree := (.advance 4 7 t221467)
theorem t210228_ok : checkTreeNode 11 72 14 [1,7,11,13,9,3,2,0,6,4] [] [] t210228 = true := by
  dsimp only [t210228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221467_ok]
  decide +kernel
def t210227 : CertTree := (.dual 2 [(1,p 0x22420e)] [])
theorem t210227_ok : checkTreeNode 11 72 14 [1,7,11,0,9,3,2,0,6,4] [13] [] t210227 = true := by
  decide +kernel
def t210226 : CertTree := (.conflictDup 0 3 7 9)
theorem t210226_ok : checkTreeNode 11 72 14 [1,7,11,9,12,3,2,13,6,4] [] [] t210226 = true := by
  decide +kernel
def t210225 : CertTree := (.dual 12 [(1,p 0x1529071483094144208)] [])
theorem t210225_ok : checkTreeNode 11 72 14 [1,7,11,9,12,3,2,0,6,4] [13] [] t210225 = true := by
  decide +kernel
def t188343 : CertTree := (.conflictDup 4 6 6 9)
theorem t188343_ok : checkTreeNode 11 72 13 [1,4,0,6,8,9,2,12,3,7] [] [] t188343 = true := by
  decide +kernel
def t188342 : CertTree := (.conflictDup 0 3 4 6)
theorem t188342_ok : checkTreeNode 11 72 13 [1,4,12,6,8,9,2,0,3,7] [] [] t188342 = true := by
  decide +kernel
def t188341 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t188341_ok : checkTreeNode 11 72 13 [1,4,0,6,8,9,2,0,3,7] [12] [] t188341 = true := by
  decide +kernel
def t188340 : CertTree := (.conflictDup 3 6 7 10)
theorem t188340_ok : checkTreeNode 11 72 13 [1,4,0,6,10,7,2,12,3,8] [] [] t188340 = true := by
  decide +kernel
def t188339 : CertTree := (.conflictDup 0 3 4 6)
theorem t188339_ok : checkTreeNode 11 72 13 [1,4,12,6,10,7,2,0,3,8] [] [] t188339 = true := by
  decide +kernel
def t188338 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t188338_ok : checkTreeNode 11 72 13 [1,4,0,6,10,7,2,0,3,8] [12] [] t188338 = true := by
  decide +kernel
def t188337 : CertTree := (.conflictDup 0 3 7 9)
theorem t188337_ok : checkTreeNode 11 72 13 [1,4,10,6,0,7,2,12,3,8] [] [] t188337 = true := by
  decide +kernel
def t188336 : CertTree := (.conflictDup 0 4 4 7)
theorem t188336_ok : checkTreeNode 11 72 13 [1,4,10,6,12,7,2,0,3,8] [] [] t188336 = true := by
  decide +kernel
def t188335 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t188335_ok : checkTreeNode 11 72 13 [1,4,10,6,0,7,2,0,3,8] [12] [] t188335 = true := by
  decide +kernel
def t188334 : CertTree := (.conflictDup 3 5 7 9)
theorem t188334_ok : checkTreeNode 11 72 13 [1,8,0,7,11,3,2,12,6,4] [] [] t188334 = true := by
  decide +kernel
def t188333 : CertTree := (.conflictDup 0 3 3 6)
theorem t188333_ok : checkTreeNode 11 72 13 [1,8,12,7,11,3,2,0,6,4] [] [] t188333 = true := by
  decide +kernel
def t188332 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t188332_ok : checkTreeNode 11 72 13 [1,8,0,7,11,3,2,0,6,4] [12] [] t188332 = true := by
  decide +kernel
def t188331 : CertTree := (.conflictDup 2 4 7 9)
theorem t188331_ok : checkTreeNode 11 72 13 [1,8,11,7,0,3,2,12,6,4] [] [] t188331 = true := by
  decide +kernel
def t188330 : CertTree := (.conflictDup 1 3 3 5)
theorem t188330_ok : checkTreeNode 11 72 13 [1,8,11,7,12,3,2,0,6,4] [] [] t188330 = true := by
  decide +kernel
def t188329 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t188329_ok : checkTreeNode 11 72 13 [1,8,11,7,0,3,2,0,6,4] [12] [] t188329 = true := by
  decide +kernel
def t188328 : CertTree := (.conflictDup 2 4 7 9)
theorem t188328_ok : checkTreeNode 11 72 13 [1,8,7,11,0,3,2,12,6,4] [] [] t188328 = true := by
  decide +kernel
def t188327 : CertTree := (.conflictDup 1 3 4 6)
theorem t188327_ok : checkTreeNode 11 72 13 [1,8,7,11,12,3,2,0,6,4] [] [] t188327 = true := by
  decide +kernel
def t188326 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t188326_ok : checkTreeNode 11 72 13 [1,8,7,11,0,3,2,0,6,4] [12] [] t188326 = true := by
  decide +kernel
def t188325 : CertTree := (.branch false t210230 [(2,t210231),(7,t210232)])
theorem t188325_ok : checkTreeNode 11 72 13 [1,7,0,11,9,3,2,0,6,4] [] [] t188325 = true := by
  dsimp only [t188325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210230_ok,t210231_ok,t210232_ok]
  decide +kernel
def t188324 : CertTree := (.branch false t210227 [(3,t210228),(7,t210229)])
theorem t188324_ok : checkTreeNode 11 72 13 [1,7,11,0,9,3,2,0,6,4] [] [] t188324 = true := by
  dsimp only [t188324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210227_ok,t210228_ok,t210229_ok]
  decide +kernel
def t188323 : CertTree := (.conflictDup 3 5 6 9)
theorem t188323_ok : checkTreeNode 11 72 13 [1,7,0,9,11,3,2,12,6,4] [] [] t188323 = true := by
  decide +kernel
def t188322 : CertTree := (.conflictDup 0 3 3 5)
theorem t188322_ok : checkTreeNode 11 72 13 [1,7,12,9,11,3,2,0,6,4] [] [] t188322 = true := by
  decide +kernel
def t188321 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t188321_ok : checkTreeNode 11 72 13 [1,7,0,9,11,3,2,0,6,4] [12] [] t188321 = true := by
  decide +kernel
def t188320 : CertTree := (.conflictDup 1 3 7 9)
theorem t188320_ok : checkTreeNode 11 72 13 [1,7,11,9,0,3,2,12,6,4] [] [] t188320 = true := by
  decide +kernel
def t188319 : CertTree := (.branch false t210225 [(7,t210226)])
theorem t188319_ok : checkTreeNode 11 72 13 [1,7,11,9,12,3,2,0,6,4] [] [] t188319 = true := by
  dsimp only [t188319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210225_ok,t210226_ok]
  decide +kernel
def t188318 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t188318_ok : checkTreeNode 11 72 13 [1,7,11,9,0,3,2,0,6,4] [12] [] t188318 = true := by
  decide +kernel
def t188317 : CertTree := (.conflictDup 2 4 6 9)
theorem t188317_ok : checkTreeNode 11 72 13 [1,7,9,11,0,3,2,12,6,4] [] [] t188317 = true := by
  decide +kernel
def t188316 : CertTree := (.conflictDup 0 3 4 7)
theorem t188316_ok : checkTreeNode 11 72 13 [1,7,9,11,12,3,2,0,6,4] [] [] t188316 = true := by
  decide +kernel
def t188315 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t188315_ok : checkTreeNode 11 72 13 [1,7,9,11,0,3,2,0,6,4] [12] [] t188315 = true := by
  decide +kernel
def t188314 : CertTree := (.conflictDup 1 4 7 10)
theorem t188314_ok : checkTreeNode 11 72 13 [1,9,8,6,0,3,2,12,7,4] [] [] t188314 = true := by
  decide +kernel
def t188313 : CertTree := (.conflictDup 1 3 4 7)
theorem t188313_ok : checkTreeNode 11 72 13 [1,9,8,6,12,3,2,0,7,4] [] [] t188313 = true := by
  decide +kernel
def t188312 : CertTree := (.dual 5 [(1,p 0x2a420e21061e3148)] [])
theorem t188312_ok : checkTreeNode 11 72 13 [1,9,8,6,0,3,2,0,7,4] [12] [] t188312 = true := by
  decide +kernel
def t188311 : CertTree := (.conflictDup 3 6 7 9)
theorem t188311_ok : checkTreeNode 11 72 13 [1,8,0,6,10,3,2,12,7,4] [] [] t188311 = true := by
  decide +kernel
def t188310 : CertTree := (.conflictDup 0 3 3 7)
theorem t188310_ok : checkTreeNode 11 72 13 [1,8,12,6,10,3,2,0,7,4] [] [] t188310 = true := by
  decide +kernel
def t188309 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t188309_ok : checkTreeNode 11 72 13 [1,8,0,6,10,3,2,0,7,4] [12] [] t188309 = true := by
  decide +kernel
def t188308 : CertTree := (.conflictDup 0 3 7 9)
theorem t188308_ok : checkTreeNode 11 72 13 [1,8,10,6,0,3,2,12,7,4] [] [] t188308 = true := by
  decide +kernel
def t188307 : CertTree := (.conflictDup 1 3 3 5)
theorem t188307_ok : checkTreeNode 11 72 13 [1,8,10,6,12,3,2,0,7,4] [] [] t188307 = true := by
  decide +kernel
def t188306 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t188306_ok : checkTreeNode 11 72 13 [1,8,10,6,0,3,2,0,7,4] [12] [] t188306 = true := by
  decide +kernel
def t157849 : CertTree := (.branch false t188341 [(2,t188342),(7,t188343)])
theorem t157849_ok : checkTreeNode 11 72 12 [1,4,0,6,8,9,2,0,3,7] [] [] t157849 = true := by
  dsimp only [t157849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188341_ok,t188342_ok,t188343_ok]
  decide +kernel
def t157848 : CertTree := (.conflictDup 2 4 7 9)
theorem t157848_ok : checkTreeNode 11 72 12 [1,4,8,6,9,0,2,11,3,7] [] [] t157848 = true := by
  decide +kernel
def t157847 : CertTree := (.conflictDup 0 3 5 7)
theorem t157847_ok : checkTreeNode 11 72 12 [1,4,8,6,9,11,2,0,3,7] [] [] t157847 = true := by
  decide +kernel
def t157846 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t157846_ok : checkTreeNode 11 72 12 [1,4,8,6,9,0,2,0,3,7] [11] [] t157846 = true := by
  decide +kernel
def t157845 : CertTree := (.branch false t188338 [(2,t188339),(7,t188340)])
theorem t157845_ok : checkTreeNode 11 72 12 [1,4,0,6,10,7,2,0,3,8] [] [] t157845 = true := by
  dsimp only [t157845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188338_ok,t188339_ok,t188340_ok]
  decide +kernel
def t157844 : CertTree := (.branch false t188335 [(4,t188336),(7,t188337)])
theorem t157844_ok : checkTreeNode 11 72 12 [1,4,10,6,0,7,2,0,3,8] [] [] t157844 = true := by
  dsimp only [t157844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188335_ok,t188336_ok,t188337_ok]
  decide +kernel
def t157843 : CertTree := (.conflictDup 3 7 7 10)
theorem t157843_ok : checkTreeNode 11 72 12 [1,4,0,6,7,8,2,11,3,9] [] [] t157843 = true := by
  decide +kernel
def t157842 : CertTree := (.conflictDup 2 4 4 7)
theorem t157842_ok : checkTreeNode 11 72 12 [1,4,11,6,7,8,2,0,3,9] [] [] t157842 = true := by
  decide +kernel
def t157841 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157841_ok : checkTreeNode 11 72 12 [1,4,0,6,7,8,2,0,3,9] [11] [] t157841 = true := by
  decide +kernel
def t157822 : CertTree := (.dual 5 [(1,p 0x1e314824318818c2)] [])
theorem t157822_ok : checkTreeNode 11 72 12 [1,8,0,7,0,3,2,11,6,4] [] [] t157822 = true := by
  decide +kernel
def t157821 : CertTree := (.branch false t188332 [(2,t188333),(7,t188334)])
theorem t157821_ok : checkTreeNode 11 72 12 [1,8,0,7,11,3,2,0,6,4] [] [] t157821 = true := by
  dsimp only [t157821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188332_ok,t188333_ok,t188334_ok]
  decide +kernel
def t157820 : CertTree := (.branch false t188329 [(4,t188330),(7,t188331)])
theorem t157820_ok : checkTreeNode 11 72 12 [1,8,11,7,0,3,2,0,6,4] [] [] t157820 = true := by
  dsimp only [t157820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188329_ok,t188330_ok,t188331_ok]
  decide +kernel
def t157819 : CertTree := (.dual 9998 [(833,p 0x2a520e29061e394824418820c2),(2500,p 0x10840629418c6)] [])
theorem t157819_ok : checkTreeNode 11 72 12 [1,8,0,7,0,3,2,0,6,4] [11] [] t157819 = true := by
  decide +kernel
def t157818 : CertTree := (.conflictDup 0 3 5 8)
theorem t157818_ok : checkTreeNode 11 72 12 [1,8,7,0,0,3,2,11,6,4] [] [] t157818 = true := by
  decide +kernel
def t157817 : CertTree := (.conflictDup 0 3 4 7)
theorem t157817_ok : checkTreeNode 11 72 12 [1,8,7,0,11,3,2,0,6,4] [] [] t157817 = true := by
  decide +kernel
def t157816 : CertTree := (.branch false t188326 [(4,t188327),(7,t188328)])
theorem t157816_ok : checkTreeNode 11 72 12 [1,8,7,11,0,3,2,0,6,4] [] [] t157816 = true := by
  dsimp only [t157816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188326_ok,t188327_ok,t188328_ok]
  decide +kernel
def t157815 : CertTree := (.dual 10 [(1,p 0x2a520e29062278c41842082102),(1,p 0x162108)] [])
theorem t157815_ok : checkTreeNode 11 72 12 [1,8,7,0,0,3,2,0,6,4] [11] [] t157815 = true := by
  decide +kernel
def t157814 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t157814_ok : checkTreeNode 11 72 12 [1,7,0,0,9,3,2,11,6,4] [] [] t157814 = true := by
  decide +kernel
def t157813 : CertTree := (.advance 4 6 t188325)
theorem t157813_ok : checkTreeNode 11 72 12 [1,7,0,11,9,3,2,0,6,4] [] [] t157813 = true := by
  dsimp only [t157813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188325_ok]
  decide +kernel
def t157812 : CertTree := (.advance 4 6 t188324)
theorem t157812_ok : checkTreeNode 11 72 12 [1,7,11,0,9,3,2,0,6,4] [] [] t157812 = true := by
  dsimp only [t157812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188324_ok]
  decide +kernel
def t157811 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t157811_ok : checkTreeNode 11 72 12 [1,7,0,0,9,3,2,0,6,4] [11] [] t157811 = true := by
  decide +kernel
def t157810 : CertTree := (.dual 5 [(1,p 0x1e314824318818c2)] [])
theorem t157810_ok : checkTreeNode 11 72 12 [1,7,0,9,0,3,2,11,6,4] [] [] t157810 = true := by
  decide +kernel
def t157809 : CertTree := (.branch false t188321 [(2,t188322),(7,t188323)])
theorem t157809_ok : checkTreeNode 11 72 12 [1,7,0,9,11,3,2,0,6,4] [] [] t157809 = true := by
  dsimp only [t157809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188321_ok,t188322_ok,t188323_ok]
  decide +kernel
def t157808 : CertTree := (.branch false t188318 [(4,t188319),(7,t188320)])
theorem t157808_ok : checkTreeNode 11 72 12 [1,7,11,9,0,3,2,0,6,4] [] [] t157808 = true := by
  dsimp only [t157808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188318_ok,t188319_ok,t188320_ok]
  decide +kernel
def t157807 : CertTree := (.dual 9998 [(833,p 0x2a520e29061e394824418820c2),(2500,p 0x10840629418c6)] [])
theorem t157807_ok : checkTreeNode 11 72 12 [1,7,0,9,0,3,2,0,6,4] [11] [] t157807 = true := by
  decide +kernel
def t157806 : CertTree := (.conflictDup 0 3 7 9)
theorem t157806_ok : checkTreeNode 11 72 12 [1,7,9,0,0,3,2,11,6,4] [] [] t157806 = true := by
  decide +kernel
def t157805 : CertTree := (.conflictDup 1 3 4 7)
theorem t157805_ok : checkTreeNode 11 72 12 [1,7,9,0,11,3,2,0,6,4] [] [] t157805 = true := by
  decide +kernel
def t157804 : CertTree := (.branch false t188315 [(4,t188316),(7,t188317)])
theorem t157804_ok : checkTreeNode 11 72 12 [1,7,9,11,0,3,2,0,6,4] [] [] t157804 = true := by
  dsimp only [t157804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188315_ok,t188316_ok,t188317_ok]
  decide +kernel
def t157803 : CertTree := (.dual 10 [(1,p 0x2a520e29062278c41842082102),(1,p 0x162108)] [])
theorem t157803_ok : checkTreeNode 11 72 12 [1,7,9,0,0,3,2,0,6,4] [11] [] t157803 = true := by
  decide +kernel
def t157802 : CertTree := (.branch false t188312 [(4,t188313),(7,t188314)])
theorem t157802_ok : checkTreeNode 11 72 12 [1,9,8,6,0,3,2,0,7,4] [] [] t157802 = true := by
  dsimp only [t157802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188312_ok,t188313_ok,t188314_ok]
  decide +kernel
def t157801 : CertTree := (.branch false t188309 [(2,t188310),(7,t188311)])
theorem t157801_ok : checkTreeNode 11 72 12 [1,8,0,6,10,3,2,0,7,4] [] [] t157801 = true := by
  dsimp only [t157801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188309_ok,t188310_ok,t188311_ok]
  decide +kernel
def t157800 : CertTree := (.branch false t188306 [(4,t188307),(7,t188308)])
theorem t157800_ok : checkTreeNode 11 72 12 [1,8,10,6,0,3,2,0,7,4] [] [] t157800 = true := by
  dsimp only [t157800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188306_ok,t188307_ok,t188308_ok]
  decide +kernel
def t157799 : CertTree := (.conflictDup 0 4 7 10)
theorem t157799_ok : checkTreeNode 11 72 12 [1,9,7,6,0,3,2,11,8,4] [] [] t157799 = true := by
  decide +kernel
def t157798 : CertTree := (.conflictDup 1 3 4 7)
theorem t157798_ok : checkTreeNode 11 72 12 [1,9,7,6,11,3,2,0,8,4] [] [] t157798 = true := by
  decide +kernel
def t157797 : CertTree := (.dual 10 [(1,p 0x54a41c520c4472903146),(1,p 0x294a)] [])
theorem t157797_ok : checkTreeNode 11 72 12 [1,9,7,6,0,3,2,0,8,4] [11] [] t157797 = true := by
  decide +kernel
def t157796 : CertTree := (.conflictDup 1 4 7 9)
theorem t157796_ok : checkTreeNode 11 72 12 [1,8,7,6,0,3,2,11,10,4] [] [] t157796 = true := by
  decide +kernel
def t157795 : CertTree := (.conflictDup 4 6 8 10)
theorem t157795_ok : checkTreeNode 11 72 12 [1,8,7,6,11,3,2,0,10,4] [] [] t157795 = true := by
  decide +kernel
def t157794 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t157794_ok : checkTreeNode 11 72 12 [1,8,7,6,0,3,2,0,10,4] [11] [] t157794 = true := by
  decide +kernel
def t157793 : CertTree := (.conflictDup 6 8 8 10)
theorem t157793_ok : checkTreeNode 11 72 12 [1,7,10,6,0,3,2,11,9,4] [] [] t157793 = true := by
  decide +kernel
def t157792 : CertTree := (.conflictDup 2 4 4 7)
theorem t157792_ok : checkTreeNode 11 72 12 [1,7,10,6,11,3,2,0,9,4] [] [] t157792 = true := by
  decide +kernel
def t157791 : CertTree := (.dual 10 [(1,p 0x54a41c520c4472903146),(1,p 0x294a)] [])
theorem t157791_ok : checkTreeNode 11 72 12 [1,7,10,6,0,3,2,0,9,4] [11] [] t157791 = true := by
  decide +kernel
def t157790 : CertTree := (.conflictDup 0 4 6 9)
theorem t157790_ok : checkTreeNode 11 72 12 [1,7,9,6,0,3,2,11,10,4] [] [] t157790 = true := by
  decide +kernel
def t157789 : CertTree := (.conflictDup 4 6 8 10)
theorem t157789_ok : checkTreeNode 11 72 12 [1,7,9,6,11,3,2,0,10,4] [] [] t157789 = true := by
  decide +kernel
def t157788 : CertTree := (.dual 10 [(1,p 0x54a41c520c4472903146),(1,p 0x294a)] [])
theorem t157788_ok : checkTreeNode 11 72 12 [1,7,9,6,0,3,2,0,10,4] [11] [] t157788 = true := by
  decide +kernel
def t120898 : CertTree := (.advance 5 7 t157849)
theorem t120898_ok : checkTreeNode 11 72 11 [1,4,0,6,8,9,2,0,3,7] [] [] t120898 = true := by
  dsimp only [t120898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157849_ok]
  decide +kernel
def t120897 : CertTree := (.branch false t157846 [(5,t157847),(7,t157848)])
theorem t120897_ok : checkTreeNode 11 72 11 [1,4,8,6,9,0,2,0,3,7] [] [] t120897 = true := by
  dsimp only [t120897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157846_ok,t157847_ok,t157848_ok]
  decide +kernel
def t120896 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t120896_ok : checkTreeNode 11 72 11 [1,4,0,6,0,7,2,10,3,8] [] [] t120896 = true := by
  decide +kernel
def t120895 : CertTree := (.advance 8 10 t157845)
theorem t120895_ok : checkTreeNode 11 72 11 [1,4,0,6,10,7,2,0,3,8] [] [] t120895 = true := by
  dsimp only [t120895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157845_ok]
  decide +kernel
def t120894 : CertTree := (.advance 8 10 t157844)
theorem t120894_ok : checkTreeNode 11 72 11 [1,4,10,6,0,7,2,0,3,8] [] [] t120894 = true := by
  dsimp only [t120894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157844_ok]
  decide +kernel
def t120893 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t120893_ok : checkTreeNode 11 72 11 [1,4,0,6,0,7,2,0,3,8] [10] [] t120893 = true := by
  decide +kernel
def t120892 : CertTree := (.branch false t157841 [(2,t157842),(7,t157843)])
theorem t120892_ok : checkTreeNode 11 72 11 [1,4,0,6,7,8,2,0,3,9] [] [] t120892 = true := by
  dsimp only [t120892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157841_ok,t157842_ok,t157843_ok]
  decide +kernel
def t120851 : CertTree := (.branch false t157819 [(2,t157820),(4,t157821),(7,t157822)])
theorem t120851_ok : checkTreeNode 11 72 11 [1,8,0,7,0,3,2,0,6,4] [] [] t120851 = true := by
  dsimp only [t120851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157819_ok,t157820_ok,t157821_ok,t157822_ok]
  decide +kernel
def t120850 : CertTree := (.branch false t157815 [(3,t157816),(4,t157817),(7,t157818)])
theorem t120850_ok : checkTreeNode 11 72 11 [1,8,7,0,0,3,2,0,6,4] [] [] t120850 = true := by
  dsimp only [t120850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157815_ok,t157816_ok,t157817_ok,t157818_ok]
  decide +kernel
def t120849 : CertTree := (.branch false t157811 [(2,t157812),(3,t157813),(7,t157814)])
theorem t120849_ok : checkTreeNode 11 72 11 [1,7,0,0,9,3,2,0,6,4] [] [] t120849 = true := by
  dsimp only [t120849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157811_ok,t157812_ok,t157813_ok,t157814_ok]
  decide +kernel
def t120848 : CertTree := (.branch false t157807 [(2,t157808),(4,t157809),(7,t157810)])
theorem t120848_ok : checkTreeNode 11 72 11 [1,7,0,9,0,3,2,0,6,4] [] [] t120848 = true := by
  dsimp only [t120848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157807_ok,t157808_ok,t157809_ok,t157810_ok]
  decide +kernel
def t120847 : CertTree := (.branch false t157803 [(3,t157804),(4,t157805),(7,t157806)])
theorem t120847_ok : checkTreeNode 11 72 11 [1,7,9,0,0,3,2,0,6,4] [] [] t120847 = true := by
  dsimp only [t120847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157803_ok,t157804_ok,t157805_ok,t157806_ok]
  decide +kernel
def t120846 : CertTree := (.advance 8 10 t157802)
theorem t120846_ok : checkTreeNode 11 72 11 [1,9,8,6,0,3,2,0,7,4] [] [] t120846 = true := by
  dsimp only [t120846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157802_ok]
  decide +kernel
def t120845 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t120845_ok : checkTreeNode 11 72 11 [1,8,0,6,0,3,2,10,7,4] [] [] t120845 = true := by
  decide +kernel
def t120844 : CertTree := (.advance 8 10 t157801)
theorem t120844_ok : checkTreeNode 11 72 11 [1,8,0,6,10,3,2,0,7,4] [] [] t120844 = true := by
  dsimp only [t120844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157801_ok]
  decide +kernel
def t120843 : CertTree := (.advance 8 10 t157800)
theorem t120843_ok : checkTreeNode 11 72 11 [1,8,10,6,0,3,2,0,7,4] [] [] t120843 = true := by
  dsimp only [t120843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157800_ok]
  decide +kernel
def t120842 : CertTree := (.dual 9 [(1,p 0x2a520e25061e314824418820c2),(1,p 0x10840629418c6),(2,p 0x529418c6)] [])
theorem t120842_ok : checkTreeNode 11 72 11 [1,8,0,6,0,3,2,0,7,4] [10] [] t120842 = true := by
  decide +kernel
def t120841 : CertTree := (.branch false t157797 [(4,t157798),(7,t157799)])
theorem t120841_ok : checkTreeNode 11 72 11 [1,9,7,6,0,3,2,0,8,4] [] [] t120841 = true := by
  dsimp only [t120841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157797_ok,t157798_ok,t157799_ok]
  decide +kernel
def t120840 : CertTree := (.branch false t157794 [(4,t157795),(7,t157796)])
theorem t120840_ok : checkTreeNode 11 72 11 [1,8,7,6,0,3,2,0,10,4] [] [] t120840 = true := by
  dsimp only [t120840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157794_ok,t157795_ok,t157796_ok]
  decide +kernel
def t120839 : CertTree := (.conflictDup 1 3 5 8)
theorem t120839_ok : checkTreeNode 11 72 11 [1,8,7,6,0,3,2,10,0,4] [] [] t120839 = true := by
  decide +kernel
def t120838 : CertTree := (.conflictDup 1 3 4 7)
theorem t120838_ok : checkTreeNode 11 72 11 [1,8,7,6,10,3,2,0,0,4] [] [] t120838 = true := by
  decide +kernel
def t120837 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t120837_ok : checkTreeNode 11 72 11 [1,8,7,6,0,3,2,0,0,4] [10] [] t120837 = true := by
  decide +kernel
def t120836 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t120836_ok : checkTreeNode 11 72 11 [1,7,0,6,0,3,2,10,9,4] [] [] t120836 = true := by
  decide +kernel
def t120835 : CertTree := (.conflictDup 4 6 8 10)
theorem t120835_ok : checkTreeNode 11 72 11 [1,7,0,6,10,3,2,0,9,4] [] [] t120835 = true := by
  decide +kernel
def t120834 : CertTree := (.branch false t157791 [(4,t157792),(7,t157793)])
theorem t120834_ok : checkTreeNode 11 72 11 [1,7,10,6,0,3,2,0,9,4] [] [] t120834 = true := by
  dsimp only [t120834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157791_ok,t157792_ok,t157793_ok]
  decide +kernel
def t120833 : CertTree := (.dual 9 [(1,p 0x2a520e25061e314824418820c2),(1,p 0x10840629418c6),(2,p 0x529418c6)] [])
theorem t120833_ok : checkTreeNode 11 72 11 [1,7,0,6,0,3,2,0,9,4] [10] [] t120833 = true := by
  decide +kernel
def t120832 : CertTree := (.branch false t157788 [(4,t157789),(7,t157790)])
theorem t120832_ok : checkTreeNode 11 72 11 [1,7,9,6,0,3,2,0,10,4] [] [] t120832 = true := by
  dsimp only [t120832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157788_ok,t157789_ok,t157790_ok]
  decide +kernel
def t120831 : CertTree := (.conflictDup 2 4 5 8)
theorem t120831_ok : checkTreeNode 11 72 11 [1,7,9,6,0,3,2,10,0,4] [] [] t120831 = true := by
  decide +kernel
def t120830 : CertTree := (.conflictDup 2 4 4 7)
theorem t120830_ok : checkTreeNode 11 72 11 [1,7,9,6,10,3,2,0,0,4] [] [] t120830 = true := by
  decide +kernel
def t120829 : CertTree := (.dual 9999 [(667,p 0x2aa94838941878e520528c2944),(666,p 0x1554a41c420c3c72902946),(1334,p 0x4a52)] [])
theorem t120829_ok : checkTreeNode 11 72 11 [1,7,9,6,0,3,2,0,0,4] [10] [] t120829 = true := by
  decide +kernel
def t82348 : CertTree := (.conflictDup 3 5 6 9)
theorem t82348_ok : checkTreeNode 11 72 10 [1,4,0,6,8,0,2,9,3,7] [] [] t82348 = true := by
  decide +kernel
def t82347 : CertTree := (.advance 8 10 t120898)
theorem t82347_ok : checkTreeNode 11 72 10 [1,4,0,6,8,9,2,0,3,7] [] [] t82347 = true := by
  dsimp only [t82347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120898_ok]
  decide +kernel
def t82346 : CertTree := (.conflictDup 0 3 3 5)
theorem t82346_ok : checkTreeNode 11 72 10 [1,4,9,6,8,0,2,0,3,7] [] [] t82346 = true := by
  decide +kernel
def t82345 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t82345_ok : checkTreeNode 11 72 10 [1,4,0,6,8,0,2,0,3,7] [9] [] t82345 = true := by
  decide +kernel
def t82344 : CertTree := (.conflictDup 0 4 7 10)
theorem t82344_ok : checkTreeNode 11 72 10 [1,4,8,6,0,0,2,9,3,7] [] [] t82344 = true := by
  decide +kernel
def t82343 : CertTree := (.dual 4 [(1,p 0x132507162948),(2,p 0x294a)] [])
theorem t82343_ok : checkTreeNode 11 72 10 [1,4,8,6,0,9,2,0,3,7] [] [] t82343 = true := by
  decide +kernel
def t82342 : CertTree := (.advance 8 10 t120897)
theorem t82342_ok : checkTreeNode 11 72 10 [1,4,8,6,9,0,2,0,3,7] [] [] t82342 = true := by
  dsimp only [t82342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120897_ok]
  decide +kernel
def t82341 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t82341_ok : checkTreeNode 11 72 10 [1,4,8,6,0,0,2,0,3,7] [9] [] t82341 = true := by
  decide +kernel
def t82340 : CertTree := (.branch false t120893 [(2,t120894),(4,t120895),(7,t120896)])
theorem t82340_ok : checkTreeNode 11 72 10 [1,4,0,6,0,7,2,0,3,8] [] [] t82340 = true := by
  dsimp only [t82340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120893_ok,t120894_ok,t120895_ok,t120896_ok]
  decide +kernel
def t82339 : CertTree := (.conflictDup 6 8 8 10)
theorem t82339_ok : checkTreeNode 11 72 10 [1,4,0,6,7,0,2,9,3,8] [] [] t82339 = true := by
  decide +kernel
def t82338 : CertTree := (.conflictDup 5 7 8 10)
theorem t82338_ok : checkTreeNode 11 72 10 [1,4,0,6,7,9,2,0,3,8] [] [] t82338 = true := by
  decide +kernel
def t82337 : CertTree := (.conflictDup 1 3 3 5)
theorem t82337_ok : checkTreeNode 11 72 10 [1,4,9,6,7,0,2,0,3,8] [] [] t82337 = true := by
  decide +kernel
def t82336 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t82336_ok : checkTreeNode 11 72 10 [1,4,0,6,7,0,2,0,3,8] [9] [] t82336 = true := by
  decide +kernel
def t82335 : CertTree := (.advance 5 7 t120892)
theorem t82335_ok : checkTreeNode 11 72 10 [1,4,0,6,7,8,2,0,3,9] [] [] t82335 = true := by
  dsimp only [t82335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120892_ok]
  decide +kernel
def t82334 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t82334_ok : checkTreeNode 11 72 10 [1,4,0,6,7,8,2,9,3,0] [] [] t82334 = true := by
  decide +kernel
def t82333 : CertTree := (.conflictDup 2 4 4 6)
theorem t82333_ok : checkTreeNode 11 72 10 [1,4,9,6,7,8,2,0,3,0] [] [] t82333 = true := by
  decide +kernel
def t82332 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t82332_ok : checkTreeNode 11 72 10 [1,4,0,6,7,8,2,0,3,0] [9] [] t82332 = true := by
  decide +kernel
def t82309 : CertTree := (.conflictDup 2 4 7 9)
theorem t82309_ok : checkTreeNode 11 72 10 [1,0,8,7,0,3,2,9,6,4] [] [] t82309 = true := by
  decide +kernel
def t82308 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882),(1,p 0xa1082)] [])
theorem t82308_ok : checkTreeNode 11 72 10 [1,0,8,7,9,3,2,0,6,4] [] [] t82308 = true := by
  decide +kernel
def t82307 : CertTree := (.conflictDup 0 2 8 10)
theorem t82307_ok : checkTreeNode 11 72 10 [1,9,8,7,0,3,2,0,6,4] [] [] t82307 = true := by
  decide +kernel
def t82306 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t82306_ok : checkTreeNode 11 72 10 [1,0,8,7,0,3,2,0,6,4] [9] [] t82306 = true := by
  decide +kernel
def t82305 : CertTree := (.advance 8 10 t120851)
theorem t82305_ok : checkTreeNode 11 72 10 [1,8,0,7,0,3,2,0,6,4] [] [] t82305 = true := by
  dsimp only [t82305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120851_ok]
  decide +kernel
def t82304 : CertTree := (.conflictDup 4 6 6 8)
theorem t82304_ok : checkTreeNode 11 72 10 [1,0,7,0,8,3,2,9,6,4] [] [] t82304 = true := by
  decide +kernel
def t82303 : CertTree := (.dual 10000 [(909,p 0x54a41c520c2505122082),(2273,p 0xa1082)] [])
theorem t82303_ok : checkTreeNode 11 72 10 [1,0,7,9,8,3,2,0,6,4] [] [] t82303 = true := by
  decide +kernel
def t82302 : CertTree := (.conflictDup 0 2 8 10)
theorem t82302_ok : checkTreeNode 11 72 10 [1,9,7,0,8,3,2,0,6,4] [] [] t82302 = true := by
  decide +kernel
def t82301 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t82301_ok : checkTreeNode 11 72 10 [1,0,7,0,8,3,2,0,6,4] [9] [] t82301 = true := by
  decide +kernel
def t82300 : CertTree := (.conflictDup 2 4 7 9)
theorem t82300_ok : checkTreeNode 11 72 10 [1,0,7,8,0,3,2,9,6,4] [] [] t82300 = true := by
  decide +kernel
def t82299 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882),(1,p 0xa1082)] [])
theorem t82299_ok : checkTreeNode 11 72 10 [1,0,7,8,9,3,2,0,6,4] [] [] t82299 = true := by
  decide +kernel
def t82298 : CertTree := (.conflictDup 0 2 8 10)
theorem t82298_ok : checkTreeNode 11 72 10 [1,9,7,8,0,3,2,0,6,4] [] [] t82298 = true := by
  decide +kernel
def t82297 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t82297_ok : checkTreeNode 11 72 10 [1,0,7,8,0,3,2,0,6,4] [9] [] t82297 = true := by
  decide +kernel
def t82296 : CertTree := (.advance 8 10 t120850)
theorem t82296_ok : checkTreeNode 11 72 10 [1,8,7,0,0,3,2,0,6,4] [] [] t82296 = true := by
  dsimp only [t82296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120850_ok]
  decide +kernel
def t82295 : CertTree := (.dual 4 [(1,p 0x34b1c318818c2),(1,p 0x59218c6)] [])
theorem t82295_ok : checkTreeNode 11 72 10 [1,7,0,0,0,3,2,9,6,4] [] [] t82295 = true := by
  decide +kernel
def t82294 : CertTree := (.advance 8 10 t120849)
theorem t82294_ok : checkTreeNode 11 72 10 [1,7,0,0,9,3,2,0,6,4] [] [] t82294 = true := by
  dsimp only [t82294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120849_ok]
  decide +kernel
def t82293 : CertTree := (.advance 8 10 t120848)
theorem t82293_ok : checkTreeNode 11 72 10 [1,7,0,9,0,3,2,0,6,4] [] [] t82293 = true := by
  dsimp only [t82293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120848_ok]
  decide +kernel
def t82292 : CertTree := (.advance 8 10 t120847)
theorem t82292_ok : checkTreeNode 11 72 10 [1,7,9,0,0,3,2,0,6,4] [] [] t82292 = true := by
  dsimp only [t82292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120847_ok]
  decide +kernel
def t82291 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd24418820c2),(1,p 0x4a103491c318818c2),(1,p 0x59218c6),(2,p 0x162108)] [])
theorem t82291_ok : checkTreeNode 11 72 10 [1,7,0,0,0,3,2,0,6,4] [9] [] t82291 = true := by
  decide +kernel
def t82290 : CertTree := (.conflictDup 6 8 8 10)
theorem t82290_ok : checkTreeNode 11 72 10 [1,0,8,6,0,3,2,9,7,4] [] [] t82290 = true := by
  decide +kernel
def t82289 : CertTree := (.conflictDup 2 4 4 7)
theorem t82289_ok : checkTreeNode 11 72 10 [1,0,8,6,9,3,2,0,7,4] [] [] t82289 = true := by
  decide +kernel
def t82288 : CertTree := (.advance 0 2 t120846)
theorem t82288_ok : checkTreeNode 11 72 10 [1,9,8,6,0,3,2,0,7,4] [] [] t82288 = true := by
  dsimp only [t82288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120846_ok]
  decide +kernel
def t82287 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t82287_ok : checkTreeNode 11 72 10 [1,0,8,6,0,3,2,0,7,4] [9] [] t82287 = true := by
  decide +kernel
def t82286 : CertTree := (.branch false t120842 [(2,t120843),(4,t120844),(7,t120845)])
theorem t82286_ok : checkTreeNode 11 72 10 [1,8,0,6,0,3,2,0,7,4] [] [] t82286 = true := by
  dsimp only [t82286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120842_ok,t120843_ok,t120844_ok,t120845_ok]
  decide +kernel
def t82285 : CertTree := (.dual 10002 [(556,p 0x1e394814a3122082),(555,p 0x1e314814a3122082),(556,p 0xf18a40e1882)] [])
theorem t82285_ok : checkTreeNode 11 72 10 [1,0,7,6,0,3,2,9,8,4] [] [] t82285 = true := by
  decide +kernel
def t82284 : CertTree := (.conflictDup 4 6 8 10)
theorem t82284_ok : checkTreeNode 11 72 10 [1,0,7,6,9,3,2,0,8,4] [] [] t82284 = true := by
  decide +kernel
def t82283 : CertTree := (.advance 0 2 t120841)
theorem t82283_ok : checkTreeNode 11 72 10 [1,9,7,6,0,3,2,0,8,4] [] [] t82283 = true := by
  dsimp only [t82283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120841_ok]
  decide +kernel
def t82282 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t82282_ok : checkTreeNode 11 72 10 [1,0,7,6,0,3,2,0,8,4] [9] [] t82282 = true := by
  decide +kernel
def t82281 : CertTree := (.branch false t120837 [(4,t120838),(7,t120839),(8,t120840)])
theorem t82281_ok : checkTreeNode 11 72 10 [1,8,7,6,0,3,2,0,0,4] [] [] t82281 = true := by
  dsimp only [t82281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120837_ok,t120838_ok,t120839_ok,t120840_ok]
  decide +kernel
def t82280 : CertTree := (.branch false t120833 [(2,t120834),(4,t120835),(7,t120836)])
theorem t82280_ok : checkTreeNode 11 72 10 [1,7,0,6,0,3,2,0,9,4] [] [] t82280 = true := by
  dsimp only [t82280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120833_ok,t120834_ok,t120835_ok,t120836_ok]
  decide +kernel
def t82279 : CertTree := (.dual 8 [(1,p 0x54a4a0524e29262239482c418820c2)] [])
theorem t82279_ok : checkTreeNode 11 72 10 [1,7,0,6,0,3,2,9,0,4] [] [] t82279 = true := by
  decide +kernel
def t82278 : CertTree := (.dual 16 [(1,p 0x555290714830a41442083c718838c2),(1,p 0x2a890838841818c6),(4,p 0x4a52)] [])
theorem t82278_ok : checkTreeNode 11 72 10 [1,7,0,6,9,3,2,0,0,4] [] [] t82278 = true := by
  decide +kernel
def t82277 : CertTree := (.branch false t120829 [(4,t120830),(7,t120831),(8,t120832)])
theorem t82277_ok : checkTreeNode 11 72 10 [1,7,9,6,0,3,2,0,0,4] [] [] t82277 = true := by
  dsimp only [t82277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120829_ok,t120830_ok,t120831_ok,t120832_ok]
  decide +kernel
def t82276 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t82276_ok : checkTreeNode 11 72 10 [1,7,0,6,0,3,2,0,0,4] [9] [] t82276 = true := by
  decide +kernel
def t48498 : CertTree := (.conflictDup 6 8 8 10)
theorem t48498_ok : checkTreeNode 11 72 9 [1,4,0,6,0,0,2,8,3,7] [] [] t48498 = true := by
  decide +kernel
def t48497 : CertTree := (.conflictDup 5 7 8 10)
theorem t48497_ok : checkTreeNode 11 72 9 [1,4,0,6,0,8,2,0,3,7] [] [] t48497 = true := by
  decide +kernel
def t48496 : CertTree := (.branch false t82345 [(2,t82346),(5,t82347),(7,t82348)])
theorem t48496_ok : checkTreeNode 11 72 9 [1,4,0,6,8,0,2,0,3,7] [] [] t48496 = true := by
  dsimp only [t48496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82345_ok,t82346_ok,t82347_ok,t82348_ok]
  decide +kernel
def t48495 : CertTree := (.branch false t82341 [(4,t82342),(5,t82343),(7,t82344)])
theorem t48495_ok : checkTreeNode 11 72 9 [1,4,8,6,0,0,2,0,3,7] [] [] t48495 = true := by
  dsimp only [t48495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82341_ok,t82342_ok,t82343_ok,t82344_ok]
  decide +kernel
def t48494 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t48494_ok : checkTreeNode 11 72 9 [1,4,0,6,0,0,2,0,3,7] [8] [] t48494 = true := by
  decide +kernel
def t48493 : CertTree := (.advance 5 7 t82340)
theorem t48493_ok : checkTreeNode 11 72 9 [1,4,0,6,0,7,2,0,3,8] [] [] t48493 = true := by
  dsimp only [t48493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82340_ok]
  decide +kernel
def t48492 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t48492_ok : checkTreeNode 11 72 9 [1,4,0,6,0,7,2,8,3,0] [] [] t48492 = true := by
  decide +kernel
def t48491 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c4a0c2c518820c2),(666,p 0x2a529254a41c420c2c418820c2),(4667,p 0x5294)] [])
theorem t48491_ok : checkTreeNode 11 72 9 [1,4,0,6,8,7,2,0,3,0] [] [] t48491 = true := by
  decide +kernel
def t48490 : CertTree := (.dual 9999 [(667,p 0x54a524a94838941878e520528c2944),(666,p 0x2a529254a41c420c3c72902946),(4667,p 0x5294)] [])
theorem t48490_ok : checkTreeNode 11 72 9 [1,4,8,6,0,7,2,0,3,0] [] [] t48490 = true := by
  decide +kernel
def t48489 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t48489_ok : checkTreeNode 11 72 9 [1,4,0,6,0,7,2,0,3,0] [8] [] t48489 = true := by
  decide +kernel
def t48488 : CertTree := (.branch false t82336 [(2,t82337),(5,t82338),(7,t82339)])
theorem t48488_ok : checkTreeNode 11 72 9 [1,4,0,6,7,0,2,0,3,8] [] [] t48488 = true := by
  dsimp only [t48488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82336_ok,t82337_ok,t82338_ok,t82339_ok]
  decide +kernel
def t48487 : CertTree := (.conflictDup 3 5 6 9)
theorem t48487_ok : checkTreeNode 11 72 9 [1,4,0,6,7,0,2,8,3,0] [] [] t48487 = true := by
  decide +kernel
def t48486 : CertTree := (.branch false t82332 [(2,t82333),(7,t82334),(9,t82335)])
theorem t48486_ok : checkTreeNode 11 72 9 [1,4,0,6,7,8,2,0,3,0] [] [] t48486 = true := by
  dsimp only [t48486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82332_ok,t82333_ok,t82334_ok,t82335_ok]
  decide +kernel
def t48485 : CertTree := (.conflictDup 0 3 3 5)
theorem t48485_ok : checkTreeNode 11 72 9 [1,4,8,6,7,0,2,0,3,0] [] [] t48485 = true := by
  decide +kernel
def t48484 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t48484_ok : checkTreeNode 11 72 9 [1,4,0,6,7,0,2,0,3,0] [8] [] t48484 = true := by
  decide +kernel
def t48483 : CertTree := (.conflictDup 0 3 8 10)
theorem t48483_ok : checkTreeNode 11 72 9 [1,4,6,0,7,0,2,0,3,8] [] [] t48483 = true := by
  decide +kernel
def t48482 : CertTree := (.conflictDup 0 3 7 9)
theorem t48482_ok : checkTreeNode 11 72 9 [1,4,6,0,7,0,2,8,3,0] [] [] t48482 = true := by
  decide +kernel
def t48481 : CertTree := (.conflictDup 1 3 5 7)
theorem t48481_ok : checkTreeNode 11 72 9 [1,4,6,0,7,8,2,0,3,0] [] [] t48481 = true := by
  decide +kernel
def t48480 : CertTree := (.dual 9999 [(667,p 0x1529492a520e4c73143988),(666,p 0x1529492a520e4473143988),(4667,p 0x5294)] [])
theorem t48480_ok : checkTreeNode 11 72 9 [1,4,6,8,7,0,2,0,3,0] [] [] t48480 = true := by
  decide +kernel
def t48479 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t48479_ok : checkTreeNode 11 72 9 [1,4,6,0,7,0,2,0,3,0] [8] [] t48479 = true := by
  decide +kernel
def t48460 : CertTree := (.conflictDup 6 8 8 10)
theorem t48460_ok : checkTreeNode 11 72 9 [1,0,0,7,0,3,2,8,6,4] [] [] t48460 = true := by
  decide +kernel
def t48459 : CertTree := (.dual 9998 [(833,p 0x2a520e29061282884107922082),(2500,p 0x38a1082)] [])
theorem t48459_ok : checkTreeNode 11 72 9 [1,0,0,7,8,3,2,0,6,4] [] [] t48459 = true := by
  decide +kernel
def t48458 : CertTree := (.branch false t82306 [(1,t82307),(4,t82308),(7,t82309)])
theorem t48458_ok : checkTreeNode 11 72 9 [1,0,8,7,0,3,2,0,6,4] [] [] t48458 = true := by
  dsimp only [t48458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82306_ok,t82307_ok,t82308_ok,t82309_ok]
  decide +kernel
def t48457 : CertTree := (.advance 0 2 t82305)
theorem t48457_ok : checkTreeNode 11 72 9 [1,8,0,7,0,3,2,0,6,4] [] [] t48457 = true := by
  dsimp only [t48457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82305_ok]
  decide +kernel
def t48456 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t48456_ok : checkTreeNode 11 72 9 [1,0,0,7,0,3,2,0,6,4] [8] [] t48456 = true := by
  decide +kernel
def t48455 : CertTree := (.conflictDup 6 8 8 10)
theorem t48455_ok : checkTreeNode 11 72 9 [1,0,7,0,0,3,2,8,6,4] [] [] t48455 = true := by
  decide +kernel
def t48454 : CertTree := (.branch false t82301 [(1,t82302),(3,t82303),(7,t82304)])
theorem t48454_ok : checkTreeNode 11 72 9 [1,0,7,0,8,3,2,0,6,4] [] [] t48454 = true := by
  dsimp only [t48454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82301_ok,t82302_ok,t82303_ok,t82304_ok]
  decide +kernel
def t48453 : CertTree := (.branch false t82297 [(1,t82298),(4,t82299),(7,t82300)])
theorem t48453_ok : checkTreeNode 11 72 9 [1,0,7,8,0,3,2,0,6,4] [] [] t48453 = true := by
  dsimp only [t48453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82297_ok,t82298_ok,t82299_ok,t82300_ok]
  decide +kernel
def t48452 : CertTree := (.advance 0 2 t82296)
theorem t48452_ok : checkTreeNode 11 72 9 [1,8,7,0,0,3,2,0,6,4] [] [] t48452 = true := by
  dsimp only [t48452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82296_ok]
  decide +kernel
def t48451 : CertTree := (.dual 10005 [(556,p 0x54a41c520c44f1c831a2082),(1111,p 0x4c841c420c3c91083121882)] [])
theorem t48451_ok : checkTreeNode 11 72 9 [1,0,7,0,0,3,2,0,6,4] [8] [] t48451 = true := by
  decide +kernel
def t48450 : CertTree := (.branch false t82291 [(2,t82292),(3,t82293),(4,t82294),(7,t82295)])
theorem t48450_ok : checkTreeNode 11 72 9 [1,7,0,0,0,3,2,0,6,4] [] [] t48450 = true := by
  dsimp only [t48450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82291_ok,t82292_ok,t82293_ok,t82294_ok,t82295_ok]
  decide +kernel
def t48449 : CertTree := (.dual 6 [(1,p 0x3c72904922082)] [])
theorem t48449_ok : checkTreeNode 11 72 9 [1,0,0,6,0,3,2,8,7,4] [] [] t48449 = true := by
  decide +kernel
def t48448 : CertTree := (.conflictDup 4 6 8 10)
theorem t48448_ok : checkTreeNode 11 72 9 [1,0,0,6,8,3,2,0,7,4] [] [] t48448 = true := by
  decide +kernel
def t48447 : CertTree := (.branch false t82287 [(1,t82288),(4,t82289),(7,t82290)])
theorem t48447_ok : checkTreeNode 11 72 9 [1,0,8,6,0,3,2,0,7,4] [] [] t48447 = true := by
  dsimp only [t48447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82287_ok,t82288_ok,t82289_ok,t82290_ok]
  decide +kernel
def t48446 : CertTree := (.advance 0 2 t82286)
theorem t48446_ok : checkTreeNode 11 72 9 [1,8,0,6,0,3,2,0,7,4] [] [] t48446 = true := by
  dsimp only [t48446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82286_ok]
  decide +kernel
def t48445 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t48445_ok : checkTreeNode 11 72 9 [1,0,0,6,0,3,2,0,7,4] [8] [] t48445 = true := by
  decide +kernel
def t48444 : CertTree := (.branch false t82282 [(1,t82283),(4,t82284),(7,t82285)])
theorem t48444_ok : checkTreeNode 11 72 9 [1,0,7,6,0,3,2,0,8,4] [] [] t48444 = true := by
  dsimp only [t48444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82282_ok,t82283_ok,t82284_ok,t82285_ok]
  decide +kernel
def t48443 : CertTree := (.conflictDup 2 4 5 8)
theorem t48443_ok : checkTreeNode 11 72 9 [1,0,7,6,0,3,2,8,0,4] [] [] t48443 = true := by
  decide +kernel
def t48442 : CertTree := (.conflictDup 2 4 4 7)
theorem t48442_ok : checkTreeNode 11 72 9 [1,0,7,6,8,3,2,0,0,4] [] [] t48442 = true := by
  decide +kernel
def t48441 : CertTree := (.advance 0 2 t82281)
theorem t48441_ok : checkTreeNode 11 72 9 [1,8,7,6,0,3,2,0,0,4] [] [] t48441 = true := by
  dsimp only [t48441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82281_ok]
  decide +kernel
def t48440 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t48440_ok : checkTreeNode 11 72 9 [1,0,7,6,0,3,2,0,0,4] [8] [] t48440 = true := by
  decide +kernel
def t48439 : CertTree := (.branch false t82276 [(2,t82277),(4,t82278),(7,t82279),(8,t82280)])
theorem t48439_ok : checkTreeNode 11 72 9 [1,7,0,6,0,3,2,0,0,4] [] [] t48439 = true := by
  dsimp only [t48439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82276_ok,t82277_ok,t82278_ok,t82279_ok,t82280_ok]
  decide +kernel
def t24486 : CertTree := (.branch false t48494 [(2,t48495),(4,t48496),(5,t48497),(7,t48498)])
theorem t24486_ok : checkTreeNode 11 72 8 [1,4,0,6,0,0,2,0,3,7] [] [] t24486 = true := by
  dsimp only [t24486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48494_ok,t48495_ok,t48496_ok,t48497_ok,t48498_ok]
  decide +kernel
def t24485 : CertTree := (.dual 10002 [(1667,p 0x15294914a40a51c99e294824418820c2),(3333,p 0xa528294a)] [])
theorem t24485_ok : checkTreeNode 11 72 8 [1,4,0,6,0,0,2,7,3,0] [] [] t24485 = true := by
  decide +kernel
def t24484 : CertTree := (.branch false t48489 [(2,t48490),(4,t48491),(7,t48492),(9,t48493)])
theorem t24484_ok : checkTreeNode 11 72 8 [1,4,0,6,0,7,2,0,3,0] [] [] t24484 = true := by
  dsimp only [t24484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48489_ok,t48490_ok,t48491_ok,t48492_ok,t48493_ok]
  decide +kernel
def t24483 : CertTree := (.branch false t48484 [(2,t48485),(5,t48486),(7,t48487),(9,t48488)])
theorem t24483_ok : checkTreeNode 11 72 8 [1,4,0,6,7,0,2,0,3,0] [] [] t24483 = true := by
  dsimp only [t24483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48484_ok,t48485_ok,t48486_ok,t48487_ok,t48488_ok]
  decide +kernel
def t24482 : CertTree := (.dual 2 [(1,p 0x2a529244841c7962948)] [])
theorem t24482_ok : checkTreeNode 11 72 8 [1,4,7,6,0,0,2,0,3,0] [] [] t24482 = true := by
  decide +kernel
def t24481 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t24481_ok : checkTreeNode 11 72 8 [1,4,0,6,0,0,2,0,3,0] [7] [] t24481 = true := by
  decide +kernel
def t24480 : CertTree := (.conflictDup 1 3 8 10)
theorem t24480_ok : checkTreeNode 11 72 8 [1,4,6,0,0,0,2,0,3,7] [] [] t24480 = true := by
  decide +kernel
def t24479 : CertTree := (.conflictDup 1 3 7 9)
theorem t24479_ok : checkTreeNode 11 72 8 [1,4,6,0,0,0,2,7,3,0] [] [] t24479 = true := by
  decide +kernel
def t24478 : CertTree := (.dual 9999 [(263,p 0x1529492a520e29062278c41852082902),(614,p 0x1529492a4a0e25061e58841842082102),(614,p 0x54a52499283884187922106),(2807,p 0x152949162108)] [])
theorem t24478_ok : checkTreeNode 11 72 8 [1,4,6,0,0,7,2,0,3,0] [] [] t24478 = true := by
  decide +kernel
def t24477 : CertTree := (.branch false t48479 [(3,t48480),(5,t48481),(7,t48482),(9,t48483)])
theorem t24477_ok : checkTreeNode 11 72 8 [1,4,6,0,7,0,2,0,3,0] [] [] t24477 = true := by
  dsimp only [t24477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48479_ok,t48480_ok,t48481_ok,t48482_ok,t48483_ok]
  decide +kernel
def t24476 : CertTree := (.dual 2 [(1,p 0x2a529244841c7962948)] [])
theorem t24476_ok : checkTreeNode 11 72 8 [1,4,6,7,0,0,2,0,3,0] [] [] t24476 = true := by
  decide +kernel
def t24475 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa278c41852082902),(2,p 0x2a529254a41c89e68a41842082102),(2,p 0xa94a48a42079a2908),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t24475_ok : checkTreeNode 11 72 8 [1,4,6,0,0,0,2,0,3,0] [7] [] t24475 = true := by
  decide +kernel
def t24461 : CertTree := (.dual 30 [(1,p 0x89e6962882),(2,p 0x79a5922082),(2,p 0x69638e1882),(1,p 0xb10840a1082)] [])
theorem t24461_ok : checkTreeNode 11 72 8 [1,0,0,0,0,3,2,7,6,4] [] [] t24461 = true := by
  decide +kernel
def t24460 : CertTree := (.conflictDup 4 6 8 10)
theorem t24460_ok : checkTreeNode 11 72 8 [1,0,0,0,7,3,2,0,6,4] [] [] t24460 = true := by
  decide +kernel
def t24459 : CertTree := (.branch false t48456 [(1,t48457),(2,t48458),(4,t48459),(7,t48460)])
theorem t24459_ok : checkTreeNode 11 72 8 [1,0,0,7,0,3,2,0,6,4] [] [] t24459 = true := by
  dsimp only [t24459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48456_ok,t48457_ok,t48458_ok,t48459_ok,t48460_ok]
  decide +kernel
def t24458 : CertTree := (.branch false t48451 [(1,t48452),(3,t48453),(4,t48454),(7,t48455)])
theorem t24458_ok : checkTreeNode 11 72 8 [1,0,7,0,0,3,2,0,6,4] [] [] t24458 = true := by
  dsimp only [t24458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48451_ok,t48452_ok,t48453_ok,t48454_ok,t48455_ok]
  decide +kernel
def t24457 : CertTree := (.advance 0 2 t48450)
theorem t24457_ok : checkTreeNode 11 72 8 [1,7,0,0,0,3,2,0,6,4] [] [] t24457 = true := by
  dsimp only [t24457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48450_ok]
  decide +kernel
def t24456 : CertTree := (.dual 8 [(1,p 0xa94838841879a5922082),(1,p 0x842069238a1082)] [])
theorem t24456_ok : checkTreeNode 11 72 8 [1,0,0,0,0,3,2,0,6,4] [7] [] t24456 = true := by
  decide +kernel
def t24455 : CertTree := (.branch false t48445 [(1,t48446),(2,t48447),(4,t48448),(7,t48449)])
theorem t24455_ok : checkTreeNode 11 72 8 [1,0,0,6,0,3,2,0,7,4] [] [] t24455 = true := by
  dsimp only [t24455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48445_ok,t48446_ok,t48447_ok,t48448_ok,t48449_ok]
  decide +kernel
def t24454 : CertTree := (.dual 10002 [(313,p 0xa94940a49c524c4482907922082),(937,p 0xa94940a49c524c4472904922082),(1250,p 0x38a1082)] [])
theorem t24454_ok : checkTreeNode 11 72 8 [1,0,0,6,0,3,2,7,0,4] [] [] t24454 = true := by
  decide +kernel
def t24453 : CertTree := (.dual 10005 [(667,p 0xaaa520e290614828a41079e3882),(1000,p 0x29290a1082)] [])
theorem t24453_ok : checkTreeNode 11 72 8 [1,0,0,6,7,3,2,0,0,4] [] [] t24453 = true := by
  decide +kernel
def t24452 : CertTree := (.branch false t48440 [(1,t48441),(4,t48442),(7,t48443),(8,t48444)])
theorem t24452_ok : checkTreeNode 11 72 8 [1,0,7,6,0,3,2,0,0,4] [] [] t24452 = true := by
  dsimp only [t24452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48440_ok,t48441_ok,t48442_ok,t48443_ok,t48444_ok]
  decide +kernel
def t24451 : CertTree := (.advance 0 2 t48439)
theorem t24451_ok : checkTreeNode 11 72 8 [1,7,0,6,0,3,2,0,0,4] [] [] t24451 = true := by
  dsimp only [t24451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48439_ok]
  decide +kernel
def t24450 : CertTree := (.dual 10001 [(159,p 0x1554a41c520c3c729079e3882),(952,p 0x1554a41c520c3c72906922082),(1111,p 0x25290a1082)] [])
theorem t24450_ok : checkTreeNode 11 72 8 [1,0,0,6,0,3,2,0,0,4] [7] [] t24450 = true := by
  decide +kernel
def t9789 : CertTree := (.branch false t24481 [(2,t24482),(4,t24483),(5,t24484),(7,t24485),(9,t24486)])
theorem t9789_ok : checkTreeNode 11 72 7 [1,4,0,6,0,0,2,0,3,0] [] [] t9789 = true := by
  dsimp only [t9789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24481_ok,t24482_ok,t24483_ok,t24484_ok,t24485_ok,t24486_ok]
  decide +kernel
def t9788 : CertTree := (.branch false t24475 [(3,t24476),(4,t24477),(5,t24478),(7,t24479),(9,t24480)])
theorem t9788_ok : checkTreeNode 11 72 7 [1,4,6,0,0,0,2,0,3,0] [] [] t9788 = true := by
  dsimp only [t9788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24475_ok,t24476_ok,t24477_ok,t24478_ok,t24479_ok,t24480_ok]
  decide +kernel
def t9787 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f34518828c2),(2,p 0x54a524a9483913cd2c418820c2),(2,p 0x15294914840f34b1c318818c2),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t9787_ok : checkTreeNode 11 72 7 [1,4,0,0,0,0,2,0,3,0] [6] [] t9787 = true := by
  decide +kernel
def t9779 : CertTree := (.branch false t24456 [(1,t24457),(2,t24458),(3,t24459),(4,t24460),(7,t24461)])
theorem t9779_ok : checkTreeNode 11 72 7 [1,0,0,0,0,3,2,0,6,4] [] [] t9779 = true := by
  dsimp only [t9779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24456_ok,t24457_ok,t24458_ok,t24459_ok,t24460_ok,t24461_ok]
  decide +kernel
def t9778 : CertTree := (.dual 5000 [(156,p 0x15292814938a49889e6962882),(469,p 0x15292814938a49889e4922082)] [])
theorem t9778_ok : checkTreeNode 11 72 7 [1,0,0,0,0,3,2,6,0,4] [] [] t9778 = true := by
  decide +kernel
def t9777 : CertTree := (.dual 9998 [(294,p 0x1554a41c520c29052279e3882),(294,p 0x1554a41c520c2905227962882),(1177,p 0x55121071238a1082),(882,p 0xa4a438a1082)] [])
theorem t9777_ok : checkTreeNode 11 72 7 [1,0,0,0,6,3,2,0,0,4] [] [] t9777 = true := by
  decide +kernel
def t9776 : CertTree := (.branch false t24450 [(1,t24451),(2,t24452),(4,t24453),(7,t24454),(8,t24455)])
theorem t9776_ok : checkTreeNode 11 72 7 [1,0,0,6,0,3,2,0,0,4] [] [] t9776 = true := by
  dsimp only [t9776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24450_ok,t24451_ok,t24452_ok,t24453_ok,t24454_ok,t24455_ok]
  decide +kernel
end Pure11L72
