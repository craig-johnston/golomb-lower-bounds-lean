import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227844 : CertTree := (.conflictDup 2 5 6 9)
theorem t227844_ok : checkTreeNode 11 72 16 [5,1,15,11,3,4,9,12,8,2] [] [] t227844 = true := by
  decide +kernel
def t227843 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227843_ok : checkTreeNode 11 72 16 [5,1,0,11,3,4,9,12,8,2] [15] [] t227843 = true := by
  decide +kernel
def t227842 : CertTree := (.conflictDup 2 4 7 10)
theorem t227842_ok : checkTreeNode 11 72 16 [5,1,8,15,3,4,12,10,11,2] [] [] t227842 = true := by
  decide +kernel
def t227841 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227841_ok : checkTreeNode 11 72 16 [5,1,8,0,3,4,12,10,11,2] [15] [] t227841 = true := by
  decide +kernel
def t224607 : CertTree := (.branch false t227843 [(2,t227844)])
theorem t224607_ok : checkTreeNode 11 72 15 [5,1,0,11,3,4,9,12,8,2] [] [] t224607 = true := by
  dsimp only [t224607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227843_ok,t227844_ok]
  decide +kernel
def t224606 : CertTree := (.conflictDup 0 5 6 9)
theorem t224606_ok : checkTreeNode 11 72 15 [5,1,14,9,3,4,13,11,8,2] [] [] t224606 = true := by
  decide +kernel
def t224605 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224605_ok : checkTreeNode 11 72 15 [5,1,0,9,3,4,13,11,8,2] [14] [] t224605 = true := by
  decide +kernel
def t224604 : CertTree := (.conflictDup 2 4 7 10)
theorem t224604_ok : checkTreeNode 11 72 15 [5,1,14,9,3,4,11,13,8,2] [] [] t224604 = true := by
  decide +kernel
def t224603 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224603_ok : checkTreeNode 11 72 15 [5,1,0,9,3,4,11,13,8,2] [14] [] t224603 = true := by
  decide +kernel
def t224602 : CertTree := (.conflictDup 2 4 6 9)
theorem t224602_ok : checkTreeNode 11 72 15 [5,1,14,13,3,4,8,10,9,2] [] [] t224602 = true := by
  decide +kernel
def t224601 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224601_ok : checkTreeNode 11 72 15 [5,1,0,13,3,4,8,10,9,2] [14] [] t224601 = true := by
  decide +kernel
def t224600 : CertTree := (.conflictDup 2 4 6 8)
theorem t224600_ok : checkTreeNode 11 72 15 [5,1,14,8,3,4,13,9,10,2] [] [] t224600 = true := by
  decide +kernel
def t224599 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224599_ok : checkTreeNode 11 72 15 [5,1,0,8,3,4,13,9,10,2] [14] [] t224599 = true := by
  decide +kernel
def t224598 : CertTree := (.branch false t227841 [(3,t227842)])
theorem t224598_ok : checkTreeNode 11 72 15 [5,1,8,0,3,4,12,10,11,2] [] [] t224598 = true := by
  dsimp only [t224598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227841_ok,t227842_ok]
  decide +kernel
def t217203 : CertTree := (.advance 3 5 t224607)
theorem t217203_ok : checkTreeNode 11 72 14 [5,1,0,11,3,4,9,12,8,2] [] [] t217203 = true := by
  dsimp only [t217203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224607_ok]
  decide +kernel
def t217202 : CertTree := (.branch false t224605 [(2,t224606)])
theorem t217202_ok : checkTreeNode 11 72 14 [5,1,0,9,3,4,13,11,8,2] [] [] t217202 = true := by
  dsimp only [t217202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224605_ok,t224606_ok]
  decide +kernel
def t217201 : CertTree := (.conflictDup 0 3 7 9)
theorem t217201_ok : checkTreeNode 11 72 14 [5,1,13,9,3,4,0,11,8,2] [] [] t217201 = true := by
  decide +kernel
def t217200 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t217200_ok : checkTreeNode 11 72 14 [5,1,0,9,3,4,0,11,8,2] [13] [] t217200 = true := by
  decide +kernel
def t217199 : CertTree := (.branch false t224603 [(2,t224604)])
theorem t217199_ok : checkTreeNode 11 72 14 [5,1,0,9,3,4,11,13,8,2] [] [] t217199 = true := by
  dsimp only [t217199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224603_ok,t224604_ok]
  decide +kernel
def t217198 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t217198_ok : checkTreeNode 11 72 14 [5,1,13,9,3,4,11,0,8,2] [] [] t217198 = true := by
  decide +kernel
def t217197 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t217197_ok : checkTreeNode 11 72 14 [5,1,0,9,3,4,11,0,8,2] [13] [] t217197 = true := by
  decide +kernel
def t217196 : CertTree := (.branch false t224601 [(2,t224602)])
theorem t217196_ok : checkTreeNode 11 72 14 [5,1,0,13,3,4,8,10,9,2] [] [] t217196 = true := by
  dsimp only [t217196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224601_ok,t224602_ok]
  decide +kernel
def t217195 : CertTree := (.conflictDup 0 3 7 9)
theorem t217195_ok : checkTreeNode 11 72 14 [5,1,13,0,3,4,8,10,9,2] [] [] t217195 = true := by
  decide +kernel
def t217194 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t217194_ok : checkTreeNode 11 72 14 [5,1,0,0,3,4,8,10,9,2] [13] [] t217194 = true := by
  decide +kernel
def t217193 : CertTree := (.branch false t224599 [(2,t224600)])
theorem t217193_ok : checkTreeNode 11 72 14 [5,1,0,8,3,4,13,9,10,2] [] [] t217193 = true := by
  dsimp only [t217193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224599_ok,t224600_ok]
  decide +kernel
def t217192 : CertTree := (.conflictDup 2 4 7 10)
theorem t217192_ok : checkTreeNode 11 72 14 [5,1,13,8,3,4,0,9,10,2] [] [] t217192 = true := by
  decide +kernel
def t217191 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t217191_ok : checkTreeNode 11 72 14 [5,1,0,8,3,4,0,9,10,2] [13] [] t217191 = true := by
  decide +kernel
def t217190 : CertTree := (.advance 0 3 t224598)
theorem t217190_ok : checkTreeNode 11 72 14 [5,1,8,0,3,4,12,10,11,2] [] [] t217190 = true := by
  dsimp only [t217190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224598_ok]
  decide +kernel
def t202235 : CertTree := (.conflictDup 3 6 7 10)
theorem t202235_ok : checkTreeNode 11 72 13 [5,1,0,12,3,4,11,9,8,2] [] [] t202235 = true := by
  decide +kernel
def t202234 : CertTree := (.conflictDup 0 3 4 7)
theorem t202234_ok : checkTreeNode 11 72 13 [5,1,12,0,3,4,11,9,8,2] [] [] t202234 = true := by
  decide +kernel
def t202233 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t202233_ok : checkTreeNode 11 72 13 [5,1,0,0,3,4,11,9,8,2] [12] [] t202233 = true := by
  decide +kernel
def t202232 : CertTree := (.conflictDup 4 7 7 10)
theorem t202232_ok : checkTreeNode 11 72 13 [5,1,0,11,3,4,12,9,8,2] [] [] t202232 = true := by
  decide +kernel
def t202231 : CertTree := (.conflictDup 0 3 3 6)
theorem t202231_ok : checkTreeNode 11 72 13 [5,1,12,11,3,4,0,9,8,2] [] [] t202231 = true := by
  decide +kernel
def t202230 : CertTree := (.dual 3 [(1,p 0x3c739839ca1c318818c2)] [])
theorem t202230_ok : checkTreeNode 11 72 13 [5,1,0,11,3,4,0,9,8,2] [12] [] t202230 = true := by
  decide +kernel
def t202229 : CertTree := (.conflictDup 3 6 7 9)
theorem t202229_ok : checkTreeNode 11 72 13 [5,1,0,12,3,4,9,11,8,2] [] [] t202229 = true := by
  decide +kernel
def t202228 : CertTree := (.conflictDup 1 3 5 7)
theorem t202228_ok : checkTreeNode 11 72 13 [5,1,12,0,3,4,9,11,8,2] [] [] t202228 = true := by
  decide +kernel
def t202227 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t202227_ok : checkTreeNode 11 72 13 [5,1,0,0,3,4,9,11,8,2] [12] [] t202227 = true := by
  decide +kernel
def t202226 : CertTree := (.advance 5 7 t217203)
theorem t202226_ok : checkTreeNode 11 72 13 [5,1,0,11,3,4,9,12,8,2] [] [] t202226 = true := by
  dsimp only [t202226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217203_ok]
  decide +kernel
def t202225 : CertTree := (.conflictDup 1 3 5 7)
theorem t202225_ok : checkTreeNode 11 72 13 [5,1,12,11,3,4,9,0,8,2] [] [] t202225 = true := by
  decide +kernel
def t202224 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202224_ok : checkTreeNode 11 72 13 [5,1,0,11,3,4,9,0,8,2] [12] [] t202224 = true := by
  decide +kernel
def t202223 : CertTree := (.branch false t217200 [(2,t217201),(6,t217202)])
theorem t202223_ok : checkTreeNode 11 72 13 [5,1,0,9,3,4,0,11,8,2] [] [] t202223 = true := by
  dsimp only [t202223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217200_ok,t217201_ok,t217202_ok]
  decide +kernel
def t202222 : CertTree := (.branch false t217197 [(2,t217198),(7,t217199)])
theorem t202222_ok : checkTreeNode 11 72 13 [5,1,0,9,3,4,11,0,8,2] [] [] t202222 = true := by
  dsimp only [t202222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217197_ok,t217198_ok,t217199_ok]
  decide +kernel
def t202221 : CertTree := (.conflictDup 4 7 7 9)
theorem t202221_ok : checkTreeNode 11 72 13 [5,1,9,0,3,4,12,8,11,2] [] [] t202221 = true := by
  decide +kernel
def t202220 : CertTree := (.conflictDup 2 4 7 10)
theorem t202220_ok : checkTreeNode 11 72 13 [5,1,9,12,3,4,0,8,11,2] [] [] t202220 = true := by
  decide +kernel
def t202219 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t202219_ok : checkTreeNode 11 72 13 [5,1,9,0,3,4,0,8,11,2] [12] [] t202219 = true := by
  decide +kernel
def t202218 : CertTree := (.branch false t217194 [(2,t217195),(3,t217196)])
theorem t202218_ok : checkTreeNode 11 72 13 [5,1,0,0,3,4,8,10,9,2] [] [] t202218 = true := by
  dsimp only [t202218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217194_ok,t217195_ok,t217196_ok]
  decide +kernel
def t202217 : CertTree := (.branch false t217191 [(2,t217192),(6,t217193)])
theorem t202217_ok : checkTreeNode 11 72 13 [5,1,0,8,3,4,0,9,10,2] [] [] t202217 = true := by
  dsimp only [t202217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217191_ok,t217192_ok,t217193_ok]
  decide +kernel
def t202216 : CertTree := (.advance 8 10 t217190)
theorem t202216_ok : checkTreeNode 11 72 13 [5,1,8,0,3,4,12,10,11,2] [] [] t202216 = true := by
  dsimp only [t202216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217190_ok]
  decide +kernel
def t202215 : CertTree := (.conflictDup 2 5 7 10)
theorem t202215_ok : checkTreeNode 11 72 13 [5,1,8,12,3,4,0,10,11,2] [] [] t202215 = true := by
  decide +kernel
def t202214 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t202214_ok : checkTreeNode 11 72 13 [5,1,8,0,3,4,0,10,11,2] [12] [] t202214 = true := by
  decide +kernel
def t202213 : CertTree := (.conflictDup 0 3 8 10)
theorem t202213_ok : checkTreeNode 11 72 13 [5,1,8,0,3,4,11,10,12,2] [] [] t202213 = true := by
  decide +kernel
def t202212 : CertTree := (.conflictDup 1 4 6 8)
theorem t202212_ok : checkTreeNode 11 72 13 [5,1,8,12,3,4,11,10,0,2] [] [] t202212 = true := by
  decide +kernel
def t202211 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t202211_ok : checkTreeNode 11 72 13 [5,1,8,0,3,4,11,10,0,2] [12] [] t202211 = true := by
  decide +kernel
def t175867 : CertTree := (.branch false t202233 [(2,t202234),(3,t202235)])
theorem t175867_ok : checkTreeNode 11 72 12 [5,1,0,0,3,4,11,9,8,2] [] [] t175867 = true := by
  dsimp only [t175867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202233_ok,t202234_ok,t202235_ok]
  decide +kernel
def t175866 : CertTree := (.branch false t202230 [(2,t202231),(6,t202232)])
theorem t175866_ok : checkTreeNode 11 72 12 [5,1,0,11,3,4,0,9,8,2] [] [] t175866 = true := by
  dsimp only [t175866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202230_ok,t202231_ok,t202232_ok]
  decide +kernel
def t175865 : CertTree := (.conflictDup 0 3 7 9)
theorem t175865_ok : checkTreeNode 11 72 12 [5,1,11,0,3,4,0,9,8,2] [] [] t175865 = true := by
  decide +kernel
def t175864 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t175864_ok : checkTreeNode 11 72 12 [5,1,0,0,3,4,0,9,8,2] [11] [] t175864 = true := by
  decide +kernel
def t175863 : CertTree := (.branch false t202227 [(2,t202228),(3,t202229)])
theorem t175863_ok : checkTreeNode 11 72 12 [5,1,0,0,3,4,9,11,8,2] [] [] t175863 = true := by
  dsimp only [t175863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202227_ok,t202228_ok,t202229_ok]
  decide +kernel
def t175862 : CertTree := (.branch false t202224 [(2,t202225),(7,t202226)])
theorem t175862_ok : checkTreeNode 11 72 12 [5,1,0,11,3,4,9,0,8,2] [] [] t175862 = true := by
  dsimp only [t175862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202224_ok,t202225_ok,t202226_ok]
  decide +kernel
def t175861 : CertTree := (.dual 2 [(1,p 0x84202908),(1,p 0x4210)] [])
theorem t175861_ok : checkTreeNode 11 72 12 [5,1,11,0,3,4,9,0,8,2] [] [] t175861 = true := by
  decide +kernel
def t175860 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t175860_ok : checkTreeNode 11 72 12 [5,1,0,0,3,4,9,0,8,2] [11] [] t175860 = true := by
  decide +kernel
def t175859 : CertTree := (.advance 3 5 t202223)
theorem t175859_ok : checkTreeNode 11 72 12 [5,1,0,9,3,4,0,11,8,2] [] [] t175859 = true := by
  dsimp only [t175859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202223_ok]
  decide +kernel
def t175858 : CertTree := (.advance 3 5 t202222)
theorem t175858_ok : checkTreeNode 11 72 12 [5,1,0,9,3,4,11,0,8,2] [] [] t175858 = true := by
  dsimp only [t175858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202222_ok]
  decide +kernel
def t175857 : CertTree := (.conflictDup 1 3 3 5)
theorem t175857_ok : checkTreeNode 11 72 12 [5,1,11,9,3,4,0,0,8,2] [] [] t175857 = true := by
  decide +kernel
def t175856 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t175856_ok : checkTreeNode 11 72 12 [5,1,0,9,3,4,0,0,8,2] [11] [] t175856 = true := by
  decide +kernel
def t175855 : CertTree := (.conflictDup 3 6 7 9)
theorem t175855_ok : checkTreeNode 11 72 12 [5,1,0,11,3,4,9,8,10,2] [] [] t175855 = true := by
  decide +kernel
def t175854 : CertTree := (.conflictDup 1 3 8 10)
theorem t175854_ok : checkTreeNode 11 72 12 [5,1,11,0,3,4,9,8,10,2] [] [] t175854 = true := by
  decide +kernel
def t175853 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t175853_ok : checkTreeNode 11 72 12 [5,1,0,0,3,4,9,8,10,2] [11] [] t175853 = true := by
  decide +kernel
def t175852 : CertTree := (.branch false t202219 [(3,t202220),(6,t202221)])
theorem t175852_ok : checkTreeNode 11 72 12 [5,1,9,0,3,4,0,8,11,2] [] [] t175852 = true := by
  dsimp only [t175852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202219_ok,t202220_ok,t202221_ok]
  decide +kernel
def t175851 : CertTree := (.conflictDup 0 3 5 7)
theorem t175851_ok : checkTreeNode 11 72 12 [5,1,9,0,3,4,11,8,0,2] [] [] t175851 = true := by
  decide +kernel
def t175850 : CertTree := (.dual 7 [(1,p 0x2a52504c839841ca)] [])
theorem t175850_ok : checkTreeNode 11 72 12 [5,1,9,11,3,4,0,8,0,2] [] [] t175850 = true := by
  decide +kernel
def t175849 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t175849_ok : checkTreeNode 11 72 12 [5,1,9,0,3,4,0,8,0,2] [11] [] t175849 = true := by
  decide +kernel
def t175848 : CertTree := (.advance 5 7 t202218)
theorem t175848_ok : checkTreeNode 11 72 12 [5,1,0,0,3,4,8,10,9,2] [] [] t175848 = true := by
  dsimp only [t175848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202218_ok]
  decide +kernel
def t175847 : CertTree := (.advance 8 10 t202217)
theorem t175847_ok : checkTreeNode 11 72 12 [5,1,0,8,3,4,0,9,10,2] [] [] t175847 = true := by
  dsimp only [t175847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202217_ok]
  decide +kernel
def t175846 : CertTree := (.branch false t202214 [(3,t202215),(6,t202216)])
theorem t175846_ok : checkTreeNode 11 72 12 [5,1,8,0,3,4,0,10,11,2] [] [] t175846 = true := by
  dsimp only [t175846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202214_ok,t202215_ok,t202216_ok]
  decide +kernel
def t175845 : CertTree := (.branch false t202211 [(3,t202212),(8,t202213)])
theorem t175845_ok : checkTreeNode 11 72 12 [5,1,8,0,3,4,11,10,0,2] [] [] t175845 = true := by
  dsimp only [t175845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202211_ok,t202212_ok,t202213_ok]
  decide +kernel
def t175844 : CertTree := (.conflictDup 0 3 3 5)
theorem t175844_ok : checkTreeNode 11 72 12 [5,1,8,11,3,4,0,10,0,2] [] [] t175844 = true := by
  decide +kernel
def t175843 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t175843_ok : checkTreeNode 11 72 12 [5,1,8,0,3,4,0,10,0,2] [11] [] t175843 = true := by
  decide +kernel
def t141335 : CertTree := (.branch false t175864 [(2,t175865),(3,t175866),(6,t175867)])
theorem t141335_ok : checkTreeNode 11 72 11 [5,1,0,0,3,4,0,9,8,2] [] [] t141335 = true := by
  dsimp only [t141335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175864_ok,t175865_ok,t175866_ok,t175867_ok]
  decide +kernel
def t141334 : CertTree := (.branch false t175860 [(2,t175861),(3,t175862),(7,t175863)])
theorem t141334_ok : checkTreeNode 11 72 11 [5,1,0,0,3,4,9,0,8,2] [] [] t141334 = true := by
  dsimp only [t141334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175860_ok,t175861_ok,t175862_ok,t175863_ok]
  decide +kernel
def t141333 : CertTree := (.branch false t175856 [(2,t175857),(6,t175858),(7,t175859)])
theorem t141333_ok : checkTreeNode 11 72 11 [5,1,0,9,3,4,0,0,8,2] [] [] t141333 = true := by
  dsimp only [t141333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175856_ok,t175857_ok,t175858_ok,t175859_ok]
  decide +kernel
def t141332 : CertTree := (.conflictDup 4 7 7 9)
theorem t141332_ok : checkTreeNode 11 72 11 [5,1,0,0,3,4,10,8,9,2] [] [] t141332 = true := by
  decide +kernel
def t141331 : CertTree := (.conflictDup 3 6 7 9)
theorem t141331_ok : checkTreeNode 11 72 11 [5,1,0,10,3,4,0,8,9,2] [] [] t141331 = true := by
  decide +kernel
def t141330 : CertTree := (.conflictDup 1 3 8 10)
theorem t141330_ok : checkTreeNode 11 72 11 [5,1,10,0,3,4,0,8,9,2] [] [] t141330 = true := by
  decide +kernel
def t141329 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t141329_ok : checkTreeNode 11 72 11 [5,1,0,0,3,4,0,8,9,2] [10] [] t141329 = true := by
  decide +kernel
def t141328 : CertTree := (.branch false t175853 [(2,t175854),(3,t175855)])
theorem t141328_ok : checkTreeNode 11 72 11 [5,1,0,0,3,4,9,8,10,2] [] [] t141328 = true := by
  dsimp only [t141328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175853_ok,t175854_ok,t175855_ok]
  decide +kernel
def t141327 : CertTree := (.conflictDup 3 6 6 8)
theorem t141327_ok : checkTreeNode 11 72 11 [5,1,0,10,3,4,9,8,0,2] [] [] t141327 = true := by
  decide +kernel
def t141326 : CertTree := (.conflictDup 0 3 4 7)
theorem t141326_ok : checkTreeNode 11 72 11 [5,1,10,0,3,4,9,8,0,2] [] [] t141326 = true := by
  decide +kernel
def t141325 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t141325_ok : checkTreeNode 11 72 11 [5,1,0,0,3,4,9,8,0,2] [10] [] t141325 = true := by
  decide +kernel
def t141324 : CertTree := (.conflictDup 3 5 8 10)
theorem t141324_ok : checkTreeNode 11 72 11 [5,1,0,9,3,4,0,8,10,2] [] [] t141324 = true := by
  decide +kernel
def t141323 : CertTree := (.dual 12 [(1,p 0x15292814938a498524a34618830c2)] [])
theorem t141323_ok : checkTreeNode 11 72 11 [5,1,0,9,3,4,10,8,0,2] [] [] t141323 = true := by
  decide +kernel
def t141322 : CertTree := (.conflictDup 0 3 3 6)
theorem t141322_ok : checkTreeNode 11 72 11 [5,1,10,9,3,4,0,8,0,2] [] [] t141322 = true := by
  decide +kernel
def t141321 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t141321_ok : checkTreeNode 11 72 11 [5,1,0,9,3,4,0,8,0,2] [10] [] t141321 = true := by
  decide +kernel
def t141320 : CertTree := (.branch false t175849 [(3,t175850),(6,t175851),(8,t175852)])
theorem t141320_ok : checkTreeNode 11 72 11 [5,1,9,0,3,4,0,8,0,2] [] [] t141320 = true := by
  dsimp only [t141320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175849_ok,t175850_ok,t175851_ok,t175852_ok]
  decide +kernel
def t141319 : CertTree := (.advance 8 10 t175848)
theorem t141319_ok : checkTreeNode 11 72 11 [5,1,0,0,3,4,8,10,9,2] [] [] t141319 = true := by
  dsimp only [t141319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175848_ok]
  decide +kernel
def t141318 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t141318_ok : checkTreeNode 11 72 11 [5,1,0,10,3,4,8,0,9,2] [] [] t141318 = true := by
  decide +kernel
def t141317 : CertTree := (.conflictDup 1 3 8 10)
theorem t141317_ok : checkTreeNode 11 72 11 [5,1,10,0,3,4,8,0,9,2] [] [] t141317 = true := by
  decide +kernel
def t141316 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t141316_ok : checkTreeNode 11 72 11 [5,1,0,0,3,4,8,0,9,2] [10] [] t141316 = true := by
  decide +kernel
def t141315 : CertTree := (.conflictDup 5 7 8 10)
theorem t141315_ok : checkTreeNode 11 72 11 [5,1,0,0,3,4,8,9,10,2] [] [] t141315 = true := by
  decide +kernel
def t141314 : CertTree := (.conflictDup 3 6 6 8)
theorem t141314_ok : checkTreeNode 11 72 11 [5,1,0,10,3,4,8,9,0,2] [] [] t141314 = true := by
  decide +kernel
def t141313 : CertTree := (.dual 2 [(1,p 0xa4a42908)] [])
theorem t141313_ok : checkTreeNode 11 72 11 [5,1,10,0,3,4,8,9,0,2] [] [] t141313 = true := by
  decide +kernel
def t141312 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t141312_ok : checkTreeNode 11 72 11 [5,1,0,0,3,4,8,9,0,2] [10] [] t141312 = true := by
  decide +kernel
def t141311 : CertTree := (.advance 3 5 t175847)
theorem t141311_ok : checkTreeNode 11 72 11 [5,1,0,8,3,4,0,9,10,2] [] [] t141311 = true := by
  dsimp only [t141311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175847_ok]
  decide +kernel
def t141310 : CertTree := (.dual 12 [(1,p 0x15292814938a498524a34618830c2)] [])
theorem t141310_ok : checkTreeNode 11 72 11 [5,1,0,8,3,4,10,9,0,2] [] [] t141310 = true := by
  decide +kernel
def t141309 : CertTree := (.conflictDup 1 3 3 5)
theorem t141309_ok : checkTreeNode 11 72 11 [5,1,10,8,3,4,0,9,0,2] [] [] t141309 = true := by
  decide +kernel
def t141308 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t141308_ok : checkTreeNode 11 72 11 [5,1,0,8,3,4,0,9,0,2] [10] [] t141308 = true := by
  decide +kernel
def t141307 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t141307_ok : checkTreeNode 11 72 11 [5,1,8,0,3,4,0,0,10,2] [] [] t141307 = true := by
  decide +kernel
def t141306 : CertTree := (.branch false t175843 [(3,t175844),(6,t175845),(8,t175846)])
theorem t141306_ok : checkTreeNode 11 72 11 [5,1,8,0,3,4,0,10,0,2] [] [] t141306 = true := by
  dsimp only [t141306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175843_ok,t175844_ok,t175845_ok,t175846_ok]
  decide +kernel
def t141305 : CertTree := (.conflictDup 0 3 5 7)
theorem t141305_ok : checkTreeNode 11 72 11 [5,1,8,0,3,4,10,0,0,2] [] [] t141305 = true := by
  decide +kernel
def t141304 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t141304_ok : checkTreeNode 11 72 11 [5,1,8,10,3,4,0,0,0,2] [] [] t141304 = true := by
  decide +kernel
def t141303 : CertTree := (.dual 30 [(1,p 0xaaaa94730839478c41852082902),(2,p 0xaaaa90730739468a41842082102),(2,p 0x5553c73982908),(1,p 0x14948739c2108)] [])
theorem t141303_ok : checkTreeNode 11 72 11 [5,1,8,0,3,4,0,0,0,2] [10] [] t141303 = true := by
  decide +kernel
def t101926 : CertTree := (.advance 8 10 t141335)
theorem t101926_ok : checkTreeNode 11 72 10 [5,1,0,0,3,4,0,9,8,2] [] [] t101926 = true := by
  dsimp only [t101926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141335_ok]
  decide +kernel
def t101925 : CertTree := (.advance 8 10 t141334)
theorem t101925_ok : checkTreeNode 11 72 10 [5,1,0,0,3,4,9,0,8,2] [] [] t101925 = true := by
  dsimp only [t101925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141334_ok]
  decide +kernel
def t101924 : CertTree := (.advance 8 10 t141333)
theorem t101924_ok : checkTreeNode 11 72 10 [5,1,0,9,3,4,0,0,8,2] [] [] t101924 = true := by
  dsimp only [t101924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141333_ok]
  decide +kernel
def t101923 : CertTree := (.conflictDup 1 3 8 10)
theorem t101923_ok : checkTreeNode 11 72 10 [5,1,9,0,3,4,0,0,8,2] [] [] t101923 = true := by
  decide +kernel
def t101922 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t101922_ok : checkTreeNode 11 72 10 [5,1,0,0,3,4,0,0,8,2] [9] [] t101922 = true := by
  decide +kernel
def t101921 : CertTree := (.branch false t141329 [(2,t141330),(3,t141331),(6,t141332)])
theorem t101921_ok : checkTreeNode 11 72 10 [5,1,0,0,3,4,0,8,9,2] [] [] t101921 = true := by
  dsimp only [t101921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141329_ok,t141330_ok,t141331_ok,t141332_ok]
  decide +kernel
def t101920 : CertTree := (.branch false t141325 [(2,t141326),(3,t141327),(8,t141328)])
theorem t101920_ok : checkTreeNode 11 72 10 [5,1,0,0,3,4,9,8,0,2] [] [] t101920 = true := by
  dsimp only [t101920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141325_ok,t141326_ok,t141327_ok,t141328_ok]
  decide +kernel
def t101919 : CertTree := (.branch false t141321 [(2,t141322),(6,t141323),(8,t141324)])
theorem t101919_ok : checkTreeNode 11 72 10 [5,1,0,9,3,4,0,8,0,2] [] [] t101919 = true := by
  dsimp only [t101919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141321_ok,t141322_ok,t141323_ok,t141324_ok]
  decide +kernel
def t101918 : CertTree := (.advance 1 3 t141320)
theorem t101918_ok : checkTreeNode 11 72 10 [5,1,9,0,3,4,0,8,0,2] [] [] t101918 = true := by
  dsimp only [t101918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141320_ok]
  decide +kernel
def t101917 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t101917_ok : checkTreeNode 11 72 10 [5,1,0,0,3,4,0,8,0,2] [9] [] t101917 = true := by
  decide +kernel
def t101916 : CertTree := (.branch false t141316 [(2,t141317),(3,t141318),(7,t141319)])
theorem t101916_ok : checkTreeNode 11 72 10 [5,1,0,0,3,4,8,0,9,2] [] [] t101916 = true := by
  dsimp only [t101916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141316_ok,t141317_ok,t141318_ok,t141319_ok]
  decide +kernel
def t101915 : CertTree := (.branch false t141312 [(2,t141313),(3,t141314),(8,t141315)])
theorem t101915_ok : checkTreeNode 11 72 10 [5,1,0,0,3,4,8,9,0,2] [] [] t101915 = true := by
  dsimp only [t101915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141312_ok,t141313_ok,t141314_ok,t141315_ok]
  decide +kernel
def t101914 : CertTree := (.conflictDup 3 5 5 7)
theorem t101914_ok : checkTreeNode 11 72 10 [5,1,0,9,3,4,8,0,0,2] [] [] t101914 = true := by
  decide +kernel
def t101913 : CertTree := (.conflictDup 0 3 4 7)
theorem t101913_ok : checkTreeNode 11 72 10 [5,1,9,0,3,4,8,0,0,2] [] [] t101913 = true := by
  decide +kernel
def t101912 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t101912_ok : checkTreeNode 11 72 10 [5,1,0,0,3,4,8,0,0,2] [9] [] t101912 = true := by
  decide +kernel
def t101911 : CertTree := (.conflictDup 3 5 8 10)
theorem t101911_ok : checkTreeNode 11 72 10 [5,1,0,8,3,4,0,0,9,2] [] [] t101911 = true := by
  decide +kernel
def t101910 : CertTree := (.branch false t141308 [(2,t141309),(6,t141310),(8,t141311)])
theorem t101910_ok : checkTreeNode 11 72 10 [5,1,0,8,3,4,0,9,0,2] [] [] t101910 = true := by
  dsimp only [t101910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141308_ok,t141309_ok,t141310_ok,t141311_ok]
  decide +kernel
def t101909 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210)] [])
theorem t101909_ok : checkTreeNode 11 72 10 [5,1,0,8,3,4,9,0,0,2] [] [] t101909 = true := by
  decide +kernel
def t101908 : CertTree := (.conflictDup 0 3 3 6)
theorem t101908_ok : checkTreeNode 11 72 10 [5,1,9,8,3,4,0,0,0,2] [] [] t101908 = true := by
  decide +kernel
def t101907 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t101907_ok : checkTreeNode 11 72 10 [5,1,0,8,3,4,0,0,0,2] [9] [] t101907 = true := by
  decide +kernel
def t101906 : CertTree := (.branch false t141303 [(3,t141304),(6,t141305),(7,t141306),(8,t141307)])
theorem t101906_ok : checkTreeNode 11 72 10 [5,1,8,0,3,4,0,0,0,2] [] [] t101906 = true := by
  dsimp only [t101906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141303_ok,t141304_ok,t141305_ok,t141306_ok,t141307_ok]
  decide +kernel
def t62921 : CertTree := (.branch false t101922 [(2,t101923),(3,t101924),(6,t101925),(7,t101926)])
theorem t62921_ok : checkTreeNode 11 72 9 [5,1,0,0,3,4,0,0,8,2] [] [] t62921 = true := by
  dsimp only [t62921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101922_ok,t101923_ok,t101924_ok,t101925_ok,t101926_ok]
  decide +kernel
def t62920 : CertTree := (.branch false t101917 [(2,t101918),(3,t101919),(6,t101920),(8,t101921)])
theorem t62920_ok : checkTreeNode 11 72 9 [5,1,0,0,3,4,0,8,0,2] [] [] t62920 = true := by
  dsimp only [t62920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101917_ok,t101918_ok,t101919_ok,t101920_ok,t101921_ok]
  decide +kernel
def t62919 : CertTree := (.branch false t101912 [(2,t101913),(3,t101914),(7,t101915),(8,t101916)])
theorem t62919_ok : checkTreeNode 11 72 9 [5,1,0,0,3,4,8,0,0,2] [] [] t62919 = true := by
  dsimp only [t62919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101912_ok,t101913_ok,t101914_ok,t101915_ok,t101916_ok]
  decide +kernel
def t62918 : CertTree := (.branch false t101907 [(2,t101908),(6,t101909),(7,t101910),(8,t101911)])
theorem t62918_ok : checkTreeNode 11 72 9 [5,1,0,8,3,4,0,0,0,2] [] [] t62918 = true := by
  dsimp only [t62918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101907_ok,t101908_ok,t101909_ok,t101910_ok,t101911_ok]
  decide +kernel
def t62917 : CertTree := (.advance 1 3 t101906)
theorem t62917_ok : checkTreeNode 11 72 9 [5,1,8,0,3,4,0,0,0,2] [] [] t62917 = true := by
  dsimp only [t62917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101906_ok]
  decide +kernel
def t62916 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t62916_ok : checkTreeNode 11 72 9 [5,1,0,0,3,4,0,0,0,2] [8] [] t62916 = true := by
  decide +kernel
def t32114 : CertTree := (.branch false t62916 [(2,t62917),(3,t62918),(6,t62919),(7,t62920),(8,t62921)])
theorem t32114_ok : checkTreeNode 11 72 8 [5,1,0,0,3,4,0,0,0,2] [] [] t32114 = true := by
  dsimp only [t32114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62916_ok,t62917_ok,t62918_ok,t62919_ok,t62920_ok,t62921_ok]
  decide +kernel
def t13507 : CertTree := (.dual 16 [(1,p 0x2a51cc28e51e68c310b),(1,p 0xf1ce6163863107),(1,p 0x1ce7163863105),(3,p 0x5)] [])
theorem t13507_ok : checkTreeNode 11 72 7 [0,1,0,0,3,4,0,5,6,2] [] [] t13507 = true := by
  decide +kernel
def t13506 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t13506_ok : checkTreeNode 11 72 7 [0,1,0,0,3,4,6,5,0,2] [] [] t13506 = true := by
  decide +kernel
def t13505 : CertTree := (.dual 9997 [(833,p 0xa94941528e610728839068c310d),(1111,p 0xa929405)] [])
theorem t13505_ok : checkTreeNode 11 72 7 [0,1,0,6,3,4,0,5,0,2] [] [] t13505 = true := by
  decide +kernel
def t13504 : CertTree := (.conflictDup 1 3 4 6)
theorem t13504_ok : checkTreeNode 11 72 7 [0,1,6,0,3,4,0,5,0,2] [] [] t13504 = true := by
  decide +kernel
def t13503 : CertTree := (.conflictDup 0 2 4 6)
theorem t13503_ok : checkTreeNode 11 72 7 [6,1,0,0,3,4,0,5,0,2] [] [] t13503 = true := by
  decide +kernel
def t13502 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e68a310b),(2,p 0x1529282a41cc1ce51a5883109),(2,p 0xa94940f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t13502_ok : checkTreeNode 11 72 7 [0,1,0,0,3,4,0,5,0,2] [6] [] t13502 = true := by
  decide +kernel
def t13501 : CertTree := (.advance 4 6 t32114)
theorem t13501_ok : checkTreeNode 11 72 7 [5,1,0,0,3,4,0,0,0,2] [] [] t13501 = true := by
  dsimp only [t13501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32114_ok]
  decide +kernel
def t4383 : CertTree := (.conflictDup 4 6 8 10)
theorem t4383_ok : checkTreeNode 11 72 6 [0,1,0,0,3,4,0,0,5,2] [] [] t4383 = true := by
  decide +kernel
def t4382 : CertTree := (.branch false t13502 [(0,t13503),(2,t13504),(3,t13505),(6,t13506),(8,t13507)])
theorem t4382_ok : checkTreeNode 11 72 6 [0,1,0,0,3,4,0,5,0,2] [] [] t4382 = true := by
  dsimp only [t4382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13502_ok,t13503_ok,t13504_ok,t13505_ok,t13506_ok,t13507_ok]
  decide +kernel
def t4381 : CertTree := (.dual 9998 [(431,p 0x1554a41c520c29052278e310d),(86,p 0x1554a41c520c29051e58a3107),(1681,p 0x5512107123863105),(733,p 0x2929084205)] [])
theorem t4381_ok : checkTreeNode 11 72 6 [0,1,0,0,3,4,5,0,0,2] [] [] t4381 = true := by
  decide +kernel
def t4380 : CertTree := (.dual 9999 [(909,p 0x1555520e610728739068c310b),(1818,p 0x2a88e7385),(909,p 0x9908405)] [])
theorem t4380_ok : checkTreeNode 11 72 6 [0,1,0,5,3,4,0,0,0,2] [] [] t4380 = true := by
  decide +kernel
def t4379 : CertTree := (.dual 9999 [(714,p 0x1555528e614728f1c830c410d),(715,p 0xa908405),(714,p 0xa908403),(3571,p 0x3)] [])
theorem t4379_ok : checkTreeNode 11 72 6 [0,1,5,0,3,4,0,0,0,2] [] [] t4379 = true := by
  decide +kernel
def t4378 : CertTree := (.advance 0 2 t13501)
theorem t4378_ok : checkTreeNode 11 72 6 [5,1,0,0,3,4,0,0,0,2] [] [] t4378 = true := by
  dsimp only [t4378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13501_ok]
  decide +kernel
def t4377 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc20e51e68a310b),(2,p 0x2aaaa41cc1ce51a5883109),(2,p 0x1554f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t4377_ok : checkTreeNode 11 72 6 [0,1,0,0,3,4,0,0,0,2] [5] [] t4377 = true := by
  decide +kernel
def t1100 : CertTree := (.branch false t4377 [(0,t4378),(2,t4379),(3,t4380),(6,t4381),(7,t4382),(8,t4383)])
theorem t1100_ok : checkTreeNode 11 72 5 [0,1,0,0,3,4,0,0,0,2] [] [] t1100 = true := by
  dsimp only [t1100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4377_ok,t4378_ok,t4379_ok,t4380_ok,t4381_ok,t4382_ok,t4383_ok]
  decide +kernel
end Pure11L72
