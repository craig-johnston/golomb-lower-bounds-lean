import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228764 : CertTree := (.conflictDup 3 7 7 10)
theorem t228764_ok : checkTreeNode 11 72 17 [1,6,14,12,3,8,2,16,4,5] [] [] t228764 = true := by
  decide +kernel
def t228763 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t228763_ok : checkTreeNode 11 72 17 [1,6,14,12,3,8,2,0,4,5] [16] [] t228763 = true := by
  decide +kernel
def t226326 : CertTree := (.branch false t228763 [(7,t228764)])
theorem t226326_ok : checkTreeNode 11 72 16 [1,6,14,12,3,8,2,0,4,5] [] [] t226326 = true := by
  dsimp only [t226326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228763_ok,t228764_ok]
  decide +kernel
def t226325 : CertTree := (.conflictDup 0 3 7 9)
theorem t226325_ok : checkTreeNode 11 72 16 [1,6,12,14,3,8,2,15,4,5] [] [] t226325 = true := by
  decide +kernel
def t226324 : CertTree := (.dual 13 [(1,p 0x15290714830a4144208)] [])
theorem t226324_ok : checkTreeNode 11 72 16 [1,6,12,14,3,8,2,0,4,5] [15] [] t226324 = true := by
  decide +kernel
def t221442 : CertTree := (.conflictDup 3 6 7 10)
theorem t221442_ok : checkTreeNode 11 72 15 [1,6,0,12,3,8,2,14,4,5] [] [] t221442 = true := by
  decide +kernel
def t221441 : CertTree := (.advance 3 5 t226326)
theorem t221441_ok : checkTreeNode 11 72 15 [1,6,14,12,3,8,2,0,4,5] [] [] t221441 = true := by
  dsimp only [t221441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226326_ok]
  decide +kernel
def t221440 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t221440_ok : checkTreeNode 11 72 15 [1,6,0,12,3,8,2,0,4,5] [14] [] t221440 = true := by
  decide +kernel
def t221439 : CertTree := (.conflictDup 1 3 7 9)
theorem t221439_ok : checkTreeNode 11 72 15 [1,6,12,0,3,8,2,14,4,5] [] [] t221439 = true := by
  decide +kernel
def t221438 : CertTree := (.branch false t226324 [(7,t226325)])
theorem t221438_ok : checkTreeNode 11 72 15 [1,6,12,14,3,8,2,0,4,5] [] [] t221438 = true := by
  dsimp only [t221438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226324_ok,t226325_ok]
  decide +kernel
def t221437 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t221437_ok : checkTreeNode 11 72 15 [1,6,12,0,3,8,2,0,4,5] [14] [] t221437 = true := by
  decide +kernel
def t221436 : CertTree := (.conflictDup 3 7 7 10)
theorem t221436_ok : checkTreeNode 11 72 15 [1,6,0,8,3,10,2,14,4,5] [] [] t221436 = true := by
  decide +kernel
def t221435 : CertTree := (.conflictDup 0 3 3 6)
theorem t221435_ok : checkTreeNode 11 72 15 [1,6,14,8,3,10,2,0,4,5] [] [] t221435 = true := by
  decide +kernel
def t221434 : CertTree := (.dual 9 [(1,p 0xa948388418420a2c518828c2)] [])
theorem t221434_ok : checkTreeNode 11 72 15 [1,6,0,8,3,10,2,0,4,5] [14] [] t221434 = true := by
  decide +kernel
def t210202 : CertTree := (.branch false t221440 [(2,t221441),(7,t221442)])
theorem t210202_ok : checkTreeNode 11 72 14 [1,6,0,12,3,8,2,0,4,5] [] [] t210202 = true := by
  dsimp only [t210202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221440_ok,t221441_ok,t221442_ok]
  decide +kernel
def t210201 : CertTree := (.branch false t221437 [(3,t221438),(7,t221439)])
theorem t210201_ok : checkTreeNode 11 72 14 [1,6,12,0,3,8,2,0,4,5] [] [] t210201 = true := by
  dsimp only [t210201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221437_ok,t221438_ok,t221439_ok]
  decide +kernel
def t210200 : CertTree := (.conflictDup 4 6 6 9)
theorem t210200_ok : checkTreeNode 11 72 14 [1,6,0,8,3,13,2,10,4,5] [] [] t210200 = true := by
  decide +kernel
def t210199 : CertTree := (.conflictDup 1 3 7 10)
theorem t210199_ok : checkTreeNode 11 72 14 [1,6,13,8,3,0,2,10,4,5] [] [] t210199 = true := by
  decide +kernel
def t210198 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210198_ok : checkTreeNode 11 72 14 [1,6,0,8,3,0,2,10,4,5] [13] [] t210198 = true := by
  decide +kernel
def t210197 : CertTree := (.branch false t221434 [(2,t221435),(7,t221436)])
theorem t210197_ok : checkTreeNode 11 72 14 [1,6,0,8,3,10,2,0,4,5] [] [] t210197 = true := by
  dsimp only [t210197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221434_ok,t221435_ok,t221436_ok]
  decide +kernel
def t210196 : CertTree := (.conflictDup 4 6 7 9)
theorem t210196_ok : checkTreeNode 11 72 14 [1,8,0,4,3,13,2,10,6,5] [] [] t210196 = true := by
  decide +kernel
def t210195 : CertTree := (.conflictDup 1 3 7 10)
theorem t210195_ok : checkTreeNode 11 72 14 [1,8,13,4,3,0,2,10,6,5] [] [] t210195 = true := by
  decide +kernel
def t210194 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210194_ok : checkTreeNode 11 72 14 [1,8,0,4,3,0,2,10,6,5] [13] [] t210194 = true := by
  decide +kernel
def t210193 : CertTree := (.conflictDup 5 7 7 9)
theorem t210193_ok : checkTreeNode 11 72 14 [1,8,0,4,3,13,2,10,5,6] [] [] t210193 = true := by
  decide +kernel
def t210192 : CertTree := (.conflictDup 1 3 7 10)
theorem t210192_ok : checkTreeNode 11 72 14 [1,8,13,4,3,0,2,10,5,6] [] [] t210192 = true := by
  decide +kernel
def t210191 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210191_ok : checkTreeNode 11 72 14 [1,8,0,4,3,0,2,10,5,6] [13] [] t210191 = true := by
  decide +kernel
def t188249 : CertTree := (.dual 6 [(1,p 0xf2c318818c2)] [])
theorem t188249_ok : checkTreeNode 11 72 13 [1,6,0,0,3,8,2,12,4,5] [] [] t188249 = true := by
  decide +kernel
def t188248 : CertTree := (.advance 4 7 t210202)
theorem t188248_ok : checkTreeNode 11 72 13 [1,6,0,12,3,8,2,0,4,5] [] [] t188248 = true := by
  dsimp only [t188248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210202_ok]
  decide +kernel
def t188247 : CertTree := (.advance 4 7 t210201)
theorem t188247_ok : checkTreeNode 11 72 13 [1,6,12,0,3,8,2,0,4,5] [] [] t188247 = true := by
  dsimp only [t188247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210201_ok]
  decide +kernel
def t188246 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t188246_ok : checkTreeNode 11 72 13 [1,6,0,0,3,8,2,0,4,5] [12] [] t188246 = true := by
  decide +kernel
def t188245 : CertTree := (.branch false t210198 [(2,t210199),(5,t210200)])
theorem t188245_ok : checkTreeNode 11 72 13 [1,6,0,8,3,0,2,10,4,5] [] [] t188245 = true := by
  dsimp only [t188245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210198_ok,t210199_ok,t210200_ok]
  decide +kernel
def t188244 : CertTree := (.advance 4 6 t210197)
theorem t188244_ok : checkTreeNode 11 72 13 [1,6,0,8,3,10,2,0,4,5] [] [] t188244 = true := by
  dsimp only [t188244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210197_ok]
  decide +kernel
def t188243 : CertTree := (.conflictDup 2 5 7 10)
theorem t188243_ok : checkTreeNode 11 72 13 [1,6,10,8,3,0,2,12,4,5] [] [] t188243 = true := by
  decide +kernel
def t188242 : CertTree := (.conflictDup 0 3 4 7)
theorem t188242_ok : checkTreeNode 11 72 13 [1,6,10,8,3,12,2,0,4,5] [] [] t188242 = true := by
  decide +kernel
def t188241 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t188241_ok : checkTreeNode 11 72 13 [1,6,10,8,3,0,2,0,4,5] [12] [] t188241 = true := by
  decide +kernel
def t188240 : CertTree := (.branch false t210194 [(2,t210195),(5,t210196)])
theorem t188240_ok : checkTreeNode 11 72 13 [1,8,0,4,3,0,2,10,6,5] [] [] t188240 = true := by
  dsimp only [t188240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210194_ok,t210195_ok,t210196_ok]
  decide +kernel
def t188239 : CertTree := (.branch false t210191 [(2,t210192),(5,t210193)])
theorem t188239_ok : checkTreeNode 11 72 13 [1,8,0,4,3,0,2,10,5,6] [] [] t188239 = true := by
  dsimp only [t188239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210191_ok,t210192_ok,t210193_ok]
  decide +kernel
def t157705 : CertTree := (.branch false t188246 [(2,t188247),(3,t188248),(7,t188249)])
theorem t157705_ok : checkTreeNode 11 72 12 [1,6,0,0,3,8,2,0,4,5] [] [] t157705 = true := by
  dsimp only [t157705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188246_ok,t188247_ok,t188248_ok,t188249_ok]
  decide +kernel
def t157704 : CertTree := (.advance 6 8 t188245)
theorem t157704_ok : checkTreeNode 11 72 12 [1,6,0,8,3,0,2,10,4,5] [] [] t157704 = true := by
  dsimp only [t157704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188245_ok]
  decide +kernel
def t157703 : CertTree := (.advance 5 7 t188244)
theorem t157703_ok : checkTreeNode 11 72 12 [1,6,0,8,3,10,2,0,4,5] [] [] t157703 = true := by
  dsimp only [t157703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188244_ok]
  decide +kernel
def t157702 : CertTree := (.branch false t188241 [(5,t188242),(7,t188243)])
theorem t157702_ok : checkTreeNode 11 72 12 [1,6,10,8,3,0,2,0,4,5] [] [] t157702 = true := by
  dsimp only [t157702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188241_ok,t188242_ok,t188243_ok]
  decide +kernel
def t157701 : CertTree := (.conflictDup 0 3 7 9)
theorem t157701_ok : checkTreeNode 11 72 12 [1,6,8,10,3,0,2,11,4,5] [] [] t157701 = true := by
  decide +kernel
def t157700 : CertTree := (.conflictDup 3 5 5 7)
theorem t157700_ok : checkTreeNode 11 72 12 [1,6,8,10,3,11,2,0,4,5] [] [] t157700 = true := by
  decide +kernel
def t157699 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t157699_ok : checkTreeNode 11 72 12 [1,6,8,10,3,0,2,0,4,5] [11] [] t157699 = true := by
  decide +kernel
def t157698 : CertTree := (.conflictDup 4 6 7 9)
theorem t157698_ok : checkTreeNode 11 72 12 [1,7,0,9,3,11,2,4,10,5] [] [] t157698 = true := by
  decide +kernel
def t157697 : CertTree := (.conflictDup 0 3 7 10)
theorem t157697_ok : checkTreeNode 11 72 12 [1,7,11,9,3,0,2,4,10,5] [] [] t157697 = true := by
  decide +kernel
def t157696 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157696_ok : checkTreeNode 11 72 12 [1,7,0,9,3,0,2,4,10,5] [11] [] t157696 = true := by
  decide +kernel
def t157695 : CertTree := (.advance 6 8 t188240)
theorem t157695_ok : checkTreeNode 11 72 12 [1,8,0,4,3,0,2,10,6,5] [] [] t157695 = true := by
  dsimp only [t157695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188240_ok]
  decide +kernel
def t157694 : CertTree := (.advance 6 8 t188239)
theorem t157694_ok : checkTreeNode 11 72 12 [1,8,0,4,3,0,2,10,5,6] [] [] t157694 = true := by
  dsimp only [t157694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188239_ok]
  decide +kernel
def t120715 : CertTree := (.conflictDup 0 3 7 9)
theorem t120715_ok : checkTreeNode 11 72 11 [1,7,6,0,3,0,2,10,4,5] [] [] t120715 = true := by
  decide +kernel
def t120714 : CertTree := (.conflictDup 1 3 4 6)
theorem t120714_ok : checkTreeNode 11 72 11 [1,7,6,0,3,10,2,0,4,5] [] [] t120714 = true := by
  decide +kernel
def t120713 : CertTree := (.conflictDup 1 3 3 5)
theorem t120713_ok : checkTreeNode 11 72 11 [1,7,6,10,3,0,2,0,4,5] [] [] t120713 = true := by
  decide +kernel
def t120712 : CertTree := (.dual 4 [(1,p 0xa90838f1cc5162906)] [])
theorem t120712_ok : checkTreeNode 11 72 11 [1,7,6,0,3,0,2,0,4,5] [10] [] t120712 = true := by
  decide +kernel
def t120711 : CertTree := (.advance 4 6 t157705)
theorem t120711_ok : checkTreeNode 11 72 11 [1,6,0,0,3,8,2,0,4,5] [] [] t120711 = true := by
  dsimp only [t120711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157705_ok]
  decide +kernel
def t120710 : CertTree := (.advance 3 5 t157704)
theorem t120710_ok : checkTreeNode 11 72 11 [1,6,0,8,3,0,2,10,4,5] [] [] t120710 = true := by
  dsimp only [t120710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157704_ok]
  decide +kernel
def t120709 : CertTree := (.advance 3 5 t157703)
theorem t120709_ok : checkTreeNode 11 72 11 [1,6,0,8,3,10,2,0,4,5] [] [] t120709 = true := by
  dsimp only [t120709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157703_ok]
  decide +kernel
def t120708 : CertTree := (.advance 3 5 t157702)
theorem t120708_ok : checkTreeNode 11 72 11 [1,6,10,8,3,0,2,0,4,5] [] [] t120708 = true := by
  dsimp only [t120708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157702_ok]
  decide +kernel
def t120707 : CertTree := (.dual 10 [(1,p 0x2a520e44831439882c518828c2),(1,p 0x421034631418c6)] [])
theorem t120707_ok : checkTreeNode 11 72 11 [1,6,0,8,3,0,2,0,4,5] [10] [] t120707 = true := by
  decide +kernel
def t120706 : CertTree := (.conflictDup 1 3 7 9)
theorem t120706_ok : checkTreeNode 11 72 11 [1,6,8,0,3,0,2,10,4,5] [] [] t120706 = true := by
  decide +kernel
def t120705 : CertTree := (.conflictDup 0 3 4 7)
theorem t120705_ok : checkTreeNode 11 72 11 [1,6,8,0,3,10,2,0,4,5] [] [] t120705 = true := by
  decide +kernel
def t120704 : CertTree := (.branch false t157699 [(5,t157700),(7,t157701)])
theorem t120704_ok : checkTreeNode 11 72 11 [1,6,8,10,3,0,2,0,4,5] [] [] t120704 = true := by
  dsimp only [t120704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157699_ok,t157700_ok,t157701_ok]
  decide +kernel
def t120703 : CertTree := (.dual 4 [(1,p 0xa90838f1cc5162906)] [])
theorem t120703_ok : checkTreeNode 11 72 11 [1,6,8,0,3,0,2,0,4,5] [10] [] t120703 = true := by
  decide +kernel
def t120702 : CertTree := (.conflictDup 4 6 7 9)
theorem t120702_ok : checkTreeNode 11 72 11 [1,7,0,0,3,10,2,4,9,5] [] [] t120702 = true := by
  decide +kernel
def t120701 : CertTree := (.conflictDup 3 5 7 9)
theorem t120701_ok : checkTreeNode 11 72 11 [1,7,0,10,3,0,2,4,9,5] [] [] t120701 = true := by
  decide +kernel
def t120700 : CertTree := (.conflictDup 0 3 7 10)
theorem t120700_ok : checkTreeNode 11 72 11 [1,7,10,0,3,0,2,4,9,5] [] [] t120700 = true := by
  decide +kernel
def t120699 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t120699_ok : checkTreeNode 11 72 11 [1,7,0,0,3,0,2,4,9,5] [10] [] t120699 = true := by
  decide +kernel
def t120698 : CertTree := (.branch false t157696 [(2,t157697),(5,t157698)])
theorem t120698_ok : checkTreeNode 11 72 11 [1,7,0,9,3,0,2,4,10,5] [] [] t120698 = true := by
  dsimp only [t120698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157696_ok,t157697_ok,t157698_ok]
  decide +kernel
def t120697 : CertTree := (.conflictDup 3 5 5 7)
theorem t120697_ok : checkTreeNode 11 72 11 [1,7,0,9,3,10,2,4,0,5] [] [] t120697 = true := by
  decide +kernel
def t120696 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t120696_ok : checkTreeNode 11 72 11 [1,7,10,9,3,0,2,4,0,5] [] [] t120696 = true := by
  decide +kernel
def t120695 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t120695_ok : checkTreeNode 11 72 11 [1,7,0,9,3,0,2,4,0,5] [10] [] t120695 = true := by
  decide +kernel
def t120694 : CertTree := (.conflictDup 1 3 6 9)
theorem t120694_ok : checkTreeNode 11 72 11 [1,7,9,0,3,0,2,4,10,5] [] [] t120694 = true := by
  decide +kernel
def t120693 : CertTree := (.conflictDup 1 3 5 8)
theorem t120693_ok : checkTreeNode 11 72 11 [1,7,9,0,3,10,2,4,0,5] [] [] t120693 = true := by
  decide +kernel
def t120692 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t120692_ok : checkTreeNode 11 72 11 [1,7,9,10,3,0,2,4,0,5] [] [] t120692 = true := by
  decide +kernel
def t120691 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t120691_ok : checkTreeNode 11 72 11 [1,7,9,0,3,0,2,4,0,5] [10] [] t120691 = true := by
  decide +kernel
def t120690 : CertTree := (.advance 8 10 t157695)
theorem t120690_ok : checkTreeNode 11 72 11 [1,8,0,4,3,0,2,10,6,5] [] [] t120690 = true := by
  dsimp only [t120690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157695_ok]
  decide +kernel
def t120689 : CertTree := (.dual 13 [(1,p 0x1529071483094144a083c618830c2)] [])
theorem t120689_ok : checkTreeNode 11 72 11 [1,8,0,4,3,10,2,0,6,5] [] [] t120689 = true := by
  decide +kernel
def t120688 : CertTree := (.dual 9998 [(667,p 0x2a520e4c73143988),(666,p 0x2a520e4473143988)] [])
theorem t120688_ok : checkTreeNode 11 72 11 [1,8,10,4,3,0,2,0,6,5] [] [] t120688 = true := by
  decide +kernel
def t120687 : CertTree := (.dual 10 [(1,p 0x2a520e44831439882c518828c2),(1,p 0x421034631418c6)] [])
theorem t120687_ok : checkTreeNode 11 72 11 [1,8,0,4,3,0,2,0,6,5] [10] [] t120687 = true := by
  decide +kernel
def t120686 : CertTree := (.advance 8 10 t157694)
theorem t120686_ok : checkTreeNode 11 72 11 [1,8,0,4,3,0,2,10,5,6] [] [] t120686 = true := by
  dsimp only [t120686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157694_ok]
  decide +kernel
def t120685 : CertTree := (.dual 10005 [(541,p 0x15290714830a4144a083c718838c2),(270,p 0xa948389418420a2c418820c2)] [])
theorem t120685_ok : checkTreeNode 11 72 11 [1,8,0,4,3,10,2,0,5,6] [] [] t120685 = true := by
  decide +kernel
def t120684 : CertTree := (.dual 9998 [(667,p 0x2a520e4c73143988),(666,p 0x2a520e4473143988)] [])
theorem t120684_ok : checkTreeNode 11 72 11 [1,8,10,4,3,0,2,0,5,6] [] [] t120684 = true := by
  decide +kernel
def t120683 : CertTree := (.dual 10 [(1,p 0x2a520e44831439882c518828c2),(1,p 0x421034631418c6)] [])
theorem t120683_ok : checkTreeNode 11 72 11 [1,8,0,4,3,0,2,0,5,6] [10] [] t120683 = true := by
  decide +kernel
def t82179 : CertTree := (.branch false t120712 [(3,t120713),(5,t120714),(7,t120715)])
theorem t82179_ok : checkTreeNode 11 72 10 [1,7,6,0,3,0,2,0,4,5] [] [] t82179 = true := by
  dsimp only [t82179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120712_ok,t120713_ok,t120714_ok,t120715_ok]
  decide +kernel
def t82178 : CertTree := (.advance 5 7 t120711)
theorem t82178_ok : checkTreeNode 11 72 10 [1,6,0,0,3,8,2,0,4,5] [] [] t82178 = true := by
  dsimp only [t82178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120711_ok]
  decide +kernel
def t82177 : CertTree := (.branch false t120707 [(2,t120708),(5,t120709),(7,t120710)])
theorem t82177_ok : checkTreeNode 11 72 10 [1,6,0,8,3,0,2,0,4,5] [] [] t82177 = true := by
  dsimp only [t82177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120707_ok,t120708_ok,t120709_ok,t120710_ok]
  decide +kernel
def t82176 : CertTree := (.branch false t120703 [(3,t120704),(5,t120705),(7,t120706)])
theorem t82176_ok : checkTreeNode 11 72 10 [1,6,8,0,3,0,2,0,4,5] [] [] t82176 = true := by
  dsimp only [t82176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120703_ok,t120704_ok,t120705_ok,t120706_ok]
  decide +kernel
def t82175 : CertTree := (.conflictDup 0 3 7 9)
theorem t82175_ok : checkTreeNode 11 72 10 [1,7,5,0,3,0,2,9,4,6] [] [] t82175 = true := by
  decide +kernel
def t82174 : CertTree := (.conflictDup 1 3 4 6)
theorem t82174_ok : checkTreeNode 11 72 10 [1,7,5,0,3,9,2,0,4,6] [] [] t82174 = true := by
  decide +kernel
def t82173 : CertTree := (.conflictDup 1 3 3 5)
theorem t82173_ok : checkTreeNode 11 72 10 [1,7,5,9,3,0,2,0,4,6] [] [] t82173 = true := by
  decide +kernel
def t82172 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t82172_ok : checkTreeNode 11 72 10 [1,7,5,0,3,0,2,0,4,6] [9] [] t82172 = true := by
  decide +kernel
def t82171 : CertTree := (.conflictDup 5 7 8 10)
theorem t82171_ok : checkTreeNode 11 72 10 [1,5,0,0,3,9,2,8,4,7] [] [] t82171 = true := by
  decide +kernel
def t82170 : CertTree := (.conflictDup 3 5 7 9)
theorem t82170_ok : checkTreeNode 11 72 10 [1,5,0,9,3,0,2,8,4,7] [] [] t82170 = true := by
  decide +kernel
def t82169 : CertTree := (.conflictDup 1 3 6 9)
theorem t82169_ok : checkTreeNode 11 72 10 [1,5,9,0,3,0,2,8,4,7] [] [] t82169 = true := by
  decide +kernel
def t82168 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t82168_ok : checkTreeNode 11 72 10 [1,5,0,0,3,0,2,8,4,7] [9] [] t82168 = true := by
  decide +kernel
def t82167 : CertTree := (.conflictDup 6 8 8 10)
theorem t82167_ok : checkTreeNode 11 72 10 [1,5,8,0,3,0,2,9,4,7] [] [] t82167 = true := by
  decide +kernel
def t82166 : CertTree := (.conflictDup 5 7 8 10)
theorem t82166_ok : checkTreeNode 11 72 10 [1,5,8,0,3,9,2,0,4,7] [] [] t82166 = true := by
  decide +kernel
def t82165 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t82165_ok : checkTreeNode 11 72 10 [1,5,8,9,3,0,2,0,4,7] [] [] t82165 = true := by
  decide +kernel
def t82164 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t82164_ok : checkTreeNode 11 72 10 [1,5,8,0,3,0,2,0,4,7] [9] [] t82164 = true := by
  decide +kernel
def t82163 : CertTree := (.branch false t120699 [(2,t120700),(3,t120701),(5,t120702)])
theorem t82163_ok : checkTreeNode 11 72 10 [1,7,0,0,3,0,2,4,9,5] [] [] t82163 = true := by
  dsimp only [t82163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120699_ok,t120700_ok,t120701_ok,t120702_ok]
  decide +kernel
def t82162 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t82162_ok : checkTreeNode 11 72 10 [1,7,0,0,3,9,2,4,0,5] [] [] t82162 = true := by
  decide +kernel
def t82161 : CertTree := (.branch false t120695 [(2,t120696),(5,t120697),(8,t120698)])
theorem t82161_ok : checkTreeNode 11 72 10 [1,7,0,9,3,0,2,4,0,5] [] [] t82161 = true := by
  dsimp only [t82161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120695_ok,t120696_ok,t120697_ok,t120698_ok]
  decide +kernel
def t82160 : CertTree := (.branch false t120691 [(3,t120692),(5,t120693),(8,t120694)])
theorem t82160_ok : checkTreeNode 11 72 10 [1,7,9,0,3,0,2,4,0,5] [] [] t82160 = true := by
  dsimp only [t82160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120691_ok,t120692_ok,t120693_ok,t120694_ok]
  decide +kernel
def t82159 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t82159_ok : checkTreeNode 11 72 10 [1,7,0,0,3,0,2,4,0,5] [9] [] t82159 = true := by
  decide +kernel
def t82158 : CertTree := (.conflictDup 5 7 8 10)
theorem t82158_ok : checkTreeNode 11 72 10 [1,0,0,4,3,9,2,8,6,5] [] [] t82158 = true := by
  decide +kernel
def t82157 : CertTree := (.conflictDup 2 5 6 9)
theorem t82157_ok : checkTreeNode 11 72 10 [1,0,9,4,3,0,2,8,6,5] [] [] t82157 = true := by
  decide +kernel
def t82156 : CertTree := (.conflictDup 0 2 6 8)
theorem t82156_ok : checkTreeNode 11 72 10 [1,9,0,4,3,0,2,8,6,5] [] [] t82156 = true := by
  decide +kernel
def t82155 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t82155_ok : checkTreeNode 11 72 10 [1,0,0,4,3,0,2,8,6,5] [9] [] t82155 = true := by
  decide +kernel
def t82154 : CertTree := (.branch false t120687 [(2,t120688),(5,t120689),(7,t120690)])
theorem t82154_ok : checkTreeNode 11 72 10 [1,8,0,4,3,0,2,0,6,5] [] [] t82154 = true := by
  dsimp only [t82154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120687_ok,t120688_ok,t120689_ok,t120690_ok]
  decide +kernel
def t82153 : CertTree := (.branch false t120683 [(2,t120684),(5,t120685),(7,t120686)])
theorem t82153_ok : checkTreeNode 11 72 10 [1,8,0,4,3,0,2,0,5,6] [] [] t82153 = true := by
  dsimp only [t82153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120683_ok,t120684_ok,t120685_ok,t120686_ok]
  decide +kernel
def t48330 : CertTree := (.conflictDup 3 5 6 8)
theorem t48330_ok : checkTreeNode 11 72 9 [1,0,6,7,3,0,2,8,4,5] [] [] t48330 = true := by
  decide +kernel
def t48329 : CertTree := (.conflictDup 3 5 5 7)
theorem t48329_ok : checkTreeNode 11 72 9 [1,0,6,7,3,8,2,0,4,5] [] [] t48329 = true := by
  decide +kernel
def t48328 : CertTree := (.conflictDup 0 2 8 10)
theorem t48328_ok : checkTreeNode 11 72 9 [1,8,6,7,3,0,2,0,4,5] [] [] t48328 = true := by
  decide +kernel
def t48327 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t48327_ok : checkTreeNode 11 72 9 [1,0,6,7,3,0,2,0,4,5] [8] [] t48327 = true := by
  decide +kernel
def t48326 : CertTree := (.advance 8 10 t82179)
theorem t48326_ok : checkTreeNode 11 72 9 [1,7,6,0,3,0,2,0,4,5] [] [] t48326 = true := by
  dsimp only [t48326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82179_ok]
  decide +kernel
def t48325 : CertTree := (.dual 4 [(1,p 0x78e628b1c318818c2),(1,p 0x1618c6)] [])
theorem t48325_ok : checkTreeNode 11 72 9 [1,6,0,0,3,0,2,8,4,5] [] [] t48325 = true := by
  decide +kernel
def t48324 : CertTree := (.advance 8 10 t82178)
theorem t48324_ok : checkTreeNode 11 72 9 [1,6,0,0,3,8,2,0,4,5] [] [] t48324 = true := by
  dsimp only [t48324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82178_ok]
  decide +kernel
def t48323 : CertTree := (.advance 8 10 t82177)
theorem t48323_ok : checkTreeNode 11 72 9 [1,6,0,8,3,0,2,0,4,5] [] [] t48323 = true := by
  dsimp only [t48323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82177_ok]
  decide +kernel
def t48322 : CertTree := (.advance 8 10 t82176)
theorem t48322_ok : checkTreeNode 11 72 9 [1,6,8,0,3,0,2,0,4,5] [] [] t48322 = true := by
  dsimp only [t48322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82176_ok]
  decide +kernel
def t48321 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(417,p 0x54941c78e628b1c318818c2),(417,p 0x4c841c78e628b1c318818c2)] [])
theorem t48321_ok : checkTreeNode 11 72 9 [1,6,0,0,3,0,2,0,4,5] [8] [] t48321 = true := by
  decide +kernel
def t48320 : CertTree := (.branch false t82172 [(3,t82173),(5,t82174),(7,t82175)])
theorem t48320_ok : checkTreeNode 11 72 9 [1,7,5,0,3,0,2,0,4,6] [] [] t48320 = true := by
  dsimp only [t48320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82172_ok,t82173_ok,t82174_ok,t82175_ok]
  decide +kernel
def t48319 : CertTree := (.conflictDup 0 3 8 10)
theorem t48319_ok : checkTreeNode 11 72 9 [1,6,5,0,3,0,2,0,4,8] [] [] t48319 = true := by
  decide +kernel
def t48318 : CertTree := (.conflictDup 0 3 7 9)
theorem t48318_ok : checkTreeNode 11 72 9 [1,6,5,0,3,0,2,8,4,0] [] [] t48318 = true := by
  decide +kernel
def t48317 : CertTree := (.conflictDup 1 3 4 6)
theorem t48317_ok : checkTreeNode 11 72 9 [1,6,5,0,3,8,2,0,4,0] [] [] t48317 = true := by
  decide +kernel
def t48316 : CertTree := (.conflictDup 1 3 3 5)
theorem t48316_ok : checkTreeNode 11 72 9 [1,6,5,8,3,0,2,0,4,0] [] [] t48316 = true := by
  decide +kernel
def t48315 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t48315_ok : checkTreeNode 11 72 9 [1,6,5,0,3,0,2,0,4,0] [8] [] t48315 = true := by
  decide +kernel
def t48314 : CertTree := (.branch false t82168 [(2,t82169),(3,t82170),(5,t82171)])
theorem t48314_ok : checkTreeNode 11 72 9 [1,5,0,0,3,0,2,8,4,7] [] [] t48314 = true := by
  dsimp only [t48314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82168_ok,t82169_ok,t82170_ok,t82171_ok]
  decide +kernel
def t48313 : CertTree := (.conflictDup 4 6 8 10)
theorem t48313_ok : checkTreeNode 11 72 9 [1,5,0,0,3,8,2,0,4,7] [] [] t48313 = true := by
  decide +kernel
def t48312 : CertTree := (.conflictDup 3 5 8 10)
theorem t48312_ok : checkTreeNode 11 72 9 [1,5,0,8,3,0,2,0,4,7] [] [] t48312 = true := by
  decide +kernel
def t48311 : CertTree := (.branch false t82164 [(3,t82165),(5,t82166),(7,t82167)])
theorem t48311_ok : checkTreeNode 11 72 9 [1,5,8,0,3,0,2,0,4,7] [] [] t48311 = true := by
  dsimp only [t48311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82164_ok,t82165_ok,t82166_ok,t82167_ok]
  decide +kernel
def t48310 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t48310_ok : checkTreeNode 11 72 9 [1,5,0,0,3,0,2,0,4,7] [8] [] t48310 = true := by
  decide +kernel
def t48309 : CertTree := (.conflictDup 1 3 8 10)
theorem t48309_ok : checkTreeNode 11 72 9 [1,5,7,0,3,0,2,0,4,8] [] [] t48309 = true := by
  decide +kernel
def t48308 : CertTree := (.conflictDup 1 3 7 9)
theorem t48308_ok : checkTreeNode 11 72 9 [1,5,7,0,3,0,2,8,4,0] [] [] t48308 = true := by
  decide +kernel
def t48307 : CertTree := (.conflictDup 0 3 4 7)
theorem t48307_ok : checkTreeNode 11 72 9 [1,5,7,0,3,8,2,0,4,0] [] [] t48307 = true := by
  decide +kernel
def t48306 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c98e62873103986),(1153,p 0x1529492a4a0e4463143188),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t48306_ok : checkTreeNode 11 72 9 [1,5,7,8,3,0,2,0,4,0] [] [] t48306 = true := by
  decide +kernel
def t48305 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t48305_ok : checkTreeNode 11 72 9 [1,5,7,0,3,0,2,0,4,0] [8] [] t48305 = true := by
  decide +kernel
def t48304 : CertTree := (.dual 10005 [(455,p 0xa9262883105962882),(909,p 0x44731458e1882),(1363,p 0x38a1082)] [])
theorem t48304_ok : checkTreeNode 11 72 9 [1,0,0,7,3,0,2,4,8,5] [] [] t48304 = true := by
  decide +kernel
def t48303 : CertTree := (.conflictDup 3 5 5 7)
theorem t48303_ok : checkTreeNode 11 72 9 [1,0,0,7,3,8,2,4,0,5] [] [] t48303 = true := by
  decide +kernel
def t48302 : CertTree := (.dual 8 [(1,p 0x2a5250292722418a1cc4162882)] [])
theorem t48302_ok : checkTreeNode 11 72 9 [1,0,8,7,3,0,2,4,0,5] [] [] t48302 = true := by
  decide +kernel
def t48301 : CertTree := (.dual 10000 [(556,p 0x54a4a0524e4c831441882c518828c2),(555,p 0x54a4a0524e44831439882c518828c2),(2778,p 0x4a52)] [])
theorem t48301_ok : checkTreeNode 11 72 9 [1,8,0,7,3,0,2,4,0,5] [] [] t48301 = true := by
  decide +kernel
def t48300 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t48300_ok : checkTreeNode 11 72 9 [1,0,0,7,3,0,2,4,0,5] [8] [] t48300 = true := by
  decide +kernel
def t48299 : CertTree := (.branch false t82159 [(2,t82160),(3,t82161),(5,t82162),(8,t82163)])
theorem t48299_ok : checkTreeNode 11 72 9 [1,7,0,0,3,0,2,4,0,5] [] [] t48299 = true := by
  dsimp only [t48299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82159_ok,t82160_ok,t82161_ok,t82162_ok,t82163_ok]
  decide +kernel
def t48298 : CertTree := (.branch false t82155 [(1,t82156),(2,t82157),(5,t82158)])
theorem t48298_ok : checkTreeNode 11 72 9 [1,0,0,4,3,0,2,8,6,5] [] [] t48298 = true := by
  dsimp only [t48298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82155_ok,t82156_ok,t82157_ok,t82158_ok]
  decide +kernel
def t48297 : CertTree := (.conflictDup 4 6 8 10)
theorem t48297_ok : checkTreeNode 11 72 9 [1,0,0,4,3,8,2,0,6,5] [] [] t48297 = true := by
  decide +kernel
def t48296 : CertTree := (.dual 10000 [(357,p 0x2a520e4c931441881cc3162882),(893,p 0x1529071e398a1cc4162882),(714,p 0x4210)] [])
theorem t48296_ok : checkTreeNode 11 72 9 [1,0,8,4,3,0,2,0,6,5] [] [] t48296 = true := by
  decide +kernel
def t48295 : CertTree := (.advance 0 2 t82154)
theorem t48295_ok : checkTreeNode 11 72 9 [1,8,0,4,3,0,2,0,6,5] [] [] t48295 = true := by
  dsimp only [t48295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82154_ok]
  decide +kernel
def t48294 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t48294_ok : checkTreeNode 11 72 9 [1,0,0,4,3,0,2,0,6,5] [8] [] t48294 = true := by
  decide +kernel
def t48293 : CertTree := (.dual 10000 [(1111,p 0x99062873105962882),(556,p 0xa1082)] [])
theorem t48293_ok : checkTreeNode 11 72 9 [1,0,0,4,3,0,2,8,5,6] [] [] t48293 = true := by
  decide +kernel
def t48292 : CertTree := (.conflictDup 4 6 8 10)
theorem t48292_ok : checkTreeNode 11 72 9 [1,0,0,4,3,8,2,0,5,6] [] [] t48292 = true := by
  decide +kernel
def t48291 : CertTree := (.dual 10000 [(357,p 0x2a520e4c931441881cc3162882),(893,p 0x1529071e398a1cc4162882),(714,p 0x4210)] [])
theorem t48291_ok : checkTreeNode 11 72 9 [1,0,8,4,3,0,2,0,5,6] [] [] t48291 = true := by
  decide +kernel
def t48290 : CertTree := (.advance 0 2 t82153)
theorem t48290_ok : checkTreeNode 11 72 9 [1,8,0,4,3,0,2,0,5,6] [] [] t48290 = true := by
  dsimp only [t48290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82153_ok]
  decide +kernel
def t48289 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t48289_ok : checkTreeNode 11 72 9 [1,0,0,4,3,0,2,0,5,6] [8] [] t48289 = true := by
  decide +kernel
def t24381 : CertTree := (.conflictDup 6 8 8 10)
theorem t24381_ok : checkTreeNode 11 72 8 [1,0,6,0,3,0,2,7,4,5] [] [] t24381 = true := by
  decide +kernel
def t24380 : CertTree := (.conflictDup 5 7 8 10)
theorem t24380_ok : checkTreeNode 11 72 8 [1,0,6,0,3,7,2,0,4,5] [] [] t24380 = true := by
  decide +kernel
def t24379 : CertTree := (.branch false t48327 [(1,t48328),(5,t48329),(7,t48330)])
theorem t24379_ok : checkTreeNode 11 72 8 [1,0,6,7,3,0,2,0,4,5] [] [] t24379 = true := by
  dsimp only [t24379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48327_ok,t48328_ok,t48329_ok,t48330_ok]
  decide +kernel
def t24378 : CertTree := (.advance 0 2 t48326)
theorem t24378_ok : checkTreeNode 11 72 8 [1,7,6,0,3,0,2,0,4,5] [] [] t24378 = true := by
  dsimp only [t24378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48326_ok]
  decide +kernel
def t24377 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24377_ok : checkTreeNode 11 72 8 [1,0,6,0,3,0,2,0,4,5] [7] [] t24377 = true := by
  decide +kernel
def t24376 : CertTree := (.branch false t48321 [(2,t48322),(3,t48323),(5,t48324),(7,t48325)])
theorem t24376_ok : checkTreeNode 11 72 8 [1,6,0,0,3,0,2,0,4,5] [] [] t24376 = true := by
  dsimp only [t24376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48321_ok,t48322_ok,t48323_ok,t48324_ok,t48325_ok]
  decide +kernel
def t24375 : CertTree := (.dual 10001 [(1667,p 0x44731458e1882),(555,p 0x3c631438a1082),(1111,p 0x38a1082)] [])
theorem t24375_ok : checkTreeNode 11 72 8 [1,0,0,5,3,0,2,7,4,6] [] [] t24375 = true := by
  decide +kernel
def t24374 : CertTree := (.conflictDup 4 6 8 10)
theorem t24374_ok : checkTreeNode 11 72 8 [1,0,0,5,3,7,2,0,4,6] [] [] t24374 = true := by
  decide +kernel
def t24373 : CertTree := (.dual 8 [(1,p 0x2a520e447314398818c3162882),(1,p 0x4210)] [])
theorem t24373_ok : checkTreeNode 11 72 8 [1,0,7,5,3,0,2,0,4,6] [] [] t24373 = true := by
  decide +kernel
def t24372 : CertTree := (.conflictDup 0 2 3 5)
theorem t24372_ok : checkTreeNode 11 72 8 [1,7,0,5,3,0,2,0,4,6] [] [] t24372 = true := by
  decide +kernel
def t24371 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t24371_ok : checkTreeNode 11 72 8 [1,0,0,5,3,0,2,0,4,6] [7] [] t24371 = true := by
  decide +kernel
def t24370 : CertTree := (.dual 10000 [(1667,p 0x88e628b14830e1882),(555,p 0x1e318a14840a1082),(1111,p 0x14840a1082)] [])
theorem t24370_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,2,7,4,6] [] [] t24370 = true := by
  decide +kernel
def t24369 : CertTree := (.conflictDup 4 6 8 10)
theorem t24369_ok : checkTreeNode 11 72 8 [1,0,5,0,3,7,2,0,4,6] [] [] t24369 = true := by
  decide +kernel
def t24368 : CertTree := (.conflictDup 3 5 8 10)
theorem t24368_ok : checkTreeNode 11 72 8 [1,0,5,7,3,0,2,0,4,6] [] [] t24368 = true := by
  decide +kernel
def t24367 : CertTree := (.advance 0 2 t48320)
theorem t24367_ok : checkTreeNode 11 72 8 [1,7,5,0,3,0,2,0,4,6] [] [] t24367 = true := by
  dsimp only [t24367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48320_ok]
  decide +kernel
def t24366 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24366_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,2,0,4,6] [7] [] t24366 = true := by
  decide +kernel
def t24365 : CertTree := (.branch false t48315 [(3,t48316),(5,t48317),(7,t48318),(9,t48319)])
theorem t24365_ok : checkTreeNode 11 72 8 [1,6,5,0,3,0,2,0,4,0] [] [] t24365 = true := by
  dsimp only [t24365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48315_ok,t48316_ok,t48317_ok,t48318_ok,t48319_ok]
  decide +kernel
def t24364 : CertTree := (.branch false t48310 [(2,t48311),(3,t48312),(5,t48313),(7,t48314)])
theorem t24364_ok : checkTreeNode 11 72 8 [1,5,0,0,3,0,2,0,4,7] [] [] t24364 = true := by
  dsimp only [t24364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48310_ok,t48311_ok,t48312_ok,t48313_ok,t48314_ok]
  decide +kernel
def t24363 : CertTree := (.dual 10000 [(167,p 0x15294914a40a51c992628f2c518828c2),(166,p 0x15294914a40a51c88e628d2c418820c2),(1500,p 0x15294914a40a51c78e628b24318818c2),(1334,p 0x2a529218c61618c6)] [])
theorem t24363_ok : checkTreeNode 11 72 8 [1,5,0,0,3,0,2,7,4,0] [] [] t24363 = true := by
  decide +kernel
def t24362 : CertTree := (.dual 9999 [(204,p 0x1529492a520e29061482913c718838c2),(408,p 0x1529492a520e290614828f3c518828c2),(817,p 0x54a524990838b1c318818c2)] [])
theorem t24362_ok : checkTreeNode 11 72 8 [1,5,0,0,3,7,2,0,4,0] [] [] t24362 = true := by
  decide +kernel
def t24361 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t24361_ok : checkTreeNode 11 72 8 [1,5,0,7,3,0,2,0,4,0] [] [] t24361 = true := by
  decide +kernel
def t24360 : CertTree := (.branch false t48305 [(3,t48306),(5,t48307),(7,t48308),(9,t48309)])
theorem t24360_ok : checkTreeNode 11 72 8 [1,5,7,0,3,0,2,0,4,0] [] [] t24360 = true := by
  dsimp only [t24360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48305_ok,t48306_ok,t48307_ok,t48308_ok,t48309_ok]
  decide +kernel
def t24359 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t24359_ok : checkTreeNode 11 72 8 [1,5,0,0,3,0,2,0,4,0] [7] [] t24359 = true := by
  decide +kernel
def t24358 : CertTree := (.dual 10001 [(1667,p 0x111cc51658e1882),(555,p 0xf18c51638a1082),(1111,p 0x1638a1082)] [])
theorem t24358_ok : checkTreeNode 11 72 8 [1,0,0,0,3,0,2,4,7,5] [] [] t24358 = true := by
  decide +kernel
def t24357 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t24357_ok : checkTreeNode 11 72 8 [1,0,0,0,3,7,2,4,0,5] [] [] t24357 = true := by
  decide +kernel
def t24356 : CertTree := (.branch false t48300 [(1,t48301),(2,t48302),(5,t48303),(8,t48304)])
theorem t24356_ok : checkTreeNode 11 72 8 [1,0,0,7,3,0,2,4,0,5] [] [] t24356 = true := by
  dsimp only [t24356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48300_ok,t48301_ok,t48302_ok,t48303_ok,t48304_ok]
  decide +kernel
def t24355 : CertTree := (.dual 10002 [(833,p 0xa94940a49c890628b1483162882),(834,p 0xa94940a49c890628b14830e1882)] [])
theorem t24355_ok : checkTreeNode 11 72 8 [1,0,7,0,3,0,2,4,0,5] [] [] t24355 = true := by
  decide +kernel
def t24354 : CertTree := (.advance 0 2 t48299)
theorem t24354_ok : checkTreeNode 11 72 8 [1,7,0,0,3,0,2,4,0,5] [] [] t24354 = true := by
  dsimp only [t24354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48299_ok]
  decide +kernel
def t24353 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t24353_ok : checkTreeNode 11 72 8 [1,0,0,0,3,0,2,4,0,5] [7] [] t24353 = true := by
  decide +kernel
def t24352 : CertTree := (.branch false t48294 [(1,t48295),(2,t48296),(5,t48297),(7,t48298)])
theorem t24352_ok : checkTreeNode 11 72 8 [1,0,0,4,3,0,2,0,6,5] [] [] t24352 = true := by
  dsimp only [t24352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48294_ok,t48295_ok,t48296_ok,t48297_ok,t48298_ok]
  decide +kernel
def t24351 : CertTree := (.branch false t48289 [(1,t48290),(2,t48291),(5,t48292),(7,t48293)])
theorem t24351_ok : checkTreeNode 11 72 8 [1,0,0,4,3,0,2,0,5,6] [] [] t24351 = true := by
  dsimp only [t24351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48289_ok,t48290_ok,t48291_ok,t48292_ok,t48293_ok]
  decide +kernel
def t9733 : CertTree := (.dual 10001 [(556,p 0x1120c51658e1882),(1111,p 0xf18c51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t9733_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,2,6,4,5] [] [] t9733 = true := by
  decide +kernel
def t9732 : CertTree := (.conflictDup 4 6 8 10)
theorem t9732_ok : checkTreeNode 11 72 7 [1,0,0,0,3,6,2,0,4,5] [] [] t9732 = true := by
  decide +kernel
def t9731 : CertTree := (.conflictDup 3 5 8 10)
theorem t9731_ok : checkTreeNode 11 72 7 [1,0,0,6,3,0,2,0,4,5] [] [] t9731 = true := by
  decide +kernel
def t9730 : CertTree := (.branch false t24377 [(1,t24378),(3,t24379),(5,t24380),(7,t24381)])
theorem t9730_ok : checkTreeNode 11 72 7 [1,0,6,0,3,0,2,0,4,5] [] [] t9730 = true := by
  dsimp only [t9730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24377_ok,t24378_ok,t24379_ok,t24380_ok,t24381_ok]
  decide +kernel
def t9729 : CertTree := (.advance 0 2 t24376)
theorem t9729_ok : checkTreeNode 11 72 7 [1,6,0,0,3,0,2,0,4,5] [] [] t9729 = true := by
  dsimp only [t9729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24376_ok]
  decide +kernel
def t9728 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t9728_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,2,0,4,5] [6] [] t9728 = true := by
  decide +kernel
def t9727 : CertTree := (.branch false t24371 [(1,t24372),(2,t24373),(5,t24374),(7,t24375)])
theorem t9727_ok : checkTreeNode 11 72 7 [1,0,0,5,3,0,2,0,4,6] [] [] t9727 = true := by
  dsimp only [t9727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24371_ok,t24372_ok,t24373_ok,t24374_ok,t24375_ok]
  decide +kernel
def t9726 : CertTree := (.conflictDup 3 5 6 8)
theorem t9726_ok : checkTreeNode 11 72 7 [1,0,0,5,3,0,2,6,4,0] [] [] t9726 = true := by
  decide +kernel
def t9725 : CertTree := (.conflictDup 3 5 5 7)
theorem t9725_ok : checkTreeNode 11 72 7 [1,0,0,5,3,6,2,0,4,0] [] [] t9725 = true := by
  decide +kernel
def t9724 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t9724_ok : checkTreeNode 11 72 7 [1,0,6,5,3,0,2,0,4,0] [] [] t9724 = true := by
  decide +kernel
def t9723 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2),(2,p 0x5294)] [])
theorem t9723_ok : checkTreeNode 11 72 7 [1,6,0,5,3,0,2,0,4,0] [] [] t9723 = true := by
  decide +kernel
def t9722 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873106962882),(2,p 0x2a529254a41c88e62863105922082),(2,p 0x54a52452103c631438e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t9722_ok : checkTreeNode 11 72 7 [1,0,0,5,3,0,2,0,4,0] [6] [] t9722 = true := by
  decide +kernel
def t9721 : CertTree := (.branch false t24366 [(1,t24367),(3,t24368),(5,t24369),(7,t24370)])
theorem t9721_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,2,0,4,6] [] [] t9721 = true := by
  dsimp only [t9721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24366_ok,t24367_ok,t24368_ok,t24369_ok,t24370_ok]
  decide +kernel
def t9720 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t9720_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,2,6,4,0] [] [] t9720 = true := by
  decide +kernel
def t9719 : CertTree := (.dual 9998 [(637,p 0x1529492a520e290614828f1c831a3082),(196,p 0x54a524a94838a418520a1c840e1882),(294,p 0x2a529210840a1082),(1128,p 0x1529490a1082)] [])
theorem t9719_ok : checkTreeNode 11 72 7 [1,0,5,0,3,6,2,0,4,0] [] [] t9719 = true := by
  decide +kernel
def t9718 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t9718_ok : checkTreeNode 11 72 7 [1,0,5,6,3,0,2,0,4,0] [] [] t9718 = true := by
  decide +kernel
def t9717 : CertTree := (.advance 0 2 t24365)
theorem t9717_ok : checkTreeNode 11 72 7 [1,6,5,0,3,0,2,0,4,0] [] [] t9717 = true := by
  dsimp only [t9717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24365_ok]
  decide +kernel
def t9716 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t9716_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,2,0,4,0] [6] [] t9716 = true := by
  decide +kernel
def t9715 : CertTree := (.branch false t24359 [(2,t24360),(3,t24361),(5,t24362),(7,t24363),(9,t24364)])
theorem t9715_ok : checkTreeNode 11 72 7 [1,5,0,0,3,0,2,0,4,0] [] [] t9715 = true := by
  dsimp only [t9715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24359_ok,t24360_ok,t24361_ok,t24362_ok,t24363_ok,t24364_ok]
  decide +kernel
def t9714 : CertTree := (.branch false t24353 [(1,t24354),(2,t24355),(3,t24356),(5,t24357),(8,t24358)])
theorem t9714_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,2,4,0,5] [] [] t9714 = true := by
  dsimp only [t9714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24353_ok,t24354_ok,t24355_ok,t24356_ok,t24357_ok,t24358_ok]
  decide +kernel
def t9713 : CertTree := (.advance 3 5 t24352)
theorem t9713_ok : checkTreeNode 11 72 7 [1,0,0,4,3,0,2,0,6,5] [] [] t9713 = true := by
  dsimp only [t9713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24352_ok]
  decide +kernel
def t9712 : CertTree := (.dual 10005 [(455,p 0xa94940a49c99262883105962882),(625,p 0xa94940a49c89062873105962882),(284,p 0xa94940949c38a1082),(397,p 0x1525280a1082)] [])
theorem t9712_ok : checkTreeNode 11 72 7 [1,0,0,4,3,0,2,6,0,5] [] [] t9712 = true := by
  decide +kernel
def t9711 : CertTree := (.dual 10001 [(304,p 0xaaa520e290614828841079e3882),(237,p 0x555290714830a4147922082),(168,p 0x555290714830841448e1882),(507,p 0x2a890838841838e1882),(1115,p 0xa4a438a1082)] [])
theorem t9711_ok : checkTreeNode 11 72 7 [1,0,0,4,3,6,2,0,0,5] [] [] t9711 = true := by
  decide +kernel
def t9710 : CertTree := (.dual 10002 [(526,p 0xaaa520e4c831439881cc3162882),(527,p 0x555290722398a18c4162882),(263,p 0x2aa94838f1cc5122082)] [])
theorem t9710_ok : checkTreeNode 11 72 7 [1,0,6,4,3,0,2,0,0,5] [] [] t9710 = true := by
  decide +kernel
def t9709 : CertTree := (.conflictDup 0 2 3 5)
theorem t9709_ok : checkTreeNode 11 72 7 [1,6,0,4,3,0,2,0,0,5] [] [] t9709 = true := by
  decide +kernel
def t9708 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873106962882),(2,p 0x1554a41c88e62863105922082),(2,p 0x2a52103c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t9708_ok : checkTreeNode 11 72 7 [1,0,0,4,3,0,2,0,0,5] [6] [] t9708 = true := by
  decide +kernel
def t9707 : CertTree := (.advance 3 5 t24351)
theorem t9707_ok : checkTreeNode 11 72 7 [1,0,0,4,3,0,2,0,5,6] [] [] t9707 = true := by
  dsimp only [t9707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24351_ok]
  decide +kernel
def t9706 : CertTree := (.dual 10000 [(1111,p 0x15294914a40a51c89062883105962882),(556,p 0x294a0a1082)] [])
theorem t9706_ok : checkTreeNode 11 72 7 [1,0,0,4,3,0,2,6,5,0] [] [] t9706 = true := by
  decide +kernel
def t9705 : CertTree := (.dual 30 [(1,p 0xa94a49529071483084146962882),(2,p 0x54a524a9483884185922082),(2,p 0xa94a48a42038e1882),(1,p 0x1529490a1082),(9,p 0x5294)] [])
theorem t9705_ok : checkTreeNode 11 72 7 [1,0,0,4,3,6,2,0,5,0] [] [] t9705 = true := by
  decide +kernel
def t9704 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t9704_ok : checkTreeNode 11 72 7 [1,0,6,4,3,0,2,0,5,0] [] [] t9704 = true := by
  decide +kernel
def t9703 : CertTree := (.conflictDup 0 2 3 5)
theorem t9703_ok : checkTreeNode 11 72 7 [1,6,0,4,3,0,2,0,5,0] [] [] t9703 = true := by
  decide +kernel
def t9702 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873106962882),(2,p 0x2a529254a41c88e62863105922082),(2,p 0x54a52452103c631438e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t9702_ok : checkTreeNode 11 72 7 [1,0,0,4,3,0,2,0,5,0] [6] [] t9702 = true := by
  decide +kernel
def t3013 : CertTree := (.branch false t9728 [(1,t9729),(2,t9730),(3,t9731),(5,t9732),(7,t9733)])
theorem t3013_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,2,0,4,5] [] [] t3013 = true := by
  dsimp only [t3013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9728_ok,t9729_ok,t9730_ok,t9731_ok,t9732_ok,t9733_ok]
  decide +kernel
def t3012 : CertTree := (.dual 10002 [(153,p 0x2a5292294814a39528c5225962882),(229,p 0x2a5292294814a39320c51a58e1882),(1297,p 0x2a5292294814a38f1cc51658e1882),(993,p 0x54a524529018c61638a1082)] [])
theorem t3012_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,2,5,4,0] [] [] t3012 = true := by
  decide +kernel
def t3011 : CertTree := (.dual 9998 [(714,p 0x2a529254a41c520c2905267962882),(2143,p 0x54a52438a1082)] [])
theorem t3011_ok : checkTreeNode 11 72 6 [1,0,0,0,3,5,2,0,4,0] [] [] t3011 = true := by
  decide +kernel
def t3010 : CertTree := (.branch false t9722 [(1,t9723),(2,t9724),(5,t9725),(7,t9726),(9,t9727)])
theorem t3010_ok : checkTreeNode 11 72 6 [1,0,0,5,3,0,2,0,4,0] [] [] t3010 = true := by
  dsimp only [t3010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9722_ok,t9723_ok,t9724_ok,t9725_ok,t9726_ok,t9727_ok]
  decide +kernel
def t3009 : CertTree := (.branch false t9716 [(1,t9717),(3,t9718),(5,t9719),(7,t9720),(9,t9721)])
theorem t3009_ok : checkTreeNode 11 72 6 [1,0,5,0,3,0,2,0,4,0] [] [] t3009 = true := by
  dsimp only [t3009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9716_ok,t9717_ok,t9718_ok,t9719_ok,t9720_ok,t9721_ok]
  decide +kernel
def t3008 : CertTree := (.advance 0 2 t9715)
theorem t3008_ok : checkTreeNode 11 72 6 [1,5,0,0,3,0,2,0,4,0] [] [] t3008 = true := by
  dsimp only [t3008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9715_ok]
  decide +kernel
def t3007 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e6962882),(2,p 0x54a524a9483911cc51a5922082),(2,p 0x15294914840f18c51638e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t3007_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,2,0,4,0] [5] [] t3007 = true := by
  decide +kernel
def t3006 : CertTree := (.advance 6 8 t9714)
theorem t3006_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,2,4,0,5] [] [] t3006 = true := by
  dsimp only [t3006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9714_ok]
  decide +kernel
def t3005 : CertTree := (.dual 10002 [(153,p 0x2a5292294814a39528c5225962882),(229,p 0x2a5292294814a39320c51a58e1882),(1297,p 0x2a5292294814a38f1cc51658e1882),(993,p 0x54a524529018c61638a1082)] [])
theorem t3005_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,2,4,5,0] [] [] t3005 = true := by
  decide +kernel
def t3004 : CertTree := (.dual 30 [(1,p 0x1554a4a0524e29261e6962882),(2,p 0xaaa525029271a5922082),(2,p 0x55529281638e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t3004_ok : checkTreeNode 11 72 6 [1,0,0,0,3,5,2,4,0,0] [] [] t3004 = true := by
  decide +kernel
def t3003 : CertTree := (.dual 10002 [(870,p 0x2aa94940a49c99062883106962882),(144,p 0x2aa94940949c68c62863105962882),(943,p 0x55325280a1082),(1304,p 0x2a4a52),(3840,p 0x5294)] [])
theorem t3003_ok : checkTreeNode 11 72 6 [1,0,0,5,3,0,2,4,0,0] [] [] t3003 = true := by
  decide +kernel
def t3002 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t3002_ok : checkTreeNode 11 72 6 [1,0,5,0,3,0,2,4,0,0] [] [] t3002 = true := by
  decide +kernel
def t3001 : CertTree := (.conflictDup 0 2 6 8)
theorem t3001_ok : checkTreeNode 11 72 6 [1,5,0,0,3,0,2,4,0,0] [] [] t3001 = true := by
  decide +kernel
def t3000 : CertTree := (.dual 30 [(1,p 0x555292814939520c51e6962882),(2,p 0x55529281493911cc51a5922082),(2,p 0x2aa94940f18c51638e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t3000_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,2,4,0,0] [5] [] t3000 = true := by
  decide +kernel
def t2999 : CertTree := (.branch false t9708 [(1,t9709),(2,t9710),(5,t9711),(7,t9712),(8,t9713)])
theorem t2999_ok : checkTreeNode 11 72 6 [1,0,0,4,3,0,2,0,0,5] [] [] t2999 = true := by
  dsimp only [t2999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9708_ok,t9709_ok,t9710_ok,t9711_ok,t9712_ok,t9713_ok]
  decide +kernel
def t2998 : CertTree := (.branch false t9702 [(1,t9703),(2,t9704),(5,t9705),(7,t9706),(9,t9707)])
theorem t2998_ok : checkTreeNode 11 72 6 [1,0,0,4,3,0,2,0,5,0] [] [] t2998 = true := by
  dsimp only [t2998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9702_ok,t9703_ok,t9704_ok,t9705_ok,t9706_ok,t9707_ok]
  decide +kernel
def t2997 : CertTree := (.conflictDup 3 5 6 8)
theorem t2997_ok : checkTreeNode 11 72 6 [1,0,0,4,3,0,2,5,0,0] [] [] t2997 = true := by
  decide +kernel
def t2996 : CertTree := (.conflictDup 3 5 5 7)
theorem t2996_ok : checkTreeNode 11 72 6 [1,0,0,4,3,5,2,0,0,0] [] [] t2996 = true := by
  decide +kernel
def t2995 : CertTree := (.dual 10002 [(526,p 0x2aaaa520e4c8314418818c3162882),(527,p 0x15555290722418a1cc4162882),(526,p 0x55321080a1082),(263,p 0x1525290a1082),(2369,p 0x2a4a52),(2631,p 0x5294)] [])
theorem t2995_ok : checkTreeNode 11 72 6 [1,0,5,4,3,0,2,0,0,0] [] [] t2995 = true := by
  decide +kernel
def t2994 : CertTree := (.dual 10003 [(526,p 0x2aaaa520e4c8314418834518828c2),(527,p 0x2aaaa520e44831439882c518828c2),(526,p 0xaa64210),(2632,p 0x2a4a52),(2631,p 0x5294)] [])
theorem t2994_ok : checkTreeNode 11 72 6 [1,5,0,4,3,0,2,0,0,0] [] [] t2994 = true := by
  decide +kernel
def t2993 : CertTree := (.dual 30 [(1,p 0x55554a41ca9062873106962882),(2,p 0x55554a41c88e62863105922082),(2,p 0xaaa52103c631438e1882),(1,p 0x2a525218c60a1082),(9,p 0x5294)] [])
theorem t2993_ok : checkTreeNode 11 72 6 [1,0,0,4,3,0,2,0,0,0] [5] [] t2993 = true := by
  decide +kernel
def t642 : CertTree := (.branch false t3007 [(1,t3008),(2,t3009),(3,t3010),(5,t3011),(7,t3012),(9,t3013)])
theorem t642_ok : checkTreeNode 11 72 5 [1,0,0,0,3,0,2,0,4,0] [] [] t642 = true := by
  dsimp only [t642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3007_ok,t3008_ok,t3009_ok,t3010_ok,t3011_ok,t3012_ok,t3013_ok]
  decide +kernel
def t641 : CertTree := (.branch false t3000 [(1,t3001),(2,t3002),(3,t3003),(5,t3004),(8,t3005),(9,t3006)])
theorem t641_ok : checkTreeNode 11 72 5 [1,0,0,0,3,0,2,4,0,0] [] [] t641 = true := by
  dsimp only [t641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3000_ok,t3001_ok,t3002_ok,t3003_ok,t3004_ok,t3005_ok,t3006_ok]
  decide +kernel
def t640 : CertTree := (.dual 10000 [(476,p 0x55554a41c520c29051e79a3082),(238,p 0x55554a41c4a0c25051e68e1882),(238,p 0x5554c941c420c21051a48e1882),(477,p 0x55521081238e1882),(238,p 0x2a525210840a1082),(476,p 0x1529290a1082),(3333,p 0x5294)] [])
theorem t640_ok : checkTreeNode 11 72 5 [1,0,0,0,3,4,2,0,0,0] [] [] t640 = true := by
  decide +kernel
def t639 : CertTree := (.branch false t2993 [(1,t2994),(2,t2995),(5,t2996),(7,t2997),(8,t2998),(9,t2999)])
theorem t639_ok : checkTreeNode 11 72 5 [1,0,0,4,3,0,2,0,0,0] [] [] t639 = true := by
  dsimp only [t639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2993_ok,t2994_ok,t2995_ok,t2996_ok,t2997_ok,t2998_ok,t2999_ok]
  decide +kernel
end Pure11L72
