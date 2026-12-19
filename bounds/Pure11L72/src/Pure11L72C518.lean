import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230117 : CertTree := (.conflictDup 3 6 7 9)
theorem t230117_ok : checkTreeNode 11 72 18 [1,5,8,10,12,4,3,17,9,2] [15] [] t230117 = true := by
  decide +kernel
def t230116 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230116_ok : checkTreeNode 11 72 18 [1,5,8,10,12,4,3,0,9,2] [17,15] [] t230116 = true := by
  decide +kernel
def t229289 : CertTree := (.conflictDup 2 5 7 10)
theorem t229289_ok : checkTreeNode 11 72 17 [1,8,5,6,16,4,3,15,10,2] [] [] t229289 = true := by
  decide +kernel
def t229288 : CertTree := (.dual 10 [(1,p 0x3c72903146),(1,p 0x314a)] [])
theorem t229288_ok : checkTreeNode 11 72 17 [1,8,5,6,0,4,3,15,10,2] [16] [] t229288 = true := by
  decide +kernel
def t229287 : CertTree := (.branch false t230116 [(7,t230117)])
theorem t229287_ok : checkTreeNode 11 72 17 [1,5,8,10,12,4,3,0,9,2] [15] [] t229287 = true := by
  dsimp only [t229287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230116_ok,t230117_ok]
  decide +kernel
def t229286 : CertTree := (.conflictDup 2 5 7 10)
theorem t229286_ok : checkTreeNode 11 72 17 [1,5,8,9,11,4,3,16,10,2] [] [] t229286 = true := by
  decide +kernel
def t229285 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t229285_ok : checkTreeNode 11 72 17 [1,5,8,9,11,4,3,0,10,2] [16] [] t229285 = true := by
  decide +kernel
def t227268 : CertTree := (.conflictDup 0 3 7 10)
theorem t227268_ok : checkTreeNode 11 72 16 [1,10,12,5,9,4,3,15,6,2] [] [] t227268 = true := by
  decide +kernel
def t227267 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t227267_ok : checkTreeNode 11 72 16 [1,10,12,5,9,4,3,0,6,2] [15] [] t227267 = true := by
  decide +kernel
def t227266 : CertTree := (.branch false t229288 [(4,t229289)])
theorem t227266_ok : checkTreeNode 11 72 16 [1,8,5,6,0,4,3,15,10,2] [] [] t227266 = true := by
  dsimp only [t227266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229288_ok,t229289_ok]
  decide +kernel
def t227265 : CertTree := (.conflictDup 1 4 4 6)
theorem t227265_ok : checkTreeNode 11 72 16 [1,8,5,6,15,4,3,0,10,2] [] [] t227265 = true := by
  decide +kernel
def t227264 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t227264_ok : checkTreeNode 11 72 16 [1,8,5,6,0,4,3,0,10,2] [15] [] t227264 = true := by
  decide +kernel
def t227263 : CertTree := (.conflictDup 2 4 7 9)
theorem t227263_ok : checkTreeNode 11 72 16 [1,5,12,11,9,4,3,15,8,2] [14] [] t227263 = true := by
  decide +kernel
def t227262 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227262_ok : checkTreeNode 11 72 16 [1,5,12,11,9,4,3,0,8,2] [15,14] [] t227262 = true := by
  decide +kernel
def t227261 : CertTree := (.conflictDup 3 6 7 10)
theorem t227261_ok : checkTreeNode 11 72 16 [1,5,8,10,12,4,3,15,9,2] [] [] t227261 = true := by
  decide +kernel
def t227260 : CertTree := (.advance 4 6 t229287)
theorem t227260_ok : checkTreeNode 11 72 16 [1,5,8,10,12,4,3,0,9,2] [15] [] t227260 = true := by
  dsimp only [t227260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229287_ok]
  decide +kernel
def t227259 : CertTree := (.branch false t229285 [(7,t229286)])
theorem t227259_ok : checkTreeNode 11 72 16 [1,5,8,9,11,4,3,0,10,2] [] [] t227259 = true := by
  dsimp only [t227259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229285_ok,t229286_ok]
  decide +kernel
def t223444 : CertTree := (.branch false t227267 [(7,t227268)])
theorem t223444_ok : checkTreeNode 11 72 15 [1,10,12,5,9,4,3,0,6,2] [] [] t223444 = true := by
  dsimp only [t223444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227267_ok,t227268_ok]
  decide +kernel
def t223443 : CertTree := (.branch false t227264 [(4,t227265),(7,t227266)])
theorem t223443_ok : checkTreeNode 11 72 15 [1,8,5,6,0,4,3,0,10,2] [] [] t223443 = true := by
  dsimp only [t223443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227264_ok,t227265_ok,t227266_ok]
  decide +kernel
def t223442 : CertTree := (.conflictDup 3 6 7 10)
theorem t223442_ok : checkTreeNode 11 72 15 [1,5,12,11,9,4,3,14,8,2] [] [] t223442 = true := by
  decide +kernel
def t223441 : CertTree := (.branch false t227262 [(7,t227263)])
theorem t223441_ok : checkTreeNode 11 72 15 [1,5,12,11,9,4,3,0,8,2] [14] [] t223441 = true := by
  dsimp only [t223441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227262_ok,t227263_ok]
  decide +kernel
def t223440 : CertTree := (.conflictDup 4 7 8 10)
theorem t223440_ok : checkTreeNode 11 72 15 [1,5,12,10,9,4,3,8,14,2] [] [] t223440 = true := by
  decide +kernel
def t223439 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t223439_ok : checkTreeNode 11 72 15 [1,5,12,10,9,4,3,8,0,2] [14] [] t223439 = true := by
  decide +kernel
def t223438 : CertTree := (.conflictDup 3 6 7 10)
theorem t223438_ok : checkTreeNode 11 72 15 [1,5,10,8,13,4,3,14,9,2] [12] [] t223438 = true := by
  decide +kernel
def t223437 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223437_ok : checkTreeNode 11 72 15 [1,5,10,8,13,4,3,0,9,2] [14,12] [] t223437 = true := by
  decide +kernel
def t223436 : CertTree := (.branch false t227260 [(7,t227261)])
theorem t223436_ok : checkTreeNode 11 72 15 [1,5,8,10,12,4,3,0,9,2] [] [] t223436 = true := by
  dsimp only [t223436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227260_ok,t227261_ok]
  decide +kernel
def t223435 : CertTree := (.advance 4 6 t227259)
theorem t223435_ok : checkTreeNode 11 72 15 [1,5,8,9,11,4,3,0,10,2] [] [] t223435 = true := by
  dsimp only [t223435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227259_ok]
  decide +kernel
def t214447 : CertTree := (.advance 3 5 t223444)
theorem t214447_ok : checkTreeNode 11 72 14 [1,10,12,5,9,4,3,0,6,2] [] [] t214447 = true := by
  dsimp only [t214447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223444_ok]
  decide +kernel
def t214446 : CertTree := (.conflictDup 1 3 7 10)
theorem t214446_ok : checkTreeNode 11 72 14 [1,9,12,5,11,4,3,13,6,2] [] [] t214446 = true := by
  decide +kernel
def t214445 : CertTree := (.dual 9 [(1,p 0x54a41c520c)] [])
theorem t214445_ok : checkTreeNode 11 72 14 [1,9,12,5,11,4,3,0,6,2] [13] [] t214445 = true := by
  decide +kernel
def t214444 : CertTree := (.conflictDup 0 4 5 8)
theorem t214444_ok : checkTreeNode 11 72 14 [1,8,6,5,0,4,3,13,10,2] [] [] t214444 = true := by
  decide +kernel
def t214443 : CertTree := (.conflictDup 0 4 4 7)
theorem t214443_ok : checkTreeNode 11 72 14 [1,8,6,5,13,4,3,0,10,2] [] [] t214443 = true := by
  decide +kernel
def t214442 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t214442_ok : checkTreeNode 11 72 14 [1,8,6,5,0,4,3,0,10,2] [13] [] t214442 = true := by
  decide +kernel
def t214441 : CertTree := (.advance 0 3 t223443)
theorem t214441_ok : checkTreeNode 11 72 14 [1,8,5,6,0,4,3,0,10,2] [] [] t214441 = true := by
  dsimp only [t214441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223443_ok]
  decide +kernel
def t214440 : CertTree := (.conflictDup 4 6 7 9)
theorem t214440_ok : checkTreeNode 11 72 14 [1,5,0,11,13,4,3,9,8,2] [] [] t214440 = true := by
  decide +kernel
def t214439 : CertTree := (.conflictDup 0 3 7 10)
theorem t214439_ok : checkTreeNode 11 72 14 [1,5,13,11,0,4,3,9,8,2] [] [] t214439 = true := by
  decide +kernel
def t214438 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t214438_ok : checkTreeNode 11 72 14 [1,5,0,11,0,4,3,9,8,2] [13] [] t214438 = true := by
  decide +kernel
def t214437 : CertTree := (.branch false t223441 [(7,t223442)])
theorem t214437_ok : checkTreeNode 11 72 14 [1,5,12,11,9,4,3,0,8,2] [] [] t214437 = true := by
  dsimp only [t214437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223441_ok,t223442_ok]
  decide +kernel
def t214436 : CertTree := (.conflictDup 0 4 6 10)
theorem t214436_ok : checkTreeNode 11 72 14 [1,5,11,9,0,4,3,13,8,2] [12] [] t214436 = true := by
  decide +kernel
def t214435 : CertTree := (.conflictDup 2 4 4 7)
theorem t214435_ok : checkTreeNode 11 72 14 [1,5,11,9,13,4,3,0,8,2] [12] [] t214435 = true := by
  decide +kernel
def t214434 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t214434_ok : checkTreeNode 11 72 14 [1,5,11,9,0,4,3,0,8,2] [13,12] [] t214434 = true := by
  decide +kernel
def t214433 : CertTree := (.conflictDup 3 5 7 10)
theorem t214433_ok : checkTreeNode 11 72 14 [1,5,9,11,12,4,3,13,8,2] [] [] t214433 = true := by
  decide +kernel
def t214432 : CertTree := (.dual 4 [(1,p 0x22420e),(2,p 0x4210)] [])
theorem t214432_ok : checkTreeNode 11 72 14 [1,5,9,11,12,4,3,0,8,2] [13] [] t214432 = true := by
  decide +kernel
def t214431 : CertTree := (.branch false t223439 [(8,t223440)])
theorem t214431_ok : checkTreeNode 11 72 14 [1,5,12,10,9,4,3,8,0,2] [] [] t214431 = true := by
  dsimp only [t214431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223439_ok,t223440_ok]
  decide +kernel
def t214430 : CertTree := (.conflictDup 4 7 7 10)
theorem t214430_ok : checkTreeNode 11 72 14 [1,5,0,9,13,4,3,8,10,2] [] [] t214430 = true := by
  decide +kernel
def t214429 : CertTree := (.conflictDup 1 3 7 9)
theorem t214429_ok : checkTreeNode 11 72 14 [1,5,13,9,0,4,3,8,10,2] [] [] t214429 = true := by
  decide +kernel
def t214428 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t214428_ok : checkTreeNode 11 72 14 [1,5,0,9,0,4,3,8,10,2] [13] [] t214428 = true := by
  decide +kernel
def t214427 : CertTree := (.conflictDup 3 6 7 9)
theorem t214427_ok : checkTreeNode 11 72 14 [1,5,0,10,8,4,3,13,9,2] [] [] t214427 = true := by
  decide +kernel
def t214426 : CertTree := (.conflictDup 1 3 3 5)
theorem t214426_ok : checkTreeNode 11 72 14 [1,5,13,10,8,4,3,0,9,2] [] [] t214426 = true := by
  decide +kernel
def t214425 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t214425_ok : checkTreeNode 11 72 14 [1,5,0,10,8,4,3,0,9,2] [13] [] t214425 = true := by
  decide +kernel
def t214424 : CertTree := (.conflictDup 2 4 7 9)
theorem t214424_ok : checkTreeNode 11 72 14 [1,5,13,8,10,4,3,12,9,2] [] [] t214424 = true := by
  decide +kernel
def t214423 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t214423_ok : checkTreeNode 11 72 14 [1,5,0,8,10,4,3,12,9,2] [13] [] t214423 = true := by
  decide +kernel
def t214422 : CertTree := (.conflictDup 3 6 7 9)
theorem t214422_ok : checkTreeNode 11 72 14 [1,5,0,8,10,4,3,13,9,2] [12] [] t214422 = true := by
  decide +kernel
def t214421 : CertTree := (.conflictDup 1 3 3 5)
theorem t214421_ok : checkTreeNode 11 72 14 [1,5,13,8,10,4,3,0,9,2] [12] [] t214421 = true := by
  decide +kernel
def t214420 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214420_ok : checkTreeNode 11 72 14 [1,5,0,8,10,4,3,0,9,2] [13,12] [] t214420 = true := by
  decide +kernel
def t214419 : CertTree := (.conflictDup 0 4 7 10)
theorem t214419_ok : checkTreeNode 11 72 14 [1,5,10,8,0,4,3,13,9,2] [12] [] t214419 = true := by
  decide +kernel
def t214418 : CertTree := (.branch false t223437 [(7,t223438)])
theorem t214418_ok : checkTreeNode 11 72 14 [1,5,10,8,13,4,3,0,9,2] [12] [] t214418 = true := by
  dsimp only [t214418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223437_ok,t223438_ok]
  decide +kernel
def t214417 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t214417_ok : checkTreeNode 11 72 14 [1,5,10,8,0,4,3,0,9,2] [13,12] [] t214417 = true := by
  decide +kernel
def t214416 : CertTree := (.advance 0 3 t223436)
theorem t214416_ok : checkTreeNode 11 72 14 [1,5,8,10,12,4,3,0,9,2] [] [] t214416 = true := by
  dsimp only [t214416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223436_ok]
  decide +kernel
def t214415 : CertTree := (.advance 0 3 t223435)
theorem t214415_ok : checkTreeNode 11 72 14 [1,5,8,9,11,4,3,0,10,2] [] [] t214415 = true := by
  dsimp only [t214415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223435_ok]
  decide +kernel
def t196217 : CertTree := (.conflictDup 3 6 7 9)
theorem t196217_ok : checkTreeNode 11 72 13 [1,10,0,5,9,4,3,12,6,2] [] [] t196217 = true := by
  decide +kernel
def t196216 : CertTree := (.advance 4 6 t214447)
theorem t196216_ok : checkTreeNode 11 72 13 [1,10,12,5,9,4,3,0,6,2] [] [] t196216 = true := by
  dsimp only [t196216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214447_ok]
  decide +kernel
def t196215 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t196215_ok : checkTreeNode 11 72 13 [1,10,0,5,9,4,3,0,6,2] [12] [] t196215 = true := by
  decide +kernel
def t196214 : CertTree := (.conflictDup 0 3 7 10)
theorem t196214_ok : checkTreeNode 11 72 13 [1,10,9,5,0,4,3,12,6,2] [] [] t196214 = true := by
  decide +kernel
def t196213 : CertTree := (.conflictDup 1 3 4 7)
theorem t196213_ok : checkTreeNode 11 72 13 [1,10,9,5,12,4,3,0,6,2] [] [] t196213 = true := by
  decide +kernel
def t196212 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t196212_ok : checkTreeNode 11 72 13 [1,10,9,5,0,4,3,0,6,2] [12] [] t196212 = true := by
  decide +kernel
def t196211 : CertTree := (.conflictDup 4 7 7 10)
theorem t196211_ok : checkTreeNode 11 72 13 [1,9,0,5,12,4,3,11,6,2] [] [] t196211 = true := by
  decide +kernel
def t196210 : CertTree := (.conflictDup 2 4 7 9)
theorem t196210_ok : checkTreeNode 11 72 13 [1,9,12,5,0,4,3,11,6,2] [] [] t196210 = true := by
  decide +kernel
def t196209 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t196209_ok : checkTreeNode 11 72 13 [1,9,0,5,0,4,3,11,6,2] [12] [] t196209 = true := by
  decide +kernel
def t196208 : CertTree := (.conflictDup 3 6 7 10)
theorem t196208_ok : checkTreeNode 11 72 13 [1,9,0,5,11,4,3,12,6,2] [] [] t196208 = true := by
  decide +kernel
def t196207 : CertTree := (.branch false t214445 [(7,t214446)])
theorem t196207_ok : checkTreeNode 11 72 13 [1,9,12,5,11,4,3,0,6,2] [] [] t196207 = true := by
  dsimp only [t196207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214445_ok,t214446_ok]
  decide +kernel
def t196206 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t196206_ok : checkTreeNode 11 72 13 [1,9,0,5,11,4,3,0,6,2] [12] [] t196206 = true := by
  decide +kernel
def t196205 : CertTree := (.conflictDup 1 3 7 10)
theorem t196205_ok : checkTreeNode 11 72 13 [1,9,11,5,0,4,3,12,6,2] [] [] t196205 = true := by
  decide +kernel
def t196204 : CertTree := (.conflictDup 2 4 4 6)
theorem t196204_ok : checkTreeNode 11 72 13 [1,9,11,5,12,4,3,0,6,2] [] [] t196204 = true := by
  decide +kernel
def t196203 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t196203_ok : checkTreeNode 11 72 13 [1,9,11,5,0,4,3,0,6,2] [12] [] t196203 = true := by
  decide +kernel
def t196202 : CertTree := (.branch false t214442 [(4,t214443),(7,t214444)])
theorem t196202_ok : checkTreeNode 11 72 13 [1,8,6,5,0,4,3,0,10,2] [] [] t196202 = true := by
  dsimp only [t196202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214442_ok,t214443_ok,t214444_ok]
  decide +kernel
def t196201 : CertTree := (.conflictDup 1 3 8 10)
theorem t196201_ok : checkTreeNode 11 72 13 [1,8,6,5,0,4,3,10,12,2] [] [] t196201 = true := by
  decide +kernel
def t196200 : CertTree := (.conflictDup 3 5 5 8)
theorem t196200_ok : checkTreeNode 11 72 13 [1,8,6,5,12,4,3,10,0,2] [] [] t196200 = true := by
  decide +kernel
def t196199 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t196199_ok : checkTreeNode 11 72 13 [1,8,6,5,0,4,3,10,0,2] [12] [] t196199 = true := by
  decide +kernel
def t196198 : CertTree := (.conflictDup 1 3 6 8)
theorem t196198_ok : checkTreeNode 11 72 13 [1,10,5,9,0,4,3,12,6,2] [] [] t196198 = true := by
  decide +kernel
def t196197 : CertTree := (.conflictDup 0 3 4 6)
theorem t196197_ok : checkTreeNode 11 72 13 [1,10,5,9,12,4,3,0,6,2] [] [] t196197 = true := by
  decide +kernel
def t196196 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t196196_ok : checkTreeNode 11 72 13 [1,10,5,9,0,4,3,0,6,2] [12] [] t196196 = true := by
  decide +kernel
def t196195 : CertTree := (.conflictDup 0 3 6 8)
theorem t196195_ok : checkTreeNode 11 72 13 [1,9,5,11,0,4,3,12,6,2] [] [] t196195 = true := by
  decide +kernel
def t196194 : CertTree := (.conflictDup 2 4 4 6)
theorem t196194_ok : checkTreeNode 11 72 13 [1,9,5,11,12,4,3,0,6,2] [] [] t196194 = true := by
  decide +kernel
def t196193 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t196193_ok : checkTreeNode 11 72 13 [1,9,5,11,0,4,3,0,6,2] [12] [] t196193 = true := by
  decide +kernel
def t196192 : CertTree := (.advance 1 3 t214441)
theorem t196192_ok : checkTreeNode 11 72 13 [1,8,5,6,0,4,3,0,10,2] [] [] t196192 = true := by
  dsimp only [t196192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214441_ok]
  decide +kernel
def t196191 : CertTree := (.branch false t214438 [(2,t214439),(4,t214440)])
theorem t196191_ok : checkTreeNode 11 72 13 [1,5,0,11,0,4,3,9,8,2] [] [] t196191 = true := by
  dsimp only [t196191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214438_ok,t214439_ok,t214440_ok]
  decide +kernel
def t196190 : CertTree := (.conflictDup 3 5 7 10)
theorem t196190_ok : checkTreeNode 11 72 13 [1,5,0,12,9,4,3,11,8,2] [] [] t196190 = true := by
  decide +kernel
def t196189 : CertTree := (.conflictDup 0 3 5 8)
theorem t196189_ok : checkTreeNode 11 72 13 [1,5,12,0,9,4,3,11,8,2] [] [] t196189 = true := by
  decide +kernel
def t196188 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t196188_ok : checkTreeNode 11 72 13 [1,5,0,0,9,4,3,11,8,2] [12] [] t196188 = true := by
  decide +kernel
def t196187 : CertTree := (.conflictDup 3 5 7 9)
theorem t196187_ok : checkTreeNode 11 72 13 [1,5,0,11,9,4,3,12,8,2] [] [] t196187 = true := by
  decide +kernel
def t196186 : CertTree := (.advance 4 6 t214437)
theorem t196186_ok : checkTreeNode 11 72 13 [1,5,12,11,9,4,3,0,8,2] [] [] t196186 = true := by
  dsimp only [t196186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214437_ok]
  decide +kernel
def t196185 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t196185_ok : checkTreeNode 11 72 13 [1,5,0,11,9,4,3,0,8,2] [12] [] t196185 = true := by
  decide +kernel
def t196184 : CertTree := (.conflictDup 3 5 7 10)
theorem t196184_ok : checkTreeNode 11 72 13 [1,5,0,9,12,4,3,11,8,2] [] [] t196184 = true := by
  decide +kernel
def t196183 : CertTree := (.conflictDup 2 4 7 10)
theorem t196183_ok : checkTreeNode 11 72 13 [1,5,12,9,0,4,3,11,8,2] [] [] t196183 = true := by
  decide +kernel
def t196182 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t196182_ok : checkTreeNode 11 72 13 [1,5,0,9,0,4,3,11,8,2] [12] [] t196182 = true := by
  decide +kernel
def t196181 : CertTree := (.conflictDup 3 5 7 9)
theorem t196181_ok : checkTreeNode 11 72 13 [1,5,0,9,11,4,3,12,8,2] [] [] t196181 = true := by
  decide +kernel
def t196180 : CertTree := (.conflictDup 0 3 4 7)
theorem t196180_ok : checkTreeNode 11 72 13 [1,5,12,9,11,4,3,0,8,2] [] [] t196180 = true := by
  decide +kernel
def t196179 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t196179_ok : checkTreeNode 11 72 13 [1,5,0,9,11,4,3,0,8,2] [12] [] t196179 = true := by
  decide +kernel
def t196178 : CertTree := (.conflictDup 2 4 7 9)
theorem t196178_ok : checkTreeNode 11 72 13 [1,5,11,9,0,4,3,12,8,2] [] [] t196178 = true := by
  decide +kernel
def t196177 : CertTree := (.conflictDup 1 3 4 6)
theorem t196177_ok : checkTreeNode 11 72 13 [1,5,11,9,12,4,3,0,8,2] [] [] t196177 = true := by
  decide +kernel
def t196176 : CertTree := (.branch false t214434 [(4,t214435),(7,t214436)])
theorem t196176_ok : checkTreeNode 11 72 13 [1,5,11,9,0,4,3,0,8,2] [12] [] t196176 = true := by
  dsimp only [t196176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214434_ok,t214435_ok,t214436_ok]
  decide +kernel
def t196175 : CertTree := (.conflictDup 2 4 7 9)
theorem t196175_ok : checkTreeNode 11 72 13 [1,5,9,11,0,4,3,12,8,2] [] [] t196175 = true := by
  decide +kernel
def t196174 : CertTree := (.branch false t214432 [(7,t214433)])
theorem t196174_ok : checkTreeNode 11 72 13 [1,5,9,11,12,4,3,0,8,2] [] [] t196174 = true := by
  dsimp only [t196174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214432_ok,t214433_ok]
  decide +kernel
def t196173 : CertTree := (.dual 11 [(1,p 0x2a520e25061e3148),(3,p 0x8420314a)] [])
theorem t196173_ok : checkTreeNode 11 72 13 [1,5,9,11,0,4,3,0,8,2] [12] [] t196173 = true := by
  decide +kernel
def t196172 : CertTree := (.conflictDup 3 6 6 9)
theorem t196172_ok : checkTreeNode 11 72 13 [1,5,0,10,9,4,3,8,12,2] [] [] t196172 = true := by
  decide +kernel
def t196171 : CertTree := (.advance 4 6 t214431)
theorem t196171_ok : checkTreeNode 11 72 13 [1,5,12,10,9,4,3,8,0,2] [] [] t196171 = true := by
  dsimp only [t196171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214431_ok]
  decide +kernel
def t196170 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t196170_ok : checkTreeNode 11 72 13 [1,5,0,10,9,4,3,8,0,2] [12] [] t196170 = true := by
  decide +kernel
def t196169 : CertTree := (.branch false t214428 [(2,t214429),(4,t214430)])
theorem t196169_ok : checkTreeNode 11 72 13 [1,5,0,9,0,4,3,8,10,2] [] [] t196169 = true := by
  dsimp only [t196169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214428_ok,t214429_ok,t214430_ok]
  decide +kernel
def t196168 : CertTree := (.conflictDup 4 6 8 10)
theorem t196168_ok : checkTreeNode 11 72 13 [1,5,0,9,10,4,3,8,12,2] [] [] t196168 = true := by
  decide +kernel
def t196167 : CertTree := (.conflictDup 1 3 4 7)
theorem t196167_ok : checkTreeNode 11 72 13 [1,5,12,9,10,4,3,8,0,2] [] [] t196167 = true := by
  decide +kernel
def t196166 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t196166_ok : checkTreeNode 11 72 13 [1,5,0,9,10,4,3,8,0,2] [12] [] t196166 = true := by
  decide +kernel
def t196165 : CertTree := (.branch false t214425 [(2,t214426),(7,t214427)])
theorem t196165_ok : checkTreeNode 11 72 13 [1,5,0,10,8,4,3,0,9,2] [] [] t196165 = true := by
  dsimp only [t196165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214425_ok,t214426_ok,t214427_ok]
  decide +kernel
def t196164 : CertTree := (.conflictDup 4 7 7 9)
theorem t196164_ok : checkTreeNode 11 72 13 [1,5,0,8,12,4,3,10,9,2] [] [] t196164 = true := by
  decide +kernel
def t196163 : CertTree := (.conflictDup 0 4 5 9)
theorem t196163_ok : checkTreeNode 11 72 13 [1,5,12,8,0,4,3,10,9,2] [] [] t196163 = true := by
  decide +kernel
def t196162 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t196162_ok : checkTreeNode 11 72 13 [1,5,0,8,0,4,3,10,9,2] [12] [] t196162 = true := by
  decide +kernel
def t196161 : CertTree := (.branch false t214423 [(2,t214424)])
theorem t196161_ok : checkTreeNode 11 72 13 [1,5,0,8,10,4,3,12,9,2] [] [] t196161 = true := by
  dsimp only [t196161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214423_ok,t214424_ok]
  decide +kernel
def t196160 : CertTree := (.conflictDup 1 3 4 7)
theorem t196160_ok : checkTreeNode 11 72 13 [1,5,12,8,10,4,3,0,9,2] [] [] t196160 = true := by
  decide +kernel
def t196159 : CertTree := (.branch false t214420 [(2,t214421),(7,t214422)])
theorem t196159_ok : checkTreeNode 11 72 13 [1,5,0,8,10,4,3,0,9,2] [12] [] t196159 = true := by
  dsimp only [t196159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214420_ok,t214421_ok,t214422_ok]
  decide +kernel
def t196158 : CertTree := (.conflictDup 1 4 7 10)
theorem t196158_ok : checkTreeNode 11 72 13 [1,5,10,8,0,4,3,12,9,2] [] [] t196158 = true := by
  decide +kernel
def t196157 : CertTree := (.conflictDup 0 3 4 6)
theorem t196157_ok : checkTreeNode 11 72 13 [1,5,10,8,12,4,3,0,9,2] [] [] t196157 = true := by
  decide +kernel
def t196156 : CertTree := (.branch false t214417 [(4,t214418),(7,t214419)])
theorem t196156_ok : checkTreeNode 11 72 13 [1,5,10,8,0,4,3,0,9,2] [12] [] t196156 = true := by
  dsimp only [t196156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214417_ok,t214418_ok,t214419_ok]
  decide +kernel
def t196155 : CertTree := (.conflictDup 1 4 7 10)
theorem t196155_ok : checkTreeNode 11 72 13 [1,5,8,10,0,4,3,12,9,2] [] [] t196155 = true := by
  decide +kernel
def t196154 : CertTree := (.advance 1 3 t214416)
theorem t196154_ok : checkTreeNode 11 72 13 [1,5,8,10,12,4,3,0,9,2] [] [] t196154 = true := by
  dsimp only [t196154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214416_ok]
  decide +kernel
def t196153 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t196153_ok : checkTreeNode 11 72 13 [1,5,8,10,0,4,3,0,9,2] [12] [] t196153 = true := by
  decide +kernel
def t196152 : CertTree := (.advance 1 3 t214415)
theorem t196152_ok : checkTreeNode 11 72 13 [1,5,8,9,11,4,3,0,10,2] [] [] t196152 = true := by
  dsimp only [t196152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214415_ok]
  decide +kernel
def t167576 : CertTree := (.conflictDup 3 5 6 8)
theorem t167576_ok : checkTreeNode 11 72 12 [1,0,10,5,9,4,3,11,6,2] [] [] t167576 = true := by
  decide +kernel
def t167575 : CertTree := (.conflictDup 1 3 3 7)
theorem t167575_ok : checkTreeNode 11 72 12 [1,11,10,5,9,4,3,0,6,2] [] [] t167575 = true := by
  decide +kernel
def t167574 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t167574_ok : checkTreeNode 11 72 12 [1,0,10,5,9,4,3,0,6,2] [11] [] t167574 = true := by
  decide +kernel
def t167573 : CertTree := (.branch false t196215 [(2,t196216),(7,t196217)])
theorem t167573_ok : checkTreeNode 11 72 12 [1,10,0,5,9,4,3,0,6,2] [] [] t167573 = true := by
  dsimp only [t167573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196215_ok,t196216_ok,t196217_ok]
  decide +kernel
def t167572 : CertTree := (.branch false t196212 [(4,t196213),(7,t196214)])
theorem t167572_ok : checkTreeNode 11 72 12 [1,10,9,5,0,4,3,0,6,2] [] [] t167572 = true := by
  dsimp only [t167572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196212_ok,t196213_ok,t196214_ok]
  decide +kernel
def t167571 : CertTree := (.branch false t196209 [(2,t196210),(4,t196211)])
theorem t167571_ok : checkTreeNode 11 72 12 [1,9,0,5,0,4,3,11,6,2] [] [] t167571 = true := by
  dsimp only [t167571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196209_ok,t196210_ok,t196211_ok]
  decide +kernel
def t167570 : CertTree := (.branch false t196206 [(2,t196207),(7,t196208)])
theorem t167570_ok : checkTreeNode 11 72 12 [1,9,0,5,11,4,3,0,6,2] [] [] t167570 = true := by
  dsimp only [t167570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196206_ok,t196207_ok,t196208_ok]
  decide +kernel
def t167569 : CertTree := (.branch false t196203 [(4,t196204),(7,t196205)])
theorem t167569_ok : checkTreeNode 11 72 12 [1,9,11,5,0,4,3,0,6,2] [] [] t167569 = true := by
  dsimp only [t167569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196203_ok,t196204_ok,t196205_ok]
  decide +kernel
def t167568 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t167568_ok : checkTreeNode 11 72 12 [1,9,0,5,0,4,3,0,6,2] [11] [] t167568 = true := by
  decide +kernel
def t167567 : CertTree := (.advance 8 10 t196202)
theorem t167567_ok : checkTreeNode 11 72 12 [1,8,6,5,0,4,3,0,10,2] [] [] t167567 = true := by
  dsimp only [t167567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196202_ok]
  decide +kernel
def t167566 : CertTree := (.branch false t196199 [(4,t196200),(8,t196201)])
theorem t167566_ok : checkTreeNode 11 72 12 [1,8,6,5,0,4,3,10,0,2] [] [] t167566 = true := by
  dsimp only [t167566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196199_ok,t196200_ok,t196201_ok]
  decide +kernel
def t167565 : CertTree := (.conflictDup 3 5 7 10)
theorem t167565_ok : checkTreeNode 11 72 12 [1,0,5,10,9,4,3,11,6,2] [] [] t167565 = true := by
  decide +kernel
def t167564 : CertTree := (.conflictDup 1 3 4 7)
theorem t167564_ok : checkTreeNode 11 72 12 [1,11,5,10,9,4,3,0,6,2] [] [] t167564 = true := by
  decide +kernel
def t167563 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t167563_ok : checkTreeNode 11 72 12 [1,0,5,10,9,4,3,0,6,2] [11] [] t167563 = true := by
  decide +kernel
def t167562 : CertTree := (.branch false t196196 [(4,t196197),(7,t196198)])
theorem t167562_ok : checkTreeNode 11 72 12 [1,10,5,9,0,4,3,0,6,2] [] [] t167562 = true := by
  dsimp only [t167562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196196_ok,t196197_ok,t196198_ok]
  decide +kernel
def t167561 : CertTree := (.conflictDup 1 3 6 8)
theorem t167561_ok : checkTreeNode 11 72 12 [1,9,5,0,0,4,3,11,6,2] [] [] t167561 = true := by
  decide +kernel
def t167560 : CertTree := (.conflictDup 0 3 4 6)
theorem t167560_ok : checkTreeNode 11 72 12 [1,9,5,0,11,4,3,0,6,2] [] [] t167560 = true := by
  decide +kernel
def t167559 : CertTree := (.branch false t196193 [(4,t196194),(7,t196195)])
theorem t167559_ok : checkTreeNode 11 72 12 [1,9,5,11,0,4,3,0,6,2] [] [] t167559 = true := by
  dsimp only [t167559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196193_ok,t196194_ok,t196195_ok]
  decide +kernel
def t167558 : CertTree := (.dual 10 [(1,p 0x2a520e29062278c41842082102),(1,p 0x162108)] [])
theorem t167558_ok : checkTreeNode 11 72 12 [1,9,5,0,0,4,3,0,6,2] [11] [] t167558 = true := by
  decide +kernel
def t167557 : CertTree := (.advance 8 10 t196192)
theorem t167557_ok : checkTreeNode 11 72 12 [1,8,5,6,0,4,3,0,10,2] [] [] t167557 = true := by
  dsimp only [t167557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196192_ok]
  decide +kernel
def t167556 : CertTree := (.dual 10 [(2,p 0xd1c318818c2),(1,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t167556_ok : checkTreeNode 11 72 12 [1,5,0,0,11,4,3,9,8,2] [] [] t167556 = true := by
  decide +kernel
def t167555 : CertTree := (.advance 6 8 t196191)
theorem t167555_ok : checkTreeNode 11 72 12 [1,5,0,11,0,4,3,9,8,2] [] [] t167555 = true := by
  dsimp only [t167555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196191_ok]
  decide +kernel
def t167554 : CertTree := (.conflictDup 0 3 7 9)
theorem t167554_ok : checkTreeNode 11 72 12 [1,5,11,0,0,4,3,9,8,2] [] [] t167554 = true := by
  decide +kernel
def t167553 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t167553_ok : checkTreeNode 11 72 12 [1,5,0,0,0,4,3,9,8,2] [11] [] t167553 = true := by
  decide +kernel
def t167552 : CertTree := (.branch false t196188 [(2,t196189),(3,t196190)])
theorem t167552_ok : checkTreeNode 11 72 12 [1,5,0,0,9,4,3,11,8,2] [] [] t167552 = true := by
  dsimp only [t167552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196188_ok,t196189_ok,t196190_ok]
  decide +kernel
def t167551 : CertTree := (.branch false t196185 [(2,t196186),(7,t196187)])
theorem t167551_ok : checkTreeNode 11 72 12 [1,5,0,11,9,4,3,0,8,2] [] [] t167551 = true := by
  dsimp only [t167551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196185_ok,t196186_ok,t196187_ok]
  decide +kernel
def t167550 : CertTree := (.conflictDup 1 3 4 7)
theorem t167550_ok : checkTreeNode 11 72 12 [1,5,11,0,9,4,3,0,8,2] [] [] t167550 = true := by
  decide +kernel
def t167549 : CertTree := (.dual 10003 [(1429,p 0x15290710830b24318818c2),(4285,p 0x1218c6)] [])
theorem t167549_ok : checkTreeNode 11 72 12 [1,5,0,0,9,4,3,0,8,2] [11] [] t167549 = true := by
  decide +kernel
def t167548 : CertTree := (.branch false t196182 [(2,t196183),(4,t196184)])
theorem t167548_ok : checkTreeNode 11 72 12 [1,5,0,9,0,4,3,11,8,2] [] [] t167548 = true := by
  dsimp only [t167548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196182_ok,t196183_ok,t196184_ok]
  decide +kernel
def t167547 : CertTree := (.branch false t196179 [(2,t196180),(7,t196181)])
theorem t167547_ok : checkTreeNode 11 72 12 [1,5,0,9,11,4,3,0,8,2] [] [] t167547 = true := by
  dsimp only [t167547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196179_ok,t196180_ok,t196181_ok]
  decide +kernel
def t167546 : CertTree := (.branch false t196176 [(4,t196177),(7,t196178)])
theorem t167546_ok : checkTreeNode 11 72 12 [1,5,11,9,0,4,3,0,8,2] [] [] t167546 = true := by
  dsimp only [t167546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196176_ok,t196177_ok,t196178_ok]
  decide +kernel
def t167545 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e394824418820c2),(1428,p 0x529418c6)] [])
theorem t167545_ok : checkTreeNode 11 72 12 [1,5,0,9,0,4,3,0,8,2] [11] [] t167545 = true := by
  decide +kernel
def t167544 : CertTree := (.conflictDup 1 3 6 8)
theorem t167544_ok : checkTreeNode 11 72 12 [1,5,9,0,0,4,3,11,8,2] [] [] t167544 = true := by
  decide +kernel
def t167543 : CertTree := (.conflictDup 0 3 4 6)
theorem t167543_ok : checkTreeNode 11 72 12 [1,5,9,0,11,4,3,0,8,2] [] [] t167543 = true := by
  decide +kernel
def t167542 : CertTree := (.branch false t196173 [(4,t196174),(7,t196175)])
theorem t167542_ok : checkTreeNode 11 72 12 [1,5,9,11,0,4,3,0,8,2] [] [] t167542 = true := by
  dsimp only [t167542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196173_ok,t196174_ok,t196175_ok]
  decide +kernel
def t167541 : CertTree := (.dual 2 [(1,p 0x1121071a2108)] [])
theorem t167541_ok : checkTreeNode 11 72 12 [1,5,9,0,0,4,3,0,8,2] [11] [] t167541 = true := by
  decide +kernel
def t167540 : CertTree := (.branch false t196170 [(2,t196171),(8,t196172)])
theorem t167540_ok : checkTreeNode 11 72 12 [1,5,0,10,9,4,3,8,0,2] [] [] t167540 = true := by
  dsimp only [t167540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196170_ok,t196171_ok,t196172_ok]
  decide +kernel
def t167539 : CertTree := (.advance 8 10 t196169)
theorem t167539_ok : checkTreeNode 11 72 12 [1,5,0,9,0,4,3,8,10,2] [] [] t167539 = true := by
  dsimp only [t167539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196169_ok]
  decide +kernel
def t167538 : CertTree := (.branch false t196166 [(2,t196167),(8,t196168)])
theorem t167538_ok : checkTreeNode 11 72 12 [1,5,0,9,10,4,3,8,0,2] [] [] t167538 = true := by
  dsimp only [t167538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196166_ok,t196167_ok,t196168_ok]
  decide +kernel
def t167537 : CertTree := (.advance 4 6 t196165)
theorem t167537_ok : checkTreeNode 11 72 12 [1,5,0,10,8,4,3,0,9,2] [] [] t167537 = true := by
  dsimp only [t167537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196165_ok]
  decide +kernel
def t167536 : CertTree := (.branch false t196162 [(2,t196163),(4,t196164)])
theorem t167536_ok : checkTreeNode 11 72 12 [1,5,0,8,0,4,3,10,9,2] [] [] t167536 = true := by
  dsimp only [t167536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196162_ok,t196163_ok,t196164_ok]
  decide +kernel
def t167535 : CertTree := (.branch false t196159 [(2,t196160),(7,t196161)])
theorem t167535_ok : checkTreeNode 11 72 12 [1,5,0,8,10,4,3,0,9,2] [] [] t167535 = true := by
  dsimp only [t167535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196159_ok,t196160_ok,t196161_ok]
  decide +kernel
def t167534 : CertTree := (.branch false t196156 [(4,t196157),(7,t196158)])
theorem t167534_ok : checkTreeNode 11 72 12 [1,5,10,8,0,4,3,0,9,2] [] [] t167534 = true := by
  dsimp only [t167534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196156_ok,t196157_ok,t196158_ok]
  decide +kernel
def t167533 : CertTree := (.conflictDup 3 6 7 10)
theorem t167533_ok : checkTreeNode 11 72 12 [1,5,0,8,10,4,3,9,11,2] [] [] t167533 = true := by
  decide +kernel
def t167532 : CertTree := (.conflictDup 1 3 5 8)
theorem t167532_ok : checkTreeNode 11 72 12 [1,5,11,8,10,4,3,9,0,2] [] [] t167532 = true := by
  decide +kernel
def t167531 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167531_ok : checkTreeNode 11 72 12 [1,5,0,8,10,4,3,9,0,2] [11] [] t167531 = true := by
  decide +kernel
def t167530 : CertTree := (.conflictDup 3 6 7 9)
theorem t167530_ok : checkTreeNode 11 72 12 [1,5,0,8,9,4,3,11,10,2] [] [] t167530 = true := by
  decide +kernel
def t167529 : CertTree := (.conflictDup 1 3 4 7)
theorem t167529_ok : checkTreeNode 11 72 12 [1,5,11,8,9,4,3,0,10,2] [] [] t167529 = true := by
  decide +kernel
def t167528 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c24418820c2),(1428,p 0x18c6)] [])
theorem t167528_ok : checkTreeNode 11 72 12 [1,5,0,8,9,4,3,0,10,2] [11] [] t167528 = true := by
  decide +kernel
def t167527 : CertTree := (.conflictDup 0 4 7 10)
theorem t167527_ok : checkTreeNode 11 72 12 [1,5,9,8,0,4,3,11,10,2] [] [] t167527 = true := by
  decide +kernel
def t167526 : CertTree := (.conflictDup 0 3 4 6)
theorem t167526_ok : checkTreeNode 11 72 12 [1,5,9,8,11,4,3,0,10,2] [] [] t167526 = true := by
  decide +kernel
def t167525 : CertTree := (.dual 2 [(1,p 0x44841c314a)] [])
theorem t167525_ok : checkTreeNode 11 72 12 [1,5,9,8,0,4,3,0,10,2] [11] [] t167525 = true := by
  decide +kernel
def t167524 : CertTree := (.branch false t196153 [(4,t196154),(7,t196155)])
theorem t167524_ok : checkTreeNode 11 72 12 [1,5,8,10,0,4,3,0,9,2] [] [] t167524 = true := by
  dsimp only [t167524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196153_ok,t196154_ok,t196155_ok]
  decide +kernel
def t167523 : CertTree := (.conflictDup 1 3 8 10)
theorem t167523_ok : checkTreeNode 11 72 12 [1,5,8,10,0,4,3,9,11,2] [] [] t167523 = true := by
  decide +kernel
def t167522 : CertTree := (.conflictDup 2 4 4 7)
theorem t167522_ok : checkTreeNode 11 72 12 [1,5,8,10,11,4,3,9,0,2] [] [] t167522 = true := by
  decide +kernel
def t167521 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t167521_ok : checkTreeNode 11 72 12 [1,5,8,10,0,4,3,9,0,2] [11] [] t167521 = true := by
  decide +kernel
def t167520 : CertTree := (.conflictDup 0 4 7 10)
theorem t167520_ok : checkTreeNode 11 72 12 [1,5,8,9,0,4,3,11,10,2] [] [] t167520 = true := by
  decide +kernel
def t167519 : CertTree := (.advance 8 10 t196152)
theorem t167519_ok : checkTreeNode 11 72 12 [1,5,8,9,11,4,3,0,10,2] [] [] t167519 = true := by
  dsimp only [t167519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196152_ok]
  decide +kernel
def t167518 : CertTree := (.dual 2 [(1,p 0x44841c314a)] [])
theorem t167518_ok : checkTreeNode 11 72 12 [1,5,8,9,0,4,3,0,10,2] [11] [] t167518 = true := by
  decide +kernel
def t130985 : CertTree := (.conflictDup 3 6 7 10)
theorem t130985_ok : checkTreeNode 11 72 11 [1,0,0,5,9,4,3,10,6,2] [] [] t130985 = true := by
  decide +kernel
def t130984 : CertTree := (.branch false t167574 [(1,t167575),(7,t167576)])
theorem t130984_ok : checkTreeNode 11 72 11 [1,0,10,5,9,4,3,0,6,2] [] [] t130984 = true := by
  dsimp only [t130984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167574_ok,t167575_ok,t167576_ok]
  decide +kernel
def t130983 : CertTree := (.advance 0 2 t167573)
theorem t130983_ok : checkTreeNode 11 72 11 [1,10,0,5,9,4,3,0,6,2] [] [] t130983 = true := by
  dsimp only [t130983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167573_ok]
  decide +kernel
def t130982 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t130982_ok : checkTreeNode 11 72 11 [1,0,0,5,9,4,3,0,6,2] [10] [] t130982 = true := by
  decide +kernel
def t130981 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t130981_ok : checkTreeNode 11 72 11 [1,0,9,5,0,4,3,10,6,2] [] [] t130981 = true := by
  decide +kernel
def t130980 : CertTree := (.conflictDup 2 4 4 6)
theorem t130980_ok : checkTreeNode 11 72 11 [1,0,9,5,10,4,3,0,6,2] [] [] t130980 = true := by
  decide +kernel
def t130979 : CertTree := (.advance 0 2 t167572)
theorem t130979_ok : checkTreeNode 11 72 11 [1,10,9,5,0,4,3,0,6,2] [] [] t130979 = true := by
  dsimp only [t130979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167572_ok]
  decide +kernel
def t130978 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t130978_ok : checkTreeNode 11 72 11 [1,0,9,5,0,4,3,0,6,2] [10] [] t130978 = true := by
  decide +kernel
def t130977 : CertTree := (.branch false t167568 [(2,t167569),(4,t167570),(7,t167571)])
theorem t130977_ok : checkTreeNode 11 72 11 [1,9,0,5,0,4,3,0,6,2] [] [] t130977 = true := by
  dsimp only [t130977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167568_ok,t167569_ok,t167570_ok,t167571_ok]
  decide +kernel
def t130976 : CertTree := (.advance 2 4 t167567)
theorem t130976_ok : checkTreeNode 11 72 11 [1,8,6,5,0,4,3,0,10,2] [] [] t130976 = true := by
  dsimp only [t130976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167567_ok]
  decide +kernel
def t130975 : CertTree := (.advance 2 4 t167566)
theorem t130975_ok : checkTreeNode 11 72 11 [1,8,6,5,0,4,3,10,0,2] [] [] t130975 = true := by
  dsimp only [t130975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167566_ok]
  decide +kernel
def t130974 : CertTree := (.conflictDup 1 3 4 6)
theorem t130974_ok : checkTreeNode 11 72 11 [1,8,6,5,10,4,3,0,0,2] [] [] t130974 = true := by
  decide +kernel
def t130973 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t130973_ok : checkTreeNode 11 72 11 [1,8,6,5,0,4,3,0,0,2] [10] [] t130973 = true := by
  decide +kernel
def t130972 : CertTree := (.conflictDup 4 7 7 9)
theorem t130972_ok : checkTreeNode 11 72 11 [1,0,5,0,9,4,3,10,6,2] [] [] t130972 = true := by
  decide +kernel
def t130971 : CertTree := (.branch false t167563 [(1,t167564),(7,t167565)])
theorem t130971_ok : checkTreeNode 11 72 11 [1,0,5,10,9,4,3,0,6,2] [] [] t130971 = true := by
  dsimp only [t130971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167563_ok,t167564_ok,t167565_ok]
  decide +kernel
def t130970 : CertTree := (.conflictDup 0 3 4 7)
theorem t130970_ok : checkTreeNode 11 72 11 [1,10,5,0,9,4,3,0,6,2] [] [] t130970 = true := by
  decide +kernel
def t130969 : CertTree := (.dual 10000 [(714,p 0x2a520e290610828f1c83122082),(1429,p 0x890838910830e1882)] [])
theorem t130969_ok : checkTreeNode 11 72 11 [1,0,5,0,9,4,3,0,6,2] [10] [] t130969 = true := by
  decide +kernel
def t130968 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t130968_ok : checkTreeNode 11 72 11 [1,0,5,9,0,4,3,10,6,2] [] [] t130968 = true := by
  decide +kernel
def t130967 : CertTree := (.conflictDup 2 4 4 6)
theorem t130967_ok : checkTreeNode 11 72 11 [1,0,5,9,10,4,3,0,6,2] [] [] t130967 = true := by
  decide +kernel
def t130966 : CertTree := (.advance 0 2 t167562)
theorem t130966_ok : checkTreeNode 11 72 11 [1,10,5,9,0,4,3,0,6,2] [] [] t130966 = true := by
  dsimp only [t130966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167562_ok]
  decide +kernel
def t130965 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t130965_ok : checkTreeNode 11 72 11 [1,0,5,9,0,4,3,0,6,2] [10] [] t130965 = true := by
  decide +kernel
def t130964 : CertTree := (.branch false t167558 [(3,t167559),(4,t167560),(7,t167561)])
theorem t130964_ok : checkTreeNode 11 72 11 [1,9,5,0,0,4,3,0,6,2] [] [] t130964 = true := by
  dsimp only [t130964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167558_ok,t167559_ok,t167560_ok,t167561_ok]
  decide +kernel
def t130963 : CertTree := (.advance 2 4 t167557)
theorem t130963_ok : checkTreeNode 11 72 11 [1,8,5,6,0,4,3,0,10,2] [] [] t130963 = true := by
  dsimp only [t130963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167557_ok]
  decide +kernel
def t130962 : CertTree := (.conflictDup 1 3 6 8)
theorem t130962_ok : checkTreeNode 11 72 11 [1,8,5,6,0,4,3,10,0,2] [] [] t130962 = true := by
  decide +kernel
def t130961 : CertTree := (.conflictDup 0 3 4 6)
theorem t130961_ok : checkTreeNode 11 72 11 [1,8,5,6,10,4,3,0,0,2] [] [] t130961 = true := by
  decide +kernel
def t130960 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t130960_ok : checkTreeNode 11 72 11 [1,8,5,6,0,4,3,0,0,2] [10] [] t130960 = true := by
  decide +kernel
def t130959 : CertTree := (.branch false t167553 [(2,t167554),(3,t167555),(4,t167556)])
theorem t130959_ok : checkTreeNode 11 72 11 [1,5,0,0,0,4,3,9,8,2] [] [] t130959 = true := by
  dsimp only [t130959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167553_ok,t167554_ok,t167555_ok,t167556_ok]
  decide +kernel
def t130958 : CertTree := (.branch false t167549 [(2,t167550),(3,t167551),(7,t167552)])
theorem t130958_ok : checkTreeNode 11 72 11 [1,5,0,0,9,4,3,0,8,2] [] [] t130958 = true := by
  dsimp only [t130958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167549_ok,t167550_ok,t167551_ok,t167552_ok]
  decide +kernel
def t130957 : CertTree := (.branch false t167545 [(2,t167546),(4,t167547),(7,t167548)])
theorem t130957_ok : checkTreeNode 11 72 11 [1,5,0,9,0,4,3,0,8,2] [] [] t130957 = true := by
  dsimp only [t130957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167545_ok,t167546_ok,t167547_ok,t167548_ok]
  decide +kernel
def t130956 : CertTree := (.branch false t167541 [(3,t167542),(4,t167543),(7,t167544)])
theorem t130956_ok : checkTreeNode 11 72 11 [1,5,9,0,0,4,3,0,8,2] [] [] t130956 = true := by
  dsimp only [t130956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167541_ok,t167542_ok,t167543_ok,t167544_ok]
  decide +kernel
def t130955 : CertTree := (.dual 8 [(1,p 0xd24318818c2),(4,p 0x1218c6)] [])
theorem t130955_ok : checkTreeNode 11 72 11 [1,5,0,0,9,4,3,8,10,2] [] [] t130955 = true := by
  decide +kernel
def t130954 : CertTree := (.advance 6 8 t167540)
theorem t130954_ok : checkTreeNode 11 72 11 [1,5,0,10,9,4,3,8,0,2] [] [] t130954 = true := by
  dsimp only [t130954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167540_ok]
  decide +kernel
def t130953 : CertTree := (.conflictDup 1 3 5 8)
theorem t130953_ok : checkTreeNode 11 72 11 [1,5,10,0,9,4,3,8,0,2] [] [] t130953 = true := by
  decide +kernel
def t130952 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t130952_ok : checkTreeNode 11 72 11 [1,5,0,0,9,4,3,8,0,2] [10] [] t130952 = true := by
  decide +kernel
def t130951 : CertTree := (.advance 6 8 t167539)
theorem t130951_ok : checkTreeNode 11 72 11 [1,5,0,9,0,4,3,8,10,2] [] [] t130951 = true := by
  dsimp only [t130951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167539_ok]
  decide +kernel
def t130950 : CertTree := (.advance 6 8 t167538)
theorem t130950_ok : checkTreeNode 11 72 11 [1,5,0,9,10,4,3,8,0,2] [] [] t130950 = true := by
  dsimp only [t130950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167538_ok]
  decide +kernel
def t130949 : CertTree := (.conflictDup 1 3 5 8)
theorem t130949_ok : checkTreeNode 11 72 11 [1,5,10,9,0,4,3,8,0,2] [] [] t130949 = true := by
  decide +kernel
def t130948 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t130948_ok : checkTreeNode 11 72 11 [1,5,0,9,0,4,3,8,0,2] [10] [] t130948 = true := by
  decide +kernel
def t130947 : CertTree := (.dual 8 [(1,p 0xd24318818c2),(4,p 0x1218c6)] [])
theorem t130947_ok : checkTreeNode 11 72 11 [1,5,0,0,8,4,3,10,9,2] [] [] t130947 = true := by
  decide +kernel
def t130946 : CertTree := (.advance 8 10 t167537)
theorem t130946_ok : checkTreeNode 11 72 11 [1,5,0,10,8,4,3,0,9,2] [] [] t130946 = true := by
  dsimp only [t130946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167537_ok]
  decide +kernel
def t130945 : CertTree := (.conflictDup 1 3 4 7)
theorem t130945_ok : checkTreeNode 11 72 11 [1,5,10,0,8,4,3,0,9,2] [] [] t130945 = true := by
  decide +kernel
def t130944 : CertTree := (.dual 10001 [(1667,p 0xa90838b1c318818c2),(833,p 0x10840b1c318818c2),(2500,p 0x21081618c6)] [])
theorem t130944_ok : checkTreeNode 11 72 11 [1,5,0,0,8,4,3,0,9,2] [10] [] t130944 = true := by
  decide +kernel
def t130943 : CertTree := (.conflictDup 4 6 8 10)
theorem t130943_ok : checkTreeNode 11 72 11 [1,5,0,9,8,4,3,0,10,2] [] [] t130943 = true := by
  decide +kernel
def t130942 : CertTree := (.conflictDup 3 5 5 8)
theorem t130942_ok : checkTreeNode 11 72 11 [1,5,0,9,8,4,3,10,0,2] [] [] t130942 = true := by
  decide +kernel
def t130941 : CertTree := (.conflictDup 1 3 4 7)
theorem t130941_ok : checkTreeNode 11 72 11 [1,5,10,9,8,4,3,0,0,2] [] [] t130941 = true := by
  decide +kernel
def t130940 : CertTree := (.dual 20 [(1,p 0x555290714830a41442083c718838c2),(5,p 0x54842018c6)] [])
theorem t130940_ok : checkTreeNode 11 72 11 [1,5,0,9,8,4,3,0,0,2] [10] [] t130940 = true := by
  decide +kernel
def t130939 : CertTree := (.advance 8 10 t167536)
theorem t130939_ok : checkTreeNode 11 72 11 [1,5,0,8,0,4,3,10,9,2] [] [] t130939 = true := by
  dsimp only [t130939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167536_ok]
  decide +kernel
def t130938 : CertTree := (.advance 8 10 t167535)
theorem t130938_ok : checkTreeNode 11 72 11 [1,5,0,8,10,4,3,0,9,2] [] [] t130938 = true := by
  dsimp only [t130938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167535_ok]
  decide +kernel
def t130937 : CertTree := (.advance 8 10 t167534)
theorem t130937_ok : checkTreeNode 11 72 11 [1,5,10,8,0,4,3,0,9,2] [] [] t130937 = true := by
  dsimp only [t130937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167534_ok]
  decide +kernel
def t130936 : CertTree := (.dual 8 [(1,p 0x2a520e25061e39482c418820c2),(1,p 0x529418c6)] [])
theorem t130936_ok : checkTreeNode 11 72 11 [1,5,0,8,0,4,3,0,9,2] [10] [] t130936 = true := by
  decide +kernel
def t130935 : CertTree := (.conflictDup 6 8 8 10)
theorem t130935_ok : checkTreeNode 11 72 11 [1,5,0,8,0,4,3,9,10,2] [] [] t130935 = true := by
  decide +kernel
def t130934 : CertTree := (.branch false t167531 [(2,t167532),(8,t167533)])
theorem t130934_ok : checkTreeNode 11 72 11 [1,5,0,8,10,4,3,9,0,2] [] [] t130934 = true := by
  dsimp only [t130934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167531_ok,t167532_ok,t167533_ok]
  decide +kernel
def t130933 : CertTree := (.conflictDup 0 3 5 8)
theorem t130933_ok : checkTreeNode 11 72 11 [1,5,10,8,0,4,3,9,0,2] [] [] t130933 = true := by
  decide +kernel
def t130932 : CertTree := (.dual 5000 [(156,p 0x54a4a0524e292622394834518828c2),(469,p 0x54a4a0524e292622394824418820c2)] [])
theorem t130932_ok : checkTreeNode 11 72 11 [1,5,0,8,0,4,3,9,0,2] [10] [] t130932 = true := by
  decide +kernel
def t130931 : CertTree := (.branch false t167528 [(2,t167529),(7,t167530)])
theorem t130931_ok : checkTreeNode 11 72 11 [1,5,0,8,9,4,3,0,10,2] [] [] t130931 = true := by
  dsimp only [t130931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167528_ok,t167529_ok,t167530_ok]
  decide +kernel
def t130930 : CertTree := (.conflictDup 4 6 6 8)
theorem t130930_ok : checkTreeNode 11 72 11 [1,5,0,8,9,4,3,10,0,2] [] [] t130930 = true := by
  decide +kernel
def t130929 : CertTree := (.conflictDup 0 3 4 7)
theorem t130929_ok : checkTreeNode 11 72 11 [1,5,10,8,9,4,3,0,0,2] [] [] t130929 = true := by
  decide +kernel
def t130928 : CertTree := (.dual 20 [(1,p 0x555290714830a41442083c718838c2),(5,p 0x54842018c6)] [])
theorem t130928_ok : checkTreeNode 11 72 11 [1,5,0,8,9,4,3,0,0,2] [10] [] t130928 = true := by
  decide +kernel
def t130927 : CertTree := (.branch false t167525 [(4,t167526),(7,t167527)])
theorem t130927_ok : checkTreeNode 11 72 11 [1,5,9,8,0,4,3,0,10,2] [] [] t130927 = true := by
  dsimp only [t130927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167525_ok,t167526_ok,t167527_ok]
  decide +kernel
def t130926 : CertTree := (.conflictDup 2 4 5 8)
theorem t130926_ok : checkTreeNode 11 72 11 [1,5,9,8,0,4,3,10,0,2] [] [] t130926 = true := by
  decide +kernel
def t130925 : CertTree := (.conflictDup 2 4 4 7)
theorem t130925_ok : checkTreeNode 11 72 11 [1,5,9,8,10,4,3,0,0,2] [] [] t130925 = true := by
  decide +kernel
def t130924 : CertTree := (.dual 9999 [(667,p 0x2aa94838941878e520528c2944),(666,p 0x1554a41c420c3c72902946),(1334,p 0x4a52)] [])
theorem t130924_ok : checkTreeNode 11 72 11 [1,5,9,8,0,4,3,0,0,2] [10] [] t130924 = true := by
  decide +kernel
def t130923 : CertTree := (.conflictDup 1 3 6 8)
theorem t130923_ok : checkTreeNode 11 72 11 [1,5,8,0,0,4,3,10,9,2] [] [] t130923 = true := by
  decide +kernel
def t130922 : CertTree := (.conflictDup 0 3 4 6)
theorem t130922_ok : checkTreeNode 11 72 11 [1,5,8,0,10,4,3,0,9,2] [] [] t130922 = true := by
  decide +kernel
def t130921 : CertTree := (.advance 8 10 t167524)
theorem t130921_ok : checkTreeNode 11 72 11 [1,5,8,10,0,4,3,0,9,2] [] [] t130921 = true := by
  dsimp only [t130921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167524_ok]
  decide +kernel
def t130920 : CertTree := (.dual 8 [(1,p 0x2a520e21061e68a41842082102),(1,p 0x21081a2108)] [])
theorem t130920_ok : checkTreeNode 11 72 11 [1,5,8,0,0,4,3,0,9,2] [10] [] t130920 = true := by
  decide +kernel
def t130919 : CertTree := (.conflictDup 6 8 8 10)
theorem t130919_ok : checkTreeNode 11 72 11 [1,5,8,0,0,4,3,9,10,2] [] [] t130919 = true := by
  decide +kernel
def t130918 : CertTree := (.conflictDup 0 3 4 6)
theorem t130918_ok : checkTreeNode 11 72 11 [1,5,8,0,10,4,3,9,0,2] [] [] t130918 = true := by
  decide +kernel
def t130917 : CertTree := (.branch false t167521 [(4,t167522),(8,t167523)])
theorem t130917_ok : checkTreeNode 11 72 11 [1,5,8,10,0,4,3,9,0,2] [] [] t130917 = true := by
  dsimp only [t130917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167521_ok,t167522_ok,t167523_ok]
  decide +kernel
def t130916 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t130916_ok : checkTreeNode 11 72 11 [1,5,8,0,0,4,3,9,0,2] [10] [] t130916 = true := by
  decide +kernel
def t130915 : CertTree := (.branch false t167518 [(4,t167519),(7,t167520)])
theorem t130915_ok : checkTreeNode 11 72 11 [1,5,8,9,0,4,3,0,10,2] [] [] t130915 = true := by
  dsimp only [t130915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167518_ok,t167519_ok,t167520_ok]
  decide +kernel
def t130914 : CertTree := (.conflictDup 1 3 6 8)
theorem t130914_ok : checkTreeNode 11 72 11 [1,5,8,9,0,4,3,10,0,2] [] [] t130914 = true := by
  decide +kernel
def t130913 : CertTree := (.conflictDup 2 4 4 7)
theorem t130913_ok : checkTreeNode 11 72 11 [1,5,8,9,10,4,3,0,0,2] [] [] t130913 = true := by
  decide +kernel
def t130912 : CertTree := (.dual 9999 [(667,p 0x2aa94838941878e520528c2944),(666,p 0x1554a41c420c3c72902946),(1334,p 0x4a52)] [])
theorem t130912_ok : checkTreeNode 11 72 11 [1,5,8,9,0,4,3,0,0,2] [10] [] t130912 = true := by
  decide +kernel
def t91294 : CertTree := (.dual 13 [(1,p 0x4472905922082),(1,p 0x3c62904922082)] [])
theorem t91294_ok : checkTreeNode 11 72 10 [1,0,0,5,0,4,3,9,6,2] [] [] t91294 = true := by
  decide +kernel
def t91293 : CertTree := (.branch false t130982 [(1,t130983),(2,t130984),(7,t130985)])
theorem t91293_ok : checkTreeNode 11 72 10 [1,0,0,5,9,4,3,0,6,2] [] [] t91293 = true := by
  dsimp only [t91293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130982_ok,t130983_ok,t130984_ok,t130985_ok]
  decide +kernel
def t91292 : CertTree := (.branch false t130978 [(1,t130979),(4,t130980),(7,t130981)])
theorem t91292_ok : checkTreeNode 11 72 10 [1,0,9,5,0,4,3,0,6,2] [] [] t91292 = true := by
  dsimp only [t91292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130978_ok,t130979_ok,t130980_ok,t130981_ok]
  decide +kernel
def t91291 : CertTree := (.advance 0 2 t130977)
theorem t91291_ok : checkTreeNode 11 72 10 [1,9,0,5,0,4,3,0,6,2] [] [] t91291 = true := by
  dsimp only [t91291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130977_ok]
  decide +kernel
def t91290 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t91290_ok : checkTreeNode 11 72 10 [1,0,0,5,0,4,3,0,6,2] [9] [] t91290 = true := by
  decide +kernel
def t91289 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t91289_ok : checkTreeNode 11 72 10 [1,0,6,5,0,4,3,9,8,2] [] [] t91289 = true := by
  decide +kernel
def t91288 : CertTree := (.dual 10002 [(909,p 0x2a520e2506162882),(455,p 0x152907122082)] [])
theorem t91288_ok : checkTreeNode 11 72 10 [1,0,6,5,9,4,3,0,8,2] [] [] t91288 = true := by
  decide +kernel
def t91287 : CertTree := (.conflictDup 0 2 8 10)
theorem t91287_ok : checkTreeNode 11 72 10 [1,9,6,5,0,4,3,0,8,2] [] [] t91287 = true := by
  decide +kernel
def t91286 : CertTree := (.dual 10 [(1,p 0x2a520e290622394818a3122082),(1,p 0x14a50a1082)] [])
theorem t91286_ok : checkTreeNode 11 72 10 [1,0,6,5,0,4,3,0,8,2] [9] [] t91286 = true := by
  decide +kernel
def t91285 : CertTree := (.branch false t130973 [(4,t130974),(7,t130975),(8,t130976)])
theorem t91285_ok : checkTreeNode 11 72 10 [1,8,6,5,0,4,3,0,0,2] [] [] t91285 = true := by
  dsimp only [t91285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130973_ok,t130974_ok,t130975_ok,t130976_ok]
  decide +kernel
def t91284 : CertTree := (.dual 8 [(1,p 0x44b10830e1882),(1,p 0x3c910830e1882)] [])
theorem t91284_ok : checkTreeNode 11 72 10 [1,0,5,0,0,4,3,9,6,2] [] [] t91284 = true := by
  decide +kernel
def t91283 : CertTree := (.branch false t130969 [(1,t130970),(3,t130971),(7,t130972)])
theorem t91283_ok : checkTreeNode 11 72 10 [1,0,5,0,9,4,3,0,6,2] [] [] t91283 = true := by
  dsimp only [t91283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130969_ok,t130970_ok,t130971_ok,t130972_ok]
  decide +kernel
def t91282 : CertTree := (.branch false t130965 [(1,t130966),(4,t130967),(7,t130968)])
theorem t91282_ok : checkTreeNode 11 72 10 [1,0,5,9,0,4,3,0,6,2] [] [] t91282 = true := by
  dsimp only [t91282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130965_ok,t130966_ok,t130967_ok,t130968_ok]
  decide +kernel
def t91281 : CertTree := (.advance 0 2 t130964)
theorem t91281_ok : checkTreeNode 11 72 10 [1,9,5,0,0,4,3,0,6,2] [] [] t91281 = true := by
  dsimp only [t91281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130964_ok]
  decide +kernel
def t91280 : CertTree := (.dual 10 [(1,p 0x54a41c520c44f1883122082),(1,p 0xb10840a1082)] [])
theorem t91280_ok : checkTreeNode 11 72 10 [1,0,5,0,0,4,3,0,6,2] [9] [] t91280 = true := by
  decide +kernel
def t91279 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t91279_ok : checkTreeNode 11 72 10 [1,0,5,6,0,4,3,9,8,2] [] [] t91279 = true := by
  decide +kernel
def t91278 : CertTree := (.dual 8 [(1,p 0x2a520e2506162882)] [])
theorem t91278_ok : checkTreeNode 11 72 10 [1,0,5,6,9,4,3,0,8,2] [] [] t91278 = true := by
  decide +kernel
def t91277 : CertTree := (.conflictDup 0 2 8 10)
theorem t91277_ok : checkTreeNode 11 72 10 [1,9,5,6,0,4,3,0,8,2] [] [] t91277 = true := by
  decide +kernel
def t91276 : CertTree := (.dual 10 [(1,p 0x2a520e290622394818a3122082),(1,p 0x14a50a1082)] [])
theorem t91276_ok : checkTreeNode 11 72 10 [1,0,5,6,0,4,3,0,8,2] [9] [] t91276 = true := by
  decide +kernel
def t91275 : CertTree := (.branch false t130960 [(4,t130961),(7,t130962),(8,t130963)])
theorem t91275_ok : checkTreeNode 11 72 10 [1,8,5,6,0,4,3,0,0,2] [] [] t91275 = true := by
  dsimp only [t91275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130960_ok,t130961_ok,t130962_ok,t130963_ok]
  decide +kernel
def t91274 : CertTree := (.advance 8 10 t130959)
theorem t91274_ok : checkTreeNode 11 72 10 [1,5,0,0,0,4,3,9,8,2] [] [] t91274 = true := by
  dsimp only [t91274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130959_ok]
  decide +kernel
def t91273 : CertTree := (.advance 8 10 t130958)
theorem t91273_ok : checkTreeNode 11 72 10 [1,5,0,0,9,4,3,0,8,2] [] [] t91273 = true := by
  dsimp only [t91273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130958_ok]
  decide +kernel
def t91272 : CertTree := (.advance 8 10 t130957)
theorem t91272_ok : checkTreeNode 11 72 10 [1,5,0,9,0,4,3,0,8,2] [] [] t91272 = true := by
  dsimp only [t91272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130957_ok]
  decide +kernel
def t91271 : CertTree := (.advance 8 10 t130956)
theorem t91271_ok : checkTreeNode 11 72 10 [1,5,9,0,0,4,3,0,8,2] [] [] t91271 = true := by
  dsimp only [t91271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130956_ok]
  decide +kernel
def t91270 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t91270_ok : checkTreeNode 11 72 10 [1,5,0,0,0,4,3,0,8,2] [9] [] t91270 = true := by
  decide +kernel
def t91269 : CertTree := (.conflictDup 6 8 8 10)
theorem t91269_ok : checkTreeNode 11 72 10 [1,5,0,0,0,4,3,8,9,2] [] [] t91269 = true := by
  decide +kernel
def t91268 : CertTree := (.branch false t130952 [(2,t130953),(3,t130954),(8,t130955)])
theorem t91268_ok : checkTreeNode 11 72 10 [1,5,0,0,9,4,3,8,0,2] [] [] t91268 = true := by
  dsimp only [t91268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130952_ok,t130953_ok,t130954_ok,t130955_ok]
  decide +kernel
def t91267 : CertTree := (.branch false t130948 [(2,t130949),(4,t130950),(8,t130951)])
theorem t91267_ok : checkTreeNode 11 72 10 [1,5,0,9,0,4,3,8,0,2] [] [] t91267 = true := by
  dsimp only [t91267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130948_ok,t130949_ok,t130950_ok,t130951_ok]
  decide +kernel
def t91266 : CertTree := (.conflictDup 0 3 5 8)
theorem t91266_ok : checkTreeNode 11 72 10 [1,5,9,0,0,4,3,8,0,2] [] [] t91266 = true := by
  decide +kernel
def t91265 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t91265_ok : checkTreeNode 11 72 10 [1,5,0,0,0,4,3,8,0,2] [9] [] t91265 = true := by
  decide +kernel
def t91264 : CertTree := (.branch false t130944 [(2,t130945),(3,t130946),(7,t130947)])
theorem t91264_ok : checkTreeNode 11 72 10 [1,5,0,0,8,4,3,0,9,2] [] [] t91264 = true := by
  dsimp only [t91264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130944_ok,t130945_ok,t130946_ok,t130947_ok]
  decide +kernel
def t91263 : CertTree := (.conflictDup 4 6 6 8)
theorem t91263_ok : checkTreeNode 11 72 10 [1,5,0,0,8,4,3,9,0,2] [] [] t91263 = true := by
  decide +kernel
def t91262 : CertTree := (.branch false t130940 [(2,t130941),(7,t130942),(8,t130943)])
theorem t91262_ok : checkTreeNode 11 72 10 [1,5,0,9,8,4,3,0,0,2] [] [] t91262 = true := by
  dsimp only [t91262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130940_ok,t130941_ok,t130942_ok,t130943_ok]
  decide +kernel
def t91261 : CertTree := (.conflictDup 0 3 4 7)
theorem t91261_ok : checkTreeNode 11 72 10 [1,5,9,0,8,4,3,0,0,2] [] [] t91261 = true := by
  decide +kernel
def t91260 : CertTree := (.dual 10000 [(3333,p 0x55121071083091c318818c2),(1667,p 0xa4a42108)] [])
theorem t91260_ok : checkTreeNode 11 72 10 [1,5,0,0,8,4,3,0,0,2] [9] [] t91260 = true := by
  decide +kernel
def t91259 : CertTree := (.branch false t130936 [(2,t130937),(4,t130938),(7,t130939)])
theorem t91259_ok : checkTreeNode 11 72 10 [1,5,0,8,0,4,3,0,9,2] [] [] t91259 = true := by
  dsimp only [t91259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130936_ok,t130937_ok,t130938_ok,t130939_ok]
  decide +kernel
def t91258 : CertTree := (.branch false t130932 [(2,t130933),(4,t130934),(8,t130935)])
theorem t91258_ok : checkTreeNode 11 72 10 [1,5,0,8,0,4,3,9,0,2] [] [] t91258 = true := by
  dsimp only [t91258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130932_ok,t130933_ok,t130934_ok,t130935_ok]
  decide +kernel
def t91257 : CertTree := (.branch false t130928 [(2,t130929),(7,t130930),(8,t130931)])
theorem t91257_ok : checkTreeNode 11 72 10 [1,5,0,8,9,4,3,0,0,2] [] [] t91257 = true := by
  dsimp only [t91257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130928_ok,t130929_ok,t130930_ok,t130931_ok]
  decide +kernel
def t91256 : CertTree := (.branch false t130924 [(4,t130925),(7,t130926),(8,t130927)])
theorem t91256_ok : checkTreeNode 11 72 10 [1,5,9,8,0,4,3,0,0,2] [] [] t91256 = true := by
  dsimp only [t91256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130924_ok,t130925_ok,t130926_ok,t130927_ok]
  decide +kernel
def t91255 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t91255_ok : checkTreeNode 11 72 10 [1,5,0,8,0,4,3,0,0,2] [9] [] t91255 = true := by
  decide +kernel
def t91254 : CertTree := (.branch false t130920 [(3,t130921),(4,t130922),(7,t130923)])
theorem t91254_ok : checkTreeNode 11 72 10 [1,5,8,0,0,4,3,0,9,2] [] [] t91254 = true := by
  dsimp only [t91254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130920_ok,t130921_ok,t130922_ok,t130923_ok]
  decide +kernel
def t91253 : CertTree := (.branch false t130916 [(3,t130917),(4,t130918),(8,t130919)])
theorem t91253_ok : checkTreeNode 11 72 10 [1,5,8,0,0,4,3,9,0,2] [] [] t91253 = true := by
  dsimp only [t91253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130916_ok,t130917_ok,t130918_ok,t130919_ok]
  decide +kernel
def t91252 : CertTree := (.conflictDup 1 3 4 6)
theorem t91252_ok : checkTreeNode 11 72 10 [1,5,8,0,9,4,3,0,0,2] [] [] t91252 = true := by
  decide +kernel
def t91251 : CertTree := (.branch false t130912 [(4,t130913),(7,t130914),(8,t130915)])
theorem t91251_ok : checkTreeNode 11 72 10 [1,5,8,9,0,4,3,0,0,2] [] [] t91251 = true := by
  dsimp only [t91251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130912_ok,t130913_ok,t130914_ok,t130915_ok]
  decide +kernel
def t91250 : CertTree := (.dual 8 [(1,p 0xaaa520e21061e68a41842082102),(1,p 0x1521081a2108)] [])
theorem t91250_ok : checkTreeNode 11 72 10 [1,5,8,0,0,4,3,0,0,2] [9] [] t91250 = true := by
  decide +kernel
def t55134 : CertTree := (.branch false t91290 [(1,t91291),(2,t91292),(4,t91293),(7,t91294)])
theorem t55134_ok : checkTreeNode 11 72 9 [1,0,0,5,0,4,3,0,6,2] [] [] t55134 = true := by
  dsimp only [t55134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91290_ok,t91291_ok,t91292_ok,t91293_ok,t91294_ok]
  decide +kernel
def t55133 : CertTree := (.branch false t91286 [(1,t91287),(4,t91288),(7,t91289)])
theorem t55133_ok : checkTreeNode 11 72 9 [1,0,6,5,0,4,3,0,8,2] [] [] t55133 = true := by
  dsimp only [t55133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91286_ok,t91287_ok,t91288_ok,t91289_ok]
  decide +kernel
def t55132 : CertTree := (.conflictDup 2 4 6 8)
theorem t55132_ok : checkTreeNode 11 72 9 [1,0,6,5,0,4,3,8,0,2] [] [] t55132 = true := by
  decide +kernel
def t55131 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t55131_ok : checkTreeNode 11 72 9 [1,0,6,5,8,4,3,0,0,2] [] [] t55131 = true := by
  decide +kernel
def t55130 : CertTree := (.advance 0 2 t91285)
theorem t55130_ok : checkTreeNode 11 72 9 [1,8,6,5,0,4,3,0,0,2] [] [] t55130 = true := by
  dsimp only [t55130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91285_ok]
  decide +kernel
def t55129 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t55129_ok : checkTreeNode 11 72 9 [1,0,6,5,0,4,3,0,0,2] [8] [] t55129 = true := by
  decide +kernel
def t55128 : CertTree := (.branch false t91280 [(1,t91281),(3,t91282),(4,t91283),(7,t91284)])
theorem t55128_ok : checkTreeNode 11 72 9 [1,0,5,0,0,4,3,0,6,2] [] [] t55128 = true := by
  dsimp only [t55128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91280_ok,t91281_ok,t91282_ok,t91283_ok,t91284_ok]
  decide +kernel
def t55127 : CertTree := (.dual 10000 [(1250,p 0x3cd1483122082),(208,p 0x3c910830e1882),(417,p 0x34910830e1882)] [])
theorem t55127_ok : checkTreeNode 11 72 9 [1,0,5,0,0,4,3,6,8,2] [] [] t55127 = true := by
  decide +kernel
def t55126 : CertTree := (.dual 10000 [(167,p 0x54a4a0524e29261492911c83162882),(666,p 0x54a4a0524e292612928f1c83122082),(1167,p 0x525210840e1882)] [])
theorem t55126_ok : checkTreeNode 11 72 9 [1,0,5,0,8,4,3,6,0,2] [] [] t55126 = true := by
  decide +kernel
def t55125 : CertTree := (.conflictDup 2 4 5 8)
theorem t55125_ok : checkTreeNode 11 72 9 [1,0,5,8,0,4,3,6,0,2] [] [] t55125 = true := by
  decide +kernel
def t55124 : CertTree := (.conflictDup 0 2 6 8)
theorem t55124_ok : checkTreeNode 11 72 9 [1,8,5,0,0,4,3,6,0,2] [] [] t55124 = true := by
  decide +kernel
def t55123 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t55123_ok : checkTreeNode 11 72 9 [1,0,5,0,0,4,3,6,0,2] [8] [] t55123 = true := by
  decide +kernel
def t55122 : CertTree := (.conflictDup 4 6 8 10)
theorem t55122_ok : checkTreeNode 11 72 9 [1,0,5,0,6,4,3,0,8,2] [] [] t55122 = true := by
  decide +kernel
def t55121 : CertTree := (.dual 10000 [(167,p 0x54a4a0524e29261492911c83162882),(666,p 0x54a4a0524e292612928f1c83122082),(1167,p 0x525210840e1882)] [])
theorem t55121_ok : checkTreeNode 11 72 9 [1,0,5,0,6,4,3,8,0,2] [] [] t55121 = true := by
  decide +kernel
def t55120 : CertTree := (.conflictDup 2 4 4 7)
theorem t55120_ok : checkTreeNode 11 72 9 [1,0,5,8,6,4,3,0,0,2] [] [] t55120 = true := by
  decide +kernel
def t55119 : CertTree := (.conflictDup 1 3 4 7)
theorem t55119_ok : checkTreeNode 11 72 9 [1,8,5,0,6,4,3,0,0,2] [] [] t55119 = true := by
  decide +kernel
def t55118 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t55118_ok : checkTreeNode 11 72 9 [1,0,5,0,6,4,3,0,0,2] [8] [] t55118 = true := by
  decide +kernel
def t55117 : CertTree := (.branch false t91276 [(1,t91277),(4,t91278),(7,t91279)])
theorem t55117_ok : checkTreeNode 11 72 9 [1,0,5,6,0,4,3,0,8,2] [] [] t55117 = true := by
  dsimp only [t55117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91276_ok,t91277_ok,t91278_ok,t91279_ok]
  decide +kernel
def t55116 : CertTree := (.conflictDup 2 4 6 8)
theorem t55116_ok : checkTreeNode 11 72 9 [1,0,5,6,0,4,3,8,0,2] [] [] t55116 = true := by
  decide +kernel
def t55115 : CertTree := (.dual 9999 [(833,p 0xaaa520e2506162082),(417,p 0xaaa4a0e2106122082),(208,p 0x5552107122082),(209,p 0xa4a41884),(416,p 0x5252)] [])
theorem t55115_ok : checkTreeNode 11 72 9 [1,0,5,6,8,4,3,0,0,2] [] [] t55115 = true := by
  decide +kernel
def t55114 : CertTree := (.advance 0 2 t91275)
theorem t55114_ok : checkTreeNode 11 72 9 [1,8,5,6,0,4,3,0,0,2] [] [] t55114 = true := by
  dsimp only [t55114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91275_ok]
  decide +kernel
def t55113 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t55113_ok : checkTreeNode 11 72 9 [1,0,5,6,0,4,3,0,0,2] [8] [] t55113 = true := by
  decide +kernel
def t55112 : CertTree := (.branch false t91270 [(2,t91271),(3,t91272),(4,t91273),(7,t91274)])
theorem t55112_ok : checkTreeNode 11 72 9 [1,5,0,0,0,4,3,0,8,2] [] [] t55112 = true := by
  dsimp only [t55112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91270_ok,t91271_ok,t91272_ok,t91273_ok,t91274_ok]
  decide +kernel
def t55111 : CertTree := (.branch false t91265 [(2,t91266),(3,t91267),(4,t91268),(8,t91269)])
theorem t55111_ok : checkTreeNode 11 72 9 [1,5,0,0,0,4,3,8,0,2] [] [] t55111 = true := by
  dsimp only [t55111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91265_ok,t91266_ok,t91267_ok,t91268_ok,t91269_ok]
  decide +kernel
def t55110 : CertTree := (.branch false t91260 [(2,t91261),(3,t91262),(7,t91263),(8,t91264)])
theorem t55110_ok : checkTreeNode 11 72 9 [1,5,0,0,8,4,3,0,0,2] [] [] t55110 = true := by
  dsimp only [t55110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91260_ok,t91261_ok,t91262_ok,t91263_ok,t91264_ok]
  decide +kernel
def t55109 : CertTree := (.branch false t91255 [(2,t91256),(4,t91257),(7,t91258),(8,t91259)])
theorem t55109_ok : checkTreeNode 11 72 9 [1,5,0,8,0,4,3,0,0,2] [] [] t55109 = true := by
  dsimp only [t55109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91255_ok,t91256_ok,t91257_ok,t91258_ok,t91259_ok]
  decide +kernel
def t55108 : CertTree := (.branch false t91250 [(3,t91251),(4,t91252),(7,t91253),(8,t91254)])
theorem t55108_ok : checkTreeNode 11 72 9 [1,5,8,0,0,4,3,0,0,2] [] [] t55108 = true := by
  dsimp only [t55108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91250_ok,t91251_ok,t91252_ok,t91253_ok,t91254_ok]
  decide +kernel
def t55107 : CertTree := (.dual 9999 [(714,p 0x1554a41c520c44f2c418820c2),(1429,p 0xaa2420e3c91c318818c2),(714,p 0x94a418c6)] [])
theorem t55107_ok : checkTreeNode 11 72 9 [1,5,0,0,0,4,3,0,0,2] [8] [] t55107 = true := by
  decide +kernel
def t28445 : CertTree := (.advance 8 10 t55134)
theorem t28445_ok : checkTreeNode 11 72 8 [1,0,0,5,0,4,3,0,6,2] [] [] t28445 = true := by
  dsimp only [t28445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55134_ok]
  decide +kernel
def t28444 : CertTree := (.branch false t55129 [(1,t55130),(4,t55131),(7,t55132),(8,t55133)])
theorem t28444_ok : checkTreeNode 11 72 8 [1,0,6,5,0,4,3,0,0,2] [] [] t28444 = true := by
  dsimp only [t28444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55129_ok,t55130_ok,t55131_ok,t55132_ok,t55133_ok]
  decide +kernel
def t28443 : CertTree := (.advance 8 10 t55128)
theorem t28443_ok : checkTreeNode 11 72 8 [1,0,5,0,0,4,3,0,6,2] [] [] t28443 = true := by
  dsimp only [t28443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55128_ok]
  decide +kernel
def t28442 : CertTree := (.branch false t55123 [(1,t55124),(3,t55125),(4,t55126),(8,t55127)])
theorem t28442_ok : checkTreeNode 11 72 8 [1,0,5,0,0,4,3,6,0,2] [] [] t28442 = true := by
  dsimp only [t28442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55123_ok,t55124_ok,t55125_ok,t55126_ok,t55127_ok]
  decide +kernel
def t28441 : CertTree := (.branch false t55118 [(1,t55119),(3,t55120),(7,t55121),(8,t55122)])
theorem t28441_ok : checkTreeNode 11 72 8 [1,0,5,0,6,4,3,0,0,2] [] [] t28441 = true := by
  dsimp only [t28441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55118_ok,t55119_ok,t55120_ok,t55121_ok,t55122_ok]
  decide +kernel
def t28440 : CertTree := (.branch false t55113 [(1,t55114),(4,t55115),(7,t55116),(8,t55117)])
theorem t28440_ok : checkTreeNode 11 72 8 [1,0,5,6,0,4,3,0,0,2] [] [] t28440 = true := by
  dsimp only [t28440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55113_ok,t55114_ok,t55115_ok,t55116_ok,t55117_ok]
  decide +kernel
def t28439 : CertTree := (.branch false t55107 [(2,t55108),(3,t55109),(4,t55110),(7,t55111),(8,t55112)])
theorem t28439_ok : checkTreeNode 11 72 8 [1,5,0,0,0,4,3,0,0,2] [] [] t28439 = true := by
  dsimp only [t28439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55107_ok,t55108_ok,t55109_ok,t55110_ok,t55111_ok,t55112_ok]
  decide +kernel
def t11844 : CertTree := (.advance 5 7 t28445)
theorem t11844_ok : checkTreeNode 11 72 7 [1,0,0,5,0,4,3,0,6,2] [] [] t11844 = true := by
  dsimp only [t11844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28445_ok]
  decide +kernel
def t11843 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c4472905922082),(1,p 0x38a1082)] [])
theorem t11843_ok : checkTreeNode 11 72 7 [1,0,0,5,0,4,3,6,0,2] [] [] t11843 = true := by
  decide +kernel
def t11842 : CertTree := (.dual 9998 [(294,p 0xaaa520e290614828841079e3882),(294,p 0xaaa520e29061482884107962882),(1177,p 0x1544841c38a1082),(882,p 0xa4a438a1082)] [])
theorem t11842_ok : checkTreeNode 11 72 7 [1,0,0,5,6,4,3,0,0,2] [] [] t11842 = true := by
  decide +kernel
def t11841 : CertTree := (.advance 5 7 t28444)
theorem t11841_ok : checkTreeNode 11 72 7 [1,0,6,5,0,4,3,0,0,2] [] [] t11841 = true := by
  dsimp only [t11841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28444_ok]
  decide +kernel
def t11840 : CertTree := (.conflictDup 0 2 5 7)
theorem t11840_ok : checkTreeNode 11 72 7 [1,6,0,5,0,4,3,0,0,2] [] [] t11840 = true := by
  decide +kernel
def t11839 : CertTree := (.dual 10001 [(159,p 0x1554a41c520c3c729079e3882),(952,p 0x1554a41c520c3c72906922082),(1111,p 0x25290a1082)] [])
theorem t11839_ok : checkTreeNode 11 72 7 [1,0,0,5,0,4,3,0,0,2] [6] [] t11839 = true := by
  decide +kernel
def t11838 : CertTree := (.advance 5 7 t28443)
theorem t11838_ok : checkTreeNode 11 72 7 [1,0,5,0,0,4,3,0,6,2] [] [] t11838 = true := by
  dsimp only [t11838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28443_ok]
  decide +kernel
def t11837 : CertTree := (.advance 5 7 t28442)
theorem t11837_ok : checkTreeNode 11 72 7 [1,0,5,0,0,4,3,6,0,2] [] [] t11837 = true := by
  dsimp only [t11837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28442_ok]
  decide +kernel
def t11836 : CertTree := (.advance 5 7 t28441)
theorem t11836_ok : checkTreeNode 11 72 7 [1,0,5,0,6,4,3,0,0,2] [] [] t11836 = true := by
  dsimp only [t11836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28441_ok]
  decide +kernel
def t11835 : CertTree := (.advance 5 7 t28440)
theorem t11835_ok : checkTreeNode 11 72 7 [1,0,5,6,0,4,3,0,0,2] [] [] t11835 = true := by
  dsimp only [t11835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28440_ok]
  decide +kernel
def t11834 : CertTree := (.conflictDup 0 2 5 7)
theorem t11834_ok : checkTreeNode 11 72 7 [1,6,5,0,0,4,3,0,0,2] [] [] t11834 = true := by
  decide +kernel
def t11833 : CertTree := (.dual 10005 [(556,p 0x1554a41c520c44f1c831a2082),(1111,p 0x154c841c420c3c91083121882)] [])
theorem t11833_ok : checkTreeNode 11 72 7 [1,0,5,0,0,4,3,0,0,2] [6] [] t11833 = true := by
  decide +kernel
def t11832 : CertTree := (.advance 5 7 t28439)
theorem t11832_ok : checkTreeNode 11 72 7 [1,5,0,0,0,4,3,0,0,2] [] [] t11832 = true := by
  dsimp only [t11832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28439_ok]
  decide +kernel
def t3735 : CertTree := (.branch false t11839 [(1,t11840),(2,t11841),(4,t11842),(7,t11843),(8,t11844)])
theorem t3735_ok : checkTreeNode 11 72 6 [1,0,0,5,0,4,3,0,0,2] [] [] t3735 = true := by
  dsimp only [t3735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11839_ok,t11840_ok,t11841_ok,t11842_ok,t11843_ok,t11844_ok]
  decide +kernel
def t3734 : CertTree := (.branch false t11833 [(1,t11834),(3,t11835),(4,t11836),(7,t11837),(8,t11838)])
theorem t3734_ok : checkTreeNode 11 72 6 [1,0,5,0,0,4,3,0,0,2] [] [] t3734 = true := by
  dsimp only [t3734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11833_ok,t11834_ok,t11835_ok,t11836_ok,t11837_ok,t11838_ok]
  decide +kernel
def t3733 : CertTree := (.advance 0 2 t11832)
theorem t3733_ok : checkTreeNode 11 72 6 [1,5,0,0,0,4,3,0,0,2] [] [] t3733 = true := by
  dsimp only [t3733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11832_ok]
  decide +kernel
end Pure11L72
