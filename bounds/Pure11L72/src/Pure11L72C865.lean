import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229519 : CertTree := (.conflictDup 1 5 6 10)
theorem t229519_ok : checkTreeNode 11 72 17 [3,1,10,8,12,5,16,6,7,2] [] [] t229519 = true := by
  decide +kernel
def t229518 : CertTree := (.dual 5 [(1,p 0x2641cc)] [])
theorem t229518_ok : checkTreeNode 11 72 17 [3,1,10,8,12,5,0,6,7,2] [16] [] t229518 = true := by
  decide +kernel
def t227778 : CertTree := (.branch false t229518 [(6,t229519)])
theorem t227778_ok : checkTreeNode 11 72 16 [3,1,10,8,12,5,0,6,7,2] [] [] t227778 = true := by
  dsimp only [t227778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229518_ok,t229519_ok]
  decide +kernel
def t227777 : CertTree := (.conflictDup 0 5 6 10)
theorem t227777_ok : checkTreeNode 11 72 16 [3,1,7,13,9,5,15,6,10,2] [] [] t227777 = true := by
  decide +kernel
def t227776 : CertTree := (.dual 1 [] [])
theorem t227776_ok : checkTreeNode 11 72 16 [3,1,7,13,9,5,0,6,10,2] [15] [] t227776 = true := by
  decide +kernel
def t227775 : CertTree := (.conflictDup 1 4 7 9)
theorem t227775_ok : checkTreeNode 11 72 16 [3,1,13,9,7,5,6,15,8,2] [] [] t227775 = true := by
  decide +kernel
def t227774 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t227774_ok : checkTreeNode 11 72 16 [3,1,13,9,7,5,6,0,8,2] [15] [] t227774 = true := by
  decide +kernel
def t227773 : CertTree := (.conflictDup 2 4 7 10)
theorem t227773_ok : checkTreeNode 11 72 16 [3,1,15,9,7,5,6,14,8,2] [13] [] t227773 = true := by
  decide +kernel
def t227772 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227772_ok : checkTreeNode 11 72 16 [3,1,0,9,7,5,6,14,8,2] [15,13] [] t227772 = true := by
  decide +kernel
def t224474 : CertTree := (.advance 7 10 t227778)
theorem t224474_ok : checkTreeNode 11 72 15 [3,1,10,8,12,5,0,6,7,2] [] [] t224474 = true := by
  dsimp only [t224474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227778_ok]
  decide +kernel
def t224473 : CertTree := (.branch false t227776 [(6,t227777)])
theorem t224473_ok : checkTreeNode 11 72 15 [3,1,7,13,9,5,0,6,10,2] [] [] t224473 = true := by
  dsimp only [t224473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227776_ok,t227777_ok]
  decide +kernel
def t224472 : CertTree := (.conflictDup 3 6 7 10)
theorem t224472_ok : checkTreeNode 11 72 15 [3,1,0,10,8,5,6,14,7,2] [12] [] t224472 = true := by
  decide +kernel
def t224471 : CertTree := (.conflictDup 0 3 3 5)
theorem t224471_ok : checkTreeNode 11 72 15 [3,1,14,10,8,5,6,0,7,2] [12] [] t224471 = true := by
  decide +kernel
def t224470 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t224470_ok : checkTreeNode 11 72 15 [3,1,0,10,8,5,6,0,7,2] [14,12] [] t224470 = true := by
  decide +kernel
def t224469 : CertTree := (.conflictDup 2 4 7 10)
theorem t224469_ok : checkTreeNode 11 72 15 [3,1,14,8,10,5,6,13,7,2] [12] [] t224469 = true := by
  decide +kernel
def t224468 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224468_ok : checkTreeNode 11 72 15 [3,1,0,8,10,5,6,13,7,2] [14,12] [] t224468 = true := by
  decide +kernel
def t224467 : CertTree := (.branch false t227774 [(7,t227775)])
theorem t224467_ok : checkTreeNode 11 72 15 [3,1,13,9,7,5,6,0,8,2] [] [] t224467 = true := by
  dsimp only [t224467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227774_ok,t227775_ok]
  decide +kernel
def t224466 : CertTree := (.branch false t227772 [(2,t227773)])
theorem t224466_ok : checkTreeNode 11 72 15 [3,1,0,9,7,5,6,14,8,2] [13] [] t224466 = true := by
  dsimp only [t224466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227772_ok,t227773_ok]
  decide +kernel
def t224465 : CertTree := (.conflictDup 0 3 4 7)
theorem t224465_ok : checkTreeNode 11 72 15 [3,1,14,9,7,5,6,0,8,2] [13] [] t224465 = true := by
  decide +kernel
def t224464 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t224464_ok : checkTreeNode 11 72 15 [3,1,0,9,7,5,6,0,8,2] [14,13] [] t224464 = true := by
  decide +kernel
def t216885 : CertTree := (.advance 0 3 t224474)
theorem t216885_ok : checkTreeNode 11 72 14 [3,1,10,8,12,5,0,6,7,2] [] [] t216885 = true := by
  dsimp only [t216885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224474_ok]
  decide +kernel
def t216884 : CertTree := (.conflictDup 5 7 7 10)
theorem t216884_ok : checkTreeNode 11 72 14 [3,1,7,0,9,5,13,6,10,2] [] [] t216884 = true := by
  decide +kernel
def t216883 : CertTree := (.advance 4 6 t224473)
theorem t216883_ok : checkTreeNode 11 72 14 [3,1,7,13,9,5,0,6,10,2] [] [] t216883 = true := by
  dsimp only [t216883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224473_ok]
  decide +kernel
def t216882 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t216882_ok : checkTreeNode 11 72 14 [3,1,7,0,9,5,0,6,10,2] [13] [] t216882 = true := by
  decide +kernel
def t216881 : CertTree := (.branch false t224470 [(2,t224471),(7,t224472)])
theorem t216881_ok : checkTreeNode 11 72 14 [3,1,0,10,8,5,6,0,7,2] [12] [] t216881 = true := by
  dsimp only [t216881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224470_ok,t224471_ok,t224472_ok]
  decide +kernel
def t216880 : CertTree := (.branch false t224468 [(2,t224469)])
theorem t216880_ok : checkTreeNode 11 72 14 [3,1,0,8,10,5,6,13,7,2] [12] [] t216880 = true := by
  dsimp only [t216880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224468_ok,t224469_ok]
  decide +kernel
def t216879 : CertTree := (.conflictDup 2 4 4 7)
theorem t216879_ok : checkTreeNode 11 72 14 [3,1,13,8,10,5,6,0,7,2] [12] [] t216879 = true := by
  decide +kernel
def t216878 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216878_ok : checkTreeNode 11 72 14 [3,1,0,8,10,5,6,0,7,2] [13,12] [] t216878 = true := by
  decide +kernel
def t216877 : CertTree := (.conflictDup 3 6 6 10)
theorem t216877_ok : checkTreeNode 11 72 14 [3,1,0,13,7,5,6,9,8,2] [] [] t216877 = true := by
  decide +kernel
def t216876 : CertTree := (.conflictDup 0 3 7 9)
theorem t216876_ok : checkTreeNode 11 72 14 [3,1,13,0,7,5,6,9,8,2] [] [] t216876 = true := by
  decide +kernel
def t216875 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t216875_ok : checkTreeNode 11 72 14 [3,1,0,0,7,5,6,9,8,2] [13] [] t216875 = true := by
  decide +kernel
def t216874 : CertTree := (.conflictDup 3 6 7 9)
theorem t216874_ok : checkTreeNode 11 72 14 [3,1,0,9,7,5,6,13,8,2] [] [] t216874 = true := by
  decide +kernel
def t216873 : CertTree := (.advance 1 3 t224467)
theorem t216873_ok : checkTreeNode 11 72 14 [3,1,13,9,7,5,6,0,8,2] [] [] t216873 = true := by
  dsimp only [t216873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224467_ok]
  decide +kernel
def t216872 : CertTree := (.branch false t224464 [(2,t224465),(7,t224466)])
theorem t216872_ok : checkTreeNode 11 72 14 [3,1,0,9,7,5,6,0,8,2] [13] [] t216872 = true := by
  dsimp only [t216872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224464_ok,t224465_ok,t224466_ok]
  decide +kernel
def t216871 : CertTree := (.conflictDup 3 6 7 9)
theorem t216871_ok : checkTreeNode 11 72 14 [3,1,0,7,9,5,6,13,8,2] [12] [] t216871 = true := by
  decide +kernel
def t216870 : CertTree := (.conflictDup 2 4 4 7)
theorem t216870_ok : checkTreeNode 11 72 14 [3,1,13,7,9,5,6,0,8,2] [12] [] t216870 = true := by
  decide +kernel
def t216869 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216869_ok : checkTreeNode 11 72 14 [3,1,0,7,9,5,6,0,8,2] [13,12] [] t216869 = true := by
  decide +kernel
def t201312 : CertTree := (.conflictDup 2 4 6 8)
theorem t201312_ok : checkTreeNode 11 72 13 [3,1,10,8,0,5,12,6,7,2] [] [] t201312 = true := by
  decide +kernel
def t201311 : CertTree := (.advance 7 9 t216885)
theorem t201311_ok : checkTreeNode 11 72 13 [3,1,10,8,12,5,0,6,7,2] [] [] t201311 = true := by
  dsimp only [t201311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216885_ok]
  decide +kernel
def t201310 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t201310_ok : checkTreeNode 11 72 13 [3,1,10,8,0,5,0,6,7,2] [12] [] t201310 = true := by
  decide +kernel
def t201309 : CertTree := (.conflictDup 5 7 8 10)
theorem t201309_ok : checkTreeNode 11 72 13 [3,1,7,10,0,5,9,6,12,2] [] [] t201309 = true := by
  decide +kernel
def t201308 : CertTree := (.conflictDup 2 4 4 6)
theorem t201308_ok : checkTreeNode 11 72 13 [3,1,7,10,12,5,9,6,0,2] [] [] t201308 = true := by
  decide +kernel
def t201307 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t201307_ok : checkTreeNode 11 72 13 [3,1,7,10,0,5,9,6,0,2] [12] [] t201307 = true := by
  decide +kernel
def t201306 : CertTree := (.branch false t216882 [(3,t216883),(6,t216884)])
theorem t201306_ok : checkTreeNode 11 72 13 [3,1,7,0,9,5,0,6,10,2] [] [] t201306 = true := by
  dsimp only [t201306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216882_ok,t216883_ok,t216884_ok]
  decide +kernel
def t201305 : CertTree := (.conflictDup 4 6 8 10)
theorem t201305_ok : checkTreeNode 11 72 13 [3,1,7,0,9,5,10,6,12,2] [] [] t201305 = true := by
  decide +kernel
def t201304 : CertTree := (.conflictDup 3 5 5 8)
theorem t201304_ok : checkTreeNode 11 72 13 [3,1,7,12,9,5,10,6,0,2] [] [] t201304 = true := by
  decide +kernel
def t201303 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t201303_ok : checkTreeNode 11 72 13 [3,1,7,0,9,5,10,6,0,2] [12] [] t201303 = true := by
  decide +kernel
def t201302 : CertTree := (.conflictDup 4 6 8 10)
theorem t201302_ok : checkTreeNode 11 72 13 [3,1,7,10,9,5,0,6,12,2] [] [] t201302 = true := by
  decide +kernel
def t201301 : CertTree := (.conflictDup 1 4 6 8)
theorem t201301_ok : checkTreeNode 11 72 13 [3,1,7,10,9,5,12,6,0,2] [] [] t201301 = true := by
  decide +kernel
def t201300 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t201300_ok : checkTreeNode 11 72 13 [3,1,7,10,9,5,0,6,0,2] [12] [] t201300 = true := by
  decide +kernel
def t201299 : CertTree := (.conflictDup 0 4 7 10)
theorem t201299_ok : checkTreeNode 11 72 13 [3,1,7,9,10,5,0,6,12,2] [] [] t201299 = true := by
  decide +kernel
def t201298 : CertTree := (.conflictDup 1 4 5 7)
theorem t201298_ok : checkTreeNode 11 72 13 [3,1,7,9,10,5,12,6,0,2] [] [] t201298 = true := by
  decide +kernel
def t201297 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t201297_ok : checkTreeNode 11 72 13 [3,1,7,9,10,5,0,6,0,2] [12] [] t201297 = true := by
  decide +kernel
def t201296 : CertTree := (.conflictDup 4 6 7 10)
theorem t201296_ok : checkTreeNode 11 72 13 [3,1,0,10,12,5,6,8,7,2] [] [] t201296 = true := by
  decide +kernel
def t201295 : CertTree := (.conflictDup 1 4 6 10)
theorem t201295_ok : checkTreeNode 11 72 13 [3,1,12,10,0,5,6,8,7,2] [] [] t201295 = true := by
  decide +kernel
def t201294 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201294_ok : checkTreeNode 11 72 13 [3,1,0,10,0,5,6,8,7,2] [12] [] t201294 = true := by
  decide +kernel
def t201293 : CertTree := (.conflictDup 4 7 7 9)
theorem t201293_ok : checkTreeNode 11 72 13 [3,1,0,10,8,5,6,12,7,2] [] [] t201293 = true := by
  decide +kernel
def t201292 : CertTree := (.conflictDup 1 3 4 6)
theorem t201292_ok : checkTreeNode 11 72 13 [3,1,12,10,8,5,6,0,7,2] [] [] t201292 = true := by
  decide +kernel
def t201291 : CertTree := (.advance 4 6 t216881)
theorem t201291_ok : checkTreeNode 11 72 13 [3,1,0,10,8,5,6,0,7,2] [12] [] t201291 = true := by
  dsimp only [t201291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216881_ok]
  decide +kernel
def t201290 : CertTree := (.conflictDup 4 6 7 9)
theorem t201290_ok : checkTreeNode 11 72 13 [3,1,0,8,12,5,6,10,7,2] [] [] t201290 = true := by
  decide +kernel
def t201289 : CertTree := (.conflictDup 0 3 6 8)
theorem t201289_ok : checkTreeNode 11 72 13 [3,1,12,8,0,5,6,10,7,2] [] [] t201289 = true := by
  decide +kernel
def t201288 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t201288_ok : checkTreeNode 11 72 13 [3,1,0,8,0,5,6,10,7,2] [12] [] t201288 = true := by
  decide +kernel
def t201287 : CertTree := (.conflictDup 4 7 7 10)
theorem t201287_ok : checkTreeNode 11 72 13 [3,1,0,8,10,5,6,12,7,2] [] [] t201287 = true := by
  decide +kernel
def t201286 : CertTree := (.conflictDup 1 4 4 7)
theorem t201286_ok : checkTreeNode 11 72 13 [3,1,12,8,10,5,6,0,7,2] [] [] t201286 = true := by
  decide +kernel
def t201285 : CertTree := (.branch false t216878 [(2,t216879),(7,t216880)])
theorem t201285_ok : checkTreeNode 11 72 13 [3,1,0,8,10,5,6,0,7,2] [12] [] t201285 = true := by
  dsimp only [t201285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216878_ok,t216879_ok,t216880_ok]
  decide +kernel
def t201284 : CertTree := (.conflictDup 4 6 7 10)
theorem t201284_ok : checkTreeNode 11 72 13 [3,1,0,9,12,5,6,7,8,2] [] [] t201284 = true := by
  decide +kernel
def t201283 : CertTree := (.conflictDup 2 4 6 9)
theorem t201283_ok : checkTreeNode 11 72 13 [3,1,12,9,0,5,6,7,8,2] [] [] t201283 = true := by
  decide +kernel
def t201282 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201282_ok : checkTreeNode 11 72 13 [3,1,0,9,0,5,6,7,8,2] [12] [] t201282 = true := by
  decide +kernel
def t201281 : CertTree := (.branch false t216875 [(2,t216876),(3,t216877)])
theorem t201281_ok : checkTreeNode 11 72 13 [3,1,0,0,7,5,6,9,8,2] [] [] t201281 = true := by
  dsimp only [t201281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216875_ok,t216876_ok,t216877_ok]
  decide +kernel
def t201280 : CertTree := (.branch false t216872 [(2,t216873),(7,t216874)])
theorem t201280_ok : checkTreeNode 11 72 13 [3,1,0,9,7,5,6,0,8,2] [] [] t201280 = true := by
  dsimp only [t201280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216872_ok,t216873_ok,t216874_ok]
  decide +kernel
def t201279 : CertTree := (.conflictDup 3 5 7 10)
theorem t201279_ok : checkTreeNode 11 72 13 [3,1,0,7,12,5,6,9,8,2] [] [] t201279 = true := by
  decide +kernel
def t201278 : CertTree := (.conflictDup 2 4 7 10)
theorem t201278_ok : checkTreeNode 11 72 13 [3,1,12,7,0,5,6,9,8,2] [] [] t201278 = true := by
  decide +kernel
def t201277 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t201277_ok : checkTreeNode 11 72 13 [3,1,0,7,0,5,6,9,8,2] [12] [] t201277 = true := by
  decide +kernel
def t201276 : CertTree := (.conflictDup 4 7 7 9)
theorem t201276_ok : checkTreeNode 11 72 13 [3,1,0,7,9,5,6,12,8,2] [] [] t201276 = true := by
  decide +kernel
def t201275 : CertTree := (.conflictDup 1 4 4 7)
theorem t201275_ok : checkTreeNode 11 72 13 [3,1,12,7,9,5,6,0,8,2] [] [] t201275 = true := by
  decide +kernel
def t201274 : CertTree := (.branch false t216869 [(2,t216870),(7,t216871)])
theorem t201274_ok : checkTreeNode 11 72 13 [3,1,0,7,9,5,6,0,8,2] [12] [] t201274 = true := by
  dsimp only [t201274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216869_ok,t216870_ok,t216871_ok]
  decide +kernel
def t201273 : CertTree := (.conflictDup 6 8 8 10)
theorem t201273_ok : checkTreeNode 11 72 13 [3,1,9,7,0,5,6,8,12,2] [] [] t201273 = true := by
  decide +kernel
def t201272 : CertTree := (.conflictDup 3 5 5 8)
theorem t201272_ok : checkTreeNode 11 72 13 [3,1,9,7,12,5,6,8,0,2] [] [] t201272 = true := by
  decide +kernel
def t201271 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t201271_ok : checkTreeNode 11 72 13 [3,1,9,7,0,5,6,8,0,2] [12] [] t201271 = true := by
  decide +kernel
def t174731 : CertTree := (.branch false t201310 [(4,t201311),(6,t201312)])
theorem t174731_ok : checkTreeNode 11 72 12 [3,1,10,8,0,5,0,6,7,2] [] [] t174731 = true := by
  dsimp only [t174731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201310_ok,t201311_ok,t201312_ok]
  decide +kernel
def t174730 : CertTree := (.conflictDup 4 6 7 10)
theorem t174730_ok : checkTreeNode 11 72 12 [3,1,0,9,11,5,7,6,8,2] [] [] t174730 = true := by
  decide +kernel
def t174729 : CertTree := (.conflictDup 1 4 6 9)
theorem t174729_ok : checkTreeNode 11 72 12 [3,1,11,9,0,5,7,6,8,2] [] [] t174729 = true := by
  decide +kernel
def t174728 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t174728_ok : checkTreeNode 11 72 12 [3,1,0,9,0,5,7,6,8,2] [11] [] t174728 = true := by
  decide +kernel
def t174727 : CertTree := (.branch false t201307 [(4,t201308),(8,t201309)])
theorem t174727_ok : checkTreeNode 11 72 12 [3,1,7,10,0,5,9,6,0,2] [] [] t174727 = true := by
  dsimp only [t174727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201307_ok,t201308_ok,t201309_ok]
  decide +kernel
def t174726 : CertTree := (.advance 8 10 t201306)
theorem t174726_ok : checkTreeNode 11 72 12 [3,1,7,0,9,5,0,6,10,2] [] [] t174726 = true := by
  dsimp only [t174726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201306_ok]
  decide +kernel
def t174725 : CertTree := (.branch false t201303 [(3,t201304),(8,t201305)])
theorem t174725_ok : checkTreeNode 11 72 12 [3,1,7,0,9,5,10,6,0,2] [] [] t174725 = true := by
  dsimp only [t174725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201303_ok,t201304_ok,t201305_ok]
  decide +kernel
def t174724 : CertTree := (.branch false t201300 [(6,t201301),(8,t201302)])
theorem t174724_ok : checkTreeNode 11 72 12 [3,1,7,10,9,5,0,6,0,2] [] [] t174724 = true := by
  dsimp only [t174724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201300_ok,t201301_ok,t201302_ok]
  decide +kernel
def t174723 : CertTree := (.branch false t201297 [(6,t201298),(8,t201299)])
theorem t174723_ok : checkTreeNode 11 72 12 [3,1,7,9,10,5,0,6,0,2] [] [] t174723 = true := by
  dsimp only [t174723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201297_ok,t201298_ok,t201299_ok]
  decide +kernel
def t174722 : CertTree := (.branch false t201294 [(2,t201295),(4,t201296)])
theorem t174722_ok : checkTreeNode 11 72 12 [3,1,0,10,0,5,6,8,7,2] [] [] t174722 = true := by
  dsimp only [t174722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201294_ok,t201295_ok,t201296_ok]
  decide +kernel
def t174721 : CertTree := (.branch false t201291 [(2,t201292),(7,t201293)])
theorem t174721_ok : checkTreeNode 11 72 12 [3,1,0,10,8,5,6,0,7,2] [] [] t174721 = true := by
  dsimp only [t174721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201291_ok,t201292_ok,t201293_ok]
  decide +kernel
def t174720 : CertTree := (.branch false t201288 [(2,t201289),(4,t201290)])
theorem t174720_ok : checkTreeNode 11 72 12 [3,1,0,8,0,5,6,10,7,2] [] [] t174720 = true := by
  dsimp only [t174720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201288_ok,t201289_ok,t201290_ok]
  decide +kernel
def t174719 : CertTree := (.branch false t201285 [(2,t201286),(7,t201287)])
theorem t174719_ok : checkTreeNode 11 72 12 [3,1,0,8,10,5,6,0,7,2] [] [] t174719 = true := by
  dsimp only [t174719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201285_ok,t201286_ok,t201287_ok]
  decide +kernel
def t174718 : CertTree := (.branch false t201282 [(2,t201283),(4,t201284)])
theorem t174718_ok : checkTreeNode 11 72 12 [3,1,0,9,0,5,6,7,8,2] [] [] t174718 = true := by
  dsimp only [t174718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201282_ok,t201283_ok,t201284_ok]
  decide +kernel
def t174717 : CertTree := (.advance 4 6 t201281)
theorem t174717_ok : checkTreeNode 11 72 12 [3,1,0,0,7,5,6,9,8,2] [] [] t174717 = true := by
  dsimp only [t174717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201281_ok]
  decide +kernel
def t174716 : CertTree := (.advance 4 6 t201280)
theorem t174716_ok : checkTreeNode 11 72 12 [3,1,0,9,7,5,6,0,8,2] [] [] t174716 = true := by
  dsimp only [t174716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201280_ok]
  decide +kernel
def t174715 : CertTree := (.branch false t201277 [(2,t201278),(4,t201279)])
theorem t174715_ok : checkTreeNode 11 72 12 [3,1,0,7,0,5,6,9,8,2] [] [] t174715 = true := by
  dsimp only [t174715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201277_ok,t201278_ok,t201279_ok]
  decide +kernel
def t174714 : CertTree := (.branch false t201274 [(2,t201275),(7,t201276)])
theorem t174714_ok : checkTreeNode 11 72 12 [3,1,0,7,9,5,6,0,8,2] [] [] t174714 = true := by
  dsimp only [t174714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201274_ok,t201275_ok,t201276_ok]
  decide +kernel
def t174713 : CertTree := (.branch false t201271 [(4,t201272),(8,t201273)])
theorem t174713_ok : checkTreeNode 11 72 12 [3,1,9,7,0,5,6,8,0,2] [] [] t174713 = true := by
  dsimp only [t174713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201271_ok,t201272_ok,t201273_ok]
  decide +kernel
def t140081 : CertTree := (.conflictDup 5 7 7 10)
theorem t140081_ok : checkTreeNode 11 72 11 [3,1,0,8,0,5,10,6,7,2] [] [] t140081 = true := by
  decide +kernel
def t140080 : CertTree := (.conflictDup 4 6 7 10)
theorem t140080_ok : checkTreeNode 11 72 11 [3,1,0,8,10,5,0,6,7,2] [] [] t140080 = true := by
  decide +kernel
def t140079 : CertTree := (.advance 1 3 t174731)
theorem t140079_ok : checkTreeNode 11 72 11 [3,1,10,8,0,5,0,6,7,2] [] [] t140079 = true := by
  dsimp only [t140079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174731_ok]
  decide +kernel
def t140078 : CertTree := (.dual 16 [(1,p 0x1524e61e314824418820c2),(2,p 0x1120e61a314824418818c2)] [])
theorem t140078_ok : checkTreeNode 11 72 11 [3,1,0,8,0,5,0,6,7,2] [10] [] t140078 = true := by
  decide +kernel
def t140077 : CertTree := (.branch false t174728 [(2,t174729),(4,t174730)])
theorem t140077_ok : checkTreeNode 11 72 11 [3,1,0,9,0,5,7,6,8,2] [] [] t140077 = true := by
  dsimp only [t140077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174728_ok,t174729_ok,t174730_ok]
  decide +kernel
def t140076 : CertTree := (.conflictDup 4 6 7 9)
theorem t140076_ok : checkTreeNode 11 72 11 [3,1,0,8,10,5,7,6,9,2] [] [] t140076 = true := by
  decide +kernel
def t140075 : CertTree := (.conflictDup 1 3 8 10)
theorem t140075_ok : checkTreeNode 11 72 11 [3,1,10,8,0,5,7,6,9,2] [] [] t140075 = true := by
  decide +kernel
def t140074 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t140074_ok : checkTreeNode 11 72 11 [3,1,0,8,0,5,7,6,9,2] [10] [] t140074 = true := by
  decide +kernel
def t140073 : CertTree := (.conflictDup 5 7 8 10)
theorem t140073_ok : checkTreeNode 11 72 11 [3,1,0,8,9,5,7,6,10,2] [] [] t140073 = true := by
  decide +kernel
def t140072 : CertTree := (.conflictDup 2 4 5 8)
theorem t140072_ok : checkTreeNode 11 72 11 [3,1,10,8,9,5,7,6,0,2] [] [] t140072 = true := by
  decide +kernel
def t140071 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140071_ok : checkTreeNode 11 72 11 [3,1,0,8,9,5,7,6,0,2] [10] [] t140071 = true := by
  decide +kernel
def t140070 : CertTree := (.conflictDup 3 5 7 10)
theorem t140070_ok : checkTreeNode 11 72 11 [3,1,0,10,7,5,8,6,9,2] [] [] t140070 = true := by
  decide +kernel
def t140069 : CertTree := (.conflictDup 1 3 8 10)
theorem t140069_ok : checkTreeNode 11 72 11 [3,1,10,0,7,5,8,6,9,2] [] [] t140069 = true := by
  decide +kernel
def t140068 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t140068_ok : checkTreeNode 11 72 11 [3,1,0,0,7,5,8,6,9,2] [10] [] t140068 = true := by
  decide +kernel
def t140067 : CertTree := (.conflictDup 4 6 8 10)
theorem t140067_ok : checkTreeNode 11 72 11 [3,1,0,9,7,5,8,6,10,2] [] [] t140067 = true := by
  decide +kernel
def t140066 : CertTree := (.conflictDup 0 3 6 8)
theorem t140066_ok : checkTreeNode 11 72 11 [3,1,10,9,7,5,8,6,0,2] [] [] t140066 = true := by
  decide +kernel
def t140065 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140065_ok : checkTreeNode 11 72 11 [3,1,0,9,7,5,8,6,0,2] [10] [] t140065 = true := by
  decide +kernel
def t140064 : CertTree := (.conflictDup 3 5 7 10)
theorem t140064_ok : checkTreeNode 11 72 11 [3,1,0,7,10,5,8,6,9,2] [] [] t140064 = true := by
  decide +kernel
def t140063 : CertTree := (.conflictDup 1 3 8 10)
theorem t140063_ok : checkTreeNode 11 72 11 [3,1,10,7,0,5,8,6,9,2] [] [] t140063 = true := by
  decide +kernel
def t140062 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t140062_ok : checkTreeNode 11 72 11 [3,1,0,7,0,5,8,6,9,2] [10] [] t140062 = true := by
  decide +kernel
def t140061 : CertTree := (.conflictDup 0 3 8 10)
theorem t140061_ok : checkTreeNode 11 72 11 [3,1,8,7,0,5,0,6,10,2] [] [] t140061 = true := by
  decide +kernel
def t140060 : CertTree := (.conflictDup 1 4 6 8)
theorem t140060_ok : checkTreeNode 11 72 11 [3,1,8,7,0,5,10,6,0,2] [] [] t140060 = true := by
  decide +kernel
def t140059 : CertTree := (.conflictDup 2 4 4 6)
theorem t140059_ok : checkTreeNode 11 72 11 [3,1,8,7,10,5,0,6,0,2] [] [] t140059 = true := by
  decide +kernel
def t140058 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t140058_ok : checkTreeNode 11 72 11 [3,1,8,7,0,5,0,6,0,2] [10] [] t140058 = true := by
  decide +kernel
def t140057 : CertTree := (.dual 10000 [(3333,p 0x6922106),(3334,p 0x162108)] [])
theorem t140057_ok : checkTreeNode 11 72 11 [3,1,7,0,0,5,9,6,10,2] [] [] t140057 = true := by
  decide +kernel
def t140056 : CertTree := (.conflictDup 4 6 6 8)
theorem t140056_ok : checkTreeNode 11 72 11 [3,1,7,0,10,5,9,6,0,2] [] [] t140056 = true := by
  decide +kernel
def t140055 : CertTree := (.advance 0 3 t174727)
theorem t140055_ok : checkTreeNode 11 72 11 [3,1,7,10,0,5,9,6,0,2] [] [] t140055 = true := by
  dsimp only [t140055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174727_ok]
  decide +kernel
def t140054 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t140054_ok : checkTreeNode 11 72 11 [3,1,7,0,0,5,9,6,0,2] [10] [] t140054 = true := by
  decide +kernel
def t140053 : CertTree := (.advance 0 3 t174726)
theorem t140053_ok : checkTreeNode 11 72 11 [3,1,7,0,9,5,0,6,10,2] [] [] t140053 = true := by
  dsimp only [t140053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174726_ok]
  decide +kernel
def t140052 : CertTree := (.advance 0 3 t174725)
theorem t140052_ok : checkTreeNode 11 72 11 [3,1,7,0,9,5,10,6,0,2] [] [] t140052 = true := by
  dsimp only [t140052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174725_ok]
  decide +kernel
def t140051 : CertTree := (.advance 0 3 t174724)
theorem t140051_ok : checkTreeNode 11 72 11 [3,1,7,10,9,5,0,6,0,2] [] [] t140051 = true := by
  dsimp only [t140051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174724_ok]
  decide +kernel
def t140050 : CertTree := (.dual 9999 [(833,p 0x54a4a0a90730839468c41852082902),(1667,p 0x14948739c2108),(1667,p 0x94a439ce)] [])
theorem t140050_ok : checkTreeNode 11 72 11 [3,1,7,0,9,5,0,6,0,2] [10] [] t140050 = true := by
  decide +kernel
def t140049 : CertTree := (.conflictDup 2 4 7 9)
theorem t140049_ok : checkTreeNode 11 72 11 [3,1,7,9,0,5,0,6,10,2] [] [] t140049 = true := by
  decide +kernel
def t140048 : CertTree := (.conflictDup 2 4 6 8)
theorem t140048_ok : checkTreeNode 11 72 11 [3,1,7,9,0,5,10,6,0,2] [] [] t140048 = true := by
  decide +kernel
def t140047 : CertTree := (.advance 0 3 t174723)
theorem t140047_ok : checkTreeNode 11 72 11 [3,1,7,9,10,5,0,6,0,2] [] [] t140047 = true := by
  dsimp only [t140047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174723_ok]
  decide +kernel
def t140046 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t140046_ok : checkTreeNode 11 72 11 [3,1,7,9,0,5,0,6,0,2] [10] [] t140046 = true := by
  decide +kernel
def t140045 : CertTree := (.conflictDup 4 6 7 9)
theorem t140045_ok : checkTreeNode 11 72 11 [3,1,0,0,10,5,6,8,7,2] [] [] t140045 = true := by
  decide +kernel
def t140044 : CertTree := (.advance 5 7 t174722)
theorem t140044_ok : checkTreeNode 11 72 11 [3,1,0,10,0,5,6,8,7,2] [] [] t140044 = true := by
  dsimp only [t140044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174722_ok]
  decide +kernel
def t140043 : CertTree := (.conflictDup 0 3 6 8)
theorem t140043_ok : checkTreeNode 11 72 11 [3,1,10,0,0,5,6,8,7,2] [] [] t140043 = true := by
  decide +kernel
def t140042 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t140042_ok : checkTreeNode 11 72 11 [3,1,0,0,0,5,6,8,7,2] [10] [] t140042 = true := by
  decide +kernel
def t140041 : CertTree := (.conflictDup 4 7 7 10)
theorem t140041_ok : checkTreeNode 11 72 11 [3,1,0,0,8,5,6,10,7,2] [] [] t140041 = true := by
  decide +kernel
def t140040 : CertTree := (.advance 5 7 t174721)
theorem t140040_ok : checkTreeNode 11 72 11 [3,1,0,10,8,5,6,0,7,2] [] [] t140040 = true := by
  dsimp only [t140040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174721_ok]
  decide +kernel
def t140039 : CertTree := (.conflictDup 1 3 5 7)
theorem t140039_ok : checkTreeNode 11 72 11 [3,1,10,0,8,5,6,0,7,2] [] [] t140039 = true := by
  decide +kernel
def t140038 : CertTree := (.dual 9 [(2,p 0xa90838b1c318818c2),(1,p 0x10840b1c318818c2)] [])
theorem t140038_ok : checkTreeNode 11 72 11 [3,1,0,0,8,5,6,0,7,2] [10] [] t140038 = true := by
  decide +kernel
def t140037 : CertTree := (.advance 5 7 t174720)
theorem t140037_ok : checkTreeNode 11 72 11 [3,1,0,8,0,5,6,10,7,2] [] [] t140037 = true := by
  dsimp only [t140037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174720_ok]
  decide +kernel
def t140036 : CertTree := (.advance 5 7 t174719)
theorem t140036_ok : checkTreeNode 11 72 11 [3,1,0,8,10,5,6,0,7,2] [] [] t140036 = true := by
  dsimp only [t140036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174719_ok]
  decide +kernel
def t140035 : CertTree := (.conflictDup 1 3 5 7)
theorem t140035_ok : checkTreeNode 11 72 11 [3,1,10,8,0,5,6,0,7,2] [] [] t140035 = true := by
  decide +kernel
def t140034 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e314824418820c2),(714,p 0x14a50e18c4),(2143,p 0x294a)] [])
theorem t140034_ok : checkTreeNode 11 72 11 [3,1,0,8,0,5,6,0,7,2] [10] [] t140034 = true := by
  decide +kernel
def t140033 : CertTree := (.advance 5 7 t174718)
theorem t140033_ok : checkTreeNode 11 72 11 [3,1,0,9,0,5,6,7,8,2] [] [] t140033 = true := by
  dsimp only [t140033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174718_ok]
  decide +kernel
def t140032 : CertTree := (.conflictDup 3 5 7 9)
theorem t140032_ok : checkTreeNode 11 72 11 [3,1,0,8,9,5,6,7,10,2] [] [] t140032 = true := by
  decide +kernel
def t140031 : CertTree := (.conflictDup 2 4 5 8)
theorem t140031_ok : checkTreeNode 11 72 11 [3,1,10,8,9,5,6,7,0,2] [] [] t140031 = true := by
  decide +kernel
def t140030 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140030_ok : checkTreeNode 11 72 11 [3,1,0,8,9,5,6,7,0,2] [10] [] t140030 = true := by
  decide +kernel
def t140029 : CertTree := (.conflictDup 0 3 8 10)
theorem t140029_ok : checkTreeNode 11 72 11 [3,1,8,0,0,5,6,7,10,2] [] [] t140029 = true := by
  decide +kernel
def t140028 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t140028_ok : checkTreeNode 11 72 11 [3,1,8,0,10,5,6,7,0,2] [] [] t140028 = true := by
  decide +kernel
def t140027 : CertTree := (.conflictDup 2 4 5 8)
theorem t140027_ok : checkTreeNode 11 72 11 [3,1,8,10,0,5,6,7,0,2] [] [] t140027 = true := by
  decide +kernel
def t140026 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t140026_ok : checkTreeNode 11 72 11 [3,1,8,0,0,5,6,7,0,2] [10] [] t140026 = true := by
  decide +kernel
def t140025 : CertTree := (.advance 5 7 t174717)
theorem t140025_ok : checkTreeNode 11 72 11 [3,1,0,0,7,5,6,9,8,2] [] [] t140025 = true := by
  dsimp only [t140025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174717_ok]
  decide +kernel
def t140024 : CertTree := (.advance 5 7 t174716)
theorem t140024_ok : checkTreeNode 11 72 11 [3,1,0,9,7,5,6,0,8,2] [] [] t140024 = true := by
  dsimp only [t140024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174716_ok]
  decide +kernel
def t140023 : CertTree := (.conflictDup 4 6 8 10)
theorem t140023_ok : checkTreeNode 11 72 11 [3,1,0,9,7,5,6,8,10,2] [] [] t140023 = true := by
  decide +kernel
def t140022 : CertTree := (.conflictDup 0 3 6 8)
theorem t140022_ok : checkTreeNode 11 72 11 [3,1,10,9,7,5,6,8,0,2] [] [] t140022 = true := by
  decide +kernel
def t140021 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140021_ok : checkTreeNode 11 72 11 [3,1,0,9,7,5,6,8,0,2] [10] [] t140021 = true := by
  decide +kernel
def t140020 : CertTree := (.advance 5 7 t174715)
theorem t140020_ok : checkTreeNode 11 72 11 [3,1,0,7,0,5,6,9,8,2] [] [] t140020 = true := by
  dsimp only [t140020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174715_ok]
  decide +kernel
def t140019 : CertTree := (.advance 5 7 t174714)
theorem t140019_ok : checkTreeNode 11 72 11 [3,1,0,7,9,5,6,0,8,2] [] [] t140019 = true := by
  dsimp only [t140019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174714_ok]
  decide +kernel
def t140018 : CertTree := (.advance 5 7 t174713)
theorem t140018_ok : checkTreeNode 11 72 11 [3,1,9,7,0,5,6,8,0,2] [] [] t140018 = true := by
  dsimp only [t140018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174713_ok]
  decide +kernel
def t100946 : CertTree := (.branch false t140078 [(2,t140079),(4,t140080),(6,t140081)])
theorem t100946_ok : checkTreeNode 11 72 10 [3,1,0,8,0,5,0,6,7,2] [] [] t100946 = true := by
  dsimp only [t100946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140078_ok,t140079_ok,t140080_ok,t140081_ok]
  decide +kernel
def t100945 : CertTree := (.conflictDup 4 6 7 9)
theorem t100945_ok : checkTreeNode 11 72 10 [3,1,0,0,9,5,7,6,8,2] [] [] t100945 = true := by
  decide +kernel
def t100944 : CertTree := (.advance 8 10 t140077)
theorem t100944_ok : checkTreeNode 11 72 10 [3,1,0,9,0,5,7,6,8,2] [] [] t100944 = true := by
  dsimp only [t100944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140077_ok]
  decide +kernel
def t100943 : CertTree := (.conflictDup 1 3 8 10)
theorem t100943_ok : checkTreeNode 11 72 10 [3,1,9,0,0,5,7,6,8,2] [] [] t100943 = true := by
  decide +kernel
def t100942 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t100942_ok : checkTreeNode 11 72 10 [3,1,0,0,0,5,7,6,8,2] [9] [] t100942 = true := by
  decide +kernel
def t100941 : CertTree := (.branch false t140074 [(2,t140075),(4,t140076)])
theorem t100941_ok : checkTreeNode 11 72 10 [3,1,0,8,0,5,7,6,9,2] [] [] t100941 = true := by
  dsimp only [t100941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140074_ok,t140075_ok,t140076_ok]
  decide +kernel
def t100940 : CertTree := (.branch false t140071 [(2,t140072),(8,t140073)])
theorem t100940_ok : checkTreeNode 11 72 10 [3,1,0,8,9,5,7,6,0,2] [] [] t100940 = true := by
  dsimp only [t100940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140071_ok,t140072_ok,t140073_ok]
  decide +kernel
def t100939 : CertTree := (.conflictDup 0 3 6 8)
theorem t100939_ok : checkTreeNode 11 72 10 [3,1,9,8,0,5,7,6,0,2] [] [] t100939 = true := by
  decide +kernel
def t100938 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t100938_ok : checkTreeNode 11 72 10 [3,1,0,8,0,5,7,6,0,2] [9] [] t100938 = true := by
  decide +kernel
def t100937 : CertTree := (.conflictDup 5 7 7 9)
theorem t100937_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,9,6,8,2] [] [] t100937 = true := by
  decide +kernel
def t100936 : CertTree := (.conflictDup 3 5 7 10)
theorem t100936_ok : checkTreeNode 11 72 10 [3,1,0,9,7,5,0,6,8,2] [] [] t100936 = true := by
  decide +kernel
def t100935 : CertTree := (.conflictDup 1 3 8 10)
theorem t100935_ok : checkTreeNode 11 72 10 [3,1,9,0,7,5,0,6,8,2] [] [] t100935 = true := by
  decide +kernel
def t100934 : CertTree := (.dual 2 [(1,p 0x3c739848e18c4),(1,p 0x2108)] [])
theorem t100934_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,0,6,8,2] [9] [] t100934 = true := by
  decide +kernel
def t100933 : CertTree := (.branch false t140068 [(2,t140069),(3,t140070)])
theorem t100933_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,8,6,9,2] [] [] t100933 = true := by
  dsimp only [t100933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140068_ok,t140069_ok,t140070_ok]
  decide +kernel
def t100932 : CertTree := (.branch false t140065 [(2,t140066),(8,t140067)])
theorem t100932_ok : checkTreeNode 11 72 10 [3,1,0,9,7,5,8,6,0,2] [] [] t100932 = true := by
  dsimp only [t100932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140065_ok,t140066_ok,t140067_ok]
  decide +kernel
def t100931 : CertTree := (.conflictDup 0 3 5 7)
theorem t100931_ok : checkTreeNode 11 72 10 [3,1,9,0,7,5,8,6,0,2] [] [] t100931 = true := by
  decide +kernel
def t100930 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t100930_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,8,6,0,2] [9] [] t100930 = true := by
  decide +kernel
def t100929 : CertTree := (.conflictDup 3 5 7 9)
theorem t100929_ok : checkTreeNode 11 72 10 [3,1,0,8,7,5,0,6,9,2] [] [] t100929 = true := by
  decide +kernel
def t100928 : CertTree := (.conflictDup 3 5 6 8)
theorem t100928_ok : checkTreeNode 11 72 10 [3,1,0,8,7,5,9,6,0,2] [] [] t100928 = true := by
  decide +kernel
def t100927 : CertTree := (.dual 10000 [(1364,p 0x2a525044839839ca),(454,p 0x1529282241cc),(682,p 0x1529281e39cc)] [])
theorem t100927_ok : checkTreeNode 11 72 10 [3,1,9,8,7,5,0,6,0,2] [] [] t100927 = true := by
  decide +kernel
def t100926 : CertTree := (.dual 5001 [(278,p 0x54a4a0a90730839439c82c518828c2),(833,p 0x1529282239cc1c318818c2)] [])
theorem t100926_ok : checkTreeNode 11 72 10 [3,1,0,8,7,5,0,6,0,2] [9] [] t100926 = true := by
  decide +kernel
def t100925 : CertTree := (.conflictDup 5 7 7 9)
theorem t100925_ok : checkTreeNode 11 72 10 [3,1,0,7,0,5,9,6,8,2] [] [] t100925 = true := by
  decide +kernel
def t100924 : CertTree := (.conflictDup 3 5 7 10)
theorem t100924_ok : checkTreeNode 11 72 10 [3,1,0,7,9,5,0,6,8,2] [] [] t100924 = true := by
  decide +kernel
def t100923 : CertTree := (.conflictDup 1 3 8 10)
theorem t100923_ok : checkTreeNode 11 72 10 [3,1,9,7,0,5,0,6,8,2] [] [] t100923 = true := by
  decide +kernel
def t100922 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t100922_ok : checkTreeNode 11 72 10 [3,1,0,7,0,5,0,6,8,2] [9] [] t100922 = true := by
  decide +kernel
def t100921 : CertTree := (.branch false t140062 [(2,t140063),(4,t140064)])
theorem t100921_ok : checkTreeNode 11 72 10 [3,1,0,7,0,5,8,6,9,2] [] [] t100921 = true := by
  dsimp only [t100921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140062_ok,t140063_ok,t140064_ok]
  decide +kernel
def t100920 : CertTree := (.conflictDup 4 6 6 8)
theorem t100920_ok : checkTreeNode 11 72 10 [3,1,0,7,9,5,8,6,0,2] [] [] t100920 = true := by
  decide +kernel
def t100919 : CertTree := (.conflictDup 0 3 5 7)
theorem t100919_ok : checkTreeNode 11 72 10 [3,1,9,7,0,5,8,6,0,2] [] [] t100919 = true := by
  decide +kernel
def t100918 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t100918_ok : checkTreeNode 11 72 10 [3,1,0,7,0,5,8,6,0,2] [9] [] t100918 = true := by
  decide +kernel
def t100917 : CertTree := (.conflictDup 3 5 7 9)
theorem t100917_ok : checkTreeNode 11 72 10 [3,1,0,7,8,5,0,6,9,2] [] [] t100917 = true := by
  decide +kernel
def t100916 : CertTree := (.conflictDup 3 5 6 8)
theorem t100916_ok : checkTreeNode 11 72 10 [3,1,0,7,8,5,9,6,0,2] [] [] t100916 = true := by
  decide +kernel
def t100915 : CertTree := (.conflictDup 0 3 4 6)
theorem t100915_ok : checkTreeNode 11 72 10 [3,1,9,7,8,5,0,6,0,2] [] [] t100915 = true := by
  decide +kernel
def t100914 : CertTree := (.dual 6 [(1,p 0x2a52504c839839ca24418820c2)] [])
theorem t100914_ok : checkTreeNode 11 72 10 [3,1,0,7,8,5,0,6,0,2] [9] [] t100914 = true := by
  decide +kernel
def t100913 : CertTree := (.branch false t140058 [(4,t140059),(6,t140060),(8,t140061)])
theorem t100913_ok : checkTreeNode 11 72 10 [3,1,8,7,0,5,0,6,0,2] [] [] t100913 = true := by
  dsimp only [t100913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140058_ok,t140059_ok,t140060_ok,t140061_ok]
  decide +kernel
def t100912 : CertTree := (.conflictDup 0 3 8 10)
theorem t100912_ok : checkTreeNode 11 72 10 [3,1,7,0,0,5,0,6,9,2] [] [] t100912 = true := by
  decide +kernel
def t100911 : CertTree := (.branch false t140054 [(3,t140055),(4,t140056),(8,t140057)])
theorem t100911_ok : checkTreeNode 11 72 10 [3,1,7,0,0,5,9,6,0,2] [] [] t100911 = true := by
  dsimp only [t100911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140054_ok,t140055_ok,t140056_ok,t140057_ok]
  decide +kernel
def t100910 : CertTree := (.branch false t140050 [(3,t140051),(6,t140052),(8,t140053)])
theorem t100910_ok : checkTreeNode 11 72 10 [3,1,7,0,9,5,0,6,0,2] [] [] t100910 = true := by
  dsimp only [t100910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140050_ok,t140051_ok,t140052_ok,t140053_ok]
  decide +kernel
def t100909 : CertTree := (.branch false t140046 [(4,t140047),(6,t140048),(8,t140049)])
theorem t100909_ok : checkTreeNode 11 72 10 [3,1,7,9,0,5,0,6,0,2] [] [] t100909 = true := by
  dsimp only [t100909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140046_ok,t140047_ok,t140048_ok,t140049_ok]
  decide +kernel
def t100908 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t100908_ok : checkTreeNode 11 72 10 [3,1,7,0,0,5,0,6,0,2] [9] [] t100908 = true := by
  decide +kernel
def t100907 : CertTree := (.branch false t140042 [(2,t140043),(3,t140044),(4,t140045)])
theorem t100907_ok : checkTreeNode 11 72 10 [3,1,0,0,0,5,6,8,7,2] [] [] t100907 = true := by
  dsimp only [t100907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140042_ok,t140043_ok,t140044_ok,t140045_ok]
  decide +kernel
def t100906 : CertTree := (.branch false t140038 [(2,t140039),(3,t140040),(7,t140041)])
theorem t100906_ok : checkTreeNode 11 72 10 [3,1,0,0,8,5,6,0,7,2] [] [] t100906 = true := by
  dsimp only [t100906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140038_ok,t140039_ok,t140040_ok,t140041_ok]
  decide +kernel
def t100905 : CertTree := (.branch false t140034 [(2,t140035),(4,t140036),(7,t140037)])
theorem t100905_ok : checkTreeNode 11 72 10 [3,1,0,8,0,5,6,0,7,2] [] [] t100905 = true := by
  dsimp only [t100905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140034_ok,t140035_ok,t140036_ok,t140037_ok]
  decide +kernel
def t100904 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t100904_ok : checkTreeNode 11 72 10 [3,1,0,0,9,5,6,7,8,2] [] [] t100904 = true := by
  decide +kernel
def t100903 : CertTree := (.advance 8 10 t140033)
theorem t100903_ok : checkTreeNode 11 72 10 [3,1,0,9,0,5,6,7,8,2] [] [] t100903 = true := by
  dsimp only [t100903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140033_ok]
  decide +kernel
def t100902 : CertTree := (.conflictDup 1 3 8 10)
theorem t100902_ok : checkTreeNode 11 72 10 [3,1,9,0,0,5,6,7,8,2] [] [] t100902 = true := by
  decide +kernel
def t100901 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t100901_ok : checkTreeNode 11 72 10 [3,1,0,0,0,5,6,7,8,2] [9] [] t100901 = true := by
  decide +kernel
def t100900 : CertTree := (.conflictDup 5 7 8 10)
theorem t100900_ok : checkTreeNode 11 72 10 [3,1,0,8,0,5,6,7,9,2] [] [] t100900 = true := by
  decide +kernel
def t100899 : CertTree := (.branch false t140030 [(2,t140031),(8,t140032)])
theorem t100899_ok : checkTreeNode 11 72 10 [3,1,0,8,9,5,6,7,0,2] [] [] t100899 = true := by
  dsimp only [t100899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140030_ok,t140031_ok,t140032_ok]
  decide +kernel
def t100898 : CertTree := (.conflictDup 0 3 6 8)
theorem t100898_ok : checkTreeNode 11 72 10 [3,1,9,8,0,5,6,7,0,2] [] [] t100898 = true := by
  decide +kernel
def t100897 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t100897_ok : checkTreeNode 11 72 10 [3,1,0,8,0,5,6,7,0,2] [9] [] t100897 = true := by
  decide +kernel
def t100896 : CertTree := (.branch false t140026 [(3,t140027),(4,t140028),(8,t140029)])
theorem t100896_ok : checkTreeNode 11 72 10 [3,1,8,0,0,5,6,7,0,2] [] [] t100896 = true := by
  dsimp only [t100896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140026_ok,t140027_ok,t140028_ok,t140029_ok]
  decide +kernel
def t100895 : CertTree := (.advance 8 10 t140025)
theorem t100895_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,6,9,8,2] [] [] t100895 = true := by
  dsimp only [t100895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140025_ok]
  decide +kernel
def t100894 : CertTree := (.advance 8 10 t140024)
theorem t100894_ok : checkTreeNode 11 72 10 [3,1,0,9,7,5,6,0,8,2] [] [] t100894 = true := by
  dsimp only [t100894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140024_ok]
  decide +kernel
def t100893 : CertTree := (.conflictDup 1 3 8 10)
theorem t100893_ok : checkTreeNode 11 72 10 [3,1,9,0,7,5,6,0,8,2] [] [] t100893 = true := by
  decide +kernel
def t100892 : CertTree := (.dual 10001 [(667,p 0x15290710830d1c318818c2),(2666,p 0x890838b1c318818c2),(2667,p 0x2108)] [])
theorem t100892_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,6,0,8,2] [9] [] t100892 = true := by
  decide +kernel
def t100891 : CertTree := (.conflictDup 5 7 8 10)
theorem t100891_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,6,8,9,2] [] [] t100891 = true := by
  decide +kernel
def t100890 : CertTree := (.branch false t140021 [(2,t140022),(8,t140023)])
theorem t100890_ok : checkTreeNode 11 72 10 [3,1,0,9,7,5,6,8,0,2] [] [] t100890 = true := by
  dsimp only [t100890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140021_ok,t140022_ok,t140023_ok]
  decide +kernel
def t100889 : CertTree := (.dual 10000 [(3333,p 0xa4a42908),(3334,p 0x94a42108)] [])
theorem t100889_ok : checkTreeNode 11 72 10 [3,1,9,0,7,5,6,8,0,2] [] [] t100889 = true := by
  decide +kernel
def t100888 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t100888_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,6,8,0,2] [9] [] t100888 = true := by
  decide +kernel
def t100887 : CertTree := (.conflictDup 5 7 8 10)
theorem t100887_ok : checkTreeNode 11 72 10 [3,1,0,8,7,5,6,0,9,2] [] [] t100887 = true := by
  decide +kernel
def t100886 : CertTree := (.conflictDup 3 5 6 8)
theorem t100886_ok : checkTreeNode 11 72 10 [3,1,0,8,7,5,6,9,0,2] [] [] t100886 = true := by
  decide +kernel
def t100885 : CertTree := (.conflictDup 1 4 4 7)
theorem t100885_ok : checkTreeNode 11 72 10 [3,1,9,8,7,5,6,0,0,2] [] [] t100885 = true := by
  decide +kernel
def t100884 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t100884_ok : checkTreeNode 11 72 10 [3,1,0,8,7,5,6,0,0,2] [9] [] t100884 = true := by
  decide +kernel
def t100883 : CertTree := (.advance 8 10 t140020)
theorem t100883_ok : checkTreeNode 11 72 10 [3,1,0,7,0,5,6,9,8,2] [] [] t100883 = true := by
  dsimp only [t100883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140020_ok]
  decide +kernel
def t100882 : CertTree := (.advance 8 10 t140019)
theorem t100882_ok : checkTreeNode 11 72 10 [3,1,0,7,9,5,6,0,8,2] [] [] t100882 = true := by
  dsimp only [t100882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140019_ok]
  decide +kernel
def t100881 : CertTree := (.conflictDup 1 3 8 10)
theorem t100881_ok : checkTreeNode 11 72 10 [3,1,9,7,0,5,6,0,8,2] [] [] t100881 = true := by
  decide +kernel
def t100880 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t100880_ok : checkTreeNode 11 72 10 [3,1,0,7,0,5,6,0,8,2] [9] [] t100880 = true := by
  decide +kernel
def t100879 : CertTree := (.conflictDup 5 7 8 10)
theorem t100879_ok : checkTreeNode 11 72 10 [3,1,0,7,0,5,6,8,9,2] [] [] t100879 = true := by
  decide +kernel
def t100878 : CertTree := (.conflictDup 4 6 6 8)
theorem t100878_ok : checkTreeNode 11 72 10 [3,1,0,7,9,5,6,8,0,2] [] [] t100878 = true := by
  decide +kernel
def t100877 : CertTree := (.advance 1 3 t140018)
theorem t100877_ok : checkTreeNode 11 72 10 [3,1,9,7,0,5,6,8,0,2] [] [] t100877 = true := by
  dsimp only [t100877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140018_ok]
  decide +kernel
def t100876 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t100876_ok : checkTreeNode 11 72 10 [3,1,0,7,0,5,6,8,0,2] [9] [] t100876 = true := by
  decide +kernel
def t100875 : CertTree := (.conflictDup 5 7 8 10)
theorem t100875_ok : checkTreeNode 11 72 10 [3,1,0,7,8,5,6,0,9,2] [] [] t100875 = true := by
  decide +kernel
def t100874 : CertTree := (.conflictDup 3 5 6 8)
theorem t100874_ok : checkTreeNode 11 72 10 [3,1,0,7,8,5,6,9,0,2] [] [] t100874 = true := by
  decide +kernel
def t100873 : CertTree := (.conflictDup 0 3 4 6)
theorem t100873_ok : checkTreeNode 11 72 10 [3,1,9,7,8,5,6,0,0,2] [] [] t100873 = true := by
  decide +kernel
def t100872 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210)] [])
theorem t100872_ok : checkTreeNode 11 72 10 [3,1,0,7,8,5,6,0,0,2] [9] [] t100872 = true := by
  decide +kernel
def t62318 : CertTree := (.conflictDup 5 7 7 9)
theorem t62318_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,8,6,7,2] [] [] t62318 = true := by
  decide +kernel
def t62317 : CertTree := (.conflictDup 4 6 7 9)
theorem t62317_ok : checkTreeNode 11 72 9 [3,1,0,0,8,5,0,6,7,2] [] [] t62317 = true := by
  decide +kernel
def t62316 : CertTree := (.advance 8 10 t100946)
theorem t62316_ok : checkTreeNode 11 72 9 [3,1,0,8,0,5,0,6,7,2] [] [] t62316 = true := by
  dsimp only [t62316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100946_ok]
  decide +kernel
def t62315 : CertTree := (.conflictDup 1 3 8 10)
theorem t62315_ok : checkTreeNode 11 72 9 [3,1,8,0,0,5,0,6,7,2] [] [] t62315 = true := by
  decide +kernel
def t62314 : CertTree := (.dual 10000 [(455,p 0x2a49cc34d24418820c2),(227,p 0x2641cc34d24418820c2),(454,p 0x2641cc34d24418818c2),(1591,p 0x20e71a58e18c4),(228,p 0x1ce71a48e18c4),(227,p 0x162108)] [])
theorem t62314_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,0,6,7,2] [8] [] t62314 = true := by
  decide +kernel
def t62313 : CertTree := (.branch false t100942 [(2,t100943),(3,t100944),(4,t100945)])
theorem t62313_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,7,6,8,2] [] [] t62313 = true := by
  dsimp only [t62313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100942_ok,t100943_ok,t100944_ok,t100945_ok]
  decide +kernel
def t62312 : CertTree := (.conflictDup 4 6 6 8)
theorem t62312_ok : checkTreeNode 11 72 9 [3,1,0,0,8,5,7,6,0,2] [] [] t62312 = true := by
  decide +kernel
def t62311 : CertTree := (.branch false t100938 [(2,t100939),(4,t100940),(8,t100941)])
theorem t62311_ok : checkTreeNode 11 72 9 [3,1,0,8,0,5,7,6,0,2] [] [] t62311 = true := by
  dsimp only [t62311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100938_ok,t100939_ok,t100940_ok,t100941_ok]
  decide +kernel
def t62310 : CertTree := (.conflictDup 0 3 5 7)
theorem t62310_ok : checkTreeNode 11 72 9 [3,1,8,0,0,5,7,6,0,2] [] [] t62310 = true := by
  decide +kernel
def t62309 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t62309_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,7,6,0,2] [8] [] t62309 = true := by
  decide +kernel
def t62308 : CertTree := (.branch false t100934 [(2,t100935),(3,t100936),(6,t100937)])
theorem t62308_ok : checkTreeNode 11 72 9 [3,1,0,0,7,5,0,6,8,2] [] [] t62308 = true := by
  dsimp only [t62308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100934_ok,t100935_ok,t100936_ok,t100937_ok]
  decide +kernel
def t62307 : CertTree := (.branch false t100930 [(2,t100931),(3,t100932),(8,t100933)])
theorem t62307_ok : checkTreeNode 11 72 9 [3,1,0,0,7,5,8,6,0,2] [] [] t62307 = true := by
  dsimp only [t62307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100930_ok,t100931_ok,t100932_ok,t100933_ok]
  decide +kernel
def t62306 : CertTree := (.branch false t100926 [(2,t100927),(6,t100928),(8,t100929)])
theorem t62306_ok : checkTreeNode 11 72 9 [3,1,0,8,7,5,0,6,0,2] [] [] t62306 = true := by
  dsimp only [t62306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100926_ok,t100927_ok,t100928_ok,t100929_ok]
  decide +kernel
def t62305 : CertTree := (.conflictDup 0 3 4 6)
theorem t62305_ok : checkTreeNode 11 72 9 [3,1,8,0,7,5,0,6,0,2] [] [] t62305 = true := by
  decide +kernel
def t62304 : CertTree := (.dual 8 [(1,p 0xa94941120e60e728d24418818c2),(1,p 0x54a4a088e730d1c318818c2)] [])
theorem t62304_ok : checkTreeNode 11 72 9 [3,1,0,0,7,5,0,6,0,2] [8] [] t62304 = true := by
  decide +kernel
def t62303 : CertTree := (.branch false t100922 [(2,t100923),(4,t100924),(6,t100925)])
theorem t62303_ok : checkTreeNode 11 72 9 [3,1,0,7,0,5,0,6,8,2] [] [] t62303 = true := by
  dsimp only [t62303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100922_ok,t100923_ok,t100924_ok,t100925_ok]
  decide +kernel
def t62302 : CertTree := (.branch false t100918 [(2,t100919),(4,t100920),(8,t100921)])
theorem t62302_ok : checkTreeNode 11 72 9 [3,1,0,7,0,5,8,6,0,2] [] [] t62302 = true := by
  dsimp only [t62302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100918_ok,t100919_ok,t100920_ok,t100921_ok]
  decide +kernel
def t62301 : CertTree := (.branch false t100914 [(2,t100915),(6,t100916),(8,t100917)])
theorem t62301_ok : checkTreeNode 11 72 9 [3,1,0,7,8,5,0,6,0,2] [] [] t62301 = true := by
  dsimp only [t62301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100914_ok,t100915_ok,t100916_ok,t100917_ok]
  decide +kernel
def t62300 : CertTree := (.advance 1 3 t100913)
theorem t62300_ok : checkTreeNode 11 72 9 [3,1,8,7,0,5,0,6,0,2] [] [] t62300 = true := by
  dsimp only [t62300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100913_ok]
  decide +kernel
def t62299 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61e314824418820c2),(1666,p 0x94a4294a)] [])
theorem t62299_ok : checkTreeNode 11 72 9 [3,1,0,7,0,5,0,6,0,2] [8] [] t62299 = true := by
  decide +kernel
def t62298 : CertTree := (.branch false t100908 [(3,t100909),(4,t100910),(6,t100911),(8,t100912)])
theorem t62298_ok : checkTreeNode 11 72 9 [3,1,7,0,0,5,0,6,0,2] [] [] t62298 = true := by
  dsimp only [t62298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100908_ok,t100909_ok,t100910_ok,t100911_ok,t100912_ok]
  decide +kernel
def t62297 : CertTree := (.advance 8 10 t100907)
theorem t62297_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,6,8,7,2] [] [] t62297 = true := by
  dsimp only [t62297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100907_ok]
  decide +kernel
def t62296 : CertTree := (.advance 8 10 t100906)
theorem t62296_ok : checkTreeNode 11 72 9 [3,1,0,0,8,5,6,0,7,2] [] [] t62296 = true := by
  dsimp only [t62296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100906_ok]
  decide +kernel
def t62295 : CertTree := (.advance 8 10 t100905)
theorem t62295_ok : checkTreeNode 11 72 9 [3,1,0,8,0,5,6,0,7,2] [] [] t62295 = true := by
  dsimp only [t62295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100905_ok]
  decide +kernel
def t62294 : CertTree := (.conflictDup 1 3 8 10)
theorem t62294_ok : checkTreeNode 11 72 9 [3,1,8,0,0,5,6,0,7,2] [] [] t62294 = true := by
  decide +kernel
def t62293 : CertTree := (.dual 5002 [(278,p 0x54a41c520c44d24418820c2),(1111,p 0x42103491c318818c2),(1111,p 0x2108162108)] [])
theorem t62293_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,6,0,7,2] [8] [] t62293 = true := by
  decide +kernel
def t62292 : CertTree := (.branch false t100901 [(2,t100902),(3,t100903),(4,t100904)])
theorem t62292_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,6,7,8,2] [] [] t62292 = true := by
  dsimp only [t62292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100901_ok,t100902_ok,t100903_ok,t100904_ok]
  decide +kernel
def t62291 : CertTree := (.conflictDup 4 6 6 8)
theorem t62291_ok : checkTreeNode 11 72 9 [3,1,0,0,8,5,6,7,0,2] [] [] t62291 = true := by
  decide +kernel
def t62290 : CertTree := (.branch false t100897 [(2,t100898),(4,t100899),(8,t100900)])
theorem t62290_ok : checkTreeNode 11 72 9 [3,1,0,8,0,5,6,7,0,2] [] [] t62290 = true := by
  dsimp only [t62290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100897_ok,t100898_ok,t100899_ok,t100900_ok]
  decide +kernel
def t62289 : CertTree := (.advance 1 3 t100896)
theorem t62289_ok : checkTreeNode 11 72 9 [3,1,8,0,0,5,6,7,0,2] [] [] t62289 = true := by
  dsimp only [t62289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100896_ok]
  decide +kernel
def t62288 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t62288_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,6,7,0,2] [8] [] t62288 = true := by
  decide +kernel
def t62287 : CertTree := (.branch false t100892 [(2,t100893),(3,t100894),(7,t100895)])
theorem t62287_ok : checkTreeNode 11 72 9 [3,1,0,0,7,5,6,0,8,2] [] [] t62287 = true := by
  dsimp only [t62287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100892_ok,t100893_ok,t100894_ok,t100895_ok]
  decide +kernel
def t62286 : CertTree := (.branch false t100888 [(2,t100889),(3,t100890),(8,t100891)])
theorem t62286_ok : checkTreeNode 11 72 9 [3,1,0,0,7,5,6,8,0,2] [] [] t62286 = true := by
  dsimp only [t62286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100888_ok,t100889_ok,t100890_ok,t100891_ok]
  decide +kernel
def t62285 : CertTree := (.branch false t100884 [(2,t100885),(7,t100886),(8,t100887)])
theorem t62285_ok : checkTreeNode 11 72 9 [3,1,0,8,7,5,6,0,0,2] [] [] t62285 = true := by
  dsimp only [t62285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100884_ok,t100885_ok,t100886_ok,t100887_ok]
  decide +kernel
def t62284 : CertTree := (.conflictDup 0 3 4 6)
theorem t62284_ok : checkTreeNode 11 72 9 [3,1,8,0,7,5,6,0,0,2] [] [] t62284 = true := by
  decide +kernel
def t62283 : CertTree := (.dual 20 [(1,p 0xaaa520e29061482913c718830c2),(2,p 0x2a990838b1c318818c2)] [])
theorem t62283_ok : checkTreeNode 11 72 9 [3,1,0,0,7,5,6,0,0,2] [8] [] t62283 = true := by
  decide +kernel
def t62282 : CertTree := (.branch false t100880 [(2,t100881),(4,t100882),(7,t100883)])
theorem t62282_ok : checkTreeNode 11 72 9 [3,1,0,7,0,5,6,0,8,2] [] [] t62282 = true := by
  dsimp only [t62282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100880_ok,t100881_ok,t100882_ok,t100883_ok]
  decide +kernel
def t62281 : CertTree := (.branch false t100876 [(2,t100877),(4,t100878),(8,t100879)])
theorem t62281_ok : checkTreeNode 11 72 9 [3,1,0,7,0,5,6,8,0,2] [] [] t62281 = true := by
  dsimp only [t62281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100876_ok,t100877_ok,t100878_ok,t100879_ok]
  decide +kernel
def t62280 : CertTree := (.branch false t100872 [(2,t100873),(7,t100874),(8,t100875)])
theorem t62280_ok : checkTreeNode 11 72 9 [3,1,0,7,8,5,6,0,0,2] [] [] t62280 = true := by
  dsimp only [t62280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100872_ok,t100873_ok,t100874_ok,t100875_ok]
  decide +kernel
def t62279 : CertTree := (.dual 4 [(1,p 0x55121071a2948),(1,p 0x1544841c294a)] [])
theorem t62279_ok : checkTreeNode 11 72 9 [3,1,8,7,0,5,6,0,0,2] [] [] t62279 = true := by
  decide +kernel
def t62278 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t62278_ok : checkTreeNode 11 72 9 [3,1,0,7,0,5,6,0,0,2] [8] [] t62278 = true := by
  decide +kernel
def t31833 : CertTree := (.branch false t62314 [(2,t62315),(3,t62316),(4,t62317),(6,t62318)])
theorem t31833_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,0,6,7,2] [] [] t31833 = true := by
  dsimp only [t31833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62314_ok,t62315_ok,t62316_ok,t62317_ok,t62318_ok]
  decide +kernel
def t31832 : CertTree := (.branch false t62309 [(2,t62310),(3,t62311),(4,t62312),(8,t62313)])
theorem t31832_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,7,6,0,2] [] [] t31832 = true := by
  dsimp only [t31832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62309_ok,t62310_ok,t62311_ok,t62312_ok,t62313_ok]
  decide +kernel
def t31831 : CertTree := (.branch false t62304 [(2,t62305),(3,t62306),(6,t62307),(8,t62308)])
theorem t31831_ok : checkTreeNode 11 72 8 [3,1,0,0,7,5,0,6,0,2] [] [] t31831 = true := by
  dsimp only [t31831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62304_ok,t62305_ok,t62306_ok,t62307_ok,t62308_ok]
  decide +kernel
def t31830 : CertTree := (.branch false t62299 [(2,t62300),(4,t62301),(6,t62302),(8,t62303)])
theorem t31830_ok : checkTreeNode 11 72 8 [3,1,0,7,0,5,0,6,0,2] [] [] t31830 = true := by
  dsimp only [t31830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62299_ok,t62300_ok,t62301_ok,t62302_ok,t62303_ok]
  decide +kernel
def t31829 : CertTree := (.advance 1 3 t62298)
theorem t31829_ok : checkTreeNode 11 72 8 [3,1,7,0,0,5,0,6,0,2] [] [] t31829 = true := by
  dsimp only [t31829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62298_ok]
  decide +kernel
def t31828 : CertTree := (.dual 5 [(1,p 0x1529282241cc3cd24418818c2)] [])
theorem t31828_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,0,6,0,2] [7] [] t31828 = true := by
  decide +kernel
def t31827 : CertTree := (.branch false t62293 [(2,t62294),(3,t62295),(4,t62296),(7,t62297)])
theorem t31827_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,6,0,7,2] [] [] t31827 = true := by
  dsimp only [t31827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62293_ok,t62294_ok,t62295_ok,t62296_ok,t62297_ok]
  decide +kernel
def t31826 : CertTree := (.branch false t62288 [(2,t62289),(3,t62290),(4,t62291),(8,t62292)])
theorem t31826_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,6,7,0,2] [] [] t31826 = true := by
  dsimp only [t31826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62288_ok,t62289_ok,t62290_ok,t62291_ok,t62292_ok]
  decide +kernel
def t31825 : CertTree := (.branch false t62283 [(2,t62284),(3,t62285),(7,t62286),(8,t62287)])
theorem t31825_ok : checkTreeNode 11 72 8 [3,1,0,0,7,5,6,0,0,2] [] [] t31825 = true := by
  dsimp only [t31825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62283_ok,t62284_ok,t62285_ok,t62286_ok,t62287_ok]
  decide +kernel
def t31824 : CertTree := (.branch false t62278 [(2,t62279),(4,t62280),(7,t62281),(8,t62282)])
theorem t31824_ok : checkTreeNode 11 72 8 [3,1,0,7,0,5,6,0,0,2] [] [] t31824 = true := by
  dsimp only [t31824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62278_ok,t62279_ok,t62280_ok,t62281_ok,t62282_ok]
  decide +kernel
def t31823 : CertTree := (.conflictDup 0 3 5 7)
theorem t31823_ok : checkTreeNode 11 72 8 [3,1,7,0,0,5,6,0,0,2] [] [] t31823 = true := by
  decide +kernel
def t31822 : CertTree := (.dual 8 [(1,p 0x1554a41c420c3cd2c418820c2),(1,p 0x54842069218c6)] [])
theorem t31822_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,6,0,0,2] [7] [] t31822 = true := by
  decide +kernel
def t13335 : CertTree := (.branch false t31828 [(2,t31829),(3,t31830),(4,t31831),(6,t31832),(8,t31833)])
theorem t13335_ok : checkTreeNode 11 72 7 [3,1,0,0,0,5,0,6,0,2] [] [] t13335 = true := by
  dsimp only [t13335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31828_ok,t31829_ok,t31830_ok,t31831_ok,t31832_ok,t31833_ok]
  decide +kernel
def t13334 : CertTree := (.branch false t31822 [(2,t31823),(3,t31824),(4,t31825),(7,t31826),(8,t31827)])
theorem t13334_ok : checkTreeNode 11 72 7 [3,1,0,0,0,5,6,0,0,2] [] [] t13334 = true := by
  dsimp only [t13334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31822_ok,t31823_ok,t31824_ok,t31825_ok,t31826_ok,t31827_ok]
  decide +kernel
end Pure11L72
