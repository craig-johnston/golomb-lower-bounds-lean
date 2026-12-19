import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226199 : CertTree := (.conflictDup 3 7 7 10)
theorem t226199_ok : checkTreeNode 11 72 16 [1,6,10,13,9,2,3,15,8,4] [] [] t226199 = true := by
  decide +kernel
def t226198 : CertTree := (.dual 1 [] [])
theorem t226198_ok : checkTreeNode 11 72 16 [1,6,10,13,9,2,3,0,8,4] [15] [] t226198 = true := by
  decide +kernel
def t226197 : CertTree := (.conflictDup 5 7 7 10)
theorem t226197_ok : checkTreeNode 11 72 16 [1,8,12,11,3,2,15,7,6,4] [] [] t226197 = true := by
  decide +kernel
def t226196 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t226196_ok : checkTreeNode 11 72 16 [1,8,12,11,3,2,0,7,6,4] [15] [] t226196 = true := by
  decide +kernel
def t221175 : CertTree := (.branch false t226198 [(7,t226199)])
theorem t221175_ok : checkTreeNode 11 72 15 [1,6,10,13,9,2,3,0,8,4] [] [] t221175 = true := by
  dsimp only [t221175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226198_ok,t226199_ok]
  decide +kernel
def t221174 : CertTree := (.branch false t226196 [(6,t226197)])
theorem t221174_ok : checkTreeNode 11 72 15 [1,8,12,11,3,2,0,7,6,4] [] [] t221174 = true := by
  dsimp only [t221174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226196_ok,t226197_ok]
  decide +kernel
def t209622 : CertTree := (.conflictDup 3 6 7 9)
theorem t209622_ok : checkTreeNode 11 72 14 [1,6,0,10,9,2,3,13,8,4] [] [] t209622 = true := by
  decide +kernel
def t209621 : CertTree := (.conflictDup 1 3 3 5)
theorem t209621_ok : checkTreeNode 11 72 14 [1,6,13,10,9,2,3,0,8,4] [] [] t209621 = true := by
  decide +kernel
def t209620 : CertTree := (.dual 2 [(1,p 0x1121070e18c4)] [])
theorem t209620_ok : checkTreeNode 11 72 14 [1,6,0,10,9,2,3,0,8,4] [13] [] t209620 = true := by
  decide +kernel
def t209619 : CertTree := (.conflictDup 1 3 6 8)
theorem t209619_ok : checkTreeNode 11 72 14 [1,6,10,0,9,2,3,13,8,4] [] [] t209619 = true := by
  decide +kernel
def t209618 : CertTree := (.advance 4 7 t221175)
theorem t209618_ok : checkTreeNode 11 72 14 [1,6,10,13,9,2,3,0,8,4] [] [] t209618 = true := by
  dsimp only [t209618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221175_ok]
  decide +kernel
def t209617 : CertTree := (.dual 2 [(1,p 0x22420e)] [])
theorem t209617_ok : checkTreeNode 11 72 14 [1,6,10,0,9,2,3,0,8,4] [13] [] t209617 = true := by
  decide +kernel
def t209612 : CertTree := (.advance 3 5 t221174)
theorem t209612_ok : checkTreeNode 11 72 14 [1,8,12,11,3,2,0,7,6,4] [] [] t209612 = true := by
  dsimp only [t209612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221174_ok]
  decide +kernel
def t209611 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t209611_ok : checkTreeNode 11 72 14 [1,7,0,9,3,2,13,11,6,4] [] [] t209611 = true := by
  decide +kernel
def t209610 : CertTree := (.conflictDup 0 3 7 10)
theorem t209610_ok : checkTreeNode 11 72 14 [1,7,13,9,3,2,0,11,6,4] [] [] t209610 = true := by
  decide +kernel
def t209609 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t209609_ok : checkTreeNode 11 72 14 [1,7,0,9,3,2,0,11,6,4] [13] [] t209609 = true := by
  decide +kernel
def t209608 : CertTree := (.conflictDup 2 5 7 10)
theorem t209608_ok : checkTreeNode 11 72 14 [1,7,11,9,3,2,0,13,6,4] [] [] t209608 = true := by
  decide +kernel
def t209607 : CertTree := (.conflictDup 1 3 4 7)
theorem t209607_ok : checkTreeNode 11 72 14 [1,7,11,9,3,2,13,0,6,4] [] [] t209607 = true := by
  decide +kernel
def t209606 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t209606_ok : checkTreeNode 11 72 14 [1,7,11,9,3,2,0,0,6,4] [13] [] t209606 = true := by
  decide +kernel
def t187309 : CertTree := (.conflictDup 1 4 7 10)
theorem t187309_ok : checkTreeNode 11 72 13 [1,9,6,8,0,2,3,12,7,4] [] [] t187309 = true := by
  decide +kernel
def t187308 : CertTree := (.conflictDup 2 4 4 6)
theorem t187308_ok : checkTreeNode 11 72 13 [1,9,6,8,12,2,3,0,7,4] [] [] t187308 = true := by
  decide +kernel
def t187307 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t187307_ok : checkTreeNode 11 72 13 [1,9,6,8,0,2,3,0,7,4] [12] [] t187307 = true := by
  decide +kernel
def t187306 : CertTree := (.conflictDup 0 3 6 8)
theorem t187306_ok : checkTreeNode 11 72 13 [1,8,6,10,0,2,3,12,7,4] [] [] t187306 = true := by
  decide +kernel
def t187305 : CertTree := (.conflictDup 1 3 4 6)
theorem t187305_ok : checkTreeNode 11 72 13 [1,8,6,10,12,2,3,0,7,4] [] [] t187305 = true := by
  decide +kernel
def t187304 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t187304_ok : checkTreeNode 11 72 13 [1,8,6,10,0,2,3,0,7,4] [12] [] t187304 = true := by
  decide +kernel
def t187303 : CertTree := (.branch false t209620 [(2,t209621),(7,t209622)])
theorem t187303_ok : checkTreeNode 11 72 13 [1,6,0,10,9,2,3,0,8,4] [] [] t187303 = true := by
  dsimp only [t187303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209620_ok,t209621_ok,t209622_ok]
  decide +kernel
def t187302 : CertTree := (.branch false t209617 [(3,t209618),(7,t209619)])
theorem t187302_ok : checkTreeNode 11 72 13 [1,6,10,0,9,2,3,0,8,4] [] [] t187302 = true := by
  dsimp only [t187302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209617_ok,t209618_ok,t209619_ok]
  decide +kernel
def t187280 : CertTree := (.conflictDup 4 7 7 10)
theorem t187280_ok : checkTreeNode 11 72 13 [1,8,0,11,3,2,12,7,6,4] [] [] t187280 = true := by
  decide +kernel
def t187279 : CertTree := (.advance 7 9 t209612)
theorem t187279_ok : checkTreeNode 11 72 13 [1,8,12,11,3,2,0,7,6,4] [] [] t187279 = true := by
  dsimp only [t187279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209612_ok]
  decide +kernel
def t187278 : CertTree := (.dual 2 [(1,p 0xf1ce60e18c4)] [])
theorem t187278_ok : checkTreeNode 11 72 13 [1,8,0,11,3,2,0,7,6,4] [12] [] t187278 = true := by
  decide +kernel
def t187277 : CertTree := (.conflictDup 4 7 7 10)
theorem t187277_ok : checkTreeNode 11 72 13 [1,8,11,0,3,2,12,7,6,4] [] [] t187277 = true := by
  decide +kernel
def t187276 : CertTree := (.conflictDup 3 6 7 10)
theorem t187276_ok : checkTreeNode 11 72 13 [1,8,11,12,3,2,0,7,6,4] [] [] t187276 = true := by
  decide +kernel
def t187275 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t187275_ok : checkTreeNode 11 72 13 [1,8,11,0,3,2,0,7,6,4] [12] [] t187275 = true := by
  decide +kernel
def t187274 : CertTree := (.conflictDup 4 7 7 9)
theorem t187274_ok : checkTreeNode 11 72 13 [1,8,7,0,3,2,12,11,6,4] [] [] t187274 = true := by
  decide +kernel
def t187273 : CertTree := (.conflictDup 3 6 7 9)
theorem t187273_ok : checkTreeNode 11 72 13 [1,8,7,12,3,2,0,11,6,4] [] [] t187273 = true := by
  decide +kernel
def t187272 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t187272_ok : checkTreeNode 11 72 13 [1,8,7,0,3,2,0,11,6,4] [12] [] t187272 = true := by
  decide +kernel
def t187271 : CertTree := (.conflictDup 3 5 7 9)
theorem t187271_ok : checkTreeNode 11 72 13 [1,7,0,12,3,2,11,9,6,4] [] [] t187271 = true := by
  decide +kernel
def t187270 : CertTree := (.conflictDup 1 3 7 10)
theorem t187270_ok : checkTreeNode 11 72 13 [1,7,12,0,3,2,11,9,6,4] [] [] t187270 = true := by
  decide +kernel
def t187269 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t187269_ok : checkTreeNode 11 72 13 [1,7,0,0,3,2,11,9,6,4] [12] [] t187269 = true := by
  decide +kernel
def t187268 : CertTree := (.conflictDup 3 5 5 7)
theorem t187268_ok : checkTreeNode 11 72 13 [1,7,0,11,3,2,12,9,6,4] [] [] t187268 = true := by
  decide +kernel
def t187267 : CertTree := (.conflictDup 1 3 7 10)
theorem t187267_ok : checkTreeNode 11 72 13 [1,7,12,11,3,2,0,9,6,4] [] [] t187267 = true := by
  decide +kernel
def t187266 : CertTree := (.dual 2 [(1,p 0xf1ce60e18c4)] [])
theorem t187266_ok : checkTreeNode 11 72 13 [1,7,0,11,3,2,0,9,6,4] [12] [] t187266 = true := by
  decide +kernel
def t187265 : CertTree := (.branch false t209609 [(2,t209610),(6,t209611)])
theorem t187265_ok : checkTreeNode 11 72 13 [1,7,0,9,3,2,0,11,6,4] [] [] t187265 = true := by
  dsimp only [t187265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209609_ok,t209610_ok,t209611_ok]
  decide +kernel
def t187264 : CertTree := (.branch false t209606 [(6,t209607),(7,t209608)])
theorem t187264_ok : checkTreeNode 11 72 13 [1,7,11,9,3,2,0,0,6,4] [] [] t187264 = true := by
  dsimp only [t187264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209606_ok,t209607_ok,t209608_ok]
  decide +kernel
def t156338 : CertTree := (.branch false t187307 [(4,t187308),(7,t187309)])
theorem t156338_ok : checkTreeNode 11 72 12 [1,9,6,8,0,2,3,0,7,4] [] [] t156338 = true := by
  dsimp only [t156338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187307_ok,t187308_ok,t187309_ok]
  decide +kernel
def t156337 : CertTree := (.branch false t187304 [(4,t187305),(7,t187306)])
theorem t156337_ok : checkTreeNode 11 72 12 [1,8,6,10,0,2,3,0,7,4] [] [] t156337 = true := by
  dsimp only [t156337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187304_ok,t187305_ok,t187306_ok]
  decide +kernel
def t156336 : CertTree := (.conflictDup 0 4 7 10)
theorem t156336_ok : checkTreeNode 11 72 12 [1,9,6,7,0,2,3,11,8,4] [] [] t156336 = true := by
  decide +kernel
def t156335 : CertTree := (.conflictDup 0 3 4 7)
theorem t156335_ok : checkTreeNode 11 72 12 [1,9,6,7,11,2,3,0,8,4] [] [] t156335 = true := by
  decide +kernel
def t156334 : CertTree := (.dual 9 [(1,p 0xa94838a41878e520628c2944)] [])
theorem t156334_ok : checkTreeNode 11 72 12 [1,9,6,7,0,2,3,0,8,4] [11] [] t156334 = true := by
  decide +kernel
def t156333 : CertTree := (.advance 8 10 t187303)
theorem t156333_ok : checkTreeNode 11 72 12 [1,6,0,10,9,2,3,0,8,4] [] [] t156333 = true := by
  dsimp only [t156333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187303_ok]
  decide +kernel
def t156332 : CertTree := (.advance 8 10 t187302)
theorem t156332_ok : checkTreeNode 11 72 12 [1,6,10,0,9,2,3,0,8,4] [] [] t156332 = true := by
  dsimp only [t156332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187302_ok]
  decide +kernel
def t156331 : CertTree := (.conflictDup 2 4 7 9)
theorem t156331_ok : checkTreeNode 11 72 12 [1,6,10,9,0,2,3,11,8,4] [] [] t156331 = true := by
  decide +kernel
def t156330 : CertTree := (.conflictDup 1 3 4 7)
theorem t156330_ok : checkTreeNode 11 72 12 [1,6,10,9,11,2,3,0,8,4] [] [] t156330 = true := by
  decide +kernel
def t156329 : CertTree := (.dual 9 [(1,p 0xa94838a41878e520628c2944)] [])
theorem t156329_ok : checkTreeNode 11 72 12 [1,6,10,9,0,2,3,0,8,4] [11] [] t156329 = true := by
  decide +kernel
def t156328 : CertTree := (.conflictDup 2 4 7 9)
theorem t156328_ok : checkTreeNode 11 72 12 [1,6,9,10,0,2,3,11,8,4] [] [] t156328 = true := by
  decide +kernel
def t156327 : CertTree := (.conflictDup 0 3 4 7)
theorem t156327_ok : checkTreeNode 11 72 12 [1,6,9,10,11,2,3,0,8,4] [] [] t156327 = true := by
  decide +kernel
def t156326 : CertTree := (.dual 9 [(1,p 0xa94838a41878e520628c2944)] [])
theorem t156326_ok : checkTreeNode 11 72 12 [1,6,9,10,0,2,3,0,8,4] [11] [] t156326 = true := by
  decide +kernel
def t156325 : CertTree := (.conflictDup 3 6 7 9)
theorem t156325_ok : checkTreeNode 11 72 12 [1,6,0,8,10,2,3,11,9,4] [] [] t156325 = true := by
  decide +kernel
def t156324 : CertTree := (.conflictDup 0 3 3 5)
theorem t156324_ok : checkTreeNode 11 72 12 [1,6,11,8,10,2,3,0,9,4] [] [] t156324 = true := by
  decide +kernel
def t156323 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t156323_ok : checkTreeNode 11 72 12 [1,6,0,8,10,2,3,0,9,4] [11] [] t156323 = true := by
  decide +kernel
def t156322 : CertTree := (.conflictDup 1 4 7 10)
theorem t156322_ok : checkTreeNode 11 72 12 [1,6,10,8,0,2,3,11,9,4] [] [] t156322 = true := by
  decide +kernel
def t156321 : CertTree := (.conflictDup 4 6 8 10)
theorem t156321_ok : checkTreeNode 11 72 12 [1,6,10,8,11,2,3,0,9,4] [] [] t156321 = true := by
  decide +kernel
def t156320 : CertTree := (.dual 9 [(1,p 0xa94838a41878e520628c2944)] [])
theorem t156320_ok : checkTreeNode 11 72 12 [1,6,10,8,0,2,3,0,9,4] [11] [] t156320 = true := by
  decide +kernel
def t156319 : CertTree := (.conflictDup 1 4 7 10)
theorem t156319_ok : checkTreeNode 11 72 12 [1,6,10,8,0,2,3,9,11,4] [] [] t156319 = true := by
  decide +kernel
def t156318 : CertTree := (.conflictDup 0 4 4 8)
theorem t156318_ok : checkTreeNode 11 72 12 [1,6,10,8,11,2,3,9,0,4] [] [] t156318 = true := by
  decide +kernel
def t156317 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t156317_ok : checkTreeNode 11 72 12 [1,6,10,8,0,2,3,9,0,4] [11] [] t156317 = true := by
  decide +kernel
def t156316 : CertTree := (.conflictDup 6 8 8 10)
theorem t156316_ok : checkTreeNode 11 72 12 [1,6,9,8,0,2,3,11,10,4] [] [] t156316 = true := by
  decide +kernel
def t156315 : CertTree := (.conflictDup 0 3 4 7)
theorem t156315_ok : checkTreeNode 11 72 12 [1,6,9,8,11,2,3,0,10,4] [] [] t156315 = true := by
  decide +kernel
def t156314 : CertTree := (.dual 9 [(1,p 0xa94838a41878e520628c2944)] [])
theorem t156314_ok : checkTreeNode 11 72 12 [1,6,9,8,0,2,3,0,10,4] [11] [] t156314 = true := by
  decide +kernel
def t156313 : CertTree := (.conflictDup 1 4 7 10)
theorem t156313_ok : checkTreeNode 11 72 12 [1,6,8,10,0,2,3,11,9,4] [] [] t156313 = true := by
  decide +kernel
def t156312 : CertTree := (.conflictDup 4 6 8 10)
theorem t156312_ok : checkTreeNode 11 72 12 [1,6,8,10,11,2,3,0,9,4] [] [] t156312 = true := by
  decide +kernel
def t156311 : CertTree := (.dual 9 [(1,p 0xa94838a41878e520628c2944)] [])
theorem t156311_ok : checkTreeNode 11 72 12 [1,6,8,10,0,2,3,0,9,4] [11] [] t156311 = true := by
  decide +kernel
def t156287 : CertTree := (.conflictDup 5 7 7 9)
theorem t156287_ok : checkTreeNode 11 72 12 [1,8,0,0,3,2,11,7,6,4] [] [] t156287 = true := by
  decide +kernel
def t156286 : CertTree := (.branch false t187278 [(2,t187279),(6,t187280)])
theorem t156286_ok : checkTreeNode 11 72 12 [1,8,0,11,3,2,0,7,6,4] [] [] t156286 = true := by
  dsimp only [t156286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187278_ok,t187279_ok,t187280_ok]
  decide +kernel
def t156285 : CertTree := (.branch false t187275 [(3,t187276),(6,t187277)])
theorem t156285_ok : checkTreeNode 11 72 12 [1,8,11,0,3,2,0,7,6,4] [] [] t156285 = true := by
  dsimp only [t156285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187275_ok,t187276_ok,t187277_ok]
  decide +kernel
def t156284 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t156284_ok : checkTreeNode 11 72 12 [1,8,0,0,3,2,0,7,6,4] [11] [] t156284 = true := by
  decide +kernel
def t156283 : CertTree := (.branch false t187272 [(3,t187273),(6,t187274)])
theorem t156283_ok : checkTreeNode 11 72 12 [1,8,7,0,3,2,0,11,6,4] [] [] t156283 = true := by
  dsimp only [t156283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187272_ok,t187273_ok,t187274_ok]
  decide +kernel
def t156282 : CertTree := (.conflictDup 0 3 4 7)
theorem t156282_ok : checkTreeNode 11 72 12 [1,8,7,0,3,2,11,0,6,4] [] [] t156282 = true := by
  decide +kernel
def t156281 : CertTree := (.conflictDup 0 3 3 6)
theorem t156281_ok : checkTreeNode 11 72 12 [1,8,7,11,3,2,0,0,6,4] [] [] t156281 = true := by
  decide +kernel
def t156280 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t156280_ok : checkTreeNode 11 72 12 [1,8,7,0,3,2,0,0,6,4] [11] [] t156280 = true := by
  decide +kernel
def t156279 : CertTree := (.branch false t187269 [(2,t187270),(3,t187271)])
theorem t156279_ok : checkTreeNode 11 72 12 [1,7,0,0,3,2,11,9,6,4] [] [] t156279 = true := by
  dsimp only [t156279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187269_ok,t187270_ok,t187271_ok]
  decide +kernel
def t156278 : CertTree := (.branch false t187266 [(2,t187267),(6,t187268)])
theorem t156278_ok : checkTreeNode 11 72 12 [1,7,0,11,3,2,0,9,6,4] [] [] t156278 = true := by
  dsimp only [t156278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187266_ok,t187267_ok,t187268_ok]
  decide +kernel
def t156277 : CertTree := (.conflictDup 0 3 7 10)
theorem t156277_ok : checkTreeNode 11 72 12 [1,7,11,0,3,2,0,9,6,4] [] [] t156277 = true := by
  decide +kernel
def t156276 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t156276_ok : checkTreeNode 11 72 12 [1,7,0,0,3,2,0,9,6,4] [11] [] t156276 = true := by
  decide +kernel
def t156275 : CertTree := (.advance 3 5 t187265)
theorem t156275_ok : checkTreeNode 11 72 12 [1,7,0,9,3,2,0,11,6,4] [] [] t156275 = true := by
  dsimp only [t156275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187265_ok]
  decide +kernel
def t156274 : CertTree := (.dual 5003 [(278,p 0x15290714830a4144a083c618830c2),(1111,p 0x842018c6)] [])
theorem t156274_ok : checkTreeNode 11 72 12 [1,7,0,9,3,2,11,0,6,4] [] [] t156274 = true := by
  decide +kernel
def t156273 : CertTree := (.advance 3 5 t187264)
theorem t156273_ok : checkTreeNode 11 72 12 [1,7,11,9,3,2,0,0,6,4] [] [] t156273 = true := by
  dsimp only [t156273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187264_ok]
  decide +kernel
def t156272 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t156272_ok : checkTreeNode 11 72 12 [1,7,0,9,3,2,0,0,6,4] [11] [] t156272 = true := by
  decide +kernel
def t156271 : CertTree := (.conflictDup 0 3 7 9)
theorem t156271_ok : checkTreeNode 11 72 12 [1,7,9,0,3,2,0,11,6,4] [] [] t156271 = true := by
  decide +kernel
def t156270 : CertTree := (.conflictDup 1 3 4 7)
theorem t156270_ok : checkTreeNode 11 72 12 [1,7,9,0,3,2,11,0,6,4] [] [] t156270 = true := by
  decide +kernel
def t156269 : CertTree := (.conflictDup 1 3 3 6)
theorem t156269_ok : checkTreeNode 11 72 12 [1,7,9,11,3,2,0,0,6,4] [] [] t156269 = true := by
  decide +kernel
def t156268 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t156268_ok : checkTreeNode 11 72 12 [1,7,9,0,3,2,0,0,6,4] [11] [] t156268 = true := by
  decide +kernel
def t119152 : CertTree := (.advance 8 10 t156338)
theorem t119152_ok : checkTreeNode 11 72 11 [1,9,6,8,0,2,3,0,7,4] [] [] t119152 = true := by
  dsimp only [t119152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156338_ok]
  decide +kernel
def t119151 : CertTree := (.conflictDup 0 3 5 8)
theorem t119151_ok : checkTreeNode 11 72 11 [1,8,6,0,0,2,3,10,7,4] [] [] t119151 = true := by
  decide +kernel
def t119150 : CertTree := (.conflictDup 0 3 4 7)
theorem t119150_ok : checkTreeNode 11 72 11 [1,8,6,0,10,2,3,0,7,4] [] [] t119150 = true := by
  decide +kernel
def t119149 : CertTree := (.advance 8 10 t156337)
theorem t119149_ok : checkTreeNode 11 72 11 [1,8,6,10,0,2,3,0,7,4] [] [] t119149 = true := by
  dsimp only [t119149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156337_ok]
  decide +kernel
def t119148 : CertTree := (.dual 10005 [(556,p 0x2a520e29062278e41862082102),(1111,p 0x13210710830f24420c2104)] [])
theorem t119148_ok : checkTreeNode 11 72 11 [1,8,6,0,0,2,3,0,7,4] [10] [] t119148 = true := by
  decide +kernel
def t119147 : CertTree := (.branch false t156334 [(4,t156335),(7,t156336)])
theorem t119147_ok : checkTreeNode 11 72 11 [1,9,6,7,0,2,3,0,8,4] [] [] t119147 = true := by
  dsimp only [t119147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156334_ok,t156335_ok,t156336_ok]
  decide +kernel
def t119146 : CertTree := (.conflictDup 1 3 8 10)
theorem t119146_ok : checkTreeNode 11 72 11 [1,8,6,7,0,2,3,0,10,4] [] [] t119146 = true := by
  decide +kernel
def t119145 : CertTree := (.conflictDup 2 4 6 8)
theorem t119145_ok : checkTreeNode 11 72 11 [1,8,6,7,0,2,3,10,0,4] [] [] t119145 = true := by
  decide +kernel
def t119144 : CertTree := (.conflictDup 0 3 4 7)
theorem t119144_ok : checkTreeNode 11 72 11 [1,8,6,7,10,2,3,0,0,4] [] [] t119144 = true := by
  decide +kernel
def t119143 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t119143_ok : checkTreeNode 11 72 11 [1,8,6,7,0,2,3,0,0,4] [10] [] t119143 = true := by
  decide +kernel
def t119142 : CertTree := (.conflictDup 0 3 8 10)
theorem t119142_ok : checkTreeNode 11 72 11 [1,7,6,9,0,2,3,0,10,4] [] [] t119142 = true := by
  decide +kernel
def t119141 : CertTree := (.conflictDup 1 3 6 8)
theorem t119141_ok : checkTreeNode 11 72 11 [1,7,6,9,0,2,3,10,0,4] [] [] t119141 = true := by
  decide +kernel
def t119140 : CertTree := (.conflictDup 2 4 4 7)
theorem t119140_ok : checkTreeNode 11 72 11 [1,7,6,9,10,2,3,0,0,4] [] [] t119140 = true := by
  decide +kernel
def t119139 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t119139_ok : checkTreeNode 11 72 11 [1,7,6,9,0,2,3,0,0,4] [10] [] t119139 = true := by
  decide +kernel
def t119138 : CertTree := (.dual 10001 [(1429,p 0xd1c318818c2),(1428,p 0xb1c318818c2),(1429,p 0x1618c6)] [])
theorem t119138_ok : checkTreeNode 11 72 11 [1,6,0,0,9,2,3,10,8,4] [] [] t119138 = true := by
  decide +kernel
def t119137 : CertTree := (.advance 4 6 t156333)
theorem t119137_ok : checkTreeNode 11 72 11 [1,6,0,10,9,2,3,0,8,4] [] [] t119137 = true := by
  dsimp only [t119137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156333_ok]
  decide +kernel
def t119136 : CertTree := (.advance 4 6 t156332)
theorem t119136_ok : checkTreeNode 11 72 11 [1,6,10,0,9,2,3,0,8,4] [] [] t119136 = true := by
  dsimp only [t119136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156332_ok]
  decide +kernel
def t119135 : CertTree := (.dual 12 [(1,p 0x2a520e290614828f34618828c2)] [])
theorem t119135_ok : checkTreeNode 11 72 11 [1,6,0,0,9,2,3,0,8,4] [10] [] t119135 = true := by
  decide +kernel
def t119134 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t119134_ok : checkTreeNode 11 72 11 [1,6,0,9,0,2,3,10,8,4] [] [] t119134 = true := by
  decide +kernel
def t119133 : CertTree := (.conflictDup 4 6 8 10)
theorem t119133_ok : checkTreeNode 11 72 11 [1,6,0,9,10,2,3,0,8,4] [] [] t119133 = true := by
  decide +kernel
def t119132 : CertTree := (.branch false t156329 [(4,t156330),(7,t156331)])
theorem t119132_ok : checkTreeNode 11 72 11 [1,6,10,9,0,2,3,0,8,4] [] [] t119132 = true := by
  dsimp only [t119132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156329_ok,t156330_ok,t156331_ok]
  decide +kernel
def t119131 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t119131_ok : checkTreeNode 11 72 11 [1,6,0,9,0,2,3,0,8,4] [10] [] t119131 = true := by
  decide +kernel
def t119130 : CertTree := (.conflictDup 1 3 5 8)
theorem t119130_ok : checkTreeNode 11 72 11 [1,6,9,0,0,2,3,10,8,4] [] [] t119130 = true := by
  decide +kernel
def t119129 : CertTree := (.conflictDup 4 6 8 10)
theorem t119129_ok : checkTreeNode 11 72 11 [1,6,9,0,10,2,3,0,8,4] [] [] t119129 = true := by
  decide +kernel
def t119128 : CertTree := (.branch false t156326 [(4,t156327),(7,t156328)])
theorem t119128_ok : checkTreeNode 11 72 11 [1,6,9,10,0,2,3,0,8,4] [] [] t119128 = true := by
  dsimp only [t119128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156326_ok,t156327_ok,t156328_ok]
  decide +kernel
def t119127 : CertTree := (.dual 10005 [(556,p 0x2a520e29062278e41862082102),(1111,p 0x13210710830f24420c2104)] [])
theorem t119127_ok : checkTreeNode 11 72 11 [1,6,9,0,0,2,3,0,8,4] [10] [] t119127 = true := by
  decide +kernel
def t119126 : CertTree := (.conflictDup 6 8 8 10)
theorem t119126_ok : checkTreeNode 11 72 11 [1,6,0,8,0,2,3,10,9,4] [] [] t119126 = true := by
  decide +kernel
def t119125 : CertTree := (.branch false t156323 [(2,t156324),(7,t156325)])
theorem t119125_ok : checkTreeNode 11 72 11 [1,6,0,8,10,2,3,0,9,4] [] [] t119125 = true := by
  dsimp only [t119125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156323_ok,t156324_ok,t156325_ok]
  decide +kernel
def t119124 : CertTree := (.branch false t156320 [(4,t156321),(7,t156322)])
theorem t119124_ok : checkTreeNode 11 72 11 [1,6,10,8,0,2,3,0,9,4] [] [] t119124 = true := by
  dsimp only [t119124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156320_ok,t156321_ok,t156322_ok]
  decide +kernel
def t119123 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t119123_ok : checkTreeNode 11 72 11 [1,6,0,8,0,2,3,0,9,4] [10] [] t119123 = true := by
  decide +kernel
def t119122 : CertTree := (.conflictDup 5 8 8 10)
theorem t119122_ok : checkTreeNode 11 72 11 [1,6,0,8,0,2,3,9,10,4] [] [] t119122 = true := by
  decide +kernel
def t119121 : CertTree := (.conflictDup 4 6 6 8)
theorem t119121_ok : checkTreeNode 11 72 11 [1,6,0,8,10,2,3,9,0,4] [] [] t119121 = true := by
  decide +kernel
def t119120 : CertTree := (.branch false t156317 [(4,t156318),(8,t156319)])
theorem t119120_ok : checkTreeNode 11 72 11 [1,6,10,8,0,2,3,9,0,4] [] [] t119120 = true := by
  dsimp only [t119120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156317_ok,t156318_ok,t156319_ok]
  decide +kernel
def t119119 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t119119_ok : checkTreeNode 11 72 11 [1,6,0,8,0,2,3,9,0,4] [10] [] t119119 = true := by
  decide +kernel
def t119118 : CertTree := (.conflictDup 4 7 8 10)
theorem t119118_ok : checkTreeNode 11 72 11 [1,6,0,8,9,2,3,0,10,4] [] [] t119118 = true := by
  decide +kernel
def t119117 : CertTree := (.dual 9998 [(769,p 0x15292814938a4984a4a3c618830c2),(3077,p 0x4a52)] [])
theorem t119117_ok : checkTreeNode 11 72 11 [1,6,0,8,9,2,3,10,0,4] [] [] t119117 = true := by
  decide +kernel
def t119116 : CertTree := (.conflictDup 0 3 3 5)
theorem t119116_ok : checkTreeNode 11 72 11 [1,6,10,8,9,2,3,0,0,4] [] [] t119116 = true := by
  decide +kernel
def t119115 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t119115_ok : checkTreeNode 11 72 11 [1,6,0,8,9,2,3,0,0,4] [10] [] t119115 = true := by
  decide +kernel
def t119114 : CertTree := (.branch false t156314 [(4,t156315),(7,t156316)])
theorem t119114_ok : checkTreeNode 11 72 11 [1,6,9,8,0,2,3,0,10,4] [] [] t119114 = true := by
  dsimp only [t119114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156314_ok,t156315_ok,t156316_ok]
  decide +kernel
def t119113 : CertTree := (.conflictDup 1 3 5 8)
theorem t119113_ok : checkTreeNode 11 72 11 [1,6,9,8,0,2,3,10,0,4] [] [] t119113 = true := by
  decide +kernel
def t119112 : CertTree := (.conflictDup 1 3 4 7)
theorem t119112_ok : checkTreeNode 11 72 11 [1,6,9,8,10,2,3,0,0,4] [] [] t119112 = true := by
  decide +kernel
def t119111 : CertTree := (.dual 9999 [(667,p 0x2aa94838941878e520528c2944),(666,p 0x1554a41c420c3c72902946),(1334,p 0x4a52)] [])
theorem t119111_ok : checkTreeNode 11 72 11 [1,6,9,8,0,2,3,0,0,4] [10] [] t119111 = true := by
  decide +kernel
def t119110 : CertTree := (.conflictDup 6 8 8 10)
theorem t119110_ok : checkTreeNode 11 72 11 [1,6,8,0,0,2,3,10,9,4] [] [] t119110 = true := by
  decide +kernel
def t119109 : CertTree := (.conflictDup 0 3 4 7)
theorem t119109_ok : checkTreeNode 11 72 11 [1,6,8,0,10,2,3,0,9,4] [] [] t119109 = true := by
  decide +kernel
def t119108 : CertTree := (.branch false t156311 [(4,t156312),(7,t156313)])
theorem t119108_ok : checkTreeNode 11 72 11 [1,6,8,10,0,2,3,0,9,4] [] [] t119108 = true := by
  dsimp only [t119108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156311_ok,t156312_ok,t156313_ok]
  decide +kernel
def t119107 : CertTree := (.dual 10005 [(556,p 0x2a520e29062278e41862082102),(1111,p 0x13210710830f24420c2104)] [])
theorem t119107_ok : checkTreeNode 11 72 11 [1,6,8,0,0,2,3,0,9,4] [10] [] t119107 = true := by
  decide +kernel
def t119106 : CertTree := (.conflictDup 1 3 8 10)
theorem t119106_ok : checkTreeNode 11 72 11 [1,6,8,9,0,2,3,0,10,4] [] [] t119106 = true := by
  decide +kernel
def t119105 : CertTree := (.conflictDup 0 3 5 8)
theorem t119105_ok : checkTreeNode 11 72 11 [1,6,8,9,0,2,3,10,0,4] [] [] t119105 = true := by
  decide +kernel
def t119104 : CertTree := (.conflictDup 0 3 4 7)
theorem t119104_ok : checkTreeNode 11 72 11 [1,6,8,9,10,2,3,0,0,4] [] [] t119104 = true := by
  decide +kernel
def t119103 : CertTree := (.dual 9999 [(667,p 0x2aa94838941878e520528c2944),(666,p 0x1554a41c420c3c72902946),(1334,p 0x4a52)] [])
theorem t119103_ok : checkTreeNode 11 72 11 [1,6,8,9,0,2,3,0,0,4] [10] [] t119103 = true := by
  decide +kernel
def t119086 : CertTree := (.branch false t156284 [(2,t156285),(3,t156286),(6,t156287)])
theorem t119086_ok : checkTreeNode 11 72 11 [1,8,0,0,3,2,0,7,6,4] [] [] t119086 = true := by
  dsimp only [t119086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156284_ok,t156285_ok,t156286_ok,t156287_ok]
  decide +kernel
def t119085 : CertTree := (.branch false t156280 [(3,t156281),(6,t156282),(7,t156283)])
theorem t119085_ok : checkTreeNode 11 72 11 [1,8,7,0,3,2,0,0,6,4] [] [] t119085 = true := by
  dsimp only [t119085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156280_ok,t156281_ok,t156282_ok,t156283_ok]
  decide +kernel
def t119084 : CertTree := (.branch false t156276 [(2,t156277),(3,t156278),(6,t156279)])
theorem t119084_ok : checkTreeNode 11 72 11 [1,7,0,0,3,2,0,9,6,4] [] [] t119084 = true := by
  dsimp only [t119084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156276_ok,t156277_ok,t156278_ok,t156279_ok]
  decide +kernel
def t119083 : CertTree := (.branch false t156272 [(2,t156273),(6,t156274),(7,t156275)])
theorem t119083_ok : checkTreeNode 11 72 11 [1,7,0,9,3,2,0,0,6,4] [] [] t119083 = true := by
  dsimp only [t119083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156272_ok,t156273_ok,t156274_ok,t156275_ok]
  decide +kernel
def t119082 : CertTree := (.branch false t156268 [(3,t156269),(6,t156270),(7,t156271)])
theorem t119082_ok : checkTreeNode 11 72 11 [1,7,9,0,3,2,0,0,6,4] [] [] t119082 = true := by
  dsimp only [t119082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156268_ok,t156269_ok,t156270_ok,t156271_ok]
  decide +kernel
def t80678 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t80678_ok : checkTreeNode 11 72 10 [1,0,6,0,8,2,3,9,7,4] [] [] t80678 = true := by
  decide +kernel
def t80677 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t80677_ok : checkTreeNode 11 72 10 [1,0,6,9,8,2,3,0,7,4] [] [] t80677 = true := by
  decide +kernel
def t80676 : CertTree := (.conflictDup 0 2 4 6)
theorem t80676_ok : checkTreeNode 11 72 10 [1,9,6,0,8,2,3,0,7,4] [] [] t80676 = true := by
  decide +kernel
def t80675 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t80675_ok : checkTreeNode 11 72 10 [1,0,6,0,8,2,3,0,7,4] [9] [] t80675 = true := by
  decide +kernel
def t80674 : CertTree := (.conflictDup 2 4 5 8)
theorem t80674_ok : checkTreeNode 11 72 10 [1,0,6,8,0,2,3,9,7,4] [] [] t80674 = true := by
  decide +kernel
def t80673 : CertTree := (.conflictDup 4 6 8 10)
theorem t80673_ok : checkTreeNode 11 72 10 [1,0,6,8,9,2,3,0,7,4] [] [] t80673 = true := by
  decide +kernel
def t80672 : CertTree := (.advance 0 2 t119152)
theorem t80672_ok : checkTreeNode 11 72 10 [1,9,6,8,0,2,3,0,7,4] [] [] t80672 = true := by
  dsimp only [t80672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119152_ok]
  decide +kernel
def t80671 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t80671_ok : checkTreeNode 11 72 10 [1,0,6,8,0,2,3,0,7,4] [9] [] t80671 = true := by
  decide +kernel
def t80670 : CertTree := (.branch false t119148 [(3,t119149),(4,t119150),(7,t119151)])
theorem t80670_ok : checkTreeNode 11 72 10 [1,8,6,0,0,2,3,0,7,4] [] [] t80670 = true := by
  dsimp only [t80670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119148_ok,t119149_ok,t119150_ok,t119151_ok]
  decide +kernel
def t80669 : CertTree := (.conflictDup 6 8 8 10)
theorem t80669_ok : checkTreeNode 11 72 10 [1,0,6,7,0,2,3,9,8,4] [] [] t80669 = true := by
  decide +kernel
def t80668 : CertTree := (.dual 10002 [(714,p 0x2a520e2506162882),(715,p 0x152907122082)] [])
theorem t80668_ok : checkTreeNode 11 72 10 [1,0,6,7,9,2,3,0,8,4] [] [] t80668 = true := by
  decide +kernel
def t80667 : CertTree := (.advance 0 2 t119147)
theorem t80667_ok : checkTreeNode 11 72 10 [1,9,6,7,0,2,3,0,8,4] [] [] t80667 = true := by
  dsimp only [t80667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119147_ok]
  decide +kernel
def t80666 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t80666_ok : checkTreeNode 11 72 10 [1,0,6,7,0,2,3,0,8,4] [9] [] t80666 = true := by
  decide +kernel
def t80665 : CertTree := (.branch false t119143 [(4,t119144),(7,t119145),(8,t119146)])
theorem t80665_ok : checkTreeNode 11 72 10 [1,8,6,7,0,2,3,0,0,4] [] [] t80665 = true := by
  dsimp only [t80665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119143_ok,t119144_ok,t119145_ok,t119146_ok]
  decide +kernel
def t80664 : CertTree := (.conflictDup 1 3 8 10)
theorem t80664_ok : checkTreeNode 11 72 10 [1,7,6,0,0,2,3,0,9,4] [] [] t80664 = true := by
  decide +kernel
def t80663 : CertTree := (.conflictDup 0 3 5 8)
theorem t80663_ok : checkTreeNode 11 72 10 [1,7,6,0,0,2,3,9,0,4] [] [] t80663 = true := by
  decide +kernel
def t80662 : CertTree := (.conflictDup 0 3 4 7)
theorem t80662_ok : checkTreeNode 11 72 10 [1,7,6,0,9,2,3,0,0,4] [] [] t80662 = true := by
  decide +kernel
def t80661 : CertTree := (.branch false t119139 [(4,t119140),(7,t119141),(8,t119142)])
theorem t80661_ok : checkTreeNode 11 72 10 [1,7,6,9,0,2,3,0,0,4] [] [] t80661 = true := by
  dsimp only [t80661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119139_ok,t119140_ok,t119141_ok,t119142_ok]
  decide +kernel
def t80660 : CertTree := (.dual 10005 [(556,p 0xaaa520e29062278e41862082102),(1111,p 0x553210710830f24420c2104)] [])
theorem t80660_ok : checkTreeNode 11 72 10 [1,7,6,0,0,2,3,0,0,4] [9] [] t80660 = true := by
  decide +kernel
def t80659 : CertTree := (.conflictDup 6 8 8 10)
theorem t80659_ok : checkTreeNode 11 72 10 [1,6,0,0,0,2,3,9,8,4] [] [] t80659 = true := by
  decide +kernel
def t80658 : CertTree := (.branch false t119135 [(2,t119136),(3,t119137),(7,t119138)])
theorem t80658_ok : checkTreeNode 11 72 10 [1,6,0,0,9,2,3,0,8,4] [] [] t80658 = true := by
  dsimp only [t80658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119135_ok,t119136_ok,t119137_ok,t119138_ok]
  decide +kernel
def t80657 : CertTree := (.branch false t119131 [(2,t119132),(4,t119133),(7,t119134)])
theorem t80657_ok : checkTreeNode 11 72 10 [1,6,0,9,0,2,3,0,8,4] [] [] t80657 = true := by
  dsimp only [t80657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119131_ok,t119132_ok,t119133_ok,t119134_ok]
  decide +kernel
def t80656 : CertTree := (.branch false t119127 [(3,t119128),(4,t119129),(7,t119130)])
theorem t80656_ok : checkTreeNode 11 72 10 [1,6,9,0,0,2,3,0,8,4] [] [] t80656 = true := by
  dsimp only [t80656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119127_ok,t119128_ok,t119129_ok,t119130_ok]
  decide +kernel
def t80655 : CertTree := (.dual 8 [(1,p 0x54a41c420c3cd2c418820c2),(1,p 0x842069218c6)] [])
theorem t80655_ok : checkTreeNode 11 72 10 [1,6,0,0,0,2,3,0,8,4] [9] [] t80655 = true := by
  decide +kernel
def t80654 : CertTree := (.conflictDup 4 7 8 10)
theorem t80654_ok : checkTreeNode 11 72 10 [1,6,0,0,8,2,3,0,9,4] [] [] t80654 = true := by
  decide +kernel
def t80653 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29261492913c618830c2),(5,p 0x29291218c6)] [])
theorem t80653_ok : checkTreeNode 11 72 10 [1,6,0,0,8,2,3,9,0,4] [] [] t80653 = true := by
  decide +kernel
def t80652 : CertTree := (.dual 16 [(1,p 0x555290714830a41442083c718838c2),(1,p 0x2a890838841818c6),(4,p 0x4a52)] [])
theorem t80652_ok : checkTreeNode 11 72 10 [1,6,0,9,8,2,3,0,0,4] [] [] t80652 = true := by
  decide +kernel
def t80651 : CertTree := (.dual 10005 [(417,p 0x555290714830a41488e41872083902),(833,p 0x2a89083884182108),(2083,p 0x5484202108)] [])
theorem t80651_ok : checkTreeNode 11 72 10 [1,6,9,0,8,2,3,0,0,4] [] [] t80651 = true := by
  decide +kernel
def t80650 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t80650_ok : checkTreeNode 11 72 10 [1,6,0,0,8,2,3,0,0,4] [9] [] t80650 = true := by
  decide +kernel
def t80649 : CertTree := (.branch false t119123 [(2,t119124),(4,t119125),(7,t119126)])
theorem t80649_ok : checkTreeNode 11 72 10 [1,6,0,8,0,2,3,0,9,4] [] [] t80649 = true := by
  dsimp only [t80649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119123_ok,t119124_ok,t119125_ok,t119126_ok]
  decide +kernel
def t80648 : CertTree := (.branch false t119119 [(2,t119120),(4,t119121),(8,t119122)])
theorem t80648_ok : checkTreeNode 11 72 10 [1,6,0,8,0,2,3,9,0,4] [] [] t80648 = true := by
  dsimp only [t80648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119119_ok,t119120_ok,t119121_ok,t119122_ok]
  decide +kernel
def t80647 : CertTree := (.branch false t119115 [(2,t119116),(7,t119117),(8,t119118)])
theorem t80647_ok : checkTreeNode 11 72 10 [1,6,0,8,9,2,3,0,0,4] [] [] t80647 = true := by
  dsimp only [t80647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119115_ok,t119116_ok,t119117_ok,t119118_ok]
  decide +kernel
def t80646 : CertTree := (.branch false t119111 [(4,t119112),(7,t119113),(8,t119114)])
theorem t80646_ok : checkTreeNode 11 72 10 [1,6,9,8,0,2,3,0,0,4] [] [] t80646 = true := by
  dsimp only [t80646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119111_ok,t119112_ok,t119113_ok,t119114_ok]
  decide +kernel
def t80645 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t80645_ok : checkTreeNode 11 72 10 [1,6,0,8,0,2,3,0,0,4] [9] [] t80645 = true := by
  decide +kernel
def t80644 : CertTree := (.branch false t119107 [(3,t119108),(4,t119109),(7,t119110)])
theorem t80644_ok : checkTreeNode 11 72 10 [1,6,8,0,0,2,3,0,9,4] [] [] t80644 = true := by
  dsimp only [t80644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119107_ok,t119108_ok,t119109_ok,t119110_ok]
  decide +kernel
def t80643 : CertTree := (.conflictDup 1 3 5 8)
theorem t80643_ok : checkTreeNode 11 72 10 [1,6,8,0,0,2,3,9,0,4] [] [] t80643 = true := by
  decide +kernel
def t80642 : CertTree := (.conflictDup 1 3 4 7)
theorem t80642_ok : checkTreeNode 11 72 10 [1,6,8,0,9,2,3,0,0,4] [] [] t80642 = true := by
  decide +kernel
def t80641 : CertTree := (.branch false t119103 [(4,t119104),(7,t119105),(8,t119106)])
theorem t80641_ok : checkTreeNode 11 72 10 [1,6,8,9,0,2,3,0,0,4] [] [] t80641 = true := by
  dsimp only [t80641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119103_ok,t119104_ok,t119105_ok,t119106_ok]
  decide +kernel
def t80640 : CertTree := (.dual 10005 [(556,p 0xaaa520e29062278e41862082102),(1111,p 0x553210710830f24420c2104)] [])
theorem t80640_ok : checkTreeNode 11 72 10 [1,6,8,0,0,2,3,0,0,4] [9] [] t80640 = true := by
  decide +kernel
def t80622 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t80622_ok : checkTreeNode 11 72 10 [1,0,8,0,3,2,9,7,6,4] [] [] t80622 = true := by
  decide +kernel
def t80621 : CertTree := (.conflictDup 2 4 7 10)
theorem t80621_ok : checkTreeNode 11 72 10 [1,0,8,9,3,2,0,7,6,4] [] [] t80621 = true := by
  decide +kernel
def t80620 : CertTree := (.conflictDup 0 2 8 10)
theorem t80620_ok : checkTreeNode 11 72 10 [1,9,8,0,3,2,0,7,6,4] [] [] t80620 = true := by
  decide +kernel
def t80619 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80619_ok : checkTreeNode 11 72 10 [1,0,8,0,3,2,0,7,6,4] [9] [] t80619 = true := by
  decide +kernel
def t80618 : CertTree := (.advance 8 10 t119086)
theorem t80618_ok : checkTreeNode 11 72 10 [1,8,0,0,3,2,0,7,6,4] [] [] t80618 = true := by
  dsimp only [t80618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119086_ok]
  decide +kernel
def t80617 : CertTree := (.conflictDup 4 7 7 9)
theorem t80617_ok : checkTreeNode 11 72 10 [1,0,7,0,3,2,9,8,6,4] [] [] t80617 = true := by
  decide +kernel
def t80616 : CertTree := (.conflictDup 3 6 7 9)
theorem t80616_ok : checkTreeNode 11 72 10 [1,0,7,9,3,2,0,8,6,4] [] [] t80616 = true := by
  decide +kernel
def t80615 : CertTree := (.conflictDup 0 2 8 10)
theorem t80615_ok : checkTreeNode 11 72 10 [1,9,7,0,3,2,0,8,6,4] [] [] t80615 = true := by
  decide +kernel
def t80614 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t80614_ok : checkTreeNode 11 72 10 [1,0,7,0,3,2,0,8,6,4] [9] [] t80614 = true := by
  decide +kernel
def t80613 : CertTree := (.advance 8 10 t119085)
theorem t80613_ok : checkTreeNode 11 72 10 [1,8,7,0,3,2,0,0,6,4] [] [] t80613 = true := by
  dsimp only [t80613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119085_ok]
  decide +kernel
def t80612 : CertTree := (.advance 8 10 t119084)
theorem t80612_ok : checkTreeNode 11 72 10 [1,7,0,0,3,2,0,9,6,4] [] [] t80612 = true := by
  dsimp only [t80612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119084_ok]
  decide +kernel
def t80611 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t80611_ok : checkTreeNode 11 72 10 [1,7,0,0,3,2,9,0,6,4] [] [] t80611 = true := by
  decide +kernel
def t80610 : CertTree := (.advance 8 10 t119083)
theorem t80610_ok : checkTreeNode 11 72 10 [1,7,0,9,3,2,0,0,6,4] [] [] t80610 = true := by
  dsimp only [t80610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119083_ok]
  decide +kernel
def t80609 : CertTree := (.advance 8 10 t119082)
theorem t80609_ok : checkTreeNode 11 72 10 [1,7,9,0,3,2,0,0,6,4] [] [] t80609 = true := by
  dsimp only [t80609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119082_ok]
  decide +kernel
def t80608 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t80608_ok : checkTreeNode 11 72 10 [1,7,0,0,3,2,0,0,6,4] [9] [] t80608 = true := by
  decide +kernel
def t46984 : CertTree := (.conflictDup 6 8 8 10)
theorem t46984_ok : checkTreeNode 11 72 9 [1,0,6,0,0,2,3,8,7,4] [] [] t46984 = true := by
  decide +kernel
def t46983 : CertTree := (.branch false t80675 [(1,t80676),(3,t80677),(7,t80678)])
theorem t46983_ok : checkTreeNode 11 72 9 [1,0,6,0,8,2,3,0,7,4] [] [] t46983 = true := by
  dsimp only [t46983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80675_ok,t80676_ok,t80677_ok,t80678_ok]
  decide +kernel
def t46982 : CertTree := (.branch false t80671 [(1,t80672),(4,t80673),(7,t80674)])
theorem t46982_ok : checkTreeNode 11 72 9 [1,0,6,8,0,2,3,0,7,4] [] [] t46982 = true := by
  dsimp only [t46982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80671_ok,t80672_ok,t80673_ok,t80674_ok]
  decide +kernel
def t46981 : CertTree := (.advance 0 2 t80670)
theorem t46981_ok : checkTreeNode 11 72 9 [1,8,6,0,0,2,3,0,7,4] [] [] t46981 = true := by
  dsimp only [t46981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80670_ok]
  decide +kernel
def t46980 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd1883122082),(1,p 0x4a103c910830e1882)] [])
theorem t46980_ok : checkTreeNode 11 72 9 [1,0,6,0,0,2,3,0,7,4] [8] [] t46980 = true := by
  decide +kernel
def t46979 : CertTree := (.conflictDup 4 7 8 10)
theorem t46979_ok : checkTreeNode 11 72 9 [1,0,6,0,7,2,3,0,8,4] [] [] t46979 = true := by
  decide +kernel
def t46978 : CertTree := (.dual 40 [(2,p 0x54a4a0524e29261492911c831a3082),(5,p 0x2a525014840e1882)] [])
theorem t46978_ok : checkTreeNode 11 72 9 [1,0,6,0,7,2,3,8,0,4] [] [] t46978 = true := by
  decide +kernel
def t46977 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t46977_ok : checkTreeNode 11 72 9 [1,0,6,8,7,2,3,0,0,4] [] [] t46977 = true := by
  decide +kernel
def t46976 : CertTree := (.conflictDup 0 2 4 6)
theorem t46976_ok : checkTreeNode 11 72 9 [1,8,6,0,7,2,3,0,0,4] [] [] t46976 = true := by
  decide +kernel
def t46975 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t46975_ok : checkTreeNode 11 72 9 [1,0,6,0,7,2,3,0,0,4] [8] [] t46975 = true := by
  decide +kernel
def t46974 : CertTree := (.branch false t80666 [(1,t80667),(4,t80668),(7,t80669)])
theorem t46974_ok : checkTreeNode 11 72 9 [1,0,6,7,0,2,3,0,8,4] [] [] t46974 = true := by
  dsimp only [t46974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80666_ok,t80667_ok,t80668_ok,t80669_ok]
  decide +kernel
def t46973 : CertTree := (.conflictDup 2 4 5 8)
theorem t46973_ok : checkTreeNode 11 72 9 [1,0,6,7,0,2,3,8,0,4] [] [] t46973 = true := by
  decide +kernel
def t46972 : CertTree := (.conflictDup 2 4 4 7)
theorem t46972_ok : checkTreeNode 11 72 9 [1,0,6,7,8,2,3,0,0,4] [] [] t46972 = true := by
  decide +kernel
def t46971 : CertTree := (.advance 0 2 t80665)
theorem t46971_ok : checkTreeNode 11 72 9 [1,8,6,7,0,2,3,0,0,4] [] [] t46971 = true := by
  dsimp only [t46971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80665_ok]
  decide +kernel
def t46970 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t46970_ok : checkTreeNode 11 72 9 [1,0,6,7,0,2,3,0,0,4] [8] [] t46970 = true := by
  decide +kernel
def t46969 : CertTree := (.branch false t80660 [(3,t80661),(4,t80662),(7,t80663),(8,t80664)])
theorem t46969_ok : checkTreeNode 11 72 9 [1,7,6,0,0,2,3,0,0,4] [] [] t46969 = true := by
  dsimp only [t46969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80660_ok,t80661_ok,t80662_ok,t80663_ok,t80664_ok]
  decide +kernel
def t46968 : CertTree := (.branch false t80655 [(2,t80656),(3,t80657),(4,t80658),(7,t80659)])
theorem t46968_ok : checkTreeNode 11 72 9 [1,6,0,0,0,2,3,0,8,4] [] [] t46968 = true := by
  dsimp only [t46968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80655_ok,t80656_ok,t80657_ok,t80658_ok,t80659_ok]
  decide +kernel
def t46967 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c44f2c418820c2)] [])
theorem t46967_ok : checkTreeNode 11 72 9 [1,6,0,0,0,2,3,8,0,4] [] [] t46967 = true := by
  decide +kernel
def t46966 : CertTree := (.branch false t80650 [(2,t80651),(3,t80652),(7,t80653),(8,t80654)])
theorem t46966_ok : checkTreeNode 11 72 9 [1,6,0,0,8,2,3,0,0,4] [] [] t46966 = true := by
  dsimp only [t46966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80650_ok,t80651_ok,t80652_ok,t80653_ok,t80654_ok]
  decide +kernel
def t46965 : CertTree := (.branch false t80645 [(2,t80646),(4,t80647),(7,t80648),(8,t80649)])
theorem t46965_ok : checkTreeNode 11 72 9 [1,6,0,8,0,2,3,0,0,4] [] [] t46965 = true := by
  dsimp only [t46965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80645_ok,t80646_ok,t80647_ok,t80648_ok,t80649_ok]
  decide +kernel
def t46964 : CertTree := (.branch false t80640 [(3,t80641),(4,t80642),(7,t80643),(8,t80644)])
theorem t46964_ok : checkTreeNode 11 72 9 [1,6,8,0,0,2,3,0,0,4] [] [] t46964 = true := by
  dsimp only [t46964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80640_ok,t80641_ok,t80642_ok,t80643_ok,t80644_ok]
  decide +kernel
def t46963 : CertTree := (.dual 8 [(1,p 0x1554a41c420c3cd2c418820c2),(1,p 0x54842069218c6)] [])
theorem t46963_ok : checkTreeNode 11 72 9 [1,6,0,0,0,2,3,0,0,4] [8] [] t46963 = true := by
  decide +kernel
def t46930 : CertTree := (.conflictDup 5 7 8 10)
theorem t46930_ok : checkTreeNode 11 72 9 [1,0,0,0,3,2,8,7,6,4] [] [] t46930 = true := by
  decide +kernel
def t46929 : CertTree := (.conflictDup 3 6 7 9)
theorem t46929_ok : checkTreeNode 11 72 9 [1,0,0,8,3,2,0,7,6,4] [] [] t46929 = true := by
  decide +kernel
def t46928 : CertTree := (.branch false t80619 [(1,t80620),(3,t80621),(6,t80622)])
theorem t46928_ok : checkTreeNode 11 72 9 [1,0,8,0,3,2,0,7,6,4] [] [] t46928 = true := by
  dsimp only [t46928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80619_ok,t80620_ok,t80621_ok,t80622_ok]
  decide +kernel
def t46927 : CertTree := (.advance 0 2 t80618)
theorem t46927_ok : checkTreeNode 11 72 9 [1,8,0,0,3,2,0,7,6,4] [] [] t46927 = true := by
  dsimp only [t46927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80618_ok]
  decide +kernel
def t46926 : CertTree := (.dual 10005 [(556,p 0x2a51cc28e51e69a3082),(555,p 0x1e39cc1ce51a38e1882),(556,p 0xf1ce61638e1882)] [])
theorem t46926_ok : checkTreeNode 11 72 9 [1,0,0,0,3,2,0,7,6,4] [8] [] t46926 = true := by
  decide +kernel
def t46925 : CertTree := (.branch false t80614 [(1,t80615),(3,t80616),(6,t80617)])
theorem t46925_ok : checkTreeNode 11 72 9 [1,0,7,0,3,2,0,8,6,4] [] [] t46925 = true := by
  dsimp only [t46925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80614_ok,t80615_ok,t80616_ok,t80617_ok]
  decide +kernel
def t46924 : CertTree := (.conflictDup 5 7 8 10)
theorem t46924_ok : checkTreeNode 11 72 9 [1,0,7,0,3,2,8,0,6,4] [] [] t46924 = true := by
  decide +kernel
def t46923 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t46923_ok : checkTreeNode 11 72 9 [1,0,7,8,3,2,0,0,6,4] [] [] t46923 = true := by
  decide +kernel
def t46922 : CertTree := (.advance 0 2 t80613)
theorem t46922_ok : checkTreeNode 11 72 9 [1,8,7,0,3,2,0,0,6,4] [] [] t46922 = true := by
  dsimp only [t46922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80613_ok]
  decide +kernel
def t46921 : CertTree := (.dual 4 [(1,p 0x5511ce60e728b14830e1882)] [])
theorem t46921_ok : checkTreeNode 11 72 9 [1,0,7,0,3,2,0,0,6,4] [8] [] t46921 = true := by
  decide +kernel
def t46920 : CertTree := (.branch false t80608 [(2,t80609),(3,t80610),(6,t80611),(7,t80612)])
theorem t46920_ok : checkTreeNode 11 72 9 [1,7,0,0,3,2,0,0,6,4] [] [] t46920 = true := by
  dsimp only [t46920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80608_ok,t80609_ok,t80610_ok,t80611_ok,t80612_ok]
  decide +kernel
def t23480 : CertTree := (.branch false t46980 [(1,t46981),(3,t46982),(4,t46983),(7,t46984)])
theorem t23480_ok : checkTreeNode 11 72 8 [1,0,6,0,0,2,3,0,7,4] [] [] t23480 = true := by
  dsimp only [t23480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46980_ok,t46981_ok,t46982_ok,t46983_ok,t46984_ok]
  decide +kernel
def t23479 : CertTree := (.dual 5001 [(469,p 0xa94940a49c524c44f1883122082),(156,p 0xa94940a49c524c44b1083122082)] [])
theorem t23479_ok : checkTreeNode 11 72 8 [1,0,6,0,0,2,3,7,0,4] [] [] t23479 = true := by
  decide +kernel
def t23478 : CertTree := (.branch false t46975 [(1,t46976),(3,t46977),(7,t46978),(8,t46979)])
theorem t23478_ok : checkTreeNode 11 72 8 [1,0,6,0,7,2,3,0,0,4] [] [] t23478 = true := by
  dsimp only [t23478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46975_ok,t46976_ok,t46977_ok,t46978_ok,t46979_ok]
  decide +kernel
def t23477 : CertTree := (.branch false t46970 [(1,t46971),(4,t46972),(7,t46973),(8,t46974)])
theorem t23477_ok : checkTreeNode 11 72 8 [1,0,6,7,0,2,3,0,0,4] [] [] t23477 = true := by
  dsimp only [t23477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46970_ok,t46971_ok,t46972_ok,t46973_ok,t46974_ok]
  decide +kernel
def t23476 : CertTree := (.advance 0 2 t46969)
theorem t23476_ok : checkTreeNode 11 72 8 [1,7,6,0,0,2,3,0,0,4] [] [] t23476 = true := by
  dsimp only [t23476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46969_ok]
  decide +kernel
def t23475 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t23475_ok : checkTreeNode 11 72 8 [1,0,6,0,0,2,3,0,0,4] [7] [] t23475 = true := by
  decide +kernel
def t23474 : CertTree := (.branch false t46963 [(2,t46964),(3,t46965),(4,t46966),(7,t46967),(8,t46968)])
theorem t23474_ok : checkTreeNode 11 72 8 [1,6,0,0,0,2,3,0,0,4] [] [] t23474 = true := by
  dsimp only [t23474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46963_ok,t46964_ok,t46965_ok,t46966_ok,t46967_ok,t46968_ok]
  decide +kernel
def t23448 : CertTree := (.branch false t46926 [(1,t46927),(2,t46928),(3,t46929),(6,t46930)])
theorem t23448_ok : checkTreeNode 11 72 8 [1,0,0,0,3,2,0,7,6,4] [] [] t23448 = true := by
  dsimp only [t23448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46926_ok,t46927_ok,t46928_ok,t46929_ok,t46930_ok]
  decide +kernel
def t23447 : CertTree := (.dual 10001 [(313,p 0x54a41c520c29052679a3082),(312,p 0x54a41c520c29051e79a3082),(312,p 0x21081638a1082),(1563,p 0x842038a1082)] [])
theorem t23447_ok : checkTreeNode 11 72 8 [1,0,0,0,3,2,7,0,6,4] [] [] t23447 = true := by
  decide +kernel
def t23446 : CertTree := (.conflictDup 3 5 8 10)
theorem t23446_ok : checkTreeNode 11 72 8 [1,0,0,7,3,2,0,0,6,4] [] [] t23446 = true := by
  decide +kernel
def t23445 : CertTree := (.branch false t46921 [(1,t46922),(3,t46923),(6,t46924),(7,t46925)])
theorem t23445_ok : checkTreeNode 11 72 8 [1,0,7,0,3,2,0,0,6,4] [] [] t23445 = true := by
  dsimp only [t23445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46921_ok,t46922_ok,t46923_ok,t46924_ok,t46925_ok]
  decide +kernel
def t23444 : CertTree := (.advance 0 2 t46920)
theorem t23444_ok : checkTreeNode 11 72 8 [1,7,0,0,3,2,0,0,6,4] [] [] t23444 = true := by
  dsimp only [t23444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46920_ok]
  decide +kernel
def t23443 : CertTree := (.dual 10005 [(556,p 0xaaa51cc28e51e69a3082),(555,p 0xa9e39cc1ce51a38e1882),(556,p 0x54f1ce61638e1882)] [])
theorem t23443_ok : checkTreeNode 11 72 8 [1,0,0,0,3,2,0,0,6,4] [7] [] t23443 = true := by
  decide +kernel
def t9152 : CertTree := (.branch false t23475 [(1,t23476),(3,t23477),(4,t23478),(7,t23479),(8,t23480)])
theorem t9152_ok : checkTreeNode 11 72 7 [1,0,6,0,0,2,3,0,0,4] [] [] t9152 = true := by
  dsimp only [t9152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23475_ok,t23476_ok,t23477_ok,t23478_ok,t23479_ok,t23480_ok]
  decide +kernel
def t9151 : CertTree := (.advance 0 2 t23474)
theorem t9151_ok : checkTreeNode 11 72 7 [1,6,0,0,0,2,3,0,0,4] [] [] t9151 = true := by
  dsimp only [t9151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23474_ok]
  decide +kernel
def t9150 : CertTree := (.dual 30 [(1,p 0x2aa94838a41889e6962882),(2,p 0x2aa94838841879a5922082),(2,p 0x54a42069638e1882),(1,p 0x14948b10840a1082)] [])
theorem t9150_ok : checkTreeNode 11 72 7 [1,0,0,0,0,2,3,0,0,4] [6] [] t9150 = true := by
  decide +kernel
def t9135 : CertTree := (.branch false t23443 [(1,t23444),(2,t23445),(3,t23446),(6,t23447),(7,t23448)])
theorem t9135_ok : checkTreeNode 11 72 7 [1,0,0,0,3,2,0,0,6,4] [] [] t9135 = true := by
  dsimp only [t9135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23443_ok,t23444_ok,t23445_ok,t23446_ok,t23447_ok,t23448_ok]
  decide +kernel
end Pure11L72
