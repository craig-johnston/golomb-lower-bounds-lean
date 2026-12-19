import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209616 : CertTree := (.conflictDup 3 5 7 10)
theorem t209616_ok : checkTreeNode 11 72 14 [1,8,7,11,12,2,3,13,4,6] [] [] t209616 = true := by
  decide +kernel
def t209615 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t209615_ok : checkTreeNode 11 72 14 [1,8,7,11,12,2,3,0,4,6] [13] [] t209615 = true := by
  decide +kernel
def t209614 : CertTree := (.conflictDup 3 6 7 10)
theorem t209614_ok : checkTreeNode 11 72 14 [1,7,11,9,12,2,3,13,4,6] [] [] t209614 = true := by
  decide +kernel
def t209613 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t209613_ok : checkTreeNode 11 72 14 [1,7,11,9,12,2,3,0,4,6] [13] [] t209613 = true := by
  decide +kernel
def t187301 : CertTree := (.conflictDup 4 7 7 9)
theorem t187301_ok : checkTreeNode 11 72 13 [1,8,0,7,11,2,3,12,4,6] [] [] t187301 = true := by
  decide +kernel
def t187300 : CertTree := (.conflictDup 1 3 3 6)
theorem t187300_ok : checkTreeNode 11 72 13 [1,8,12,7,11,2,3,0,4,6] [] [] t187300 = true := by
  decide +kernel
def t187299 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t187299_ok : checkTreeNode 11 72 13 [1,8,0,7,11,2,3,0,4,6] [12] [] t187299 = true := by
  decide +kernel
def t187298 : CertTree := (.conflictDup 1 3 6 9)
theorem t187298_ok : checkTreeNode 11 72 13 [1,8,11,7,0,2,3,12,4,6] [] [] t187298 = true := by
  decide +kernel
def t187297 : CertTree := (.conflictDup 1 3 3 5)
theorem t187297_ok : checkTreeNode 11 72 13 [1,8,11,7,12,2,3,0,4,6] [] [] t187297 = true := by
  decide +kernel
def t187296 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t187296_ok : checkTreeNode 11 72 13 [1,8,11,7,0,2,3,0,4,6] [12] [] t187296 = true := by
  decide +kernel
def t187295 : CertTree := (.conflictDup 0 3 7 9)
theorem t187295_ok : checkTreeNode 11 72 13 [1,8,7,11,0,2,3,12,4,6] [] [] t187295 = true := by
  decide +kernel
def t187294 : CertTree := (.branch false t209615 [(7,t209616)])
theorem t187294_ok : checkTreeNode 11 72 13 [1,8,7,11,12,2,3,0,4,6] [] [] t187294 = true := by
  dsimp only [t187294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209615_ok,t209616_ok]
  decide +kernel
def t187293 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t187293_ok : checkTreeNode 11 72 13 [1,8,7,11,0,2,3,0,4,6] [12] [] t187293 = true := by
  decide +kernel
def t187292 : CertTree := (.conflictDup 3 6 7 10)
theorem t187292_ok : checkTreeNode 11 72 13 [1,7,0,9,11,2,3,12,4,6] [] [] t187292 = true := by
  decide +kernel
def t187291 : CertTree := (.conflictDup 0 3 3 5)
theorem t187291_ok : checkTreeNode 11 72 13 [1,7,12,9,11,2,3,0,4,6] [] [] t187291 = true := by
  decide +kernel
def t187290 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t187290_ok : checkTreeNode 11 72 13 [1,7,0,9,11,2,3,0,4,6] [12] [] t187290 = true := by
  decide +kernel
def t187289 : CertTree := (.conflictDup 0 3 6 9)
theorem t187289_ok : checkTreeNode 11 72 13 [1,7,11,9,0,2,3,12,4,6] [] [] t187289 = true := by
  decide +kernel
def t187288 : CertTree := (.branch false t209613 [(7,t209614)])
theorem t187288_ok : checkTreeNode 11 72 13 [1,7,11,9,12,2,3,0,4,6] [] [] t187288 = true := by
  dsimp only [t187288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209613_ok,t209614_ok]
  decide +kernel
def t187287 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t187287_ok : checkTreeNode 11 72 13 [1,7,11,9,0,2,3,0,4,6] [12] [] t187287 = true := by
  decide +kernel
def t187286 : CertTree := (.conflictDup 1 3 7 9)
theorem t187286_ok : checkTreeNode 11 72 13 [1,7,9,11,0,2,3,12,4,6] [] [] t187286 = true := by
  decide +kernel
def t187285 : CertTree := (.conflictDup 0 3 4 7)
theorem t187285_ok : checkTreeNode 11 72 13 [1,7,9,11,12,2,3,0,4,6] [] [] t187285 = true := by
  decide +kernel
def t187284 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t187284_ok : checkTreeNode 11 72 13 [1,7,9,11,0,2,3,0,4,6] [12] [] t187284 = true := by
  decide +kernel
def t187283 : CertTree := (.conflictDup 2 4 7 9)
theorem t187283_ok : checkTreeNode 11 72 13 [1,8,6,10,0,2,3,12,4,7] [] [] t187283 = true := by
  decide +kernel
def t187282 : CertTree := (.conflictDup 1 3 4 6)
theorem t187282_ok : checkTreeNode 11 72 13 [1,8,6,10,12,2,3,0,4,7] [] [] t187282 = true := by
  decide +kernel
def t187281 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t187281_ok : checkTreeNode 11 72 13 [1,8,6,10,0,2,3,0,4,7] [12] [] t187281 = true := by
  decide +kernel
def t156310 : CertTree := (.dual 11 [(1,p 0x1e39482c418820c2),(1,p 0xd18a41220c4)] [])
theorem t156310_ok : checkTreeNode 11 72 12 [1,8,0,7,0,2,3,11,4,6] [] [] t156310 = true := by
  decide +kernel
def t156309 : CertTree := (.branch false t187299 [(2,t187300),(7,t187301)])
theorem t156309_ok : checkTreeNode 11 72 12 [1,8,0,7,11,2,3,0,4,6] [] [] t156309 = true := by
  dsimp only [t156309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187299_ok,t187300_ok,t187301_ok]
  decide +kernel
def t156308 : CertTree := (.branch false t187296 [(4,t187297),(7,t187298)])
theorem t156308_ok : checkTreeNode 11 72 12 [1,8,11,7,0,2,3,0,4,6] [] [] t156308 = true := by
  dsimp only [t156308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187296_ok,t187297_ok,t187298_ok]
  decide +kernel
def t156307 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t156307_ok : checkTreeNode 11 72 12 [1,8,0,7,0,2,3,0,4,6] [11] [] t156307 = true := by
  decide +kernel
def t156306 : CertTree := (.conflictDup 1 3 7 9)
theorem t156306_ok : checkTreeNode 11 72 12 [1,8,7,0,0,2,3,11,4,6] [] [] t156306 = true := by
  decide +kernel
def t156305 : CertTree := (.conflictDup 0 3 4 7)
theorem t156305_ok : checkTreeNode 11 72 12 [1,8,7,0,11,2,3,0,4,6] [] [] t156305 = true := by
  decide +kernel
def t156304 : CertTree := (.branch false t187293 [(4,t187294),(7,t187295)])
theorem t156304_ok : checkTreeNode 11 72 12 [1,8,7,11,0,2,3,0,4,6] [] [] t156304 = true := by
  dsimp only [t156304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187293_ok,t187294_ok,t187295_ok]
  decide +kernel
def t156303 : CertTree := (.dual 10005 [(556,p 0x2a520e29062278e41862082102),(1111,p 0x13210710830f24420c2104)] [])
theorem t156303_ok : checkTreeNode 11 72 12 [1,8,7,0,0,2,3,0,4,6] [11] [] t156303 = true := by
  decide +kernel
def t156302 : CertTree := (.dual 9998 [(256,p 0x2639482c518820c2),(1026,p 0x1e31482c418820c2),(256,p 0x1e29481c318818c2),(257,p 0x294a)] [])
theorem t156302_ok : checkTreeNode 11 72 12 [1,7,0,9,0,2,3,11,4,6] [] [] t156302 = true := by
  decide +kernel
def t156301 : CertTree := (.branch false t187290 [(2,t187291),(7,t187292)])
theorem t156301_ok : checkTreeNode 11 72 12 [1,7,0,9,11,2,3,0,4,6] [] [] t156301 = true := by
  dsimp only [t156301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187290_ok,t187291_ok,t187292_ok]
  decide +kernel
def t156300 : CertTree := (.branch false t187287 [(4,t187288),(7,t187289)])
theorem t156300_ok : checkTreeNode 11 72 12 [1,7,11,9,0,2,3,0,4,6] [] [] t156300 = true := by
  dsimp only [t156300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187287_ok,t187288_ok,t187289_ok]
  decide +kernel
def t156299 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t156299_ok : checkTreeNode 11 72 12 [1,7,0,9,0,2,3,0,4,6] [11] [] t156299 = true := by
  decide +kernel
def t156298 : CertTree := (.conflictDup 1 3 5 8)
theorem t156298_ok : checkTreeNode 11 72 12 [1,7,9,0,0,2,3,11,4,6] [] [] t156298 = true := by
  decide +kernel
def t156297 : CertTree := (.conflictDup 1 3 4 7)
theorem t156297_ok : checkTreeNode 11 72 12 [1,7,9,0,11,2,3,0,4,6] [] [] t156297 = true := by
  decide +kernel
def t156296 : CertTree := (.branch false t187284 [(4,t187285),(7,t187286)])
theorem t156296_ok : checkTreeNode 11 72 12 [1,7,9,11,0,2,3,0,4,6] [] [] t156296 = true := by
  dsimp only [t156296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187284_ok,t187285_ok,t187286_ok]
  decide +kernel
def t156295 : CertTree := (.dual 10005 [(556,p 0x2a520e29062278e41862082102),(1111,p 0x13210710830f24420c2104)] [])
theorem t156295_ok : checkTreeNode 11 72 12 [1,7,9,0,0,2,3,0,4,6] [11] [] t156295 = true := by
  decide +kernel
def t156294 : CertTree := (.branch false t187281 [(4,t187282),(7,t187283)])
theorem t156294_ok : checkTreeNode 11 72 12 [1,8,6,10,0,2,3,0,4,7] [] [] t156294 = true := by
  dsimp only [t156294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187281_ok,t187282_ok,t187283_ok]
  decide +kernel
def t156293 : CertTree := (.conflictDup 0 4 6 10)
theorem t156293_ok : checkTreeNode 11 72 12 [1,6,10,9,0,2,3,11,4,8] [] [] t156293 = true := by
  decide +kernel
def t156292 : CertTree := (.conflictDup 1 3 4 7)
theorem t156292_ok : checkTreeNode 11 72 12 [1,6,10,9,11,2,3,0,4,8] [] [] t156292 = true := by
  decide +kernel
def t156291 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t156291_ok : checkTreeNode 11 72 12 [1,6,10,9,0,2,3,0,4,8] [11] [] t156291 = true := by
  decide +kernel
def t156290 : CertTree := (.conflictDup 1 3 7 9)
theorem t156290_ok : checkTreeNode 11 72 12 [1,6,9,10,0,2,3,11,4,8] [] [] t156290 = true := by
  decide +kernel
def t156289 : CertTree := (.conflictDup 0 3 4 7)
theorem t156289_ok : checkTreeNode 11 72 12 [1,6,9,10,11,2,3,0,4,8] [] [] t156289 = true := by
  decide +kernel
def t156288 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t156288_ok : checkTreeNode 11 72 12 [1,6,9,10,0,2,3,0,4,8] [11] [] t156288 = true := by
  decide +kernel
def t119102 : CertTree := (.branch false t156307 [(2,t156308),(4,t156309),(7,t156310)])
theorem t119102_ok : checkTreeNode 11 72 11 [1,8,0,7,0,2,3,0,4,6] [] [] t119102 = true := by
  dsimp only [t119102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156307_ok,t156308_ok,t156309_ok,t156310_ok]
  decide +kernel
def t119101 : CertTree := (.branch false t156303 [(3,t156304),(4,t156305),(7,t156306)])
theorem t119101_ok : checkTreeNode 11 72 11 [1,8,7,0,0,2,3,0,4,6] [] [] t119101 = true := by
  dsimp only [t119101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156303_ok,t156304_ok,t156305_ok,t156306_ok]
  decide +kernel
def t119100 : CertTree := (.branch false t156299 [(2,t156300),(4,t156301),(7,t156302)])
theorem t119100_ok : checkTreeNode 11 72 11 [1,7,0,9,0,2,3,0,4,6] [] [] t119100 = true := by
  dsimp only [t119100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156299_ok,t156300_ok,t156301_ok,t156302_ok]
  decide +kernel
def t119099 : CertTree := (.branch false t156295 [(3,t156296),(4,t156297),(7,t156298)])
theorem t119099_ok : checkTreeNode 11 72 11 [1,7,9,0,0,2,3,0,4,6] [] [] t119099 = true := by
  dsimp only [t119099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156295_ok,t156296_ok,t156297_ok,t156298_ok]
  decide +kernel
def t119098 : CertTree := (.conflictDup 1 3 7 9)
theorem t119098_ok : checkTreeNode 11 72 11 [1,8,6,0,0,2,3,10,4,7] [] [] t119098 = true := by
  decide +kernel
def t119097 : CertTree := (.conflictDup 0 3 4 7)
theorem t119097_ok : checkTreeNode 11 72 11 [1,8,6,0,10,2,3,0,4,7] [] [] t119097 = true := by
  decide +kernel
def t119096 : CertTree := (.advance 8 10 t156294)
theorem t119096_ok : checkTreeNode 11 72 11 [1,8,6,10,0,2,3,0,4,7] [] [] t119096 = true := by
  dsimp only [t119096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156294_ok]
  decide +kernel
def t119095 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t119095_ok : checkTreeNode 11 72 11 [1,8,6,0,0,2,3,0,4,7] [10] [] t119095 = true := by
  decide +kernel
def t119094 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t119094_ok : checkTreeNode 11 72 11 [1,6,0,9,0,2,3,10,4,8] [] [] t119094 = true := by
  decide +kernel
def t119093 : CertTree := (.conflictDup 4 6 8 10)
theorem t119093_ok : checkTreeNode 11 72 11 [1,6,0,9,10,2,3,0,4,8] [] [] t119093 = true := by
  decide +kernel
def t119092 : CertTree := (.branch false t156291 [(4,t156292),(7,t156293)])
theorem t119092_ok : checkTreeNode 11 72 11 [1,6,10,9,0,2,3,0,4,8] [] [] t119092 = true := by
  dsimp only [t119092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156291_ok,t156292_ok,t156293_ok]
  decide +kernel
def t119091 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t119091_ok : checkTreeNode 11 72 11 [1,6,0,9,0,2,3,0,4,8] [10] [] t119091 = true := by
  decide +kernel
def t119090 : CertTree := (.conflictDup 1 3 5 8)
theorem t119090_ok : checkTreeNode 11 72 11 [1,6,9,0,0,2,3,10,4,8] [] [] t119090 = true := by
  decide +kernel
def t119089 : CertTree := (.conflictDup 4 6 8 10)
theorem t119089_ok : checkTreeNode 11 72 11 [1,6,9,0,10,2,3,0,4,8] [] [] t119089 = true := by
  decide +kernel
def t119088 : CertTree := (.branch false t156288 [(4,t156289),(7,t156290)])
theorem t119088_ok : checkTreeNode 11 72 11 [1,6,9,10,0,2,3,0,4,8] [] [] t119088 = true := by
  dsimp only [t119088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156288_ok,t156289_ok,t156290_ok]
  decide +kernel
def t119087 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t119087_ok : checkTreeNode 11 72 11 [1,6,9,0,0,2,3,0,4,8] [10] [] t119087 = true := by
  decide +kernel
def t80639 : CertTree := (.advance 8 10 t119102)
theorem t80639_ok : checkTreeNode 11 72 10 [1,8,0,7,0,2,3,0,4,6] [] [] t80639 = true := by
  dsimp only [t80639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119102_ok]
  decide +kernel
def t80638 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t80638_ok : checkTreeNode 11 72 10 [1,0,7,8,0,2,3,9,4,6] [] [] t80638 = true := by
  decide +kernel
def t80637 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t80637_ok : checkTreeNode 11 72 10 [1,0,7,8,9,2,3,0,4,6] [] [] t80637 = true := by
  decide +kernel
def t80636 : CertTree := (.conflictDup 0 2 8 10)
theorem t80636_ok : checkTreeNode 11 72 10 [1,9,7,8,0,2,3,0,4,6] [] [] t80636 = true := by
  decide +kernel
def t80635 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t80635_ok : checkTreeNode 11 72 10 [1,0,7,8,0,2,3,0,4,6] [9] [] t80635 = true := by
  decide +kernel
def t80634 : CertTree := (.advance 8 10 t119101)
theorem t80634_ok : checkTreeNode 11 72 10 [1,8,7,0,0,2,3,0,4,6] [] [] t80634 = true := by
  dsimp only [t80634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119101_ok]
  decide +kernel
def t80633 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t80633_ok : checkTreeNode 11 72 10 [1,7,0,0,0,2,3,9,4,6] [] [] t80633 = true := by
  decide +kernel
def t80632 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t80632_ok : checkTreeNode 11 72 10 [1,7,0,0,9,2,3,0,4,6] [] [] t80632 = true := by
  decide +kernel
def t80631 : CertTree := (.advance 8 10 t119100)
theorem t80631_ok : checkTreeNode 11 72 10 [1,7,0,9,0,2,3,0,4,6] [] [] t80631 = true := by
  dsimp only [t80631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119100_ok]
  decide +kernel
def t80630 : CertTree := (.advance 8 10 t119099)
theorem t80630_ok : checkTreeNode 11 72 10 [1,7,9,0,0,2,3,0,4,6] [] [] t80630 = true := by
  dsimp only [t80630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119099_ok]
  decide +kernel
def t80629 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t80629_ok : checkTreeNode 11 72 10 [1,7,0,0,0,2,3,0,4,6] [9] [] t80629 = true := by
  decide +kernel
def t80628 : CertTree := (.branch false t119095 [(3,t119096),(4,t119097),(7,t119098)])
theorem t80628_ok : checkTreeNode 11 72 10 [1,8,6,0,0,2,3,0,4,7] [] [] t80628 = true := by
  dsimp only [t80628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119095_ok,t119096_ok,t119097_ok,t119098_ok]
  decide +kernel
def t80627 : CertTree := (.conflictDup 6 8 8 10)
theorem t80627_ok : checkTreeNode 11 72 10 [1,6,0,0,0,2,3,9,4,8] [] [] t80627 = true := by
  decide +kernel
def t80626 : CertTree := (.dual 11 [(1,p 0x2a520e290612828f34418820c2),(2,p 0x1218c6)] [])
theorem t80626_ok : checkTreeNode 11 72 10 [1,6,0,0,9,2,3,0,4,8] [] [] t80626 = true := by
  decide +kernel
def t80625 : CertTree := (.branch false t119091 [(2,t119092),(4,t119093),(7,t119094)])
theorem t80625_ok : checkTreeNode 11 72 10 [1,6,0,9,0,2,3,0,4,8] [] [] t80625 = true := by
  dsimp only [t80625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119091_ok,t119092_ok,t119093_ok,t119094_ok]
  decide +kernel
def t80624 : CertTree := (.branch false t119087 [(3,t119088),(4,t119089),(7,t119090)])
theorem t80624_ok : checkTreeNode 11 72 10 [1,6,9,0,0,2,3,0,4,8] [] [] t80624 = true := by
  dsimp only [t80624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119087_ok,t119088_ok,t119089_ok,t119090_ok]
  decide +kernel
def t80623 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t80623_ok : checkTreeNode 11 72 10 [1,6,0,0,0,2,3,0,4,8] [9] [] t80623 = true := by
  decide +kernel
def t46962 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t46962_ok : checkTreeNode 11 72 9 [1,0,0,7,0,2,3,8,4,6] [] [] t46962 = true := by
  decide +kernel
def t46961 : CertTree := (.conflictDup 4 6 8 10)
theorem t46961_ok : checkTreeNode 11 72 9 [1,0,0,7,8,2,3,0,4,6] [] [] t46961 = true := by
  decide +kernel
def t46960 : CertTree := (.dual 10000 [(1111,p 0x2a520e29061e39481ca3122082),(1667,p 0xa1082)] [])
theorem t46960_ok : checkTreeNode 11 72 9 [1,0,8,7,0,2,3,0,4,6] [] [] t46960 = true := by
  decide +kernel
def t46959 : CertTree := (.advance 0 2 t80639)
theorem t46959_ok : checkTreeNode 11 72 9 [1,8,0,7,0,2,3,0,4,6] [] [] t46959 = true := by
  dsimp only [t46959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80639_ok]
  decide +kernel
def t46958 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t46958_ok : checkTreeNode 11 72 9 [1,0,0,7,0,2,3,0,4,6] [8] [] t46958 = true := by
  decide +kernel
def t46957 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t46957_ok : checkTreeNode 11 72 9 [1,0,7,0,0,2,3,8,4,6] [] [] t46957 = true := by
  decide +kernel
def t46956 : CertTree := (.conflictDup 4 6 8 10)
theorem t46956_ok : checkTreeNode 11 72 9 [1,0,7,0,8,2,3,0,4,6] [] [] t46956 = true := by
  decide +kernel
def t46955 : CertTree := (.branch false t80635 [(1,t80636),(4,t80637),(7,t80638)])
theorem t46955_ok : checkTreeNode 11 72 9 [1,0,7,8,0,2,3,0,4,6] [] [] t46955 = true := by
  dsimp only [t46955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80635_ok,t80636_ok,t80637_ok,t80638_ok]
  decide +kernel
def t46954 : CertTree := (.advance 0 2 t80634)
theorem t46954_ok : checkTreeNode 11 72 9 [1,8,7,0,0,2,3,0,4,6] [] [] t46954 = true := by
  dsimp only [t46954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80634_ok]
  decide +kernel
def t46953 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t46953_ok : checkTreeNode 11 72 9 [1,0,7,0,0,2,3,0,4,6] [8] [] t46953 = true := by
  decide +kernel
def t46952 : CertTree := (.branch false t80629 [(2,t80630),(3,t80631),(4,t80632),(7,t80633)])
theorem t46952_ok : checkTreeNode 11 72 9 [1,7,0,0,0,2,3,0,4,6] [] [] t46952 = true := by
  dsimp only [t46952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80629_ok,t80630_ok,t80631_ok,t80632_ok,t80633_ok]
  decide +kernel
def t46951 : CertTree := (.conflictDup 6 8 8 10)
theorem t46951_ok : checkTreeNode 11 72 9 [1,0,6,0,0,2,3,8,4,7] [] [] t46951 = true := by
  decide +kernel
def t46950 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828f1c831a3082),(1429,p 0x21080a1082)] [])
theorem t46950_ok : checkTreeNode 11 72 9 [1,0,6,0,8,2,3,0,4,7] [] [] t46950 = true := by
  decide +kernel
def t46949 : CertTree := (.dual 9998 [(588,p 0x2a520e29061e39481ca3122082),(588,p 0x2a520e25061e394818a3122082),(1471,p 0xa1082)] [])
theorem t46949_ok : checkTreeNode 11 72 9 [1,0,6,8,0,2,3,0,4,7] [] [] t46949 = true := by
  decide +kernel
def t46948 : CertTree := (.advance 0 2 t80628)
theorem t46948_ok : checkTreeNode 11 72 9 [1,8,6,0,0,2,3,0,4,7] [] [] t46948 = true := by
  dsimp only [t46948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80628_ok]
  decide +kernel
def t46947 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t46947_ok : checkTreeNode 11 72 9 [1,0,6,0,0,2,3,0,4,7] [8] [] t46947 = true := by
  decide +kernel
def t46946 : CertTree := (.branch false t80623 [(2,t80624),(3,t80625),(4,t80626),(7,t80627)])
theorem t46946_ok : checkTreeNode 11 72 9 [1,6,0,0,0,2,3,0,4,8] [] [] t46946 = true := by
  dsimp only [t46946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80623_ok,t80624_ok,t80625_ok,t80626_ok,t80627_ok]
  decide +kernel
def t46945 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t46945_ok : checkTreeNode 11 72 9 [1,6,0,0,0,2,3,8,4,0] [] [] t46945 = true := by
  decide +kernel
def t46944 : CertTree := (.dual 10007 [(556,p 0x1529492a520e29061482913c718838c2),(555,p 0xa94a49325071083091c318818c2)] [])
theorem t46944_ok : checkTreeNode 11 72 9 [1,6,0,0,8,2,3,0,4,0] [] [] t46944 = true := by
  decide +kernel
def t46943 : CertTree := (.dual 33 [(1,p 0x1529492a520e29062641483c718838c2),(3,p 0x1529492a4a0e25061e314824418820c2)] [])
theorem t46943_ok : checkTreeNode 11 72 9 [1,6,0,8,0,2,3,0,4,0] [] [] t46943 = true := by
  decide +kernel
def t46942 : CertTree := (.dual 68 [(1,p 0x1529492a520e29062678e41872083902),(5,p 0x1529492a520e29062278c41842082102),(1,p 0x1529492a4a0e25061e78841842082102)] [])
theorem t46942_ok : checkTreeNode 11 72 9 [1,6,8,0,0,2,3,0,4,0] [] [] t46942 = true := by
  decide +kernel
def t46941 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t46941_ok : checkTreeNode 11 72 9 [1,6,0,0,0,2,3,0,4,0] [8] [] t46941 = true := by
  decide +kernel
def t23473 : CertTree := (.conflictDup 6 8 8 10)
theorem t23473_ok : checkTreeNode 11 72 8 [1,0,0,0,0,2,3,7,4,6] [] [] t23473 = true := by
  decide +kernel
def t23472 : CertTree := (.dual 10001 [(313,p 0x54a41c520c29052679a3082),(312,p 0x54a41c520c29051e79a3082),(312,p 0x21081638a1082),(1563,p 0x842038a1082)] [])
theorem t23472_ok : checkTreeNode 11 72 8 [1,0,0,0,7,2,3,0,4,6] [] [] t23472 = true := by
  decide +kernel
def t23471 : CertTree := (.branch false t46958 [(1,t46959),(2,t46960),(4,t46961),(7,t46962)])
theorem t23471_ok : checkTreeNode 11 72 8 [1,0,0,7,0,2,3,0,4,6] [] [] t23471 = true := by
  dsimp only [t23471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46958_ok,t46959_ok,t46960_ok,t46961_ok,t46962_ok]
  decide +kernel
def t23470 : CertTree := (.branch false t46953 [(1,t46954),(3,t46955),(4,t46956),(7,t46957)])
theorem t23470_ok : checkTreeNode 11 72 8 [1,0,7,0,0,2,3,0,4,6] [] [] t23470 = true := by
  dsimp only [t23470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46953_ok,t46954_ok,t46955_ok,t46956_ok,t46957_ok]
  decide +kernel
def t23469 : CertTree := (.advance 0 2 t46952)
theorem t23469_ok : checkTreeNode 11 72 8 [1,7,0,0,0,2,3,0,4,6] [] [] t23469 = true := by
  dsimp only [t23469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46952_ok]
  decide +kernel
def t23468 : CertTree := (.dual 30 [(1,p 0xa94838a41889e6962882),(2,p 0xa94838841879a5922082),(2,p 0xa42069638e1882),(1,p 0xb10840a1082)] [])
theorem t23468_ok : checkTreeNode 11 72 8 [1,0,0,0,0,2,3,0,4,6] [7] [] t23468 = true := by
  decide +kernel
def t23467 : CertTree := (.branch false t46947 [(1,t46948),(3,t46949),(4,t46950),(7,t46951)])
theorem t23467_ok : checkTreeNode 11 72 8 [1,0,6,0,0,2,3,0,4,7] [] [] t23467 = true := by
  dsimp only [t23467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46947_ok,t46948_ok,t46949_ok,t46950_ok,t46951_ok]
  decide +kernel
def t23466 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t23466_ok : checkTreeNode 11 72 8 [1,0,6,0,0,2,3,7,4,0] [] [] t23466 = true := by
  decide +kernel
def t23465 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t23465_ok : checkTreeNode 11 72 8 [1,0,6,0,7,2,3,0,4,0] [] [] t23465 = true := by
  decide +kernel
def t23464 : CertTree := (.dual 10001 [(159,p 0x1529492a520e29061e39481ca31e3882),(952,p 0x1529492a520e29061e394818a3122082),(1111,p 0x294a0a1082),(2857,p 0x5294)] [])
theorem t23464_ok : checkTreeNode 11 72 8 [1,0,6,7,0,2,3,0,4,0] [] [] t23464 = true := by
  decide +kernel
def t23463 : CertTree := (.dual 10000 [(909,p 0x1529492a520e29062678e41842082102),(909,p 0xa5282108),(4546,p 0x5294)] [])
theorem t23463_ok : checkTreeNode 11 72 8 [1,7,6,0,0,2,3,0,4,0] [] [] t23463 = true := by
  decide +kernel
def t23462 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t23462_ok : checkTreeNode 11 72 8 [1,0,6,0,0,2,3,0,4,0] [7] [] t23462 = true := by
  decide +kernel
def t23461 : CertTree := (.branch false t46941 [(2,t46942),(3,t46943),(4,t46944),(7,t46945),(9,t46946)])
theorem t23461_ok : checkTreeNode 11 72 8 [1,6,0,0,0,2,3,0,4,0] [] [] t23461 = true := by
  dsimp only [t23461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46941_ok,t46942_ok,t46943_ok,t46944_ok,t46945_ok,t46946_ok]
  decide +kernel
def t9149 : CertTree := (.branch false t23468 [(1,t23469),(2,t23470),(3,t23471),(4,t23472),(7,t23473)])
theorem t9149_ok : checkTreeNode 11 72 7 [1,0,0,0,0,2,3,0,4,6] [] [] t9149 = true := by
  dsimp only [t9149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23468_ok,t23469_ok,t23470_ok,t23471_ok,t23472_ok,t23473_ok]
  decide +kernel
def t9148 : CertTree := (.dual 30 [(1,p 0x2a5292294814a38a51889e6962882),(2,p 0x15294914a40a51c79a5922082),(2,p 0xa94a48a52069638e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t9148_ok : checkTreeNode 11 72 7 [1,0,0,0,0,2,3,6,4,0] [] [] t9148 = true := by
  decide +kernel
def t9147 : CertTree := (.dual 9998 [(637,p 0x2a529254a41c520c29051e79a3082),(196,p 0x2a529254a41c520c29051e38e1882),(294,p 0x1529491238a1082),(834,p 0x54a52438a1082),(294,p 0x1529490a1082)] [])
theorem t9147_ok : checkTreeNode 11 72 7 [1,0,0,0,6,2,3,0,4,0] [] [] t9147 = true := by
  decide +kernel
def t9146 : CertTree := (.dual 10008 [(152,p 0x2a529254a41c520c4c829079e3882),(909,p 0x2a529254a41c520c3c72906922082),(454,p 0xa52838a1082),(909,p 0x294a0a1082)] [])
theorem t9146_ok : checkTreeNode 11 72 7 [1,0,0,6,0,2,3,0,4,0] [] [] t9146 = true := by
  decide +kernel
def t9145 : CertTree := (.branch false t23462 [(1,t23463),(3,t23464),(4,t23465),(7,t23466),(9,t23467)])
theorem t9145_ok : checkTreeNode 11 72 7 [1,0,6,0,0,2,3,0,4,0] [] [] t9145 = true := by
  dsimp only [t9145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23462_ok,t23463_ok,t23464_ok,t23465_ok,t23466_ok,t23467_ok]
  decide +kernel
def t9144 : CertTree := (.advance 0 2 t23461)
theorem t9144_ok : checkTreeNode 11 72 7 [1,6,0,0,0,2,3,0,4,0] [] [] t9144 = true := by
  dsimp only [t9144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23461_ok]
  decide +kernel
def t9143 : CertTree := (.dual 30 [(1,p 0x54a524a94838a41889e6962882),(2,p 0x54a524a94838841879a5922082),(2,p 0xa94a48a42069638e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t9143_ok : checkTreeNode 11 72 7 [1,0,0,0,0,2,3,0,4,0] [6] [] t9143 = true := by
  decide +kernel
def t2775 : CertTree := (.branch false t9143 [(1,t9144),(2,t9145),(3,t9146),(4,t9147),(7,t9148),(9,t9149)])
theorem t2775_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,3,0,4,0] [] [] t2775 = true := by
  dsimp only [t2775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9143_ok,t9144_ok,t9145_ok,t9146_ok,t9147_ok,t9148_ok,t9149_ok]
  decide +kernel
def t595 : CertTree := (.dual 30 [(1,p 0xaaa525054a39889e6962882),(2,p 0xaaa525054839879a5922082),(2,p 0xaaa52503c739869638e1882),(1,p 0x1529290e738b10840a1082),(9,p 0x5294)] [])
theorem t595_ok : checkTreeNode 11 72 5 [1,0,0,0,0,2,0,3,0,0] [4] [] t595 = true := by
  decide +kernel
def t593 : CertTree := (.advance 5 7 t2775)
theorem t593_ok : checkTreeNode 11 72 5 [1,0,0,0,0,2,3,0,4,0] [] [] t593 = true := by
  dsimp only [t593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2775_ok]
  decide +kernel
end Pure11L72
