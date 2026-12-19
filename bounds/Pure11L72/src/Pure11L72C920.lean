import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225795 : CertTree := (.conflictDup 1 5 6 8)
theorem t225795_ok : checkTreeNode 11 72 15 [7,4,6,14,1,8,12,13,3,2] [] [] t225795 = true := by
  decide +kernel
def t225794 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t225794_ok : checkTreeNode 11 72 15 [7,4,6,0,1,8,12,13,3,2] [14] [] t225794 = true := by
  decide +kernel
def t225793 : CertTree := (.conflictDup 1 3 7 9)
theorem t225793_ok : checkTreeNode 11 72 15 [6,4,13,11,1,8,7,14,3,2] [] [] t225793 = true := by
  decide +kernel
def t225792 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225792_ok : checkTreeNode 11 72 15 [6,4,13,11,1,8,7,0,3,2] [14] [] t225792 = true := by
  decide +kernel
def t225791 : CertTree := (.conflictDup 4 7 7 10)
theorem t225791_ok : checkTreeNode 11 72 15 [6,4,13,8,1,11,7,14,3,2] [] [] t225791 = true := by
  decide +kernel
def t225790 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225790_ok : checkTreeNode 11 72 15 [6,4,13,8,1,11,7,0,3,2] [14] [] t225790 = true := by
  decide +kernel
def t225789 : CertTree := (.conflictDup 4 7 7 9)
theorem t225789_ok : checkTreeNode 11 72 15 [6,4,11,12,1,7,9,14,3,2] [] [] t225789 = true := by
  decide +kernel
def t225788 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225788_ok : checkTreeNode 11 72 15 [6,4,11,12,1,7,9,0,3,2] [14] [] t225788 = true := by
  decide +kernel
def t225787 : CertTree := (.conflictDup 1 3 7 10)
theorem t225787_ok : checkTreeNode 11 72 15 [6,4,14,7,1,11,9,13,3,2] [] [] t225787 = true := by
  decide +kernel
def t225786 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225786_ok : checkTreeNode 11 72 15 [6,4,0,7,1,11,9,13,3,2] [14] [] t225786 = true := by
  decide +kernel
def t225785 : CertTree := (.conflictDup 2 6 6 10)
theorem t225785_ok : checkTreeNode 11 72 15 [6,4,7,14,1,8,12,13,3,2] [] [] t225785 = true := by
  decide +kernel
def t225784 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t225784_ok : checkTreeNode 11 72 15 [6,4,7,0,1,8,12,13,3,2] [14] [] t225784 = true := by
  decide +kernel
def t225783 : CertTree := (.conflictDup 2 4 7 10)
theorem t225783_ok : checkTreeNode 11 72 15 [4,9,12,7,1,10,6,14,3,2] [] [] t225783 = true := by
  decide +kernel
def t225782 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225782_ok : checkTreeNode 11 72 15 [4,9,12,7,1,10,6,0,3,2] [14] [] t225782 = true := by
  decide +kernel
def t220276 : CertTree := (.branch false t225794 [(3,t225795)])
theorem t220276_ok : checkTreeNode 11 72 14 [7,4,6,0,1,8,12,13,3,2] [] [] t220276 = true := by
  dsimp only [t220276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225794_ok,t225795_ok]
  decide +kernel
def t220275 : CertTree := (.conflictDup 2 5 5 7)
theorem t220275_ok : checkTreeNode 11 72 14 [7,4,6,13,1,8,12,0,3,2] [] [] t220275 = true := by
  decide +kernel
def t220274 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t220274_ok : checkTreeNode 11 72 14 [7,4,6,0,1,8,12,0,3,2] [13] [] t220274 = true := by
  decide +kernel
def t220273 : CertTree := (.conflictDup 4 7 7 9)
theorem t220273_ok : checkTreeNode 11 72 14 [6,4,0,11,1,8,7,13,3,2] [] [] t220273 = true := by
  decide +kernel
def t220272 : CertTree := (.branch false t225792 [(7,t225793)])
theorem t220272_ok : checkTreeNode 11 72 14 [6,4,13,11,1,8,7,0,3,2] [] [] t220272 = true := by
  dsimp only [t220272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225792_ok,t225793_ok]
  decide +kernel
def t220271 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t220271_ok : checkTreeNode 11 72 14 [6,4,0,11,1,8,7,0,3,2] [13] [] t220271 = true := by
  decide +kernel
def t220270 : CertTree := (.conflictDup 5 7 7 10)
theorem t220270_ok : checkTreeNode 11 72 14 [6,4,0,8,1,11,7,13,3,2] [] [] t220270 = true := by
  decide +kernel
def t220269 : CertTree := (.branch false t225790 [(7,t225791)])
theorem t220269_ok : checkTreeNode 11 72 14 [6,4,13,8,1,11,7,0,3,2] [] [] t220269 = true := by
  dsimp only [t220269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225790_ok,t225791_ok]
  decide +kernel
def t220268 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t220268_ok : checkTreeNode 11 72 14 [6,4,0,8,1,11,7,0,3,2] [13] [] t220268 = true := by
  decide +kernel
def t220267 : CertTree := (.conflictDup 3 5 7 10)
theorem t220267_ok : checkTreeNode 11 72 14 [6,4,0,13,1,7,11,9,3,2] [] [] t220267 = true := by
  decide +kernel
def t220266 : CertTree := (.conflictDup 0 3 6 9)
theorem t220266_ok : checkTreeNode 11 72 14 [6,4,13,0,1,7,11,9,3,2] [] [] t220266 = true := by
  decide +kernel
def t220265 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t220265_ok : checkTreeNode 11 72 14 [6,4,0,0,1,7,11,9,3,2] [13] [] t220265 = true := by
  decide +kernel
def t220264 : CertTree := (.conflictDup 5 7 7 9)
theorem t220264_ok : checkTreeNode 11 72 14 [6,4,0,11,1,7,9,13,3,2] [] [] t220264 = true := by
  decide +kernel
def t220263 : CertTree := (.conflictDup 1 3 4 7)
theorem t220263_ok : checkTreeNode 11 72 14 [6,4,13,11,1,7,9,0,3,2] [] [] t220263 = true := by
  decide +kernel
def t220262 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t220262_ok : checkTreeNode 11 72 14 [6,4,0,11,1,7,9,0,3,2] [13] [] t220262 = true := by
  decide +kernel
def t220261 : CertTree := (.branch false t225788 [(7,t225789)])
theorem t220261_ok : checkTreeNode 11 72 14 [6,4,11,12,1,7,9,0,3,2] [] [] t220261 = true := by
  dsimp only [t220261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225788_ok,t225789_ok]
  decide +kernel
def t220260 : CertTree := (.conflictDup 4 6 7 10)
theorem t220260_ok : checkTreeNode 11 72 14 [6,4,0,7,1,13,11,9,3,2] [] [] t220260 = true := by
  decide +kernel
def t220259 : CertTree := (.conflictDup 1 5 6 10)
theorem t220259_ok : checkTreeNode 11 72 14 [6,4,13,7,1,0,11,9,3,2] [] [] t220259 = true := by
  decide +kernel
def t220258 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t220258_ok : checkTreeNode 11 72 14 [6,4,0,7,1,0,11,9,3,2] [13] [] t220258 = true := by
  decide +kernel
def t220257 : CertTree := (.branch false t225786 [(2,t225787)])
theorem t220257_ok : checkTreeNode 11 72 14 [6,4,0,7,1,11,9,13,3,2] [] [] t220257 = true := by
  dsimp only [t220257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225786_ok,t225787_ok]
  decide +kernel
def t220256 : CertTree := (.conflictDup 2 4 5 7)
theorem t220256_ok : checkTreeNode 11 72 14 [6,4,13,7,1,11,9,0,3,2] [] [] t220256 = true := by
  decide +kernel
def t220255 : CertTree := (.dual 9 [(1,p 0xa948388418420a2c518828c2)] [])
theorem t220255_ok : checkTreeNode 11 72 14 [6,4,0,7,1,11,9,0,3,2] [13] [] t220255 = true := by
  decide +kernel
def t220254 : CertTree := (.branch false t225784 [(3,t225785)])
theorem t220254_ok : checkTreeNode 11 72 14 [6,4,7,0,1,8,12,13,3,2] [] [] t220254 = true := by
  dsimp only [t220254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225784_ok,t225785_ok]
  decide +kernel
def t220253 : CertTree := (.conflictDup 2 4 5 7)
theorem t220253_ok : checkTreeNode 11 72 14 [6,4,7,13,1,8,12,0,3,2] [] [] t220253 = true := by
  decide +kernel
def t220252 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t220252_ok : checkTreeNode 11 72 14 [6,4,7,0,1,8,12,0,3,2] [13] [] t220252 = true := by
  decide +kernel
def t220251 : CertTree := (.branch false t225782 [(7,t225783)])
theorem t220251_ok : checkTreeNode 11 72 14 [4,9,12,7,1,10,6,0,3,2] [] [] t220251 = true := by
  dsimp only [t220251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225782_ok,t225783_ok]
  decide +kernel
def t207571 : CertTree := (.conflictDup 0 3 5 7)
theorem t207571_ok : checkTreeNode 11 72 13 [9,4,6,0,1,7,12,11,3,2] [] [] t207571 = true := by
  decide +kernel
def t207570 : CertTree := (.conflictDup 0 2 3 5)
theorem t207570_ok : checkTreeNode 11 72 13 [9,4,6,12,1,7,0,11,3,2] [] [] t207570 = true := by
  decide +kernel
def t207569 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t207569_ok : checkTreeNode 11 72 13 [9,4,6,0,1,7,0,11,3,2] [12] [] t207569 = true := by
  decide +kernel
def t207568 : CertTree := (.conflictDup 0 3 7 10)
theorem t207568_ok : checkTreeNode 11 72 13 [7,4,6,0,1,8,0,12,3,2] [] [] t207568 = true := by
  decide +kernel
def t207567 : CertTree := (.branch false t220274 [(3,t220275),(7,t220276)])
theorem t207567_ok : checkTreeNode 11 72 13 [7,4,6,0,1,8,12,0,3,2] [] [] t207567 = true := by
  dsimp only [t207567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220274_ok,t220275_ok,t220276_ok]
  decide +kernel
def t207566 : CertTree := (.dual 10000 [(294,p 0x1554739839ca),(1471,p 0x1544739839ca),(588,p 0xa9e39cc),(294,p 0x2639ce),(882,p 0x39ce)] [])
theorem t207566_ok : checkTreeNode 11 72 13 [7,4,6,12,1,8,0,0,3,2] [] [] t207566 = true := by
  decide +kernel
def t207565 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t207565_ok : checkTreeNode 11 72 13 [7,4,6,0,1,8,0,0,3,2] [12] [] t207565 = true := by
  decide +kernel
def t207564 : CertTree := (.branch false t220271 [(2,t220272),(7,t220273)])
theorem t207564_ok : checkTreeNode 11 72 13 [6,4,0,11,1,8,7,0,3,2] [] [] t207564 = true := by
  dsimp only [t207564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220271_ok,t220272_ok,t220273_ok]
  decide +kernel
def t207563 : CertTree := (.conflictDup 3 6 6 9)
theorem t207563_ok : checkTreeNode 11 72 13 [6,4,0,8,1,12,7,11,3,2] [] [] t207563 = true := by
  decide +kernel
def t207562 : CertTree := (.conflictDup 1 3 7 10)
theorem t207562_ok : checkTreeNode 11 72 13 [6,4,12,8,1,0,7,11,3,2] [] [] t207562 = true := by
  decide +kernel
def t207561 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207561_ok : checkTreeNode 11 72 13 [6,4,0,8,1,0,7,11,3,2] [12] [] t207561 = true := by
  decide +kernel
def t207560 : CertTree := (.branch false t220268 [(2,t220269),(7,t220270)])
theorem t207560_ok : checkTreeNode 11 72 13 [6,4,0,8,1,11,7,0,3,2] [] [] t207560 = true := by
  dsimp only [t207560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220268_ok,t220269_ok,t220270_ok]
  decide +kernel
def t207559 : CertTree := (.conflictDup 1 3 7 9)
theorem t207559_ok : checkTreeNode 11 72 13 [6,4,11,8,1,0,7,12,3,2] [] [] t207559 = true := by
  decide +kernel
def t207558 : CertTree := (.conflictDup 2 4 5 7)
theorem t207558_ok : checkTreeNode 11 72 13 [6,4,11,8,1,12,7,0,3,2] [] [] t207558 = true := by
  decide +kernel
def t207557 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t207557_ok : checkTreeNode 11 72 13 [6,4,11,8,1,0,7,0,3,2] [12] [] t207557 = true := by
  decide +kernel
def t207556 : CertTree := (.branch false t220265 [(2,t220266),(3,t220267)])
theorem t207556_ok : checkTreeNode 11 72 13 [6,4,0,0,1,7,11,9,3,2] [] [] t207556 = true := by
  dsimp only [t207556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220265_ok,t220266_ok,t220267_ok]
  decide +kernel
def t207555 : CertTree := (.branch false t220262 [(2,t220263),(7,t220264)])
theorem t207555_ok : checkTreeNode 11 72 13 [6,4,0,11,1,7,9,0,3,2] [] [] t207555 = true := by
  dsimp only [t207555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220262_ok,t220263_ok,t220264_ok]
  decide +kernel
def t207554 : CertTree := (.conflictDup 4 7 7 10)
theorem t207554_ok : checkTreeNode 11 72 13 [6,4,11,0,1,7,9,12,3,2] [] [] t207554 = true := by
  decide +kernel
def t207553 : CertTree := (.advance 3 5 t220261)
theorem t207553_ok : checkTreeNode 11 72 13 [6,4,11,12,1,7,9,0,3,2] [] [] t207553 = true := by
  dsimp only [t207553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220261_ok]
  decide +kernel
def t207552 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t207552_ok : checkTreeNode 11 72 13 [6,4,11,0,1,7,9,0,3,2] [12] [] t207552 = true := by
  decide +kernel
def t207551 : CertTree := (.conflictDup 0 3 5 7)
theorem t207551_ok : checkTreeNode 11 72 13 [6,4,9,0,1,7,12,11,3,2] [] [] t207551 = true := by
  decide +kernel
def t207550 : CertTree := (.conflictDup 1 3 3 5)
theorem t207550_ok : checkTreeNode 11 72 13 [6,4,9,12,1,7,0,11,3,2] [] [] t207550 = true := by
  decide +kernel
def t207549 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t207549_ok : checkTreeNode 11 72 13 [6,4,9,0,1,7,0,11,3,2] [12] [] t207549 = true := by
  decide +kernel
def t207548 : CertTree := (.branch false t220258 [(2,t220259),(5,t220260)])
theorem t207548_ok : checkTreeNode 11 72 13 [6,4,0,7,1,0,11,9,3,2] [] [] t207548 = true := by
  dsimp only [t207548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220258_ok,t220259_ok,t220260_ok]
  decide +kernel
def t207547 : CertTree := (.conflictDup 3 6 6 8)
theorem t207547_ok : checkTreeNode 11 72 13 [6,4,0,7,1,12,9,11,3,2] [] [] t207547 = true := by
  decide +kernel
def t207546 : CertTree := (.conflictDup 1 3 7 10)
theorem t207546_ok : checkTreeNode 11 72 13 [6,4,12,7,1,0,9,11,3,2] [] [] t207546 = true := by
  decide +kernel
def t207545 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t207545_ok : checkTreeNode 11 72 13 [6,4,0,7,1,0,9,11,3,2] [12] [] t207545 = true := by
  decide +kernel
def t207544 : CertTree := (.branch false t220255 [(2,t220256),(7,t220257)])
theorem t207544_ok : checkTreeNode 11 72 13 [6,4,0,7,1,11,9,0,3,2] [] [] t207544 = true := by
  dsimp only [t207544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220255_ok,t220256_ok,t220257_ok]
  decide +kernel
def t207543 : CertTree := (.conflictDup 1 3 7 9)
theorem t207543_ok : checkTreeNode 11 72 13 [6,4,11,7,1,0,9,12,3,2] [] [] t207543 = true := by
  decide +kernel
def t207542 : CertTree := (.conflictDup 0 3 5 7)
theorem t207542_ok : checkTreeNode 11 72 13 [6,4,11,7,1,12,9,0,3,2] [] [] t207542 = true := by
  decide +kernel
def t207541 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t207541_ok : checkTreeNode 11 72 13 [6,4,11,7,1,0,9,0,3,2] [12] [] t207541 = true := by
  decide +kernel
def t207540 : CertTree := (.conflictDup 0 3 7 10)
theorem t207540_ok : checkTreeNode 11 72 13 [6,4,7,0,1,8,0,12,3,2] [] [] t207540 = true := by
  decide +kernel
def t207539 : CertTree := (.branch false t220252 [(3,t220253),(7,t220254)])
theorem t207539_ok : checkTreeNode 11 72 13 [6,4,7,0,1,8,12,0,3,2] [] [] t207539 = true := by
  dsimp only [t207539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220252_ok,t220253_ok,t220254_ok]
  decide +kernel
def t207538 : CertTree := (.dual 1 [(1,p 0x2239ce)] [])
theorem t207538_ok : checkTreeNode 11 72 13 [6,4,7,12,1,8,0,0,3,2] [] [] t207538 = true := by
  decide +kernel
def t207537 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t207537_ok : checkTreeNode 11 72 13 [6,4,7,0,1,8,0,0,3,2] [12] [] t207537 = true := by
  decide +kernel
def t207536 : CertTree := (.conflictDup 4 7 7 10)
theorem t207536_ok : checkTreeNode 11 72 13 [4,9,0,7,1,10,6,12,3,2] [] [] t207536 = true := by
  decide +kernel
def t207535 : CertTree := (.advance 0 2 t220251)
theorem t207535_ok : checkTreeNode 11 72 13 [4,9,12,7,1,10,6,0,3,2] [] [] t207535 = true := by
  dsimp only [t207535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220251_ok]
  decide +kernel
def t207534 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t207534_ok : checkTreeNode 11 72 13 [4,9,0,7,1,10,6,0,3,2] [12] [] t207534 = true := by
  decide +kernel
def t207533 : CertTree := (.conflictDup 1 3 7 10)
theorem t207533_ok : checkTreeNode 11 72 13 [4,7,10,0,1,8,6,12,3,2] [] [] t207533 = true := by
  decide +kernel
def t207532 : CertTree := (.conflictDup 0 3 3 6)
theorem t207532_ok : checkTreeNode 11 72 13 [4,7,10,12,1,8,6,0,3,2] [] [] t207532 = true := by
  decide +kernel
def t207531 : CertTree := (.dual 5 [(1,p 0x54841c3108),(1,p 0x84202908)] [])
theorem t207531_ok : checkTreeNode 11 72 13 [4,7,10,0,1,8,6,0,3,2] [12] [] t207531 = true := by
  decide +kernel
def t207530 : CertTree := (.conflictDup 4 6 7 9)
theorem t207530_ok : checkTreeNode 11 72 13 [4,7,0,8,1,12,6,10,3,2] [] [] t207530 = true := by
  decide +kernel
def t207529 : CertTree := (.conflictDup 2 5 6 10)
theorem t207529_ok : checkTreeNode 11 72 13 [4,7,12,8,1,0,6,10,3,2] [] [] t207529 = true := by
  decide +kernel
def t207528 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t207528_ok : checkTreeNode 11 72 13 [4,7,0,8,1,0,6,10,3,2] [12] [] t207528 = true := by
  decide +kernel
def t207527 : CertTree := (.conflictDup 1 3 7 10)
theorem t207527_ok : checkTreeNode 11 72 13 [4,7,10,8,1,0,6,12,3,2] [] [] t207527 = true := by
  decide +kernel
def t207526 : CertTree := (.conflictDup 2 4 5 7)
theorem t207526_ok : checkTreeNode 11 72 13 [4,7,10,8,1,12,6,0,3,2] [] [] t207526 = true := by
  decide +kernel
def t207525 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t207525_ok : checkTreeNode 11 72 13 [4,7,10,8,1,0,6,0,3,2] [12] [] t207525 = true := by
  decide +kernel
def t207524 : CertTree := (.conflictDup 2 4 7 10)
theorem t207524_ok : checkTreeNode 11 72 13 [4,7,8,9,1,0,6,12,3,2] [] [] t207524 = true := by
  decide +kernel
def t207523 : CertTree := (.conflictDup 2 5 5 7)
theorem t207523_ok : checkTreeNode 11 72 13 [4,7,8,9,1,12,6,0,3,2] [] [] t207523 = true := by
  decide +kernel
def t207522 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t207522_ok : checkTreeNode 11 72 13 [4,7,8,9,1,0,6,0,3,2] [12] [] t207522 = true := by
  decide +kernel
def t183174 : CertTree := (.branch false t207569 [(3,t207570),(6,t207571)])
theorem t183174_ok : checkTreeNode 11 72 12 [9,4,6,0,1,7,0,11,3,2] [] [] t183174 = true := by
  dsimp only [t183174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207569_ok,t207570_ok,t207571_ok]
  decide +kernel
def t183173 : CertTree := (.conflictDup 0 3 4 7)
theorem t183173_ok : checkTreeNode 11 72 12 [9,4,6,0,1,7,11,0,3,2] [] [] t183173 = true := by
  decide +kernel
def t183172 : CertTree := (.conflictDup 0 3 3 6)
theorem t183172_ok : checkTreeNode 11 72 12 [9,4,6,11,1,7,0,0,3,2] [] [] t183172 = true := by
  decide +kernel
def t183171 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t183171_ok : checkTreeNode 11 72 12 [9,4,6,0,1,7,0,0,3,2] [11] [] t183171 = true := by
  decide +kernel
def t183170 : CertTree := (.branch false t207565 [(3,t207566),(6,t207567),(7,t207568)])
theorem t183170_ok : checkTreeNode 11 72 12 [7,4,6,0,1,8,0,0,3,2] [] [] t183170 = true := by
  dsimp only [t183170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207565_ok,t207566_ok,t207567_ok,t207568_ok]
  decide +kernel
def t183169 : CertTree := (.conflictDup 4 7 7 10)
theorem t183169_ok : checkTreeNode 11 72 12 [6,4,0,0,1,8,7,11,3,2] [] [] t183169 = true := by
  decide +kernel
def t183168 : CertTree := (.advance 3 5 t207564)
theorem t183168_ok : checkTreeNode 11 72 12 [6,4,0,11,1,8,7,0,3,2] [] [] t183168 = true := by
  dsimp only [t183168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207564_ok]
  decide +kernel
def t183167 : CertTree := (.conflictDup 1 3 5 7)
theorem t183167_ok : checkTreeNode 11 72 12 [6,4,11,0,1,8,7,0,3,2] [] [] t183167 = true := by
  decide +kernel
def t183166 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t183166_ok : checkTreeNode 11 72 12 [6,4,0,0,1,8,7,0,3,2] [11] [] t183166 = true := by
  decide +kernel
def t183165 : CertTree := (.branch false t207561 [(2,t207562),(5,t207563)])
theorem t183165_ok : checkTreeNode 11 72 12 [6,4,0,8,1,0,7,11,3,2] [] [] t183165 = true := by
  dsimp only [t183165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207561_ok,t207562_ok,t207563_ok]
  decide +kernel
def t183164 : CertTree := (.advance 4 6 t207560)
theorem t183164_ok : checkTreeNode 11 72 12 [6,4,0,8,1,11,7,0,3,2] [] [] t183164 = true := by
  dsimp only [t183164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207560_ok]
  decide +kernel
def t183163 : CertTree := (.branch false t207557 [(5,t207558),(7,t207559)])
theorem t183163_ok : checkTreeNode 11 72 12 [6,4,11,8,1,0,7,0,3,2] [] [] t183163 = true := by
  dsimp only [t183163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207557_ok,t207558_ok,t207559_ok]
  decide +kernel
def t183162 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t183162_ok : checkTreeNode 11 72 12 [6,4,0,8,1,0,7,0,3,2] [11] [] t183162 = true := by
  decide +kernel
def t183161 : CertTree := (.advance 7 9 t207556)
theorem t183161_ok : checkTreeNode 11 72 12 [6,4,0,0,1,7,11,9,3,2] [] [] t183161 = true := by
  dsimp only [t183161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207556_ok]
  decide +kernel
def t183160 : CertTree := (.conflictDup 3 5 7 9)
theorem t183160_ok : checkTreeNode 11 72 12 [6,4,0,11,1,7,0,9,3,2] [] [] t183160 = true := by
  decide +kernel
def t183159 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t183159_ok : checkTreeNode 11 72 12 [6,4,11,0,1,7,0,9,3,2] [] [] t183159 = true := by
  decide +kernel
def t183158 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t183158_ok : checkTreeNode 11 72 12 [6,4,0,0,1,7,0,9,3,2] [11] [] t183158 = true := by
  decide +kernel
def t183157 : CertTree := (.conflictDup 5 7 7 10)
theorem t183157_ok : checkTreeNode 11 72 12 [6,4,0,0,1,7,9,11,3,2] [] [] t183157 = true := by
  decide +kernel
def t183156 : CertTree := (.advance 3 5 t207555)
theorem t183156_ok : checkTreeNode 11 72 12 [6,4,0,11,1,7,9,0,3,2] [] [] t183156 = true := by
  dsimp only [t183156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207555_ok]
  decide +kernel
def t183155 : CertTree := (.branch false t207552 [(3,t207553),(7,t207554)])
theorem t183155_ok : checkTreeNode 11 72 12 [6,4,11,0,1,7,9,0,3,2] [] [] t183155 = true := by
  dsimp only [t183155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207552_ok,t207553_ok,t207554_ok]
  decide +kernel
def t183154 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t183154_ok : checkTreeNode 11 72 12 [6,4,0,0,1,7,9,0,3,2] [11] [] t183154 = true := by
  decide +kernel
def t183153 : CertTree := (.branch false t207549 [(3,t207550),(6,t207551)])
theorem t183153_ok : checkTreeNode 11 72 12 [6,4,9,0,1,7,0,11,3,2] [] [] t183153 = true := by
  dsimp only [t183153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207549_ok,t207550_ok,t207551_ok]
  decide +kernel
def t183152 : CertTree := (.conflictDup 0 3 4 7)
theorem t183152_ok : checkTreeNode 11 72 12 [6,4,9,0,1,7,11,0,3,2] [] [] t183152 = true := by
  decide +kernel
def t183151 : CertTree := (.conflictDup 0 3 3 6)
theorem t183151_ok : checkTreeNode 11 72 12 [6,4,9,11,1,7,0,0,3,2] [] [] t183151 = true := by
  decide +kernel
def t183150 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t183150_ok : checkTreeNode 11 72 12 [6,4,9,0,1,7,0,0,3,2] [11] [] t183150 = true := by
  decide +kernel
def t183149 : CertTree := (.advance 7 9 t207548)
theorem t183149_ok : checkTreeNode 11 72 12 [6,4,0,7,1,0,11,9,3,2] [] [] t183149 = true := by
  dsimp only [t183149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207548_ok]
  decide +kernel
def t183148 : CertTree := (.conflictDup 4 6 7 9)
theorem t183148_ok : checkTreeNode 11 72 12 [6,4,0,7,1,11,0,9,3,2] [] [] t183148 = true := by
  decide +kernel
def t183147 : CertTree := (.dual 3 [(1,p 0x133463143188)] [])
theorem t183147_ok : checkTreeNode 11 72 12 [6,4,11,7,1,0,0,9,3,2] [] [] t183147 = true := by
  decide +kernel
def t183146 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t183146_ok : checkTreeNode 11 72 12 [6,4,0,7,1,0,0,9,3,2] [11] [] t183146 = true := by
  decide +kernel
def t183145 : CertTree := (.branch false t207545 [(2,t207546),(5,t207547)])
theorem t183145_ok : checkTreeNode 11 72 12 [6,4,0,7,1,0,9,11,3,2] [] [] t183145 = true := by
  dsimp only [t183145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207545_ok,t207546_ok,t207547_ok]
  decide +kernel
def t183144 : CertTree := (.advance 4 6 t207544)
theorem t183144_ok : checkTreeNode 11 72 12 [6,4,0,7,1,11,9,0,3,2] [] [] t183144 = true := by
  dsimp only [t183144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207544_ok]
  decide +kernel
def t183143 : CertTree := (.branch false t207541 [(5,t207542),(7,t207543)])
theorem t183143_ok : checkTreeNode 11 72 12 [6,4,11,7,1,0,9,0,3,2] [] [] t183143 = true := by
  dsimp only [t183143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207541_ok,t207542_ok,t207543_ok]
  decide +kernel
def t183142 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t183142_ok : checkTreeNode 11 72 12 [6,4,0,7,1,0,9,0,3,2] [11] [] t183142 = true := by
  decide +kernel
def t183141 : CertTree := (.branch false t207537 [(3,t207538),(6,t207539),(7,t207540)])
theorem t183141_ok : checkTreeNode 11 72 12 [6,4,7,0,1,8,0,0,3,2] [] [] t183141 = true := by
  dsimp only [t183141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207537_ok,t207538_ok,t207539_ok,t207540_ok]
  decide +kernel
def t183140 : CertTree := (.conflictDup 4 7 7 10)
theorem t183140_ok : checkTreeNode 11 72 12 [4,0,0,7,1,9,6,11,3,2] [] [] t183140 = true := by
  decide +kernel
def t183139 : CertTree := (.dual 13 [(1,p 0xa94838a418520a21041a3082)] [])
theorem t183139_ok : checkTreeNode 11 72 12 [4,0,11,7,1,9,6,0,3,2] [] [] t183139 = true := by
  decide +kernel
def t183138 : CertTree := (.conflictDup 0 2 5 7)
theorem t183138_ok : checkTreeNode 11 72 12 [4,11,0,7,1,9,6,0,3,2] [] [] t183138 = true := by
  decide +kernel
def t183137 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t183137_ok : checkTreeNode 11 72 12 [4,0,0,7,1,9,6,0,3,2] [11] [] t183137 = true := by
  decide +kernel
def t183136 : CertTree := (.conflictDup 2 4 7 10)
theorem t183136_ok : checkTreeNode 11 72 12 [4,10,9,7,1,0,6,11,3,2] [] [] t183136 = true := by
  decide +kernel
def t183135 : CertTree := (.conflictDup 2 5 5 7)
theorem t183135_ok : checkTreeNode 11 72 12 [4,10,9,7,1,11,6,0,3,2] [] [] t183135 = true := by
  decide +kernel
def t183134 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t183134_ok : checkTreeNode 11 72 12 [4,10,9,7,1,0,6,0,3,2] [11] [] t183134 = true := by
  decide +kernel
def t183133 : CertTree := (.branch false t207534 [(2,t207535),(7,t207536)])
theorem t183133_ok : checkTreeNode 11 72 12 [4,9,0,7,1,10,6,0,3,2] [] [] t183133 = true := by
  dsimp only [t183133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207534_ok,t207535_ok,t207536_ok]
  decide +kernel
def t183132 : CertTree := (.conflictDup 2 4 6 8)
theorem t183132_ok : checkTreeNode 11 72 12 [4,9,10,7,1,0,6,11,3,2] [] [] t183132 = true := by
  decide +kernel
def t183131 : CertTree := (.conflictDup 2 4 5 7)
theorem t183131_ok : checkTreeNode 11 72 12 [4,9,10,7,1,11,6,0,3,2] [] [] t183131 = true := by
  decide +kernel
def t183130 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t183130_ok : checkTreeNode 11 72 12 [4,9,10,7,1,0,6,0,3,2] [11] [] t183130 = true := by
  decide +kernel
def t183129 : CertTree := (.conflictDup 2 5 7 10)
theorem t183129_ok : checkTreeNode 11 72 12 [4,10,7,8,1,0,6,11,3,2] [] [] t183129 = true := by
  decide +kernel
def t183128 : CertTree := (.conflictDup 1 3 5 7)
theorem t183128_ok : checkTreeNode 11 72 12 [4,10,7,8,1,11,6,0,3,2] [] [] t183128 = true := by
  decide +kernel
def t183127 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t183127_ok : checkTreeNode 11 72 12 [4,10,7,8,1,0,6,0,3,2] [11] [] t183127 = true := by
  decide +kernel
def t183126 : CertTree := (.conflictDup 2 4 7 10)
theorem t183126_ok : checkTreeNode 11 72 12 [4,8,7,9,1,0,6,11,3,2] [] [] t183126 = true := by
  decide +kernel
def t183125 : CertTree := (.conflictDup 2 5 5 7)
theorem t183125_ok : checkTreeNode 11 72 12 [4,8,7,9,1,11,6,0,3,2] [] [] t183125 = true := by
  decide +kernel
def t183124 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t183124_ok : checkTreeNode 11 72 12 [4,8,7,9,1,0,6,0,3,2] [11] [] t183124 = true := by
  decide +kernel
def t183123 : CertTree := (.branch false t207531 [(3,t207532),(7,t207533)])
theorem t183123_ok : checkTreeNode 11 72 12 [4,7,10,0,1,8,6,0,3,2] [] [] t183123 = true := by
  dsimp only [t183123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207531_ok,t207532_ok,t207533_ok]
  decide +kernel
def t183122 : CertTree := (.branch false t207528 [(2,t207529),(5,t207530)])
theorem t183122_ok : checkTreeNode 11 72 12 [4,7,0,8,1,0,6,10,3,2] [] [] t183122 = true := by
  dsimp only [t183122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207528_ok,t207529_ok,t207530_ok]
  decide +kernel
def t183121 : CertTree := (.branch false t207525 [(5,t207526),(7,t207527)])
theorem t183121_ok : checkTreeNode 11 72 12 [4,7,10,8,1,0,6,0,3,2] [] [] t183121 = true := by
  dsimp only [t183121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207525_ok,t207526_ok,t207527_ok]
  decide +kernel
def t183120 : CertTree := (.branch false t207522 [(5,t207523),(7,t207524)])
theorem t183120_ok : checkTreeNode 11 72 12 [4,7,8,9,1,0,6,0,3,2] [] [] t183120 = true := by
  dsimp only [t183120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207522_ok,t207523_ok,t207524_ok]
  decide +kernel
def t150253 : CertTree := (.branch false t183171 [(3,t183172),(6,t183173),(7,t183174)])
theorem t150253_ok : checkTreeNode 11 72 11 [9,4,6,0,1,7,0,0,3,2] [] [] t150253 = true := by
  dsimp only [t150253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183171_ok,t183172_ok,t183173_ok,t183174_ok]
  decide +kernel
def t150252 : CertTree := (.advance 0 2 t183170)
theorem t150252_ok : checkTreeNode 11 72 11 [7,4,6,0,1,8,0,0,3,2] [] [] t150252 = true := by
  dsimp only [t150252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183170_ok]
  decide +kernel
def t150251 : CertTree := (.branch false t183166 [(2,t183167),(3,t183168),(7,t183169)])
theorem t150251_ok : checkTreeNode 11 72 11 [6,4,0,0,1,8,7,0,3,2] [] [] t150251 = true := by
  dsimp only [t150251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183166_ok,t183167_ok,t183168_ok,t183169_ok]
  decide +kernel
def t150250 : CertTree := (.branch false t183162 [(2,t183163),(5,t183164),(7,t183165)])
theorem t150250_ok : checkTreeNode 11 72 11 [6,4,0,8,1,0,7,0,3,2] [] [] t150250 = true := by
  dsimp only [t150250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183162_ok,t183163_ok,t183164_ok,t183165_ok]
  decide +kernel
def t150249 : CertTree := (.branch false t183158 [(2,t183159),(3,t183160),(6,t183161)])
theorem t150249_ok : checkTreeNode 11 72 11 [6,4,0,0,1,7,0,9,3,2] [] [] t150249 = true := by
  dsimp only [t150249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183158_ok,t183159_ok,t183160_ok,t183161_ok]
  decide +kernel
def t150248 : CertTree := (.branch false t183154 [(2,t183155),(3,t183156),(7,t183157)])
theorem t150248_ok : checkTreeNode 11 72 11 [6,4,0,0,1,7,9,0,3,2] [] [] t150248 = true := by
  dsimp only [t150248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183154_ok,t183155_ok,t183156_ok,t183157_ok]
  decide +kernel
def t150247 : CertTree := (.branch false t183150 [(3,t183151),(6,t183152),(7,t183153)])
theorem t150247_ok : checkTreeNode 11 72 11 [6,4,9,0,1,7,0,0,3,2] [] [] t150247 = true := by
  dsimp only [t150247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183150_ok,t183151_ok,t183152_ok,t183153_ok]
  decide +kernel
def t150246 : CertTree := (.branch false t183146 [(2,t183147),(5,t183148),(6,t183149)])
theorem t150246_ok : checkTreeNode 11 72 11 [6,4,0,7,1,0,0,9,3,2] [] [] t150246 = true := by
  dsimp only [t150246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183146_ok,t183147_ok,t183148_ok,t183149_ok]
  decide +kernel
def t150245 : CertTree := (.branch false t183142 [(2,t183143),(5,t183144),(7,t183145)])
theorem t150245_ok : checkTreeNode 11 72 11 [6,4,0,7,1,0,9,0,3,2] [] [] t150245 = true := by
  dsimp only [t150245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183142_ok,t183143_ok,t183144_ok,t183145_ok]
  decide +kernel
def t150244 : CertTree := (.advance 1 3 t183141)
theorem t150244_ok : checkTreeNode 11 72 11 [6,4,7,0,1,8,0,0,3,2] [] [] t150244 = true := by
  dsimp only [t150244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183141_ok]
  decide +kernel
def t150243 : CertTree := (.conflictDup 0 3 6 9)
theorem t150243_ok : checkTreeNode 11 72 11 [4,8,7,0,1,0,10,6,3,2] [] [] t150243 = true := by
  decide +kernel
def t150242 : CertTree := (.conflictDup 4 6 7 10)
theorem t150242_ok : checkTreeNode 11 72 11 [4,8,7,0,1,10,0,6,3,2] [] [] t150242 = true := by
  decide +kernel
def t150241 : CertTree := (.conflictDup 3 5 7 10)
theorem t150241_ok : checkTreeNode 11 72 11 [4,8,7,10,1,0,0,6,3,2] [] [] t150241 = true := by
  decide +kernel
def t150240 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t150240_ok : checkTreeNode 11 72 11 [4,8,7,0,1,0,0,6,3,2] [10] [] t150240 = true := by
  decide +kernel
def t150239 : CertTree := (.conflictDup 5 7 7 9)
theorem t150239_ok : checkTreeNode 11 72 11 [4,0,9,0,1,7,6,10,3,2] [] [] t150239 = true := by
  decide +kernel
def t150238 : CertTree := (.dual 9997 [(833,p 0x54a41c520c29051a2882),(2500,p 0x1084)] [])
theorem t150238_ok : checkTreeNode 11 72 11 [4,0,9,10,1,7,6,0,3,2] [] [] t150238 = true := by
  decide +kernel
def t150237 : CertTree := (.conflictDup 0 2 4 7)
theorem t150237_ok : checkTreeNode 11 72 11 [4,10,9,0,1,7,6,0,3,2] [] [] t150237 = true := by
  decide +kernel
def t150236 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t150236_ok : checkTreeNode 11 72 11 [4,0,9,0,1,7,6,0,3,2] [10] [] t150236 = true := by
  decide +kernel
def t150235 : CertTree := (.conflictDup 3 6 6 9)
theorem t150235_ok : checkTreeNode 11 72 11 [4,0,0,7,1,10,6,9,3,2] [] [] t150235 = true := by
  decide +kernel
def t150234 : CertTree := (.conflictDup 2 5 6 9)
theorem t150234_ok : checkTreeNode 11 72 11 [4,0,10,7,1,0,6,9,3,2] [] [] t150234 = true := by
  decide +kernel
def t150233 : CertTree := (.conflictDup 0 2 7 10)
theorem t150233_ok : checkTreeNode 11 72 11 [4,10,0,7,1,0,6,9,3,2] [] [] t150233 = true := by
  decide +kernel
def t150232 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t150232_ok : checkTreeNode 11 72 11 [4,0,0,7,1,0,6,9,3,2] [10] [] t150232 = true := by
  decide +kernel
def t150231 : CertTree := (.branch false t183137 [(1,t183138),(2,t183139),(7,t183140)])
theorem t150231_ok : checkTreeNode 11 72 11 [4,0,0,7,1,9,6,0,3,2] [] [] t150231 = true := by
  dsimp only [t150231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183137_ok,t183138_ok,t183139_ok,t183140_ok]
  decide +kernel
def t150230 : CertTree := (.conflictDup 2 4 6 8)
theorem t150230_ok : checkTreeNode 11 72 11 [4,0,9,7,1,0,6,10,3,2] [] [] t150230 = true := by
  decide +kernel
def t150229 : CertTree := (.conflictDup 2 4 5 7)
theorem t150229_ok : checkTreeNode 11 72 11 [4,0,9,7,1,10,6,0,3,2] [] [] t150229 = true := by
  decide +kernel
def t150228 : CertTree := (.branch false t183134 [(5,t183135),(7,t183136)])
theorem t150228_ok : checkTreeNode 11 72 11 [4,10,9,7,1,0,6,0,3,2] [] [] t150228 = true := by
  dsimp only [t150228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183134_ok,t183135_ok,t183136_ok]
  decide +kernel
def t150227 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t150227_ok : checkTreeNode 11 72 11 [4,0,9,7,1,0,6,0,3,2] [10] [] t150227 = true := by
  decide +kernel
def t150226 : CertTree := (.conflictDup 0 2 7 9)
theorem t150226_ok : checkTreeNode 11 72 11 [4,9,0,7,1,0,6,10,3,2] [] [] t150226 = true := by
  decide +kernel
def t150225 : CertTree := (.advance 4 6 t183133)
theorem t150225_ok : checkTreeNode 11 72 11 [4,9,0,7,1,10,6,0,3,2] [] [] t150225 = true := by
  dsimp only [t150225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183133_ok]
  decide +kernel
def t150224 : CertTree := (.branch false t183130 [(5,t183131),(7,t183132)])
theorem t150224_ok : checkTreeNode 11 72 11 [4,9,10,7,1,0,6,0,3,2] [] [] t150224 = true := by
  dsimp only [t150224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183130_ok,t183131_ok,t183132_ok]
  decide +kernel
def t150223 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t150223_ok : checkTreeNode 11 72 11 [4,9,0,7,1,0,6,0,3,2] [10] [] t150223 = true := by
  decide +kernel
def t150222 : CertTree := (.conflictDup 4 7 7 10)
theorem t150222_ok : checkTreeNode 11 72 11 [4,0,7,0,1,8,6,10,3,2] [] [] t150222 = true := by
  decide +kernel
def t150221 : CertTree := (.dual 9997 [(833,p 0x54a41c520c29051a2882),(2500,p 0x1084)] [])
theorem t150221_ok : checkTreeNode 11 72 11 [4,0,7,10,1,8,6,0,3,2] [] [] t150221 = true := by
  decide +kernel
def t150220 : CertTree := (.conflictDup 0 2 5 7)
theorem t150220_ok : checkTreeNode 11 72 11 [4,10,7,0,1,8,6,0,3,2] [] [] t150220 = true := by
  decide +kernel
def t150219 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t150219_ok : checkTreeNode 11 72 11 [4,0,7,0,1,8,6,0,3,2] [10] [] t150219 = true := by
  decide +kernel
def t150218 : CertTree := (.conflictDup 2 4 7 10)
theorem t150218_ok : checkTreeNode 11 72 11 [4,0,7,8,1,0,6,10,3,2] [] [] t150218 = true := by
  decide +kernel
def t150217 : CertTree := (.conflictDup 2 5 5 7)
theorem t150217_ok : checkTreeNode 11 72 11 [4,0,7,8,1,10,6,0,3,2] [] [] t150217 = true := by
  decide +kernel
def t150216 : CertTree := (.branch false t183127 [(5,t183128),(7,t183129)])
theorem t150216_ok : checkTreeNode 11 72 11 [4,10,7,8,1,0,6,0,3,2] [] [] t150216 = true := by
  dsimp only [t150216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183127_ok,t183128_ok,t183129_ok]
  decide +kernel
def t150215 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t150215_ok : checkTreeNode 11 72 11 [4,0,7,8,1,0,6,0,3,2] [10] [] t150215 = true := by
  decide +kernel
def t150214 : CertTree := (.branch false t183124 [(5,t183125),(7,t183126)])
theorem t150214_ok : checkTreeNode 11 72 11 [4,8,7,9,1,0,6,0,3,2] [] [] t150214 = true := by
  dsimp only [t150214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183124_ok,t183125_ok,t183126_ok]
  decide +kernel
def t150213 : CertTree := (.conflictDup 4 7 7 10)
theorem t150213_ok : checkTreeNode 11 72 11 [4,7,0,0,1,8,6,10,3,2] [] [] t150213 = true := by
  decide +kernel
def t150212 : CertTree := (.conflictDup 0 2 3 5)
theorem t150212_ok : checkTreeNode 11 72 11 [4,7,0,10,1,8,6,0,3,2] [] [] t150212 = true := by
  decide +kernel
def t150211 : CertTree := (.advance 0 2 t183123)
theorem t150211_ok : checkTreeNode 11 72 11 [4,7,10,0,1,8,6,0,3,2] [] [] t150211 = true := by
  dsimp only [t150211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183123_ok]
  decide +kernel
def t150210 : CertTree := (.dual 9997 [(571,p 0x2a520e290614828f34618830c2),(858,p 0x14840d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t150210_ok : checkTreeNode 11 72 11 [4,7,0,0,1,8,6,0,3,2] [10] [] t150210 = true := by
  decide +kernel
def t150209 : CertTree := (.advance 0 2 t183122)
theorem t150209_ok : checkTreeNode 11 72 11 [4,7,0,8,1,0,6,10,3,2] [] [] t150209 = true := by
  dsimp only [t150209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183122_ok]
  decide +kernel
def t150208 : CertTree := (.conflictDup 0 2 4 6)
theorem t150208_ok : checkTreeNode 11 72 11 [4,7,0,8,1,10,6,0,3,2] [] [] t150208 = true := by
  decide +kernel
def t150207 : CertTree := (.advance 0 2 t183121)
theorem t150207_ok : checkTreeNode 11 72 11 [4,7,10,8,1,0,6,0,3,2] [] [] t150207 = true := by
  dsimp only [t150207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183121_ok]
  decide +kernel
def t150206 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t150206_ok : checkTreeNode 11 72 11 [4,7,0,8,1,0,6,0,3,2] [10] [] t150206 = true := by
  decide +kernel
def t150205 : CertTree := (.advance 0 2 t183120)
theorem t150205_ok : checkTreeNode 11 72 11 [4,7,8,9,1,0,6,0,3,2] [] [] t150205 = true := by
  dsimp only [t150205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183120_ok]
  decide +kernel
def t111061 : CertTree := (.conflictDup 0 2 7 9)
theorem t111061_ok : checkTreeNode 11 72 10 [8,4,6,0,1,0,7,9,3,2] [] [] t111061 = true := by
  decide +kernel
def t111060 : CertTree := (.conflictDup 1 3 4 6)
theorem t111060_ok : checkTreeNode 11 72 10 [8,4,6,0,1,9,7,0,3,2] [] [] t111060 = true := by
  decide +kernel
def t111059 : CertTree := (.conflictDup 1 3 3 5)
theorem t111059_ok : checkTreeNode 11 72 10 [8,4,6,9,1,0,7,0,3,2] [] [] t111059 = true := by
  decide +kernel
def t111058 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t111058_ok : checkTreeNode 11 72 10 [8,4,6,0,1,0,7,0,3,2] [9] [] t111058 = true := by
  decide +kernel
def t111057 : CertTree := (.dual 10005 [(556,p 0x1528e614728f18830c410d),(555,p 0x1e39cc1ce50c4207),(556,p 0xf1ce60a4207),(3333,p 0x3)] [])
theorem t111057_ok : checkTreeNode 11 72 10 [0,4,6,0,1,7,0,9,3,2] [] [] t111057 = true := by
  decide +kernel
def t111056 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830c410d),(715,p 0x128407),(3571,p 0x3)] [])
theorem t111056_ok : checkTreeNode 11 72 10 [0,4,6,0,1,7,9,0,3,2] [] [] t111056 = true := by
  decide +kernel
def t111055 : CertTree := (.conflictDup 1 3 3 5)
theorem t111055_ok : checkTreeNode 11 72 10 [0,4,6,9,1,7,0,0,3,2] [] [] t111055 = true := by
  decide +kernel
def t111054 : CertTree := (.advance 1 3 t150253)
theorem t111054_ok : checkTreeNode 11 72 10 [9,4,6,0,1,7,0,0,3,2] [] [] t111054 = true := by
  dsimp only [t111054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150253_ok]
  decide +kernel
def t111053 : CertTree := (.dual 30 [(1,p 0x55528e610728f18830a410b),(2,p 0x55520e60e728d1483084109),(2,p 0x54f1ce60a4207),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t111053_ok : checkTreeNode 11 72 10 [0,4,6,0,1,7,0,0,3,2] [9] [] t111053 = true := by
  decide +kernel
def t111052 : CertTree := (.conflictDup 0 3 6 8)
theorem t111052_ok : checkTreeNode 11 72 10 [7,4,6,0,1,0,8,9,3,2] [] [] t111052 = true := by
  decide +kernel
def t111051 : CertTree := (.conflictDup 0 3 5 7)
theorem t111051_ok : checkTreeNode 11 72 10 [7,4,6,0,1,9,8,0,3,2] [] [] t111051 = true := by
  decide +kernel
def t111050 : CertTree := (.conflictDup 1 3 3 5)
theorem t111050_ok : checkTreeNode 11 72 10 [7,4,6,9,1,0,8,0,3,2] [] [] t111050 = true := by
  decide +kernel
def t111049 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t111049_ok : checkTreeNode 11 72 10 [7,4,6,0,1,0,8,0,3,2] [9] [] t111049 = true := by
  decide +kernel
def t111048 : CertTree := (.advance 1 3 t150252)
theorem t111048_ok : checkTreeNode 11 72 10 [7,4,6,0,1,8,0,0,3,2] [] [] t111048 = true := by
  dsimp only [t111048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150252_ok]
  decide +kernel
def t111047 : CertTree := (.advance 0 2 t150251)
theorem t111047_ok : checkTreeNode 11 72 10 [6,4,0,0,1,8,7,0,3,2] [] [] t111047 = true := by
  dsimp only [t111047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150251_ok]
  decide +kernel
def t111046 : CertTree := (.advance 0 2 t150250)
theorem t111046_ok : checkTreeNode 11 72 10 [6,4,0,8,1,0,7,0,3,2] [] [] t111046 = true := by
  dsimp only [t111046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150250_ok]
  decide +kernel
def t111045 : CertTree := (.conflictDup 1 3 7 9)
theorem t111045_ok : checkTreeNode 11 72 10 [6,4,8,0,1,0,7,9,3,2] [] [] t111045 = true := by
  decide +kernel
def t111044 : CertTree := (.conflictDup 0 2 4 6)
theorem t111044_ok : checkTreeNode 11 72 10 [6,4,8,0,1,9,7,0,3,2] [] [] t111044 = true := by
  decide +kernel
def t111043 : CertTree := (.conflictDup 0 2 3 5)
theorem t111043_ok : checkTreeNode 11 72 10 [6,4,8,9,1,0,7,0,3,2] [] [] t111043 = true := by
  decide +kernel
def t111042 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t111042_ok : checkTreeNode 11 72 10 [6,4,8,0,1,0,7,0,3,2] [9] [] t111042 = true := by
  decide +kernel
def t111041 : CertTree := (.advance 0 2 t150249)
theorem t111041_ok : checkTreeNode 11 72 10 [6,4,0,0,1,7,0,9,3,2] [] [] t111041 = true := by
  dsimp only [t111041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150249_ok]
  decide +kernel
def t111040 : CertTree := (.advance 0 2 t150248)
theorem t111040_ok : checkTreeNode 11 72 10 [6,4,0,0,1,7,9,0,3,2] [] [] t111040 = true := by
  dsimp only [t111040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150248_ok]
  decide +kernel
def t111039 : CertTree := (.conflictDup 0 2 3 5)
theorem t111039_ok : checkTreeNode 11 72 10 [6,4,0,9,1,7,0,0,3,2] [] [] t111039 = true := by
  decide +kernel
def t111038 : CertTree := (.advance 0 2 t150247)
theorem t111038_ok : checkTreeNode 11 72 10 [6,4,9,0,1,7,0,0,3,2] [] [] t111038 = true := by
  dsimp only [t111038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150247_ok]
  decide +kernel
def t111037 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111037_ok : checkTreeNode 11 72 10 [6,4,0,0,1,7,0,0,3,2] [9] [] t111037 = true := by
  decide +kernel
def t111036 : CertTree := (.advance 0 2 t150246)
theorem t111036_ok : checkTreeNode 11 72 10 [6,4,0,7,1,0,0,9,3,2] [] [] t111036 = true := by
  dsimp only [t111036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150246_ok]
  decide +kernel
def t111035 : CertTree := (.advance 0 2 t150245)
theorem t111035_ok : checkTreeNode 11 72 10 [6,4,0,7,1,0,9,0,3,2] [] [] t111035 = true := by
  dsimp only [t111035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150245_ok]
  decide +kernel
def t111034 : CertTree := (.conflictDup 0 2 4 6)
theorem t111034_ok : checkTreeNode 11 72 10 [6,4,0,7,1,9,0,0,3,2] [] [] t111034 = true := by
  decide +kernel
def t111033 : CertTree := (.dual 6 [(1,p 0xaaa78e62863103186)] [])
theorem t111033_ok : checkTreeNode 11 72 10 [6,4,9,7,1,0,0,0,3,2] [] [] t111033 = true := by
  decide +kernel
def t111032 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111032_ok : checkTreeNode 11 72 10 [6,4,0,7,1,0,0,0,3,2] [9] [] t111032 = true := by
  decide +kernel
def t111031 : CertTree := (.conflictDup 0 3 6 8)
theorem t111031_ok : checkTreeNode 11 72 10 [6,4,7,0,1,0,8,9,3,2] [] [] t111031 = true := by
  decide +kernel
def t111030 : CertTree := (.conflictDup 0 3 5 7)
theorem t111030_ok : checkTreeNode 11 72 10 [6,4,7,0,1,9,8,0,3,2] [] [] t111030 = true := by
  decide +kernel
def t111029 : CertTree := (.conflictDup 0 2 3 5)
theorem t111029_ok : checkTreeNode 11 72 10 [6,4,7,9,1,0,8,0,3,2] [] [] t111029 = true := by
  decide +kernel
def t111028 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t111028_ok : checkTreeNode 11 72 10 [6,4,7,0,1,0,8,0,3,2] [9] [] t111028 = true := by
  decide +kernel
def t111027 : CertTree := (.advance 0 2 t150244)
theorem t111027_ok : checkTreeNode 11 72 10 [6,4,7,0,1,8,0,0,3,2] [] [] t111027 = true := by
  dsimp only [t111027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150244_ok]
  decide +kernel
def t111026 : CertTree := (.branch false t150240 [(3,t150241),(5,t150242),(6,t150243)])
theorem t111026_ok : checkTreeNode 11 72 10 [4,8,7,0,1,0,0,6,3,2] [] [] t111026 = true := by
  dsimp only [t111026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150240_ok,t150241_ok,t150242_ok,t150243_ok]
  decide +kernel
def t111025 : CertTree := (.conflictDup 4 7 7 10)
theorem t111025_ok : checkTreeNode 11 72 10 [4,0,0,0,1,7,6,9,3,2] [] [] t111025 = true := by
  decide +kernel
def t111024 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941079a2882),(1429,p 0xe1084),(2143,p 0x1084)] [])
theorem t111024_ok : checkTreeNode 11 72 10 [4,0,0,9,1,7,6,0,3,2] [] [] t111024 = true := by
  decide +kernel
def t111023 : CertTree := (.branch false t150236 [(1,t150237),(3,t150238),(7,t150239)])
theorem t111023_ok : checkTreeNode 11 72 10 [4,0,9,0,1,7,6,0,3,2] [] [] t111023 = true := by
  dsimp only [t111023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150236_ok,t150237_ok,t150238_ok,t150239_ok]
  decide +kernel
def t111022 : CertTree := (.conflictDup 0 2 5 7)
theorem t111022_ok : checkTreeNode 11 72 10 [4,9,0,0,1,7,6,0,3,2] [] [] t111022 = true := by
  decide +kernel
def t111021 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e6962882),(2,p 0x2a520e21061a5922082),(2,p 0x29081638e1882),(1,p 0x10840a1082)] [])
theorem t111021_ok : checkTreeNode 11 72 10 [4,0,0,0,1,7,6,0,3,2] [9] [] t111021 = true := by
  decide +kernel
def t111020 : CertTree := (.branch false t150232 [(1,t150233),(2,t150234),(5,t150235)])
theorem t111020_ok : checkTreeNode 11 72 10 [4,0,0,7,1,0,6,9,3,2] [] [] t111020 = true := by
  dsimp only [t111020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150232_ok,t150233_ok,t150234_ok,t150235_ok]
  decide +kernel
def t111019 : CertTree := (.advance 4 6 t150231)
theorem t111019_ok : checkTreeNode 11 72 10 [4,0,0,7,1,9,6,0,3,2] [] [] t111019 = true := by
  dsimp only [t111019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150231_ok]
  decide +kernel
def t111018 : CertTree := (.branch false t150227 [(1,t150228),(5,t150229),(7,t150230)])
theorem t111018_ok : checkTreeNode 11 72 10 [4,0,9,7,1,0,6,0,3,2] [] [] t111018 = true := by
  dsimp only [t111018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150227_ok,t150228_ok,t150229_ok,t150230_ok]
  decide +kernel
def t111017 : CertTree := (.branch false t150223 [(2,t150224),(5,t150225),(7,t150226)])
theorem t111017_ok : checkTreeNode 11 72 10 [4,9,0,7,1,0,6,0,3,2] [] [] t111017 = true := by
  dsimp only [t111017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150223_ok,t150224_ok,t150225_ok,t150226_ok]
  decide +kernel
def t111016 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t111016_ok : checkTreeNode 11 72 10 [4,0,0,7,1,0,6,0,3,2] [9] [] t111016 = true := by
  decide +kernel
def t111015 : CertTree := (.branch false t150219 [(1,t150220),(3,t150221),(7,t150222)])
theorem t111015_ok : checkTreeNode 11 72 10 [4,0,7,0,1,8,6,0,3,2] [] [] t111015 = true := by
  dsimp only [t111015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150219_ok,t150220_ok,t150221_ok,t150222_ok]
  decide +kernel
def t111014 : CertTree := (.branch false t150215 [(1,t150216),(5,t150217),(7,t150218)])
theorem t111014_ok : checkTreeNode 11 72 10 [4,0,7,8,1,0,6,0,3,2] [] [] t111014 = true := by
  dsimp only [t111014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150215_ok,t150216_ok,t150217_ok,t150218_ok]
  decide +kernel
def t111013 : CertTree := (.conflictDup 0 2 7 9)
theorem t111013_ok : checkTreeNode 11 72 10 [4,8,7,0,1,0,6,9,3,2] [] [] t111013 = true := by
  decide +kernel
def t111012 : CertTree := (.conflictDup 1 3 5 7)
theorem t111012_ok : checkTreeNode 11 72 10 [4,8,7,0,1,9,6,0,3,2] [] [] t111012 = true := by
  decide +kernel
def t111011 : CertTree := (.advance 3 5 t150214)
theorem t111011_ok : checkTreeNode 11 72 10 [4,8,7,9,1,0,6,0,3,2] [] [] t111011 = true := by
  dsimp only [t111011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150214_ok]
  decide +kernel
def t111010 : CertTree := (.dual 10002 [(1429,p 0xa94838f1cc51a2906),(1428,p 0x42103463142908)] [])
theorem t111010_ok : checkTreeNode 11 72 10 [4,8,7,0,1,0,6,0,3,2] [9] [] t111010 = true := by
  decide +kernel
def t111009 : CertTree := (.branch false t150210 [(2,t150211),(3,t150212),(7,t150213)])
theorem t111009_ok : checkTreeNode 11 72 10 [4,7,0,0,1,8,6,0,3,2] [] [] t111009 = true := by
  dsimp only [t111009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150210_ok,t150211_ok,t150212_ok,t150213_ok]
  decide +kernel
def t111008 : CertTree := (.branch false t150206 [(2,t150207),(5,t150208),(7,t150209)])
theorem t111008_ok : checkTreeNode 11 72 10 [4,7,0,8,1,0,6,0,3,2] [] [] t111008 = true := by
  dsimp only [t111008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150206_ok,t150207_ok,t150208_ok,t150209_ok]
  decide +kernel
def t111007 : CertTree := (.conflictDup 1 3 6 8)
theorem t111007_ok : checkTreeNode 11 72 10 [4,7,8,0,1,0,6,9,3,2] [] [] t111007 = true := by
  decide +kernel
def t111006 : CertTree := (.conflictDup 1 3 5 7)
theorem t111006_ok : checkTreeNode 11 72 10 [4,7,8,0,1,9,6,0,3,2] [] [] t111006 = true := by
  decide +kernel
def t111005 : CertTree := (.advance 3 5 t150205)
theorem t111005_ok : checkTreeNode 11 72 10 [4,7,8,9,1,0,6,0,3,2] [] [] t111005 = true := by
  dsimp only [t111005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150205_ok]
  decide +kernel
def t111004 : CertTree := (.dual 10002 [(1429,p 0xa94838f1cc51a2906),(1428,p 0x42103463142908)] [])
theorem t111004_ok : checkTreeNode 11 72 10 [4,7,8,0,1,0,6,0,3,2] [9] [] t111004 = true := by
  decide +kernel
def t71310 : CertTree := (.dual 10000 [(294,p 0x78e628b14830a4109),(1471,p 0x78e628b1083084107),(588,p 0x78c62891083084107),(294,p 0x18c6084207),(882,p 0xc6305)] [])
theorem t71310_ok : checkTreeNode 11 72 9 [0,4,6,0,1,0,7,8,3,2] [] [] t71310 = true := by
  decide +kernel
def t71309 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830c410d),(715,p 0x128407),(3571,p 0x3)] [])
theorem t71309_ok : checkTreeNode 11 72 9 [0,4,6,0,1,8,7,0,3,2] [] [] t71309 = true := by
  decide +kernel
def t71308 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t71308_ok : checkTreeNode 11 72 9 [0,4,6,8,1,0,7,0,3,2] [] [] t71308 = true := by
  decide +kernel
def t71307 : CertTree := (.branch false t111058 [(3,t111059),(5,t111060),(7,t111061)])
theorem t71307_ok : checkTreeNode 11 72 9 [8,4,6,0,1,0,7,0,3,2] [] [] t71307 = true := by
  dsimp only [t71307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111058_ok,t111059_ok,t111060_ok,t111061_ok]
  decide +kernel
def t71306 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t71306_ok : checkTreeNode 11 72 9 [0,4,6,0,1,0,7,0,3,2] [8] [] t71306 = true := by
  decide +kernel
def t71305 : CertTree := (.branch false t111053 [(0,t111054),(3,t111055),(6,t111056),(7,t111057)])
theorem t71305_ok : checkTreeNode 11 72 9 [0,4,6,0,1,7,0,0,3,2] [] [] t71305 = true := by
  dsimp only [t71305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111053_ok,t111054_ok,t111055_ok,t111056_ok,t111057_ok]
  decide +kernel
def t71304 : CertTree := (.conflictDup 0 2 7 9)
theorem t71304_ok : checkTreeNode 11 72 9 [7,4,6,0,1,0,0,8,3,2] [] [] t71304 = true := by
  decide +kernel
def t71303 : CertTree := (.branch false t111049 [(3,t111050),(5,t111051),(7,t111052)])
theorem t71303_ok : checkTreeNode 11 72 9 [7,4,6,0,1,0,8,0,3,2] [] [] t71303 = true := by
  dsimp only [t71303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111049_ok,t111050_ok,t111051_ok,t111052_ok]
  decide +kernel
def t71302 : CertTree := (.advance 4 6 t111048)
theorem t71302_ok : checkTreeNode 11 72 9 [7,4,6,0,1,8,0,0,3,2] [] [] t71302 = true := by
  dsimp only [t71302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111048_ok]
  decide +kernel
def t71301 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t71301_ok : checkTreeNode 11 72 9 [7,4,6,8,1,0,0,0,3,2] [] [] t71301 = true := by
  decide +kernel
def t71300 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t71300_ok : checkTreeNode 11 72 9 [7,4,6,0,1,0,0,0,3,2] [8] [] t71300 = true := by
  decide +kernel
def t71299 : CertTree := (.dual 2 [(1,p 0x34631458e18c4)] [])
theorem t71299_ok : checkTreeNode 11 72 9 [6,4,0,0,1,0,7,8,3,2] [] [] t71299 = true := by
  decide +kernel
def t71298 : CertTree := (.advance 4 6 t111047)
theorem t71298_ok : checkTreeNode 11 72 9 [6,4,0,0,1,8,7,0,3,2] [] [] t71298 = true := by
  dsimp only [t71298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111047_ok]
  decide +kernel
def t71297 : CertTree := (.advance 3 5 t111046)
theorem t71297_ok : checkTreeNode 11 72 9 [6,4,0,8,1,0,7,0,3,2] [] [] t71297 = true := by
  dsimp only [t71297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111046_ok]
  decide +kernel
def t71296 : CertTree := (.branch false t111042 [(3,t111043),(5,t111044),(7,t111045)])
theorem t71296_ok : checkTreeNode 11 72 9 [6,4,8,0,1,0,7,0,3,2] [] [] t71296 = true := by
  dsimp only [t71296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111042_ok,t111043_ok,t111044_ok,t111045_ok]
  decide +kernel
def t71295 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t71295_ok : checkTreeNode 11 72 9 [6,4,0,0,1,0,7,0,3,2] [8] [] t71295 = true := by
  decide +kernel
def t71294 : CertTree := (.branch false t111037 [(2,t111038),(3,t111039),(6,t111040),(7,t111041)])
theorem t71294_ok : checkTreeNode 11 72 9 [6,4,0,0,1,7,0,0,3,2] [] [] t71294 = true := by
  dsimp only [t71294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111037_ok,t111038_ok,t111039_ok,t111040_ok,t111041_ok]
  decide +kernel
def t71293 : CertTree := (.branch false t111032 [(2,t111033),(5,t111034),(6,t111035),(7,t111036)])
theorem t71293_ok : checkTreeNode 11 72 9 [6,4,0,7,1,0,0,0,3,2] [] [] t71293 = true := by
  dsimp only [t71293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111032_ok,t111033_ok,t111034_ok,t111035_ok,t111036_ok]
  decide +kernel
def t71292 : CertTree := (.conflictDup 1 3 7 9)
theorem t71292_ok : checkTreeNode 11 72 9 [6,4,7,0,1,0,0,8,3,2] [] [] t71292 = true := by
  decide +kernel
def t71291 : CertTree := (.branch false t111028 [(3,t111029),(5,t111030),(7,t111031)])
theorem t71291_ok : checkTreeNode 11 72 9 [6,4,7,0,1,0,8,0,3,2] [] [] t71291 = true := by
  dsimp only [t71291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111028_ok,t111029_ok,t111030_ok,t111031_ok]
  decide +kernel
def t71290 : CertTree := (.advance 4 6 t111027)
theorem t71290_ok : checkTreeNode 11 72 9 [6,4,7,0,1,8,0,0,3,2] [] [] t71290 = true := by
  dsimp only [t71290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111027_ok]
  decide +kernel
def t71289 : CertTree := (.dual 5 [(1,p 0x5533c73143188)] [])
theorem t71289_ok : checkTreeNode 11 72 9 [6,4,7,8,1,0,0,0,3,2] [] [] t71289 = true := by
  decide +kernel
def t71288 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t71288_ok : checkTreeNode 11 72 9 [6,4,7,0,1,0,0,0,3,2] [8] [] t71288 = true := by
  decide +kernel
def t71287 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t71287_ok : checkTreeNode 11 72 9 [4,0,7,0,1,0,8,6,3,2] [] [] t71287 = true := by
  decide +kernel
def t71286 : CertTree := (.conflictDup 4 6 7 9)
theorem t71286_ok : checkTreeNode 11 72 9 [4,0,7,0,1,8,0,6,3,2] [] [] t71286 = true := by
  decide +kernel
def t71285 : CertTree := (.conflictDup 3 5 7 9)
theorem t71285_ok : checkTreeNode 11 72 9 [4,0,7,8,1,0,0,6,3,2] [] [] t71285 = true := by
  decide +kernel
def t71284 : CertTree := (.advance 7 9 t111026)
theorem t71284_ok : checkTreeNode 11 72 9 [4,8,7,0,1,0,0,6,3,2] [] [] t71284 = true := by
  dsimp only [t71284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111026_ok]
  decide +kernel
def t71283 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t71283_ok : checkTreeNode 11 72 9 [4,0,7,0,1,0,0,6,3,2] [8] [] t71283 = true := by
  decide +kernel
def t71282 : CertTree := (.branch false t111021 [(1,t111022),(2,t111023),(3,t111024),(7,t111025)])
theorem t71282_ok : checkTreeNode 11 72 9 [4,0,0,0,1,7,6,0,3,2] [] [] t71282 = true := by
  dsimp only [t71282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111021_ok,t111022_ok,t111023_ok,t111024_ok,t111025_ok]
  decide +kernel
def t71281 : CertTree := (.branch false t111016 [(1,t111017),(2,t111018),(5,t111019),(7,t111020)])
theorem t71281_ok : checkTreeNode 11 72 9 [4,0,0,7,1,0,6,0,3,2] [] [] t71281 = true := by
  dsimp only [t71281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111016_ok,t111017_ok,t111018_ok,t111019_ok,t111020_ok]
  decide +kernel
def t71280 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t71280_ok : checkTreeNode 11 72 9 [4,0,7,0,1,0,6,8,3,2] [] [] t71280 = true := by
  decide +kernel
def t71279 : CertTree := (.advance 4 6 t111015)
theorem t71279_ok : checkTreeNode 11 72 9 [4,0,7,0,1,8,6,0,3,2] [] [] t71279 = true := by
  dsimp only [t71279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111015_ok]
  decide +kernel
def t71278 : CertTree := (.advance 3 5 t111014)
theorem t71278_ok : checkTreeNode 11 72 9 [4,0,7,8,1,0,6,0,3,2] [] [] t71278 = true := by
  dsimp only [t71278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111014_ok]
  decide +kernel
def t71277 : CertTree := (.branch false t111010 [(3,t111011),(5,t111012),(7,t111013)])
theorem t71277_ok : checkTreeNode 11 72 9 [4,8,7,0,1,0,6,0,3,2] [] [] t71277 = true := by
  dsimp only [t71277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111010_ok,t111011_ok,t111012_ok,t111013_ok]
  decide +kernel
def t71276 : CertTree := (.dual 10000 [(769,p 0x54a41ca90628f1883162882),(385,p 0x54a41c78e628b14830e1882)] [])
theorem t71276_ok : checkTreeNode 11 72 9 [4,0,7,0,1,0,6,0,3,2] [8] [] t71276 = true := by
  decide +kernel
def t71275 : CertTree := (.conflictDup 0 2 7 9)
theorem t71275_ok : checkTreeNode 11 72 9 [4,7,0,0,1,0,6,8,3,2] [] [] t71275 = true := by
  decide +kernel
def t71274 : CertTree := (.advance 4 6 t111009)
theorem t71274_ok : checkTreeNode 11 72 9 [4,7,0,0,1,8,6,0,3,2] [] [] t71274 = true := by
  dsimp only [t71274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111009_ok]
  decide +kernel
def t71273 : CertTree := (.advance 3 5 t111008)
theorem t71273_ok : checkTreeNode 11 72 9 [4,7,0,8,1,0,6,0,3,2] [] [] t71273 = true := by
  dsimp only [t71273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111008_ok]
  decide +kernel
def t71272 : CertTree := (.branch false t111004 [(3,t111005),(5,t111006),(7,t111007)])
theorem t71272_ok : checkTreeNode 11 72 9 [4,7,8,0,1,0,6,0,3,2] [] [] t71272 = true := by
  dsimp only [t71272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111004_ok,t111005_ok,t111006_ok,t111007_ok]
  decide +kernel
def t71271 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x54841c78e628b1c318818c2)] [])
theorem t71271_ok : checkTreeNode 11 72 9 [4,7,0,0,1,0,6,0,3,2] [8] [] t71271 = true := by
  decide +kernel
def t39303 : CertTree := (.conflictDup 1 3 7 9)
theorem t39303_ok : checkTreeNode 11 72 8 [0,4,6,0,1,0,0,7,3,2] [] [] t39303 = true := by
  decide +kernel
def t39302 : CertTree := (.branch false t71306 [(0,t71307),(3,t71308),(5,t71309),(7,t71310)])
theorem t39302_ok : checkTreeNode 11 72 8 [0,4,6,0,1,0,7,0,3,2] [] [] t39302 = true := by
  dsimp only [t39302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71306_ok,t71307_ok,t71308_ok,t71309_ok,t71310_ok]
  decide +kernel
def t39301 : CertTree := (.advance 4 6 t71305)
theorem t39301_ok : checkTreeNode 11 72 8 [0,4,6,0,1,7,0,0,3,2] [] [] t39301 = true := by
  dsimp only [t39301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71305_ok]
  decide +kernel
def t39300 : CertTree := (.dual 30 [(1,p 0x2aaaa418a1cc40c618b),(2,p 0x155511cc50c6209),(2,p 0xa9e78c6287),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t39300_ok : checkTreeNode 11 72 8 [0,4,6,7,1,0,0,0,3,2] [] [] t39300 = true := by
  decide +kernel
def t39299 : CertTree := (.branch false t71300 [(3,t71301),(5,t71302),(6,t71303),(7,t71304)])
theorem t39299_ok : checkTreeNode 11 72 8 [7,4,6,0,1,0,0,0,3,2] [] [] t39299 = true := by
  dsimp only [t39299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71300_ok,t71301_ok,t71302_ok,t71303_ok,t71304_ok]
  decide +kernel
def t39298 : CertTree := (.dual 30 [(1,p 0xaaaa90628f18830a410b),(2,p 0xaaa88e628d1483084109),(2,p 0x153cf18c50a4207),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t39298_ok : checkTreeNode 11 72 8 [0,4,6,0,1,0,0,0,3,2] [7] [] t39298 = true := by
  decide +kernel
def t39297 : CertTree := (.conflictDup 0 2 7 9)
theorem t39297_ok : checkTreeNode 11 72 8 [6,4,0,0,1,0,0,7,3,2] [] [] t39297 = true := by
  decide +kernel
def t39296 : CertTree := (.branch false t71295 [(2,t71296),(3,t71297),(5,t71298),(7,t71299)])
theorem t39296_ok : checkTreeNode 11 72 8 [6,4,0,0,1,0,7,0,3,2] [] [] t39296 = true := by
  dsimp only [t39296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71295_ok,t71296_ok,t71297_ok,t71298_ok,t71299_ok]
  decide +kernel
def t39295 : CertTree := (.advance 4 6 t71294)
theorem t39295_ok : checkTreeNode 11 72 8 [6,4,0,0,1,7,0,0,3,2] [] [] t39295 = true := by
  dsimp only [t39295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71294_ok]
  decide +kernel
def t39294 : CertTree := (.advance 3 5 t71293)
theorem t39294_ok : checkTreeNode 11 72 8 [6,4,0,7,1,0,0,0,3,2] [] [] t39294 = true := by
  dsimp only [t39294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71293_ok]
  decide +kernel
def t39293 : CertTree := (.branch false t71288 [(3,t71289),(5,t71290),(6,t71291),(7,t71292)])
theorem t39293_ok : checkTreeNode 11 72 8 [6,4,7,0,1,0,0,0,3,2] [] [] t39293 = true := by
  dsimp only [t39293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71288_ok,t71289_ok,t71290_ok,t71291_ok,t71292_ok]
  decide +kernel
def t39292 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t39292_ok : checkTreeNode 11 72 8 [6,4,0,0,1,0,0,0,3,2] [7] [] t39292 = true := by
  decide +kernel
def t39291 : CertTree := (.dual 10000 [(1667,p 0xf1cc51658e1082),(1666,p 0xd18c51638e1082)] [])
theorem t39291_ok : checkTreeNode 11 72 8 [4,0,0,0,1,0,7,6,3,2] [] [] t39291 = true := by
  decide +kernel
def t39290 : CertTree := (.dual 40 [(2,p 0x2a51cc28e51a58e1882),(15,p 0x1ce71638a1082),(1,p 0x739c38a1082),(14,p 0x18c6)] [])
theorem t39290_ok : checkTreeNode 11 72 8 [4,0,0,0,1,7,0,6,3,2] [] [] t39290 = true := by
  decide +kernel
def t39289 : CertTree := (.dual 9 [(1,p 0x2668c628631058e1082),(1,p 0x1134631458a1082),(2,p 0x1134631438a1082)] [])
theorem t39289_ok : checkTreeNode 11 72 8 [4,0,0,7,1,0,0,6,3,2] [] [] t39289 = true := by
  decide +kernel
def t39288 : CertTree := (.branch false t71283 [(1,t71284),(3,t71285),(5,t71286),(6,t71287)])
theorem t39288_ok : checkTreeNode 11 72 8 [4,0,7,0,1,0,0,6,3,2] [] [] t39288 = true := by
  dsimp only [t39288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71283_ok,t71284_ok,t71285_ok,t71286_ok,t71287_ok]
  decide +kernel
def t39287 : CertTree := (.conflictDup 0 2 7 10)
theorem t39287_ok : checkTreeNode 11 72 8 [4,7,0,0,1,0,0,6,3,2] [] [] t39287 = true := by
  decide +kernel
def t39286 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t39286_ok : checkTreeNode 11 72 8 [4,0,0,0,1,0,0,6,3,2] [7] [] t39286 = true := by
  decide +kernel
def t39285 : CertTree := (.dual 10000 [(1667,p 0xf1cc51658e1082),(1666,p 0xd18c51638e1082)] [])
theorem t39285_ok : checkTreeNode 11 72 8 [4,0,0,0,1,0,6,7,3,2] [] [] t39285 = true := by
  decide +kernel
def t39284 : CertTree := (.advance 4 6 t71282)
theorem t39284_ok : checkTreeNode 11 72 8 [4,0,0,0,1,7,6,0,3,2] [] [] t39284 = true := by
  dsimp only [t39284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71282_ok]
  decide +kernel
def t39283 : CertTree := (.advance 3 5 t71281)
theorem t39283_ok : checkTreeNode 11 72 8 [4,0,0,7,1,0,6,0,3,2] [] [] t39283 = true := by
  dsimp only [t39283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71281_ok]
  decide +kernel
def t39282 : CertTree := (.branch false t71276 [(1,t71277),(3,t71278),(5,t71279),(7,t71280)])
theorem t39282_ok : checkTreeNode 11 72 8 [4,0,7,0,1,0,6,0,3,2] [] [] t39282 = true := by
  dsimp only [t39282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71276_ok,t71277_ok,t71278_ok,t71279_ok,t71280_ok]
  decide +kernel
def t39281 : CertTree := (.branch false t71271 [(2,t71272),(3,t71273),(5,t71274),(7,t71275)])
theorem t39281_ok : checkTreeNode 11 72 8 [4,7,0,0,1,0,6,0,3,2] [] [] t39281 = true := by
  dsimp only [t39281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71271_ok,t71272_ok,t71273_ok,t71274_ok,t71275_ok]
  decide +kernel
def t39280 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t39280_ok : checkTreeNode 11 72 8 [4,0,0,0,1,0,6,0,3,2] [7] [] t39280 = true := by
  decide +kernel
def t18971 : CertTree := (.branch false t39298 [(0,t39299),(3,t39300),(5,t39301),(6,t39302),(7,t39303)])
theorem t18971_ok : checkTreeNode 11 72 7 [0,4,6,0,1,0,0,0,3,2] [] [] t18971 = true := by
  dsimp only [t18971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39298_ok,t39299_ok,t39300_ok,t39301_ok,t39302_ok,t39303_ok]
  decide +kernel
def t18970 : CertTree := (.branch false t39292 [(2,t39293),(3,t39294),(5,t39295),(6,t39296),(7,t39297)])
theorem t18970_ok : checkTreeNode 11 72 7 [6,4,0,0,1,0,0,0,3,2] [] [] t18970 = true := by
  dsimp only [t18970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39292_ok,t39293_ok,t39294_ok,t39295_ok,t39296_ok,t39297_ok]
  decide +kernel
def t18969 : CertTree := (.dual 30 [(1,p 0x1555520c51e68a310b),(2,p 0x155511cc51a5883109),(2,p 0x153cf18c5163863107),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t18969_ok : checkTreeNode 11 72 7 [0,4,0,0,1,0,0,0,3,2] [6] [] t18969 = true := by
  decide +kernel
def t18968 : CertTree := (.branch false t39286 [(1,t39287),(2,t39288),(3,t39289),(5,t39290),(6,t39291)])
theorem t18968_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,0,6,3,2] [] [] t18968 = true := by
  dsimp only [t18968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39286_ok,t39287_ok,t39288_ok,t39289_ok,t39290_ok,t39291_ok]
  decide +kernel
def t18967 : CertTree := (.branch false t39280 [(1,t39281),(2,t39282),(3,t39283),(5,t39284),(7,t39285)])
theorem t18967_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,6,0,3,2] [] [] t18967 = true := by
  dsimp only [t18967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39280_ok,t39281_ok,t39282_ok,t39283_ok,t39284_ok,t39285_ok]
  decide +kernel
end Pure11L72
