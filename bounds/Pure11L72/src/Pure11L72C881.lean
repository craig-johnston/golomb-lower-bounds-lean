import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229552 : CertTree := (.conflictDup 2 4 7 10)
theorem t229552_ok : checkTreeNode 11 72 17 [4,1,16,6,8,7,3,9,11,2] [] [] t229552 = true := by
  decide +kernel
def t229551 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229551_ok : checkTreeNode 11 72 17 [4,1,0,6,8,7,3,9,11,2] [16] [] t229551 = true := by
  decide +kernel
def t229543 : CertTree := (.conflictDup 2 4 6 10)
theorem t229543_ok : checkTreeNode 11 72 17 [4,1,16,10,9,3,11,7,6,2] [] [] t229543 = true := by
  decide +kernel
def t229542 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t229542_ok : checkTreeNode 11 72 17 [4,1,0,10,9,3,11,7,6,2] [16] [] t229542 = true := by
  decide +kernel
def t227871 : CertTree := (.branch false t229551 [(2,t229552)])
theorem t227871_ok : checkTreeNode 11 72 16 [4,1,0,6,8,7,3,9,11,2] [] [] t227871 = true := by
  dsimp only [t227871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229551_ok,t229552_ok]
  decide +kernel
def t227870 : CertTree := (.conflictDup 1 4 6 10)
theorem t227870_ok : checkTreeNode 11 72 16 [4,1,15,6,7,11,3,9,8,2] [] [] t227870 = true := by
  decide +kernel
def t227869 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227869_ok : checkTreeNode 11 72 16 [4,1,0,6,7,11,3,9,8,2] [15] [] t227869 = true := by
  decide +kernel
def t227860 : CertTree := (.branch false t229542 [(2,t229543)])
theorem t227860_ok : checkTreeNode 11 72 16 [4,1,0,10,9,3,11,7,6,2] [] [] t227860 = true := by
  dsimp only [t227860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229542_ok,t229543_ok]
  decide +kernel
def t227859 : CertTree := (.conflictDup 3 6 7 10)
theorem t227859_ok : checkTreeNode 11 72 16 [4,1,13,11,9,3,7,15,6,2] [] [] t227859 = true := by
  decide +kernel
def t227858 : CertTree := (.dual 1 [] [])
theorem t227858_ok : checkTreeNode 11 72 16 [4,1,13,11,9,3,7,0,6,2] [15] [] t227858 = true := by
  decide +kernel
def t227857 : CertTree := (.conflictDup 0 3 7 10)
theorem t227857_ok : checkTreeNode 11 72 16 [4,1,15,9,7,3,11,12,6,2] [13] [] t227857 = true := by
  decide +kernel
def t227856 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227856_ok : checkTreeNode 11 72 16 [4,1,0,9,7,3,11,12,6,2] [15,13] [] t227856 = true := by
  decide +kernel
def t224657 : CertTree := (.advance 4 6 t227871)
theorem t224657_ok : checkTreeNode 11 72 15 [4,1,0,6,8,7,3,9,11,2] [] [] t224657 = true := by
  dsimp only [t224657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227871_ok]
  decide +kernel
def t224656 : CertTree := (.branch false t227869 [(2,t227870)])
theorem t224656_ok : checkTreeNode 11 72 15 [4,1,0,6,7,11,3,9,8,2] [] [] t224656 = true := by
  dsimp only [t224656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227869_ok,t227870_ok]
  decide +kernel
def t224638 : CertTree := (.advance 7 10 t227860)
theorem t224638_ok : checkTreeNode 11 72 15 [4,1,0,10,9,3,11,7,6,2] [] [] t224638 = true := by
  dsimp only [t224638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227860_ok]
  decide +kernel
def t224637 : CertTree := (.branch false t227858 [(7,t227859)])
theorem t224637_ok : checkTreeNode 11 72 15 [4,1,13,11,9,3,7,0,6,2] [] [] t224637 = true := by
  dsimp only [t224637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227858_ok,t227859_ok]
  decide +kernel
def t224636 : CertTree := (.conflictDup 5 7 7 10)
theorem t224636_ok : checkTreeNode 11 72 15 [4,1,11,13,7,3,14,9,6,2] [] [] t224636 = true := by
  decide +kernel
def t224635 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t224635_ok : checkTreeNode 11 72 15 [4,1,11,13,7,3,0,9,6,2] [14] [] t224635 = true := by
  decide +kernel
def t224634 : CertTree := (.branch false t227856 [(2,t227857)])
theorem t224634_ok : checkTreeNode 11 72 15 [4,1,0,9,7,3,11,12,6,2] [13] [] t224634 = true := by
  dsimp only [t224634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227856_ok,t227857_ok]
  decide +kernel
def t224633 : CertTree := (.conflictDup 4 7 7 10)
theorem t224633_ok : checkTreeNode 11 72 15 [4,1,0,7,10,3,9,14,6,2] [11] [] t224633 = true := by
  decide +kernel
def t224632 : CertTree := (.conflictDup 1 4 4 7)
theorem t224632_ok : checkTreeNode 11 72 15 [4,1,14,7,10,3,9,0,6,2] [11] [] t224632 = true := by
  decide +kernel
def t224631 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t224631_ok : checkTreeNode 11 72 15 [4,1,0,7,10,3,9,0,6,2] [14,11] [] t224631 = true := by
  decide +kernel
def t224630 : CertTree := (.conflictDup 0 4 7 10)
theorem t224630_ok : checkTreeNode 11 72 15 [4,1,10,7,13,3,9,14,6,2] [] [] t224630 = true := by
  decide +kernel
def t224629 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t224629_ok : checkTreeNode 11 72 15 [4,1,10,7,13,3,9,0,6,2] [14] [] t224629 = true := by
  decide +kernel
def t217327 : CertTree := (.conflictDup 1 3 8 10)
theorem t217327_ok : checkTreeNode 11 72 14 [4,1,13,6,9,8,3,7,12,2] [] [] t217327 = true := by
  decide +kernel
def t217326 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217326_ok : checkTreeNode 11 72 14 [4,1,0,6,9,8,3,7,12,2] [13] [] t217326 = true := by
  decide +kernel
def t217325 : CertTree := (.conflictDup 0 3 7 10)
theorem t217325_ok : checkTreeNode 11 72 14 [4,1,13,6,8,12,3,7,9,2] [] [] t217325 = true := by
  decide +kernel
def t217324 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217324_ok : checkTreeNode 11 72 14 [4,1,0,6,8,12,3,7,9,2] [13] [] t217324 = true := by
  decide +kernel
def t217323 : CertTree := (.advance 3 5 t224657)
theorem t217323_ok : checkTreeNode 11 72 14 [4,1,0,6,8,7,3,9,11,2] [] [] t217323 = true := by
  dsimp only [t217323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224657_ok]
  decide +kernel
def t217322 : CertTree := (.advance 5 7 t224656)
theorem t217322_ok : checkTreeNode 11 72 14 [4,1,0,6,7,11,3,9,8,2] [] [] t217322 = true := by
  dsimp only [t217322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224656_ok]
  decide +kernel
def t217321 : CertTree := (.conflictDup 2 5 7 10)
theorem t217321_ok : checkTreeNode 11 72 14 [4,1,6,10,8,0,3,9,13,2] [] [] t217321 = true := by
  decide +kernel
def t217320 : CertTree := (.conflictDup 1 5 5 8)
theorem t217320_ok : checkTreeNode 11 72 14 [4,1,6,10,8,13,3,9,0,2] [] [] t217320 = true := by
  decide +kernel
def t217319 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t217319_ok : checkTreeNode 11 72 14 [4,1,6,10,8,0,3,9,0,2] [13] [] t217319 = true := by
  decide +kernel
def t217278 : CertTree := (.advance 5 7 t224638)
theorem t217278_ok : checkTreeNode 11 72 14 [4,1,0,10,9,3,11,7,6,2] [] [] t217278 = true := by
  dsimp only [t217278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224638_ok]
  decide +kernel
def t217277 : CertTree := (.conflictDup 2 4 5 9)
theorem t217277_ok : checkTreeNode 11 72 14 [4,1,13,12,11,3,7,9,6,2] [] [] t217277 = true := by
  decide +kernel
def t217276 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217276_ok : checkTreeNode 11 72 14 [4,1,0,12,11,3,7,9,6,2] [13] [] t217276 = true := by
  decide +kernel
def t217275 : CertTree := (.conflictDup 4 7 7 9)
theorem t217275_ok : checkTreeNode 11 72 14 [4,1,0,11,9,3,7,13,6,2] [] [] t217275 = true := by
  decide +kernel
def t217274 : CertTree := (.advance 1 3 t224637)
theorem t217274_ok : checkTreeNode 11 72 14 [4,1,13,11,9,3,7,0,6,2] [] [] t217274 = true := by
  dsimp only [t217274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224637_ok]
  decide +kernel
def t217273 : CertTree := (.dual 2 [(1,p 0x21080e18c4)] [])
theorem t217273_ok : checkTreeNode 11 72 14 [4,1,0,11,9,3,7,0,6,2] [13] [] t217273 = true := by
  decide +kernel
def t217272 : CertTree := (.conflictDup 1 4 7 10)
theorem t217272_ok : checkTreeNode 11 72 14 [4,1,11,9,0,3,7,13,6,2] [] [] t217272 = true := by
  decide +kernel
def t217271 : CertTree := (.conflictDup 0 3 4 6)
theorem t217271_ok : checkTreeNode 11 72 14 [4,1,11,9,13,3,7,0,6,2] [] [] t217271 = true := by
  decide +kernel
def t217270 : CertTree := (.dual 11 [(1,p 0x2a520e25061e3148),(3,p 0x8420314a)] [])
theorem t217270_ok : checkTreeNode 11 72 14 [4,1,11,9,0,3,7,0,6,2] [13] [] t217270 = true := by
  decide +kernel
def t217269 : CertTree := (.conflictDup 1 4 6 9)
theorem t217269_ok : checkTreeNode 11 72 14 [4,1,13,12,7,3,11,9,6,2] [] [] t217269 = true := by
  decide +kernel
def t217268 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t217268_ok : checkTreeNode 11 72 14 [4,1,0,12,7,3,11,9,6,2] [13] [] t217268 = true := by
  decide +kernel
def t217267 : CertTree := (.conflictDup 0 3 5 7)
theorem t217267_ok : checkTreeNode 11 72 14 [4,1,11,0,7,3,13,9,6,2] [] [] t217267 = true := by
  decide +kernel
def t217266 : CertTree := (.branch false t224635 [(6,t224636)])
theorem t217266_ok : checkTreeNode 11 72 14 [4,1,11,13,7,3,0,9,6,2] [] [] t217266 = true := by
  dsimp only [t217266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224635_ok,t224636_ok]
  decide +kernel
def t217265 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t217265_ok : checkTreeNode 11 72 14 [4,1,11,0,7,3,0,9,6,2] [13] [] t217265 = true := by
  decide +kernel
def t217264 : CertTree := (.conflictDup 3 6 7 10)
theorem t217264_ok : checkTreeNode 11 72 14 [4,1,0,11,7,3,9,13,6,2] [] [] t217264 = true := by
  decide +kernel
def t217263 : CertTree := (.conflictDup 0 3 3 5)
theorem t217263_ok : checkTreeNode 11 72 14 [4,1,13,11,7,3,9,0,6,2] [] [] t217263 = true := by
  decide +kernel
def t217262 : CertTree := (.dual 2 [(1,p 0x21080e18c4)] [])
theorem t217262_ok : checkTreeNode 11 72 14 [4,1,0,11,7,3,9,0,6,2] [13] [] t217262 = true := by
  decide +kernel
def t217261 : CertTree := (.conflictDup 0 3 7 9)
theorem t217261_ok : checkTreeNode 11 72 14 [4,1,13,9,7,3,11,12,6,2] [] [] t217261 = true := by
  decide +kernel
def t217260 : CertTree := (.advance 5 7 t224634)
theorem t217260_ok : checkTreeNode 11 72 14 [4,1,0,9,7,3,11,12,6,2] [13] [] t217260 = true := by
  dsimp only [t217260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224634_ok]
  decide +kernel
def t217259 : CertTree := (.branch false t224631 [(2,t224632),(7,t224633)])
theorem t217259_ok : checkTreeNode 11 72 14 [4,1,0,7,10,3,9,0,6,2] [11] [] t217259 = true := by
  dsimp only [t217259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224631_ok,t224632_ok,t224633_ok]
  decide +kernel
def t217258 : CertTree := (.conflictDup 0 4 6 8)
theorem t217258_ok : checkTreeNode 11 72 14 [4,1,10,7,0,3,9,13,6,2] [] [] t217258 = true := by
  decide +kernel
def t217257 : CertTree := (.branch false t224629 [(7,t224630)])
theorem t217257_ok : checkTreeNode 11 72 14 [4,1,10,7,13,3,9,0,6,2] [] [] t217257 = true := by
  dsimp only [t217257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224629_ok,t224630_ok]
  decide +kernel
def t217256 : CertTree := (.dual 11 [(1,p 0x2a520e25061e3148),(3,p 0x8420314a)] [])
theorem t217256_ok : checkTreeNode 11 72 14 [4,1,10,7,0,3,9,0,6,2] [13] [] t217256 = true := by
  decide +kernel
def t202541 : CertTree := (.conflictDup 3 5 6 9)
theorem t202541_ok : checkTreeNode 11 72 13 [4,1,0,6,12,10,3,8,7,2] [] [] t202541 = true := by
  decide +kernel
def t202540 : CertTree := (.conflictDup 0 3 7 10)
theorem t202540_ok : checkTreeNode 11 72 13 [4,1,12,6,0,10,3,8,7,2] [] [] t202540 = true := by
  decide +kernel
def t202539 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202539_ok : checkTreeNode 11 72 13 [4,1,0,6,0,10,3,8,7,2] [12] [] t202539 = true := by
  decide +kernel
def t202538 : CertTree := (.conflictDup 5 7 7 9)
theorem t202538_ok : checkTreeNode 11 72 13 [4,1,0,6,10,12,3,8,7,2] [] [] t202538 = true := by
  decide +kernel
def t202537 : CertTree := (.conflictDup 0 3 7 10)
theorem t202537_ok : checkTreeNode 11 72 13 [4,1,12,6,10,0,3,8,7,2] [] [] t202537 = true := by
  decide +kernel
def t202536 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202536_ok : checkTreeNode 11 72 13 [4,1,0,6,10,0,3,8,7,2] [12] [] t202536 = true := by
  decide +kernel
def t202535 : CertTree := (.conflictDup 4 6 6 9)
theorem t202535_ok : checkTreeNode 11 72 13 [4,1,0,6,12,8,3,10,7,2] [] [] t202535 = true := by
  decide +kernel
def t202534 : CertTree := (.conflictDup 1 4 7 10)
theorem t202534_ok : checkTreeNode 11 72 13 [4,1,12,6,0,8,3,10,7,2] [] [] t202534 = true := by
  decide +kernel
def t202533 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202533_ok : checkTreeNode 11 72 13 [4,1,0,6,0,8,3,10,7,2] [12] [] t202533 = true := by
  decide +kernel
def t202532 : CertTree := (.conflictDup 4 7 7 10)
theorem t202532_ok : checkTreeNode 11 72 13 [4,1,0,6,10,8,3,12,7,2] [] [] t202532 = true := by
  decide +kernel
def t202531 : CertTree := (.conflictDup 2 4 4 6)
theorem t202531_ok : checkTreeNode 11 72 13 [4,1,12,6,10,8,3,0,7,2] [] [] t202531 = true := by
  decide +kernel
def t202530 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t202530_ok : checkTreeNode 11 72 13 [4,1,0,6,10,8,3,0,7,2] [12] [] t202530 = true := by
  decide +kernel
def t202529 : CertTree := (.conflictDup 0 4 7 10)
theorem t202529_ok : checkTreeNode 11 72 13 [4,1,10,6,8,0,3,12,7,2] [] [] t202529 = true := by
  decide +kernel
def t202528 : CertTree := (.conflictDup 0 3 5 7)
theorem t202528_ok : checkTreeNode 11 72 13 [4,1,10,6,8,12,3,0,7,2] [] [] t202528 = true := by
  decide +kernel
def t202527 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t202527_ok : checkTreeNode 11 72 13 [4,1,10,6,8,0,3,0,7,2] [12] [] t202527 = true := by
  decide +kernel
def t202526 : CertTree := (.branch false t217326 [(2,t217327)])
theorem t202526_ok : checkTreeNode 11 72 13 [4,1,0,6,9,8,3,7,12,2] [] [] t202526 = true := by
  dsimp only [t202526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217326_ok,t217327_ok]
  decide +kernel
def t202525 : CertTree := (.conflictDup 2 4 5 8)
theorem t202525_ok : checkTreeNode 11 72 13 [4,1,12,6,9,8,3,7,0,2] [] [] t202525 = true := by
  decide +kernel
def t202524 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202524_ok : checkTreeNode 11 72 13 [4,1,0,6,9,8,3,7,0,2] [12] [] t202524 = true := by
  decide +kernel
def t202523 : CertTree := (.branch false t217324 [(2,t217325)])
theorem t202523_ok : checkTreeNode 11 72 13 [4,1,0,6,8,12,3,7,9,2] [] [] t202523 = true := by
  dsimp only [t202523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217324_ok,t217325_ok]
  decide +kernel
def t202522 : CertTree := (.conflictDup 2 4 7 10)
theorem t202522_ok : checkTreeNode 11 72 13 [4,1,12,6,8,0,3,7,9,2] [] [] t202522 = true := by
  decide +kernel
def t202521 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202521_ok : checkTreeNode 11 72 13 [4,1,0,6,8,0,3,7,9,2] [12] [] t202521 = true := by
  decide +kernel
def t202520 : CertTree := (.conflictDup 3 6 7 10)
theorem t202520_ok : checkTreeNode 11 72 13 [4,1,0,6,9,7,3,8,12,2] [] [] t202520 = true := by
  decide +kernel
def t202519 : CertTree := (.conflictDup 2 4 5 8)
theorem t202519_ok : checkTreeNode 11 72 13 [4,1,12,6,9,7,3,8,0,2] [] [] t202519 = true := by
  decide +kernel
def t202518 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202518_ok : checkTreeNode 11 72 13 [4,1,0,6,9,7,3,8,0,2] [12] [] t202518 = true := by
  decide +kernel
def t202517 : CertTree := (.conflictDup 3 6 7 9)
theorem t202517_ok : checkTreeNode 11 72 13 [4,1,0,6,8,7,3,12,9,2] [] [] t202517 = true := by
  decide +kernel
def t202516 : CertTree := (.conflictDup 2 4 4 7)
theorem t202516_ok : checkTreeNode 11 72 13 [4,1,12,6,8,7,3,0,9,2] [] [] t202516 = true := by
  decide +kernel
def t202515 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t202515_ok : checkTreeNode 11 72 13 [4,1,0,6,8,7,3,0,9,2] [12] [] t202515 = true := by
  decide +kernel
def t202514 : CertTree := (.advance 8 10 t217323)
theorem t202514_ok : checkTreeNode 11 72 13 [4,1,0,6,8,7,3,9,11,2] [] [] t202514 = true := by
  dsimp only [t202514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217323_ok]
  decide +kernel
def t202513 : CertTree := (.advance 3 5 t217322)
theorem t202513_ok : checkTreeNode 11 72 13 [4,1,0,6,7,11,3,9,8,2] [] [] t202513 = true := by
  dsimp only [t202513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217322_ok]
  decide +kernel
def t202512 : CertTree := (.branch false t217319 [(5,t217320),(8,t217321)])
theorem t202512_ok : checkTreeNode 11 72 13 [4,1,6,10,8,0,3,9,0,2] [] [] t202512 = true := by
  dsimp only [t202512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217319_ok,t217320_ok,t217321_ok]
  decide +kernel
def t202431 : CertTree := (.advance 7 9 t217278)
theorem t202431_ok : checkTreeNode 11 72 13 [4,1,0,10,9,3,11,7,6,2] [] [] t202431 = true := by
  dsimp only [t202431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217278_ok]
  decide +kernel
def t202430 : CertTree := (.branch false t217276 [(2,t217277)])
theorem t202430_ok : checkTreeNode 11 72 13 [4,1,0,12,11,3,7,9,6,2] [] [] t202430 = true := by
  dsimp only [t202430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217276_ok,t217277_ok]
  decide +kernel
def t202429 : CertTree := (.conflictDup 0 3 7 10)
theorem t202429_ok : checkTreeNode 11 72 13 [4,1,12,0,11,3,7,9,6,2] [] [] t202429 = true := by
  decide +kernel
def t202428 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t202428_ok : checkTreeNode 11 72 13 [4,1,0,0,11,3,7,9,6,2] [12] [] t202428 = true := by
  decide +kernel
def t202427 : CertTree := (.conflictDup 4 6 7 9)
theorem t202427_ok : checkTreeNode 11 72 13 [4,1,0,11,12,3,7,9,6,2] [] [] t202427 = true := by
  decide +kernel
def t202426 : CertTree := (.conflictDup 0 3 7 10)
theorem t202426_ok : checkTreeNode 11 72 13 [4,1,12,11,0,3,7,9,6,2] [] [] t202426 = true := by
  decide +kernel
def t202425 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202425_ok : checkTreeNode 11 72 13 [4,1,0,11,0,3,7,9,6,2] [12] [] t202425 = true := by
  decide +kernel
def t202424 : CertTree := (.branch false t217273 [(2,t217274),(7,t217275)])
theorem t202424_ok : checkTreeNode 11 72 13 [4,1,0,11,9,3,7,0,6,2] [] [] t202424 = true := by
  dsimp only [t202424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217273_ok,t217274_ok,t217275_ok]
  decide +kernel
def t202423 : CertTree := (.conflictDup 3 6 6 9)
theorem t202423_ok : checkTreeNode 11 72 13 [4,1,0,9,12,3,7,11,6,2] [] [] t202423 = true := by
  decide +kernel
def t202422 : CertTree := (.conflictDup 0 3 7 9)
theorem t202422_ok : checkTreeNode 11 72 13 [4,1,12,9,0,3,7,11,6,2] [] [] t202422 = true := by
  decide +kernel
def t202421 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t202421_ok : checkTreeNode 11 72 13 [4,1,0,9,0,3,7,11,6,2] [12] [] t202421 = true := by
  decide +kernel
def t202420 : CertTree := (.conflictDup 3 5 7 10)
theorem t202420_ok : checkTreeNode 11 72 13 [4,1,0,9,11,3,7,12,6,2] [] [] t202420 = true := by
  decide +kernel
def t202419 : CertTree := (.conflictDup 2 4 4 7)
theorem t202419_ok : checkTreeNode 11 72 13 [4,1,12,9,11,3,7,0,6,2] [] [] t202419 = true := by
  decide +kernel
def t202418 : CertTree := (.dual 9998 [(833,p 0x54a41c520c24418820c2),(2500,p 0x21080e18c4)] [])
theorem t202418_ok : checkTreeNode 11 72 13 [4,1,0,9,11,3,7,0,6,2] [12] [] t202418 = true := by
  decide +kernel
def t202417 : CertTree := (.branch false t217270 [(4,t217271),(7,t217272)])
theorem t202417_ok : checkTreeNode 11 72 13 [4,1,11,9,0,3,7,0,6,2] [] [] t202417 = true := by
  dsimp only [t202417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217270_ok,t217271_ok,t217272_ok]
  decide +kernel
def t202416 : CertTree := (.branch false t217268 [(2,t217269)])
theorem t202416_ok : checkTreeNode 11 72 13 [4,1,0,12,7,3,11,9,6,2] [] [] t202416 = true := by
  dsimp only [t202416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217268_ok,t217269_ok]
  decide +kernel
def t202415 : CertTree := (.conflictDup 0 3 7 10)
theorem t202415_ok : checkTreeNode 11 72 13 [4,1,12,0,7,3,11,9,6,2] [] [] t202415 = true := by
  decide +kernel
def t202414 : CertTree := (.dual 2 [(1,p 0x48e18c4)] [])
theorem t202414_ok : checkTreeNode 11 72 13 [4,1,0,0,7,3,11,9,6,2] [12] [] t202414 = true := by
  decide +kernel
def t202413 : CertTree := (.conflictDup 5 7 7 9)
theorem t202413_ok : checkTreeNode 11 72 13 [4,1,0,11,7,3,12,9,6,2] [] [] t202413 = true := by
  decide +kernel
def t202412 : CertTree := (.conflictDup 0 3 7 10)
theorem t202412_ok : checkTreeNode 11 72 13 [4,1,12,11,7,3,0,9,6,2] [] [] t202412 = true := by
  decide +kernel
def t202411 : CertTree := (.dual 3 [(1,p 0x3c739839ca1c318818c2)] [])
theorem t202411_ok : checkTreeNode 11 72 13 [4,1,0,11,7,3,0,9,6,2] [12] [] t202411 = true := by
  decide +kernel
def t202410 : CertTree := (.branch false t217265 [(3,t217266),(6,t217267)])
theorem t202410_ok : checkTreeNode 11 72 13 [4,1,11,0,7,3,0,9,6,2] [] [] t202410 = true := by
  dsimp only [t202410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217265_ok,t217266_ok,t217267_ok]
  decide +kernel
def t202409 : CertTree := (.branch false t217262 [(2,t217263),(7,t217264)])
theorem t202409_ok : checkTreeNode 11 72 13 [4,1,0,11,7,3,9,0,6,2] [] [] t202409 = true := by
  dsimp only [t202409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217262_ok,t217263_ok,t217264_ok]
  decide +kernel
def t202408 : CertTree := (.branch false t217260 [(2,t217261)])
theorem t202408_ok : checkTreeNode 11 72 13 [4,1,0,9,7,3,11,12,6,2] [] [] t202408 = true := by
  dsimp only [t202408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217260_ok,t217261_ok]
  decide +kernel
def t202407 : CertTree := (.conflictDup 2 4 4 7)
theorem t202407_ok : checkTreeNode 11 72 13 [4,1,12,9,7,3,11,0,6,2] [] [] t202407 = true := by
  decide +kernel
def t202406 : CertTree := (.dual 5 [(1,p 0x2a420e1c318818c2),(1,p 0x21080e18c4)] [])
theorem t202406_ok : checkTreeNode 11 72 13 [4,1,0,9,7,3,11,0,6,2] [12] [] t202406 = true := by
  decide +kernel
def t202405 : CertTree := (.conflictDup 0 3 7 10)
theorem t202405_ok : checkTreeNode 11 72 13 [4,1,12,7,11,3,10,9,6,2] [] [] t202405 = true := by
  decide +kernel
def t202404 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t202404_ok : checkTreeNode 11 72 13 [4,1,0,7,11,3,10,9,6,2] [12] [] t202404 = true := by
  decide +kernel
def t202403 : CertTree := (.advance 4 6 t217259)
theorem t202403_ok : checkTreeNode 11 72 13 [4,1,0,7,10,3,9,0,6,2] [11] [] t202403 = true := by
  dsimp only [t202403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217259_ok]
  decide +kernel
def t202402 : CertTree := (.branch false t217256 [(4,t217257),(7,t217258)])
theorem t202402_ok : checkTreeNode 11 72 13 [4,1,10,7,0,3,9,0,6,2] [] [] t202402 = true := by
  dsimp only [t202402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217256_ok,t217257_ok,t217258_ok]
  decide +kernel
def t176197 : CertTree := (.branch false t202539 [(2,t202540),(4,t202541)])
theorem t176197_ok : checkTreeNode 11 72 12 [4,1,0,6,0,10,3,8,7,2] [] [] t176197 = true := by
  dsimp only [t176197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202539_ok,t202540_ok,t202541_ok]
  decide +kernel
def t176196 : CertTree := (.branch false t202536 [(2,t202537),(5,t202538)])
theorem t176196_ok : checkTreeNode 11 72 12 [4,1,0,6,10,0,3,8,7,2] [] [] t176196 = true := by
  dsimp only [t176196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202536_ok,t202537_ok,t202538_ok]
  decide +kernel
def t176195 : CertTree := (.branch false t202533 [(2,t202534),(4,t202535)])
theorem t176195_ok : checkTreeNode 11 72 12 [4,1,0,6,0,8,3,10,7,2] [] [] t176195 = true := by
  dsimp only [t176195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202533_ok,t202534_ok,t202535_ok]
  decide +kernel
def t176194 : CertTree := (.branch false t202530 [(2,t202531),(7,t202532)])
theorem t176194_ok : checkTreeNode 11 72 12 [4,1,0,6,10,8,3,0,7,2] [] [] t176194 = true := by
  dsimp only [t176194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202530_ok,t202531_ok,t202532_ok]
  decide +kernel
def t176193 : CertTree := (.conflictDup 4 6 7 10)
theorem t176193_ok : checkTreeNode 11 72 12 [4,1,0,6,8,11,3,10,7,2] [] [] t176193 = true := by
  decide +kernel
def t176192 : CertTree := (.conflictDup 2 4 7 9)
theorem t176192_ok : checkTreeNode 11 72 12 [4,1,11,6,8,0,3,10,7,2] [] [] t176192 = true := by
  decide +kernel
def t176191 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t176191_ok : checkTreeNode 11 72 12 [4,1,0,6,8,0,3,10,7,2] [11] [] t176191 = true := by
  decide +kernel
def t176190 : CertTree := (.conflictDup 4 6 7 9)
theorem t176190_ok : checkTreeNode 11 72 12 [4,1,0,6,8,10,3,11,7,2] [] [] t176190 = true := by
  decide +kernel
def t176189 : CertTree := (.conflictDup 1 4 4 6)
theorem t176189_ok : checkTreeNode 11 72 12 [4,1,11,6,8,10,3,0,7,2] [] [] t176189 = true := by
  decide +kernel
def t176188 : CertTree := (.dual 8 [(1,p 0xa948388418420a2c518820c2)] [])
theorem t176188_ok : checkTreeNode 11 72 12 [4,1,0,6,8,10,3,0,7,2] [11] [] t176188 = true := by
  decide +kernel
def t176187 : CertTree := (.branch false t202527 [(5,t202528),(7,t202529)])
theorem t176187_ok : checkTreeNode 11 72 12 [4,1,10,6,8,0,3,0,7,2] [] [] t176187 = true := by
  dsimp only [t176187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202527_ok,t202528_ok,t202529_ok]
  decide +kernel
def t176186 : CertTree := (.branch false t202524 [(2,t202525),(8,t202526)])
theorem t176186_ok : checkTreeNode 11 72 12 [4,1,0,6,9,8,3,7,0,2] [] [] t176186 = true := by
  dsimp only [t176186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202524_ok,t202525_ok,t202526_ok]
  decide +kernel
def t176185 : CertTree := (.branch false t202521 [(2,t202522),(5,t202523)])
theorem t176185_ok : checkTreeNode 11 72 12 [4,1,0,6,8,0,3,7,9,2] [] [] t176185 = true := by
  dsimp only [t176185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202521_ok,t202522_ok,t202523_ok]
  decide +kernel
def t176184 : CertTree := (.conflictDup 4 7 7 10)
theorem t176184_ok : checkTreeNode 11 72 12 [4,1,0,6,8,9,3,7,11,2] [] [] t176184 = true := by
  decide +kernel
def t176183 : CertTree := (.conflictDup 1 3 5 7)
theorem t176183_ok : checkTreeNode 11 72 12 [4,1,11,6,8,9,3,7,0,2] [] [] t176183 = true := by
  decide +kernel
def t176182 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t176182_ok : checkTreeNode 11 72 12 [4,1,0,6,8,9,3,7,0,2] [11] [] t176182 = true := by
  decide +kernel
def t176181 : CertTree := (.branch false t202518 [(2,t202519),(8,t202520)])
theorem t176181_ok : checkTreeNode 11 72 12 [4,1,0,6,9,7,3,8,0,2] [] [] t176181 = true := by
  dsimp only [t176181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202518_ok,t202519_ok,t202520_ok]
  decide +kernel
def t176180 : CertTree := (.branch false t202515 [(2,t202516),(7,t202517)])
theorem t176180_ok : checkTreeNode 11 72 12 [4,1,0,6,8,7,3,0,9,2] [] [] t176180 = true := by
  dsimp only [t176180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202515_ok,t202516_ok,t202517_ok]
  decide +kernel
def t176179 : CertTree := (.advance 6 8 t202514)
theorem t176179_ok : checkTreeNode 11 72 12 [4,1,0,6,8,7,3,9,11,2] [] [] t176179 = true := by
  dsimp only [t176179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202514_ok]
  decide +kernel
def t176178 : CertTree := (.conflictDup 1 3 6 8)
theorem t176178_ok : checkTreeNode 11 72 12 [4,1,11,6,8,7,3,9,0,2] [] [] t176178 = true := by
  decide +kernel
def t176177 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t176177_ok : checkTreeNode 11 72 12 [4,1,0,6,8,7,3,9,0,2] [11] [] t176177 = true := by
  decide +kernel
def t176176 : CertTree := (.advance 6 8 t202513)
theorem t176176_ok : checkTreeNode 11 72 12 [4,1,0,6,7,11,3,9,8,2] [] [] t176176 = true := by
  dsimp only [t176176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202513_ok]
  decide +kernel
def t176175 : CertTree := (.conflictDup 2 4 7 9)
theorem t176175_ok : checkTreeNode 11 72 12 [4,1,11,6,7,0,3,9,8,2] [] [] t176175 = true := by
  decide +kernel
def t176174 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t176174_ok : checkTreeNode 11 72 12 [4,1,0,6,7,0,3,9,8,2] [11] [] t176174 = true := by
  decide +kernel
def t176173 : CertTree := (.conflictDup 4 7 7 9)
theorem t176173_ok : checkTreeNode 11 72 12 [4,1,0,6,7,9,3,11,8,2] [] [] t176173 = true := by
  decide +kernel
def t176172 : CertTree := (.conflictDup 1 3 5 7)
theorem t176172_ok : checkTreeNode 11 72 12 [4,1,11,6,7,9,3,0,8,2] [] [] t176172 = true := by
  decide +kernel
def t176171 : CertTree := (.dual 8 [(1,p 0xa948388418420a2c518820c2)] [])
theorem t176171_ok : checkTreeNode 11 72 12 [4,1,0,6,7,9,3,0,8,2] [11] [] t176171 = true := by
  decide +kernel
def t176170 : CertTree := (.advance 6 8 t202512)
theorem t176170_ok : checkTreeNode 11 72 12 [4,1,6,10,8,0,3,9,0,2] [] [] t176170 = true := by
  dsimp only [t176170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202512_ok]
  decide +kernel
def t176066 : CertTree := (.conflictDup 3 6 6 10)
theorem t176066_ok : checkTreeNode 11 72 12 [4,1,0,10,11,3,9,7,6,2] [] [] t176066 = true := by
  decide +kernel
def t176065 : CertTree := (.conflictDup 1 4 6 9)
theorem t176065_ok : checkTreeNode 11 72 12 [4,1,11,10,0,3,9,7,6,2] [] [] t176065 = true := by
  decide +kernel
def t176064 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t176064_ok : checkTreeNode 11 72 12 [4,1,0,10,0,3,9,7,6,2] [11] [] t176064 = true := by
  decide +kernel
def t176063 : CertTree := (.advance 4 6 t202431)
theorem t176063_ok : checkTreeNode 11 72 12 [4,1,0,10,9,3,11,7,6,2] [] [] t176063 = true := by
  dsimp only [t176063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202431_ok]
  decide +kernel
def t176062 : CertTree := (.conflictDup 1 3 4 6)
theorem t176062_ok : checkTreeNode 11 72 12 [4,1,11,10,9,3,0,7,6,2] [] [] t176062 = true := by
  decide +kernel
def t176061 : CertTree := (.dual 3 [(1,p 0x1e39cc1c318818c2)] [])
theorem t176061_ok : checkTreeNode 11 72 12 [4,1,0,10,9,3,0,7,6,2] [11] [] t176061 = true := by
  decide +kernel
def t176060 : CertTree := (.branch false t202428 [(2,t202429),(3,t202430)])
theorem t176060_ok : checkTreeNode 11 72 12 [4,1,0,0,11,3,7,9,6,2] [] [] t176060 = true := by
  dsimp only [t176060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202428_ok,t202429_ok,t202430_ok]
  decide +kernel
def t176059 : CertTree := (.branch false t202425 [(2,t202426),(4,t202427)])
theorem t176059_ok : checkTreeNode 11 72 12 [4,1,0,11,0,3,7,9,6,2] [] [] t176059 = true := by
  dsimp only [t176059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202425_ok,t202426_ok,t202427_ok]
  decide +kernel
def t176058 : CertTree := (.conflictDup 0 3 6 8)
theorem t176058_ok : checkTreeNode 11 72 12 [4,1,11,0,0,3,7,9,6,2] [] [] t176058 = true := by
  decide +kernel
def t176057 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t176057_ok : checkTreeNode 11 72 12 [4,1,0,0,0,3,7,9,6,2] [11] [] t176057 = true := by
  decide +kernel
def t176056 : CertTree := (.conflictDup 4 7 7 10)
theorem t176056_ok : checkTreeNode 11 72 12 [4,1,0,0,9,3,7,11,6,2] [] [] t176056 = true := by
  decide +kernel
def t176055 : CertTree := (.advance 4 6 t202424)
theorem t176055_ok : checkTreeNode 11 72 12 [4,1,0,11,9,3,7,0,6,2] [] [] t176055 = true := by
  dsimp only [t176055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202424_ok]
  decide +kernel
def t176054 : CertTree := (.conflictDup 1 3 4 6)
theorem t176054_ok : checkTreeNode 11 72 12 [4,1,11,0,9,3,7,0,6,2] [] [] t176054 = true := by
  decide +kernel
def t176053 : CertTree := (.dual 10000 [(3333,p 0x14840b1c318818c2),(3334,p 0x2108)] [])
theorem t176053_ok : checkTreeNode 11 72 12 [4,1,0,0,9,3,7,0,6,2] [11] [] t176053 = true := by
  decide +kernel
def t176052 : CertTree := (.branch false t202421 [(2,t202422),(4,t202423)])
theorem t176052_ok : checkTreeNode 11 72 12 [4,1,0,9,0,3,7,11,6,2] [] [] t176052 = true := by
  dsimp only [t176052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202421_ok,t202422_ok,t202423_ok]
  decide +kernel
def t176051 : CertTree := (.branch false t202418 [(2,t202419),(7,t202420)])
theorem t176051_ok : checkTreeNode 11 72 12 [4,1,0,9,11,3,7,0,6,2] [] [] t176051 = true := by
  dsimp only [t176051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202418_ok,t202419_ok,t202420_ok]
  decide +kernel
def t176050 : CertTree := (.advance 1 3 t202417)
theorem t176050_ok : checkTreeNode 11 72 12 [4,1,11,9,0,3,7,0,6,2] [] [] t176050 = true := by
  dsimp only [t176050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202417_ok]
  decide +kernel
def t176049 : CertTree := (.dual 10 [(1,p 0x2a520e25061e394824418820c2),(2,p 0x421018a50e18c4)] [])
theorem t176049_ok : checkTreeNode 11 72 12 [4,1,0,9,0,3,7,0,6,2] [11] [] t176049 = true := by
  decide +kernel
def t176048 : CertTree := (.branch false t202414 [(2,t202415),(3,t202416)])
theorem t176048_ok : checkTreeNode 11 72 12 [4,1,0,0,7,3,11,9,6,2] [] [] t176048 = true := by
  dsimp only [t176048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202414_ok,t202415_ok,t202416_ok]
  decide +kernel
def t176047 : CertTree := (.branch false t202411 [(2,t202412),(6,t202413)])
theorem t176047_ok : checkTreeNode 11 72 12 [4,1,0,11,7,3,0,9,6,2] [] [] t176047 = true := by
  dsimp only [t176047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202411_ok,t202412_ok,t202413_ok]
  decide +kernel
def t176046 : CertTree := (.advance 1 3 t202410)
theorem t176046_ok : checkTreeNode 11 72 12 [4,1,11,0,7,3,0,9,6,2] [] [] t176046 = true := by
  dsimp only [t176046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202410_ok]
  decide +kernel
def t176045 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t176045_ok : checkTreeNode 11 72 12 [4,1,0,0,7,3,0,9,6,2] [11] [] t176045 = true := by
  decide +kernel
def t176044 : CertTree := (.conflictDup 4 7 7 10)
theorem t176044_ok : checkTreeNode 11 72 12 [4,1,0,0,7,3,9,11,6,2] [] [] t176044 = true := by
  decide +kernel
def t176043 : CertTree := (.advance 5 7 t202409)
theorem t176043_ok : checkTreeNode 11 72 12 [4,1,0,11,7,3,9,0,6,2] [] [] t176043 = true := by
  dsimp only [t176043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202409_ok]
  decide +kernel
def t176042 : CertTree := (.conflictDup 1 3 5 7)
theorem t176042_ok : checkTreeNode 11 72 12 [4,1,11,0,7,3,9,0,6,2] [] [] t176042 = true := by
  decide +kernel
def t176041 : CertTree := (.dual 10 [(2,p 0xa90838d1c318818c2),(1,p 0x10840b1c318818c2),(1,p 0x21081618c6)] [])
theorem t176041_ok : checkTreeNode 11 72 12 [4,1,0,0,7,3,9,0,6,2] [11] [] t176041 = true := by
  decide +kernel
def t176040 : CertTree := (.conflictDup 3 6 7 10)
theorem t176040_ok : checkTreeNode 11 72 12 [4,1,0,9,7,3,0,11,6,2] [] [] t176040 = true := by
  decide +kernel
def t176039 : CertTree := (.branch false t202406 [(2,t202407),(7,t202408)])
theorem t176039_ok : checkTreeNode 11 72 12 [4,1,0,9,7,3,11,0,6,2] [] [] t176039 = true := by
  dsimp only [t176039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202406_ok,t202407_ok,t202408_ok]
  decide +kernel
def t176038 : CertTree := (.conflictDup 0 3 3 5)
theorem t176038_ok : checkTreeNode 11 72 12 [4,1,11,9,7,3,0,0,6,2] [] [] t176038 = true := by
  decide +kernel
def t176037 : CertTree := (.dual 5 [(1,p 0x153c739839ca24318818c2),(1,p 0x113c739818c6)] [])
theorem t176037_ok : checkTreeNode 11 72 12 [4,1,0,9,7,3,0,0,6,2] [11] [] t176037 = true := by
  decide +kernel
def t176036 : CertTree := (.branch false t202404 [(2,t202405)])
theorem t176036_ok : checkTreeNode 11 72 12 [4,1,0,7,11,3,10,9,6,2] [] [] t176036 = true := by
  dsimp only [t176036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202404_ok,t202405_ok]
  decide +kernel
def t176035 : CertTree := (.conflictDup 1 4 6 8)
theorem t176035_ok : checkTreeNode 11 72 12 [4,1,11,7,0,3,10,9,6,2] [] [] t176035 = true := by
  decide +kernel
def t176034 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t176034_ok : checkTreeNode 11 72 12 [4,1,0,7,0,3,10,9,6,2] [11] [] t176034 = true := by
  decide +kernel
def t176033 : CertTree := (.conflictDup 3 5 7 10)
theorem t176033_ok : checkTreeNode 11 72 12 [4,1,0,7,11,3,9,10,6,2] [] [] t176033 = true := by
  decide +kernel
def t176032 : CertTree := (.conflictDup 2 4 7 10)
theorem t176032_ok : checkTreeNode 11 72 12 [4,1,11,7,0,3,9,10,6,2] [] [] t176032 = true := by
  decide +kernel
def t176031 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t176031_ok : checkTreeNode 11 72 12 [4,1,0,7,0,3,9,10,6,2] [11] [] t176031 = true := by
  decide +kernel
def t176030 : CertTree := (.conflictDup 3 5 7 9)
theorem t176030_ok : checkTreeNode 11 72 12 [4,1,0,7,10,3,9,11,6,2] [] [] t176030 = true := by
  decide +kernel
def t176029 : CertTree := (.conflictDup 1 3 5 7)
theorem t176029_ok : checkTreeNode 11 72 12 [4,1,11,7,10,3,9,0,6,2] [] [] t176029 = true := by
  decide +kernel
def t176028 : CertTree := (.advance 5 7 t202403)
theorem t176028_ok : checkTreeNode 11 72 12 [4,1,0,7,10,3,9,0,6,2] [11] [] t176028 = true := by
  dsimp only [t176028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202403_ok]
  decide +kernel
def t176027 : CertTree := (.advance 5 7 t202402)
theorem t176027_ok : checkTreeNode 11 72 12 [4,1,10,7,0,3,9,0,6,2] [] [] t176027 = true := by
  dsimp only [t176027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202402_ok]
  decide +kernel
def t176026 : CertTree := (.conflictDup 3 6 7 10)
theorem t176026_ok : checkTreeNode 11 72 12 [4,1,0,7,9,3,10,11,6,2] [] [] t176026 = true := by
  decide +kernel
def t176025 : CertTree := (.conflictDup 1 3 4 6)
theorem t176025_ok : checkTreeNode 11 72 12 [4,1,11,7,9,3,10,0,6,2] [] [] t176025 = true := by
  decide +kernel
def t176024 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t176024_ok : checkTreeNode 11 72 12 [4,1,0,7,9,3,10,0,6,2] [11] [] t176024 = true := by
  decide +kernel
def t176023 : CertTree := (.conflictDup 1 4 7 9)
theorem t176023_ok : checkTreeNode 11 72 12 [4,1,9,7,0,3,0,11,6,2] [] [] t176023 = true := by
  decide +kernel
def t176022 : CertTree := (.conflictDup 0 3 5 7)
theorem t176022_ok : checkTreeNode 11 72 12 [4,1,9,7,0,3,11,0,6,2] [] [] t176022 = true := by
  decide +kernel
def t176021 : CertTree := (.conflictDup 0 3 4 6)
theorem t176021_ok : checkTreeNode 11 72 12 [4,1,9,7,11,3,0,0,6,2] [] [] t176021 = true := by
  decide +kernel
def t176020 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t176020_ok : checkTreeNode 11 72 12 [4,1,9,7,0,3,0,0,6,2] [11] [] t176020 = true := by
  decide +kernel
def t141733 : CertTree := (.advance 6 8 t176197)
theorem t141733_ok : checkTreeNode 11 72 11 [4,1,0,6,0,10,3,8,7,2] [] [] t141733 = true := by
  dsimp only [t141733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176197_ok]
  decide +kernel
def t141732 : CertTree := (.advance 6 8 t176196)
theorem t141732_ok : checkTreeNode 11 72 11 [4,1,0,6,10,0,3,8,7,2] [] [] t141732 = true := by
  dsimp only [t141732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176196_ok]
  decide +kernel
def t141731 : CertTree := (.conflictDup 1 4 7 10)
theorem t141731_ok : checkTreeNode 11 72 11 [4,1,10,6,0,0,3,8,7,2] [] [] t141731 = true := by
  decide +kernel
def t141730 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t141730_ok : checkTreeNode 11 72 11 [4,1,0,6,0,0,3,8,7,2] [10] [] t141730 = true := by
  decide +kernel
def t141729 : CertTree := (.advance 5 7 t176195)
theorem t141729_ok : checkTreeNode 11 72 11 [4,1,0,6,0,8,3,10,7,2] [] [] t141729 = true := by
  dsimp only [t141729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176195_ok]
  decide +kernel
def t141728 : CertTree := (.advance 5 7 t176194)
theorem t141728_ok : checkTreeNode 11 72 11 [4,1,0,6,10,8,3,0,7,2] [] [] t141728 = true := by
  dsimp only [t141728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176194_ok]
  decide +kernel
def t141727 : CertTree := (.conflictDup 1 3 5 7)
theorem t141727_ok : checkTreeNode 11 72 11 [4,1,10,6,0,8,3,0,7,2] [] [] t141727 = true := by
  decide +kernel
def t141726 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e314824418820c2),(714,p 0x14a50e18c4),(2143,p 0x294a)] [])
theorem t141726_ok : checkTreeNode 11 72 11 [4,1,0,6,0,8,3,0,7,2] [10] [] t141726 = true := by
  decide +kernel
def t141725 : CertTree := (.branch false t176191 [(2,t176192),(5,t176193)])
theorem t141725_ok : checkTreeNode 11 72 11 [4,1,0,6,8,0,3,10,7,2] [] [] t141725 = true := by
  dsimp only [t141725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176191_ok,t176192_ok,t176193_ok]
  decide +kernel
def t141724 : CertTree := (.branch false t176188 [(2,t176189),(7,t176190)])
theorem t141724_ok : checkTreeNode 11 72 11 [4,1,0,6,8,10,3,0,7,2] [] [] t141724 = true := by
  dsimp only [t141724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176188_ok,t176189_ok,t176190_ok]
  decide +kernel
def t141723 : CertTree := (.advance 1 3 t176187)
theorem t141723_ok : checkTreeNode 11 72 11 [4,1,10,6,8,0,3,0,7,2] [] [] t141723 = true := by
  dsimp only [t141723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176187_ok]
  decide +kernel
def t141722 : CertTree := (.dual 8 [(1,p 0x2a520e44731431882c518820c2),(1,p 0x8420318c)] [])
theorem t141722_ok : checkTreeNode 11 72 11 [4,1,0,6,8,0,3,0,7,2] [10] [] t141722 = true := by
  decide +kernel
def t141721 : CertTree := (.advance 5 7 t176186)
theorem t141721_ok : checkTreeNode 11 72 11 [4,1,0,6,9,8,3,7,0,2] [] [] t141721 = true := by
  dsimp only [t141721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176186_ok]
  decide +kernel
def t141720 : CertTree := (.advance 8 10 t176185)
theorem t141720_ok : checkTreeNode 11 72 11 [4,1,0,6,8,0,3,7,9,2] [] [] t141720 = true := by
  dsimp only [t141720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176185_ok]
  decide +kernel
def t141719 : CertTree := (.branch false t176182 [(2,t176183),(8,t176184)])
theorem t141719_ok : checkTreeNode 11 72 11 [4,1,0,6,8,9,3,7,0,2] [] [] t141719 = true := by
  dsimp only [t141719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176182_ok,t176183_ok,t176184_ok]
  decide +kernel
def t141718 : CertTree := (.advance 6 8 t176181)
theorem t141718_ok : checkTreeNode 11 72 11 [4,1,0,6,9,7,3,8,0,2] [] [] t141718 = true := by
  dsimp only [t141718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176181_ok]
  decide +kernel
def t141717 : CertTree := (.advance 8 10 t176180)
theorem t141717_ok : checkTreeNode 11 72 11 [4,1,0,6,8,7,3,0,9,2] [] [] t141717 = true := by
  dsimp only [t141717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176180_ok]
  decide +kernel
def t141716 : CertTree := (.branch false t176177 [(2,t176178),(8,t176179)])
theorem t141716_ok : checkTreeNode 11 72 11 [4,1,0,6,8,7,3,9,0,2] [] [] t141716 = true := by
  dsimp only [t141716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176177_ok,t176178_ok,t176179_ok]
  decide +kernel
def t141715 : CertTree := (.branch false t176174 [(2,t176175),(5,t176176)])
theorem t141715_ok : checkTreeNode 11 72 11 [4,1,0,6,7,0,3,9,8,2] [] [] t141715 = true := by
  dsimp only [t141715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176174_ok,t176175_ok,t176176_ok]
  decide +kernel
def t141714 : CertTree := (.branch false t176171 [(2,t176172),(7,t176173)])
theorem t141714_ok : checkTreeNode 11 72 11 [4,1,0,6,7,9,3,0,8,2] [] [] t141714 = true := by
  dsimp only [t141714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176171_ok,t176172_ok,t176173_ok]
  decide +kernel
def t141713 : CertTree := (.conflictDup 5 7 8 10)
theorem t141713_ok : checkTreeNode 11 72 11 [4,1,0,6,7,9,3,8,10,2] [] [] t141713 = true := by
  decide +kernel
def t141712 : CertTree := (.conflictDup 1 3 6 8)
theorem t141712_ok : checkTreeNode 11 72 11 [4,1,10,6,7,9,3,8,0,2] [] [] t141712 = true := by
  decide +kernel
def t141711 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t141711_ok : checkTreeNode 11 72 11 [4,1,0,6,7,9,3,8,0,2] [10] [] t141711 = true := by
  decide +kernel
def t141710 : CertTree := (.conflictDup 6 8 8 10)
theorem t141710_ok : checkTreeNode 11 72 11 [4,1,0,6,7,8,3,9,10,2] [] [] t141710 = true := by
  decide +kernel
def t141709 : CertTree := (.conflictDup 1 3 5 7)
theorem t141709_ok : checkTreeNode 11 72 11 [4,1,10,6,7,8,3,9,0,2] [] [] t141709 = true := by
  decide +kernel
def t141708 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t141708_ok : checkTreeNode 11 72 11 [4,1,0,6,7,8,3,9,0,2] [10] [] t141708 = true := by
  decide +kernel
def t141707 : CertTree := (.conflictDup 6 8 8 10)
theorem t141707_ok : checkTreeNode 11 72 11 [4,1,6,0,8,0,3,9,10,2] [] [] t141707 = true := by
  decide +kernel
def t141706 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t141706_ok : checkTreeNode 11 72 11 [4,1,6,0,8,10,3,9,0,2] [] [] t141706 = true := by
  decide +kernel
def t141705 : CertTree := (.advance 0 3 t176170)
theorem t141705_ok : checkTreeNode 11 72 11 [4,1,6,10,8,0,3,9,0,2] [] [] t141705 = true := by
  dsimp only [t141705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176170_ok]
  decide +kernel
def t141704 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t141704_ok : checkTreeNode 11 72 11 [4,1,6,0,8,0,3,9,0,2] [10] [] t141704 = true := by
  decide +kernel
def t141703 : CertTree := (.conflictDup 5 7 8 10)
theorem t141703_ok : checkTreeNode 11 72 11 [4,1,6,0,8,9,3,0,10,2] [] [] t141703 = true := by
  decide +kernel
def t141702 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t141702_ok : checkTreeNode 11 72 11 [4,1,6,0,8,9,3,10,0,2] [] [] t141702 = true := by
  decide +kernel
def t141701 : CertTree := (.conflictDup 1 4 4 6)
theorem t141701_ok : checkTreeNode 11 72 11 [4,1,6,10,8,9,3,0,0,2] [] [] t141701 = true := by
  decide +kernel
def t141700 : CertTree := (.dual 30 [(1,p 0x555290714830841478c41852082902),(2,p 0x2aa94838841868a41842082102),(2,p 0x54a4202908),(1,p 0xa4a42108)] [])
theorem t141700_ok : checkTreeNode 11 72 11 [4,1,6,0,8,9,3,0,0,2] [10] [] t141700 = true := by
  decide +kernel
def t141563 : CertTree := (.conflictDup 4 6 7 9)
theorem t141563_ok : checkTreeNode 11 72 11 [4,1,0,0,10,3,9,7,6,2] [] [] t141563 = true := by
  decide +kernel
def t141562 : CertTree := (.branch false t176064 [(2,t176065),(4,t176066)])
theorem t141562_ok : checkTreeNode 11 72 11 [4,1,0,10,0,3,9,7,6,2] [] [] t141562 = true := by
  dsimp only [t141562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176064_ok,t176065_ok,t176066_ok]
  decide +kernel
def t141561 : CertTree := (.conflictDup 0 3 7 10)
theorem t141561_ok : checkTreeNode 11 72 11 [4,1,10,0,0,3,9,7,6,2] [] [] t141561 = true := by
  decide +kernel
def t141560 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t141560_ok : checkTreeNode 11 72 11 [4,1,0,0,0,3,9,7,6,2] [10] [] t141560 = true := by
  decide +kernel
def t141559 : CertTree := (.conflictDup 5 7 7 9)
theorem t141559_ok : checkTreeNode 11 72 11 [4,1,0,0,9,3,10,7,6,2] [] [] t141559 = true := by
  decide +kernel
def t141558 : CertTree := (.branch false t176061 [(2,t176062),(6,t176063)])
theorem t141558_ok : checkTreeNode 11 72 11 [4,1,0,10,9,3,0,7,6,2] [] [] t141558 = true := by
  dsimp only [t141558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176061_ok,t176062_ok,t176063_ok]
  decide +kernel
def t141557 : CertTree := (.conflictDup 0 3 7 10)
theorem t141557_ok : checkTreeNode 11 72 11 [4,1,10,0,9,3,0,7,6,2] [] [] t141557 = true := by
  decide +kernel
def t141556 : CertTree := (.dual 2 [(1,p 0x3c739848e18c4)] [])
theorem t141556_ok : checkTreeNode 11 72 11 [4,1,0,0,9,3,0,7,6,2] [10] [] t141556 = true := by
  decide +kernel
def t141555 : CertTree := (.conflictDup 5 7 7 9)
theorem t141555_ok : checkTreeNode 11 72 11 [4,1,0,9,0,3,10,7,6,2] [] [] t141555 = true := by
  decide +kernel
def t141554 : CertTree := (.conflictDup 4 6 7 9)
theorem t141554_ok : checkTreeNode 11 72 11 [4,1,0,9,10,3,0,7,6,2] [] [] t141554 = true := by
  decide +kernel
def t141553 : CertTree := (.conflictDup 0 3 7 10)
theorem t141553_ok : checkTreeNode 11 72 11 [4,1,10,9,0,3,0,7,6,2] [] [] t141553 = true := by
  decide +kernel
def t141552 : CertTree := (.dual 3 [(1,p 0x447398314a1c318818c2)] [])
theorem t141552_ok : checkTreeNode 11 72 11 [4,1,0,9,0,3,0,7,6,2] [10] [] t141552 = true := by
  decide +kernel
def t141551 : CertTree := (.branch false t176057 [(2,t176058),(3,t176059),(4,t176060)])
theorem t141551_ok : checkTreeNode 11 72 11 [4,1,0,0,0,3,7,9,6,2] [] [] t141551 = true := by
  dsimp only [t141551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176057_ok,t176058_ok,t176059_ok,t176060_ok]
  decide +kernel
def t141550 : CertTree := (.branch false t176053 [(2,t176054),(3,t176055),(7,t176056)])
theorem t141550_ok : checkTreeNode 11 72 11 [4,1,0,0,9,3,7,0,6,2] [] [] t141550 = true := by
  dsimp only [t141550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176053_ok,t176054_ok,t176055_ok,t176056_ok]
  decide +kernel
def t141549 : CertTree := (.branch false t176049 [(2,t176050),(4,t176051),(7,t176052)])
theorem t141549_ok : checkTreeNode 11 72 11 [4,1,0,9,0,3,7,0,6,2] [] [] t141549 = true := by
  dsimp only [t141549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176049_ok,t176050_ok,t176051_ok,t176052_ok]
  decide +kernel
def t141548 : CertTree := (.branch false t176045 [(2,t176046),(3,t176047),(6,t176048)])
theorem t141548_ok : checkTreeNode 11 72 11 [4,1,0,0,7,3,0,9,6,2] [] [] t141548 = true := by
  dsimp only [t141548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176045_ok,t176046_ok,t176047_ok,t176048_ok]
  decide +kernel
def t141547 : CertTree := (.branch false t176041 [(2,t176042),(3,t176043),(7,t176044)])
theorem t141547_ok : checkTreeNode 11 72 11 [4,1,0,0,7,3,9,0,6,2] [] [] t141547 = true := by
  dsimp only [t141547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176041_ok,t176042_ok,t176043_ok,t176044_ok]
  decide +kernel
def t141546 : CertTree := (.branch false t176037 [(2,t176038),(6,t176039),(7,t176040)])
theorem t141546_ok : checkTreeNode 11 72 11 [4,1,0,9,7,3,0,0,6,2] [] [] t141546 = true := by
  dsimp only [t141546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176037_ok,t176038_ok,t176039_ok,t176040_ok]
  decide +kernel
def t141545 : CertTree := (.branch false t176034 [(2,t176035),(4,t176036)])
theorem t141545_ok : checkTreeNode 11 72 11 [4,1,0,7,0,3,10,9,6,2] [] [] t141545 = true := by
  dsimp only [t141545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176034_ok,t176035_ok,t176036_ok]
  decide +kernel
def t141544 : CertTree := (.conflictDup 3 5 7 10)
theorem t141544_ok : checkTreeNode 11 72 11 [4,1,0,7,10,3,0,9,6,2] [] [] t141544 = true := by
  decide +kernel
def t141543 : CertTree := (.conflictDup 2 4 7 10)
theorem t141543_ok : checkTreeNode 11 72 11 [4,1,10,7,0,3,0,9,6,2] [] [] t141543 = true := by
  decide +kernel
def t141542 : CertTree := (.dual 16 [(1,p 0x1524e61e314824418820c2),(2,p 0x1120e61a314824418818c2)] [])
theorem t141542_ok : checkTreeNode 11 72 11 [4,1,0,7,0,3,0,9,6,2] [10] [] t141542 = true := by
  decide +kernel
def t141541 : CertTree := (.branch false t176031 [(2,t176032),(4,t176033)])
theorem t141541_ok : checkTreeNode 11 72 11 [4,1,0,7,0,3,9,10,6,2] [] [] t141541 = true := by
  dsimp only [t141541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176031_ok,t176032_ok,t176033_ok]
  decide +kernel
def t141540 : CertTree := (.branch false t176028 [(2,t176029),(7,t176030)])
theorem t141540_ok : checkTreeNode 11 72 11 [4,1,0,7,10,3,9,0,6,2] [] [] t141540 = true := by
  dsimp only [t141540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176028_ok,t176029_ok,t176030_ok]
  decide +kernel
def t141539 : CertTree := (.advance 1 3 t176027)
theorem t141539_ok : checkTreeNode 11 72 11 [4,1,10,7,0,3,9,0,6,2] [] [] t141539 = true := by
  dsimp only [t141539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176027_ok]
  decide +kernel
def t141538 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t141538_ok : checkTreeNode 11 72 11 [4,1,0,7,0,3,9,0,6,2] [10] [] t141538 = true := by
  decide +kernel
def t141537 : CertTree := (.conflictDup 3 5 7 9)
theorem t141537_ok : checkTreeNode 11 72 11 [4,1,0,7,9,3,0,10,6,2] [] [] t141537 = true := by
  decide +kernel
def t141536 : CertTree := (.branch false t176024 [(2,t176025),(7,t176026)])
theorem t141536_ok : checkTreeNode 11 72 11 [4,1,0,7,9,3,10,0,6,2] [] [] t141536 = true := by
  dsimp only [t141536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176024_ok,t176025_ok,t176026_ok]
  decide +kernel
def t141535 : CertTree := (.dual 2 [(1,p 0x99e39cc)] [])
theorem t141535_ok : checkTreeNode 11 72 11 [4,1,10,7,9,3,0,0,6,2] [] [] t141535 = true := by
  decide +kernel
def t141534 : CertTree := (.dual 5 [(1,p 0x1544739839ca24418818c2),(1,p 0x2239ce)] [])
theorem t141534_ok : checkTreeNode 11 72 11 [4,1,0,7,9,3,0,0,6,2] [10] [] t141534 = true := by
  decide +kernel
def t141533 : CertTree := (.branch false t176020 [(4,t176021),(6,t176022),(7,t176023)])
theorem t141533_ok : checkTreeNode 11 72 11 [4,1,9,7,0,3,0,0,6,2] [] [] t141533 = true := by
  dsimp only [t141533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176020_ok,t176021_ok,t176022_ok,t176023_ok]
  decide +kernel
def t102328 : CertTree := (.branch false t141730 [(2,t141731),(4,t141732),(5,t141733)])
theorem t102328_ok : checkTreeNode 11 72 10 [4,1,0,6,0,0,3,8,7,2] [] [] t102328 = true := by
  dsimp only [t102328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141730_ok,t141731_ok,t141732_ok,t141733_ok]
  decide +kernel
def t102327 : CertTree := (.branch false t141726 [(2,t141727),(4,t141728),(7,t141729)])
theorem t102327_ok : checkTreeNode 11 72 10 [4,1,0,6,0,8,3,0,7,2] [] [] t102327 = true := by
  dsimp only [t102327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141726_ok,t141727_ok,t141728_ok,t141729_ok]
  decide +kernel
def t102326 : CertTree := (.branch false t141722 [(2,t141723),(5,t141724),(7,t141725)])
theorem t102326_ok : checkTreeNode 11 72 10 [4,1,0,6,8,0,3,0,7,2] [] [] t102326 = true := by
  dsimp only [t102326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141722_ok,t141723_ok,t141724_ok,t141725_ok]
  decide +kernel
def t102325 : CertTree := (.conflictDup 5 7 8 10)
theorem t102325_ok : checkTreeNode 11 72 10 [4,1,0,6,0,8,3,7,9,2] [] [] t102325 = true := by
  decide +kernel
def t102324 : CertTree := (.advance 6 8 t141721)
theorem t102324_ok : checkTreeNode 11 72 10 [4,1,0,6,9,8,3,7,0,2] [] [] t102324 = true := by
  dsimp only [t102324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141721_ok]
  decide +kernel
def t102323 : CertTree := (.conflictDup 1 3 6 8)
theorem t102323_ok : checkTreeNode 11 72 10 [4,1,9,6,0,8,3,7,0,2] [] [] t102323 = true := by
  decide +kernel
def t102322 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102322_ok : checkTreeNode 11 72 10 [4,1,0,6,0,8,3,7,0,2] [9] [] t102322 = true := by
  decide +kernel
def t102321 : CertTree := (.advance 6 8 t141720)
theorem t102321_ok : checkTreeNode 11 72 10 [4,1,0,6,8,0,3,7,9,2] [] [] t102321 = true := by
  dsimp only [t102321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141720_ok]
  decide +kernel
def t102320 : CertTree := (.advance 6 8 t141719)
theorem t102320_ok : checkTreeNode 11 72 10 [4,1,0,6,8,9,3,7,0,2] [] [] t102320 = true := by
  dsimp only [t102320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141719_ok]
  decide +kernel
def t102319 : CertTree := (.conflictDup 1 3 6 8)
theorem t102319_ok : checkTreeNode 11 72 10 [4,1,9,6,8,0,3,7,0,2] [] [] t102319 = true := by
  decide +kernel
def t102318 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t102318_ok : checkTreeNode 11 72 10 [4,1,0,6,8,0,3,7,0,2] [9] [] t102318 = true := by
  decide +kernel
def t102317 : CertTree := (.conflictDup 6 8 8 10)
theorem t102317_ok : checkTreeNode 11 72 10 [4,1,0,6,0,7,3,8,9,2] [] [] t102317 = true := by
  decide +kernel
def t102316 : CertTree := (.advance 5 7 t141718)
theorem t102316_ok : checkTreeNode 11 72 10 [4,1,0,6,9,7,3,8,0,2] [] [] t102316 = true := by
  dsimp only [t102316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141718_ok]
  decide +kernel
def t102315 : CertTree := (.conflictDup 1 3 5 7)
theorem t102315_ok : checkTreeNode 11 72 10 [4,1,9,6,0,7,3,8,0,2] [] [] t102315 = true := by
  decide +kernel
def t102314 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102314_ok : checkTreeNode 11 72 10 [4,1,0,6,0,7,3,8,0,2] [9] [] t102314 = true := by
  decide +kernel
def t102313 : CertTree := (.advance 5 7 t141717)
theorem t102313_ok : checkTreeNode 11 72 10 [4,1,0,6,8,7,3,0,9,2] [] [] t102313 = true := by
  dsimp only [t102313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141717_ok]
  decide +kernel
def t102312 : CertTree := (.advance 5 7 t141716)
theorem t102312_ok : checkTreeNode 11 72 10 [4,1,0,6,8,7,3,9,0,2] [] [] t102312 = true := by
  dsimp only [t102312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141716_ok]
  decide +kernel
def t102311 : CertTree := (.conflictDup 1 3 5 7)
theorem t102311_ok : checkTreeNode 11 72 10 [4,1,9,6,8,7,3,0,0,2] [] [] t102311 = true := by
  decide +kernel
def t102310 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t102310_ok : checkTreeNode 11 72 10 [4,1,0,6,8,7,3,0,0,2] [9] [] t102310 = true := by
  decide +kernel
def t102309 : CertTree := (.advance 8 10 t141715)
theorem t102309_ok : checkTreeNode 11 72 10 [4,1,0,6,7,0,3,9,8,2] [] [] t102309 = true := by
  dsimp only [t102309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141715_ok]
  decide +kernel
def t102308 : CertTree := (.advance 8 10 t141714)
theorem t102308_ok : checkTreeNode 11 72 10 [4,1,0,6,7,9,3,0,8,2] [] [] t102308 = true := by
  dsimp only [t102308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141714_ok]
  decide +kernel
def t102307 : CertTree := (.conflictDup 1 3 8 10)
theorem t102307_ok : checkTreeNode 11 72 10 [4,1,9,6,7,0,3,0,8,2] [] [] t102307 = true := by
  decide +kernel
def t102306 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t102306_ok : checkTreeNode 11 72 10 [4,1,0,6,7,0,3,0,8,2] [9] [] t102306 = true := by
  decide +kernel
def t102305 : CertTree := (.conflictDup 6 8 8 10)
theorem t102305_ok : checkTreeNode 11 72 10 [4,1,0,6,7,0,3,8,9,2] [] [] t102305 = true := by
  decide +kernel
def t102304 : CertTree := (.branch false t141711 [(2,t141712),(8,t141713)])
theorem t102304_ok : checkTreeNode 11 72 10 [4,1,0,6,7,9,3,8,0,2] [] [] t102304 = true := by
  dsimp only [t102304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141711_ok,t141712_ok,t141713_ok]
  decide +kernel
def t102303 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t102303_ok : checkTreeNode 11 72 10 [4,1,9,6,7,0,3,8,0,2] [] [] t102303 = true := by
  decide +kernel
def t102302 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t102302_ok : checkTreeNode 11 72 10 [4,1,0,6,7,0,3,8,0,2] [9] [] t102302 = true := by
  decide +kernel
def t102301 : CertTree := (.conflictDup 5 7 8 10)
theorem t102301_ok : checkTreeNode 11 72 10 [4,1,0,6,7,8,3,0,9,2] [] [] t102301 = true := by
  decide +kernel
def t102300 : CertTree := (.branch false t141708 [(2,t141709),(8,t141710)])
theorem t102300_ok : checkTreeNode 11 72 10 [4,1,0,6,7,8,3,9,0,2] [] [] t102300 = true := by
  dsimp only [t102300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141708_ok,t141709_ok,t141710_ok]
  decide +kernel
def t102299 : CertTree := (.conflictDup 2 4 4 6)
theorem t102299_ok : checkTreeNode 11 72 10 [4,1,9,6,7,8,3,0,0,2] [] [] t102299 = true := by
  decide +kernel
def t102298 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t102298_ok : checkTreeNode 11 72 10 [4,1,0,6,7,8,3,0,0,2] [9] [] t102298 = true := by
  decide +kernel
def t102297 : CertTree := (.conflictDup 0 3 8 10)
theorem t102297_ok : checkTreeNode 11 72 10 [4,1,6,0,8,0,3,0,9,2] [] [] t102297 = true := by
  decide +kernel
def t102296 : CertTree := (.branch false t141704 [(3,t141705),(5,t141706),(8,t141707)])
theorem t102296_ok : checkTreeNode 11 72 10 [4,1,6,0,8,0,3,9,0,2] [] [] t102296 = true := by
  dsimp only [t102296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141704_ok,t141705_ok,t141706_ok,t141707_ok]
  decide +kernel
def t102295 : CertTree := (.branch false t141700 [(3,t141701),(7,t141702),(8,t141703)])
theorem t102295_ok : checkTreeNode 11 72 10 [4,1,6,0,8,9,3,0,0,2] [] [] t102295 = true := by
  dsimp only [t102295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141700_ok,t141701_ok,t141702_ok,t141703_ok]
  decide +kernel
def t102294 : CertTree := (.dual 2 [(1,p 0x1544841c398c)] [])
theorem t102294_ok : checkTreeNode 11 72 10 [4,1,6,9,8,0,3,0,0,2] [] [] t102294 = true := by
  decide +kernel
def t102293 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t102293_ok : checkTreeNode 11 72 10 [4,1,6,0,8,0,3,0,0,2] [9] [] t102293 = true := by
  decide +kernel
def t102131 : CertTree := (.branch false t141560 [(2,t141561),(3,t141562),(4,t141563)])
theorem t102131_ok : checkTreeNode 11 72 10 [4,1,0,0,0,3,9,7,6,2] [] [] t102131 = true := by
  dsimp only [t102131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141560_ok,t141561_ok,t141562_ok,t141563_ok]
  decide +kernel
def t102130 : CertTree := (.branch false t141556 [(2,t141557),(3,t141558),(6,t141559)])
theorem t102130_ok : checkTreeNode 11 72 10 [4,1,0,0,9,3,0,7,6,2] [] [] t102130 = true := by
  dsimp only [t102130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141556_ok,t141557_ok,t141558_ok,t141559_ok]
  decide +kernel
def t102129 : CertTree := (.branch false t141552 [(2,t141553),(4,t141554),(6,t141555)])
theorem t102129_ok : checkTreeNode 11 72 10 [4,1,0,9,0,3,0,7,6,2] [] [] t102129 = true := by
  dsimp only [t102129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141552_ok,t141553_ok,t141554_ok,t141555_ok]
  decide +kernel
def t102128 : CertTree := (.dual 2 [(1,p 0xf1ce61a2108),(1,p 0x2108)] [])
theorem t102128_ok : checkTreeNode 11 72 10 [4,1,9,0,0,3,0,7,6,2] [] [] t102128 = true := by
  decide +kernel
def t102127 : CertTree := (.dual 10000 [(455,p 0x2a49cc34d24418820c2),(227,p 0x2641cc34d24418820c2),(454,p 0x2641cc34d24418818c2),(1591,p 0x20e71a58e18c4),(228,p 0x1ce71a48e18c4),(227,p 0x162108)] [])
theorem t102127_ok : checkTreeNode 11 72 10 [4,1,0,0,0,3,0,7,6,2] [9] [] t102127 = true := by
  decide +kernel
def t102126 : CertTree := (.advance 5 7 t141551)
theorem t102126_ok : checkTreeNode 11 72 10 [4,1,0,0,0,3,7,9,6,2] [] [] t102126 = true := by
  dsimp only [t102126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141551_ok]
  decide +kernel
def t102125 : CertTree := (.advance 5 7 t141550)
theorem t102125_ok : checkTreeNode 11 72 10 [4,1,0,0,9,3,7,0,6,2] [] [] t102125 = true := by
  dsimp only [t102125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141550_ok]
  decide +kernel
def t102124 : CertTree := (.advance 5 7 t141549)
theorem t102124_ok : checkTreeNode 11 72 10 [4,1,0,9,0,3,7,0,6,2] [] [] t102124 = true := by
  dsimp only [t102124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141549_ok]
  decide +kernel
def t102123 : CertTree := (.conflictDup 1 3 5 7)
theorem t102123_ok : checkTreeNode 11 72 10 [4,1,9,0,0,3,7,0,6,2] [] [] t102123 = true := by
  decide +kernel
def t102122 : CertTree := (.dual 5 [(1,p 0x2a420e34b1c318818c2),(1,p 0x21081648e18c4),(1,p 0x162108)] [])
theorem t102122_ok : checkTreeNode 11 72 10 [4,1,0,0,0,3,7,0,6,2] [9] [] t102122 = true := by
  decide +kernel
def t102121 : CertTree := (.advance 4 6 t141548)
theorem t102121_ok : checkTreeNode 11 72 10 [4,1,0,0,7,3,0,9,6,2] [] [] t102121 = true := by
  dsimp only [t102121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141548_ok]
  decide +kernel
def t102120 : CertTree := (.advance 4 6 t141547)
theorem t102120_ok : checkTreeNode 11 72 10 [4,1,0,0,7,3,9,0,6,2] [] [] t102120 = true := by
  dsimp only [t102120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141547_ok]
  decide +kernel
def t102119 : CertTree := (.advance 4 6 t141546)
theorem t102119_ok : checkTreeNode 11 72 10 [4,1,0,9,7,3,0,0,6,2] [] [] t102119 = true := by
  dsimp only [t102119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141546_ok]
  decide +kernel
def t102118 : CertTree := (.conflictDup 1 3 4 6)
theorem t102118_ok : checkTreeNode 11 72 10 [4,1,9,0,7,3,0,0,6,2] [] [] t102118 = true := by
  decide +kernel
def t102117 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t102117_ok : checkTreeNode 11 72 10 [4,1,0,0,7,3,0,0,6,2] [9] [] t102117 = true := by
  decide +kernel
def t102116 : CertTree := (.branch false t141542 [(2,t141543),(4,t141544),(6,t141545)])
theorem t102116_ok : checkTreeNode 11 72 10 [4,1,0,7,0,3,0,9,6,2] [] [] t102116 = true := by
  dsimp only [t102116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141542_ok,t141543_ok,t141544_ok,t141545_ok]
  decide +kernel
def t102115 : CertTree := (.branch false t141538 [(2,t141539),(4,t141540),(7,t141541)])
theorem t102115_ok : checkTreeNode 11 72 10 [4,1,0,7,0,3,9,0,6,2] [] [] t102115 = true := by
  dsimp only [t102115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141538_ok,t141539_ok,t141540_ok,t141541_ok]
  decide +kernel
def t102114 : CertTree := (.branch false t141534 [(2,t141535),(6,t141536),(7,t141537)])
theorem t102114_ok : checkTreeNode 11 72 10 [4,1,0,7,9,3,0,0,6,2] [] [] t102114 = true := by
  dsimp only [t102114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141534_ok,t141535_ok,t141536_ok,t141537_ok]
  decide +kernel
def t102113 : CertTree := (.advance 1 3 t141533)
theorem t102113_ok : checkTreeNode 11 72 10 [4,1,9,7,0,3,0,0,6,2] [] [] t102113 = true := by
  dsimp only [t102113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141533_ok]
  decide +kernel
def t102112 : CertTree := (.dual 5 [(1,p 0x55120e61e314824418818c2)] [])
theorem t102112_ok : checkTreeNode 11 72 10 [4,1,0,7,0,3,0,0,6,2] [9] [] t102112 = true := by
  decide +kernel
def t63219 : CertTree := (.advance 8 10 t102328)
theorem t63219_ok : checkTreeNode 11 72 9 [4,1,0,6,0,0,3,8,7,2] [] [] t63219 = true := by
  dsimp only [t63219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102328_ok]
  decide +kernel
def t63218 : CertTree := (.advance 8 10 t102327)
theorem t63218_ok : checkTreeNode 11 72 9 [4,1,0,6,0,8,3,0,7,2] [] [] t63218 = true := by
  dsimp only [t63218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102327_ok]
  decide +kernel
def t63217 : CertTree := (.advance 8 10 t102326)
theorem t63217_ok : checkTreeNode 11 72 9 [4,1,0,6,8,0,3,0,7,2] [] [] t63217 = true := by
  dsimp only [t63217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102326_ok]
  decide +kernel
def t63216 : CertTree := (.conflictDup 1 3 8 10)
theorem t63216_ok : checkTreeNode 11 72 9 [4,1,8,6,0,0,3,0,7,2] [] [] t63216 = true := by
  decide +kernel
def t63215 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t63215_ok : checkTreeNode 11 72 9 [4,1,0,6,0,0,3,0,7,2] [8] [] t63215 = true := by
  decide +kernel
def t63214 : CertTree := (.conflictDup 6 8 8 10)
theorem t63214_ok : checkTreeNode 11 72 9 [4,1,0,6,0,0,3,7,8,2] [] [] t63214 = true := by
  decide +kernel
def t63213 : CertTree := (.branch false t102322 [(2,t102323),(4,t102324),(8,t102325)])
theorem t63213_ok : checkTreeNode 11 72 9 [4,1,0,6,0,8,3,7,0,2] [] [] t63213 = true := by
  dsimp only [t63213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102322_ok,t102323_ok,t102324_ok,t102325_ok]
  decide +kernel
def t63212 : CertTree := (.branch false t102318 [(2,t102319),(5,t102320),(8,t102321)])
theorem t63212_ok : checkTreeNode 11 72 9 [4,1,0,6,8,0,3,7,0,2] [] [] t63212 = true := by
  dsimp only [t63212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102318_ok,t102319_ok,t102320_ok,t102321_ok]
  decide +kernel
def t63211 : CertTree := (.dual 2 [(1,p 0xa4a47962948)] [])
theorem t63211_ok : checkTreeNode 11 72 9 [4,1,8,6,0,0,3,7,0,2] [] [] t63211 = true := by
  decide +kernel
def t63210 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t63210_ok : checkTreeNode 11 72 9 [4,1,0,6,0,0,3,7,0,2] [8] [] t63210 = true := by
  decide +kernel
def t63209 : CertTree := (.conflictDup 5 7 8 10)
theorem t63209_ok : checkTreeNode 11 72 9 [4,1,0,6,0,7,3,0,8,2] [] [] t63209 = true := by
  decide +kernel
def t63208 : CertTree := (.branch false t102314 [(2,t102315),(4,t102316),(8,t102317)])
theorem t63208_ok : checkTreeNode 11 72 9 [4,1,0,6,0,7,3,8,0,2] [] [] t63208 = true := by
  dsimp only [t63208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102314_ok,t102315_ok,t102316_ok,t102317_ok]
  decide +kernel
def t63207 : CertTree := (.branch false t102310 [(2,t102311),(7,t102312),(8,t102313)])
theorem t63207_ok : checkTreeNode 11 72 9 [4,1,0,6,8,7,3,0,0,2] [] [] t63207 = true := by
  dsimp only [t63207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102310_ok,t102311_ok,t102312_ok,t102313_ok]
  decide +kernel
def t63206 : CertTree := (.dual 10000 [(3333,p 0x55121071a2948),(1667,p 0xaa2420e)] [])
theorem t63206_ok : checkTreeNode 11 72 9 [4,1,8,6,0,7,3,0,0,2] [] [] t63206 = true := by
  decide +kernel
def t63205 : CertTree := (.dual 10001 [(263,p 0xaaa520e29062239483c718828c2),(1053,p 0xaaa4a0e25061e394824418820c2),(131,p 0x25290e18c4)] [])
theorem t63205_ok : checkTreeNode 11 72 9 [4,1,0,6,0,7,3,0,0,2] [8] [] t63205 = true := by
  decide +kernel
def t63204 : CertTree := (.branch false t102306 [(2,t102307),(5,t102308),(7,t102309)])
theorem t63204_ok : checkTreeNode 11 72 9 [4,1,0,6,7,0,3,0,8,2] [] [] t63204 = true := by
  dsimp only [t63204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102306_ok,t102307_ok,t102308_ok,t102309_ok]
  decide +kernel
def t63203 : CertTree := (.branch false t102302 [(2,t102303),(5,t102304),(8,t102305)])
theorem t63203_ok : checkTreeNode 11 72 9 [4,1,0,6,7,0,3,8,0,2] [] [] t63203 = true := by
  dsimp only [t63203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102302_ok,t102303_ok,t102304_ok,t102305_ok]
  decide +kernel
def t63202 : CertTree := (.branch false t102298 [(2,t102299),(7,t102300),(8,t102301)])
theorem t63202_ok : checkTreeNode 11 72 9 [4,1,0,6,7,8,3,0,0,2] [] [] t63202 = true := by
  dsimp only [t63202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102298_ok,t102299_ok,t102300_ok,t102301_ok]
  decide +kernel
def t63201 : CertTree := (.conflictDup 0 3 3 5)
theorem t63201_ok : checkTreeNode 11 72 9 [4,1,8,6,7,0,3,0,0,2] [] [] t63201 = true := by
  decide +kernel
def t63200 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t63200_ok : checkTreeNode 11 72 9 [4,1,0,6,7,0,3,0,0,2] [8] [] t63200 = true := by
  decide +kernel
def t63199 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t63199_ok : checkTreeNode 11 72 9 [4,1,6,0,0,0,3,0,8,2] [] [] t63199 = true := by
  decide +kernel
def t63198 : CertTree := (.conflictDup 0 3 6 8)
theorem t63198_ok : checkTreeNode 11 72 9 [4,1,6,0,0,0,3,8,0,2] [] [] t63198 = true := by
  decide +kernel
def t63197 : CertTree := (.conflictDup 0 3 5 7)
theorem t63197_ok : checkTreeNode 11 72 9 [4,1,6,0,0,8,3,0,0,2] [] [] t63197 = true := by
  decide +kernel
def t63196 : CertTree := (.branch false t102293 [(3,t102294),(5,t102295),(7,t102296),(8,t102297)])
theorem t63196_ok : checkTreeNode 11 72 9 [4,1,6,0,8,0,3,0,0,2] [] [] t63196 = true := by
  dsimp only [t63196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102293_ok,t102294_ok,t102295_ok,t102296_ok,t102297_ok]
  decide +kernel
def t63195 : CertTree := (.dual 2 [(1,p 0x55121071e294a)] [])
theorem t63195_ok : checkTreeNode 11 72 9 [4,1,6,8,0,0,3,0,0,2] [] [] t63195 = true := by
  decide +kernel
def t63194 : CertTree := (.dual 30 [(1,p 0x1554a41caa278c41852082902),(2,p 0x1554a41c89e68a41842082102),(2,p 0x54a42079a2908),(1,p 0xa4a46962108)] [])
theorem t63194_ok : checkTreeNode 11 72 9 [4,1,6,0,0,0,3,0,0,2] [8] [] t63194 = true := by
  decide +kernel
def t63078 : CertTree := (.branch false t102127 [(2,t102128),(3,t102129),(4,t102130),(6,t102131)])
theorem t63078_ok : checkTreeNode 11 72 9 [4,1,0,0,0,3,0,7,6,2] [] [] t63078 = true := by
  dsimp only [t63078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102127_ok,t102128_ok,t102129_ok,t102130_ok,t102131_ok]
  decide +kernel
def t63077 : CertTree := (.branch false t102122 [(2,t102123),(3,t102124),(4,t102125),(7,t102126)])
theorem t63077_ok : checkTreeNode 11 72 9 [4,1,0,0,0,3,7,0,6,2] [] [] t63077 = true := by
  dsimp only [t63077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102122_ok,t102123_ok,t102124_ok,t102125_ok,t102126_ok]
  decide +kernel
def t63076 : CertTree := (.branch false t102117 [(2,t102118),(3,t102119),(6,t102120),(7,t102121)])
theorem t63076_ok : checkTreeNode 11 72 9 [4,1,0,0,7,3,0,0,6,2] [] [] t63076 = true := by
  dsimp only [t63076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102117_ok,t102118_ok,t102119_ok,t102120_ok,t102121_ok]
  decide +kernel
def t63075 : CertTree := (.branch false t102112 [(2,t102113),(4,t102114),(6,t102115),(7,t102116)])
theorem t63075_ok : checkTreeNode 11 72 9 [4,1,0,7,0,3,0,0,6,2] [] [] t63075 = true := by
  dsimp only [t63075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102112_ok,t102113_ok,t102114_ok,t102115_ok,t102116_ok]
  decide +kernel
def t32266 : CertTree := (.branch false t63215 [(2,t63216),(4,t63217),(5,t63218),(7,t63219)])
theorem t32266_ok : checkTreeNode 11 72 8 [4,1,0,6,0,0,3,0,7,2] [] [] t32266 = true := by
  dsimp only [t32266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63215_ok,t63216_ok,t63217_ok,t63218_ok,t63219_ok]
  decide +kernel
def t32265 : CertTree := (.branch false t63210 [(2,t63211),(4,t63212),(5,t63213),(8,t63214)])
theorem t32265_ok : checkTreeNode 11 72 8 [4,1,0,6,0,0,3,7,0,2] [] [] t32265 = true := by
  dsimp only [t32265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63210_ok,t63211_ok,t63212_ok,t63213_ok,t63214_ok]
  decide +kernel
def t32264 : CertTree := (.branch false t63205 [(2,t63206),(4,t63207),(7,t63208),(8,t63209)])
theorem t32264_ok : checkTreeNode 11 72 8 [4,1,0,6,0,7,3,0,0,2] [] [] t32264 = true := by
  dsimp only [t32264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63205_ok,t63206_ok,t63207_ok,t63208_ok,t63209_ok]
  decide +kernel
def t32263 : CertTree := (.branch false t63200 [(2,t63201),(5,t63202),(7,t63203),(8,t63204)])
theorem t32263_ok : checkTreeNode 11 72 8 [4,1,0,6,7,0,3,0,0,2] [] [] t32263 = true := by
  dsimp only [t32263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63200_ok,t63201_ok,t63202_ok,t63203_ok,t63204_ok]
  decide +kernel
def t32262 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t32262_ok : checkTreeNode 11 72 8 [4,1,7,6,0,0,3,0,0,2] [] [] t32262 = true := by
  decide +kernel
def t32261 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t32261_ok : checkTreeNode 11 72 8 [4,1,0,6,0,0,3,0,0,2] [7] [] t32261 = true := by
  decide +kernel
def t32260 : CertTree := (.branch false t63194 [(3,t63195),(4,t63196),(5,t63197),(7,t63198),(8,t63199)])
theorem t32260_ok : checkTreeNode 11 72 8 [4,1,6,0,0,0,3,0,0,2] [] [] t32260 = true := by
  dsimp only [t32260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63194_ok,t63195_ok,t63196_ok,t63197_ok,t63198_ok,t63199_ok]
  decide +kernel
def t32192 : CertTree := (.advance 8 10 t63078)
theorem t32192_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,0,7,6,2] [] [] t32192 = true := by
  dsimp only [t32192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63078_ok]
  decide +kernel
def t32191 : CertTree := (.advance 8 10 t63077)
theorem t32191_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,7,0,6,2] [] [] t32191 = true := by
  dsimp only [t32191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63077_ok]
  decide +kernel
def t32190 : CertTree := (.advance 8 10 t63076)
theorem t32190_ok : checkTreeNode 11 72 8 [4,1,0,0,7,3,0,0,6,2] [] [] t32190 = true := by
  dsimp only [t32190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63076_ok]
  decide +kernel
def t32189 : CertTree := (.advance 8 10 t63075)
theorem t32189_ok : checkTreeNode 11 72 8 [4,1,0,7,0,3,0,0,6,2] [] [] t32189 = true := by
  dsimp only [t32189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63075_ok]
  decide +kernel
def t32188 : CertTree := (.conflictDup 1 3 8 10)
theorem t32188_ok : checkTreeNode 11 72 8 [4,1,7,0,0,3,0,0,6,2] [] [] t32188 = true := by
  decide +kernel
def t32187 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t32187_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,0,0,6,2] [7] [] t32187 = true := by
  decide +kernel
def t13624 : CertTree := (.branch false t32261 [(2,t32262),(4,t32263),(5,t32264),(7,t32265),(8,t32266)])
theorem t13624_ok : checkTreeNode 11 72 7 [4,1,0,6,0,0,3,0,0,2] [] [] t13624 = true := by
  dsimp only [t13624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32261_ok,t32262_ok,t32263_ok,t32264_ok,t32265_ok,t32266_ok]
  decide +kernel
def t13623 : CertTree := (.advance 1 3 t32260)
theorem t13623_ok : checkTreeNode 11 72 7 [4,1,6,0,0,0,3,0,0,2] [] [] t13623 = true := by
  dsimp only [t13623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32260_ok]
  decide +kernel
def t13622 : CertTree := (.dual 30 [(1,p 0x2aa94839544f34518828c2),(2,p 0x2aa9483913cd2c418820c2),(2,p 0xa94840f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t13622_ok : checkTreeNode 11 72 7 [4,1,0,0,0,0,3,0,0,2] [6] [] t13622 = true := by
  decide +kernel
def t13557 : CertTree := (.branch false t32187 [(2,t32188),(3,t32189),(4,t32190),(6,t32191),(7,t32192)])
theorem t13557_ok : checkTreeNode 11 72 7 [4,1,0,0,0,3,0,0,6,2] [] [] t13557 = true := by
  dsimp only [t13557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32187_ok,t32188_ok,t32189_ok,t32190_ok,t32191_ok,t32192_ok]
  decide +kernel
end Pure11L72
