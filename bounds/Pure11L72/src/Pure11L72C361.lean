import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229801 : CertTree := (.conflictDup 4 6 6 9)
theorem t229801_ok : checkTreeNode 11 72 17 [3,6,14,10,1,16,4,8,5,2] [] [] t229801 = true := by
  decide +kernel
def t229800 : CertTree := (.dual 10000 [(833,p 0x4483143988),(834,p 0x1e398a)] [])
theorem t229800_ok : checkTreeNode 11 72 17 [3,6,14,10,1,0,4,8,5,2] [16] [] t229800 = true := by
  decide +kernel
def t228402 : CertTree := (.branch false t229800 [(5,t229801)])
theorem t228402_ok : checkTreeNode 11 72 16 [3,6,14,10,1,0,4,8,5,2] [] [] t228402 = true := by
  dsimp only [t228402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229800_ok,t229801_ok]
  decide +kernel
def t225662 : CertTree := (.conflictDup 4 6 7 10)
theorem t225662_ok : checkTreeNode 11 72 15 [3,6,0,10,1,14,4,8,5,2] [] [] t225662 = true := by
  decide +kernel
def t225661 : CertTree := (.advance 7 10 t228402)
theorem t225661_ok : checkTreeNode 11 72 15 [3,6,14,10,1,0,4,8,5,2] [] [] t225661 = true := by
  dsimp only [t225661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228402_ok]
  decide +kernel
def t225660 : CertTree := (.dual 10000 [(833,p 0x44831439882c518828c2),(834,p 0x1e398a1c318818c2)] [])
theorem t225660_ok : checkTreeNode 11 72 15 [3,6,0,10,1,0,4,8,5,2] [14] [] t225660 = true := by
  decide +kernel
def t225659 : CertTree := (.conflictDup 4 6 7 10)
theorem t225659_ok : checkTreeNode 11 72 15 [3,5,0,11,1,14,4,6,7,2] [] [] t225659 = true := by
  decide +kernel
def t225658 : CertTree := (.conflictDup 1 3 6 10)
theorem t225658_ok : checkTreeNode 11 72 15 [3,5,14,11,1,0,4,6,7,2] [] [] t225658 = true := by
  decide +kernel
def t225657 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225657_ok : checkTreeNode 11 72 15 [3,5,0,11,1,0,4,6,7,2] [14] [] t225657 = true := by
  decide +kernel
def t219991 : CertTree := (.branch false t225660 [(2,t225661),(5,t225662)])
theorem t219991_ok : checkTreeNode 11 72 14 [3,6,0,10,1,0,4,8,5,2] [] [] t219991 = true := by
  dsimp only [t219991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225660_ok,t225661_ok,t225662_ok]
  decide +kernel
def t219990 : CertTree := (.conflictDup 5 7 7 10)
theorem t219990_ok : checkTreeNode 11 72 14 [3,8,0,6,1,13,4,5,10,2] [] [] t219990 = true := by
  decide +kernel
def t219989 : CertTree := (.conflictDup 1 3 6 10)
theorem t219989_ok : checkTreeNode 11 72 14 [3,8,13,6,1,0,4,5,10,2] [] [] t219989 = true := by
  decide +kernel
def t219988 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219988_ok : checkTreeNode 11 72 14 [3,8,0,6,1,0,4,5,10,2] [13] [] t219988 = true := by
  decide +kernel
def t219987 : CertTree := (.conflictDup 5 7 7 10)
theorem t219987_ok : checkTreeNode 11 72 14 [3,9,0,5,1,13,4,7,8,2] [] [] t219987 = true := by
  decide +kernel
def t219986 : CertTree := (.conflictDup 2 5 6 9)
theorem t219986_ok : checkTreeNode 11 72 14 [3,9,13,5,1,0,4,7,8,2] [] [] t219986 = true := by
  decide +kernel
def t219985 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219985_ok : checkTreeNode 11 72 14 [3,9,0,5,1,0,4,7,8,2] [13] [] t219985 = true := by
  decide +kernel
def t219984 : CertTree := (.conflictDup 3 6 7 10)
theorem t219984_ok : checkTreeNode 11 72 14 [3,7,0,5,1,13,4,8,9,2] [] [] t219984 = true := by
  decide +kernel
def t219983 : CertTree := (.conflictDup 2 5 7 10)
theorem t219983_ok : checkTreeNode 11 72 14 [3,7,13,5,1,0,4,8,9,2] [] [] t219983 = true := by
  decide +kernel
def t219982 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t219982_ok : checkTreeNode 11 72 14 [3,7,0,5,1,0,4,8,9,2] [13] [] t219982 = true := by
  decide +kernel
def t219981 : CertTree := (.branch false t225657 [(2,t225658),(5,t225659)])
theorem t219981_ok : checkTreeNode 11 72 14 [3,5,0,11,1,0,4,6,7,2] [] [] t219981 = true := by
  dsimp only [t219981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225657_ok,t225658_ok,t225659_ok]
  decide +kernel
def t207103 : CertTree := (.conflictDup 0 3 7 9)
theorem t207103_ok : checkTreeNode 11 72 13 [3,8,6,9,1,0,4,12,5,2] [] [] t207103 = true := by
  decide +kernel
def t207102 : CertTree := (.conflictDup 2 5 5 7)
theorem t207102_ok : checkTreeNode 11 72 13 [3,8,6,9,1,12,4,0,5,2] [] [] t207102 = true := by
  decide +kernel
def t207101 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t207101_ok : checkTreeNode 11 72 13 [3,8,6,9,1,0,4,0,5,2] [12] [] t207101 = true := by
  decide +kernel
def t207100 : CertTree := (.advance 7 9 t219991)
theorem t207100_ok : checkTreeNode 11 72 13 [3,6,0,10,1,0,4,8,5,2] [] [] t207100 = true := by
  dsimp only [t207100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219991_ok]
  decide +kernel
def t207099 : CertTree := (.conflictDup 2 5 7 10)
theorem t207099_ok : checkTreeNode 11 72 13 [3,6,8,10,1,0,4,12,5,2] [] [] t207099 = true := by
  decide +kernel
def t207098 : CertTree := (.conflictDup 0 3 4 7)
theorem t207098_ok : checkTreeNode 11 72 13 [3,6,8,10,1,12,4,0,5,2] [] [] t207098 = true := by
  decide +kernel
def t207097 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t207097_ok : checkTreeNode 11 72 13 [3,6,8,10,1,0,4,0,5,2] [12] [] t207097 = true := by
  decide +kernel
def t207096 : CertTree := (.conflictDup 4 6 7 9)
theorem t207096_ok : checkTreeNode 11 72 13 [3,11,0,6,1,12,4,5,8,2] [] [] t207096 = true := by
  decide +kernel
def t207095 : CertTree := (.conflictDup 2 5 6 10)
theorem t207095_ok : checkTreeNode 11 72 13 [3,11,12,6,1,0,4,5,8,2] [] [] t207095 = true := by
  decide +kernel
def t207094 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207094_ok : checkTreeNode 11 72 13 [3,11,0,6,1,0,4,5,8,2] [12] [] t207094 = true := by
  decide +kernel
def t207093 : CertTree := (.branch false t219988 [(2,t219989),(5,t219990)])
theorem t207093_ok : checkTreeNode 11 72 13 [3,8,0,6,1,0,4,5,10,2] [] [] t207093 = true := by
  dsimp only [t207093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219988_ok,t219989_ok,t219990_ok]
  decide +kernel
def t207092 : CertTree := (.conflictDup 4 7 7 9)
theorem t207092_ok : checkTreeNode 11 72 13 [3,8,0,5,1,12,4,10,7,2] [] [] t207092 = true := by
  decide +kernel
def t207091 : CertTree := (.conflictDup 2 4 7 9)
theorem t207091_ok : checkTreeNode 11 72 13 [3,8,12,5,1,0,4,10,7,2] [] [] t207091 = true := by
  decide +kernel
def t207090 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t207090_ok : checkTreeNode 11 72 13 [3,8,0,5,1,0,4,10,7,2] [12] [] t207090 = true := by
  decide +kernel
def t207089 : CertTree := (.branch false t219985 [(2,t219986),(5,t219987)])
theorem t207089_ok : checkTreeNode 11 72 13 [3,9,0,5,1,0,4,7,8,2] [] [] t207089 = true := by
  dsimp only [t207089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219985_ok,t219986_ok,t219987_ok]
  decide +kernel
def t207088 : CertTree := (.branch false t219982 [(2,t219983),(5,t219984)])
theorem t207088_ok : checkTreeNode 11 72 13 [3,7,0,5,1,0,4,8,9,2] [] [] t207088 = true := by
  dsimp only [t207088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219982_ok,t219983_ok,t219984_ok]
  decide +kernel
def t207087 : CertTree := (.advance 7 9 t219981)
theorem t207087_ok : checkTreeNode 11 72 13 [3,5,0,11,1,0,4,6,7,2] [] [] t207087 = true := by
  dsimp only [t207087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219981_ok]
  decide +kernel
def t207086 : CertTree := (.conflictDup 3 6 7 9)
theorem t207086_ok : checkTreeNode 11 72 13 [3,5,0,6,1,12,4,10,9,2] [] [] t207086 = true := by
  decide +kernel
def t207085 : CertTree := (.conflictDup 2 5 7 9)
theorem t207085_ok : checkTreeNode 11 72 13 [3,5,12,6,1,0,4,10,9,2] [] [] t207085 = true := by
  decide +kernel
def t207084 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t207084_ok : checkTreeNode 11 72 13 [3,5,0,6,1,0,4,10,9,2] [12] [] t207084 = true := by
  decide +kernel
def t182585 : CertTree := (.conflictDup 1 3 7 9)
theorem t182585_ok : checkTreeNode 11 72 12 [3,10,6,8,1,0,4,11,5,2] [] [] t182585 = true := by
  decide +kernel
def t182584 : CertTree := (.conflictDup 2 5 5 7)
theorem t182584_ok : checkTreeNode 11 72 12 [3,10,6,8,1,11,4,0,5,2] [] [] t182584 = true := by
  decide +kernel
def t182583 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t182583_ok : checkTreeNode 11 72 12 [3,10,6,8,1,0,4,0,5,2] [11] [] t182583 = true := by
  decide +kernel
def t182582 : CertTree := (.branch false t207101 [(5,t207102),(7,t207103)])
theorem t182582_ok : checkTreeNode 11 72 12 [3,8,6,9,1,0,4,0,5,2] [] [] t182582 = true := by
  dsimp only [t182582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207101_ok,t207102_ok,t207103_ok]
  decide +kernel
def t182581 : CertTree := (.advance 6 8 t207100)
theorem t182581_ok : checkTreeNode 11 72 12 [3,6,0,10,1,0,4,8,5,2] [] [] t182581 = true := by
  dsimp only [t182581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207100_ok]
  decide +kernel
def t182580 : CertTree := (.branch false t207097 [(5,t207098),(7,t207099)])
theorem t182580_ok : checkTreeNode 11 72 12 [3,6,8,10,1,0,4,0,5,2] [] [] t182580 = true := by
  dsimp only [t182580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207097_ok,t207098_ok,t207099_ok]
  decide +kernel
def t182579 : CertTree := (.conflictDup 5 7 7 10)
theorem t182579_ok : checkTreeNode 11 72 12 [3,0,0,6,1,11,4,5,8,2] [] [] t182579 = true := by
  decide +kernel
def t182578 : CertTree := (.conflictDup 2 4 6 9)
theorem t182578_ok : checkTreeNode 11 72 12 [3,0,11,6,1,0,4,5,8,2] [] [] t182578 = true := by
  decide +kernel
def t182577 : CertTree := (.branch false t207094 [(2,t207095),(5,t207096)])
theorem t182577_ok : checkTreeNode 11 72 12 [3,11,0,6,1,0,4,5,8,2] [] [] t182577 = true := by
  dsimp only [t182577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207094_ok,t207095_ok,t207096_ok]
  decide +kernel
def t182576 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t182576_ok : checkTreeNode 11 72 12 [3,0,0,6,1,0,4,5,8,2] [11] [] t182576 = true := by
  decide +kernel
def t182575 : CertTree := (.advance 8 10 t207093)
theorem t182575_ok : checkTreeNode 11 72 12 [3,8,0,6,1,0,4,5,10,2] [] [] t182575 = true := by
  dsimp only [t182575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207093_ok]
  decide +kernel
def t182574 : CertTree := (.conflictDup 3 6 7 10)
theorem t182574_ok : checkTreeNode 11 72 12 [3,10,0,5,1,11,4,8,7,2] [] [] t182574 = true := by
  decide +kernel
def t182573 : CertTree := (.conflictDup 2 5 7 10)
theorem t182573_ok : checkTreeNode 11 72 12 [3,10,11,5,1,0,4,8,7,2] [] [] t182573 = true := by
  decide +kernel
def t182572 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182572_ok : checkTreeNode 11 72 12 [3,10,0,5,1,0,4,8,7,2] [11] [] t182572 = true := by
  decide +kernel
def t182571 : CertTree := (.branch false t207090 [(2,t207091),(5,t207092)])
theorem t182571_ok : checkTreeNode 11 72 12 [3,8,0,5,1,0,4,10,7,2] [] [] t182571 = true := by
  dsimp only [t182571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207090_ok,t207091_ok,t207092_ok]
  decide +kernel
def t182570 : CertTree := (.advance 0 2 t207089)
theorem t182570_ok : checkTreeNode 11 72 12 [3,9,0,5,1,0,4,7,8,2] [] [] t182570 = true := by
  dsimp only [t182570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207089_ok]
  decide +kernel
def t182569 : CertTree := (.advance 6 8 t207088)
theorem t182569_ok : checkTreeNode 11 72 12 [3,7,0,5,1,0,4,8,9,2] [] [] t182569 = true := by
  dsimp only [t182569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207088_ok]
  decide +kernel
def t182568 : CertTree := (.conflictDup 5 7 7 10)
theorem t182568_ok : checkTreeNode 11 72 12 [3,5,0,0,1,11,4,6,7,2] [] [] t182568 = true := by
  decide +kernel
def t182567 : CertTree := (.advance 3 5 t207087)
theorem t182567_ok : checkTreeNode 11 72 12 [3,5,0,11,1,0,4,6,7,2] [] [] t182567 = true := by
  dsimp only [t182567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207087_ok]
  decide +kernel
def t182566 : CertTree := (.conflictDup 0 3 6 10)
theorem t182566_ok : checkTreeNode 11 72 12 [3,5,11,0,1,0,4,6,7,2] [] [] t182566 = true := by
  decide +kernel
def t182565 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t182565_ok : checkTreeNode 11 72 12 [3,5,0,0,1,0,4,6,7,2] [11] [] t182565 = true := by
  decide +kernel
def t182564 : CertTree := (.branch false t207084 [(2,t207085),(5,t207086)])
theorem t182564_ok : checkTreeNode 11 72 12 [3,5,0,6,1,0,4,10,9,2] [] [] t182564 = true := by
  dsimp only [t182564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207084_ok,t207085_ok,t207086_ok]
  decide +kernel
def t182563 : CertTree := (.conflictDup 4 6 8 10)
theorem t182563_ok : checkTreeNode 11 72 12 [3,5,0,6,1,11,4,9,10,2] [] [] t182563 = true := by
  decide +kernel
def t182562 : CertTree := (.conflictDup 0 3 7 9)
theorem t182562_ok : checkTreeNode 11 72 12 [3,5,11,6,1,0,4,9,10,2] [] [] t182562 = true := by
  decide +kernel
def t182561 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t182561_ok : checkTreeNode 11 72 12 [3,5,0,6,1,0,4,9,10,2] [11] [] t182561 = true := by
  decide +kernel
def t149551 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t149551_ok : checkTreeNode 11 72 11 [3,0,6,0,1,8,4,10,5,2] [] [] t149551 = true := by
  decide +kernel
def t149550 : CertTree := (.dual 10001 [(455,p 0xa94838a418520a21041a3082),(681,p 0x152907162882)] [])
theorem t149550_ok : checkTreeNode 11 72 11 [3,0,6,10,1,8,4,0,5,2] [] [] t149550 = true := by
  decide +kernel
def t149549 : CertTree := (.conflictDup 0 2 4 7)
theorem t149549_ok : checkTreeNode 11 72 11 [3,10,6,0,1,8,4,0,5,2] [] [] t149549 = true := by
  decide +kernel
def t149548 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t149548_ok : checkTreeNode 11 72 11 [3,0,6,0,1,8,4,0,5,2] [10] [] t149548 = true := by
  decide +kernel
def t149547 : CertTree := (.conflictDup 2 5 7 9)
theorem t149547_ok : checkTreeNode 11 72 11 [3,0,6,8,1,0,4,10,5,2] [] [] t149547 = true := by
  decide +kernel
def t149546 : CertTree := (.conflictDup 2 4 5 7)
theorem t149546_ok : checkTreeNode 11 72 11 [3,0,6,8,1,10,4,0,5,2] [] [] t149546 = true := by
  decide +kernel
def t149545 : CertTree := (.branch false t182583 [(5,t182584),(7,t182585)])
theorem t149545_ok : checkTreeNode 11 72 11 [3,10,6,8,1,0,4,0,5,2] [] [] t149545 = true := by
  dsimp only [t149545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182583_ok,t182584_ok,t182585_ok]
  decide +kernel
def t149544 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t149544_ok : checkTreeNode 11 72 11 [3,0,6,8,1,0,4,0,5,2] [10] [] t149544 = true := by
  decide +kernel
def t149543 : CertTree := (.advance 0 2 t182582)
theorem t149543_ok : checkTreeNode 11 72 11 [3,8,6,9,1,0,4,0,5,2] [] [] t149543 = true := by
  dsimp only [t149543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182582_ok]
  decide +kernel
def t149542 : CertTree := (.conflictDup 4 7 7 10)
theorem t149542_ok : checkTreeNode 11 72 11 [3,6,0,0,1,10,4,8,5,2] [] [] t149542 = true := by
  decide +kernel
def t149541 : CertTree := (.advance 3 5 t182581)
theorem t149541_ok : checkTreeNode 11 72 11 [3,6,0,10,1,0,4,8,5,2] [] [] t149541 = true := by
  dsimp only [t149541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182581_ok]
  decide +kernel
def t149540 : CertTree := (.conflictDup 0 3 6 10)
theorem t149540_ok : checkTreeNode 11 72 11 [3,6,10,0,1,0,4,8,5,2] [] [] t149540 = true := by
  decide +kernel
def t149539 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t149539_ok : checkTreeNode 11 72 11 [3,6,0,0,1,0,4,8,5,2] [10] [] t149539 = true := by
  decide +kernel
def t149538 : CertTree := (.conflictDup 0 3 7 10)
theorem t149538_ok : checkTreeNode 11 72 11 [3,6,8,0,1,0,4,10,5,2] [] [] t149538 = true := by
  decide +kernel
def t149537 : CertTree := (.conflictDup 1 3 5 7)
theorem t149537_ok : checkTreeNode 11 72 11 [3,6,8,0,1,10,4,0,5,2] [] [] t149537 = true := by
  decide +kernel
def t149536 : CertTree := (.advance 3 5 t182580)
theorem t149536_ok : checkTreeNode 11 72 11 [3,6,8,10,1,0,4,0,5,2] [] [] t149536 = true := by
  dsimp only [t149536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182580_ok]
  decide +kernel
def t149535 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t149535_ok : checkTreeNode 11 72 11 [3,6,8,0,1,0,4,0,5,2] [10] [] t149535 = true := by
  decide +kernel
def t149534 : CertTree := (.branch false t182576 [(1,t182577),(2,t182578),(5,t182579)])
theorem t149534_ok : checkTreeNode 11 72 11 [3,0,0,6,1,0,4,5,8,2] [] [] t149534 = true := by
  dsimp only [t149534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182576_ok,t182577_ok,t182578_ok,t182579_ok]
  decide +kernel
def t149533 : CertTree := (.advance 0 2 t182575)
theorem t149533_ok : checkTreeNode 11 72 11 [3,8,0,6,1,0,4,5,10,2] [] [] t149533 = true := by
  dsimp only [t149533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182575_ok]
  decide +kernel
def t149532 : CertTree := (.conflictDup 0 2 4 6)
theorem t149532_ok : checkTreeNode 11 72 11 [3,8,0,6,1,10,4,5,0,2] [] [] t149532 = true := by
  decide +kernel
def t149531 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t149531_ok : checkTreeNode 11 72 11 [3,8,10,6,1,0,4,5,0,2] [] [] t149531 = true := by
  decide +kernel
def t149530 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t149530_ok : checkTreeNode 11 72 11 [3,8,0,6,1,0,4,5,0,2] [10] [] t149530 = true := by
  decide +kernel
def t149529 : CertTree := (.conflictDup 4 7 7 9)
theorem t149529_ok : checkTreeNode 11 72 11 [3,0,0,5,1,10,4,8,7,2] [] [] t149529 = true := by
  decide +kernel
def t149528 : CertTree := (.conflictDup 2 4 7 9)
theorem t149528_ok : checkTreeNode 11 72 11 [3,0,10,5,1,0,4,8,7,2] [] [] t149528 = true := by
  decide +kernel
def t149527 : CertTree := (.branch false t182572 [(2,t182573),(5,t182574)])
theorem t149527_ok : checkTreeNode 11 72 11 [3,10,0,5,1,0,4,8,7,2] [] [] t149527 = true := by
  dsimp only [t149527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182572_ok,t182573_ok,t182574_ok]
  decide +kernel
def t149526 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t149526_ok : checkTreeNode 11 72 11 [3,0,0,5,1,0,4,8,7,2] [10] [] t149526 = true := by
  decide +kernel
def t149525 : CertTree := (.advance 0 2 t182571)
theorem t149525_ok : checkTreeNode 11 72 11 [3,8,0,5,1,0,4,10,7,2] [] [] t149525 = true := by
  dsimp only [t149525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182571_ok]
  decide +kernel
def t149524 : CertTree := (.conflictDup 0 2 4 6)
theorem t149524_ok : checkTreeNode 11 72 11 [3,8,0,5,1,10,4,0,7,2] [] [] t149524 = true := by
  decide +kernel
def t149523 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t149523_ok : checkTreeNode 11 72 11 [3,8,10,5,1,0,4,0,7,2] [] [] t149523 = true := by
  decide +kernel
def t149522 : CertTree := (.dual 8 [(1,p 0x2a520e44731431882c518820c2),(1,p 0x8420318c)] [])
theorem t149522_ok : checkTreeNode 11 72 11 [3,8,0,5,1,0,4,0,7,2] [10] [] t149522 = true := by
  decide +kernel
def t149521 : CertTree := (.advance 6 8 t182570)
theorem t149521_ok : checkTreeNode 11 72 11 [3,9,0,5,1,0,4,7,8,2] [] [] t149521 = true := by
  dsimp only [t149521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182570_ok]
  decide +kernel
def t149520 : CertTree := (.advance 8 10 t182569)
theorem t149520_ok : checkTreeNode 11 72 11 [3,7,0,5,1,0,4,8,9,2] [] [] t149520 = true := by
  dsimp only [t149520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182569_ok]
  decide +kernel
def t149519 : CertTree := (.branch false t182565 [(2,t182566),(3,t182567),(5,t182568)])
theorem t149519_ok : checkTreeNode 11 72 11 [3,5,0,0,1,0,4,6,7,2] [] [] t149519 = true := by
  dsimp only [t149519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182565_ok,t182566_ok,t182567_ok,t182568_ok]
  decide +kernel
def t149518 : CertTree := (.advance 8 10 t182564)
theorem t149518_ok : checkTreeNode 11 72 11 [3,5,0,6,1,0,4,10,9,2] [] [] t149518 = true := by
  dsimp only [t149518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182564_ok]
  decide +kernel
def t149517 : CertTree := (.conflictDup 4 6 8 10)
theorem t149517_ok : checkTreeNode 11 72 11 [3,5,0,6,1,10,4,0,9,2] [] [] t149517 = true := by
  decide +kernel
def t149516 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t149516_ok : checkTreeNode 11 72 11 [3,5,10,6,1,0,4,0,9,2] [] [] t149516 = true := by
  decide +kernel
def t149515 : CertTree := (.dual 8 [(1,p 0x2a520e44731431882c518820c2),(1,p 0x8420318c)] [])
theorem t149515_ok : checkTreeNode 11 72 11 [3,5,0,6,1,0,4,0,9,2] [10] [] t149515 = true := by
  decide +kernel
def t149514 : CertTree := (.branch false t182561 [(2,t182562),(5,t182563)])
theorem t149514_ok : checkTreeNode 11 72 11 [3,5,0,6,1,0,4,9,10,2] [] [] t149514 = true := by
  dsimp only [t149514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182561_ok,t182562_ok,t182563_ok]
  decide +kernel
def t149513 : CertTree := (.dual 9998 [(769,p 0x15292814938a498524a3c618830c2),(2308,p 0x4a52)] [])
theorem t149513_ok : checkTreeNode 11 72 11 [3,5,0,6,1,10,4,9,0,2] [] [] t149513 = true := by
  decide +kernel
def t149512 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t149512_ok : checkTreeNode 11 72 11 [3,5,10,6,1,0,4,9,0,2] [] [] t149512 = true := by
  decide +kernel
def t149511 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t149511_ok : checkTreeNode 11 72 11 [3,5,0,6,1,0,4,9,0,2] [10] [] t149511 = true := by
  decide +kernel
def t149510 : CertTree := (.conflictDup 0 3 6 8)
theorem t149510_ok : checkTreeNode 11 72 11 [3,5,6,0,1,0,4,10,7,2] [] [] t149510 = true := by
  decide +kernel
def t149509 : CertTree := (.conflictDup 0 3 5 7)
theorem t149509_ok : checkTreeNode 11 72 11 [3,5,6,0,1,10,4,0,7,2] [] [] t149509 = true := by
  decide +kernel
def t149508 : CertTree := (.conflictDup 1 3 3 5)
theorem t149508_ok : checkTreeNode 11 72 11 [3,5,6,10,1,0,4,0,7,2] [] [] t149508 = true := by
  decide +kernel
def t149507 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t149507_ok : checkTreeNode 11 72 11 [3,5,6,0,1,0,4,0,7,2] [10] [] t149507 = true := by
  decide +kernel
def t110352 : CertTree := (.branch false t149548 [(1,t149549),(3,t149550),(7,t149551)])
theorem t110352_ok : checkTreeNode 11 72 10 [3,0,6,0,1,8,4,0,5,2] [] [] t110352 = true := by
  dsimp only [t110352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149548_ok,t149549_ok,t149550_ok,t149551_ok]
  decide +kernel
def t110351 : CertTree := (.branch false t149544 [(1,t149545),(5,t149546),(7,t149547)])
theorem t110351_ok : checkTreeNode 11 72 10 [3,0,6,8,1,0,4,0,5,2] [] [] t110351 = true := by
  dsimp only [t110351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149544_ok,t149545_ok,t149546_ok,t149547_ok]
  decide +kernel
def t110350 : CertTree := (.conflictDup 1 3 7 9)
theorem t110350_ok : checkTreeNode 11 72 10 [3,8,6,0,1,0,4,9,5,2] [] [] t110350 = true := by
  decide +kernel
def t110349 : CertTree := (.conflictDup 1 3 4 7)
theorem t110349_ok : checkTreeNode 11 72 10 [3,8,6,0,1,9,4,0,5,2] [] [] t110349 = true := by
  decide +kernel
def t110348 : CertTree := (.advance 3 5 t149543)
theorem t110348_ok : checkTreeNode 11 72 10 [3,8,6,9,1,0,4,0,5,2] [] [] t110348 = true := by
  dsimp only [t110348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149543_ok]
  decide +kernel
def t110347 : CertTree := (.dual 10000 [(526,p 0x2a520e44831478a41852082902),(527,p 0xa94838f1cc51a2906),(526,p 0xa92838f1cc5162906)] [])
theorem t110347_ok : checkTreeNode 11 72 10 [3,8,6,0,1,0,4,0,5,2] [9] [] t110347 = true := by
  decide +kernel
def t110346 : CertTree := (.branch false t149539 [(2,t149540),(3,t149541),(5,t149542)])
theorem t110346_ok : checkTreeNode 11 72 10 [3,6,0,0,1,0,4,8,5,2] [] [] t110346 = true := by
  dsimp only [t110346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149539_ok,t149540_ok,t149541_ok,t149542_ok]
  decide +kernel
def t110345 : CertTree := (.branch false t149535 [(3,t149536),(5,t149537),(7,t149538)])
theorem t110345_ok : checkTreeNode 11 72 10 [3,6,8,0,1,0,4,0,5,2] [] [] t110345 = true := by
  dsimp only [t110345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149535_ok,t149536_ok,t149537_ok,t149538_ok]
  decide +kernel
def t110344 : CertTree := (.advance 8 10 t149534)
theorem t110344_ok : checkTreeNode 11 72 10 [3,0,0,6,1,0,4,5,8,2] [] [] t110344 = true := by
  dsimp only [t110344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149534_ok]
  decide +kernel
def t110343 : CertTree := (.branch false t149530 [(2,t149531),(5,t149532),(8,t149533)])
theorem t110343_ok : checkTreeNode 11 72 10 [3,8,0,6,1,0,4,5,0,2] [] [] t110343 = true := by
  dsimp only [t110343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149530_ok,t149531_ok,t149532_ok,t149533_ok]
  decide +kernel
def t110342 : CertTree := (.branch false t149526 [(1,t149527),(2,t149528),(5,t149529)])
theorem t110342_ok : checkTreeNode 11 72 10 [3,0,0,5,1,0,4,8,7,2] [] [] t110342 = true := by
  dsimp only [t110342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149526_ok,t149527_ok,t149528_ok,t149529_ok]
  decide +kernel
def t110341 : CertTree := (.branch false t149522 [(2,t149523),(5,t149524),(7,t149525)])
theorem t110341_ok : checkTreeNode 11 72 10 [3,8,0,5,1,0,4,0,7,2] [] [] t110341 = true := by
  dsimp only [t110341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149522_ok,t149523_ok,t149524_ok,t149525_ok]
  decide +kernel
def t110340 : CertTree := (.conflictDup 4 6 8 10)
theorem t110340_ok : checkTreeNode 11 72 10 [3,0,0,5,1,9,4,7,8,2] [] [] t110340 = true := by
  decide +kernel
def t110339 : CertTree := (.conflictDup 2 5 7 9)
theorem t110339_ok : checkTreeNode 11 72 10 [3,0,9,5,1,0,4,7,8,2] [] [] t110339 = true := by
  decide +kernel
def t110338 : CertTree := (.advance 8 10 t149521)
theorem t110338_ok : checkTreeNode 11 72 10 [3,9,0,5,1,0,4,7,8,2] [] [] t110338 = true := by
  dsimp only [t110338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149521_ok]
  decide +kernel
def t110337 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t110337_ok : checkTreeNode 11 72 10 [3,0,0,5,1,0,4,7,8,2] [9] [] t110337 = true := by
  decide +kernel
def t110336 : CertTree := (.advance 0 2 t149520)
theorem t110336_ok : checkTreeNode 11 72 10 [3,7,0,5,1,0,4,8,9,2] [] [] t110336 = true := by
  dsimp only [t110336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149520_ok]
  decide +kernel
def t110335 : CertTree := (.conflictDup 0 2 4 6)
theorem t110335_ok : checkTreeNode 11 72 10 [3,7,0,5,1,9,4,8,0,2] [] [] t110335 = true := by
  decide +kernel
def t110334 : CertTree := (.dual 10002 [(556,p 0xa94940a49c88e62863103186),(555,p 0x54a4a0524e4473143188),(556,p 0x2a52503c73143188)] [])
theorem t110334_ok : checkTreeNode 11 72 10 [3,7,9,5,1,0,4,8,0,2] [] [] t110334 = true := by
  decide +kernel
def t110333 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t110333_ok : checkTreeNode 11 72 10 [3,7,0,5,1,0,4,8,0,2] [9] [] t110333 = true := by
  decide +kernel
def t110332 : CertTree := (.conflictDup 0 3 7 9)
theorem t110332_ok : checkTreeNode 11 72 10 [3,7,5,0,1,0,4,9,6,2] [] [] t110332 = true := by
  decide +kernel
def t110331 : CertTree := (.conflictDup 0 2 4 6)
theorem t110331_ok : checkTreeNode 11 72 10 [3,7,5,0,1,9,4,0,6,2] [] [] t110331 = true := by
  decide +kernel
def t110330 : CertTree := (.conflictDup 0 2 3 5)
theorem t110330_ok : checkTreeNode 11 72 10 [3,7,5,9,1,0,4,0,6,2] [] [] t110330 = true := by
  decide +kernel
def t110329 : CertTree := (.dual 10000 [(526,p 0x2a520e44831478a41852082902),(527,p 0xa94838f1cc51a2906),(526,p 0xa92838f1cc5162906)] [])
theorem t110329_ok : checkTreeNode 11 72 10 [3,7,5,0,1,0,4,0,6,2] [9] [] t110329 = true := by
  decide +kernel
def t110328 : CertTree := (.advance 6 8 t149519)
theorem t110328_ok : checkTreeNode 11 72 10 [3,5,0,0,1,0,4,6,7,2] [] [] t110328 = true := by
  dsimp only [t110328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149519_ok]
  decide +kernel
def t110327 : CertTree := (.conflictDup 0 3 7 9)
theorem t110327_ok : checkTreeNode 11 72 10 [3,5,7,0,1,0,4,6,9,2] [] [] t110327 = true := by
  decide +kernel
def t110326 : CertTree := (.conflictDup 4 6 6 8)
theorem t110326_ok : checkTreeNode 11 72 10 [3,5,7,0,1,9,4,6,0,2] [] [] t110326 = true := by
  decide +kernel
def t110325 : CertTree := (.conflictDup 3 5 6 8)
theorem t110325_ok : checkTreeNode 11 72 10 [3,5,7,9,1,0,4,6,0,2] [] [] t110325 = true := by
  decide +kernel
def t110324 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t110324_ok : checkTreeNode 11 72 10 [3,5,7,0,1,0,4,6,0,2] [9] [] t110324 = true := by
  decide +kernel
def t110323 : CertTree := (.branch false t149515 [(2,t149516),(5,t149517),(7,t149518)])
theorem t110323_ok : checkTreeNode 11 72 10 [3,5,0,6,1,0,4,0,9,2] [] [] t110323 = true := by
  dsimp only [t110323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149515_ok,t149516_ok,t149517_ok,t149518_ok]
  decide +kernel
def t110322 : CertTree := (.branch false t149511 [(2,t149512),(5,t149513),(8,t149514)])
theorem t110322_ok : checkTreeNode 11 72 10 [3,5,0,6,1,0,4,9,0,2] [] [] t110322 = true := by
  dsimp only [t110322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149511_ok,t149512_ok,t149513_ok,t149514_ok]
  decide +kernel
def t110321 : CertTree := (.dual 16 [(1,p 0x555290714830a41442083c618830c2),(3,p 0x54842018c6)] [])
theorem t110321_ok : checkTreeNode 11 72 10 [3,5,0,6,1,9,4,0,0,2] [] [] t110321 = true := by
  decide +kernel
def t110320 : CertTree := (.dual 10001 [(270,p 0x1554a41c88e62873103186),(1081,p 0xaaa520e4473143188),(271,p 0xaa2420e3c73143188)] [])
theorem t110320_ok : checkTreeNode 11 72 10 [3,5,9,6,1,0,4,0,0,2] [] [] t110320 = true := by
  decide +kernel
def t110319 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t110319_ok : checkTreeNode 11 72 10 [3,5,0,6,1,0,4,0,0,2] [9] [] t110319 = true := by
  decide +kernel
def t110318 : CertTree := (.branch false t149507 [(3,t149508),(5,t149509),(7,t149510)])
theorem t110318_ok : checkTreeNode 11 72 10 [3,5,6,0,1,0,4,0,7,2] [] [] t110318 = true := by
  dsimp only [t110318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149507_ok,t149508_ok,t149509_ok,t149510_ok]
  decide +kernel
def t70675 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70675_ok : checkTreeNode 11 72 9 [3,0,6,0,1,0,4,8,5,2] [] [] t70675 = true := by
  decide +kernel
def t70674 : CertTree := (.advance 4 6 t110352)
theorem t70674_ok : checkTreeNode 11 72 9 [3,0,6,0,1,8,4,0,5,2] [] [] t70674 = true := by
  dsimp only [t70674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110352_ok]
  decide +kernel
def t70673 : CertTree := (.advance 3 5 t110351)
theorem t70673_ok : checkTreeNode 11 72 9 [3,0,6,8,1,0,4,0,5,2] [] [] t70673 = true := by
  dsimp only [t70673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110351_ok]
  decide +kernel
def t70672 : CertTree := (.branch false t110347 [(3,t110348),(5,t110349),(7,t110350)])
theorem t70672_ok : checkTreeNode 11 72 9 [3,8,6,0,1,0,4,0,5,2] [] [] t70672 = true := by
  dsimp only [t70672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110347_ok,t110348_ok,t110349_ok,t110350_ok]
  decide +kernel
def t70671 : CertTree := (.dual 10000 [(769,p 0x54a41ca90628f1883162882),(385,p 0x54a41c78e628b14830e1882)] [])
theorem t70671_ok : checkTreeNode 11 72 9 [3,0,6,0,1,0,4,0,5,2] [8] [] t70671 = true := by
  decide +kernel
def t70670 : CertTree := (.advance 0 2 t110346)
theorem t70670_ok : checkTreeNode 11 72 9 [3,6,0,0,1,0,4,8,5,2] [] [] t70670 = true := by
  dsimp only [t70670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110346_ok]
  decide +kernel
def t70669 : CertTree := (.conflictDup 0 2 4 6)
theorem t70669_ok : checkTreeNode 11 72 9 [3,6,0,0,1,8,4,0,5,2] [] [] t70669 = true := by
  decide +kernel
def t70668 : CertTree := (.conflictDup 0 2 3 5)
theorem t70668_ok : checkTreeNode 11 72 9 [3,6,0,8,1,0,4,0,5,2] [] [] t70668 = true := by
  decide +kernel
def t70667 : CertTree := (.advance 0 2 t110345)
theorem t70667_ok : checkTreeNode 11 72 9 [3,6,8,0,1,0,4,0,5,2] [] [] t70667 = true := by
  dsimp only [t70667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110345_ok]
  decide +kernel
def t70666 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x54841c78e628b1c318818c2)] [])
theorem t70666_ok : checkTreeNode 11 72 9 [3,6,0,0,1,0,4,0,5,2] [8] [] t70666 = true := by
  decide +kernel
def t70665 : CertTree := (.advance 6 8 t110344)
theorem t70665_ok : checkTreeNode 11 72 9 [3,0,0,6,1,0,4,5,8,2] [] [] t70665 = true := by
  dsimp only [t70665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110344_ok]
  decide +kernel
def t70664 : CertTree := (.conflictDup 4 6 6 8)
theorem t70664_ok : checkTreeNode 11 72 9 [3,0,0,6,1,8,4,5,0,2] [] [] t70664 = true := by
  decide +kernel
def t70663 : CertTree := (.dual 8 [(1,p 0x2a5250292722418a1cc4162882),(2,p 0x4a52)] [])
theorem t70663_ok : checkTreeNode 11 72 9 [3,0,8,6,1,0,4,5,0,2] [] [] t70663 = true := by
  decide +kernel
def t70662 : CertTree := (.advance 6 8 t110343)
theorem t70662_ok : checkTreeNode 11 72 9 [3,8,0,6,1,0,4,5,0,2] [] [] t70662 = true := by
  dsimp only [t70662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110343_ok]
  decide +kernel
def t70661 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t70661_ok : checkTreeNode 11 72 9 [3,0,0,6,1,0,4,5,0,2] [8] [] t70661 = true := by
  decide +kernel
def t70660 : CertTree := (.conflictDup 0 2 8 10)
theorem t70660_ok : checkTreeNode 11 72 9 [3,7,6,0,1,0,4,5,8,2] [] [] t70660 = true := by
  decide +kernel
def t70659 : CertTree := (.conflictDup 4 6 6 8)
theorem t70659_ok : checkTreeNode 11 72 9 [3,7,6,0,1,8,4,5,0,2] [] [] t70659 = true := by
  decide +kernel
def t70658 : CertTree := (.conflictDup 3 5 6 8)
theorem t70658_ok : checkTreeNode 11 72 9 [3,7,6,8,1,0,4,5,0,2] [] [] t70658 = true := by
  decide +kernel
def t70657 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t70657_ok : checkTreeNode 11 72 9 [3,7,6,0,1,0,4,5,0,2] [8] [] t70657 = true := by
  decide +kernel
def t70656 : CertTree := (.advance 8 10 t110342)
theorem t70656_ok : checkTreeNode 11 72 9 [3,0,0,5,1,0,4,8,7,2] [] [] t70656 = true := by
  dsimp only [t70656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110342_ok]
  decide +kernel
def t70655 : CertTree := (.conflictDup 4 6 8 10)
theorem t70655_ok : checkTreeNode 11 72 9 [3,0,0,5,1,8,4,0,7,2] [] [] t70655 = true := by
  decide +kernel
def t70654 : CertTree := (.dual 10000 [(833,p 0x2a520e448314398818c3162882),(417,p 0x1529071e398a1cc4162882)] [])
theorem t70654_ok : checkTreeNode 11 72 9 [3,0,8,5,1,0,4,0,7,2] [] [] t70654 = true := by
  decide +kernel
def t70653 : CertTree := (.advance 8 10 t110341)
theorem t70653_ok : checkTreeNode 11 72 9 [3,8,0,5,1,0,4,0,7,2] [] [] t70653 = true := by
  dsimp only [t70653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110341_ok]
  decide +kernel
def t70652 : CertTree := (.dual 10008 [(152,p 0x54a41ca94628a31079a2882),(909,p 0x54a41c88e62873106962082),(1363,p 0x84201084)] [])
theorem t70652_ok : checkTreeNode 11 72 9 [3,0,0,5,1,0,4,0,7,2] [8] [] t70652 = true := by
  decide +kernel
def t70651 : CertTree := (.branch false t110337 [(1,t110338),(2,t110339),(5,t110340)])
theorem t70651_ok : checkTreeNode 11 72 9 [3,0,0,5,1,0,4,7,8,2] [] [] t70651 = true := by
  dsimp only [t70651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110337_ok,t110338_ok,t110339_ok,t110340_ok]
  decide +kernel
def t70650 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t70650_ok : checkTreeNode 11 72 9 [3,0,0,5,1,8,4,7,0,2] [] [] t70650 = true := by
  decide +kernel
def t70649 : CertTree := (.dual 10000 [(1111,p 0x54a4a0524e448314398818c3162882),(556,p 0x29290a1082)] [])
theorem t70649_ok : checkTreeNode 11 72 9 [3,0,8,5,1,0,4,7,0,2] [] [] t70649 = true := by
  decide +kernel
def t70648 : CertTree := (.conflictDup 0 2 6 8)
theorem t70648_ok : checkTreeNode 11 72 9 [3,8,0,5,1,0,4,7,0,2] [] [] t70648 = true := by
  decide +kernel
def t70647 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t70647_ok : checkTreeNode 11 72 9 [3,0,0,5,1,0,4,7,0,2] [8] [] t70647 = true := by
  decide +kernel
def t70646 : CertTree := (.conflictDup 0 2 8 10)
theorem t70646_ok : checkTreeNode 11 72 9 [3,7,0,5,1,0,4,0,8,2] [] [] t70646 = true := by
  decide +kernel
def t70645 : CertTree := (.branch false t110333 [(2,t110334),(5,t110335),(8,t110336)])
theorem t70645_ok : checkTreeNode 11 72 9 [3,7,0,5,1,0,4,8,0,2] [] [] t70645 = true := by
  dsimp only [t70645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110333_ok,t110334_ok,t110335_ok,t110336_ok]
  decide +kernel
def t70644 : CertTree := (.dual 10004 [(667,p 0x5552907108308414420834618830c2),(2000,p 0x54842018c6),(2000,p 0x264210)] [])
theorem t70644_ok : checkTreeNode 11 72 9 [3,7,0,5,1,8,4,0,0,2] [] [] t70644 = true := by
  decide +kernel
def t70643 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c73143988),(666,p 0xaaa520e4473143988),(1334,p 0x4a52)] [])
theorem t70643_ok : checkTreeNode 11 72 9 [3,7,8,5,1,0,4,0,0,2] [] [] t70643 = true := by
  decide +kernel
def t70642 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t70642_ok : checkTreeNode 11 72 9 [3,7,0,5,1,0,4,0,0,2] [8] [] t70642 = true := by
  decide +kernel
def t70641 : CertTree := (.branch false t110329 [(3,t110330),(5,t110331),(7,t110332)])
theorem t70641_ok : checkTreeNode 11 72 9 [3,7,5,0,1,0,4,0,6,2] [] [] t70641 = true := by
  dsimp only [t70641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110329_ok,t110330_ok,t110331_ok,t110332_ok]
  decide +kernel
def t70640 : CertTree := (.advance 8 10 t110328)
theorem t70640_ok : checkTreeNode 11 72 9 [3,5,0,0,1,0,4,6,7,2] [] [] t70640 = true := by
  dsimp only [t70640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110328_ok]
  decide +kernel
def t70639 : CertTree := (.branch false t110324 [(3,t110325),(5,t110326),(8,t110327)])
theorem t70639_ok : checkTreeNode 11 72 9 [3,5,7,0,1,0,4,6,0,2] [] [] t70639 = true := by
  dsimp only [t70639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110324_ok,t110325_ok,t110326_ok,t110327_ok]
  decide +kernel
def t70638 : CertTree := (.branch false t110319 [(2,t110320),(5,t110321),(7,t110322),(8,t110323)])
theorem t70638_ok : checkTreeNode 11 72 9 [3,5,0,6,1,0,4,0,0,2] [] [] t70638 = true := by
  dsimp only [t70638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110319_ok,t110320_ok,t110321_ok,t110322_ok,t110323_ok]
  decide +kernel
def t70637 : CertTree := (.advance 8 10 t110318)
theorem t70637_ok : checkTreeNode 11 72 9 [3,5,6,0,1,0,4,0,7,2] [] [] t70637 = true := by
  dsimp only [t70637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110318_ok]
  decide +kernel
def t38746 : CertTree := (.branch false t70671 [(1,t70672),(3,t70673),(5,t70674),(7,t70675)])
theorem t38746_ok : checkTreeNode 11 72 8 [3,0,6,0,1,0,4,0,5,2] [] [] t38746 = true := by
  dsimp only [t38746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70671_ok,t70672_ok,t70673_ok,t70674_ok,t70675_ok]
  decide +kernel
def t38745 : CertTree := (.branch false t70666 [(2,t70667),(3,t70668),(5,t70669),(7,t70670)])
theorem t38745_ok : checkTreeNode 11 72 8 [3,6,0,0,1,0,4,0,5,2] [] [] t38745 = true := by
  dsimp only [t38745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70666_ok,t70667_ok,t70668_ok,t70669_ok,t70670_ok]
  decide +kernel
def t38744 : CertTree := (.branch false t70661 [(1,t70662),(2,t70663),(5,t70664),(8,t70665)])
theorem t38744_ok : checkTreeNode 11 72 8 [3,0,0,6,1,0,4,5,0,2] [] [] t38744 = true := by
  dsimp only [t38744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70661_ok,t70662_ok,t70663_ok,t70664_ok,t70665_ok]
  decide +kernel
def t38743 : CertTree := (.conflictDup 6 8 8 10)
theorem t38743_ok : checkTreeNode 11 72 8 [3,0,6,0,1,0,4,5,7,2] [] [] t38743 = true := by
  decide +kernel
def t38742 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t38742_ok : checkTreeNode 11 72 8 [3,0,6,0,1,7,4,5,0,2] [] [] t38742 = true := by
  decide +kernel
def t38741 : CertTree := (.dual 10001 [(1111,p 0x54a4a0524e448314398818c3162882),(556,p 0x1529280a1082),(1111,p 0x4a52)] [])
theorem t38741_ok : checkTreeNode 11 72 8 [3,0,6,7,1,0,4,5,0,2] [] [] t38741 = true := by
  decide +kernel
def t38740 : CertTree := (.branch false t70657 [(3,t70658),(5,t70659),(8,t70660)])
theorem t38740_ok : checkTreeNode 11 72 8 [3,7,6,0,1,0,4,5,0,2] [] [] t38740 = true := by
  dsimp only [t38740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70657_ok,t70658_ok,t70659_ok,t70660_ok]
  decide +kernel
def t38739 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t38739_ok : checkTreeNode 11 72 8 [3,0,6,0,1,0,4,5,0,2] [7] [] t38739 = true := by
  decide +kernel
def t38738 : CertTree := (.branch false t70652 [(1,t70653),(2,t70654),(5,t70655),(7,t70656)])
theorem t38738_ok : checkTreeNode 11 72 8 [3,0,0,5,1,0,4,0,7,2] [] [] t38738 = true := by
  dsimp only [t38738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70652_ok,t70653_ok,t70654_ok,t70655_ok,t70656_ok]
  decide +kernel
def t38737 : CertTree := (.branch false t70647 [(1,t70648),(2,t70649),(5,t70650),(8,t70651)])
theorem t38737_ok : checkTreeNode 11 72 8 [3,0,0,5,1,0,4,7,0,2] [] [] t38737 = true := by
  dsimp only [t38737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70647_ok,t70648_ok,t70649_ok,t70650_ok,t70651_ok]
  decide +kernel
def t38736 : CertTree := (.dual 10 [(1,p 0x55529071483084146962882),(1,p 0x29290a1082)] [])
theorem t38736_ok : checkTreeNode 11 72 8 [3,0,0,5,1,7,4,0,0,2] [] [] t38736 = true := by
  decide +kernel
def t38735 : CertTree := (.dual 10002 [(313,p 0xaaa520e44831441881cc3162882),(937,p 0xaaa520e3c7314398818c3162882),(1562,p 0x264210)] [])
theorem t38735_ok : checkTreeNode 11 72 8 [3,0,7,5,1,0,4,0,0,2] [] [] t38735 = true := by
  decide +kernel
def t38734 : CertTree := (.branch false t70642 [(2,t70643),(5,t70644),(7,t70645),(8,t70646)])
theorem t38734_ok : checkTreeNode 11 72 8 [3,7,0,5,1,0,4,0,0,2] [] [] t38734 = true := by
  dsimp only [t38734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70642_ok,t70643_ok,t70644_ok,t70645_ok,t70646_ok]
  decide +kernel
def t38733 : CertTree := (.dual 8 [(1,p 0x1554a41c88e62863105922082),(1,p 0x2a421034631438a1082)] [])
theorem t38733_ok : checkTreeNode 11 72 8 [3,0,0,5,1,0,4,0,0,2] [7] [] t38733 = true := by
  decide +kernel
def t38732 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t38732_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,4,7,6,2] [] [] t38732 = true := by
  decide +kernel
def t38731 : CertTree := (.conflictDup 4 6 8 10)
theorem t38731_ok : checkTreeNode 11 72 8 [3,0,5,0,1,7,4,0,6,2] [] [] t38731 = true := by
  decide +kernel
def t38730 : CertTree := (.conflictDup 3 5 8 10)
theorem t38730_ok : checkTreeNode 11 72 8 [3,0,5,7,1,0,4,0,6,2] [] [] t38730 = true := by
  decide +kernel
def t38729 : CertTree := (.advance 8 10 t70641)
theorem t38729_ok : checkTreeNode 11 72 8 [3,7,5,0,1,0,4,0,6,2] [] [] t38729 = true := by
  dsimp only [t38729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70641_ok]
  decide +kernel
def t38728 : CertTree := (.dual 20 [(1,p 0x54a41ca90628f1883162882),(1,p 0x54a41c88e628d1483122082),(1,p 0x29081e318a14840e1882)] [])
theorem t38728_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,4,0,6,2] [7] [] t38728 = true := by
  decide +kernel
def t38727 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t38727_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,4,6,7,2] [] [] t38727 = true := by
  decide +kernel
def t38726 : CertTree := (.dual 40 [(2,p 0x54a4a0524e292614929120831a2882),(5,p 0x2a525014840e1882)] [])
theorem t38726_ok : checkTreeNode 11 72 8 [3,0,5,0,1,7,4,6,0,2] [] [] t38726 = true := by
  decide +kernel
def t38725 : CertTree := (.dual 10001 [(1111,p 0x54a4a0524e448314398818c3162882),(556,p 0x1529280a1082),(1111,p 0x4a52)] [])
theorem t38725_ok : checkTreeNode 11 72 8 [3,0,5,7,1,0,4,6,0,2] [] [] t38725 = true := by
  decide +kernel
def t38724 : CertTree := (.conflictDup 0 2 6 8)
theorem t38724_ok : checkTreeNode 11 72 8 [3,7,5,0,1,0,4,6,0,2] [] [] t38724 = true := by
  decide +kernel
def t38723 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t38723_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,4,6,0,2] [7] [] t38723 = true := by
  decide +kernel
def t38722 : CertTree := (.conflictDup 0 2 8 10)
theorem t38722_ok : checkTreeNode 11 72 8 [3,6,5,0,1,0,4,0,7,2] [] [] t38722 = true := by
  decide +kernel
def t38721 : CertTree := (.conflictDup 1 3 6 8)
theorem t38721_ok : checkTreeNode 11 72 8 [3,6,5,0,1,0,4,7,0,2] [] [] t38721 = true := by
  decide +kernel
def t38720 : CertTree := (.conflictDup 1 3 5 7)
theorem t38720_ok : checkTreeNode 11 72 8 [3,6,5,0,1,7,4,0,0,2] [] [] t38720 = true := by
  decide +kernel
def t38719 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t38719_ok : checkTreeNode 11 72 8 [3,6,5,7,1,0,4,0,0,2] [] [] t38719 = true := by
  decide +kernel
def t38718 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38718_ok : checkTreeNode 11 72 8 [3,6,5,0,1,0,4,0,0,2] [7] [] t38718 = true := by
  decide +kernel
def t38717 : CertTree := (.advance 0 2 t70640)
theorem t38717_ok : checkTreeNode 11 72 8 [3,5,0,0,1,0,4,6,7,2] [] [] t38717 = true := by
  dsimp only [t38717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70640_ok]
  decide +kernel
def t38716 : CertTree := (.conflictDup 0 2 4 6)
theorem t38716_ok : checkTreeNode 11 72 8 [3,5,0,0,1,7,4,6,0,2] [] [] t38716 = true := by
  decide +kernel
def t38715 : CertTree := (.conflictDup 0 2 3 5)
theorem t38715_ok : checkTreeNode 11 72 8 [3,5,0,7,1,0,4,6,0,2] [] [] t38715 = true := by
  decide +kernel
def t38714 : CertTree := (.advance 0 2 t70639)
theorem t38714_ok : checkTreeNode 11 72 8 [3,5,7,0,1,0,4,6,0,2] [] [] t38714 = true := by
  dsimp only [t38714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70639_ok]
  decide +kernel
def t38713 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t38713_ok : checkTreeNode 11 72 8 [3,5,0,0,1,0,4,6,0,2] [7] [] t38713 = true := by
  decide +kernel
def t38712 : CertTree := (.advance 0 2 t70638)
theorem t38712_ok : checkTreeNode 11 72 8 [3,5,0,6,1,0,4,0,0,2] [] [] t38712 = true := by
  dsimp only [t38712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70638_ok]
  decide +kernel
def t38711 : CertTree := (.advance 0 2 t70637)
theorem t38711_ok : checkTreeNode 11 72 8 [3,5,6,0,1,0,4,0,7,2] [] [] t38711 = true := by
  dsimp only [t38711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70637_ok]
  decide +kernel
def t38710 : CertTree := (.conflictDup 1 3 6 8)
theorem t38710_ok : checkTreeNode 11 72 8 [3,5,6,0,1,0,4,7,0,2] [] [] t38710 = true := by
  decide +kernel
def t38709 : CertTree := (.conflictDup 1 3 5 7)
theorem t38709_ok : checkTreeNode 11 72 8 [3,5,6,0,1,7,4,0,0,2] [] [] t38709 = true := by
  decide +kernel
def t38708 : CertTree := (.conflictDup 0 2 3 5)
theorem t38708_ok : checkTreeNode 11 72 8 [3,5,6,7,1,0,4,0,0,2] [] [] t38708 = true := by
  decide +kernel
def t38707 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t38707_ok : checkTreeNode 11 72 8 [3,5,6,0,1,0,4,0,0,2] [7] [] t38707 = true := by
  decide +kernel
def t18592 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t18592_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,4,6,5,2] [] [] t18592 = true := by
  decide +kernel
def t18591 : CertTree := (.conflictDup 4 6 8 10)
theorem t18591_ok : checkTreeNode 11 72 7 [3,0,0,0,1,6,4,0,5,2] [] [] t18591 = true := by
  decide +kernel
def t18590 : CertTree := (.conflictDup 3 5 8 10)
theorem t18590_ok : checkTreeNode 11 72 7 [3,0,0,6,1,0,4,0,5,2] [] [] t18590 = true := by
  decide +kernel
def t18589 : CertTree := (.advance 8 10 t38746)
theorem t18589_ok : checkTreeNode 11 72 7 [3,0,6,0,1,0,4,0,5,2] [] [] t18589 = true := by
  dsimp only [t18589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38746_ok]
  decide +kernel
def t18588 : CertTree := (.advance 8 10 t38745)
theorem t18588_ok : checkTreeNode 11 72 7 [3,6,0,0,1,0,4,0,5,2] [] [] t18588 = true := by
  dsimp only [t18588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38745_ok]
  decide +kernel
def t18587 : CertTree := (.dual 20 [(1,p 0xa94839520c51e6962882),(1,p 0xa9483911cc51a5922082),(1,p 0x14840f18c51638e1882)] [])
theorem t18587_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,4,0,5,2] [6] [] t18587 = true := by
  decide +kernel
def t18586 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t18586_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,4,5,6,2] [] [] t18586 = true := by
  decide +kernel
def t18585 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t18585_ok : checkTreeNode 11 72 7 [3,0,0,0,1,6,4,5,0,2] [] [] t18585 = true := by
  decide +kernel
def t18584 : CertTree := (.advance 3 5 t38744)
theorem t18584_ok : checkTreeNode 11 72 7 [3,0,0,6,1,0,4,5,0,2] [] [] t18584 = true := by
  dsimp only [t18584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38744_ok]
  decide +kernel
def t18583 : CertTree := (.branch false t38739 [(1,t38740),(3,t38741),(5,t38742),(8,t38743)])
theorem t18583_ok : checkTreeNode 11 72 7 [3,0,6,0,1,0,4,5,0,2] [] [] t18583 = true := by
  dsimp only [t18583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38739_ok,t38740_ok,t38741_ok,t38742_ok,t38743_ok]
  decide +kernel
def t18582 : CertTree := (.conflictDup 0 2 6 8)
theorem t18582_ok : checkTreeNode 11 72 7 [3,6,0,0,1,0,4,5,0,2] [] [] t18582 = true := by
  decide +kernel
def t18581 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t18581_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,4,5,0,2] [6] [] t18581 = true := by
  decide +kernel
def t18580 : CertTree := (.branch false t38733 [(1,t38734),(2,t38735),(5,t38736),(7,t38737),(8,t38738)])
theorem t18580_ok : checkTreeNode 11 72 7 [3,0,0,5,1,0,4,0,0,2] [] [] t18580 = true := by
  dsimp only [t18580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38733_ok,t38734_ok,t38735_ok,t38736_ok,t38737_ok,t38738_ok]
  decide +kernel
def t18579 : CertTree := (.branch false t38728 [(1,t38729),(3,t38730),(5,t38731),(7,t38732)])
theorem t18579_ok : checkTreeNode 11 72 7 [3,0,5,0,1,0,4,0,6,2] [] [] t18579 = true := by
  dsimp only [t18579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38728_ok,t38729_ok,t38730_ok,t38731_ok,t38732_ok]
  decide +kernel
def t18578 : CertTree := (.branch false t38723 [(1,t38724),(3,t38725),(5,t38726),(8,t38727)])
theorem t18578_ok : checkTreeNode 11 72 7 [3,0,5,0,1,0,4,6,0,2] [] [] t18578 = true := by
  dsimp only [t18578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38723_ok,t38724_ok,t38725_ok,t38726_ok,t38727_ok]
  decide +kernel
def t18577 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1082),(385,p 0x29290a1082)] [])
theorem t18577_ok : checkTreeNode 11 72 7 [3,0,5,0,1,6,4,0,0,2] [] [] t18577 = true := by
  decide +kernel
def t18576 : CertTree := (.dual 16 [(1,p 0xaaa520e448314398818c3162882),(1,p 0xaaa520e3c7314398818c3162882),(1,p 0xaa2420e)] [])
theorem t18576_ok : checkTreeNode 11 72 7 [3,0,5,6,1,0,4,0,0,2] [] [] t18576 = true := by
  decide +kernel
def t18575 : CertTree := (.branch false t38718 [(3,t38719),(5,t38720),(7,t38721),(8,t38722)])
theorem t18575_ok : checkTreeNode 11 72 7 [3,6,5,0,1,0,4,0,0,2] [] [] t18575 = true := by
  dsimp only [t18575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38718_ok,t38719_ok,t38720_ok,t38721_ok,t38722_ok]
  decide +kernel
def t18574 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t18574_ok : checkTreeNode 11 72 7 [3,0,5,0,1,0,4,0,0,2] [6] [] t18574 = true := by
  decide +kernel
def t18573 : CertTree := (.conflictDup 0 2 8 10)
theorem t18573_ok : checkTreeNode 11 72 7 [3,5,0,0,1,0,4,0,6,2] [] [] t18573 = true := by
  decide +kernel
def t18572 : CertTree := (.branch false t38713 [(2,t38714),(3,t38715),(5,t38716),(8,t38717)])
theorem t18572_ok : checkTreeNode 11 72 7 [3,5,0,0,1,0,4,6,0,2] [] [] t18572 = true := by
  dsimp only [t18572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38713_ok,t38714_ok,t38715_ok,t38716_ok,t38717_ok]
  decide +kernel
def t18571 : CertTree := (.dual 2 [(1,p 0x1544841c58e18c4)] [])
theorem t18571_ok : checkTreeNode 11 72 7 [3,5,0,0,1,6,4,0,0,2] [] [] t18571 = true := by
  decide +kernel
def t18570 : CertTree := (.advance 3 5 t38712)
theorem t18570_ok : checkTreeNode 11 72 7 [3,5,0,6,1,0,4,0,0,2] [] [] t18570 = true := by
  dsimp only [t18570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38712_ok]
  decide +kernel
def t18569 : CertTree := (.branch false t38707 [(3,t38708),(5,t38709),(7,t38710),(8,t38711)])
theorem t18569_ok : checkTreeNode 11 72 7 [3,5,6,0,1,0,4,0,0,2] [] [] t18569 = true := by
  dsimp only [t18569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38707_ok,t38708_ok,t38709_ok,t38710_ok,t38711_ok]
  decide +kernel
def t18568 : CertTree := (.dual 20 [(1,p 0x1554a41ca90628f34518828c2),(1,p 0x1554a41c88e628d2c418820c2),(1,p 0x54a42078c628b1c318818c2)] [])
theorem t18568_ok : checkTreeNode 11 72 7 [3,5,0,0,1,0,4,0,0,2] [6] [] t18568 = true := by
  decide +kernel
def t6763 : CertTree := (.branch false t18587 [(1,t18588),(2,t18589),(3,t18590),(5,t18591),(7,t18592)])
theorem t6763_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,4,0,5,2] [] [] t6763 = true := by
  dsimp only [t6763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18587_ok,t18588_ok,t18589_ok,t18590_ok,t18591_ok,t18592_ok]
  decide +kernel
def t6762 : CertTree := (.branch false t18581 [(1,t18582),(2,t18583),(3,t18584),(5,t18585),(8,t18586)])
theorem t6762_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,4,5,0,2] [] [] t6762 = true := by
  dsimp only [t6762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18581_ok,t18582_ok,t18583_ok,t18584_ok,t18585_ok,t18586_ok]
  decide +kernel
def t6761 : CertTree := (.dual 10004 [(702,p 0x1554a41c520c29052279a2882),(44,p 0x1554a41c520c29051e38e1882),(87,p 0x551210710830841438e1882),(1185,p 0xa4a438a1082)] [])
theorem t6761_ok : checkTreeNode 11 72 6 [3,0,0,0,1,5,4,0,0,2] [] [] t6761 = true := by
  decide +kernel
def t6760 : CertTree := (.advance 3 5 t18580)
theorem t6760_ok : checkTreeNode 11 72 6 [3,0,0,5,1,0,4,0,0,2] [] [] t6760 = true := by
  dsimp only [t6760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18580_ok]
  decide +kernel
def t6759 : CertTree := (.branch false t18574 [(1,t18575),(3,t18576),(5,t18577),(7,t18578),(8,t18579)])
theorem t6759_ok : checkTreeNode 11 72 6 [3,0,5,0,1,0,4,0,0,2] [] [] t6759 = true := by
  dsimp only [t6759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18574_ok,t18575_ok,t18576_ok,t18577_ok,t18578_ok,t18579_ok]
  decide +kernel
def t6758 : CertTree := (.branch false t18568 [(2,t18569),(3,t18570),(5,t18571),(7,t18572),(8,t18573)])
theorem t6758_ok : checkTreeNode 11 72 6 [3,5,0,0,1,0,4,0,0,2] [] [] t6758 = true := by
  dsimp only [t6758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18568_ok,t18569_ok,t18570_ok,t18571_ok,t18572_ok,t18573_ok]
  decide +kernel
def t6757 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e6962882),(2,p 0x2aa9483911cc51a5922082),(2,p 0xa94840f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t6757_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,4,0,0,2] [5] [] t6757 = true := by
  decide +kernel
def t1933 : CertTree := (.dual 30 [(1,p 0x55555520c51e68a310b),(2,p 0x5555511cc51a5883109),(2,p 0x5553cf18c5163863107),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t1933_ok : checkTreeNode 11 72 5 [0,3,0,0,1,0,0,0,0,2] [4] [] t1933 = true := by
  decide +kernel
def t1930 : CertTree := (.branch false t6757 [(1,t6758),(2,t6759),(3,t6760),(5,t6761),(7,t6762),(8,t6763)])
theorem t1930_ok : checkTreeNode 11 72 5 [3,0,0,0,1,0,4,0,0,2] [] [] t1930 = true := by
  dsimp only [t1930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6757_ok,t6758_ok,t6759_ok,t6760_ok,t6761_ok,t6762_ok,t6763_ok]
  decide +kernel
end Pure11L72
