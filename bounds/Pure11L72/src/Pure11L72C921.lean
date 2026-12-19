import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230321 : CertTree := (.conflictDup 2 4 7 9)
theorem t230321_ok : checkTreeNode 11 72 18 [8,4,7,13,1,9,6,17,3,2] [] [] t230321 = true := by
  decide +kernel
def t230320 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230320_ok : checkTreeNode 11 72 18 [8,4,7,13,1,9,6,0,3,2] [17] [] t230320 = true := by
  decide +kernel
def t230319 : CertTree := (.conflictDup 2 5 7 10)
theorem t230319_ok : checkTreeNode 11 72 18 [7,4,8,13,1,9,6,17,3,2] [] [] t230319 = true := by
  decide +kernel
def t230318 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230318_ok : checkTreeNode 11 72 18 [7,4,8,13,1,9,6,0,3,2] [17] [] t230318 = true := by
  decide +kernel
def t229825 : CertTree := (.branch false t230320 [(7,t230321)])
theorem t229825_ok : checkTreeNode 11 72 17 [8,4,7,13,1,9,6,0,3,2] [] [] t229825 = true := by
  dsimp only [t229825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230320_ok,t230321_ok]
  decide +kernel
def t229824 : CertTree := (.branch false t230318 [(7,t230319)])
theorem t229824_ok : checkTreeNode 11 72 17 [7,4,8,13,1,9,6,0,3,2] [] [] t229824 = true := by
  dsimp only [t229824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230318_ok,t230319_ok]
  decide +kernel
def t228452 : CertTree := (.advance 4 7 t229825)
theorem t228452_ok : checkTreeNode 11 72 16 [8,4,7,13,1,9,6,0,3,2] [] [] t228452 = true := by
  dsimp only [t228452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229825_ok]
  decide +kernel
def t228451 : CertTree := (.advance 4 7 t229824)
theorem t228451_ok : checkTreeNode 11 72 16 [7,4,8,13,1,9,6,0,3,2] [] [] t228451 = true := by
  dsimp only [t228451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229824_ok]
  decide +kernel
def t225799 : CertTree := (.advance 5 7 t228452)
theorem t225799_ok : checkTreeNode 11 72 15 [8,4,7,13,1,9,6,0,3,2] [] [] t225799 = true := by
  dsimp only [t225799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228452_ok]
  decide +kernel
def t225798 : CertTree := (.advance 5 7 t228451)
theorem t225798_ok : checkTreeNode 11 72 15 [7,4,8,13,1,9,6,0,3,2] [] [] t225798 = true := by
  dsimp only [t225798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228451_ok]
  decide +kernel
def t225797 : CertTree := (.conflictDup 1 3 7 10)
theorem t225797_ok : checkTreeNode 11 72 15 [8,4,14,6,1,10,9,13,3,2] [] [] t225797 = true := by
  decide +kernel
def t225796 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225796_ok : checkTreeNode 11 72 15 [8,4,0,6,1,10,9,13,3,2] [14] [] t225796 = true := by
  decide +kernel
def t220288 : CertTree := (.conflictDup 4 7 7 9)
theorem t220288_ok : checkTreeNode 11 72 14 [8,4,7,0,1,9,6,13,3,2] [] [] t220288 = true := by
  decide +kernel
def t220287 : CertTree := (.advance 3 5 t225799)
theorem t220287_ok : checkTreeNode 11 72 14 [8,4,7,13,1,9,6,0,3,2] [] [] t220287 = true := by
  dsimp only [t220287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225799_ok]
  decide +kernel
def t220286 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t220286_ok : checkTreeNode 11 72 14 [8,4,7,0,1,9,6,0,3,2] [13] [] t220286 = true := by
  decide +kernel
def t220285 : CertTree := (.conflictDup 4 7 7 9)
theorem t220285_ok : checkTreeNode 11 72 14 [7,4,8,0,1,9,6,13,3,2] [] [] t220285 = true := by
  decide +kernel
def t220284 : CertTree := (.advance 3 5 t225798)
theorem t220284_ok : checkTreeNode 11 72 14 [7,4,8,13,1,9,6,0,3,2] [] [] t220284 = true := by
  dsimp only [t220284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225798_ok]
  decide +kernel
def t220283 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t220283_ok : checkTreeNode 11 72 14 [7,4,8,0,1,9,6,0,3,2] [13] [] t220283 = true := by
  decide +kernel
def t220282 : CertTree := (.branch false t225796 [(2,t225797)])
theorem t220282_ok : checkTreeNode 11 72 14 [8,4,0,6,1,10,9,13,3,2] [] [] t220282 = true := by
  dsimp only [t220282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225796_ok,t225797_ok]
  decide +kernel
def t220281 : CertTree := (.conflictDup 2 4 5 7)
theorem t220281_ok : checkTreeNode 11 72 14 [8,4,13,6,1,10,9,0,3,2] [] [] t220281 = true := by
  decide +kernel
def t220280 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t220280_ok : checkTreeNode 11 72 14 [8,4,0,6,1,10,9,0,3,2] [13] [] t220280 = true := by
  decide +kernel
def t220279 : CertTree := (.conflictDup 3 6 7 9)
theorem t220279_ok : checkTreeNode 11 72 14 [8,4,0,6,1,9,11,13,3,2] [] [] t220279 = true := by
  decide +kernel
def t220278 : CertTree := (.conflictDup 2 5 5 7)
theorem t220278_ok : checkTreeNode 11 72 14 [8,4,13,6,1,9,11,0,3,2] [] [] t220278 = true := by
  decide +kernel
def t220277 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t220277_ok : checkTreeNode 11 72 14 [8,4,0,6,1,9,11,0,3,2] [13] [] t220277 = true := by
  decide +kernel
def t207578 : CertTree := (.branch false t220286 [(3,t220287),(7,t220288)])
theorem t207578_ok : checkTreeNode 11 72 13 [8,4,7,0,1,9,6,0,3,2] [] [] t207578 = true := by
  dsimp only [t207578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220286_ok,t220287_ok,t220288_ok]
  decide +kernel
def t207577 : CertTree := (.conflictDup 4 6 7 9)
theorem t207577_ok : checkTreeNode 11 72 13 [7,4,0,8,1,12,6,10,3,2] [] [] t207577 = true := by
  decide +kernel
def t207576 : CertTree := (.conflictDup 2 5 6 10)
theorem t207576_ok : checkTreeNode 11 72 13 [7,4,12,8,1,0,6,10,3,2] [] [] t207576 = true := by
  decide +kernel
def t207575 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207575_ok : checkTreeNode 11 72 13 [7,4,0,8,1,0,6,10,3,2] [12] [] t207575 = true := by
  decide +kernel
def t207574 : CertTree := (.branch false t220283 [(3,t220284),(7,t220285)])
theorem t207574_ok : checkTreeNode 11 72 13 [7,4,8,0,1,9,6,0,3,2] [] [] t207574 = true := by
  dsimp only [t207574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220283_ok,t220284_ok,t220285_ok]
  decide +kernel
def t207573 : CertTree := (.branch false t220280 [(2,t220281),(7,t220282)])
theorem t207573_ok : checkTreeNode 11 72 13 [8,4,0,6,1,10,9,0,3,2] [] [] t207573 = true := by
  dsimp only [t207573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220280_ok,t220281_ok,t220282_ok]
  decide +kernel
def t207572 : CertTree := (.branch false t220277 [(2,t220278),(7,t220279)])
theorem t207572_ok : checkTreeNode 11 72 13 [8,4,0,6,1,9,11,0,3,2] [] [] t207572 = true := by
  dsimp only [t207572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220277_ok,t220278_ok,t220279_ok]
  decide +kernel
def t192101 : CertTree := (.conflictDup 3 5 6 10)
theorem t192101_ok : checkTreeNode 11 72 13 [1,0,7,10,11,8,12,4,2,3] [] [] t192101 = true := by
  decide +kernel
def t192100 : CertTree := (.conflictDup 1 3 4 6)
theorem t192100_ok : checkTreeNode 11 72 13 [1,12,7,10,11,8,0,4,2,3] [] [] t192100 = true := by
  decide +kernel
def t192099 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t192099_ok : checkTreeNode 11 72 13 [1,0,7,10,11,8,0,4,2,3] [12] [] t192099 = true := by
  decide +kernel
def t192098 : CertTree := (.conflictDup 3 5 6 10)
theorem t192098_ok : checkTreeNode 11 72 13 [1,0,7,12,8,10,11,4,2,3] [] [] t192098 = true := by
  decide +kernel
def t192097 : CertTree := (.conflictDup 0 3 6 10)
theorem t192097_ok : checkTreeNode 11 72 13 [1,12,7,0,8,10,11,4,2,3] [] [] t192097 = true := by
  decide +kernel
def t192096 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t192096_ok : checkTreeNode 11 72 13 [1,0,7,0,8,10,11,4,2,3] [12] [] t192096 = true := by
  decide +kernel
def t192095 : CertTree := (.conflictDup 3 5 6 9)
theorem t192095_ok : checkTreeNode 11 72 13 [1,0,7,10,8,11,12,4,2,3] [] [] t192095 = true := by
  decide +kernel
def t192094 : CertTree := (.conflictDup 1 3 4 6)
theorem t192094_ok : checkTreeNode 11 72 13 [1,12,7,10,8,11,0,4,2,3] [] [] t192094 = true := by
  decide +kernel
def t192093 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t192093_ok : checkTreeNode 11 72 13 [1,0,7,10,8,11,0,4,2,3] [12] [] t192093 = true := by
  decide +kernel
def t192092 : CertTree := (.conflictDup 4 6 6 10)
theorem t192092_ok : checkTreeNode 11 72 13 [1,0,7,8,11,10,12,4,2,3] [] [] t192092 = true := by
  decide +kernel
def t192091 : CertTree := (.conflictDup 1 3 3 5)
theorem t192091_ok : checkTreeNode 11 72 13 [1,12,7,8,11,10,0,4,2,3] [] [] t192091 = true := by
  decide +kernel
def t192090 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t192090_ok : checkTreeNode 11 72 13 [1,0,7,8,11,10,0,4,2,3] [12] [] t192090 = true := by
  decide +kernel
def t192089 : CertTree := (.conflictDup 4 6 6 10)
theorem t192089_ok : checkTreeNode 11 72 13 [1,0,7,8,10,11,12,4,2,3] [] [] t192089 = true := by
  decide +kernel
def t192088 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t192088_ok : checkTreeNode 11 72 13 [1,12,7,8,10,11,0,4,2,3] [] [] t192088 = true := by
  decide +kernel
def t192087 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t192087_ok : checkTreeNode 11 72 13 [1,0,7,8,10,11,0,4,2,3] [12] [] t192087 = true := by
  decide +kernel
def t183192 : CertTree := (.advance 0 2 t207578)
theorem t183192_ok : checkTreeNode 11 72 12 [8,4,7,0,1,9,6,0,3,2] [] [] t183192 = true := by
  dsimp only [t183192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207578_ok]
  decide +kernel
def t183191 : CertTree := (.branch false t207575 [(2,t207576),(5,t207577)])
theorem t183191_ok : checkTreeNode 11 72 12 [7,4,0,8,1,0,6,10,3,2] [] [] t183191 = true := by
  dsimp only [t183191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207575_ok,t207576_ok,t207577_ok]
  decide +kernel
def t183190 : CertTree := (.advance 1 3 t207574)
theorem t183190_ok : checkTreeNode 11 72 12 [7,4,8,0,1,9,6,0,3,2] [] [] t183190 = true := by
  dsimp only [t183190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207574_ok]
  decide +kernel
def t183189 : CertTree := (.conflictDup 3 6 7 10)
theorem t183189_ok : checkTreeNode 11 72 12 [8,4,0,9,1,6,0,11,3,2] [] [] t183189 = true := by
  decide +kernel
def t183188 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t183188_ok : checkTreeNode 11 72 12 [8,4,0,9,1,6,11,0,3,2] [] [] t183188 = true := by
  decide +kernel
def t183187 : CertTree := (.dual 3 [(1,p 0x153c739839ca)] [])
theorem t183187_ok : checkTreeNode 11 72 12 [8,4,11,9,1,6,0,0,3,2] [] [] t183187 = true := by
  decide +kernel
def t183186 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t183186_ok : checkTreeNode 11 72 12 [8,4,0,9,1,6,0,0,3,2] [11] [] t183186 = true := by
  decide +kernel
def t183185 : CertTree := (.conflictDup 5 7 7 10)
theorem t183185_ok : checkTreeNode 11 72 12 [8,4,9,0,1,6,10,11,3,2] [] [] t183185 = true := by
  decide +kernel
def t183184 : CertTree := (.conflictDup 0 2 3 5)
theorem t183184_ok : checkTreeNode 11 72 12 [8,4,9,11,1,6,10,0,3,2] [] [] t183184 = true := by
  decide +kernel
def t183183 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t183183_ok : checkTreeNode 11 72 12 [8,4,9,0,1,6,10,0,3,2] [11] [] t183183 = true := by
  decide +kernel
def t183182 : CertTree := (.conflictDup 0 2 4 6)
theorem t183182_ok : checkTreeNode 11 72 12 [8,4,0,6,1,11,9,10,3,2] [] [] t183182 = true := by
  decide +kernel
def t183181 : CertTree := (.conflictDup 1 3 7 10)
theorem t183181_ok : checkTreeNode 11 72 12 [8,4,11,6,1,0,9,10,3,2] [] [] t183181 = true := by
  decide +kernel
def t183180 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183180_ok : checkTreeNode 11 72 12 [8,4,0,6,1,0,9,10,3,2] [11] [] t183180 = true := by
  decide +kernel
def t183179 : CertTree := (.advance 0 2 t207573)
theorem t183179_ok : checkTreeNode 11 72 12 [8,4,0,6,1,10,9,0,3,2] [] [] t183179 = true := by
  dsimp only [t183179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207573_ok]
  decide +kernel
def t183178 : CertTree := (.conflictDup 3 6 7 10)
theorem t183178_ok : checkTreeNode 11 72 12 [8,4,0,6,1,9,0,11,3,2] [] [] t183178 = true := by
  decide +kernel
def t183177 : CertTree := (.advance 0 2 t207572)
theorem t183177_ok : checkTreeNode 11 72 12 [8,4,0,6,1,9,11,0,3,2] [] [] t183177 = true := by
  dsimp only [t183177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207572_ok]
  decide +kernel
def t183176 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t183176_ok : checkTreeNode 11 72 12 [8,4,11,6,1,9,0,0,3,2] [] [] t183176 = true := by
  decide +kernel
def t183175 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t183175_ok : checkTreeNode 11 72 12 [8,4,0,6,1,9,0,0,3,2] [11] [] t183175 = true := by
  decide +kernel
def t162802 : CertTree := (.dual 4 [(1,p 0xb10830e1882)] [])
theorem t162802_ok : checkTreeNode 11 72 12 [1,0,7,0,10,8,11,4,2,3] [] [] t162802 = true := by
  decide +kernel
def t162801 : CertTree := (.conflictDup 2 4 4 6)
theorem t162801_ok : checkTreeNode 11 72 12 [1,0,7,11,10,8,0,4,2,3] [] [] t162801 = true := by
  decide +kernel
def t162800 : CertTree := (.conflictDup 1 3 4 6)
theorem t162800_ok : checkTreeNode 11 72 12 [1,11,7,0,10,8,0,4,2,3] [] [] t162800 = true := by
  decide +kernel
def t162799 : CertTree := (.dual 2 [(1,p 0x39ce10840a1082)] [])
theorem t162799_ok : checkTreeNode 11 72 12 [1,0,7,0,10,8,0,4,2,3] [11] [] t162799 = true := by
  decide +kernel
def t162798 : CertTree := (.conflictDup 2 4 6 9)
theorem t162798_ok : checkTreeNode 11 72 12 [1,0,7,10,0,8,11,4,2,3] [] [] t162798 = true := by
  decide +kernel
def t162797 : CertTree := (.branch false t192099 [(1,t192100),(6,t192101)])
theorem t162797_ok : checkTreeNode 11 72 12 [1,0,7,10,11,8,0,4,2,3] [] [] t162797 = true := by
  dsimp only [t162797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192099_ok,t192100_ok,t192101_ok]
  decide +kernel
def t162796 : CertTree := (.dual 2 [(1,p 0x839c294a),(1,p 0x294a)] [])
theorem t162796_ok : checkTreeNode 11 72 12 [1,11,7,10,0,8,0,4,2,3] [] [] t162796 = true := by
  decide +kernel
def t162795 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t162795_ok : checkTreeNode 11 72 12 [1,0,7,10,0,8,0,4,2,3] [11] [] t162795 = true := by
  decide +kernel
def t162794 : CertTree := (.branch false t192096 [(1,t192097),(3,t192098)])
theorem t162794_ok : checkTreeNode 11 72 12 [1,0,7,0,8,10,11,4,2,3] [] [] t162794 = true := by
  dsimp only [t162794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192096_ok,t192097_ok,t192098_ok]
  decide +kernel
def t162793 : CertTree := (.conflictDup 2 4 4 6)
theorem t162793_ok : checkTreeNode 11 72 12 [1,0,7,11,8,10,0,4,2,3] [] [] t162793 = true := by
  decide +kernel
def t162792 : CertTree := (.conflictDup 1 3 4 6)
theorem t162792_ok : checkTreeNode 11 72 12 [1,11,7,0,8,10,0,4,2,3] [] [] t162792 = true := by
  decide +kernel
def t162791 : CertTree := (.dual 2 [(1,p 0x39ce10840a1082)] [])
theorem t162791_ok : checkTreeNode 11 72 12 [1,0,7,0,8,10,0,4,2,3] [11] [] t162791 = true := by
  decide +kernel
def t162790 : CertTree := (.conflictDup 2 4 6 9)
theorem t162790_ok : checkTreeNode 11 72 12 [1,0,7,10,8,0,11,4,2,3] [] [] t162790 = true := by
  decide +kernel
def t162789 : CertTree := (.branch false t192093 [(1,t192094),(6,t192095)])
theorem t162789_ok : checkTreeNode 11 72 12 [1,0,7,10,8,11,0,4,2,3] [] [] t162789 = true := by
  dsimp only [t162789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192093_ok,t192094_ok,t192095_ok]
  decide +kernel
def t162788 : CertTree := (.conflictDup 1 3 3 5)
theorem t162788_ok : checkTreeNode 11 72 12 [1,11,7,10,8,0,0,4,2,3] [] [] t162788 = true := by
  decide +kernel
def t162787 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t162787_ok : checkTreeNode 11 72 12 [1,0,7,10,8,0,0,4,2,3] [11] [] t162787 = true := by
  decide +kernel
def t162786 : CertTree := (.conflictDup 2 4 6 8)
theorem t162786_ok : checkTreeNode 11 72 12 [1,0,7,8,0,10,11,4,2,3] [] [] t162786 = true := by
  decide +kernel
def t162785 : CertTree := (.branch false t192090 [(1,t192091),(6,t192092)])
theorem t162785_ok : checkTreeNode 11 72 12 [1,0,7,8,11,10,0,4,2,3] [] [] t162785 = true := by
  dsimp only [t162785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192090_ok,t192091_ok,t192092_ok]
  decide +kernel
def t162784 : CertTree := (.dual 2 [(1,p 0x839c294a),(1,p 0x294a)] [])
theorem t162784_ok : checkTreeNode 11 72 12 [1,11,7,8,0,10,0,4,2,3] [] [] t162784 = true := by
  decide +kernel
def t162783 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t162783_ok : checkTreeNode 11 72 12 [1,0,7,8,0,10,0,4,2,3] [11] [] t162783 = true := by
  decide +kernel
def t162782 : CertTree := (.conflictDup 2 4 6 8)
theorem t162782_ok : checkTreeNode 11 72 12 [1,0,7,8,10,0,11,4,2,3] [] [] t162782 = true := by
  decide +kernel
def t162781 : CertTree := (.branch false t192087 [(1,t192088),(6,t192089)])
theorem t162781_ok : checkTreeNode 11 72 12 [1,0,7,8,10,11,0,4,2,3] [] [] t162781 = true := by
  dsimp only [t162781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192087_ok,t192088_ok,t192089_ok]
  decide +kernel
def t162780 : CertTree := (.conflictDup 1 3 3 5)
theorem t162780_ok : checkTreeNode 11 72 12 [1,11,7,8,10,0,0,4,2,3] [] [] t162780 = true := by
  decide +kernel
def t162779 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t162779_ok : checkTreeNode 11 72 12 [1,0,7,8,10,0,0,4,2,3] [11] [] t162779 = true := by
  decide +kernel
def t150273 : CertTree := (.advance 1 3 t183192)
theorem t150273_ok : checkTreeNode 11 72 11 [8,4,7,0,1,9,6,0,3,2] [] [] t150273 = true := by
  dsimp only [t150273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183192_ok]
  decide +kernel
def t150272 : CertTree := (.conflictDup 4 7 7 10)
theorem t150272_ok : checkTreeNode 11 72 11 [7,4,0,0,1,8,6,10,3,2] [] [] t150272 = true := by
  decide +kernel
def t150271 : CertTree := (.conflictDup 0 2 3 5)
theorem t150271_ok : checkTreeNode 11 72 11 [7,4,0,10,1,8,6,0,3,2] [] [] t150271 = true := by
  decide +kernel
def t150270 : CertTree := (.conflictDup 1 3 5 7)
theorem t150270_ok : checkTreeNode 11 72 11 [7,4,10,0,1,8,6,0,3,2] [] [] t150270 = true := by
  decide +kernel
def t150269 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t150269_ok : checkTreeNode 11 72 11 [7,4,0,0,1,8,6,0,3,2] [10] [] t150269 = true := by
  decide +kernel
def t150268 : CertTree := (.advance 0 2 t183191)
theorem t150268_ok : checkTreeNode 11 72 11 [7,4,0,8,1,0,6,10,3,2] [] [] t150268 = true := by
  dsimp only [t150268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183191_ok]
  decide +kernel
def t150267 : CertTree := (.conflictDup 0 2 4 6)
theorem t150267_ok : checkTreeNode 11 72 11 [7,4,0,8,1,10,6,0,3,2] [] [] t150267 = true := by
  decide +kernel
def t150266 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t150266_ok : checkTreeNode 11 72 11 [7,4,10,8,1,0,6,0,3,2] [] [] t150266 = true := by
  decide +kernel
def t150265 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t150265_ok : checkTreeNode 11 72 11 [7,4,0,8,1,0,6,0,3,2] [10] [] t150265 = true := by
  decide +kernel
def t150264 : CertTree := (.advance 0 2 t183190)
theorem t150264_ok : checkTreeNode 11 72 11 [7,4,8,0,1,9,6,0,3,2] [] [] t150264 = true := by
  dsimp only [t150264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183190_ok]
  decide +kernel
def t150263 : CertTree := (.branch false t183186 [(2,t183187),(6,t183188),(7,t183189)])
theorem t150263_ok : checkTreeNode 11 72 11 [8,4,0,9,1,6,0,0,3,2] [] [] t150263 = true := by
  dsimp only [t150263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183186_ok,t183187_ok,t183188_ok,t183189_ok]
  decide +kernel
def t150262 : CertTree := (.conflictDup 1 3 7 9)
theorem t150262_ok : checkTreeNode 11 72 11 [8,4,9,0,1,6,0,10,3,2] [] [] t150262 = true := by
  decide +kernel
def t150261 : CertTree := (.branch false t183183 [(3,t183184),(7,t183185)])
theorem t150261_ok : checkTreeNode 11 72 11 [8,4,9,0,1,6,10,0,3,2] [] [] t150261 = true := by
  dsimp only [t150261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183183_ok,t183184_ok,t183185_ok]
  decide +kernel
def t150260 : CertTree := (.dual 10000 [(909,p 0x1544739839ca),(6364,p 0x2239ce)] [])
theorem t150260_ok : checkTreeNode 11 72 11 [8,4,9,10,1,6,0,0,3,2] [] [] t150260 = true := by
  decide +kernel
def t150259 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t150259_ok : checkTreeNode 11 72 11 [8,4,9,0,1,6,0,0,3,2] [10] [] t150259 = true := by
  decide +kernel
def t150258 : CertTree := (.branch false t183180 [(2,t183181),(5,t183182)])
theorem t150258_ok : checkTreeNode 11 72 11 [8,4,0,6,1,0,9,10,3,2] [] [] t150258 = true := by
  dsimp only [t150258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183180_ok,t183181_ok,t183182_ok]
  decide +kernel
def t150257 : CertTree := (.advance 4 6 t183179)
theorem t150257_ok : checkTreeNode 11 72 11 [8,4,0,6,1,10,9,0,3,2] [] [] t150257 = true := by
  dsimp only [t150257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183179_ok]
  decide +kernel
def t150256 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t150256_ok : checkTreeNode 11 72 11 [8,4,10,6,1,0,9,0,3,2] [] [] t150256 = true := by
  decide +kernel
def t150255 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t150255_ok : checkTreeNode 11 72 11 [8,4,0,6,1,0,9,0,3,2] [10] [] t150255 = true := by
  decide +kernel
def t150254 : CertTree := (.branch false t183175 [(2,t183176),(6,t183177),(7,t183178)])
theorem t150254_ok : checkTreeNode 11 72 11 [8,4,0,6,1,9,0,0,3,2] [] [] t150254 = true := by
  dsimp only [t150254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183175_ok,t183176_ok,t183177_ok,t183178_ok]
  decide +kernel
def t126309 : CertTree := (.dual 4 [(1,p 0x34b10830e1882),(1,p 0x162108)] [])
theorem t126309_ok : checkTreeNode 11 72 11 [1,0,7,0,0,8,10,4,2,3] [] [] t126309 = true := by
  decide +kernel
def t126308 : CertTree := (.branch false t162799 [(1,t162800),(3,t162801),(6,t162802)])
theorem t126308_ok : checkTreeNode 11 72 11 [1,0,7,0,10,8,0,4,2,3] [] [] t126308 = true := by
  dsimp only [t126308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162799_ok,t162800_ok,t162801_ok,t162802_ok]
  decide +kernel
def t126307 : CertTree := (.branch false t162795 [(1,t162796),(4,t162797),(6,t162798)])
theorem t126307_ok : checkTreeNode 11 72 11 [1,0,7,10,0,8,0,4,2,3] [] [] t126307 = true := by
  dsimp only [t126307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162795_ok,t162796_ok,t162797_ok,t162798_ok]
  decide +kernel
def t126306 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t126306_ok : checkTreeNode 11 72 11 [1,10,7,0,0,8,0,4,2,3] [] [] t126306 = true := by
  decide +kernel
def t126305 : CertTree := (.dual 10002 [(417,p 0x2a49cc34d1883122082),(625,p 0x2a41cc34b14830e1882),(833,p 0x49ce34b14830e1882),(417,p 0x41ce34910830e1882),(833,p 0x294a)] [])
theorem t126305_ok : checkTreeNode 11 72 11 [1,0,7,0,0,8,0,4,2,3] [10] [] t126305 = true := by
  decide +kernel
def t126304 : CertTree := (.dual 2 [(1,p 0x318c10840a1082),(1,p 0x63182108)] [])
theorem t126304_ok : checkTreeNode 11 72 11 [1,0,7,0,8,0,10,4,2,3] [] [] t126304 = true := by
  decide +kernel
def t126303 : CertTree := (.branch false t162791 [(1,t162792),(3,t162793),(6,t162794)])
theorem t126303_ok : checkTreeNode 11 72 11 [1,0,7,0,8,10,0,4,2,3] [] [] t126303 = true := by
  dsimp only [t126303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162791_ok,t162792_ok,t162793_ok,t162794_ok]
  decide +kernel
def t126302 : CertTree := (.branch false t162787 [(1,t162788),(5,t162789),(6,t162790)])
theorem t126302_ok : checkTreeNode 11 72 11 [1,0,7,10,8,0,0,4,2,3] [] [] t126302 = true := by
  dsimp only [t126302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162787_ok,t162788_ok,t162789_ok,t162790_ok]
  decide +kernel
def t126301 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t126301_ok : checkTreeNode 11 72 11 [1,10,7,0,8,0,0,4,2,3] [] [] t126301 = true := by
  decide +kernel
def t126300 : CertTree := (.dual 2 [(1,p 0x318c10840a1082)] [])
theorem t126300_ok : checkTreeNode 11 72 11 [1,0,7,0,8,0,0,4,2,3] [10] [] t126300 = true := by
  decide +kernel
def t126299 : CertTree := (.dual 2 [(1,p 0xd14a50a1082)] [])
theorem t126299_ok : checkTreeNode 11 72 11 [1,0,7,8,0,0,10,4,2,3] [] [] t126299 = true := by
  decide +kernel
def t126298 : CertTree := (.branch false t162783 [(1,t162784),(4,t162785),(6,t162786)])
theorem t126298_ok : checkTreeNode 11 72 11 [1,0,7,8,0,10,0,4,2,3] [] [] t126298 = true := by
  dsimp only [t126298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162783_ok,t162784_ok,t162785_ok,t162786_ok]
  decide +kernel
def t126297 : CertTree := (.branch false t162779 [(1,t162780),(5,t162781),(6,t162782)])
theorem t126297_ok : checkTreeNode 11 72 11 [1,0,7,8,10,0,0,4,2,3] [] [] t126297 = true := by
  dsimp only [t126297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162779_ok,t162780_ok,t162781_ok,t162782_ok]
  decide +kernel
def t126296 : CertTree := (.dual 1 [(1,p 0x79a294a)] [])
theorem t126296_ok : checkTreeNode 11 72 11 [1,10,7,8,0,0,0,4,2,3] [] [] t126296 = true := by
  decide +kernel
def t126295 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t126295_ok : checkTreeNode 11 72 11 [1,0,7,8,0,0,0,4,2,3] [10] [] t126295 = true := by
  decide +kernel
def t111081 : CertTree := (.conflictDup 0 2 7 9)
theorem t111081_ok : checkTreeNode 11 72 10 [8,4,7,0,1,0,6,9,3,2] [] [] t111081 = true := by
  decide +kernel
def t111080 : CertTree := (.advance 4 6 t150273)
theorem t111080_ok : checkTreeNode 11 72 10 [8,4,7,0,1,9,6,0,3,2] [] [] t111080 = true := by
  dsimp only [t111080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150273_ok]
  decide +kernel
def t111079 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t111079_ok : checkTreeNode 11 72 10 [8,4,7,9,1,0,6,0,3,2] [] [] t111079 = true := by
  decide +kernel
def t111078 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t111078_ok : checkTreeNode 11 72 10 [8,4,7,0,1,0,6,0,3,2] [9] [] t111078 = true := by
  decide +kernel
def t111077 : CertTree := (.branch false t150269 [(2,t150270),(3,t150271),(7,t150272)])
theorem t111077_ok : checkTreeNode 11 72 10 [7,4,0,0,1,8,6,0,3,2] [] [] t111077 = true := by
  dsimp only [t111077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150269_ok,t150270_ok,t150271_ok,t150272_ok]
  decide +kernel
def t111076 : CertTree := (.branch false t150265 [(2,t150266),(5,t150267),(7,t150268)])
theorem t111076_ok : checkTreeNode 11 72 10 [7,4,0,8,1,0,6,0,3,2] [] [] t111076 = true := by
  dsimp only [t111076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150265_ok,t150266_ok,t150267_ok,t150268_ok]
  decide +kernel
def t111075 : CertTree := (.conflictDup 1 3 7 9)
theorem t111075_ok : checkTreeNode 11 72 10 [7,4,8,0,1,0,6,9,3,2] [] [] t111075 = true := by
  decide +kernel
def t111074 : CertTree := (.advance 4 6 t150264)
theorem t111074_ok : checkTreeNode 11 72 10 [7,4,8,0,1,9,6,0,3,2] [] [] t111074 = true := by
  dsimp only [t111074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150264_ok]
  decide +kernel
def t111073 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t111073_ok : checkTreeNode 11 72 10 [7,4,8,9,1,0,6,0,3,2] [] [] t111073 = true := by
  decide +kernel
def t111072 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t111072_ok : checkTreeNode 11 72 10 [7,4,8,0,1,0,6,0,3,2] [9] [] t111072 = true := by
  decide +kernel
def t111071 : CertTree := (.conflictDup 0 2 7 9)
theorem t111071_ok : checkTreeNode 11 72 10 [8,4,0,0,1,6,0,9,3,2] [] [] t111071 = true := by
  decide +kernel
def t111070 : CertTree := (.dual 12 [(1,p 0x2a520e290614828f34618828c2)] [])
theorem t111070_ok : checkTreeNode 11 72 10 [8,4,0,0,1,6,9,0,3,2] [] [] t111070 = true := by
  decide +kernel
def t111069 : CertTree := (.advance 3 5 t150263)
theorem t111069_ok : checkTreeNode 11 72 10 [8,4,0,9,1,6,0,0,3,2] [] [] t111069 = true := by
  dsimp only [t111069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150263_ok]
  decide +kernel
def t111068 : CertTree := (.branch false t150259 [(3,t150260),(6,t150261),(7,t150262)])
theorem t111068_ok : checkTreeNode 11 72 10 [8,4,9,0,1,6,0,0,3,2] [] [] t111068 = true := by
  dsimp only [t111068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150259_ok,t150260_ok,t150261_ok,t150262_ok]
  decide +kernel
def t111067 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111067_ok : checkTreeNode 11 72 10 [8,4,0,0,1,6,0,0,3,2] [9] [] t111067 = true := by
  decide +kernel
def t111066 : CertTree := (.conflictDup 0 2 7 9)
theorem t111066_ok : checkTreeNode 11 72 10 [8,4,0,6,1,0,0,9,3,2] [] [] t111066 = true := by
  decide +kernel
def t111065 : CertTree := (.branch false t150255 [(2,t150256),(5,t150257),(7,t150258)])
theorem t111065_ok : checkTreeNode 11 72 10 [8,4,0,6,1,0,9,0,3,2] [] [] t111065 = true := by
  dsimp only [t111065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150255_ok,t150256_ok,t150257_ok,t150258_ok]
  decide +kernel
def t111064 : CertTree := (.advance 4 6 t150254)
theorem t111064_ok : checkTreeNode 11 72 10 [8,4,0,6,1,9,0,0,3,2] [] [] t111064 = true := by
  dsimp only [t111064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150254_ok]
  decide +kernel
def t111063 : CertTree := (.dual 6 [(1,p 0xaaa78e62863103186)] [])
theorem t111063_ok : checkTreeNode 11 72 10 [8,4,9,6,1,0,0,0,3,2] [] [] t111063 = true := by
  decide +kernel
def t111062 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111062_ok : checkTreeNode 11 72 10 [8,4,0,6,1,0,0,0,3,2] [9] [] t111062 = true := by
  decide +kernel
def t87249 : CertTree := (.branch false t126305 [(1,t126306),(3,t126307),(4,t126308),(6,t126309)])
theorem t87249_ok : checkTreeNode 11 72 10 [1,0,7,0,0,8,0,4,2,3] [] [] t87249 = true := by
  dsimp only [t87249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126305_ok,t126306_ok,t126307_ok,t126308_ok,t126309_ok]
  decide +kernel
def t87248 : CertTree := (.branch false t126300 [(1,t126301),(3,t126302),(5,t126303),(6,t126304)])
theorem t87248_ok : checkTreeNode 11 72 10 [1,0,7,0,8,0,0,4,2,3] [] [] t87248 = true := by
  dsimp only [t87248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126300_ok,t126301_ok,t126302_ok,t126303_ok,t126304_ok]
  decide +kernel
def t87247 : CertTree := (.branch false t126295 [(1,t126296),(4,t126297),(5,t126298),(6,t126299)])
theorem t87247_ok : checkTreeNode 11 72 10 [1,0,7,8,0,0,0,4,2,3] [] [] t87247 = true := by
  dsimp only [t87247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126295_ok,t126296_ok,t126297_ok,t126298_ok,t126299_ok]
  decide +kernel
def t71332 : CertTree := (.conflictDup 1 3 7 9)
theorem t71332_ok : checkTreeNode 11 72 9 [0,4,7,0,1,0,6,8,3,2] [] [] t71332 = true := by
  decide +kernel
def t71331 : CertTree := (.dual 10003 [(667,p 0x2a520e290614828f1c830c410b),(666,p 0x29080a4205),(667,p 0x3)] [])
theorem t71331_ok : checkTreeNode 11 72 9 [0,4,7,0,1,8,6,0,3,2] [] [] t71331 = true := by
  decide +kernel
def t71330 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t71330_ok : checkTreeNode 11 72 9 [0,4,7,8,1,0,6,0,3,2] [] [] t71330 = true := by
  decide +kernel
def t71329 : CertTree := (.branch false t111078 [(3,t111079),(5,t111080),(7,t111081)])
theorem t71329_ok : checkTreeNode 11 72 9 [8,4,7,0,1,0,6,0,3,2] [] [] t71329 = true := by
  dsimp only [t71329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111078_ok,t111079_ok,t111080_ok,t111081_ok]
  decide +kernel
def t71328 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t71328_ok : checkTreeNode 11 72 9 [0,4,7,0,1,0,6,0,3,2] [8] [] t71328 = true := by
  decide +kernel
def t71327 : CertTree := (.conflictDup 0 2 7 9)
theorem t71327_ok : checkTreeNode 11 72 9 [7,4,0,0,1,0,6,8,3,2] [] [] t71327 = true := by
  decide +kernel
def t71326 : CertTree := (.advance 4 6 t111077)
theorem t71326_ok : checkTreeNode 11 72 9 [7,4,0,0,1,8,6,0,3,2] [] [] t71326 = true := by
  dsimp only [t71326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111077_ok]
  decide +kernel
def t71325 : CertTree := (.advance 3 5 t111076)
theorem t71325_ok : checkTreeNode 11 72 9 [7,4,0,8,1,0,6,0,3,2] [] [] t71325 = true := by
  dsimp only [t71325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111076_ok]
  decide +kernel
def t71324 : CertTree := (.branch false t111072 [(3,t111073),(5,t111074),(7,t111075)])
theorem t71324_ok : checkTreeNode 11 72 9 [7,4,8,0,1,0,6,0,3,2] [] [] t71324 = true := by
  dsimp only [t71324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111072_ok,t111073_ok,t111074_ok,t111075_ok]
  decide +kernel
def t71323 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t71323_ok : checkTreeNode 11 72 9 [7,4,0,0,1,0,6,0,3,2] [8] [] t71323 = true := by
  decide +kernel
def t71322 : CertTree := (.dual 9998 [(714,p 0x2a51cc28e51e68c310b),(715,p 0x1ce7163863105),(714,p 0x63183)] [])
theorem t71322_ok : checkTreeNode 11 72 9 [0,4,0,0,1,6,0,8,3,2] [] [] t71322 = true := by
  decide +kernel
def t71321 : CertTree := (.dual 10003 [(667,p 0x54a41c520c29051e78c310b),(666,p 0x2908163863105),(667,p 0x63183)] [])
theorem t71321_ok : checkTreeNode 11 72 9 [0,4,0,0,1,6,8,0,3,2] [] [] t71321 = true := by
  decide +kernel
def t71320 : CertTree := (.dual 9999 [(571,p 0x55528e614728739068c310d),(858,p 0x2a78e73073943863107),(285,p 0x84203863105),(286,p 0x108405),(2857,p 0x3)] [])
theorem t71320_ok : checkTreeNode 11 72 9 [0,4,0,8,1,6,0,0,3,2] [] [] t71320 = true := by
  decide +kernel
def t71319 : CertTree := (.dual 10002 [(702,p 0x55528e614728f18830c410b),(175,p 0x2a78e730739468a4187),(351,p 0x151ce70a4205)] [])
theorem t71319_ok : checkTreeNode 11 72 9 [0,4,8,0,1,6,0,0,3,2] [] [] t71319 = true := by
  decide +kernel
def t71318 : CertTree := (.branch false t111067 [(2,t111068),(3,t111069),(6,t111070),(7,t111071)])
theorem t71318_ok : checkTreeNode 11 72 9 [8,4,0,0,1,6,0,0,3,2] [] [] t71318 = true := by
  dsimp only [t71318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111067_ok,t111068_ok,t111069_ok,t111070_ok,t111071_ok]
  decide +kernel
def t71317 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e68a310b),(2,p 0xaaa41cc1ce51a5883109),(2,p 0x54f1ce6163863107),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t71317_ok : checkTreeNode 11 72 9 [0,4,0,0,1,6,0,0,3,2] [8] [] t71317 = true := by
  decide +kernel
def t71316 : CertTree := (.dual 9999 [(1333,p 0x2a78e628631058a3107),(667,p 0x79a318a18c4063185),(1333,p 0x78c6305)] [])
theorem t71316_ok : checkTreeNode 11 72 9 [0,4,0,6,1,0,0,8,3,2] [] [] t71316 = true := by
  decide +kernel
def t71315 : CertTree := (.dual 4999 [(156,p 0x54a41ca94628931068c310b),(469,p 0x54a41c78e628631058a3107)] [])
theorem t71315_ok : checkTreeNode 11 72 9 [0,4,0,6,1,0,8,0,3,2] [] [] t71315 = true := by
  decide +kernel
def t71314 : CertTree := (.dual 50 [(2,p 0x55528e612728939068c310b),(1,p 0x55520e60e728739068a310b),(2,p 0x5551ce60e728739058a310b),(5,p 0x108403),(20,p 0x3)] [])
theorem t71314_ok : checkTreeNode 11 72 9 [0,4,0,6,1,8,0,0,3,2] [] [] t71314 = true := by
  decide +kernel
def t71313 : CertTree := (.dual 30 [(1,p 0x2aaaa418a1cc40c618b),(2,p 0x155511cc50c6209),(2,p 0xa9e78c6287),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t71313_ok : checkTreeNode 11 72 9 [0,4,8,6,1,0,0,0,3,2] [] [] t71313 = true := by
  decide +kernel
def t71312 : CertTree := (.branch false t111062 [(2,t111063),(5,t111064),(6,t111065),(7,t111066)])
theorem t71312_ok : checkTreeNode 11 72 9 [8,4,0,6,1,0,0,0,3,2] [] [] t71312 = true := by
  dsimp only [t71312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111062_ok,t111063_ok,t111064_ok,t111065_ok,t111066_ok]
  decide +kernel
def t71311 : CertTree := (.dual 30 [(1,p 0xaaaa90628731068a310b),(2,p 0xaaa88e62863105883109),(2,p 0x54f3c63143863107),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t71311_ok : checkTreeNode 11 72 9 [0,4,0,6,1,0,0,0,3,2] [8] [] t71311 = true := by
  decide +kernel
def t52371 : CertTree := (.dual 8 [(1,p 0x1134b10830a1082),(1,p 0xd2c910830a1082),(2,p 0x34b10840a1082),(1,p 0x6962108)] [])
theorem t52371_ok : checkTreeNode 11 72 9 [1,0,7,0,0,0,8,4,2,3] [] [] t52371 = true := by
  decide +kernel
def t52370 : CertTree := (.advance 7 10 t87249)
theorem t52370_ok : checkTreeNode 11 72 9 [1,0,7,0,0,8,0,4,2,3] [] [] t52370 = true := by
  dsimp only [t52370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87249_ok]
  decide +kernel
def t52369 : CertTree := (.advance 7 10 t87248)
theorem t52369_ok : checkTreeNode 11 72 9 [1,0,7,0,8,0,0,4,2,3] [] [] t52369 = true := by
  dsimp only [t52369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87248_ok]
  decide +kernel
def t52368 : CertTree := (.advance 7 10 t87247)
theorem t52368_ok : checkTreeNode 11 72 9 [1,0,7,8,0,0,0,4,2,3] [] [] t52368 = true := by
  dsimp only [t52368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87247_ok]
  decide +kernel
def t52367 : CertTree := (.conflictDup 0 2 7 10)
theorem t52367_ok : checkTreeNode 11 72 9 [1,8,7,0,0,0,0,4,2,3] [] [] t52367 = true := by
  decide +kernel
def t52366 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t52366_ok : checkTreeNode 11 72 9 [1,0,7,0,0,0,0,4,2,3] [8] [] t52366 = true := by
  decide +kernel
def t39311 : CertTree := (.dual 2 [(1,p 0xd18c5163863105)] [])
theorem t39311_ok : checkTreeNode 11 72 8 [0,4,0,0,1,0,6,7,3,2] [] [] t39311 = true := by
  decide +kernel
def t39310 : CertTree := (.dual 16 [(1,p 0x54a41c520c29051e78e310b),(1,p 0x152107163863107),(8,p 0x3)] [])
theorem t39310_ok : checkTreeNode 11 72 8 [0,4,0,0,1,7,6,0,3,2] [] [] t39310 = true := by
  decide +kernel
def t39309 : CertTree := (.dual 9999 [(196,p 0x54a41ca94628831068a310b),(392,p 0x54a41ca90628731068a310b),(588,p 0x54a41c78e628631058a3107),(5295,p 0x3)] [])
theorem t39309_ok : checkTreeNode 11 72 8 [0,4,0,7,1,0,6,0,3,2] [] [] t39309 = true := by
  decide +kernel
def t39308 : CertTree := (.branch false t71328 [(0,t71329),(3,t71330),(5,t71331),(7,t71332)])
theorem t39308_ok : checkTreeNode 11 72 8 [0,4,7,0,1,0,6,0,3,2] [] [] t39308 = true := by
  dsimp only [t39308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71328_ok,t71329_ok,t71330_ok,t71331_ok,t71332_ok]
  decide +kernel
def t39307 : CertTree := (.branch false t71323 [(2,t71324),(3,t71325),(5,t71326),(7,t71327)])
theorem t39307_ok : checkTreeNode 11 72 8 [7,4,0,0,1,0,6,0,3,2] [] [] t39307 = true := by
  dsimp only [t39307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71323_ok,t71324_ok,t71325_ok,t71326_ok,t71327_ok]
  decide +kernel
def t39306 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t39306_ok : checkTreeNode 11 72 8 [0,4,0,0,1,0,6,0,3,2] [7] [] t39306 = true := by
  decide +kernel
def t39305 : CertTree := (.branch false t71317 [(0,t71318),(2,t71319),(3,t71320),(6,t71321),(7,t71322)])
theorem t39305_ok : checkTreeNode 11 72 8 [0,4,0,0,1,6,0,0,3,2] [] [] t39305 = true := by
  dsimp only [t39305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71317_ok,t71318_ok,t71319_ok,t71320_ok,t71321_ok,t71322_ok]
  decide +kernel
def t39304 : CertTree := (.branch false t71311 [(0,t71312),(2,t71313),(5,t71314),(6,t71315),(7,t71316)])
theorem t39304_ok : checkTreeNode 11 72 8 [0,4,0,6,1,0,0,0,3,2] [] [] t39304 = true := by
  dsimp only [t39304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71311_ok,t71312_ok,t71313_ok,t71314_ok,t71315_ok,t71316_ok]
  decide +kernel
def t26830 : CertTree := (.branch false t52366 [(1,t52367),(3,t52368),(4,t52369),(5,t52370),(6,t52371)])
theorem t26830_ok : checkTreeNode 11 72 8 [1,0,7,0,0,0,0,4,2,3] [] [] t26830 = true := by
  dsimp only [t26830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52366_ok,t52367_ok,t52368_ok,t52369_ok,t52370_ok,t52371_ok]
  decide +kernel
def t26829 : CertTree := (.dual 5 [(1,p 0x4cd2c924318818c2),(1,p 0x79a59218c6),(1,p 0x1e6962108),(1,p 0x63182108)] [])
theorem t26829_ok : checkTreeNode 11 72 8 [1,7,0,0,0,0,0,4,2,3] [] [] t26829 = true := by
  decide +kernel
def t26828 : CertTree := (.dual 30 [(1,p 0xaaa89e6962882),(2,p 0xaa279a5922082),(2,p 0x79e69638e1882),(1,p 0xf34b10840a1082)] [])
theorem t26828_ok : checkTreeNode 11 72 8 [1,0,0,0,0,0,0,4,2,3] [7] [] t26828 = true := by
  decide +kernel
def t18975 : CertTree := (.dual 10001 [(417,p 0x54f1cc5165863107),(416,p 0x54d18c5163863107),(417,p 0x54d18c5163863105),(417,p 0x4cd18c5163863105),(2083,p 0x3cd18c5163863105),(833,p 0xf3463145863185)] [])
theorem t18975_ok : checkTreeNode 11 72 7 [0,4,0,0,1,0,0,6,3,2] [] [] t18975 = true := by
  decide +kernel
def t18974 : CertTree := (.branch false t39306 [(0,t39307),(2,t39308),(3,t39309),(5,t39310),(7,t39311)])
theorem t18974_ok : checkTreeNode 11 72 7 [0,4,0,0,1,0,6,0,3,2] [] [] t18974 = true := by
  dsimp only [t18974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39306_ok,t39307_ok,t39308_ok,t39309_ok,t39310_ok,t39311_ok]
  decide +kernel
def t18973 : CertTree := (.advance 4 6 t39305)
theorem t18973_ok : checkTreeNode 11 72 7 [0,4,0,0,1,6,0,0,3,2] [] [] t18973 = true := by
  dsimp only [t18973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39305_ok]
  decide +kernel
def t18972 : CertTree := (.advance 3 5 t39304)
theorem t18972_ok : checkTreeNode 11 72 7 [0,4,0,6,1,0,0,0,3,2] [] [] t18972 = true := by
  dsimp only [t18972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39304_ok]
  decide +kernel
end Pure11L72
