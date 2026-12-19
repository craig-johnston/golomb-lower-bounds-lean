import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209503 : CertTree := (.conflictDup 5 7 8 10)
theorem t209503_ok : checkTreeNode 11 72 14 [1,8,3,0,4,2,13,7,10,5] [] [] t209503 = true := by
  decide +kernel
def t209502 : CertTree := (.conflictDup 2 6 7 10)
theorem t209502_ok : checkTreeNode 11 72 14 [1,8,3,13,4,2,0,7,10,5] [] [] t209502 = true := by
  decide +kernel
def t209501 : CertTree := (.dual 10 [(1,p 0x990730839468c41852082902)] [])
theorem t209501_ok : checkTreeNode 11 72 14 [1,8,3,0,4,2,0,7,10,5] [13] [] t209501 = true := by
  decide +kernel
def t187138 : CertTree := (.branch false t209501 [(3,t209502),(6,t209503)])
theorem t187138_ok : checkTreeNode 11 72 13 [1,8,3,0,4,2,0,7,10,5] [] [] t187138 = true := by
  dsimp only [t187138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209501_ok,t209502_ok,t209503_ok]
  decide +kernel
def t156073 : CertTree := (.advance 0 3 t187138)
theorem t156073_ok : checkTreeNode 11 72 12 [1,8,3,0,4,2,0,7,10,5] [] [] t156073 = true := by
  dsimp only [t156073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187138_ok]
  decide +kernel
def t118832 : CertTree := (.advance 1 3 t156073)
theorem t118832_ok : checkTreeNode 11 72 11 [1,8,3,0,4,2,0,7,10,5] [] [] t118832 = true := by
  dsimp only [t118832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156073_ok]
  decide +kernel
def t118831 : CertTree := (.conflictDup 0 3 5 7)
theorem t118831_ok : checkTreeNode 11 72 11 [1,8,3,0,4,2,10,7,0,5] [] [] t118831 = true := by
  decide +kernel
def t118830 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t118830_ok : checkTreeNode 11 72 11 [1,8,3,10,4,2,0,7,0,5] [] [] t118830 = true := by
  decide +kernel
def t118829 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t118829_ok : checkTreeNode 11 72 11 [1,8,3,0,4,2,0,7,0,5] [10] [] t118829 = true := by
  decide +kernel
def t80273 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t80273_ok : checkTreeNode 11 72 10 [1,0,3,0,8,2,4,9,7,5] [] [] t80273 = true := by
  decide +kernel
def t80272 : CertTree := (.conflictDup 2 4 8 10)
theorem t80272_ok : checkTreeNode 11 72 10 [1,0,3,9,8,2,4,0,7,5] [] [] t80272 = true := by
  decide +kernel
def t80271 : CertTree := (.conflictDup 1 3 8 10)
theorem t80271_ok : checkTreeNode 11 72 10 [1,9,3,0,8,2,4,0,7,5] [] [] t80271 = true := by
  decide +kernel
def t80270 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t80270_ok : checkTreeNode 11 72 10 [1,0,3,0,8,2,4,0,7,5] [9] [] t80270 = true := by
  decide +kernel
def t80269 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t80269_ok : checkTreeNode 11 72 10 [1,0,3,8,0,2,4,9,7,5] [] [] t80269 = true := by
  decide +kernel
def t80268 : CertTree := (.conflictDup 2 4 4 6)
theorem t80268_ok : checkTreeNode 11 72 10 [1,0,3,8,9,2,4,0,7,5] [] [] t80268 = true := by
  decide +kernel
def t80267 : CertTree := (.conflictDup 1 3 8 10)
theorem t80267_ok : checkTreeNode 11 72 10 [1,9,3,8,0,2,4,0,7,5] [] [] t80267 = true := by
  decide +kernel
def t80266 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t80266_ok : checkTreeNode 11 72 10 [1,0,3,8,0,2,4,0,7,5] [9] [] t80266 = true := by
  decide +kernel
def t80265 : CertTree := (.conflictDup 6 8 8 10)
theorem t80265_ok : checkTreeNode 11 72 10 [1,0,3,7,0,2,4,9,8,5] [] [] t80265 = true := by
  decide +kernel
def t80264 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t80264_ok : checkTreeNode 11 72 10 [1,0,3,7,9,2,4,0,8,5] [] [] t80264 = true := by
  decide +kernel
def t80263 : CertTree := (.conflictDup 0 3 8 10)
theorem t80263_ok : checkTreeNode 11 72 10 [1,9,3,7,0,2,4,0,8,5] [] [] t80263 = true := by
  decide +kernel
def t80262 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t80262_ok : checkTreeNode 11 72 10 [1,0,3,7,0,2,4,0,8,5] [9] [] t80262 = true := by
  decide +kernel
def t80261 : CertTree := (.conflictDup 4 7 7 9)
theorem t80261_ok : checkTreeNode 11 72 10 [1,0,3,0,4,2,9,8,7,5] [] [] t80261 = true := by
  decide +kernel
def t80260 : CertTree := (.conflictDup 2 4 8 10)
theorem t80260_ok : checkTreeNode 11 72 10 [1,0,3,9,4,2,0,8,7,5] [] [] t80260 = true := by
  decide +kernel
def t80259 : CertTree := (.conflictDup 1 3 8 10)
theorem t80259_ok : checkTreeNode 11 72 10 [1,9,3,0,4,2,0,8,7,5] [] [] t80259 = true := by
  decide +kernel
def t80258 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80258_ok : checkTreeNode 11 72 10 [1,0,3,0,4,2,0,8,7,5] [9] [] t80258 = true := by
  decide +kernel
def t80257 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t80257_ok : checkTreeNode 11 72 10 [1,0,3,0,4,2,8,9,7,5] [] [] t80257 = true := by
  decide +kernel
def t80256 : CertTree := (.conflictDup 2 4 8 10)
theorem t80256_ok : checkTreeNode 11 72 10 [1,0,3,9,4,2,8,0,7,5] [] [] t80256 = true := by
  decide +kernel
def t80255 : CertTree := (.conflictDup 1 3 8 10)
theorem t80255_ok : checkTreeNode 11 72 10 [1,9,3,0,4,2,8,0,7,5] [] [] t80255 = true := by
  decide +kernel
def t80254 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t80254_ok : checkTreeNode 11 72 10 [1,0,3,0,4,2,8,0,7,5] [9] [] t80254 = true := by
  decide +kernel
def t80253 : CertTree := (.conflictDup 4 7 7 9)
theorem t80253_ok : checkTreeNode 11 72 10 [1,0,3,0,4,2,9,7,8,5] [] [] t80253 = true := by
  decide +kernel
def t80252 : CertTree := (.conflictDup 3 5 8 10)
theorem t80252_ok : checkTreeNode 11 72 10 [1,0,3,9,4,2,0,7,8,5] [] [] t80252 = true := by
  decide +kernel
def t80251 : CertTree := (.conflictDup 0 3 8 10)
theorem t80251_ok : checkTreeNode 11 72 10 [1,9,3,0,4,2,0,7,8,5] [] [] t80251 = true := by
  decide +kernel
def t80250 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80250_ok : checkTreeNode 11 72 10 [1,0,3,0,4,2,0,7,8,5] [9] [] t80250 = true := by
  decide +kernel
def t80249 : CertTree := (.branch false t118829 [(3,t118830),(6,t118831),(8,t118832)])
theorem t80249_ok : checkTreeNode 11 72 10 [1,8,3,0,4,2,0,7,0,5] [] [] t80249 = true := by
  dsimp only [t80249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118829_ok,t118830_ok,t118831_ok,t118832_ok]
  decide +kernel
def t80248 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t80248_ok : checkTreeNode 11 72 10 [1,0,3,0,4,2,9,8,5,7] [] [] t80248 = true := by
  decide +kernel
def t80247 : CertTree := (.conflictDup 2 4 8 10)
theorem t80247_ok : checkTreeNode 11 72 10 [1,0,3,9,4,2,0,8,5,7] [] [] t80247 = true := by
  decide +kernel
def t80246 : CertTree := (.conflictDup 1 3 8 10)
theorem t80246_ok : checkTreeNode 11 72 10 [1,9,3,0,4,2,0,8,5,7] [] [] t80246 = true := by
  decide +kernel
def t80245 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80245_ok : checkTreeNode 11 72 10 [1,0,3,0,4,2,0,8,5,7] [9] [] t80245 = true := by
  decide +kernel
def t80244 : CertTree := (.conflictDup 4 7 8 10)
theorem t80244_ok : checkTreeNode 11 72 10 [1,0,3,0,4,2,9,5,8,7] [] [] t80244 = true := by
  decide +kernel
def t80243 : CertTree := (.conflictDup 3 6 8 10)
theorem t80243_ok : checkTreeNode 11 72 10 [1,0,3,9,4,2,0,5,8,7] [] [] t80243 = true := by
  decide +kernel
def t80242 : CertTree := (.conflictDup 0 3 7 9)
theorem t80242_ok : checkTreeNode 11 72 10 [1,9,3,0,4,2,0,5,8,7] [] [] t80242 = true := by
  decide +kernel
def t80241 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80241_ok : checkTreeNode 11 72 10 [1,0,3,0,4,2,0,5,8,7] [9] [] t80241 = true := by
  decide +kernel
def t46607 : CertTree := (.conflictDup 6 8 8 10)
theorem t46607_ok : checkTreeNode 11 72 9 [1,0,3,0,0,2,4,8,7,5] [] [] t46607 = true := by
  decide +kernel
def t46606 : CertTree := (.branch false t80270 [(1,t80271),(3,t80272),(7,t80273)])
theorem t46606_ok : checkTreeNode 11 72 9 [1,0,3,0,8,2,4,0,7,5] [] [] t46606 = true := by
  dsimp only [t46606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80270_ok,t80271_ok,t80272_ok,t80273_ok]
  decide +kernel
def t46605 : CertTree := (.branch false t80266 [(1,t80267),(4,t80268),(7,t80269)])
theorem t46605_ok : checkTreeNode 11 72 9 [1,0,3,8,0,2,4,0,7,5] [] [] t46605 = true := by
  dsimp only [t46605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80266_ok,t80267_ok,t80268_ok,t80269_ok]
  decide +kernel
def t46604 : CertTree := (.conflictDup 0 3 8 10)
theorem t46604_ok : checkTreeNode 11 72 9 [1,8,3,0,0,2,4,0,7,5] [] [] t46604 = true := by
  decide +kernel
def t46603 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t46603_ok : checkTreeNode 11 72 9 [1,0,3,0,0,2,4,0,7,5] [8] [] t46603 = true := by
  decide +kernel
def t46602 : CertTree := (.branch false t80262 [(1,t80263),(4,t80264),(7,t80265)])
theorem t46602_ok : checkTreeNode 11 72 9 [1,0,3,7,0,2,4,0,8,5] [] [] t46602 = true := by
  dsimp only [t46602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80262_ok,t80263_ok,t80264_ok,t80265_ok]
  decide +kernel
def t46601 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e29261e394818a3122082),(834,p 0xa94940d18a4122082)] [])
theorem t46601_ok : checkTreeNode 11 72 9 [1,0,3,7,0,2,4,8,0,5] [] [] t46601 = true := by
  decide +kernel
def t46600 : CertTree := (.conflictDup 2 4 4 6)
theorem t46600_ok : checkTreeNode 11 72 9 [1,0,3,7,8,2,4,0,0,5] [] [] t46600 = true := by
  decide +kernel
def t46599 : CertTree := (.dual 40 [(1,p 0x55529071483111ca40e51862883142),(10,p 0x2a8908388418314a),(6,p 0xa4a4294a)] [])
theorem t46599_ok : checkTreeNode 11 72 9 [1,8,3,7,0,2,4,0,0,5] [] [] t46599 = true := by
  decide +kernel
def t46598 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t46598_ok : checkTreeNode 11 72 9 [1,0,3,7,0,2,4,0,0,5] [8] [] t46598 = true := by
  decide +kernel
def t46597 : CertTree := (.conflictDup 6 8 8 10)
theorem t46597_ok : checkTreeNode 11 72 9 [1,0,3,0,0,2,4,8,5,7] [] [] t46597 = true := by
  decide +kernel
def t46596 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t46596_ok : checkTreeNode 11 72 9 [1,0,3,0,8,2,4,0,5,7] [] [] t46596 = true := by
  decide +kernel
def t46595 : CertTree := (.dual 9998 [(588,p 0x2a520e29061e39481ca3122082),(588,p 0x2a520e25061e394818a3122082),(1471,p 0xa1082)] [])
theorem t46595_ok : checkTreeNode 11 72 9 [1,0,3,8,0,2,4,0,5,7] [] [] t46595 = true := by
  decide +kernel
def t46594 : CertTree := (.conflictDup 0 3 8 10)
theorem t46594_ok : checkTreeNode 11 72 9 [1,8,3,0,0,2,4,0,5,7] [] [] t46594 = true := by
  decide +kernel
def t46593 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t46593_ok : checkTreeNode 11 72 9 [1,0,3,0,0,2,4,0,5,7] [8] [] t46593 = true := by
  decide +kernel
def t46592 : CertTree := (.branch false t80258 [(1,t80259),(3,t80260),(6,t80261)])
theorem t46592_ok : checkTreeNode 11 72 9 [1,0,3,0,4,2,0,8,7,5] [] [] t46592 = true := by
  dsimp only [t46592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80258_ok,t80259_ok,t80260_ok,t80261_ok]
  decide +kernel
def t46591 : CertTree := (.branch false t80254 [(1,t80255),(3,t80256),(7,t80257)])
theorem t46591_ok : checkTreeNode 11 72 9 [1,0,3,0,4,2,8,0,7,5] [] [] t46591 = true := by
  dsimp only [t46591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80254_ok,t80255_ok,t80256_ok,t80257_ok]
  decide +kernel
def t46590 : CertTree := (.conflictDup 3 5 8 10)
theorem t46590_ok : checkTreeNode 11 72 9 [1,0,3,8,4,2,0,0,7,5] [] [] t46590 = true := by
  decide +kernel
def t46589 : CertTree := (.conflictDup 0 3 8 10)
theorem t46589_ok : checkTreeNode 11 72 9 [1,8,3,0,4,2,0,0,7,5] [] [] t46589 = true := by
  decide +kernel
def t46588 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t46588_ok : checkTreeNode 11 72 9 [1,0,3,0,4,2,0,0,7,5] [8] [] t46588 = true := by
  decide +kernel
def t46587 : CertTree := (.branch false t80250 [(1,t80251),(3,t80252),(6,t80253)])
theorem t46587_ok : checkTreeNode 11 72 9 [1,0,3,0,4,2,0,7,8,5] [] [] t46587 = true := by
  dsimp only [t46587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80250_ok,t80251_ok,t80252_ok,t80253_ok]
  decide +kernel
def t46586 : CertTree := (.dual 40 [(2,p 0x54a4a0524e29261492911c831a3082),(5,p 0x2a525014840e1882)] [])
theorem t46586_ok : checkTreeNode 11 72 9 [1,0,3,0,4,2,8,7,0,5] [] [] t46586 = true := by
  decide +kernel
def t46585 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t46585_ok : checkTreeNode 11 72 9 [1,0,3,8,4,2,0,7,0,5] [] [] t46585 = true := by
  decide +kernel
def t46584 : CertTree := (.advance 0 2 t80249)
theorem t46584_ok : checkTreeNode 11 72 9 [1,8,3,0,4,2,0,7,0,5] [] [] t46584 = true := by
  dsimp only [t46584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80249_ok]
  decide +kernel
def t46583 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t46583_ok : checkTreeNode 11 72 9 [1,0,3,0,4,2,0,7,0,5] [8] [] t46583 = true := by
  decide +kernel
def t46582 : CertTree := (.branch false t80245 [(1,t80246),(3,t80247),(6,t80248)])
theorem t46582_ok : checkTreeNode 11 72 9 [1,0,3,0,4,2,0,8,5,7] [] [] t46582 = true := by
  dsimp only [t46582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80245_ok,t80246_ok,t80247_ok,t80248_ok]
  decide +kernel
def t46581 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828f1c831a3082),(1429,p 0x21080a1082)] [])
theorem t46581_ok : checkTreeNode 11 72 9 [1,0,3,0,4,2,8,0,5,7] [] [] t46581 = true := by
  decide +kernel
def t46580 : CertTree := (.conflictDup 3 5 8 10)
theorem t46580_ok : checkTreeNode 11 72 9 [1,0,3,8,4,2,0,0,5,7] [] [] t46580 = true := by
  decide +kernel
def t46579 : CertTree := (.conflictDup 0 3 8 10)
theorem t46579_ok : checkTreeNode 11 72 9 [1,8,3,0,4,2,0,0,5,7] [] [] t46579 = true := by
  decide +kernel
def t46578 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t46578_ok : checkTreeNode 11 72 9 [1,0,3,0,4,2,0,0,5,7] [8] [] t46578 = true := by
  decide +kernel
def t46577 : CertTree := (.branch false t80241 [(1,t80242),(3,t80243),(6,t80244)])
theorem t46577_ok : checkTreeNode 11 72 9 [1,0,3,0,4,2,0,5,8,7] [] [] t46577 = true := by
  dsimp only [t46577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80241_ok,t80242_ok,t80243_ok,t80244_ok]
  decide +kernel
def t46576 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t46576_ok : checkTreeNode 11 72 9 [1,0,3,0,4,2,8,5,0,7] [] [] t46576 = true := by
  decide +kernel
def t46575 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t46575_ok : checkTreeNode 11 72 9 [1,0,3,8,4,2,0,5,0,7] [] [] t46575 = true := by
  decide +kernel
def t46574 : CertTree := (.dual 10005 [(667,p 0x54a4a0a94730a39488e41862083102),(3333,p 0x4a52)] [])
theorem t46574_ok : checkTreeNode 11 72 9 [1,8,3,0,4,2,0,5,0,7] [] [] t46574 = true := by
  decide +kernel
def t46573 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t46573_ok : checkTreeNode 11 72 9 [1,0,3,0,4,2,0,5,0,7] [8] [] t46573 = true := by
  decide +kernel
def t23172 : CertTree := (.branch false t46603 [(1,t46604),(3,t46605),(4,t46606),(7,t46607)])
theorem t23172_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,4,0,7,5] [] [] t23172 = true := by
  dsimp only [t23172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46603_ok,t46604_ok,t46605_ok,t46606_ok,t46607_ok]
  decide +kernel
def t23171 : CertTree := (.dual 5001 [(469,p 0xa94940a49c524c44f1883122082),(156,p 0xa94940a49c524c44b1083122082)] [])
theorem t23171_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,4,7,0,5] [] [] t23171 = true := by
  decide +kernel
def t23170 : CertTree := (.dual 5002 [(80,p 0xaaa520e290614828f1c831e3882),(319,p 0xaaa520e290612828f1c83122082),(532,p 0x2a421010840e1882)] [])
theorem t23170_ok : checkTreeNode 11 72 8 [1,0,3,0,7,2,4,0,0,5] [] [] t23170 = true := by
  decide +kernel
def t23169 : CertTree := (.branch false t46598 [(1,t46599),(4,t46600),(7,t46601),(8,t46602)])
theorem t23169_ok : checkTreeNode 11 72 8 [1,0,3,7,0,2,4,0,0,5] [] [] t23169 = true := by
  dsimp only [t23169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46598_ok,t46599_ok,t46600_ok,t46601_ok,t46602_ok]
  decide +kernel
def t23168 : CertTree := (.dual 8 [(1,p 0x2a89083884187922106),(1,p 0x2a89083884186922106),(1,p 0x5484206922106),(1,p 0x5484205922106)] [])
theorem t23168_ok : checkTreeNode 11 72 8 [1,7,3,0,0,2,4,0,0,5] [] [] t23168 = true := by
  decide +kernel
def t23167 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t23167_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,4,0,0,5] [7] [] t23167 = true := by
  decide +kernel
def t23166 : CertTree := (.branch false t46593 [(1,t46594),(3,t46595),(4,t46596),(7,t46597)])
theorem t23166_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,4,0,5,7] [] [] t23166 = true := by
  dsimp only [t23166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46593_ok,t46594_ok,t46595_ok,t46596_ok,t46597_ok]
  decide +kernel
def t23165 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t23165_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,4,7,5,0] [] [] t23165 = true := by
  decide +kernel
def t23164 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t23164_ok : checkTreeNode 11 72 8 [1,0,3,0,7,2,4,0,5,0] [] [] t23164 = true := by
  decide +kernel
def t23163 : CertTree := (.dual 10001 [(159,p 0x1529492a520e29061e39481ca31e3882),(952,p 0x1529492a520e29061e394818a3122082),(1111,p 0x294a0a1082),(2857,p 0x5294)] [])
theorem t23163_ok : checkTreeNode 11 72 8 [1,0,3,7,0,2,4,0,5,0] [] [] t23163 = true := by
  decide +kernel
def t23162 : CertTree := (.dual 10005 [(233,p 0x1529492a520e29062678e41862083102),(581,p 0x152949264a0e21061e58841842082102),(349,p 0xa94a49321071a2108),(3488,p 0x2a52922108162108)] [])
theorem t23162_ok : checkTreeNode 11 72 8 [1,7,3,0,0,2,4,0,5,0] [] [] t23162 = true := by
  decide +kernel
def t23161 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t23161_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,4,0,5,0] [7] [] t23161 = true := by
  decide +kernel
def t23160 : CertTree := (.branch false t46588 [(1,t46589),(3,t46590),(6,t46591),(7,t46592)])
theorem t23160_ok : checkTreeNode 11 72 8 [1,0,3,0,4,2,0,0,7,5] [] [] t23160 = true := by
  dsimp only [t23160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46588_ok,t46589_ok,t46590_ok,t46591_ok,t46592_ok]
  decide +kernel
def t23159 : CertTree := (.branch false t46583 [(1,t46584),(3,t46585),(6,t46586),(8,t46587)])
theorem t23159_ok : checkTreeNode 11 72 8 [1,0,3,0,4,2,0,7,0,5] [] [] t23159 = true := by
  dsimp only [t23159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46583_ok,t46584_ok,t46585_ok,t46586_ok,t46587_ok]
  decide +kernel
def t23158 : CertTree := (.dual 9998 [(714,p 0xaaa520e290614828f1c831a3082),(1429,p 0x1521080a1082)] [])
theorem t23158_ok : checkTreeNode 11 72 8 [1,0,3,0,4,2,7,0,0,5] [] [] t23158 = true := by
  decide +kernel
def t23157 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t23157_ok : checkTreeNode 11 72 8 [1,0,3,7,4,2,0,0,0,5] [] [] t23157 = true := by
  decide +kernel
def t23156 : CertTree := (.dual 10001 [(417,p 0xaaaa94730939478e41862083102),(208,p 0xaaa992730839478e41862083102),(1250,p 0x5513c73982108),(2500,p 0x264210)] [])
theorem t23156_ok : checkTreeNode 11 72 8 [1,7,3,0,4,2,0,0,0,5] [] [] t23156 = true := by
  decide +kernel
def t23155 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t23155_ok : checkTreeNode 11 72 8 [1,0,3,0,4,2,0,0,0,5] [7] [] t23155 = true := by
  decide +kernel
def t23154 : CertTree := (.branch false t46578 [(1,t46579),(3,t46580),(6,t46581),(7,t46582)])
theorem t23154_ok : checkTreeNode 11 72 8 [1,0,3,0,4,2,0,0,5,7] [] [] t23154 = true := by
  dsimp only [t23154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46578_ok,t46579_ok,t46580_ok,t46581_ok,t46582_ok]
  decide +kernel
def t23153 : CertTree := (.dual 5003 [(76,p 0x15294914a41528e614728f1c831a3082),(303,p 0x15294914a41528e612728f18831a3082),(303,p 0x2a52921ce70e1882)] [])
theorem t23153_ok : checkTreeNode 11 72 8 [1,0,3,0,4,2,0,7,5,0] [] [] t23153 = true := by
  decide +kernel
def t23152 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t23152_ok : checkTreeNode 11 72 8 [1,0,3,0,4,2,7,0,5,0] [] [] t23152 = true := by
  decide +kernel
def t23151 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t23151_ok : checkTreeNode 11 72 8 [1,0,3,7,4,2,0,0,5,0] [] [] t23151 = true := by
  decide +kernel
def t23150 : CertTree := (.dual 9999 [(769,p 0x1529492aa92730939478c41862083102),(513,p 0xa94a4933c739839ca),(1282,p 0xa5284210),(4615,p 0x5294)] [])
theorem t23150_ok : checkTreeNode 11 72 8 [1,7,3,0,4,2,0,0,5,0] [] [] t23150 = true := by
  decide +kernel
def t23149 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t23149_ok : checkTreeNode 11 72 8 [1,0,3,0,4,2,0,0,5,0] [7] [] t23149 = true := by
  decide +kernel
def t23148 : CertTree := (.branch false t46573 [(1,t46574),(3,t46575),(6,t46576),(8,t46577)])
theorem t23148_ok : checkTreeNode 11 72 8 [1,0,3,0,4,2,0,5,0,7] [] [] t23148 = true := by
  dsimp only [t23148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46573_ok,t46574_ok,t46575_ok,t46576_ok,t46577_ok]
  decide +kernel
def t23147 : CertTree := (.dual 9998 [(769,p 0x15294914a41528e614728f18831a3082),(1154,p 0x294a0a1082)] [])
theorem t23147_ok : checkTreeNode 11 72 8 [1,0,3,0,4,2,0,5,7,0] [] [] t23147 = true := by
  decide +kernel
def t23146 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t23146_ok : checkTreeNode 11 72 8 [1,0,3,0,4,2,7,5,0,0] [] [] t23146 = true := by
  decide +kernel
def t23145 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t23145_ok : checkTreeNode 11 72 8 [1,0,3,7,4,2,0,5,0,0] [] [] t23145 = true := by
  decide +kernel
def t23144 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730839468c41862083102),(2500,p 0x5494a439ce),(1667,p 0x2a4a52)] [])
theorem t23144_ok : checkTreeNode 11 72 8 [1,7,3,0,4,2,0,5,0,0] [] [] t23144 = true := by
  decide +kernel
def t23143 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t23143_ok : checkTreeNode 11 72 8 [1,0,3,0,4,2,0,5,0,0] [7] [] t23143 = true := by
  decide +kernel
def t8950 : CertTree := (.branch false t23167 [(1,t23168),(3,t23169),(4,t23170),(7,t23171),(8,t23172)])
theorem t8950_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,4,0,0,5] [] [] t8950 = true := by
  dsimp only [t8950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23167_ok,t23168_ok,t23169_ok,t23170_ok,t23171_ok,t23172_ok]
  decide +kernel
def t8949 : CertTree := (.branch false t23161 [(1,t23162),(3,t23163),(4,t23164),(7,t23165),(9,t23166)])
theorem t8949_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,4,0,5,0] [] [] t8949 = true := by
  dsimp only [t8949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23161_ok,t23162_ok,t23163_ok,t23164_ok,t23165_ok,t23166_ok]
  decide +kernel
def t8948 : CertTree := (.branch false t23155 [(1,t23156),(3,t23157),(6,t23158),(7,t23159),(8,t23160)])
theorem t8948_ok : checkTreeNode 11 72 7 [1,0,3,0,4,2,0,0,0,5] [] [] t8948 = true := by
  dsimp only [t8948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23155_ok,t23156_ok,t23157_ok,t23158_ok,t23159_ok,t23160_ok]
  decide +kernel
def t8947 : CertTree := (.branch false t23149 [(1,t23150),(3,t23151),(6,t23152),(7,t23153),(9,t23154)])
theorem t8947_ok : checkTreeNode 11 72 7 [1,0,3,0,4,2,0,0,5,0] [] [] t8947 = true := by
  dsimp only [t8947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23149_ok,t23150_ok,t23151_ok,t23152_ok,t23153_ok,t23154_ok]
  decide +kernel
def t8946 : CertTree := (.branch false t23143 [(1,t23144),(3,t23145),(6,t23146),(8,t23147),(9,t23148)])
theorem t8946_ok : checkTreeNode 11 72 7 [1,0,3,0,4,2,0,5,0,0] [] [] t8946 = true := by
  dsimp only [t8946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23143_ok,t23144_ok,t23145_ok,t23146_ok,t23147_ok,t23148_ok]
  decide +kernel
def t2712 : CertTree := (.advance 5 7 t8950)
theorem t2712_ok : checkTreeNode 11 72 6 [1,0,3,0,0,2,4,0,0,5] [] [] t2712 = true := by
  dsimp only [t2712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8950_ok]
  decide +kernel
def t2711 : CertTree := (.advance 5 7 t8949)
theorem t2711_ok : checkTreeNode 11 72 6 [1,0,3,0,0,2,4,0,5,0] [] [] t2711 = true := by
  dsimp only [t2711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8949_ok]
  decide +kernel
def t2710 : CertTree := (.dual 10000 [(714,p 0x2aa94940a49c524c44f1c83122082),(1429,p 0x2a525234910830e1882),(1428,p 0x2a4a52)] [])
theorem t2710_ok : checkTreeNode 11 72 6 [1,0,3,0,0,2,4,5,0,0] [] [] t2710 = true := by
  decide +kernel
def t2709 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t2709_ok : checkTreeNode 11 72 6 [1,0,3,0,5,2,4,0,0,0] [] [] t2709 = true := by
  decide +kernel
def t2708 : CertTree := (.dual 8 [(1,p 0x2aaaa520e25061e394818a3122082),(1,p 0x1525290a1082)] [])
theorem t2708_ok : checkTreeNode 11 72 6 [1,0,3,5,0,2,4,0,0,0] [] [] t2708 = true := by
  decide +kernel
def t2707 : CertTree := (.conflictDup 0 2 5 7)
theorem t2707_ok : checkTreeNode 11 72 6 [1,5,3,0,0,2,4,0,0,0] [] [] t2707 = true := by
  decide +kernel
def t2706 : CertTree := (.dual 30 [(1,p 0x55554a41c520c44f1883162882),(2,p 0x55554a41c420c3cd1483122082),(2,p 0x2aa94840d14840e1882),(1,p 0xa94948b10840a1082),(9,p 0x5294)] [])
theorem t2706_ok : checkTreeNode 11 72 6 [1,0,3,0,0,2,4,0,0,0] [5] [] t2706 = true := by
  decide +kernel
def t2705 : CertTree := (.advance 4 6 t8948)
theorem t2705_ok : checkTreeNode 11 72 6 [1,0,3,0,4,2,0,0,0,5] [] [] t2705 = true := by
  dsimp only [t2705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8948_ok]
  decide +kernel
def t2704 : CertTree := (.advance 4 6 t8947)
theorem t2704_ok : checkTreeNode 11 72 6 [1,0,3,0,4,2,0,0,5,0] [] [] t2704 = true := by
  dsimp only [t2704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8947_ok]
  decide +kernel
def t2703 : CertTree := (.advance 4 6 t8946)
theorem t2703_ok : checkTreeNode 11 72 6 [1,0,3,0,4,2,0,5,0,0] [] [] t2703 = true := by
  dsimp only [t2703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8946_ok]
  decide +kernel
def t2702 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t2702_ok : checkTreeNode 11 72 6 [1,0,3,0,4,2,5,0,0,0] [] [] t2702 = true := by
  decide +kernel
def t2701 : CertTree := (.dual 30 [(1,p 0x1555554a39841ca1ce4162882),(2,p 0xaaaaaa41cc1ce5122082),(2,p 0x55554f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t2701_ok : checkTreeNode 11 72 6 [1,0,3,5,4,2,0,0,0,0] [] [] t2701 = true := by
  decide +kernel
def t2700 : CertTree := (.conflictDup 0 2 4 6)
theorem t2700_ok : checkTreeNode 11 72 6 [1,5,3,0,4,2,0,0,0,0] [] [] t2700 = true := by
  decide +kernel
def t2699 : CertTree := (.dual 30 [(1,p 0x55555528e610728f1883162882),(2,p 0x55555520e60e728d1483122082),(2,p 0xaaaa9e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t2699_ok : checkTreeNode 11 72 6 [1,0,3,0,4,2,0,0,0,0] [5] [] t2699 = true := by
  decide +kernel
def t567 : CertTree := (.branch false t2706 [(1,t2707),(3,t2708),(4,t2709),(7,t2710),(8,t2711),(9,t2712)])
theorem t567_ok : checkTreeNode 11 72 5 [1,0,3,0,0,2,4,0,0,0] [] [] t567 = true := by
  dsimp only [t567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2706_ok,t2707_ok,t2708_ok,t2709_ok,t2710_ok,t2711_ok,t2712_ok]
  decide +kernel
def t566 : CertTree := (.branch false t2699 [(1,t2700),(3,t2701),(6,t2702),(7,t2703),(8,t2704),(9,t2705)])
theorem t566_ok : checkTreeNode 11 72 5 [1,0,3,0,4,2,0,0,0,0] [] [] t566 = true := by
  dsimp only [t566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2699_ok,t2700_ok,t2701_ok,t2702_ok,t2703_ok,t2704_ok,t2705_ok]
  decide +kernel
end Pure11L72
