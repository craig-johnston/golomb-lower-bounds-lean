import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230221 : CertTree := (.conflictDup 1 4 7 10)
theorem t230221_ok : checkTreeNode 11 72 18 [3,6,1,17,2,12,4,11,8,5] [] [] t230221 = true := by
  decide +kernel
def t230220 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230220_ok : checkTreeNode 11 72 18 [3,6,1,0,2,12,4,11,8,5] [17] [] t230220 = true := by
  decide +kernel
def t229590 : CertTree := (.branch false t230220 [(3,t230221)])
theorem t229590_ok : checkTreeNode 11 72 17 [3,6,1,0,2,12,4,11,8,5] [] [] t229590 = true := by
  dsimp only [t229590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230220_ok,t230221_ok]
  decide +kernel
def t227965 : CertTree := (.conflictDup 3 5 7 9)
theorem t227965_ok : checkTreeNode 11 72 16 [3,7,1,15,2,12,6,13,4,5] [] [] t227965 = true := by
  decide +kernel
def t227964 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227964_ok : checkTreeNode 11 72 16 [3,7,1,0,2,12,6,13,4,5] [15] [] t227964 = true := by
  decide +kernel
def t227963 : CertTree := (.advance 5 7 t229590)
theorem t227963_ok : checkTreeNode 11 72 16 [3,6,1,0,2,12,4,11,8,5] [] [] t227963 = true := by
  dsimp only [t227963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229590_ok]
  decide +kernel
def t224818 : CertTree := (.branch false t227964 [(3,t227965)])
theorem t224818_ok : checkTreeNode 11 72 15 [3,7,1,0,2,12,6,13,4,5] [] [] t224818 = true := by
  dsimp only [t224818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227964_ok,t227965_ok]
  decide +kernel
def t224817 : CertTree := (.advance 6 8 t227963)
theorem t224817_ok : checkTreeNode 11 72 15 [3,6,1,0,2,12,4,11,8,5] [] [] t224817 = true := by
  dsimp only [t224817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227963_ok]
  decide +kernel
def t217781 : CertTree := (.conflictDup 4 7 7 10)
theorem t217781_ok : checkTreeNode 11 72 14 [3,7,1,0,2,13,6,12,4,5] [] [] t217781 = true := by
  decide +kernel
def t217780 : CertTree := (.conflictDup 1 4 7 10)
theorem t217780_ok : checkTreeNode 11 72 14 [3,7,1,13,2,0,6,12,4,5] [] [] t217780 = true := by
  decide +kernel
def t217779 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t217779_ok : checkTreeNode 11 72 14 [3,7,1,0,2,0,6,12,4,5] [13] [] t217779 = true := by
  decide +kernel
def t217778 : CertTree := (.advance 4 6 t224818)
theorem t217778_ok : checkTreeNode 11 72 14 [3,7,1,0,2,12,6,13,4,5] [] [] t217778 = true := by
  dsimp only [t217778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224818_ok]
  decide +kernel
def t217777 : CertTree := (.conflictDup 2 4 4 6)
theorem t217777_ok : checkTreeNode 11 72 14 [3,7,1,13,2,12,6,0,4,5] [] [] t217777 = true := by
  decide +kernel
def t217776 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t217776_ok : checkTreeNode 11 72 14 [3,7,1,0,2,12,6,0,4,5] [13] [] t217776 = true := by
  decide +kernel
def t217775 : CertTree := (.advance 4 6 t224817)
theorem t217775_ok : checkTreeNode 11 72 14 [3,6,1,0,2,12,4,11,8,5] [] [] t217775 = true := by
  dsimp only [t217775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224817_ok]
  decide +kernel
def t203374 : CertTree := (.branch false t217779 [(3,t217780),(5,t217781)])
theorem t203374_ok : checkTreeNode 11 72 13 [3,7,1,0,2,0,6,12,4,5] [] [] t203374 = true := by
  dsimp only [t203374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217779_ok,t217780_ok,t217781_ok]
  decide +kernel
def t203373 : CertTree := (.branch false t217776 [(3,t217777),(7,t217778)])
theorem t203373_ok : checkTreeNode 11 72 13 [3,7,1,0,2,12,6,0,4,5] [] [] t203373 = true := by
  dsimp only [t203373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217776_ok,t217777_ok,t217778_ok]
  decide +kernel
def t203372 : CertTree := (.dual 4 [(1,p 0x1521071e398a)] [])
theorem t203372_ok : checkTreeNode 11 72 13 [3,7,1,12,2,0,6,0,4,5] [] [] t203372 = true := by
  decide +kernel
def t203371 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t203371_ok : checkTreeNode 11 72 13 [3,7,1,0,2,0,6,0,4,5] [12] [] t203371 = true := by
  decide +kernel
def t203370 : CertTree := (.advance 8 10 t217775)
theorem t203370_ok : checkTreeNode 11 72 13 [3,6,1,0,2,12,4,11,8,5] [] [] t203370 = true := by
  dsimp only [t203370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217775_ok]
  decide +kernel
def t203369 : CertTree := (.conflictDup 2 4 8 10)
theorem t203369_ok : checkTreeNode 11 72 13 [3,6,1,12,2,0,4,11,8,5] [] [] t203369 = true := by
  decide +kernel
def t203368 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203368_ok : checkTreeNode 11 72 13 [3,6,1,0,2,0,4,11,8,5] [12] [] t203368 = true := by
  decide +kernel
def t177311 : CertTree := (.branch false t203371 [(3,t203372),(5,t203373),(7,t203374)])
theorem t177311_ok : checkTreeNode 11 72 12 [3,7,1,0,2,0,6,0,4,5] [] [] t177311 = true := by
  dsimp only [t177311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203371_ok,t203372_ok,t203373_ok,t203374_ok]
  decide +kernel
def t177310 : CertTree := (.branch false t203368 [(3,t203369),(5,t203370)])
theorem t177310_ok : checkTreeNode 11 72 12 [3,6,1,0,2,0,4,11,8,5] [] [] t177310 = true := by
  dsimp only [t177310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203368_ok,t203369_ok,t203370_ok]
  decide +kernel
def t177309 : CertTree := (.conflictDup 4 6 8 10)
theorem t177309_ok : checkTreeNode 11 72 12 [3,6,1,0,2,11,4,0,8,5] [] [] t177309 = true := by
  decide +kernel
def t177308 : CertTree := (.conflictDup 3 5 8 10)
theorem t177308_ok : checkTreeNode 11 72 12 [3,6,1,11,2,0,4,0,8,5] [] [] t177308 = true := by
  decide +kernel
def t177307 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t177307_ok : checkTreeNode 11 72 12 [3,6,1,0,2,0,4,0,8,5] [11] [] t177307 = true := by
  decide +kernel
def t142948 : CertTree := (.advance 0 3 t177311)
theorem t142948_ok : checkTreeNode 11 72 11 [3,7,1,0,2,0,6,0,4,5] [] [] t142948 = true := by
  dsimp only [t142948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177311_ok]
  decide +kernel
def t142947 : CertTree := (.conflictDup 5 7 7 10)
theorem t142947_ok : checkTreeNode 11 72 11 [3,0,1,0,2,6,10,7,4,5] [] [] t142947 = true := by
  decide +kernel
def t142946 : CertTree := (.conflictDup 2 4 7 9)
theorem t142946_ok : checkTreeNode 11 72 11 [3,0,1,10,2,6,0,7,4,5] [] [] t142946 = true := by
  decide +kernel
def t142945 : CertTree := (.conflictDup 1 3 7 9)
theorem t142945_ok : checkTreeNode 11 72 11 [3,10,1,0,2,6,0,7,4,5] [] [] t142945 = true := by
  decide +kernel
def t142944 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t142944_ok : checkTreeNode 11 72 11 [3,0,1,0,2,6,0,7,4,5] [10] [] t142944 = true := by
  decide +kernel
def t142943 : CertTree := (.branch false t177307 [(3,t177308),(5,t177309),(7,t177310)])
theorem t142943_ok : checkTreeNode 11 72 11 [3,6,1,0,2,0,4,0,8,5] [] [] t142943 = true := by
  dsimp only [t142943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177307_ok,t177308_ok,t177309_ok,t177310_ok]
  decide +kernel
def t103490 : CertTree := (.advance 0 2 t142948)
theorem t103490_ok : checkTreeNode 11 72 10 [3,7,1,0,2,0,6,0,4,5] [] [] t103490 = true := by
  dsimp only [t103490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142948_ok]
  decide +kernel
def t103489 : CertTree := (.branch false t142944 [(1,t142945),(3,t142946),(6,t142947)])
theorem t103489_ok : checkTreeNode 11 72 10 [3,0,1,0,2,6,0,7,4,5] [] [] t103489 = true := by
  dsimp only [t103489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142944_ok,t142945_ok,t142946_ok,t142947_ok]
  decide +kernel
def t103488 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t103488_ok : checkTreeNode 11 72 10 [3,0,1,0,2,5,9,8,4,6] [] [] t103488 = true := by
  decide +kernel
def t103487 : CertTree := (.conflictDup 2 4 8 10)
theorem t103487_ok : checkTreeNode 11 72 10 [3,0,1,9,2,5,0,8,4,6] [] [] t103487 = true := by
  decide +kernel
def t103486 : CertTree := (.conflictDup 1 3 8 10)
theorem t103486_ok : checkTreeNode 11 72 10 [3,9,1,0,2,5,0,8,4,6] [] [] t103486 = true := by
  decide +kernel
def t103485 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103485_ok : checkTreeNode 11 72 10 [3,0,1,0,2,5,0,8,4,6] [9] [] t103485 = true := by
  decide +kernel
def t103484 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t103484_ok : checkTreeNode 11 72 10 [3,0,1,0,2,6,9,4,7,5] [] [] t103484 = true := by
  decide +kernel
def t103483 : CertTree := (.conflictDup 2 5 8 10)
theorem t103483_ok : checkTreeNode 11 72 10 [3,0,1,9,2,6,0,4,7,5] [] [] t103483 = true := by
  decide +kernel
def t103482 : CertTree := (.conflictDup 0 2 8 10)
theorem t103482_ok : checkTreeNode 11 72 10 [3,9,1,0,2,6,0,4,7,5] [] [] t103482 = true := by
  decide +kernel
def t103481 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103481_ok : checkTreeNode 11 72 10 [3,0,1,0,2,6,0,4,7,5] [9] [] t103481 = true := by
  decide +kernel
def t103480 : CertTree := (.advance 0 3 t142943)
theorem t103480_ok : checkTreeNode 11 72 10 [3,6,1,0,2,0,4,0,8,5] [] [] t103480 = true := by
  dsimp only [t103480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142943_ok]
  decide +kernel
def t103479 : CertTree := (.conflictDup 4 7 7 9)
theorem t103479_ok : checkTreeNode 11 72 10 [3,0,1,0,2,4,9,8,7,5] [] [] t103479 = true := by
  decide +kernel
def t103478 : CertTree := (.conflictDup 2 5 8 10)
theorem t103478_ok : checkTreeNode 11 72 10 [3,0,1,9,2,4,0,8,7,5] [] [] t103478 = true := by
  decide +kernel
def t103477 : CertTree := (.conflictDup 0 2 8 10)
theorem t103477_ok : checkTreeNode 11 72 10 [3,9,1,0,2,4,0,8,7,5] [] [] t103477 = true := by
  decide +kernel
def t103476 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103476_ok : checkTreeNode 11 72 10 [3,0,1,0,2,4,0,8,7,5] [9] [] t103476 = true := by
  decide +kernel
def t64316 : CertTree := (.advance 8 10 t103490)
theorem t64316_ok : checkTreeNode 11 72 9 [3,7,1,0,2,0,6,0,4,5] [] [] t64316 = true := by
  dsimp only [t64316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103490_ok]
  decide +kernel
def t64315 : CertTree := (.advance 8 10 t103489)
theorem t64315_ok : checkTreeNode 11 72 9 [3,0,1,0,2,6,0,7,4,5] [] [] t64315 = true := by
  dsimp only [t64315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103489_ok]
  decide +kernel
def t64314 : CertTree := (.branch false t103485 [(1,t103486),(3,t103487),(6,t103488)])
theorem t64314_ok : checkTreeNode 11 72 9 [3,0,1,0,2,5,0,8,4,6] [] [] t64314 = true := by
  dsimp only [t64314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103485_ok,t103486_ok,t103487_ok,t103488_ok]
  decide +kernel
def t64313 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t64313_ok : checkTreeNode 11 72 9 [3,0,1,0,2,5,8,0,4,6] [] [] t64313 = true := by
  decide +kernel
def t64312 : CertTree := (.conflictDup 3 5 8 10)
theorem t64312_ok : checkTreeNode 11 72 9 [3,0,1,8,2,5,0,0,4,6] [] [] t64312 = true := by
  decide +kernel
def t64311 : CertTree := (.dual 9999 [(588,p 0x2a990730839468c41862082902),(3530,p 0x44739c2108),(2353,p 0x2239ce)] [])
theorem t64311_ok : checkTreeNode 11 72 9 [3,8,1,0,2,5,0,0,4,6] [] [] t64311 = true := by
  decide +kernel
def t64310 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64310_ok : checkTreeNode 11 72 9 [3,0,1,0,2,5,0,0,4,6] [8] [] t64310 = true := by
  decide +kernel
def t64309 : CertTree := (.conflictDup 5 7 7 10)
theorem t64309_ok : checkTreeNode 11 72 9 [3,0,1,0,2,7,8,4,6,5] [] [] t64309 = true := by
  decide +kernel
def t64308 : CertTree := (.conflictDup 2 5 8 10)
theorem t64308_ok : checkTreeNode 11 72 9 [3,0,1,8,2,7,0,4,6,5] [] [] t64308 = true := by
  decide +kernel
def t64307 : CertTree := (.conflictDup 0 2 8 10)
theorem t64307_ok : checkTreeNode 11 72 9 [3,8,1,0,2,7,0,4,6,5] [] [] t64307 = true := by
  decide +kernel
def t64306 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64306_ok : checkTreeNode 11 72 9 [3,0,1,0,2,7,0,4,6,5] [8] [] t64306 = true := by
  decide +kernel
def t64305 : CertTree := (.branch false t103481 [(1,t103482),(3,t103483),(6,t103484)])
theorem t64305_ok : checkTreeNode 11 72 9 [3,0,1,0,2,6,0,4,7,5] [] [] t64305 = true := by
  dsimp only [t64305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103481_ok,t103482_ok,t103483_ok,t103484_ok]
  decide +kernel
def t64304 : CertTree := (.dual 4 [(1,p 0x44d18c5162906),(1,p 0x89a318a)] [])
theorem t64304_ok : checkTreeNode 11 72 9 [3,6,1,0,2,0,0,4,8,5] [] [] t64304 = true := by
  decide +kernel
def t64303 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831468a41852082902),(2,p 0x94a4318c),(1,p 0x4a52)] [])
theorem t64303_ok : checkTreeNode 11 72 9 [3,6,1,0,2,0,8,4,0,5] [] [] t64303 = true := by
  decide +kernel
def t64302 : CertTree := (.conflictDup 0 3 4 6)
theorem t64302_ok : checkTreeNode 11 72 9 [3,6,1,0,2,8,0,4,0,5] [] [] t64302 = true := by
  decide +kernel
def t64301 : CertTree := (.conflictDup 0 3 3 5)
theorem t64301_ok : checkTreeNode 11 72 9 [3,6,1,8,2,0,0,4,0,5] [] [] t64301 = true := by
  decide +kernel
def t64300 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t64300_ok : checkTreeNode 11 72 9 [3,6,1,0,2,0,0,4,0,5] [8] [] t64300 = true := by
  decide +kernel
def t64299 : CertTree := (.advance 0 2 t103480)
theorem t64299_ok : checkTreeNode 11 72 9 [3,6,1,0,2,0,4,0,8,5] [] [] t64299 = true := by
  dsimp only [t64299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103480_ok]
  decide +kernel
def t64298 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831468a41852082902),(2,p 0x94a4318c),(1,p 0x4a52)] [])
theorem t64298_ok : checkTreeNode 11 72 9 [3,6,1,0,2,0,4,8,0,5] [] [] t64298 = true := by
  decide +kernel
def t64297 : CertTree := (.conflictDup 0 3 4 6)
theorem t64297_ok : checkTreeNode 11 72 9 [3,6,1,0,2,8,4,0,0,5] [] [] t64297 = true := by
  decide +kernel
def t64296 : CertTree := (.conflictDup 0 3 3 5)
theorem t64296_ok : checkTreeNode 11 72 9 [3,6,1,8,2,0,4,0,0,5] [] [] t64296 = true := by
  decide +kernel
def t64295 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t64295_ok : checkTreeNode 11 72 9 [3,6,1,0,2,0,4,0,0,5] [8] [] t64295 = true := by
  decide +kernel
def t64294 : CertTree := (.branch false t103476 [(1,t103477),(3,t103478),(6,t103479)])
theorem t64294_ok : checkTreeNode 11 72 9 [3,0,1,0,2,4,0,8,7,5] [] [] t64294 = true := by
  dsimp only [t64294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103476_ok,t103477_ok,t103478_ok,t103479_ok]
  decide +kernel
def t64293 : CertTree := (.conflictDup 5 7 8 10)
theorem t64293_ok : checkTreeNode 11 72 9 [3,0,1,0,2,4,8,0,7,5] [] [] t64293 = true := by
  decide +kernel
def t64292 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t64292_ok : checkTreeNode 11 72 9 [3,0,1,8,2,4,0,0,7,5] [] [] t64292 = true := by
  decide +kernel
def t64291 : CertTree := (.conflictDup 0 3 8 10)
theorem t64291_ok : checkTreeNode 11 72 9 [3,8,1,0,2,4,0,0,7,5] [] [] t64291 = true := by
  decide +kernel
def t64290 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64290_ok : checkTreeNode 11 72 9 [3,0,1,0,2,4,0,0,7,5] [8] [] t64290 = true := by
  decide +kernel
def t33314 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t33314_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,7,6,4,5] [] [] t33314 = true := by
  decide +kernel
def t33313 : CertTree := (.conflictDup 4 6 8 10)
theorem t33313_ok : checkTreeNode 11 72 8 [3,0,1,0,2,7,0,6,4,5] [] [] t33313 = true := by
  decide +kernel
def t33312 : CertTree := (.conflictDup 3 5 8 10)
theorem t33312_ok : checkTreeNode 11 72 8 [3,0,1,7,2,0,0,6,4,5] [] [] t33312 = true := by
  decide +kernel
def t33311 : CertTree := (.conflictDup 0 2 7 9)
theorem t33311_ok : checkTreeNode 11 72 8 [3,7,1,0,2,0,0,6,4,5] [] [] t33311 = true := by
  decide +kernel
def t33310 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33310_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,0,6,4,5] [7] [] t33310 = true := by
  decide +kernel
def t33309 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t33309_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,6,7,4,5] [] [] t33309 = true := by
  decide +kernel
def t33308 : CertTree := (.conflictDup 4 6 8 10)
theorem t33308_ok : checkTreeNode 11 72 8 [3,0,1,0,2,7,6,0,4,5] [] [] t33308 = true := by
  decide +kernel
def t33307 : CertTree := (.conflictDup 3 5 8 10)
theorem t33307_ok : checkTreeNode 11 72 8 [3,0,1,7,2,0,6,0,4,5] [] [] t33307 = true := by
  decide +kernel
def t33306 : CertTree := (.advance 1 3 t64316)
theorem t33306_ok : checkTreeNode 11 72 8 [3,7,1,0,2,0,6,0,4,5] [] [] t33306 = true := by
  dsimp only [t33306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64316_ok]
  decide +kernel
def t33305 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33305_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,6,0,4,5] [7] [] t33305 = true := by
  decide +kernel
def t33304 : CertTree := (.advance 4 6 t64315)
theorem t33304_ok : checkTreeNode 11 72 8 [3,0,1,0,2,6,0,7,4,5] [] [] t33304 = true := by
  dsimp only [t33304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64315_ok]
  decide +kernel
def t33303 : CertTree := (.dual 13 [(1,p 0x2a520e290614828f1c831a2882),(1,p 0x21080e1882)] [])
theorem t33303_ok : checkTreeNode 11 72 8 [3,0,1,0,2,6,7,0,4,5] [] [] t33303 = true := by
  decide +kernel
def t33302 : CertTree := (.conflictDup 3 5 8 10)
theorem t33302_ok : checkTreeNode 11 72 8 [3,0,1,7,2,6,0,0,4,5] [] [] t33302 = true := by
  decide +kernel
def t33301 : CertTree := (.conflictDup 1 3 4 6)
theorem t33301_ok : checkTreeNode 11 72 8 [3,7,1,0,2,6,0,0,4,5] [] [] t33301 = true := by
  decide +kernel
def t33300 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t33300_ok : checkTreeNode 11 72 8 [3,0,1,0,2,6,0,0,4,5] [7] [] t33300 = true := by
  decide +kernel
def t33299 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t33299_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,7,5,4,6] [] [] t33299 = true := by
  decide +kernel
def t33298 : CertTree := (.conflictDup 4 6 7 9)
theorem t33298_ok : checkTreeNode 11 72 8 [3,0,1,0,2,7,0,5,4,6] [] [] t33298 = true := by
  decide +kernel
def t33297 : CertTree := (.conflictDup 2 5 8 10)
theorem t33297_ok : checkTreeNode 11 72 8 [3,0,1,7,2,0,0,5,4,6] [] [] t33297 = true := by
  decide +kernel
def t33296 : CertTree := (.conflictDup 0 2 8 10)
theorem t33296_ok : checkTreeNode 11 72 8 [3,7,1,0,2,0,0,5,4,6] [] [] t33296 = true := by
  decide +kernel
def t33295 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33295_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,0,5,4,6] [7] [] t33295 = true := by
  decide +kernel
def t33294 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t33294_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,5,7,4,6] [] [] t33294 = true := by
  decide +kernel
def t33293 : CertTree := (.dual 10000 [(714,p 0x2a520e290612828f1c83162882),(715,p 0x990838910830e1882),(357,p 0xe1882)] [])
theorem t33293_ok : checkTreeNode 11 72 8 [3,0,1,0,2,7,5,0,4,6] [] [] t33293 = true := by
  decide +kernel
def t33292 : CertTree := (.conflictDup 2 5 8 10)
theorem t33292_ok : checkTreeNode 11 72 8 [3,0,1,7,2,0,5,0,4,6] [] [] t33292 = true := by
  decide +kernel
def t33291 : CertTree := (.conflictDup 0 2 8 10)
theorem t33291_ok : checkTreeNode 11 72 8 [3,7,1,0,2,0,5,0,4,6] [] [] t33291 = true := by
  decide +kernel
def t33290 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33290_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,5,0,4,6] [7] [] t33290 = true := by
  decide +kernel
def t33289 : CertTree := (.branch false t64310 [(1,t64311),(3,t64312),(6,t64313),(7,t64314)])
theorem t33289_ok : checkTreeNode 11 72 8 [3,0,1,0,2,5,0,0,4,6] [] [] t33289 = true := by
  dsimp only [t33289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64310_ok,t64311_ok,t64312_ok,t64313_ok,t64314_ok]
  decide +kernel
def t33288 : CertTree := (.conflictDup 6 8 8 10)
theorem t33288_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,7,4,6,5] [] [] t33288 = true := by
  decide +kernel
def t33287 : CertTree := (.branch false t64306 [(1,t64307),(3,t64308),(6,t64309)])
theorem t33287_ok : checkTreeNode 11 72 8 [3,0,1,0,2,7,0,4,6,5] [] [] t33287 = true := by
  dsimp only [t33287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64306_ok,t64307_ok,t64308_ok,t64309_ok]
  decide +kernel
def t33286 : CertTree := (.conflictDup 2 5 7 9)
theorem t33286_ok : checkTreeNode 11 72 8 [3,0,1,7,2,0,0,4,6,5] [] [] t33286 = true := by
  decide +kernel
def t33285 : CertTree := (.conflictDup 0 3 8 10)
theorem t33285_ok : checkTreeNode 11 72 8 [3,7,1,0,2,0,0,4,6,5] [] [] t33285 = true := by
  decide +kernel
def t33284 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33284_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,0,4,6,5] [7] [] t33284 = true := by
  decide +kernel
def t33283 : CertTree := (.advance 4 6 t64305)
theorem t33283_ok : checkTreeNode 11 72 8 [3,0,1,0,2,6,0,4,7,5] [] [] t33283 = true := by
  dsimp only [t33283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64305_ok]
  decide +kernel
def t33282 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t33282_ok : checkTreeNode 11 72 8 [3,0,1,0,2,6,7,4,0,5] [] [] t33282 = true := by
  decide +kernel
def t33281 : CertTree := (.conflictDup 2 4 4 6)
theorem t33281_ok : checkTreeNode 11 72 8 [3,0,1,7,2,6,0,4,0,5] [] [] t33281 = true := by
  decide +kernel
def t33280 : CertTree := (.conflictDup 1 3 4 6)
theorem t33280_ok : checkTreeNode 11 72 8 [3,7,1,0,2,6,0,4,0,5] [] [] t33280 = true := by
  decide +kernel
def t33279 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33279_ok : checkTreeNode 11 72 8 [3,0,1,0,2,6,0,4,0,5] [7] [] t33279 = true := by
  decide +kernel
def t33278 : CertTree := (.branch false t64300 [(3,t64301),(5,t64302),(6,t64303),(8,t64304)])
theorem t33278_ok : checkTreeNode 11 72 8 [3,6,1,0,2,0,0,4,0,5] [] [] t33278 = true := by
  dsimp only [t33278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64300_ok,t64301_ok,t64302_ok,t64303_ok,t64304_ok]
  decide +kernel
def t33277 : CertTree := (.conflictDup 6 8 8 10)
theorem t33277_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,7,4,5,6] [] [] t33277 = true := by
  decide +kernel
def t33276 : CertTree := (.conflictDup 4 6 7 9)
theorem t33276_ok : checkTreeNode 11 72 8 [3,0,1,0,2,7,0,4,5,6] [] [] t33276 = true := by
  decide +kernel
def t33275 : CertTree := (.conflictDup 3 5 7 9)
theorem t33275_ok : checkTreeNode 11 72 8 [3,0,1,7,2,0,0,4,5,6] [] [] t33275 = true := by
  decide +kernel
def t33274 : CertTree := (.conflictDup 0 3 8 10)
theorem t33274_ok : checkTreeNode 11 72 8 [3,7,1,0,2,0,0,4,5,6] [] [] t33274 = true := by
  decide +kernel
def t33273 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33273_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,0,4,5,6] [7] [] t33273 = true := by
  decide +kernel
def t33272 : CertTree := (.conflictDup 6 8 8 10)
theorem t33272_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,4,7,6,5] [] [] t33272 = true := by
  decide +kernel
def t33271 : CertTree := (.conflictDup 5 7 8 10)
theorem t33271_ok : checkTreeNode 11 72 8 [3,0,1,0,2,7,4,0,6,5] [] [] t33271 = true := by
  decide +kernel
def t33270 : CertTree := (.dual 10000 [(833,p 0x2a520e44731439881cc3162882),(417,p 0x2a520e3c7314318818c3162882),(1667,p 0x4210)] [])
theorem t33270_ok : checkTreeNode 11 72 8 [3,0,1,7,2,0,4,0,6,5] [] [] t33270 = true := by
  decide +kernel
def t33269 : CertTree := (.conflictDup 0 3 8 10)
theorem t33269_ok : checkTreeNode 11 72 8 [3,7,1,0,2,0,4,0,6,5] [] [] t33269 = true := by
  decide +kernel
def t33268 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33268_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,4,0,6,5] [7] [] t33268 = true := by
  decide +kernel
def t33267 : CertTree := (.branch false t64295 [(3,t64296),(5,t64297),(7,t64298),(8,t64299)])
theorem t33267_ok : checkTreeNode 11 72 8 [3,6,1,0,2,0,4,0,0,5] [] [] t33267 = true := by
  dsimp only [t33267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64295_ok,t64296_ok,t64297_ok,t64298_ok,t64299_ok]
  decide +kernel
def t33266 : CertTree := (.conflictDup 6 8 8 10)
theorem t33266_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,4,7,5,6] [] [] t33266 = true := by
  decide +kernel
def t33265 : CertTree := (.conflictDup 5 7 8 10)
theorem t33265_ok : checkTreeNode 11 72 8 [3,0,1,0,2,7,4,0,5,6] [] [] t33265 = true := by
  decide +kernel
def t33264 : CertTree := (.dual 10000 [(833,p 0x2a520e44731439881cc3162882),(417,p 0x2a520e3c7314318818c3162882),(1667,p 0x4210)] [])
theorem t33264_ok : checkTreeNode 11 72 8 [3,0,1,7,2,0,4,0,5,6] [] [] t33264 = true := by
  decide +kernel
def t33263 : CertTree := (.conflictDup 0 3 8 10)
theorem t33263_ok : checkTreeNode 11 72 8 [3,7,1,0,2,0,4,0,5,6] [] [] t33263 = true := by
  decide +kernel
def t33262 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33262_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,4,0,5,6] [7] [] t33262 = true := by
  decide +kernel
def t33261 : CertTree := (.branch false t64290 [(1,t64291),(3,t64292),(6,t64293),(7,t64294)])
theorem t33261_ok : checkTreeNode 11 72 8 [3,0,1,0,2,4,0,0,7,5] [] [] t33261 = true := by
  dsimp only [t33261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64290_ok,t64291_ok,t64292_ok,t64293_ok,t64294_ok]
  decide +kernel
def t33260 : CertTree := (.dual 9998 [(714,p 0xa94941528e614728f1c831a3082),(1429,p 0x94a41884)] [])
theorem t33260_ok : checkTreeNode 11 72 8 [3,0,1,0,2,4,0,7,0,5] [] [] t33260 = true := by
  decide +kernel
def t33259 : CertTree := (.dual 10000 [(714,p 0xaaa520e290614828f1c831a3082),(715,p 0x1525080e1882)] [])
theorem t33259_ok : checkTreeNode 11 72 8 [3,0,1,0,2,4,7,0,0,5] [] [] t33259 = true := by
  decide +kernel
def t33258 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33258_ok : checkTreeNode 11 72 8 [3,0,1,7,2,4,0,0,0,5] [] [] t33258 = true := by
  decide +kernel
def t33257 : CertTree := (.dual 9997 [(714,p 0xaaaa92730939478e41862083102),(2857,p 0x264210)] [])
theorem t33257_ok : checkTreeNode 11 72 8 [3,7,1,0,2,4,0,0,0,5] [] [] t33257 = true := by
  decide +kernel
def t33256 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33256_ok : checkTreeNode 11 72 8 [3,0,1,0,2,4,0,0,0,5] [7] [] t33256 = true := by
  decide +kernel
def t14414 : CertTree := (.branch false t33310 [(1,t33311),(3,t33312),(5,t33313),(6,t33314)])
theorem t14414_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,0,6,4,5] [] [] t14414 = true := by
  dsimp only [t14414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33310_ok,t33311_ok,t33312_ok,t33313_ok,t33314_ok]
  decide +kernel
def t14413 : CertTree := (.branch false t33305 [(1,t33306),(3,t33307),(5,t33308),(7,t33309)])
theorem t14413_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,6,0,4,5] [] [] t14413 = true := by
  dsimp only [t14413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33305_ok,t33306_ok,t33307_ok,t33308_ok,t33309_ok]
  decide +kernel
def t14412 : CertTree := (.branch false t33300 [(1,t33301),(3,t33302),(6,t33303),(7,t33304)])
theorem t14412_ok : checkTreeNode 11 72 7 [3,0,1,0,2,6,0,0,4,5] [] [] t14412 = true := by
  dsimp only [t14412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33300_ok,t33301_ok,t33302_ok,t33303_ok,t33304_ok]
  decide +kernel
def t14411 : CertTree := (.conflictDup 2 5 8 10)
theorem t14411_ok : checkTreeNode 11 72 7 [3,0,1,6,2,0,0,0,4,5] [] [] t14411 = true := by
  decide +kernel
def t14410 : CertTree := (.conflictDup 0 2 8 10)
theorem t14410_ok : checkTreeNode 11 72 7 [3,6,1,0,2,0,0,0,4,5] [] [] t14410 = true := by
  decide +kernel
def t14409 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t14409_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,0,0,4,5] [6] [] t14409 = true := by
  decide +kernel
def t14408 : CertTree := (.branch false t33295 [(1,t33296),(3,t33297),(5,t33298),(6,t33299)])
theorem t14408_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,0,5,4,6] [] [] t14408 = true := by
  dsimp only [t14408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33295_ok,t33296_ok,t33297_ok,t33298_ok,t33299_ok]
  decide +kernel
def t14407 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t14407_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,6,5,4,0] [] [] t14407 = true := by
  decide +kernel
def t14406 : CertTree := (.dual 20 [(2,p 0x15294914a41524e612728d1883162882),(1,p 0x1529490e1882)] [])
theorem t14406_ok : checkTreeNode 11 72 7 [3,0,1,0,2,6,0,5,4,0] [] [] t14406 = true := by
  decide +kernel
def t14405 : CertTree := (.conflictDup 2 5 7 9)
theorem t14405_ok : checkTreeNode 11 72 7 [3,0,1,6,2,0,0,5,4,0] [] [] t14405 = true := by
  decide +kernel
def t14404 : CertTree := (.conflictDup 0 2 7 9)
theorem t14404_ok : checkTreeNode 11 72 7 [3,6,1,0,2,0,0,5,4,0] [] [] t14404 = true := by
  decide +kernel
def t14403 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t14403_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,0,5,4,0] [6] [] t14403 = true := by
  decide +kernel
def t14402 : CertTree := (.branch false t33290 [(1,t33291),(3,t33292),(5,t33293),(7,t33294)])
theorem t14402_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,5,0,4,6] [] [] t14402 = true := by
  dsimp only [t14402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33290_ok,t33291_ok,t33292_ok,t33293_ok,t33294_ok]
  decide +kernel
def t14401 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t14401_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,5,6,4,0] [] [] t14401 = true := by
  decide +kernel
def t14400 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t14400_ok : checkTreeNode 11 72 7 [3,0,1,0,2,6,5,0,4,0] [] [] t14400 = true := by
  decide +kernel
def t14399 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398818c3162882),(2,p 0xa94a495290722398a18c4122082),(2,p 0x15294914840f18c50e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t14399_ok : checkTreeNode 11 72 7 [3,0,1,6,2,0,5,0,4,0] [] [] t14399 = true := by
  decide +kernel
def t14398 : CertTree := (.dual 10 [(1,p 0x1529492a520e4c931468c41852082902),(6,p 0x5294)] [])
theorem t14398_ok : checkTreeNode 11 72 7 [3,6,1,0,2,0,5,0,4,0] [] [] t14398 = true := by
  decide +kernel
def t14397 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t14397_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,5,0,4,0] [6] [] t14397 = true := by
  decide +kernel
def t14396 : CertTree := (.advance 4 6 t33289)
theorem t14396_ok : checkTreeNode 11 72 7 [3,0,1,0,2,5,0,0,4,6] [] [] t14396 = true := by
  dsimp only [t14396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33289_ok]
  decide +kernel
def t14395 : CertTree := (.dual 40 [(3,p 0x15294914a41528e612728d1883162882),(1,p 0x2a5292294810738b14830e1882),(2,p 0x2a5292294810738910830e1882),(1,p 0x2a529229480e738910830e1882),(13,p 0x5294)] [])
theorem t14395_ok : checkTreeNode 11 72 7 [3,0,1,0,2,5,0,6,4,0] [] [] t14395 = true := by
  decide +kernel
def t14394 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t14394_ok : checkTreeNode 11 72 7 [3,0,1,0,2,5,6,0,4,0] [] [] t14394 = true := by
  decide +kernel
def t14393 : CertTree := (.conflictDup 2 4 4 6)
theorem t14393_ok : checkTreeNode 11 72 7 [3,0,1,6,2,5,0,0,4,0] [] [] t14393 = true := by
  decide +kernel
def t14392 : CertTree := (.conflictDup 1 3 4 6)
theorem t14392_ok : checkTreeNode 11 72 7 [3,6,1,0,2,5,0,0,4,0] [] [] t14392 = true := by
  decide +kernel
def t14391 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t14391_ok : checkTreeNode 11 72 7 [3,0,1,0,2,5,0,0,4,0] [6] [] t14391 = true := by
  decide +kernel
def t14390 : CertTree := (.branch false t33284 [(1,t33285),(3,t33286),(5,t33287),(6,t33288)])
theorem t14390_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,0,4,6,5] [] [] t14390 = true := by
  dsimp only [t14390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33284_ok,t33285_ok,t33286_ok,t33287_ok,t33288_ok]
  decide +kernel
def t14389 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14389_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,6,4,0,5] [] [] t14389 = true := by
  decide +kernel
def t14388 : CertTree := (.branch false t33279 [(1,t33280),(3,t33281),(6,t33282),(8,t33283)])
theorem t14388_ok : checkTreeNode 11 72 7 [3,0,1,0,2,6,0,4,0,5] [] [] t14388 = true := by
  dsimp only [t14388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33279_ok,t33280_ok,t33281_ok,t33282_ok,t33283_ok]
  decide +kernel
def t14387 : CertTree := (.dual 10002 [(313,p 0xa949415548314398818c3162882),(937,p 0xa949415447314318818c3162882),(1875,p 0x4a52)] [])
theorem t14387_ok : checkTreeNode 11 72 7 [3,0,1,6,2,0,0,4,0,5] [] [] t14387 = true := by
  decide +kernel
def t14386 : CertTree := (.advance 1 3 t33278)
theorem t14386_ok : checkTreeNode 11 72 7 [3,6,1,0,2,0,0,4,0,5] [] [] t14386 = true := by
  dsimp only [t14386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33278_ok]
  decide +kernel
def t14385 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t14385_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,0,4,0,5] [6] [] t14385 = true := by
  decide +kernel
def t14384 : CertTree := (.branch false t33273 [(1,t33274),(3,t33275),(5,t33276),(6,t33277)])
theorem t14384_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,0,4,5,6] [] [] t14384 = true := by
  dsimp only [t14384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33273_ok,t33274_ok,t33275_ok,t33276_ok,t33277_ok]
  decide +kernel
def t14383 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t14383_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,6,4,5,0] [] [] t14383 = true := by
  decide +kernel
def t14382 : CertTree := (.dual 40 [(3,p 0x15294914a41528e612728d1883162882),(1,p 0x2a5292294810738b14830e1882),(2,p 0x2a5292294810738910830e1882),(1,p 0x2a529229480e738910830e1882),(13,p 0x5294)] [])
theorem t14382_ok : checkTreeNode 11 72 7 [3,0,1,0,2,6,0,4,5,0] [] [] t14382 = true := by
  decide +kernel
def t14381 : CertTree := (.conflictDup 2 5 7 9)
theorem t14381_ok : checkTreeNode 11 72 7 [3,0,1,6,2,0,0,4,5,0] [] [] t14381 = true := by
  decide +kernel
def t14380 : CertTree := (.conflictDup 0 2 7 9)
theorem t14380_ok : checkTreeNode 11 72 7 [3,6,1,0,2,0,0,4,5,0] [] [] t14380 = true := by
  decide +kernel
def t14379 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t14379_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,0,4,5,0] [6] [] t14379 = true := by
  decide +kernel
def t14378 : CertTree := (.branch false t33268 [(1,t33269),(3,t33270),(5,t33271),(7,t33272)])
theorem t14378_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,4,0,6,5] [] [] t14378 = true := by
  dsimp only [t14378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33268_ok,t33269_ok,t33270_ok,t33271_ok,t33272_ok]
  decide +kernel
def t14377 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14377_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,4,6,0,5] [] [] t14377 = true := by
  decide +kernel
def t14376 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14376_ok : checkTreeNode 11 72 7 [3,0,1,0,2,6,4,0,0,5] [] [] t14376 = true := by
  decide +kernel
def t14375 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882)] [])
theorem t14375_ok : checkTreeNode 11 72 7 [3,0,1,6,2,0,4,0,0,5] [] [] t14375 = true := by
  decide +kernel
def t14374 : CertTree := (.advance 1 3 t33267)
theorem t14374_ok : checkTreeNode 11 72 7 [3,6,1,0,2,0,4,0,0,5] [] [] t14374 = true := by
  dsimp only [t14374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33267_ok]
  decide +kernel
def t14373 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t14373_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,4,0,0,5] [6] [] t14373 = true := by
  decide +kernel
def t14372 : CertTree := (.branch false t33262 [(1,t33263),(3,t33264),(5,t33265),(7,t33266)])
theorem t14372_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,4,0,5,6] [] [] t14372 = true := by
  dsimp only [t14372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33262_ok,t33263_ok,t33264_ok,t33265_ok,t33266_ok]
  decide +kernel
def t14371 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t14371_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,4,6,5,0] [] [] t14371 = true := by
  decide +kernel
def t14370 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t14370_ok : checkTreeNode 11 72 7 [3,0,1,0,2,6,4,0,5,0] [] [] t14370 = true := by
  decide +kernel
def t14369 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398818c3162882),(2,p 0xa94a495290722398a18c4122082),(2,p 0x15294914840f18c50e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t14369_ok : checkTreeNode 11 72 7 [3,0,1,6,2,0,4,0,5,0] [] [] t14369 = true := by
  decide +kernel
def t14368 : CertTree := (.dual 10 [(1,p 0x1529492a520e4c931468c41852082902),(6,p 0x5294)] [])
theorem t14368_ok : checkTreeNode 11 72 7 [3,6,1,0,2,0,4,0,5,0] [] [] t14368 = true := by
  decide +kernel
def t14367 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t14367_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,4,0,5,0] [6] [] t14367 = true := by
  decide +kernel
def t14366 : CertTree := (.branch false t33256 [(1,t33257),(3,t33258),(6,t33259),(7,t33260),(8,t33261)])
theorem t14366_ok : checkTreeNode 11 72 7 [3,0,1,0,2,4,0,0,0,5] [] [] t14366 = true := by
  dsimp only [t14366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33256_ok,t33257_ok,t33258_ok,t33259_ok,t33260_ok,t33261_ok]
  decide +kernel
def t4737 : CertTree := (.branch false t14409 [(1,t14410),(3,t14411),(5,t14412),(6,t14413),(7,t14414)])
theorem t4737_ok : checkTreeNode 11 72 6 [3,0,1,0,2,0,0,0,4,5] [] [] t4737 = true := by
  dsimp only [t4737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14409_ok,t14410_ok,t14411_ok,t14412_ok,t14413_ok,t14414_ok]
  decide +kernel
def t4736 : CertTree := (.branch false t14403 [(1,t14404),(3,t14405),(5,t14406),(6,t14407),(9,t14408)])
theorem t4736_ok : checkTreeNode 11 72 6 [3,0,1,0,2,0,0,5,4,0] [] [] t4736 = true := by
  dsimp only [t4736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14403_ok,t14404_ok,t14405_ok,t14406_ok,t14407_ok,t14408_ok]
  decide +kernel
def t4735 : CertTree := (.branch false t14397 [(1,t14398),(3,t14399),(5,t14400),(7,t14401),(9,t14402)])
theorem t4735_ok : checkTreeNode 11 72 6 [3,0,1,0,2,0,5,0,4,0] [] [] t4735 = true := by
  dsimp only [t4735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14397_ok,t14398_ok,t14399_ok,t14400_ok,t14401_ok,t14402_ok]
  decide +kernel
def t4734 : CertTree := (.branch false t14391 [(1,t14392),(3,t14393),(6,t14394),(7,t14395),(9,t14396)])
theorem t4734_ok : checkTreeNode 11 72 6 [3,0,1,0,2,5,0,0,4,0] [] [] t4734 = true := by
  dsimp only [t4734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14391_ok,t14392_ok,t14393_ok,t14394_ok,t14395_ok,t14396_ok]
  decide +kernel
def t4733 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398818c3162882),(2,p 0x1529492aaa2398a18c4122082),(2,p 0xa94a4953cf18c50e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t4733_ok : checkTreeNode 11 72 6 [3,0,1,5,2,0,0,0,4,0] [] [] t4733 = true := by
  decide +kernel
def t4732 : CertTree := (.dual 10002 [(476,p 0x2a52925533c731458a41852082902),(953,p 0x1529492a99e398a2c520c2104),(1428,p 0x2a52924cf3463142108),(1429,p 0x1529491e318c)] [])
theorem t4732_ok : checkTreeNode 11 72 6 [3,5,1,0,2,0,0,0,4,0] [] [] t4732 = true := by
  decide +kernel
def t4731 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f1883162882),(2,p 0x54a524aaa88e628d1483122082),(2,p 0x1529492a79e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t4731_ok : checkTreeNode 11 72 6 [3,0,1,0,2,0,0,0,4,0] [5] [] t4731 = true := by
  decide +kernel
def t4730 : CertTree := (.branch false t14385 [(1,t14386),(3,t14387),(5,t14388),(6,t14389),(8,t14390)])
theorem t4730_ok : checkTreeNode 11 72 6 [3,0,1,0,2,0,0,4,0,5] [] [] t4730 = true := by
  dsimp only [t4730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14385_ok,t14386_ok,t14387_ok,t14388_ok,t14389_ok,t14390_ok]
  decide +kernel
def t4729 : CertTree := (.branch false t14379 [(1,t14380),(3,t14381),(5,t14382),(6,t14383),(9,t14384)])
theorem t4729_ok : checkTreeNode 11 72 6 [3,0,1,0,2,0,0,4,5,0] [] [] t4729 = true := by
  dsimp only [t4729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14379_ok,t14380_ok,t14381_ok,t14382_ok,t14383_ok,t14384_ok]
  decide +kernel
def t4728 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t4728_ok : checkTreeNode 11 72 6 [3,0,1,0,2,0,5,4,0,0] [] [] t4728 = true := by
  decide +kernel
def t4727 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614728f1c831a3082),(476,p 0x1525290e1082),(1429,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t4727_ok : checkTreeNode 11 72 6 [3,0,1,0,2,5,0,4,0,0] [] [] t4727 = true := by
  decide +kernel
def t4726 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398818c3162882),(2,p 0x1554a4a0aa2398a18c4122082),(2,p 0xaaa52503cf18c50e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t4726_ok : checkTreeNode 11 72 6 [3,0,1,5,2,0,0,4,0,0] [] [] t4726 = true := by
  decide +kernel
def t4725 : CertTree := (.dual 16 [(1,p 0x2aa94941544831468c41852082902),(1,p 0xaaa525044d18c5162106),(3,p 0x2a99294113463142108),(6,p 0x5294)] [])
theorem t4725_ok : checkTreeNode 11 72 6 [3,5,1,0,2,0,0,4,0,0] [] [] t4725 = true := by
  decide +kernel
def t4724 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f1883162882),(2,p 0x55529282a88e628d1483122082),(2,p 0x1554a4a079e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t4724_ok : checkTreeNode 11 72 6 [3,0,1,0,2,0,0,4,0,0] [5] [] t4724 = true := by
  decide +kernel
def t4723 : CertTree := (.branch false t14373 [(1,t14374),(3,t14375),(5,t14376),(7,t14377),(8,t14378)])
theorem t4723_ok : checkTreeNode 11 72 6 [3,0,1,0,2,0,4,0,0,5] [] [] t4723 = true := by
  dsimp only [t4723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14373_ok,t14374_ok,t14375_ok,t14376_ok,t14377_ok,t14378_ok]
  decide +kernel
def t4722 : CertTree := (.branch false t14367 [(1,t14368),(3,t14369),(5,t14370),(7,t14371),(9,t14372)])
theorem t4722_ok : checkTreeNode 11 72 6 [3,0,1,0,2,0,4,0,5,0] [] [] t4722 = true := by
  dsimp only [t4722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14367_ok,t14368_ok,t14369_ok,t14370_ok,t14371_ok,t14372_ok]
  decide +kernel
def t4721 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t4721_ok : checkTreeNode 11 72 6 [3,0,1,0,2,0,4,5,0,0] [] [] t4721 = true := by
  decide +kernel
def t4720 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t4720_ok : checkTreeNode 11 72 6 [3,0,1,0,2,5,4,0,0,0] [] [] t4720 = true := by
  decide +kernel
def t4719 : CertTree := (.dual 30 [(1,p 0x2aaaa520e548314398818c3162882),(2,p 0x15555290722398a18c4122082),(2,p 0x2aa94840f18c50e1882),(1,p 0x2a525218c60a1082),(9,p 0x5294)] [])
theorem t4719_ok : checkTreeNode 11 72 6 [3,0,1,5,2,0,4,0,0,0] [] [] t4719 = true := by
  decide +kernel
def t4718 : CertTree := (.dual 10000 [(1111,p 0x2aaaa520e44831468a41852082902),(1111,p 0x55321081a318a),(2222,p 0x2a4a52),(2223,p 0x5294)] [])
theorem t4718_ok : checkTreeNode 11 72 6 [3,5,1,0,2,0,4,0,0,0] [] [] t4718 = true := by
  decide +kernel
def t4717 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f1883162882),(2,p 0x55554a41c88e628d1483122082),(2,p 0x55529081e318a14840e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t4717_ok : checkTreeNode 11 72 6 [3,0,1,0,2,0,4,0,0,0] [5] [] t4717 = true := by
  decide +kernel
def t4716 : CertTree := (.advance 4 6 t14366)
theorem t4716_ok : checkTreeNode 11 72 6 [3,0,1,0,2,4,0,0,0,5] [] [] t4716 = true := by
  dsimp only [t4716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14366_ok]
  decide +kernel
def t4715 : CertTree := (.dual 9999 [(714,p 0x2a529255528e614728f1c831a3082),(476,p 0x529421080e1082),(953,p 0x14a5084201084),(476,p 0xa5281084),(3810,p 0x5294)] [])
theorem t4715_ok : checkTreeNode 11 72 6 [3,0,1,0,2,4,0,0,5,0] [] [] t4715 = true := by
  decide +kernel
def t4714 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614729118831a3082),(1429,p 0x55325280a1082),(4286,p 0x5294)] [])
theorem t4714_ok : checkTreeNode 11 72 6 [3,0,1,0,2,4,0,5,0,0] [] [] t4714 = true := by
  decide +kernel
def t4713 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t4713_ok : checkTreeNode 11 72 6 [3,0,1,0,2,4,5,0,0,0] [] [] t4713 = true := by
  decide +kernel
def t4712 : CertTree := (.conflictDup 2 4 4 6)
theorem t4712_ok : checkTreeNode 11 72 6 [3,0,1,5,2,4,0,0,0,0] [] [] t4712 = true := by
  decide +kernel
def t4711 : CertTree := (.conflictDup 1 3 4 6)
theorem t4711_ok : checkTreeNode 11 72 6 [3,5,1,0,2,4,0,0,0,0] [] [] t4711 = true := by
  decide +kernel
def t4710 : CertTree := (.dual 30 [(1,p 0x55555528e610728f1883162882),(2,p 0x55555520e60e728d1483122082),(2,p 0xaaaa9e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t4710_ok : checkTreeNode 11 72 6 [3,0,1,0,2,4,0,0,0,0] [5] [] t4710 = true := by
  decide +kernel
def t1190 : CertTree := (.branch false t4731 [(1,t4732),(3,t4733),(5,t4734),(6,t4735),(7,t4736),(9,t4737)])
theorem t1190_ok : checkTreeNode 11 72 5 [3,0,1,0,2,0,0,0,4,0] [] [] t1190 = true := by
  dsimp only [t1190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4731_ok,t4732_ok,t4733_ok,t4734_ok,t4735_ok,t4736_ok,t4737_ok]
  decide +kernel
def t1189 : CertTree := (.branch false t4724 [(1,t4725),(3,t4726),(5,t4727),(6,t4728),(8,t4729),(9,t4730)])
theorem t1189_ok : checkTreeNode 11 72 5 [3,0,1,0,2,0,0,4,0,0] [] [] t1189 = true := by
  dsimp only [t1189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4724_ok,t4725_ok,t4726_ok,t4727_ok,t4728_ok,t4729_ok,t4730_ok]
  decide +kernel
def t1188 : CertTree := (.branch false t4717 [(1,t4718),(3,t4719),(5,t4720),(7,t4721),(8,t4722),(9,t4723)])
theorem t1188_ok : checkTreeNode 11 72 5 [3,0,1,0,2,0,4,0,0,0] [] [] t1188 = true := by
  dsimp only [t1188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4717_ok,t4718_ok,t4719_ok,t4720_ok,t4721_ok,t4722_ok,t4723_ok]
  decide +kernel
def t1187 : CertTree := (.branch false t4710 [(1,t4711),(3,t4712),(6,t4713),(7,t4714),(8,t4715),(9,t4716)])
theorem t1187_ok : checkTreeNode 11 72 5 [3,0,1,0,2,4,0,0,0,0] [] [] t1187 = true := by
  dsimp only [t1187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4710_ok,t4711_ok,t4712_ok,t4713_ok,t4714_ok,t4715_ok,t4716_ok]
  decide +kernel
end Pure11L72
