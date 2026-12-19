import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229733 : CertTree := (.conflictDup 0 4 6 10)
theorem t229733_ok : checkTreeNode 11 72 17 [2,7,8,16,1,3,10,12,6,5] [] [] t229733 = true := by
  decide +kernel
def t229732 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229732_ok : checkTreeNode 11 72 17 [2,7,8,0,1,3,10,12,6,5] [16] [] t229732 = true := by
  decide +kernel
def t229731 : CertTree := (.conflictDup 0 4 6 10)
theorem t229731_ok : checkTreeNode 11 72 17 [2,6,9,16,1,3,10,11,7,5] [] [] t229731 = true := by
  decide +kernel
def t229730 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229730_ok : checkTreeNode 11 72 17 [2,6,9,0,1,3,10,11,7,5] [16] [] t229730 = true := by
  decide +kernel
def t228288 : CertTree := (.branch false t229732 [(3,t229733)])
theorem t228288_ok : checkTreeNode 11 72 16 [2,7,8,0,1,3,10,12,6,5] [] [] t228288 = true := by
  dsimp only [t228288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229732_ok,t229733_ok]
  decide +kernel
def t228287 : CertTree := (.branch false t229730 [(3,t229731)])
theorem t228287_ok : checkTreeNode 11 72 16 [2,6,9,0,1,3,10,11,7,5] [] [] t228287 = true := by
  dsimp only [t228287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229730_ok,t229731_ok]
  decide +kernel
def t225371 : CertTree := (.advance 1 3 t228288)
theorem t225371_ok : checkTreeNode 11 72 15 [2,7,8,0,1,3,10,12,6,5] [] [] t225371 = true := by
  dsimp only [t225371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228288_ok]
  decide +kernel
def t225370 : CertTree := (.advance 1 3 t228287)
theorem t225370_ok : checkTreeNode 11 72 15 [2,6,9,0,1,3,10,11,7,5] [] [] t225370 = true := by
  dsimp only [t225370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228287_ok]
  decide +kernel
def t219309 : CertTree := (.advance 4 7 t225371)
theorem t219309_ok : checkTreeNode 11 72 14 [2,7,8,0,1,3,10,12,6,5] [] [] t219309 = true := by
  dsimp only [t219309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225371_ok]
  decide +kernel
def t219308 : CertTree := (.advance 4 7 t225370)
theorem t219308_ok : checkTreeNode 11 72 14 [2,6,9,0,1,3,10,11,7,5] [] [] t219308 = true := by
  dsimp only [t219308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225370_ok]
  decide +kernel
def t219307 : CertTree := (.conflictDup 1 3 4 7)
theorem t219307_ok : checkTreeNode 11 72 14 [2,8,9,0,1,3,13,7,5,6] [] [] t219307 = true := by
  decide +kernel
def t219306 : CertTree := (.conflictDup 1 3 3 6)
theorem t219306_ok : checkTreeNode 11 72 14 [2,8,9,13,1,3,0,7,5,6] [] [] t219306 = true := by
  decide +kernel
def t219305 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t219305_ok : checkTreeNode 11 72 14 [2,8,9,0,1,3,0,7,5,6] [13] [] t219305 = true := by
  decide +kernel
def t205951 : CertTree := (.conflictDup 0 3 6 8)
theorem t205951_ok : checkTreeNode 11 72 13 [2,8,9,0,1,3,12,7,6,5] [] [] t205951 = true := by
  decide +kernel
def t205950 : CertTree := (.conflictDup 3 5 7 9)
theorem t205950_ok : checkTreeNode 11 72 13 [2,8,9,12,1,3,0,7,6,5] [] [] t205950 = true := by
  decide +kernel
def t205949 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t205949_ok : checkTreeNode 11 72 13 [2,8,9,0,1,3,0,7,6,5] [12] [] t205949 = true := by
  decide +kernel
def t205948 : CertTree := (.conflictDup 4 7 7 9)
theorem t205948_ok : checkTreeNode 11 72 13 [2,7,8,0,1,3,12,10,6,5] [] [] t205948 = true := by
  decide +kernel
def t205947 : CertTree := (.conflictDup 2 5 7 10)
theorem t205947_ok : checkTreeNode 11 72 13 [2,7,8,12,1,3,0,10,6,5] [] [] t205947 = true := by
  decide +kernel
def t205946 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t205946_ok : checkTreeNode 11 72 13 [2,7,8,0,1,3,0,10,6,5] [12] [] t205946 = true := by
  decide +kernel
def t205945 : CertTree := (.advance 5 7 t219309)
theorem t205945_ok : checkTreeNode 11 72 13 [2,7,8,0,1,3,10,12,6,5] [] [] t205945 = true := by
  dsimp only [t205945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219309_ok]
  decide +kernel
def t205944 : CertTree := (.conflictDup 3 5 5 7)
theorem t205944_ok : checkTreeNode 11 72 13 [2,7,8,12,1,3,10,0,6,5] [] [] t205944 = true := by
  decide +kernel
def t205943 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t205943_ok : checkTreeNode 11 72 13 [2,7,8,0,1,3,10,0,6,5] [12] [] t205943 = true := by
  decide +kernel
def t205942 : CertTree := (.advance 5 7 t219308)
theorem t205942_ok : checkTreeNode 11 72 13 [2,6,9,0,1,3,10,11,7,5] [] [] t205942 = true := by
  dsimp only [t205942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219308_ok]
  decide +kernel
def t205941 : CertTree := (.branch false t219305 [(3,t219306),(6,t219307)])
theorem t205941_ok : checkTreeNode 11 72 13 [2,8,9,0,1,3,0,7,5,6] [] [] t205941 = true := by
  dsimp only [t205941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219305_ok,t219306_ok,t219307_ok]
  decide +kernel
def t205940 : CertTree := (.conflictDup 1 3 5 7)
theorem t205940_ok : checkTreeNode 11 72 13 [2,8,7,0,1,3,12,9,5,6] [] [] t205940 = true := by
  decide +kernel
def t205939 : CertTree := (.conflictDup 2 5 7 10)
theorem t205939_ok : checkTreeNode 11 72 13 [2,8,7,12,1,3,0,9,5,6] [] [] t205939 = true := by
  decide +kernel
def t205938 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t205938_ok : checkTreeNode 11 72 13 [2,8,7,0,1,3,0,9,5,6] [12] [] t205938 = true := by
  decide +kernel
def t181132 : CertTree := (.branch false t205949 [(3,t205950),(6,t205951)])
theorem t181132_ok : checkTreeNode 11 72 12 [2,8,9,0,1,3,0,7,6,5] [] [] t181132 = true := by
  dsimp only [t181132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205949_ok,t205950_ok,t205951_ok]
  decide +kernel
def t181131 : CertTree := (.branch false t205946 [(3,t205947),(6,t205948)])
theorem t181131_ok : checkTreeNode 11 72 12 [2,7,8,0,1,3,0,10,6,5] [] [] t181131 = true := by
  dsimp only [t181131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205946_ok,t205947_ok,t205948_ok]
  decide +kernel
def t181130 : CertTree := (.branch false t205943 [(3,t205944),(7,t205945)])
theorem t181130_ok : checkTreeNode 11 72 12 [2,7,8,0,1,3,10,0,6,5] [] [] t181130 = true := by
  dsimp only [t181130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205943_ok,t205944_ok,t205945_ok]
  decide +kernel
def t181129 : CertTree := (.conflictDup 1 3 6 8)
theorem t181129_ok : checkTreeNode 11 72 12 [2,8,9,0,1,3,11,6,7,5] [] [] t181129 = true := by
  decide +kernel
def t181128 : CertTree := (.conflictDup 3 5 8 10)
theorem t181128_ok : checkTreeNode 11 72 12 [2,8,9,11,1,3,0,6,7,5] [] [] t181128 = true := by
  decide +kernel
def t181127 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t181127_ok : checkTreeNode 11 72 12 [2,8,9,0,1,3,0,6,7,5] [11] [] t181127 = true := by
  decide +kernel
def t181126 : CertTree := (.advance 8 10 t205942)
theorem t181126_ok : checkTreeNode 11 72 12 [2,6,9,0,1,3,10,11,7,5] [] [] t181126 = true := by
  dsimp only [t181126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205942_ok]
  decide +kernel
def t181125 : CertTree := (.conflictDup 3 5 8 10)
theorem t181125_ok : checkTreeNode 11 72 12 [2,6,9,11,1,3,10,0,7,5] [] [] t181125 = true := by
  decide +kernel
def t181124 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t181124_ok : checkTreeNode 11 72 12 [2,6,9,0,1,3,10,0,7,5] [11] [] t181124 = true := by
  decide +kernel
def t181123 : CertTree := (.advance 7 9 t205941)
theorem t181123_ok : checkTreeNode 11 72 12 [2,8,9,0,1,3,0,7,5,6] [] [] t181123 = true := by
  dsimp only [t181123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205941_ok]
  decide +kernel
def t181122 : CertTree := (.branch false t205938 [(3,t205939),(6,t205940)])
theorem t181122_ok : checkTreeNode 11 72 12 [2,8,7,0,1,3,0,9,5,6] [] [] t181122 = true := by
  dsimp only [t181122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205938_ok,t205939_ok,t205940_ok]
  decide +kernel
def t147537 : CertTree := (.advance 8 10 t181132)
theorem t147537_ok : checkTreeNode 11 72 11 [2,8,9,0,1,3,0,7,6,5] [] [] t147537 = true := by
  dsimp only [t147537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181132_ok]
  decide +kernel
def t147536 : CertTree := (.conflictDup 4 7 7 9)
theorem t147536_ok : checkTreeNode 11 72 11 [2,7,0,0,1,3,10,8,6,5] [] [] t147536 = true := by
  decide +kernel
def t147535 : CertTree := (.conflictDup 3 5 8 10)
theorem t147535_ok : checkTreeNode 11 72 11 [2,7,0,10,1,3,0,8,6,5] [] [] t147535 = true := by
  decide +kernel
def t147534 : CertTree := (.conflictDup 0 3 7 10)
theorem t147534_ok : checkTreeNode 11 72 11 [2,7,10,0,1,3,0,8,6,5] [] [] t147534 = true := by
  decide +kernel
def t147533 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t147533_ok : checkTreeNode 11 72 11 [2,7,0,0,1,3,0,8,6,5] [10] [] t147533 = true := by
  decide +kernel
def t147532 : CertTree := (.advance 8 10 t181131)
theorem t147532_ok : checkTreeNode 11 72 11 [2,7,8,0,1,3,0,10,6,5] [] [] t147532 = true := by
  dsimp only [t147532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181131_ok]
  decide +kernel
def t147531 : CertTree := (.advance 8 10 t181130)
theorem t147531_ok : checkTreeNode 11 72 11 [2,7,8,0,1,3,10,0,6,5] [] [] t147531 = true := by
  dsimp only [t147531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181130_ok]
  decide +kernel
def t147530 : CertTree := (.conflictDup 3 5 8 10)
theorem t147530_ok : checkTreeNode 11 72 11 [2,7,8,10,1,3,0,0,6,5] [] [] t147530 = true := by
  decide +kernel
def t147529 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t147529_ok : checkTreeNode 11 72 11 [2,7,8,0,1,3,0,0,6,5] [10] [] t147529 = true := by
  decide +kernel
def t147528 : CertTree := (.branch false t181127 [(3,t181128),(6,t181129)])
theorem t147528_ok : checkTreeNode 11 72 11 [2,8,9,0,1,3,0,6,7,5] [] [] t147528 = true := by
  dsimp only [t147528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181127_ok,t181128_ok,t181129_ok]
  decide +kernel
def t147527 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t147527_ok : checkTreeNode 11 72 11 [2,6,0,0,1,3,10,9,7,5] [] [] t147527 = true := by
  decide +kernel
def t147526 : CertTree := (.dual 10005 [(667,p 0xa94730a39441c83c618830c2),(1333,p 0x18c6)] [])
theorem t147526_ok : checkTreeNode 11 72 11 [2,6,0,10,1,3,0,9,7,5] [] [] t147526 = true := by
  decide +kernel
def t147525 : CertTree := (.conflictDup 1 3 7 9)
theorem t147525_ok : checkTreeNode 11 72 11 [2,6,10,0,1,3,0,9,7,5] [] [] t147525 = true := by
  decide +kernel
def t147524 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t147524_ok : checkTreeNode 11 72 11 [2,6,0,0,1,3,0,9,7,5] [10] [] t147524 = true := by
  decide +kernel
def t147523 : CertTree := (.conflictDup 0 3 7 9)
theorem t147523_ok : checkTreeNode 11 72 11 [2,6,9,0,1,3,0,10,7,5] [] [] t147523 = true := by
  decide +kernel
def t147522 : CertTree := (.branch false t181124 [(3,t181125),(7,t181126)])
theorem t147522_ok : checkTreeNode 11 72 11 [2,6,9,0,1,3,10,0,7,5] [] [] t147522 = true := by
  dsimp only [t147522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181124_ok,t181125_ok,t181126_ok]
  decide +kernel
def t147521 : CertTree := (.dual 5 [(1,p 0x1544739839ca),(1,p 0x2239ce)] [])
theorem t147521_ok : checkTreeNode 11 72 11 [2,6,9,10,1,3,0,0,7,5] [] [] t147521 = true := by
  decide +kernel
def t147520 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t147520_ok : checkTreeNode 11 72 11 [2,6,9,0,1,3,0,0,7,5] [10] [] t147520 = true := by
  decide +kernel
def t147519 : CertTree := (.advance 8 10 t181123)
theorem t147519_ok : checkTreeNode 11 72 11 [2,8,9,0,1,3,0,7,5,6] [] [] t147519 = true := by
  dsimp only [t147519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181123_ok]
  decide +kernel
def t147518 : CertTree := (.advance 8 10 t181122)
theorem t147518_ok : checkTreeNode 11 72 11 [2,8,7,0,1,3,0,9,5,6] [] [] t147518 = true := by
  dsimp only [t147518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181122_ok]
  decide +kernel
def t147517 : CertTree := (.conflictDup 5 7 7 9)
theorem t147517_ok : checkTreeNode 11 72 11 [2,7,0,0,1,3,10,8,5,6] [] [] t147517 = true := by
  decide +kernel
def t147516 : CertTree := (.conflictDup 3 5 8 10)
theorem t147516_ok : checkTreeNode 11 72 11 [2,7,0,10,1,3,0,8,5,6] [] [] t147516 = true := by
  decide +kernel
def t147515 : CertTree := (.conflictDup 0 3 7 10)
theorem t147515_ok : checkTreeNode 11 72 11 [2,7,10,0,1,3,0,8,5,6] [] [] t147515 = true := by
  decide +kernel
def t147514 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t147514_ok : checkTreeNode 11 72 11 [2,7,0,0,1,3,0,8,5,6] [10] [] t147514 = true := by
  decide +kernel
def t147513 : CertTree := (.conflictDup 1 3 7 9)
theorem t147513_ok : checkTreeNode 11 72 11 [2,7,8,0,1,3,0,10,5,6] [] [] t147513 = true := by
  decide +kernel
def t147512 : CertTree := (.dual 2 [(1,p 0x94202908)] [])
theorem t147512_ok : checkTreeNode 11 72 11 [2,7,8,0,1,3,10,0,5,6] [] [] t147512 = true := by
  decide +kernel
def t147511 : CertTree := (.conflictDup 3 5 8 10)
theorem t147511_ok : checkTreeNode 11 72 11 [2,7,8,10,1,3,0,0,5,6] [] [] t147511 = true := by
  decide +kernel
def t147510 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t147510_ok : checkTreeNode 11 72 11 [2,7,8,0,1,3,0,0,5,6] [10] [] t147510 = true := by
  decide +kernel
def t108269 : CertTree := (.conflictDup 4 7 7 9)
theorem t108269_ok : checkTreeNode 11 72 10 [2,0,8,0,1,3,9,7,6,5] [] [] t108269 = true := by
  decide +kernel
def t108268 : CertTree := (.conflictDup 2 5 7 10)
theorem t108268_ok : checkTreeNode 11 72 10 [2,0,8,9,1,3,0,7,6,5] [] [] t108268 = true := by
  decide +kernel
def t108267 : CertTree := (.conflictDup 0 2 8 10)
theorem t108267_ok : checkTreeNode 11 72 10 [2,9,8,0,1,3,0,7,6,5] [] [] t108267 = true := by
  decide +kernel
def t108266 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108266_ok : checkTreeNode 11 72 10 [2,0,8,0,1,3,0,7,6,5] [9] [] t108266 = true := by
  decide +kernel
def t108265 : CertTree := (.conflictDup 4 7 7 9)
theorem t108265_ok : checkTreeNode 11 72 10 [2,8,0,0,1,3,9,7,6,5] [] [] t108265 = true := by
  decide +kernel
def t108264 : CertTree := (.conflictDup 3 6 7 9)
theorem t108264_ok : checkTreeNode 11 72 10 [2,8,0,9,1,3,0,7,6,5] [] [] t108264 = true := by
  decide +kernel
def t108263 : CertTree := (.advance 0 2 t147537)
theorem t108263_ok : checkTreeNode 11 72 10 [2,8,9,0,1,3,0,7,6,5] [] [] t108263 = true := by
  dsimp only [t108263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147537_ok]
  decide +kernel
def t108262 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t108262_ok : checkTreeNode 11 72 10 [2,8,0,0,1,3,0,7,6,5] [9] [] t108262 = true := by
  decide +kernel
def t108261 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t108261_ok : checkTreeNode 11 72 10 [2,0,7,0,1,3,9,8,6,5] [] [] t108261 = true := by
  decide +kernel
def t108260 : CertTree := (.dual 2 [(1,p 0xf1ce60a1082)] [])
theorem t108260_ok : checkTreeNode 11 72 10 [2,0,7,9,1,3,0,8,6,5] [] [] t108260 = true := by
  decide +kernel
def t108259 : CertTree := (.conflictDup 0 2 8 10)
theorem t108259_ok : checkTreeNode 11 72 10 [2,9,7,0,1,3,0,8,6,5] [] [] t108259 = true := by
  decide +kernel
def t108258 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108258_ok : checkTreeNode 11 72 10 [2,0,7,0,1,3,0,8,6,5] [9] [] t108258 = true := by
  decide +kernel
def t108257 : CertTree := (.conflictDup 1 3 7 9)
theorem t108257_ok : checkTreeNode 11 72 10 [2,8,7,0,1,3,0,9,6,5] [] [] t108257 = true := by
  decide +kernel
def t108256 : CertTree := (.dual 13 [(1,p 0x15290714830a41478e41862082902),(1,p 0x4210)] [])
theorem t108256_ok : checkTreeNode 11 72 10 [2,8,7,0,1,3,9,0,6,5] [] [] t108256 = true := by
  decide +kernel
def t108255 : CertTree := (.conflictDup 0 2 3 5)
theorem t108255_ok : checkTreeNode 11 72 10 [2,8,7,9,1,3,0,0,6,5] [] [] t108255 = true := by
  decide +kernel
def t108254 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t108254_ok : checkTreeNode 11 72 10 [2,8,7,0,1,3,0,0,6,5] [9] [] t108254 = true := by
  decide +kernel
def t108253 : CertTree := (.branch false t147533 [(2,t147534),(3,t147535),(6,t147536)])
theorem t108253_ok : checkTreeNode 11 72 10 [2,7,0,0,1,3,0,8,6,5] [] [] t108253 = true := by
  dsimp only [t108253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147533_ok,t147534_ok,t147535_ok,t147536_ok]
  decide +kernel
def t108252 : CertTree := (.branch false t147529 [(3,t147530),(6,t147531),(7,t147532)])
theorem t108252_ok : checkTreeNode 11 72 10 [2,7,8,0,1,3,0,0,6,5] [] [] t108252 = true := by
  dsimp only [t108252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147529_ok,t147530_ok,t147531_ok,t147532_ok]
  decide +kernel
def t108251 : CertTree := (.conflictDup 5 7 8 10)
theorem t108251_ok : checkTreeNode 11 72 10 [2,8,0,0,1,3,9,6,7,5] [] [] t108251 = true := by
  decide +kernel
def t108250 : CertTree := (.conflictDup 3 6 7 9)
theorem t108250_ok : checkTreeNode 11 72 10 [2,8,0,9,1,3,0,6,7,5] [] [] t108250 = true := by
  decide +kernel
def t108249 : CertTree := (.advance 0 2 t147528)
theorem t108249_ok : checkTreeNode 11 72 10 [2,8,9,0,1,3,0,6,7,5] [] [] t108249 = true := by
  dsimp only [t108249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147528_ok]
  decide +kernel
def t108248 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t108248_ok : checkTreeNode 11 72 10 [2,8,0,0,1,3,0,6,7,5] [9] [] t108248 = true := by
  decide +kernel
def t108247 : CertTree := (.conflictDup 0 3 7 9)
theorem t108247_ok : checkTreeNode 11 72 10 [2,8,6,0,1,3,0,9,7,5] [] [] t108247 = true := by
  decide +kernel
def t108246 : CertTree := (.conflictDup 5 7 8 10)
theorem t108246_ok : checkTreeNode 11 72 10 [2,8,6,0,1,3,9,0,7,5] [] [] t108246 = true := by
  decide +kernel
def t108245 : CertTree := (.conflictDup 0 2 3 5)
theorem t108245_ok : checkTreeNode 11 72 10 [2,8,6,9,1,3,0,0,7,5] [] [] t108245 = true := by
  decide +kernel
def t108244 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t108244_ok : checkTreeNode 11 72 10 [2,8,6,0,1,3,0,0,7,5] [9] [] t108244 = true := by
  decide +kernel
def t108243 : CertTree := (.branch false t147524 [(2,t147525),(3,t147526),(6,t147527)])
theorem t108243_ok : checkTreeNode 11 72 10 [2,6,0,0,1,3,0,9,7,5] [] [] t108243 = true := by
  dsimp only [t108243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147524_ok,t147525_ok,t147526_ok,t147527_ok]
  decide +kernel
def t108242 : CertTree := (.conflictDup 5 7 8 10)
theorem t108242_ok : checkTreeNode 11 72 10 [2,6,0,0,1,3,9,0,7,5] [] [] t108242 = true := by
  decide +kernel
def t108241 : CertTree := (.dual 12 [(1,p 0x2aa92730939441c834618830c2)] [])
theorem t108241_ok : checkTreeNode 11 72 10 [2,6,0,9,1,3,0,0,7,5] [] [] t108241 = true := by
  decide +kernel
def t108240 : CertTree := (.branch false t147520 [(3,t147521),(6,t147522),(7,t147523)])
theorem t108240_ok : checkTreeNode 11 72 10 [2,6,9,0,1,3,0,0,7,5] [] [] t108240 = true := by
  dsimp only [t108240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147520_ok,t147521_ok,t147522_ok,t147523_ok]
  decide +kernel
def t108239 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t108239_ok : checkTreeNode 11 72 10 [2,6,0,0,1,3,0,0,7,5] [9] [] t108239 = true := by
  decide +kernel
def t108238 : CertTree := (.conflictDup 5 7 7 9)
theorem t108238_ok : checkTreeNode 11 72 10 [2,8,0,0,1,3,9,7,5,6] [] [] t108238 = true := by
  decide +kernel
def t108237 : CertTree := (.conflictDup 0 2 3 5)
theorem t108237_ok : checkTreeNode 11 72 10 [2,8,0,9,1,3,0,7,5,6] [] [] t108237 = true := by
  decide +kernel
def t108236 : CertTree := (.advance 0 2 t147519)
theorem t108236_ok : checkTreeNode 11 72 10 [2,8,9,0,1,3,0,7,5,6] [] [] t108236 = true := by
  dsimp only [t108236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147519_ok]
  decide +kernel
def t108235 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t108235_ok : checkTreeNode 11 72 10 [2,8,0,0,1,3,0,7,5,6] [9] [] t108235 = true := by
  decide +kernel
def t108234 : CertTree := (.advance 0 2 t147518)
theorem t108234_ok : checkTreeNode 11 72 10 [2,8,7,0,1,3,0,9,5,6] [] [] t108234 = true := by
  dsimp only [t108234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147518_ok]
  decide +kernel
def t108233 : CertTree := (.dual 13 [(1,p 0x15290714830a41478e41862082902),(1,p 0x4210)] [])
theorem t108233_ok : checkTreeNode 11 72 10 [2,8,7,0,1,3,9,0,5,6] [] [] t108233 = true := by
  decide +kernel
def t108232 : CertTree := (.conflictDup 0 2 3 5)
theorem t108232_ok : checkTreeNode 11 72 10 [2,8,7,9,1,3,0,0,5,6] [] [] t108232 = true := by
  decide +kernel
def t108231 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t108231_ok : checkTreeNode 11 72 10 [2,8,7,0,1,3,0,0,5,6] [9] [] t108231 = true := by
  decide +kernel
def t108230 : CertTree := (.branch false t147514 [(2,t147515),(3,t147516),(6,t147517)])
theorem t108230_ok : checkTreeNode 11 72 10 [2,7,0,0,1,3,0,8,5,6] [] [] t108230 = true := by
  dsimp only [t108230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147514_ok,t147515_ok,t147516_ok,t147517_ok]
  decide +kernel
def t108229 : CertTree := (.branch false t147510 [(3,t147511),(6,t147512),(7,t147513)])
theorem t108229_ok : checkTreeNode 11 72 10 [2,7,8,0,1,3,0,0,5,6] [] [] t108229 = true := by
  dsimp only [t108229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147510_ok,t147511_ok,t147512_ok,t147513_ok]
  decide +kernel
def t68766 : CertTree := (.conflictDup 5 7 8 10)
theorem t68766_ok : checkTreeNode 11 72 9 [2,0,0,0,1,3,8,7,6,5] [] [] t68766 = true := by
  decide +kernel
def t68765 : CertTree := (.dual 10005 [(417,p 0x1528e614728a39079a3082),(2291,p 0x739c48a1082),(625,p 0x1ce70a1082)] [])
theorem t68765_ok : checkTreeNode 11 72 9 [2,0,0,8,1,3,0,7,6,5] [] [] t68765 = true := by
  decide +kernel
def t68764 : CertTree := (.branch false t108266 [(1,t108267),(3,t108268),(6,t108269)])
theorem t68764_ok : checkTreeNode 11 72 9 [2,0,8,0,1,3,0,7,6,5] [] [] t68764 = true := by
  dsimp only [t68764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108266_ok,t108267_ok,t108268_ok,t108269_ok]
  decide +kernel
def t68763 : CertTree := (.branch false t108262 [(2,t108263),(3,t108264),(6,t108265)])
theorem t68763_ok : checkTreeNode 11 72 9 [2,8,0,0,1,3,0,7,6,5] [] [] t68763 = true := by
  dsimp only [t68763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108262_ok,t108263_ok,t108264_ok,t108265_ok]
  decide +kernel
def t68762 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t68762_ok : checkTreeNode 11 72 9 [2,0,0,0,1,3,0,7,6,5] [8] [] t68762 = true := by
  decide +kernel
def t68761 : CertTree := (.branch false t108258 [(1,t108259),(3,t108260),(6,t108261)])
theorem t68761_ok : checkTreeNode 11 72 9 [2,0,7,0,1,3,0,8,6,5] [] [] t68761 = true := by
  dsimp only [t68761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108258_ok,t108259_ok,t108260_ok,t108261_ok]
  decide +kernel
def t68760 : CertTree := (.conflictDup 5 7 8 10)
theorem t68760_ok : checkTreeNode 11 72 9 [2,0,7,0,1,3,8,0,6,5] [] [] t68760 = true := by
  decide +kernel
def t68759 : CertTree := (.dual 5 [(1,p 0xaa639cc1ce5121882)] [])
theorem t68759_ok : checkTreeNode 11 72 9 [2,0,7,8,1,3,0,0,6,5] [] [] t68759 = true := by
  decide +kernel
def t68758 : CertTree := (.branch false t108254 [(3,t108255),(6,t108256),(7,t108257)])
theorem t68758_ok : checkTreeNode 11 72 9 [2,8,7,0,1,3,0,0,6,5] [] [] t68758 = true := by
  dsimp only [t68758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108254_ok,t108255_ok,t108256_ok,t108257_ok]
  decide +kernel
def t68757 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t68757_ok : checkTreeNode 11 72 9 [2,0,7,0,1,3,0,0,6,5] [8] [] t68757 = true := by
  decide +kernel
def t68756 : CertTree := (.advance 0 2 t108253)
theorem t68756_ok : checkTreeNode 11 72 9 [2,7,0,0,1,3,0,8,6,5] [] [] t68756 = true := by
  dsimp only [t68756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108253_ok]
  decide +kernel
def t68755 : CertTree := (.conflictDup 5 7 8 10)
theorem t68755_ok : checkTreeNode 11 72 9 [2,7,0,0,1,3,8,0,6,5] [] [] t68755 = true := by
  decide +kernel
def t68754 : CertTree := (.conflictDup 0 2 3 5)
theorem t68754_ok : checkTreeNode 11 72 9 [2,7,0,8,1,3,0,0,6,5] [] [] t68754 = true := by
  decide +kernel
def t68753 : CertTree := (.advance 0 2 t108252)
theorem t68753_ok : checkTreeNode 11 72 9 [2,7,8,0,1,3,0,0,6,5] [] [] t68753 = true := by
  dsimp only [t68753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108252_ok]
  decide +kernel
def t68752 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t68752_ok : checkTreeNode 11 72 9 [2,7,0,0,1,3,0,0,6,5] [8] [] t68752 = true := by
  decide +kernel
def t68751 : CertTree := (.conflictDup 4 7 8 10)
theorem t68751_ok : checkTreeNode 11 72 9 [2,0,0,0,1,3,8,6,7,5] [] [] t68751 = true := by
  decide +kernel
def t68750 : CertTree := (.conflictDup 3 6 8 10)
theorem t68750_ok : checkTreeNode 11 72 9 [2,0,0,8,1,3,0,6,7,5] [] [] t68750 = true := by
  decide +kernel
def t68749 : CertTree := (.dual 15 [(1,p 0x1528e61472911c831a3082)] [])
theorem t68749_ok : checkTreeNode 11 72 9 [2,0,8,0,1,3,0,6,7,5] [] [] t68749 = true := by
  decide +kernel
def t68748 : CertTree := (.branch false t108248 [(2,t108249),(3,t108250),(6,t108251)])
theorem t68748_ok : checkTreeNode 11 72 9 [2,8,0,0,1,3,0,6,7,5] [] [] t68748 = true := by
  dsimp only [t68748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108248_ok,t108249_ok,t108250_ok,t108251_ok]
  decide +kernel
def t68747 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t68747_ok : checkTreeNode 11 72 9 [2,0,0,0,1,3,0,6,7,5] [8] [] t68747 = true := by
  decide +kernel
def t68746 : CertTree := (.dual 15 [(1,p 0x1528e61472911c831a3082)] [])
theorem t68746_ok : checkTreeNode 11 72 9 [2,0,6,0,1,3,0,8,7,5] [] [] t68746 = true := by
  decide +kernel
def t68745 : CertTree := (.conflictDup 4 7 8 10)
theorem t68745_ok : checkTreeNode 11 72 9 [2,0,6,0,1,3,8,0,7,5] [] [] t68745 = true := by
  decide +kernel
def t68744 : CertTree := (.conflictDup 3 6 8 10)
theorem t68744_ok : checkTreeNode 11 72 9 [2,0,6,8,1,3,0,0,7,5] [] [] t68744 = true := by
  decide +kernel
def t68743 : CertTree := (.branch false t108244 [(3,t108245),(6,t108246),(7,t108247)])
theorem t68743_ok : checkTreeNode 11 72 9 [2,8,6,0,1,3,0,0,7,5] [] [] t68743 = true := by
  dsimp only [t68743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108244_ok,t108245_ok,t108246_ok,t108247_ok]
  decide +kernel
def t68742 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t68742_ok : checkTreeNode 11 72 9 [2,0,6,0,1,3,0,0,7,5] [8] [] t68742 = true := by
  decide +kernel
def t68741 : CertTree := (.branch false t108239 [(2,t108240),(3,t108241),(6,t108242),(7,t108243)])
theorem t68741_ok : checkTreeNode 11 72 9 [2,6,0,0,1,3,0,0,7,5] [] [] t68741 = true := by
  dsimp only [t68741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108239_ok,t108240_ok,t108241_ok,t108242_ok,t108243_ok]
  decide +kernel
def t68740 : CertTree := (.conflictDup 5 7 8 10)
theorem t68740_ok : checkTreeNode 11 72 9 [2,0,0,0,1,3,8,7,5,6] [] [] t68740 = true := by
  decide +kernel
def t68739 : CertTree := (.conflictDup 3 6 7 9)
theorem t68739_ok : checkTreeNode 11 72 9 [2,0,0,8,1,3,0,7,5,6] [] [] t68739 = true := by
  decide +kernel
def t68738 : CertTree := (.dual 15 [(1,p 0x1528e61472911c831a3082)] [])
theorem t68738_ok : checkTreeNode 11 72 9 [2,0,8,0,1,3,0,7,5,6] [] [] t68738 = true := by
  decide +kernel
def t68737 : CertTree := (.branch false t108235 [(2,t108236),(3,t108237),(6,t108238)])
theorem t68737_ok : checkTreeNode 11 72 9 [2,8,0,0,1,3,0,7,5,6] [] [] t68737 = true := by
  dsimp only [t68737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108235_ok,t108236_ok,t108237_ok,t108238_ok]
  decide +kernel
def t68736 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t68736_ok : checkTreeNode 11 72 9 [2,0,0,0,1,3,0,7,5,6] [8] [] t68736 = true := by
  decide +kernel
def t68735 : CertTree := (.dual 15 [(1,p 0x1528e61472911c831a3082)] [])
theorem t68735_ok : checkTreeNode 11 72 9 [2,0,7,0,1,3,0,8,5,6] [] [] t68735 = true := by
  decide +kernel
def t68734 : CertTree := (.conflictDup 5 7 8 10)
theorem t68734_ok : checkTreeNode 11 72 9 [2,0,7,0,1,3,8,0,5,6] [] [] t68734 = true := by
  decide +kernel
def t68733 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t68733_ok : checkTreeNode 11 72 9 [2,0,7,8,1,3,0,0,5,6] [] [] t68733 = true := by
  decide +kernel
def t68732 : CertTree := (.branch false t108231 [(3,t108232),(6,t108233),(7,t108234)])
theorem t68732_ok : checkTreeNode 11 72 9 [2,8,7,0,1,3,0,0,5,6] [] [] t68732 = true := by
  dsimp only [t68732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108231_ok,t108232_ok,t108233_ok,t108234_ok]
  decide +kernel
def t68731 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t68731_ok : checkTreeNode 11 72 9 [2,0,7,0,1,3,0,0,5,6] [8] [] t68731 = true := by
  decide +kernel
def t68730 : CertTree := (.advance 0 2 t108230)
theorem t68730_ok : checkTreeNode 11 72 9 [2,7,0,0,1,3,0,8,5,6] [] [] t68730 = true := by
  dsimp only [t68730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108230_ok]
  decide +kernel
def t68729 : CertTree := (.conflictDup 5 7 8 10)
theorem t68729_ok : checkTreeNode 11 72 9 [2,7,0,0,1,3,8,0,5,6] [] [] t68729 = true := by
  decide +kernel
def t68728 : CertTree := (.conflictDup 0 2 3 5)
theorem t68728_ok : checkTreeNode 11 72 9 [2,7,0,8,1,3,0,0,5,6] [] [] t68728 = true := by
  decide +kernel
def t68727 : CertTree := (.advance 0 2 t108229)
theorem t68727_ok : checkTreeNode 11 72 9 [2,7,8,0,1,3,0,0,5,6] [] [] t68727 = true := by
  dsimp only [t68727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108229_ok]
  decide +kernel
def t68726 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t68726_ok : checkTreeNode 11 72 9 [2,7,0,0,1,3,0,0,5,6] [8] [] t68726 = true := by
  decide +kernel
def t37085 : CertTree := (.branch false t68762 [(1,t68763),(2,t68764),(3,t68765),(6,t68766)])
theorem t37085_ok : checkTreeNode 11 72 8 [2,0,0,0,1,3,0,7,6,5] [] [] t37085 = true := by
  dsimp only [t37085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68762_ok,t68763_ok,t68764_ok,t68765_ok,t68766_ok]
  decide +kernel
def t37084 : CertTree := (.conflictDup 4 7 8 10)
theorem t37084_ok : checkTreeNode 11 72 8 [2,0,0,0,1,3,7,0,6,5] [] [] t37084 = true := by
  decide +kernel
def t37083 : CertTree := (.conflictDup 3 6 8 10)
theorem t37083_ok : checkTreeNode 11 72 8 [2,0,0,7,1,3,0,0,6,5] [] [] t37083 = true := by
  decide +kernel
def t37082 : CertTree := (.branch false t68757 [(1,t68758),(3,t68759),(6,t68760),(7,t68761)])
theorem t37082_ok : checkTreeNode 11 72 8 [2,0,7,0,1,3,0,0,6,5] [] [] t37082 = true := by
  dsimp only [t37082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68757_ok,t68758_ok,t68759_ok,t68760_ok,t68761_ok]
  decide +kernel
def t37081 : CertTree := (.branch false t68752 [(2,t68753),(3,t68754),(6,t68755),(7,t68756)])
theorem t37081_ok : checkTreeNode 11 72 8 [2,7,0,0,1,3,0,0,6,5] [] [] t37081 = true := by
  dsimp only [t37081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68752_ok,t68753_ok,t68754_ok,t68755_ok,t68756_ok]
  decide +kernel
def t37080 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e6962882),(2,p 0xaaa41cc1ce51a5922082),(2,p 0x54f1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t37080_ok : checkTreeNode 11 72 8 [2,0,0,0,1,3,0,0,6,5] [7] [] t37080 = true := by
  decide +kernel
def t37079 : CertTree := (.branch false t68747 [(1,t68748),(2,t68749),(3,t68750),(6,t68751)])
theorem t37079_ok : checkTreeNode 11 72 8 [2,0,0,0,1,3,0,6,7,5] [] [] t37079 = true := by
  dsimp only [t37079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68747_ok,t68748_ok,t68749_ok,t68750_ok,t68751_ok]
  decide +kernel
def t37078 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t37078_ok : checkTreeNode 11 72 8 [2,0,0,0,1,3,7,6,0,5] [] [] t37078 = true := by
  decide +kernel
def t37077 : CertTree := (.dual 10004 [(290,p 0xa94941528e614728a39079a3082),(435,p 0xa94941520e610728839069a2882),(724,p 0xa92940739c48a1082),(870,p 0x29290a1082)] [])
theorem t37077_ok : checkTreeNode 11 72 8 [2,0,0,7,1,3,0,6,0,5] [] [] t37077 = true := by
  decide +kernel
def t37076 : CertTree := (.dual 10005 [(667,p 0xa94941528e61472911c831a3082),(3333,p 0x94a41084)] [])
theorem t37076_ok : checkTreeNode 11 72 8 [2,0,7,0,1,3,0,6,0,5] [] [] t37076 = true := by
  decide +kernel
def t37075 : CertTree := (.dual 9997 [(714,p 0xa94941528e614729134618830c2),(1429,p 0x94a418c6)] [])
theorem t37075_ok : checkTreeNode 11 72 8 [2,7,0,0,1,3,0,6,0,5] [] [] t37075 = true := by
  decide +kernel
def t37074 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t37074_ok : checkTreeNode 11 72 8 [2,0,0,0,1,3,0,6,0,5] [7] [] t37074 = true := by
  decide +kernel
def t37073 : CertTree := (.branch false t68742 [(1,t68743),(3,t68744),(6,t68745),(7,t68746)])
theorem t37073_ok : checkTreeNode 11 72 8 [2,0,6,0,1,3,0,0,7,5] [] [] t37073 = true := by
  dsimp only [t37073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68742_ok,t68743_ok,t68744_ok,t68745_ok,t68746_ok]
  decide +kernel
def t37072 : CertTree := (.dual 10005 [(667,p 0xa94941528e61472911c831a3082),(3333,p 0x94a41084)] [])
theorem t37072_ok : checkTreeNode 11 72 8 [2,0,6,0,1,3,0,7,0,5] [] [] t37072 = true := by
  decide +kernel
def t37071 : CertTree := (.dual 9996 [(616,p 0xaaa520e290614828f1c831a3082),(274,p 0xaaa4a0e210610828d14830e1882),(685,p 0x1521080e1882)] [])
theorem t37071_ok : checkTreeNode 11 72 8 [2,0,6,0,1,3,7,0,0,5] [] [] t37071 = true := by
  decide +kernel
def t37070 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t37070_ok : checkTreeNode 11 72 8 [2,0,6,7,1,3,0,0,0,5] [] [] t37070 = true := by
  decide +kernel
def t37069 : CertTree := (.dual 9997 [(714,p 0xaaaa94730a39478e41862083102),(1429,p 0x264210)] [])
theorem t37069_ok : checkTreeNode 11 72 8 [2,7,6,0,1,3,0,0,0,5] [] [] t37069 = true := by
  decide +kernel
def t37068 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t37068_ok : checkTreeNode 11 72 8 [2,0,6,0,1,3,0,0,0,5] [7] [] t37068 = true := by
  decide +kernel
def t37067 : CertTree := (.advance 0 2 t68741)
theorem t37067_ok : checkTreeNode 11 72 8 [2,6,0,0,1,3,0,0,7,5] [] [] t37067 = true := by
  dsimp only [t37067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68741_ok]
  decide +kernel
def t37066 : CertTree := (.dual 10005 [(667,p 0xa94941528e61472913c618830c2),(1333,p 0x94a418c6),(2000,p 0x4a52)] [])
theorem t37066_ok : checkTreeNode 11 72 8 [2,6,0,0,1,3,0,7,0,5] [] [] t37066 = true := by
  decide +kernel
def t37065 : CertTree := (.dual 9998 [(526,p 0xaaa520e29061482913c618830c2),(1053,p 0x2a990838b1c318818c2),(1579,p 0x4a52)] [])
theorem t37065_ok : checkTreeNode 11 72 8 [2,6,0,0,1,3,7,0,0,5] [] [] t37065 = true := by
  decide +kernel
def t37064 : CertTree := (.conflictDup 0 2 3 5)
theorem t37064_ok : checkTreeNode 11 72 8 [2,6,0,7,1,3,0,0,0,5] [] [] t37064 = true := by
  decide +kernel
def t37063 : CertTree := (.dual 10005 [(667,p 0xaaaa94730a39488e41862083102),(1333,p 0x264210),(2000,p 0x4a52)] [])
theorem t37063_ok : checkTreeNode 11 72 8 [2,6,7,0,1,3,0,0,0,5] [] [] t37063 = true := by
  decide +kernel
def t37062 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t37062_ok : checkTreeNode 11 72 8 [2,6,0,0,1,3,0,0,0,5] [7] [] t37062 = true := by
  decide +kernel
def t37061 : CertTree := (.branch false t68736 [(1,t68737),(2,t68738),(3,t68739),(6,t68740)])
theorem t37061_ok : checkTreeNode 11 72 8 [2,0,0,0,1,3,0,7,5,6] [] [] t37061 = true := by
  dsimp only [t37061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68736_ok,t68737_ok,t68738_ok,t68739_ok,t68740_ok]
  decide +kernel
def t37060 : CertTree := (.conflictDup 4 7 8 10)
theorem t37060_ok : checkTreeNode 11 72 8 [2,0,0,0,1,3,7,0,5,6] [] [] t37060 = true := by
  decide +kernel
def t37059 : CertTree := (.conflictDup 3 6 8 10)
theorem t37059_ok : checkTreeNode 11 72 8 [2,0,0,7,1,3,0,0,5,6] [] [] t37059 = true := by
  decide +kernel
def t37058 : CertTree := (.branch false t68731 [(1,t68732),(3,t68733),(6,t68734),(7,t68735)])
theorem t37058_ok : checkTreeNode 11 72 8 [2,0,7,0,1,3,0,0,5,6] [] [] t37058 = true := by
  dsimp only [t37058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68731_ok,t68732_ok,t68733_ok,t68734_ok,t68735_ok]
  decide +kernel
def t37057 : CertTree := (.branch false t68726 [(2,t68727),(3,t68728),(6,t68729),(7,t68730)])
theorem t37057_ok : checkTreeNode 11 72 8 [2,7,0,0,1,3,0,0,5,6] [] [] t37057 = true := by
  dsimp only [t37057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68726_ok,t68727_ok,t68728_ok,t68729_ok,t68730_ok]
  decide +kernel
def t37056 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e6962882),(2,p 0xaaa41cc1ce51a5922082),(2,p 0x54f1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t37056_ok : checkTreeNode 11 72 8 [2,0,0,0,1,3,0,0,5,6] [7] [] t37056 = true := by
  decide +kernel
def t17299 : CertTree := (.branch false t37080 [(1,t37081),(2,t37082),(3,t37083),(6,t37084),(7,t37085)])
theorem t17299_ok : checkTreeNode 11 72 7 [2,0,0,0,1,3,0,0,6,5] [] [] t17299 = true := by
  dsimp only [t17299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37080_ok,t37081_ok,t37082_ok,t37083_ok,t37084_ok,t37085_ok]
  decide +kernel
def t17298 : CertTree := (.branch false t37074 [(1,t37075),(2,t37076),(3,t37077),(6,t37078),(8,t37079)])
theorem t17298_ok : checkTreeNode 11 72 7 [2,0,0,0,1,3,0,6,0,5] [] [] t17298 = true := by
  dsimp only [t17298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37074_ok,t37075_ok,t37076_ok,t37077_ok,t37078_ok,t37079_ok]
  decide +kernel
def t17297 : CertTree := (.dual 9998 [(476,p 0x1554a41c520c29052279e3082),(476,p 0x1554941c420c21051a58e1882),(477,p 0x54842038e1082)] [])
theorem t17297_ok : checkTreeNode 11 72 7 [2,0,0,0,1,3,6,0,0,5] [] [] t17297 = true := by
  decide +kernel
def t17296 : CertTree := (.dual 10000 [(312,p 0x1555528e612728939079a3082),(313,p 0x1555524e610728839069a3082),(938,p 0x154c739c48a1082),(156,p 0x1544739c48a1082),(781,p 0x5511ce70a1082)] [])
theorem t17296_ok : checkTreeNode 11 72 7 [2,0,0,6,1,3,0,0,0,5] [] [] t17296 = true := by
  decide +kernel
def t17295 : CertTree := (.branch false t37068 [(1,t37069),(3,t37070),(6,t37071),(7,t37072),(8,t37073)])
theorem t17295_ok : checkTreeNode 11 72 7 [2,0,6,0,1,3,0,0,0,5] [] [] t17295 = true := by
  dsimp only [t17295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37068_ok,t37069_ok,t37070_ok,t37071_ok,t37072_ok,t37073_ok]
  decide +kernel
def t17294 : CertTree := (.branch false t37062 [(2,t37063),(3,t37064),(6,t37065),(7,t37066),(8,t37067)])
theorem t17294_ok : checkTreeNode 11 72 7 [2,6,0,0,1,3,0,0,0,5] [] [] t17294 = true := by
  dsimp only [t17294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37062_ok,t37063_ok,t37064_ok,t37065_ok,t37066_ok,t37067_ok]
  decide +kernel
def t17293 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc20e51e6962882),(2,p 0x2aaaa41cc1ce51a5922082),(2,p 0x1554f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t17293_ok : checkTreeNode 11 72 7 [2,0,0,0,1,3,0,0,0,5] [6] [] t17293 = true := by
  decide +kernel
def t17292 : CertTree := (.branch false t37056 [(1,t37057),(2,t37058),(3,t37059),(6,t37060),(7,t37061)])
theorem t17292_ok : checkTreeNode 11 72 7 [2,0,0,0,1,3,0,0,5,6] [] [] t17292 = true := by
  dsimp only [t17292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37056_ok,t37057_ok,t37058_ok,t37059_ok,t37060_ok,t37061_ok]
  decide +kernel
def t17291 : CertTree := (.dual 9998 [(256,p 0x2a529229482a51cc28e52269a3082),(257,p 0x2a529229482a51cc28e52269a2882),(256,p 0x2a529229482a49cc24e51e69a2882),(1282,p 0xa52838a1082),(257,p 0xa5281084)] [])
theorem t17291_ok : checkTreeNode 11 72 7 [2,0,0,0,1,3,0,6,5,0] [] [] t17291 = true := by
  decide +kernel
def t17290 : CertTree := (.dual 10005 [(556,p 0x2a529254a41c520c29051e69a3082),(555,p 0x2a529229081a38e1882),(556,p 0x2a529229081638e1882),(3333,p 0x5294)] [])
theorem t17290_ok : checkTreeNode 11 72 7 [2,0,0,0,1,3,6,0,5,0] [] [] t17290 = true := by
  decide +kernel
def t17289 : CertTree := (.dual 9998 [(833,p 0x2a529255528e61072873906962882),(834,p 0x2a52924c739c48a1082),(833,p 0x1529490a1082)] [])
theorem t17289_ok : checkTreeNode 11 72 7 [2,0,0,6,1,3,0,0,5,0] [] [] t17289 = true := by
  decide +kernel
def t17288 : CertTree := (.dual 10000 [(714,p 0x2a529255528e614728f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t17288_ok : checkTreeNode 11 72 7 [2,0,6,0,1,3,0,0,5,0] [] [] t17288 = true := by
  decide +kernel
def t17287 : CertTree := (.dual 10005 [(667,p 0x2a529255528e61472913c618830c2),(1333,p 0x14a50842018c6)] [])
theorem t17287_ok : checkTreeNode 11 72 7 [2,6,0,0,1,3,0,0,5,0] [] [] t17287 = true := by
  decide +kernel
def t17286 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc20e51e6962882),(2,p 0x54a524aaa41cc1ce51a5922082),(2,p 0x2a529254f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t17286_ok : checkTreeNode 11 72 7 [2,0,0,0,1,3,0,0,5,0] [6] [] t17286 = true := by
  decide +kernel
def t6109 : CertTree := (.branch false t17293 [(1,t17294),(2,t17295),(3,t17296),(6,t17297),(7,t17298),(8,t17299)])
theorem t6109_ok : checkTreeNode 11 72 6 [2,0,0,0,1,3,0,0,0,5] [] [] t6109 = true := by
  dsimp only [t6109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17293_ok,t17294_ok,t17295_ok,t17296_ok,t17297_ok,t17298_ok,t17299_ok]
  decide +kernel
def t6108 : CertTree := (.branch false t17286 [(1,t17287),(2,t17288),(3,t17289),(6,t17290),(7,t17291),(9,t17292)])
theorem t6108_ok : checkTreeNode 11 72 6 [2,0,0,0,1,3,0,0,5,0] [] [] t6108 = true := by
  dsimp only [t6108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17286_ok,t17287_ok,t17288_ok,t17289_ok,t17290_ok,t17291_ok,t17292_ok]
  decide +kernel
def t6107 : CertTree := (.dual 9998 [(714,p 0x55529282a51cc28e52269a3082),(1429,p 0x5494a438a1082)] [])
theorem t6107_ok : checkTreeNode 11 72 6 [2,0,0,0,1,3,0,5,0,0] [] [] t6107 = true := by
  decide +kernel
def t6106 : CertTree := (.dual 10005 [(556,p 0x55554a41c520c29051e69a3082),(555,p 0x55529081a38e1882),(556,p 0x55529081638e1882),(3333,p 0x5294)] [])
theorem t6106_ok : checkTreeNode 11 72 6 [2,0,0,0,1,3,5,0,0,0] [] [] t6106 = true := by
  decide +kernel
def t6105 : CertTree := (.dual 10005 [(556,p 0x55555528e614728739069a3082),(555,p 0x2aaaa78e730739438e1882),(556,p 0x155553c739838e1882),(3333,p 0x5294)] [])
theorem t6105_ok : checkTreeNode 11 72 6 [2,0,0,5,1,3,0,0,0,0] [] [] t6105 = true := by
  decide +kernel
def t6104 : CertTree := (.dual 9998 [(714,p 0x55555528e614728f1c831a3082),(1429,p 0x55321080a1082)] [])
theorem t6104_ok : checkTreeNode 11 72 6 [2,0,5,0,1,3,0,0,0,0] [] [] t6104 = true := by
  decide +kernel
def t6103 : CertTree := (.dual 10005 [(667,p 0x55555528e61472913c618830c2),(1333,p 0x154c842018c6),(2000,p 0x2a4a52)] [])
theorem t6103_ok : checkTreeNode 11 72 6 [2,5,0,0,1,3,0,0,0,0] [] [] t6103 = true := by
  decide +kernel
def t6102 : CertTree := (.dual 30 [(1,p 0xaaaaaa51cc20e51e6962882),(2,p 0xaaaaaa41cc1ce51a5922082),(2,p 0x55554f1ce61638e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t6102_ok : checkTreeNode 11 72 6 [2,0,0,0,1,3,0,0,0,0] [5] [] t6102 = true := by
  decide +kernel
def t1700 : CertTree := (.branch false t6102 [(1,t6103),(2,t6104),(3,t6105),(6,t6106),(7,t6107),(8,t6108),(9,t6109)])
theorem t1700_ok : checkTreeNode 11 72 5 [2,0,0,0,1,3,0,0,0,0] [] [] t1700 = true := by
  dsimp only [t1700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6102_ok,t6103_ok,t6104_ok,t6105_ok,t6106_ok,t6107_ok,t6108_ok,t6109_ok]
  decide +kernel
def t333 : CertTree := (.dual 9999 [(571,p 0xaaaaaa51cc28e51e68c310d),(858,p 0xaaaa9e39cc1ce51a3863107),(285,p 0x155484203863105),(286,p 0x2a9908405),(2857,p 0x14a503)] [])
theorem t333_ok : checkTreeNode 11 72 4 [0,2,0,0,1,3,0,0,0,0] [] [] t333 = true := by
  decide +kernel
def t332 : CertTree := (.dual 10002 [(370,p 0xaaaaaa990628831068c310d),(618,p 0xaaaaaa88e628731058a310b),(61,p 0x155533cd18c50c6205),(247,p 0x2aaa678c6305),(432,p 0x2aaa278c6305),(247,p 0xaaa88e7385),(62,p 0x2aa908405),(617,p 0x2a9908405),(679,p 0xa929485)] [])
theorem t332_ok : checkTreeNode 11 72 4 [0,2,0,3,1,0,0,0,0,0] [] [] t332 = true := by
  decide +kernel
def t331 : CertTree := (.dual 10001 [(667,p 0xaaaaaa890628d14830a410b),(666,p 0xaaaaa678e628b14830a4107),(1334,p 0xaaa89e68c6287),(666,p 0x14a503)] [])
theorem t331_ok : checkTreeNode 11 72 4 [0,2,3,0,1,0,0,0,0,0] [] [] t331 = true := by
  decide +kernel
def t329 : CertTree := (.dual 30 [(1,p 0x1555555520c51e68a310b),(2,p 0x155555511cc51a5883109),(2,p 0x155553cf18c5163863107),(1,p 0xa94948f18c6084205),(9,p 0x14a503)] [])
theorem t329_ok : checkTreeNode 11 72 4 [0,2,0,0,1,0,0,0,0,0] [3] [] t329 = true := by
  decide +kernel
def t324 : CertTree := (.advance 4 6 t1700)
theorem t324_ok : checkTreeNode 11 72 4 [2,0,0,0,1,3,0,0,0,0] [] [] t324 = true := by
  dsimp only [t324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1700_ok]
  decide +kernel
end Pure11L72
