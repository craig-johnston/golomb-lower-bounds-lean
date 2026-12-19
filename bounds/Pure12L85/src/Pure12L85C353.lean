import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t196272 : CertTree := (.conflictDup 5 8 8 10)
theorem t196272_ok : checkTreeNode 12 85 14 [1,10,4,0,6,12,5,3,13,7,2] [] [] t196272 = true := by
  decide +kernel
def t196271 : CertTree := (.conflictDup 2 4 5 7)
theorem t196271_ok : checkTreeNode 12 85 14 [1,10,4,13,6,12,5,3,0,7,2] [] [] t196271 = true := by
  decide +kernel
def t196270 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196270_ok : checkTreeNode 12 85 14 [1,10,4,0,6,12,5,3,0,7,2] [13] [] t196270 = true := by
  decide +kernel
def t176044 : CertTree := (.conflictDup 0 3 7 9)
theorem t176044_ok : checkTreeNode 12 85 13 [1,10,4,0,6,0,5,3,12,7,2] [] [] t176044 = true := by
  decide +kernel
def t176043 : CertTree := (.branch false t196270 [(3,t196271),(8,t196272)])
theorem t176043_ok : checkTreeNode 12 85 13 [1,10,4,0,6,12,5,3,0,7,2] [] [] t176043 = true := by
  dsimp only [t176043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196270_ok,t196271_ok,t196272_ok]
  decide +kernel
def t176042 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x5cb4a04a4e4483143988)] [])
theorem t176042_ok : checkTreeNode 12 85 13 [1,10,4,12,6,0,5,3,0,7,2] [] [] t176042 = true := by
  decide +kernel
def t176041 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t176041_ok : checkTreeNode 12 85 13 [1,10,4,0,6,0,5,3,0,7,2] [12] [] t176041 = true := by
  decide +kernel
def t142507 : CertTree := (.branch false t176041 [(3,t176042),(5,t176043),(8,t176044)])
theorem t142507_ok : checkTreeNode 12 85 12 [1,10,4,0,6,0,5,3,0,7,2] [] [] t142507 = true := by
  dsimp only [t142507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176041_ok,t176042_ok,t176043_ok,t176044_ok]
  decide +kernel
def t142506 : CertTree := (.conflictDup 0 3 7 9)
theorem t142506_ok : checkTreeNode 12 85 12 [1,9,4,0,7,5,0,3,11,6,2] [] [] t142506 = true := by
  decide +kernel
def t142505 : CertTree := (.conflictDup 0 3 6 8)
theorem t142505_ok : checkTreeNode 12 85 12 [1,9,4,0,7,5,11,3,0,6,2] [] [] t142505 = true := by
  decide +kernel
def t142504 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t142504_ok : checkTreeNode 12 85 12 [1,9,4,11,7,5,0,3,0,6,2] [] [] t142504 = true := by
  decide +kernel
def t142503 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t142503_ok : checkTreeNode 12 85 12 [1,9,4,0,7,5,0,3,0,6,2] [11] [] t142503 = true := by
  decide +kernel
def t142502 : CertTree := (.conflictDup 5 8 8 11)
theorem t142502_ok : checkTreeNode 12 85 12 [1,0,4,0,5,9,7,3,11,6,2] [] [] t142502 = true := by
  decide +kernel
def t142501 : CertTree := (.conflictDup 3 5 5 7)
theorem t142501_ok : checkTreeNode 12 85 12 [1,0,4,11,5,9,7,3,0,6,2] [] [] t142501 = true := by
  decide +kernel
def t142500 : CertTree := (.conflictDup 0 3 5 7)
theorem t142500_ok : checkTreeNode 12 85 12 [1,11,4,0,5,9,7,3,0,6,2] [] [] t142500 = true := by
  decide +kernel
def t142499 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t142499_ok : checkTreeNode 12 85 12 [1,0,4,0,5,9,7,3,0,6,2] [11] [] t142499 = true := by
  decide +kernel
def t142498 : CertTree := (.conflictDup 0 3 7 9)
theorem t142498_ok : checkTreeNode 12 85 12 [1,9,4,0,5,7,0,3,11,6,2] [] [] t142498 = true := by
  decide +kernel
def t142497 : CertTree := (.conflictDup 0 3 6 8)
theorem t142497_ok : checkTreeNode 12 85 12 [1,9,4,0,5,7,11,3,0,6,2] [] [] t142497 = true := by
  decide +kernel
def t142496 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t142496_ok : checkTreeNode 12 85 12 [1,9,4,11,5,7,0,3,0,6,2] [] [] t142496 = true := by
  decide +kernel
def t142495 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t142495_ok : checkTreeNode 12 85 12 [1,9,4,0,5,7,0,3,0,6,2] [11] [] t142495 = true := by
  decide +kernel
def t103417 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t103417_ok : checkTreeNode 12 85 11 [1,0,4,0,6,0,5,3,10,7,2] [] [] t103417 = true := by
  decide +kernel
def t103416 : CertTree := (.dual 13 [(1,p 0x5cb4a05a4e2d261292911c83162882)] [])
theorem t103416_ok : checkTreeNode 12 85 11 [1,0,4,0,6,10,5,3,0,7,2] [] [] t103416 = true := by
  decide +kernel
def t103415 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418818c3162882),(527,p 0x2e5a502d2722418a1cc4162082)] [])
theorem t103415_ok : checkTreeNode 12 85 11 [1,0,4,10,6,0,5,3,0,7,2] [] [] t103415 = true := by
  decide +kernel
def t103414 : CertTree := (.advance 0 2 t142507)
theorem t103414_ok : checkTreeNode 12 85 11 [1,10,4,0,6,0,5,3,0,7,2] [] [] t103414 = true := by
  dsimp only [t103414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142507_ok]
  decide +kernel
def t103413 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t103413_ok : checkTreeNode 12 85 11 [1,0,4,0,6,0,5,3,0,7,2] [10] [] t103413 = true := by
  decide +kernel
def t103412 : CertTree := (.branch false t142503 [(3,t142504),(6,t142505),(8,t142506)])
theorem t103412_ok : checkTreeNode 12 85 11 [1,9,4,0,7,5,0,3,0,6,2] [] [] t103412 = true := by
  dsimp only [t103412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142503_ok,t142504_ok,t142505_ok,t142506_ok]
  decide +kernel
def t103411 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103411_ok : checkTreeNode 12 85 11 [1,0,4,7,0,5,9,3,10,6,2] [] [] t103411 = true := by
  decide +kernel
def t103410 : CertTree := (.conflictDup 3 5 5 8)
theorem t103410_ok : checkTreeNode 12 85 11 [1,0,4,7,10,5,9,3,0,6,2] [] [] t103410 = true := by
  decide +kernel
def t103409 : CertTree := (.conflictDup 1 3 5 7)
theorem t103409_ok : checkTreeNode 12 85 11 [1,10,4,7,0,5,9,3,0,6,2] [] [] t103409 = true := by
  decide +kernel
def t103408 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103408_ok : checkTreeNode 12 85 11 [1,0,4,7,0,5,9,3,0,6,2] [10] [] t103408 = true := by
  decide +kernel
def t103407 : CertTree := (.branch false t142499 [(1,t142500),(3,t142501),(8,t142502)])
theorem t103407_ok : checkTreeNode 12 85 11 [1,0,4,0,5,9,7,3,0,6,2] [] [] t103407 = true := by
  dsimp only [t103407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142499_ok,t142500_ok,t142501_ok,t142502_ok]
  decide +kernel
def t103406 : CertTree := (.branch false t142495 [(3,t142496),(6,t142497),(8,t142498)])
theorem t103406_ok : checkTreeNode 12 85 11 [1,9,4,0,5,7,0,3,0,6,2] [] [] t103406 = true := by
  dsimp only [t103406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142495_ok,t142496_ok,t142497_ok,t142498_ok]
  decide +kernel
def t65419 : CertTree := (.branch false t103413 [(1,t103414),(3,t103415),(5,t103416),(8,t103417)])
theorem t65419_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,5,3,0,7,2] [] [] t65419 = true := by
  dsimp only [t65419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103413_ok,t103414_ok,t103415_ok,t103416_ok,t103417_ok]
  decide +kernel
def t65418 : CertTree := (.conflictDup 4 6 7 9)
theorem t65418_ok : checkTreeNode 12 85 10 [1,0,4,0,7,5,0,3,9,6,2] [] [] t65418 = true := by
  decide +kernel
def t65417 : CertTree := (.conflictDup 4 6 6 8)
theorem t65417_ok : checkTreeNode 12 85 10 [1,0,4,0,7,5,9,3,0,6,2] [] [] t65417 = true := by
  decide +kernel
def t65416 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65416_ok : checkTreeNode 12 85 10 [1,0,4,9,7,5,0,3,0,6,2] [] [] t65416 = true := by
  decide +kernel
def t65415 : CertTree := (.advance 0 2 t103412)
theorem t65415_ok : checkTreeNode 12 85 10 [1,9,4,0,7,5,0,3,0,6,2] [] [] t65415 = true := by
  dsimp only [t65415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103412_ok]
  decide +kernel
def t65414 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65414_ok : checkTreeNode 12 85 10 [1,0,4,0,7,5,0,3,0,6,2] [9] [] t65414 = true := by
  decide +kernel
def t65413 : CertTree := (.dual 10002 [(556,p 0x1320e61e314818a3122082),(277,p 0x1320e61e314814a3122082),(556,p 0x1120e61e314814a3122082),(278,p 0x111ce61a294814a3122082)] [])
theorem t65413_ok : checkTreeNode 12 85 10 [1,0,4,7,0,5,0,3,9,6,2] [] [] t65413 = true := by
  decide +kernel
def t65412 : CertTree := (.branch false t103408 [(1,t103409),(4,t103410),(8,t103411)])
theorem t65412_ok : checkTreeNode 12 85 10 [1,0,4,7,0,5,9,3,0,6,2] [] [] t65412 = true := by
  dsimp only [t65412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103408_ok,t103409_ok,t103410_ok,t103411_ok]
  decide +kernel
def t65411 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65411_ok : checkTreeNode 12 85 10 [1,0,4,7,9,5,0,3,0,6,2] [] [] t65411 = true := by
  decide +kernel
def t65410 : CertTree := (.dual 10000 [(476,p 0x172d282241cc3c62903146),(476,p 0x172d282241cc3462902946),(1429,p 0xa92941120e61a2948)] [])
theorem t65410_ok : checkTreeNode 12 85 10 [1,9,4,7,0,5,0,3,0,6,2] [] [] t65410 = true := by
  decide +kernel
def t65409 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t65409_ok : checkTreeNode 12 85 10 [1,0,4,7,0,5,0,3,0,6,2] [9] [] t65409 = true := by
  decide +kernel
def t65408 : CertTree := (.conflictDup 0 3 9 11)
theorem t65408_ok : checkTreeNode 12 85 10 [1,6,4,0,8,5,0,3,0,9,2] [] [] t65408 = true := by
  decide +kernel
def t65407 : CertTree := (.dual 9998 [(714,p 0xb96a48b520992730839468c41852082902),(1429,p 0x16a50839c2108),(1428,p 0x16a50739c2108)] [])
theorem t65407_ok : checkTreeNode 12 85 10 [1,6,4,0,8,5,0,3,9,0,2] [] [] t65407 = true := by
  decide +kernel
def t65406 : CertTree := (.dual 9998 [(714,p 0x5d72d2812938949868c41852082902),(2143,p 0x174c94a02108),(714,p 0xb5282108)] [])
theorem t65406_ok : checkTreeNode 12 85 10 [1,6,4,0,8,5,9,3,0,0,2] [] [] t65406 = true := by
  decide +kernel
def t65405 : CertTree := (.conflictDup 2 4 4 6)
theorem t65405_ok : checkTreeNode 12 85 10 [1,6,4,9,8,5,0,3,0,0,2] [] [] t65405 = true := by
  decide +kernel
def t65404 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t65404_ok : checkTreeNode 12 85 10 [1,6,4,0,8,5,0,3,0,0,2] [9] [] t65404 = true := by
  decide +kernel
def t65403 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65403_ok : checkTreeNode 12 85 10 [1,0,4,0,5,0,7,3,9,6,2] [] [] t65403 = true := by
  decide +kernel
def t65402 : CertTree := (.advance 6 8 t103407)
theorem t65402_ok : checkTreeNode 12 85 10 [1,0,4,0,5,9,7,3,0,6,2] [] [] t65402 = true := by
  dsimp only [t65402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103407_ok]
  decide +kernel
def t65401 : CertTree := (.dual 10000 [(370,p 0x5cb4a05a4e44831441881cc3162882),(741,p 0x2e5a502d2722418a1cc4162882),(556,p 0xa1082)] [])
theorem t65401_ok : checkTreeNode 12 85 10 [1,0,4,9,5,0,7,3,0,6,2] [] [] t65401 = true := by
  decide +kernel
def t65400 : CertTree := (.conflictDup 0 2 6 8)
theorem t65400_ok : checkTreeNode 12 85 10 [1,9,4,0,5,0,7,3,0,6,2] [] [] t65400 = true := by
  decide +kernel
def t65399 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65399_ok : checkTreeNode 12 85 10 [1,0,4,0,5,0,7,3,0,6,2] [9] [] t65399 = true := by
  decide +kernel
def t65398 : CertTree := (.conflictDup 4 6 7 9)
theorem t65398_ok : checkTreeNode 12 85 10 [1,0,4,0,5,7,0,3,9,6,2] [] [] t65398 = true := by
  decide +kernel
def t65397 : CertTree := (.conflictDup 4 6 6 8)
theorem t65397_ok : checkTreeNode 12 85 10 [1,0,4,0,5,7,9,3,0,6,2] [] [] t65397 = true := by
  decide +kernel
def t65396 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65396_ok : checkTreeNode 12 85 10 [1,0,4,9,5,7,0,3,0,6,2] [] [] t65396 = true := by
  decide +kernel
def t65395 : CertTree := (.advance 0 2 t103406)
theorem t65395_ok : checkTreeNode 12 85 10 [1,9,4,0,5,7,0,3,0,6,2] [] [] t65395 = true := by
  dsimp only [t65395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103406_ok]
  decide +kernel
def t65394 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65394_ok : checkTreeNode 12 85 10 [1,0,4,0,5,7,0,3,0,6,2] [9] [] t65394 = true := by
  decide +kernel
def t35094 : CertTree := (.advance 9 11 t65419)
theorem t35094_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,5,3,0,7,2] [] [] t35094 = true := by
  dsimp only [t35094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65419_ok]
  decide +kernel
def t35093 : CertTree := (.branch false t65414 [(1,t65415),(3,t65416),(6,t65417),(8,t65418)])
theorem t35093_ok : checkTreeNode 12 85 9 [1,0,4,0,7,5,0,3,0,6,2] [] [] t35093 = true := by
  dsimp only [t35093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65414_ok,t65415_ok,t65416_ok,t65417_ok,t65418_ok]
  decide +kernel
def t35092 : CertTree := (.branch false t65409 [(1,t65410),(4,t65411),(6,t65412),(8,t65413)])
theorem t35092_ok : checkTreeNode 12 85 9 [1,0,4,7,0,5,0,3,0,6,2] [] [] t35092 = true := by
  dsimp only [t35092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65409_ok,t65410_ok,t65411_ok,t65412_ok,t65413_ok]
  decide +kernel
def t35091 : CertTree := (.conflictDup 4 6 7 9)
theorem t35091_ok : checkTreeNode 12 85 9 [1,0,4,0,6,5,0,3,8,7,2] [] [] t35091 = true := by
  decide +kernel
def t35090 : CertTree := (.conflictDup 4 6 6 8)
theorem t35090_ok : checkTreeNode 12 85 9 [1,0,4,0,6,5,8,3,0,7,2] [] [] t35090 = true := by
  decide +kernel
def t35089 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t35089_ok : checkTreeNode 12 85 9 [1,0,4,8,6,5,0,3,0,7,2] [] [] t35089 = true := by
  decide +kernel
def t35088 : CertTree := (.conflictDup 0 2 9 11)
theorem t35088_ok : checkTreeNode 12 85 9 [1,8,4,0,6,5,0,3,0,7,2] [] [] t35088 = true := by
  decide +kernel
def t35087 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t35087_ok : checkTreeNode 12 85 9 [1,0,4,0,6,5,0,3,0,7,2] [8] [] t35087 = true := by
  decide +kernel
def t35086 : CertTree := (.dual 10001 [(213,p 0x1728e622314818a3122082),(319,p 0x1320e61e314818a3122082),(319,p 0x1120e61e314814a30e1882),(1383,p 0x88e730d14a40e1882)] [])
theorem t35086_ok : checkTreeNode 12 85 9 [1,0,4,6,0,5,0,3,8,7,2] [] [] t35086 = true := by
  decide +kernel
def t35085 : CertTree := (.dual 40 [(1,p 0x5cb4a05a4e2d2622414820a31a3082),(4,p 0x2e5a5025271e314814a3122082),(3,p 0xa1082)] [])
theorem t35085_ok : checkTreeNode 12 85 9 [1,0,4,6,0,5,8,3,0,7,2] [] [] t35085 = true := by
  decide +kernel
def t35084 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t35084_ok : checkTreeNode 12 85 9 [1,0,4,6,8,5,0,3,0,7,2] [] [] t35084 = true := by
  decide +kernel
def t35083 : CertTree := (.conflictDup 0 2 9 11)
theorem t35083_ok : checkTreeNode 12 85 9 [1,8,4,6,0,5,0,3,0,7,2] [] [] t35083 = true := by
  decide +kernel
def t35082 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35082_ok : checkTreeNode 12 85 9 [1,0,4,6,0,5,0,3,0,7,2] [8] [] t35082 = true := by
  decide +kernel
def t35081 : CertTree := (.conflictDup 1 3 9 11)
theorem t35081_ok : checkTreeNode 12 85 9 [1,6,4,0,0,5,0,3,0,8,2] [] [] t35081 = true := by
  decide +kernel
def t35080 : CertTree := (.conflictDup 0 3 7 9)
theorem t35080_ok : checkTreeNode 12 85 9 [1,6,4,0,0,5,0,3,8,0,2] [] [] t35080 = true := by
  decide +kernel
def t35079 : CertTree := (.conflictDup 0 3 6 8)
theorem t35079_ok : checkTreeNode 12 85 9 [1,6,4,0,0,5,8,3,0,0,2] [] [] t35079 = true := by
  decide +kernel
def t35078 : CertTree := (.branch false t65404 [(3,t65405),(6,t65406),(8,t65407),(9,t65408)])
theorem t35078_ok : checkTreeNode 12 85 9 [1,6,4,0,8,5,0,3,0,0,2] [] [] t35078 = true := by
  dsimp only [t35078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65404_ok,t65405_ok,t65406_ok,t65407_ok,t65408_ok]
  decide +kernel
def t35077 : CertTree := (.dual 8 [(1,p 0x5d72d282241cc3462902946),(1,p 0x2e992941120e61a2948)] [])
theorem t35077_ok : checkTreeNode 12 85 9 [1,6,4,8,0,5,0,3,0,0,2] [] [] t35077 = true := by
  decide +kernel
def t35076 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t35076_ok : checkTreeNode 12 85 9 [1,6,4,0,0,5,0,3,0,0,2] [8] [] t35076 = true := by
  decide +kernel
def t35075 : CertTree := (.branch false t65399 [(1,t65400),(3,t65401),(5,t65402),(8,t65403)])
theorem t35075_ok : checkTreeNode 12 85 9 [1,0,4,0,5,0,7,3,0,6,2] [] [] t35075 = true := by
  dsimp only [t35075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65399_ok,t65400_ok,t65401_ok,t65402_ok,t65403_ok]
  decide +kernel
def t35074 : CertTree := (.branch false t65394 [(1,t65395),(3,t65396),(6,t65397),(8,t65398)])
theorem t35074_ok : checkTreeNode 12 85 9 [1,0,4,0,5,7,0,3,0,6,2] [] [] t35074 = true := by
  dsimp only [t35074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65394_ok,t65395_ok,t65396_ok,t65397_ok,t65398_ok]
  decide +kernel
def t35073 : CertTree := (.conflictDup 4 6 7 9)
theorem t35073_ok : checkTreeNode 12 85 9 [1,0,4,0,5,6,0,3,8,7,2] [] [] t35073 = true := by
  decide +kernel
def t35072 : CertTree := (.conflictDup 4 6 6 8)
theorem t35072_ok : checkTreeNode 12 85 9 [1,0,4,0,5,6,8,3,0,7,2] [] [] t35072 = true := by
  decide +kernel
def t35071 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t35071_ok : checkTreeNode 12 85 9 [1,0,4,8,5,6,0,3,0,7,2] [] [] t35071 = true := by
  decide +kernel
def t35070 : CertTree := (.conflictDup 0 2 9 11)
theorem t35070_ok : checkTreeNode 12 85 9 [1,8,4,0,5,6,0,3,0,7,2] [] [] t35070 = true := by
  decide +kernel
def t35069 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t35069_ok : checkTreeNode 12 85 9 [1,0,4,0,5,6,0,3,0,7,2] [8] [] t35069 = true := by
  decide +kernel
def t35068 : CertTree := (.conflictDup 1 3 9 11)
theorem t35068_ok : checkTreeNode 12 85 9 [1,6,4,0,5,0,0,3,0,8,2] [] [] t35068 = true := by
  decide +kernel
def t35067 : CertTree := (.conflictDup 0 3 7 9)
theorem t35067_ok : checkTreeNode 12 85 9 [1,6,4,0,5,0,0,3,8,0,2] [] [] t35067 = true := by
  decide +kernel
def t35066 : CertTree := (.conflictDup 0 3 6 8)
theorem t35066_ok : checkTreeNode 12 85 9 [1,6,4,0,5,0,8,3,0,0,2] [] [] t35066 = true := by
  decide +kernel
def t35065 : CertTree := (.dual 10000 [(769,p 0x175cb4a0990730839468c41852082902),(2308,p 0x2e992940839c2108),(385,p 0x5a94)] [])
theorem t35065_ok : checkTreeNode 12 85 9 [1,6,4,0,5,8,0,3,0,0,2] [] [] t35065 = true := by
  decide +kernel
def t35064 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t35064_ok : checkTreeNode 12 85 9 [1,6,4,8,5,0,0,3,0,0,2] [] [] t35064 = true := by
  decide +kernel
def t35063 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t35063_ok : checkTreeNode 12 85 9 [1,6,4,0,5,0,0,3,0,0,2] [8] [] t35063 = true := by
  decide +kernel
def t35062 : CertTree := (.conflictDup 0 3 9 11)
theorem t35062_ok : checkTreeNode 12 85 9 [1,5,4,0,0,7,0,3,0,8,2] [] [] t35062 = true := by
  decide +kernel
def t35061 : CertTree := (.dual 10002 [(833,p 0x172d4916a41324e61e68a41842082102),(834,p 0x172d4916a41320e61a58841842082102),(2500,p 0x294a)] [])
theorem t35061_ok : checkTreeNode 12 85 9 [1,5,4,0,0,7,0,3,8,0,2] [] [] t35061 = true := by
  decide +kernel
def t35060 : CertTree := (.dual 2 [(1,p 0x174c94a06922106)] [])
theorem t35060_ok : checkTreeNode 12 85 9 [1,5,4,0,0,7,8,3,0,0,2] [] [] t35060 = true := by
  decide +kernel
def t35059 : CertTree := (.dual 10000 [(769,p 0x175cb4a0990730839468c41852082902),(2308,p 0x2e992940839c2108),(385,p 0x5a94)] [])
theorem t35059_ok : checkTreeNode 12 85 9 [1,5,4,0,8,7,0,3,0,0,2] [] [] t35059 = true := by
  decide +kernel
def t35058 : CertTree := (.dual 8 [(1,p 0x5d72d282241cc3462902946),(1,p 0x2e992941120e61a2948)] [])
theorem t35058_ok : checkTreeNode 12 85 9 [1,5,4,8,0,7,0,3,0,0,2] [] [] t35058 = true := by
  decide +kernel
def t35057 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t35057_ok : checkTreeNode 12 85 9 [1,5,4,0,0,7,0,3,0,0,2] [8] [] t35057 = true := by
  decide +kernel
def t35056 : CertTree := (.conflictDup 0 3 9 11)
theorem t35056_ok : checkTreeNode 12 85 9 [1,5,4,0,7,0,0,3,0,8,2] [] [] t35056 = true := by
  decide +kernel
def t35055 : CertTree := (.dual 9 [(1,p 0x172d4916a41344731468a41852082902),(3,p 0x294a1e318c)] [])
theorem t35055_ok : checkTreeNode 12 85 9 [1,5,4,0,7,0,0,3,8,0,2] [] [] t35055 = true := by
  decide +kernel
def t35054 : CertTree := (.dual 10000 [(1111,p 0x175cb4a04a4e44831468a41852082902),(370,p 0x5d325281a318a),(1112,p 0x5c94a4318c),(370,p 0x5494a4318c)] [])
theorem t35054_ok : checkTreeNode 12 85 9 [1,5,4,0,7,0,8,3,0,0,2] [] [] t35054 = true := by
  decide +kernel
def t35053 : CertTree := (.dual 10000 [(769,p 0x175cb4a0990730839468c41852082902),(2308,p 0x2e992940839c2108),(385,p 0x5a94)] [])
theorem t35053_ok : checkTreeNode 12 85 9 [1,5,4,0,7,8,0,3,0,0,2] [] [] t35053 = true := by
  decide +kernel
def t35052 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t35052_ok : checkTreeNode 12 85 9 [1,5,4,8,7,0,0,3,0,0,2] [] [] t35052 = true := by
  decide +kernel
def t35051 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t35051_ok : checkTreeNode 12 85 9 [1,5,4,0,7,0,0,3,0,0,2] [8] [] t35051 = true := by
  decide +kernel
def t17761 : CertTree := (.advance 6 8 t35094)
theorem t17761_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,5,3,0,7,2] [] [] t17761 = true := by
  dsimp only [t17761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35094_ok]
  decide +kernel
def t17760 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t17760_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,5,3,7,0,2] [] [] t17760 = true := by
  decide +kernel
def t17759 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t17759_ok : checkTreeNode 12 85 8 [1,0,4,0,6,7,5,3,0,0,2] [] [] t17759 = true := by
  decide +kernel
def t17758 : CertTree := (.dual 9998 [(526,p 0x175cb4a05a4e4c8314398818c3162882),(181,p 0x5d72d2816939320c5162882),(115,p 0x5d72d2816939320c5122082),(181,p 0x5d72d2816939120c5122082),(148,p 0x2e4a5220c60e1882),(148,p 0x5a9420c60e1882),(691,p 0x5a9418c60a1082)] [])
theorem t17758_ok : checkTreeNode 12 85 8 [1,0,4,7,6,0,5,3,0,0,2] [] [] t17758 = true := by
  decide +kernel
def t17757 : CertTree := (.conflictDup 0 2 6 8)
theorem t17757_ok : checkTreeNode 12 85 8 [1,7,4,0,6,0,5,3,0,0,2] [] [] t17757 = true := by
  decide +kernel
def t17756 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t17756_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,5,3,0,0,2] [7] [] t17756 = true := by
  decide +kernel
def t17755 : CertTree := (.dual 10001 [(1667,p 0x2641cc34d10830e1882),(833,p 0x1e39cc34d10830e1882)] [])
theorem t17755_ok : checkTreeNode 12 85 8 [1,0,4,0,0,5,0,3,7,6,2] [] [] t17755 = true := by
  decide +kernel
def t17754 : CertTree := (.dual 10001 [(189,p 0xb96940b49c5a4c4511c83162882),(660,p 0xb96940b49c4a4c44d1883122082),(1132,p 0x4a5234910830e1882)] [])
theorem t17754_ok : checkTreeNode 12 85 8 [1,0,4,0,0,5,7,3,0,6,2] [] [] t17754 = true := by
  decide +kernel
def t17753 : CertTree := (.advance 9 11 t35093)
theorem t17753_ok : checkTreeNode 12 85 8 [1,0,4,0,7,5,0,3,0,6,2] [] [] t17753 = true := by
  dsimp only [t17753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35093_ok]
  decide +kernel
def t17752 : CertTree := (.advance 9 11 t35092)
theorem t17752_ok : checkTreeNode 12 85 8 [1,0,4,7,0,5,0,3,0,6,2] [] [] t17752 = true := by
  dsimp only [t17752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35092_ok]
  decide +kernel
def t17751 : CertTree := (.conflictDup 0 2 9 11)
theorem t17751_ok : checkTreeNode 12 85 8 [1,7,4,0,0,5,0,3,0,6,2] [] [] t17751 = true := by
  decide +kernel
def t17750 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t17750_ok : checkTreeNode 12 85 8 [1,0,4,0,0,5,0,3,0,6,2] [7] [] t17750 = true := by
  decide +kernel
def t17749 : CertTree := (.branch false t35087 [(1,t35088),(3,t35089),(6,t35090),(8,t35091)])
theorem t17749_ok : checkTreeNode 12 85 8 [1,0,4,0,6,5,0,3,0,7,2] [] [] t17749 = true := by
  dsimp only [t17749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35087_ok,t35088_ok,t35089_ok,t35090_ok,t35091_ok]
  decide +kernel
def t17748 : CertTree := (.dual 10002 [(1087,p 0x172d4916a41324e610728d1883122082),(435,p 0xb96a48b52088e730b10830e1882),(435,p 0x2d4a0e1882)] [])
theorem t17748_ok : checkTreeNode 12 85 8 [1,0,4,0,6,5,0,3,7,0,2] [] [] t17748 = true := by
  decide +kernel
def t17747 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t17747_ok : checkTreeNode 12 85 8 [1,0,4,0,6,5,7,3,0,0,2] [] [] t17747 = true := by
  decide +kernel
def t17746 : CertTree := (.conflictDup 2 4 4 6)
theorem t17746_ok : checkTreeNode 12 85 8 [1,0,4,7,6,5,0,3,0,0,2] [] [] t17746 = true := by
  decide +kernel
def t17745 : CertTree := (.conflictDup 1 3 4 6)
theorem t17745_ok : checkTreeNode 12 85 8 [1,7,4,0,6,5,0,3,0,0,2] [] [] t17745 = true := by
  decide +kernel
def t17744 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t17744_ok : checkTreeNode 12 85 8 [1,0,4,0,6,5,0,3,0,0,2] [7] [] t17744 = true := by
  decide +kernel
def t17743 : CertTree := (.branch false t35082 [(1,t35083),(4,t35084),(6,t35085),(8,t35086)])
theorem t17743_ok : checkTreeNode 12 85 8 [1,0,4,6,0,5,0,3,0,7,2] [] [] t17743 = true := by
  dsimp only [t17743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35082_ok,t35083_ok,t35084_ok,t35085_ok,t35086_ok]
  decide +kernel
def t17742 : CertTree := (.conflictDup 2 4 7 9)
theorem t17742_ok : checkTreeNode 12 85 8 [1,0,4,6,0,5,0,3,7,0,2] [] [] t17742 = true := by
  decide +kernel
def t17741 : CertTree := (.conflictDup 2 4 6 8)
theorem t17741_ok : checkTreeNode 12 85 8 [1,0,4,6,0,5,7,3,0,0,2] [] [] t17741 = true := by
  decide +kernel
def t17740 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t17740_ok : checkTreeNode 12 85 8 [1,0,4,6,7,5,0,3,0,0,2] [] [] t17740 = true := by
  decide +kernel
def t17739 : CertTree := (.dual 10001 [(1667,p 0x5d725282241cc3462902946),(833,p 0xbae4a50448398314a)] [])
theorem t17739_ok : checkTreeNode 12 85 8 [1,7,4,6,0,5,0,3,0,0,2] [] [] t17739 = true := by
  decide +kernel
def t17738 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394818a3162882),(1,p 0x2eb96941320e61e314814a3122082),(2,p 0x175cb4a0890730f18a4122082),(3,p 0x5cb4a488e730d14a40e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t17738_ok : checkTreeNode 12 85 8 [1,0,4,6,0,5,0,3,0,0,2] [7] [] t17738 = true := by
  decide +kernel
def t17737 : CertTree := (.branch false t35076 [(3,t35077),(4,t35078),(6,t35079),(8,t35080),(9,t35081)])
theorem t17737_ok : checkTreeNode 12 85 8 [1,6,4,0,0,5,0,3,0,0,2] [] [] t17737 = true := by
  dsimp only [t17737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35076_ok,t35077_ok,t35078_ok,t35079_ok,t35080_ok,t35081_ok]
  decide +kernel
def t17736 : CertTree := (.dual 10000 [(111,p 0x2eb90628d1883122082),(1111,p 0x2688e628d1483122082),(667,p 0x89e318a14840e1882),(111,p 0x318c)] [])
theorem t17736_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,0,3,7,6,2] [] [] t17736 = true := by
  decide +kernel
def t17735 : CertTree := (.advance 9 11 t35075)
theorem t17735_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,7,3,0,6,2] [] [] t17735 = true := by
  dsimp only [t17735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35075_ok]
  decide +kernel
def t17734 : CertTree := (.advance 9 11 t35074)
theorem t17734_ok : checkTreeNode 12 85 8 [1,0,4,0,5,7,0,3,0,6,2] [] [] t17734 = true := by
  dsimp only [t17734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35074_ok]
  decide +kernel
def t17733 : CertTree := (.dual 10001 [(156,p 0xb96941744831439881cc3162882),(313,p 0xb96941744731439881cc3162882),(312,p 0xb969415447314398818c3162882),(157,p 0xb969415447314318818c3162882),(156,p 0xb969413447314318818c3162882),(156,p 0xb9694113c7314318818c3162882)] [])
theorem t17733_ok : checkTreeNode 12 85 8 [1,0,4,7,5,0,0,3,0,6,2] [] [] t17733 = true := by
  decide +kernel
def t17732 : CertTree := (.conflictDup 0 2 9 11)
theorem t17732_ok : checkTreeNode 12 85 8 [1,7,4,0,5,0,0,3,0,6,2] [] [] t17732 = true := by
  decide +kernel
def t17731 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t17731_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,0,3,0,6,2] [7] [] t17731 = true := by
  decide +kernel
def t17730 : CertTree := (.conflictDup 6 8 9 11)
theorem t17730_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,6,3,0,7,2] [] [] t17730 = true := by
  decide +kernel
def t17729 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t17729_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,6,3,7,0,2] [] [] t17729 = true := by
  decide +kernel
def t17728 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t17728_ok : checkTreeNode 12 85 8 [1,0,4,0,5,7,6,3,0,0,2] [] [] t17728 = true := by
  decide +kernel
def t17727 : CertTree := (.dual 10002 [(531,p 0x175cb4a05a4e4c8314398818c3162882),(439,p 0x175cb4a04a4e447314398818c3162882),(151,p 0x5d729281a318a18c40a1082),(19,p 0x5d725281a318a18c40a1082),(15,p 0x5d525281a318a18c40a1082),(19,p 0x1729291a318a18c40a1082),(351,p 0x2e525218c60a1082),(215,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t17727_ok : checkTreeNode 12 85 8 [1,0,4,7,5,0,6,3,0,0,2] [] [] t17727 = true := by
  decide +kernel
def t17726 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c831468c41852082902),(1,p 0xb528318c)] [])
theorem t17726_ok : checkTreeNode 12 85 8 [1,7,4,0,5,0,6,3,0,0,2] [] [] t17726 = true := by
  decide +kernel
def t17725 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t17725_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,6,3,0,0,2] [7] [] t17725 = true := by
  decide +kernel
def t17724 : CertTree := (.branch false t35069 [(1,t35070),(3,t35071),(6,t35072),(8,t35073)])
theorem t17724_ok : checkTreeNode 12 85 8 [1,0,4,0,5,6,0,3,0,7,2] [] [] t17724 = true := by
  dsimp only [t17724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35069_ok,t35070_ok,t35071_ok,t35072_ok,t35073_ok]
  decide +kernel
def t17723 : CertTree := (.dual 10002 [(1087,p 0x172d4916a41324e610728d1883122082),(435,p 0xb96a48b52088e730b10830e1882),(435,p 0x2d4a0e1882)] [])
theorem t17723_ok : checkTreeNode 12 85 8 [1,0,4,0,5,6,0,3,7,0,2] [] [] t17723 = true := by
  decide +kernel
def t17722 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t17722_ok : checkTreeNode 12 85 8 [1,0,4,0,5,6,7,3,0,0,2] [] [] t17722 = true := by
  decide +kernel
def t17721 : CertTree := (.conflictDup 2 4 4 6)
theorem t17721_ok : checkTreeNode 12 85 8 [1,0,4,7,5,6,0,3,0,0,2] [] [] t17721 = true := by
  decide +kernel
def t17720 : CertTree := (.conflictDup 1 3 4 6)
theorem t17720_ok : checkTreeNode 12 85 8 [1,7,4,0,5,6,0,3,0,0,2] [] [] t17720 = true := by
  decide +kernel
def t17719 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t17719_ok : checkTreeNode 12 85 8 [1,0,4,0,5,6,0,3,0,0,2] [7] [] t17719 = true := by
  decide +kernel
def t17718 : CertTree := (.branch false t35063 [(3,t35064),(5,t35065),(6,t35066),(8,t35067),(9,t35068)])
theorem t17718_ok : checkTreeNode 12 85 8 [1,6,4,0,5,0,0,3,0,0,2] [] [] t17718 = true := by
  dsimp only [t17718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35063_ok,t35064_ok,t35065_ok,t35066_ok,t35067_ok,t35068_ok]
  decide +kernel
def t17717 : CertTree := (.dual 48 [(2,p 0x2e9a2394818a3162882),(1,p 0x2689e314814a3122082),(2,p 0x1144f18a4122082),(3,p 0x113cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t17717_ok : checkTreeNode 12 85 8 [1,0,4,5,0,0,0,3,7,6,2] [] [] t17717 = true := by
  decide +kernel
def t17716 : CertTree := (.dual 10001 [(781,p 0xb96940b49c9a2394818a3162882),(313,p 0xb96940949c89a294814a3122082),(156,p 0xd14a50a1082),(781,p 0x18c60a1082)] [])
theorem t17716_ok : checkTreeNode 12 85 8 [1,0,4,5,0,0,7,3,0,6,2] [] [] t17716 = true := by
  decide +kernel
def t17715 : CertTree := (.dual 10002 [(833,p 0xb96941320e61e314818a3122082),(834,p 0xb94941120e61a314814a3122082),(1666,p 0x39ce)] [])
theorem t17715_ok : checkTreeNode 12 85 8 [1,0,4,5,0,7,0,3,0,6,2] [] [] t17715 = true := by
  decide +kernel
def t17714 : CertTree := (.dual 10004 [(313,p 0xb969413447314398818c3162882),(312,p 0xb969413447314318818c3122082),(938,p 0x5cb4a08a2318a18c4122082),(624,p 0x1e318c),(1563,p 0x39ce)] [])
theorem t17714_ok : checkTreeNode 12 85 8 [1,0,4,5,7,0,0,3,0,6,2] [] [] t17714 = true := by
  decide +kernel
def t17713 : CertTree := (.conflictDup 0 2 9 11)
theorem t17713_ok : checkTreeNode 12 85 8 [1,7,4,5,0,0,0,3,0,6,2] [] [] t17713 = true := by
  decide +kernel
def t17712 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t17712_ok : checkTreeNode 12 85 8 [1,0,4,5,0,0,0,3,0,6,2] [7] [] t17712 = true := by
  decide +kernel
def t17711 : CertTree := (.conflictDup 1 3 9 11)
theorem t17711_ok : checkTreeNode 12 85 8 [1,5,4,0,0,0,0,3,0,7,2] [] [] t17711 = true := by
  decide +kernel
def t17710 : CertTree := (.conflictDup 0 3 7 9)
theorem t17710_ok : checkTreeNode 12 85 8 [1,5,4,0,0,0,0,3,7,0,2] [] [] t17710 = true := by
  decide +kernel
def t17709 : CertTree := (.conflictDup 0 3 6 8)
theorem t17709_ok : checkTreeNode 12 85 8 [1,5,4,0,0,0,7,3,0,0,2] [] [] t17709 = true := by
  decide +kernel
def t17708 : CertTree := (.branch false t35057 [(3,t35058),(4,t35059),(6,t35060),(8,t35061),(9,t35062)])
theorem t17708_ok : checkTreeNode 12 85 8 [1,5,4,0,0,7,0,3,0,0,2] [] [] t17708 = true := by
  dsimp only [t17708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35057_ok,t35058_ok,t35059_ok,t35060_ok,t35061_ok,t35062_ok]
  decide +kernel
def t17707 : CertTree := (.branch false t35051 [(3,t35052),(5,t35053),(6,t35054),(8,t35055),(9,t35056)])
theorem t17707_ok : checkTreeNode 12 85 8 [1,5,4,0,7,0,0,3,0,0,2] [] [] t17707 = true := by
  dsimp only [t17707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35051_ok,t35052_ok,t35053_ok,t35054_ok,t35055_ok,t35056_ok]
  decide +kernel
def t17706 : CertTree := (.dual 10000 [(833,p 0xbae5a504d13c62902946),(417,p 0xbae4a504513452902946),(417,p 0x5d725282279a2948),(416,p 0x1725292279a2948),(417,p 0x172529226962948)] [])
theorem t17706_ok : checkTreeNode 12 85 8 [1,5,4,7,0,0,0,3,0,0,2] [] [] t17706 = true := by
  decide +kernel
def t17705 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a278c41852082902),(1,p 0x5d72d282689e68a41842082102),(2,p 0x5d72d282289e68841842082102),(3,p 0x172d292279a2908),(1,p 0x2d4a1e6962108)] [])
theorem t17705_ok : checkTreeNode 12 85 8 [1,5,4,0,0,0,0,3,0,0,2] [7] [] t17705 = true := by
  decide +kernel
def t8273 : CertTree := (.conflictDup 6 8 9 11)
theorem t8273_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,5,3,0,6,2] [] [] t8273 = true := by
  decide +kernel
def t8272 : CertTree := (.dual 10003 [(357,p 0x2e5a922d4816a39344d1483122082),(1072,p 0x172d4916a4113cd1483122082),(357,p 0x14a50d18a50a1082),(357,p 0x529414a50a1082)] [])
theorem t8272_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,5,3,6,0,2] [] [] t8272 = true := by
  decide +kernel
def t8271 : CertTree := (.dual 10000 [(273,p 0x2eb96940b49c5a4c4512083162882),(454,p 0x2eb96940b49c5a4c44d1883122082),(1273,p 0x2e4a5234910830e1882)] [])
theorem t8271_ok : checkTreeNode 12 85 7 [1,0,4,0,0,6,5,3,0,0,2] [] [] t8271 = true := by
  decide +kernel
def t8270 : CertTree := (.branch false t17756 [(1,t17757),(3,t17758),(5,t17759),(8,t17760),(9,t17761)])
theorem t8270_ok : checkTreeNode 12 85 7 [1,0,4,0,6,0,5,3,0,0,2] [] [] t8270 = true := by
  dsimp only [t8270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17756_ok,t17757_ok,t17758_ok,t17759_ok,t17760_ok,t17761_ok]
  decide +kernel
def t8269 : CertTree := (.dual 10002 [(676,p 0x2eb96940b49c9a2394818a3162882),(135,p 0x2eb96940b49c9a2394818a3122082),(270,p 0x2eb92940949c896294814a3122082),(541,p 0xb92948f14a50e1882)] [])
theorem t8269_ok : checkTreeNode 12 85 7 [1,0,4,6,0,0,5,3,0,0,2] [] [] t8269 = true := by
  decide +kernel
def t8268 : CertTree := (.dual 10000 [(227,p 0x2eb96940b49c9a278c41852082902),(682,p 0x2eb96940b49c9a268a41852082902),(909,p 0x5c94a47962108),(455,p 0xb5286962108)] [])
theorem t8268_ok : checkTreeNode 12 85 7 [1,6,4,0,0,0,5,3,0,0,2] [] [] t8268 = true := by
  decide +kernel
def t8267 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f1883162882),(1,p 0x5d72d281293913cd1483122082),(2,p 0x2eb9694113cd1083122082),(3,p 0x2e5a523cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t8267_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,5,3,0,0,2] [6] [] t8267 = true := by
  decide +kernel
def t8266 : CertTree := (.branch false t17750 [(1,t17751),(3,t17752),(4,t17753),(6,t17754),(8,t17755)])
theorem t8266_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,0,3,0,6,2] [] [] t8266 = true := by
  dsimp only [t8266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17750_ok,t17751_ok,t17752_ok,t17753_ok,t17754_ok,t17755_ok]
  decide +kernel
def t8265 : CertTree := (.dual 10000 [(769,p 0x2e5a922d482649cc44d1883122082),(385,p 0x2e5a922d482649cc3cd1483122082),(384,p 0x2e5a922d482239cc34910830e1882),(385,p 0x16a50d10840e1882)] [])
theorem t8265_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,0,3,6,0,2] [] [] t8265 = true := by
  decide +kernel
def t8264 : CertTree := (.dual 10000 [(273,p 0x2eb96940b49c5a4c4512083162882),(454,p 0x2eb96940b49c5a4c44d1883122082),(1273,p 0x2e4a5234910830e1882)] [])
theorem t8264_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,6,3,0,0,2] [] [] t8264 = true := by
  decide +kernel
def t8263 : CertTree := (.branch false t17744 [(1,t17745),(3,t17746),(6,t17747),(8,t17748),(9,t17749)])
theorem t8263_ok : checkTreeNode 12 85 7 [1,0,4,0,6,5,0,3,0,0,2] [] [] t8263 = true := by
  dsimp only [t8263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17744_ok,t17745_ok,t17746_ok,t17747_ok,t17748_ok,t17749_ok]
  decide +kernel
def t8262 : CertTree := (.branch false t17738 [(1,t17739),(4,t17740),(6,t17741),(8,t17742),(9,t17743)])
theorem t8262_ok : checkTreeNode 12 85 7 [1,0,4,6,0,5,0,3,0,0,2] [] [] t8262 = true := by
  dsimp only [t8262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17738_ok,t17739_ok,t17740_ok,t17741_ok,t17742_ok,t17743_ok]
  decide +kernel
def t8261 : CertTree := (.advance 0 2 t17737)
theorem t8261_ok : checkTreeNode 12 85 7 [1,6,4,0,0,5,0,3,0,0,2] [] [] t8261 = true := by
  dsimp only [t8261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17737_ok]
  decide +kernel
def t8260 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t8260_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,0,3,0,0,2] [6] [] t8260 = true := by
  decide +kernel
def t8259 : CertTree := (.branch false t17731 [(1,t17732),(3,t17733),(5,t17734),(6,t17735),(8,t17736)])
theorem t8259_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,0,3,0,6,2] [] [] t8259 = true := by
  dsimp only [t8259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17731_ok,t17732_ok,t17733_ok,t17734_ok,t17735_ok,t17736_ok]
  decide +kernel
def t8258 : CertTree := (.dual 10002 [(728,p 0x2e5a922d482e992628d1883162882),(133,p 0x2e5a922d4826990628d1883162882),(464,p 0x2e5a922d482268c628b10830e1882),(298,p 0x16a50d18c50e1882)] [])
theorem t8258_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,0,3,6,0,2] [] [] t8258 = true := by
  decide +kernel
def t8257 : CertTree := (.branch false t17725 [(1,t17726),(3,t17727),(5,t17728),(8,t17729),(9,t17730)])
theorem t8257_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,6,3,0,0,2] [] [] t8257 = true := by
  dsimp only [t8257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17725_ok,t17726_ok,t17727_ok,t17728_ok,t17729_ok,t17730_ok]
  decide +kernel
def t8256 : CertTree := (.branch false t17719 [(1,t17720),(3,t17721),(6,t17722),(8,t17723),(9,t17724)])
theorem t8256_ok : checkTreeNode 12 85 7 [1,0,4,0,5,6,0,3,0,0,2] [] [] t8256 = true := by
  dsimp only [t8256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17719_ok,t17720_ok,t17721_ok,t17722_ok,t17723_ok,t17724_ok]
  decide +kernel
def t8255 : CertTree := (.dual 10001 [(625,p 0x2eb9694174c8314398818c3162882),(208,p 0x175cb4a08a2398a18c4162882),(209,p 0x175cb4a08a2398a18c4122082),(208,p 0x175cb4a089e318a18c4122082),(417,p 0x16a50f18c60a1082)] [])
theorem t8255_ok : checkTreeNode 12 85 7 [1,0,4,6,5,0,0,3,0,0,2] [] [] t8255 = true := by
  decide +kernel
def t8254 : CertTree := (.advance 0 2 t17718)
theorem t8254_ok : checkTreeNode 12 85 7 [1,6,4,0,5,0,0,3,0,0,2] [] [] t8254 = true := by
  dsimp only [t8254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17718_ok]
  decide +kernel
def t8253 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t8253_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,0,3,0,0,2] [6] [] t8253 = true := by
  decide +kernel
def t8252 : CertTree := (.branch false t17712 [(1,t17713),(4,t17714),(5,t17715),(6,t17716),(8,t17717)])
theorem t8252_ok : checkTreeNode 12 85 7 [1,0,4,5,0,0,0,3,0,6,2] [] [] t8252 = true := by
  dsimp only [t8252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17712_ok,t17713_ok,t17714_ok,t17715_ok,t17716_ok,t17717_ok]
  decide +kernel
def t8251 : CertTree := (.conflictDup 2 4 7 9)
theorem t8251_ok : checkTreeNode 12 85 7 [1,0,4,5,0,0,0,3,6,0,2] [] [] t8251 = true := by
  decide +kernel
def t8250 : CertTree := (.conflictDup 2 4 6 8)
theorem t8250_ok : checkTreeNode 12 85 7 [1,0,4,5,0,0,6,3,0,0,2] [] [] t8250 = true := by
  decide +kernel
def t8249 : CertTree := (.dual 10002 [(306,p 0x2eb9694172ce622414820a31a3082),(612,p 0x2eb96941320e61a314814a3122082),(409,p 0x2eb94941120e61a314814a3122082),(408,p 0x5a941ce70a1082)] [])
theorem t8249_ok : checkTreeNode 12 85 7 [1,0,4,5,0,6,0,3,0,0,2] [] [] t8249 = true := by
  decide +kernel
def t8248 : CertTree := (.dual 9998 [(333,p 0x2eb9694174c8314398818c3162882),(667,p 0x175cb4a09a2398a18c4122082),(333,p 0x175cb4a08a2398a18c4122082),(667,p 0x16a50f18c60a1082)] [])
theorem t8248_ok : checkTreeNode 12 85 7 [1,0,4,5,6,0,0,3,0,0,2] [] [] t8248 = true := by
  decide +kernel
def t8247 : CertTree := (.dual 10002 [(732,p 0x2eb9694154d118a40a51852882942),(488,p 0x5d729282289a2948),(487,p 0x174c94a089a314a),(488,p 0xb52879a294a),(488,p 0x294a1a294a)] [])
theorem t8247_ok : checkTreeNode 12 85 7 [1,6,4,5,0,0,0,3,0,0,2] [] [] t8247 = true := by
  decide +kernel
def t8246 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394818a3162882),(1,p 0x5d72d282689e314814a3122082),(2,p 0x2eb96941144f18a4122082),(3,p 0xb9694913cd14a40e1882),(1,p 0x5a943cd14a50a1082)] [])
theorem t8246_ok : checkTreeNode 12 85 7 [1,0,4,5,0,0,0,3,0,0,2] [6] [] t8246 = true := by
  decide +kernel
def t8245 : CertTree := (.branch false t17705 [(3,t17706),(4,t17707),(5,t17708),(6,t17709),(8,t17710),(9,t17711)])
theorem t8245_ok : checkTreeNode 12 85 7 [1,5,4,0,0,0,0,3,0,0,2] [] [] t8245 = true := by
  dsimp only [t8245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17705_ok,t17706_ok,t17707_ok,t17708_ok,t17709_ok,t17710_ok,t17711_ok]
  decide +kernel
def t3131 : CertTree := (.dual 10000 [(333,p 0x5cb5245a905d34cd1883162882),(334,p 0x5cb5245a904d33cd1483122082),(500,p 0x5cb5245a904d13cd1483122082),(166,p 0x5cb5245a904cf34b10830e1882),(334,p 0xb96a48f34d10840e1882),(166,p 0xd14a50a1082)] [])
theorem t3131_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,0,3,5,0,2] [] [] t3131 = true := by
  decide +kernel
def t3130 : CertTree := (.branch false t8267 [(1,t8268),(3,t8269),(4,t8270),(5,t8271),(8,t8272),(9,t8273)])
theorem t3130_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,5,3,0,0,2] [] [] t3130 = true := by
  dsimp only [t3130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8267_ok,t8268_ok,t8269_ok,t8270_ok,t8271_ok,t8272_ok,t8273_ok]
  decide +kernel
def t3129 : CertTree := (.branch false t8260 [(1,t8261),(3,t8262),(4,t8263),(6,t8264),(8,t8265),(9,t8266)])
theorem t3129_ok : checkTreeNode 12 85 6 [1,0,4,0,0,5,0,3,0,0,2] [] [] t3129 = true := by
  dsimp only [t3129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8260_ok,t8261_ok,t8262_ok,t8263_ok,t8264_ok,t8265_ok,t8266_ok]
  decide +kernel
def t3128 : CertTree := (.branch false t8253 [(1,t8254),(3,t8255),(5,t8256),(6,t8257),(8,t8258),(9,t8259)])
theorem t3128_ok : checkTreeNode 12 85 6 [1,0,4,0,5,0,0,3,0,0,2] [] [] t3128 = true := by
  dsimp only [t3128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8253_ok,t8254_ok,t8255_ok,t8256_ok,t8257_ok,t8258_ok,t8259_ok]
  decide +kernel
def t3127 : CertTree := (.branch false t8246 [(1,t8247),(4,t8248),(5,t8249),(6,t8250),(8,t8251),(9,t8252)])
theorem t3127_ok : checkTreeNode 12 85 6 [1,0,4,5,0,0,0,3,0,0,2] [] [] t3127 = true := by
  dsimp only [t3127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8246_ok,t8247_ok,t8248_ok,t8249_ok,t8250_ok,t8251_ok,t8252_ok]
  decide +kernel
def t3126 : CertTree := (.advance 0 2 t8245)
theorem t3126_ok : checkTreeNode 12 85 6 [1,5,4,0,0,0,0,3,0,0,2] [] [] t3126 = true := by
  dsimp only [t3126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8245_ok]
  decide +kernel
end Pure12L85
