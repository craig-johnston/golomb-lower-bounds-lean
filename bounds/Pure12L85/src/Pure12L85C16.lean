import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210295 : CertTree := (.conflictDup 0 4 8 11)
theorem t210295_ok : checkTreeNode 12 85 17 [1,7,3,14,12,6,13,2,16,5,4] [] [] t210295 = true := by
  decide +kernel
def t210294 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210294_ok : checkTreeNode 12 85 17 [1,7,3,14,12,6,13,2,0,5,4] [16] [] t210294 = true := by
  decide +kernel
def t208610 : CertTree := (.branch false t210294 [(8,t210295)])
theorem t208610_ok : checkTreeNode 12 85 16 [1,7,3,14,12,6,13,2,0,5,4] [] [] t208610 = true := by
  dsimp only [t208610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210294_ok,t210295_ok]
  decide +kernel
def t202858 : CertTree := (.conflictDup 5 7 8 10)
theorem t202858_ok : checkTreeNode 12 85 15 [1,7,3,0,12,6,13,2,14,5,4] [] [] t202858 = true := by
  decide +kernel
def t202857 : CertTree := (.advance 6 8 t208610)
theorem t202857_ok : checkTreeNode 12 85 15 [1,7,3,14,12,6,13,2,0,5,4] [] [] t202857 = true := by
  dsimp only [t202857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208610_ok]
  decide +kernel
def t202856 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t202856_ok : checkTreeNode 12 85 15 [1,7,3,0,12,6,13,2,0,5,4] [14] [] t202856 = true := by
  decide +kernel
def t189576 : CertTree := (.conflictDup 4 6 8 10)
theorem t189576_ok : checkTreeNode 12 85 14 [1,7,3,0,12,6,0,2,13,5,4] [] [] t189576 = true := by
  decide +kernel
def t189575 : CertTree := (.branch false t202856 [(3,t202857),(8,t202858)])
theorem t189575_ok : checkTreeNode 12 85 14 [1,7,3,0,12,6,13,2,0,5,4] [] [] t189575 = true := by
  dsimp only [t189575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202856_ok,t202857_ok,t202858_ok]
  decide +kernel
def t189574 : CertTree := (.dual 6 [(1,p 0x172d282241cc)] [])
theorem t189574_ok : checkTreeNode 12 85 14 [1,7,3,13,12,6,0,2,0,5,4] [] [] t189574 = true := by
  decide +kernel
def t189573 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t189573_ok : checkTreeNode 12 85 14 [1,7,3,0,12,6,0,2,0,5,4] [13] [] t189573 = true := by
  decide +kernel
def t163195 : CertTree := (.dual 10000 [(1667,p 0x111ce61a48841842082102),(1666,p 0x4473986922106)] [])
theorem t163195_ok : checkTreeNode 12 85 13 [1,7,3,0,0,6,0,2,12,5,4] [] [] t163195 = true := by
  decide +kernel
def t163194 : CertTree := (.dual 10000 [(3333,p 0x5494a06922106),(3334,p 0x162108)] [])
theorem t163194_ok : checkTreeNode 12 85 13 [1,7,3,0,0,6,12,2,0,5,4] [] [] t163194 = true := by
  decide +kernel
def t163193 : CertTree := (.branch false t189573 [(3,t189574),(6,t189575),(8,t189576)])
theorem t163193_ok : checkTreeNode 12 85 13 [1,7,3,0,12,6,0,2,0,5,4] [] [] t163193 = true := by
  dsimp only [t163193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189573_ok,t189574_ok,t189575_ok,t189576_ok]
  decide +kernel
def t163192 : CertTree := (.dual 10002 [(1667,p 0xb96941120e61a2948),(3333,p 0x739c294a)] [])
theorem t163192_ok : checkTreeNode 12 85 13 [1,7,3,12,0,6,0,2,0,5,4] [] [] t163192 = true := by
  decide +kernel
def t163191 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t163191_ok : checkTreeNode 12 85 13 [1,7,3,0,0,6,0,2,0,5,4] [12] [] t163191 = true := by
  decide +kernel
def t162428 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t162428_ok : checkTreeNode 12 85 13 [1,7,0,11,0,3,2,12,9,6,4] [] [] t162428 = true := by
  decide +kernel
def t162427 : CertTree := (.conflictDup 4 6 8 10)
theorem t162427_ok : checkTreeNode 12 85 13 [1,7,0,11,12,3,2,0,9,6,4] [] [] t162427 = true := by
  decide +kernel
def t162426 : CertTree := (.conflictDup 1 3 8 11)
theorem t162426_ok : checkTreeNode 12 85 13 [1,7,12,11,0,3,2,0,9,6,4] [] [] t162426 = true := by
  decide +kernel
def t162425 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162425_ok : checkTreeNode 12 85 13 [1,7,0,11,0,3,2,0,9,6,4] [12] [] t162425 = true := by
  decide +kernel
def t125261 : CertTree := (.branch false t163191 [(3,t163192),(4,t163193),(6,t163194),(8,t163195)])
theorem t125261_ok : checkTreeNode 12 85 12 [1,7,3,0,0,6,0,2,0,5,4] [] [] t125261 = true := by
  dsimp only [t125261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163191_ok,t163192_ok,t163193_ok,t163194_ok,t163195_ok]
  decide +kernel
def t124461 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t124461_ok : checkTreeNode 12 85 12 [1,7,0,0,0,3,2,11,9,6,4] [] [] t124461 = true := by
  decide +kernel
def t124460 : CertTree := (.dual 4 [(1,p 0x13210710830d24318818c2)] [])
theorem t124460_ok : checkTreeNode 12 85 12 [1,7,0,0,11,3,2,0,9,6,4] [] [] t124460 = true := by
  decide +kernel
def t124459 : CertTree := (.branch false t162425 [(2,t162426),(4,t162427),(7,t162428)])
theorem t124459_ok : checkTreeNode 12 85 12 [1,7,0,11,0,3,2,0,9,6,4] [] [] t124459 = true := by
  dsimp only [t124459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162425_ok,t162426_ok,t162427_ok,t162428_ok]
  decide +kernel
def t124458 : CertTree := (.conflictDup 0 3 8 11)
theorem t124458_ok : checkTreeNode 12 85 12 [1,7,11,0,0,3,2,0,9,6,4] [] [] t124458 = true := by
  decide +kernel
def t124457 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t124457_ok : checkTreeNode 12 85 12 [1,7,0,0,0,3,2,0,9,6,4] [11] [] t124457 = true := by
  decide +kernel
def t88429 : CertTree := (.advance 0 3 t125261)
theorem t88429_ok : checkTreeNode 12 85 11 [1,7,3,0,0,6,0,2,0,5,4] [] [] t88429 = true := by
  dsimp only [t88429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125261_ok]
  decide +kernel
def t87484 : CertTree := (.branch false t124457 [(2,t124458),(3,t124459),(4,t124460),(7,t124461)])
theorem t87484_ok : checkTreeNode 12 85 11 [1,7,0,0,0,3,2,0,9,6,4] [] [] t87484 = true := by
  dsimp only [t87484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124457_ok,t124458_ok,t124459_ok,t124460_ok,t124461_ok]
  decide +kernel
def t52523 : CertTree := (.advance 1 3 t88429)
theorem t52523_ok : checkTreeNode 12 85 10 [1,7,3,0,0,6,0,2,0,5,4] [] [] t52523 = true := by
  dsimp only [t52523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88429_ok]
  decide +kernel
def t51582 : CertTree := (.advance 9 11 t87484)
theorem t51582_ok : checkTreeNode 12 85 10 [1,7,0,0,0,3,2,0,9,6,4] [] [] t51582 = true := by
  dsimp only [t51582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87484_ok]
  decide +kernel
def t51581 : CertTree := (.dual 9999 [(1000,p 0xb94940949c4a4c44f24418820c2),(333,p 0xb94940949c4a4c3cd24418820c2),(667,p 0x4a523491c318818c2)] [])
theorem t51581_ok : checkTreeNode 12 85 10 [1,7,0,0,0,3,2,9,0,6,4] [] [] t51581 = true := by
  decide +kernel
def t51580 : CertTree := (.dual 9999 [(476,p 0xbae5a0e2d061482913c718838c2),(476,p 0x5d1210710830b1c318818c2),(477,p 0x2e890838b1c318818c2)] [])
theorem t51580_ok : checkTreeNode 12 85 10 [1,7,0,0,9,3,2,0,0,6,4] [] [] t51580 = true := by
  decide +kernel
def t51579 : CertTree := (.dual 2500 [(118,p 0xbae5a0e2d062641483c718838c2),(47,p 0xbae5a0e2d062239482c418820c2),(118,p 0x4c842018c6),(283,p 0x94a418c6)] [])
theorem t51579_ok : checkTreeNode 12 85 10 [1,7,0,9,0,3,2,0,0,6,4] [] [] t51579 = true := by
  decide +kernel
def t51578 : CertTree := (.dual 10000 [(3333,p 0x2e89083884187922106),(3334,p 0x2108)] [])
theorem t51578_ok : checkTreeNode 12 85 10 [1,7,9,0,0,3,2,0,0,6,4] [] [] t51578 = true := by
  decide +kernel
def t51577 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t51577_ok : checkTreeNode 12 85 10 [1,7,0,0,0,3,2,0,0,6,4] [9] [] t51577 = true := by
  decide +kernel
def t27694 : CertTree := (.conflictDup 4 6 8 10)
theorem t27694_ok : checkTreeNode 12 85 9 [1,0,3,0,7,6,0,2,8,5,4] [] [] t27694 = true := by
  decide +kernel
def t27693 : CertTree := (.dual 9998 [(208,p 0x2e5a502d2716930f1883122082),(625,p 0x2e5a50292714930f1883122082),(1250,p 0x12948910830e1882)] [])
theorem t27693_ok : checkTreeNode 12 85 9 [1,0,3,0,7,6,8,2,0,5,4] [] [] t27693 = true := by
  decide +kernel
def t27692 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t27692_ok : checkTreeNode 12 85 9 [1,0,3,8,7,6,0,2,0,5,4] [] [] t27692 = true := by
  decide +kernel
def t27691 : CertTree := (.conflictDup 0 2 9 11)
theorem t27691_ok : checkTreeNode 12 85 9 [1,8,3,0,7,6,0,2,0,5,4] [] [] t27691 = true := by
  decide +kernel
def t27690 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t27690_ok : checkTreeNode 12 85 9 [1,0,3,0,7,6,0,2,0,5,4] [8] [] t27690 = true := by
  decide +kernel
def t27689 : CertTree := (.advance 9 11 t52523)
theorem t27689_ok : checkTreeNode 12 85 9 [1,7,3,0,0,6,0,2,0,5,4] [] [] t27689 = true := by
  dsimp only [t27689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52523_ok]
  decide +kernel
def t27688 : CertTree := (.conflictDup 4 6 8 10)
theorem t27688_ok : checkTreeNode 12 85 9 [1,0,3,0,6,7,0,2,8,5,4] [] [] t27688 = true := by
  decide +kernel
def t27687 : CertTree := (.dual 10000 [(333,p 0x5cb4a05a4e2d2614928f1c831a3082),(667,p 0x172d2812938d1883122082),(667,p 0x25290e1882)] [])
theorem t27687_ok : checkTreeNode 12 85 9 [1,0,3,0,6,7,8,2,0,5,4] [] [] t27687 = true := by
  decide +kernel
def t27686 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t27686_ok : checkTreeNode 12 85 9 [1,0,3,8,6,7,0,2,0,5,4] [] [] t27686 = true := by
  decide +kernel
def t27685 : CertTree := (.conflictDup 0 2 9 11)
theorem t27685_ok : checkTreeNode 12 85 9 [1,8,3,0,6,7,0,2,0,5,4] [] [] t27685 = true := by
  decide +kernel
def t27684 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t27684_ok : checkTreeNode 12 85 9 [1,0,3,0,6,7,0,2,0,5,4] [8] [] t27684 = true := by
  decide +kernel
def t27073 : CertTree := (.branch false t51577 [(2,t51578),(3,t51579),(4,t51580),(7,t51581),(8,t51582)])
theorem t27073_ok : checkTreeNode 12 85 9 [1,7,0,0,0,3,2,0,0,6,4] [] [] t27073 = true := by
  dsimp only [t27073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51577_ok,t51578_ok,t51579_ok,t51580_ok,t51581_ok,t51582_ok]
  decide +kernel
def t13949 : CertTree := (.conflictDup 7 9 9 11)
theorem t13949_ok : checkTreeNode 12 85 8 [1,0,3,0,0,6,0,2,7,5,4] [] [] t13949 = true := by
  decide +kernel
def t13948 : CertTree := (.conflictDup 6 8 9 11)
theorem t13948_ok : checkTreeNode 12 85 8 [1,0,3,0,0,6,7,2,0,5,4] [] [] t13948 = true := by
  decide +kernel
def t13947 : CertTree := (.branch false t27690 [(1,t27691),(3,t27692),(6,t27693),(8,t27694)])
theorem t13947_ok : checkTreeNode 12 85 8 [1,0,3,0,7,6,0,2,0,5,4] [] [] t13947 = true := by
  dsimp only [t13947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27690_ok,t27691_ok,t27692_ok,t27693_ok,t27694_ok]
  decide +kernel
def t13946 : CertTree := (.dual 10002 [(357,p 0xb9694172ce62241481ca31a3082),(119,p 0xb96941324e61e314818a3122082),(953,p 0x5ca4a0890730d18a4122082)] [])
theorem t13946_ok : checkTreeNode 12 85 8 [1,0,3,7,0,6,0,2,0,5,4] [] [] t13946 = true := by
  decide +kernel
def t13945 : CertTree := (.advance 0 2 t27689)
theorem t13945_ok : checkTreeNode 12 85 8 [1,7,3,0,0,6,0,2,0,5,4] [] [] t13945 = true := by
  dsimp only [t13945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27689_ok]
  decide +kernel
def t13944 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t13944_ok : checkTreeNode 12 85 8 [1,0,3,0,0,6,0,2,0,5,4] [7] [] t13944 = true := by
  decide +kernel
def t13943 : CertTree := (.conflictDup 7 9 9 11)
theorem t13943_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,0,2,7,5,4] [] [] t13943 = true := by
  decide +kernel
def t13942 : CertTree := (.conflictDup 6 8 9 11)
theorem t13942_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,7,2,0,5,4] [] [] t13942 = true := by
  decide +kernel
def t13941 : CertTree := (.branch false t27684 [(1,t27685),(3,t27686),(6,t27687),(8,t27688)])
theorem t13941_ok : checkTreeNode 12 85 8 [1,0,3,0,6,7,0,2,0,5,4] [] [] t13941 = true := by
  dsimp only [t13941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27684_ok,t27685_ok,t27686_ok,t27687_ok,t27688_ok]
  decide +kernel
def t13940 : CertTree := (.dual 10001 [(60,p 0xb96941344731439881cc3162882),(181,p 0xb96941344731439881cc3122082),(964,p 0x5cb4a09a2398a18c4122082),(60,p 0x5ca4a09a2398a18c4122082),(181,p 0x5c94a08a2398a18c4122082),(120,p 0x5a5244f18c5122082),(121,p 0x1294911cc60e1882)] [])
theorem t13940_ok : checkTreeNode 12 85 8 [1,0,3,7,6,0,0,2,0,5,4] [] [] t13940 = true := by
  decide +kernel
def t13939 : CertTree := (.dual 10 [(1,p 0xb96941544831468a41852082902),(1,p 0x99294113463142108),(1,p 0x318c)] [])
theorem t13939_ok : checkTreeNode 12 85 8 [1,7,3,0,6,0,0,2,0,5,4] [] [] t13939 = true := by
  decide +kernel
def t13938 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t13938_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,0,2,0,5,4] [7] [] t13938 = true := by
  decide +kernel
def t13937 : CertTree := (.dual 48 [(2,p 0x2e49cc44f1883162882),(1,p 0x2641cc3cd1483122082),(2,p 0x2241cc3cd1083122082),(3,p 0x88e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t13937_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,0,2,7,6,4] [] [] t13937 = true := by
  decide +kernel
def t13936 : CertTree := (.dual 10002 [(268,p 0xb96940b49c5a4c4d120831a3082),(357,p 0xb96940b49c524c44d1883122082),(1295,p 0x264a5034910830e1882)] [])
theorem t13936_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,7,2,0,6,4] [] [] t13936 = true := by
  decide +kernel
def t13935 : CertTree := (.dual 10001 [(789,p 0xb96941320e610728d1883122082),(527,p 0xb96941320e610728d1483122082),(263,p 0x264a5020e70e1882),(263,p 0x4a521ce70e1882)] [])
theorem t13935_ok : checkTreeNode 12 85 8 [1,0,3,0,7,5,0,2,0,6,4] [] [] t13935 = true := by
  decide +kernel
def t13934 : CertTree := (.conflictDup 2 4 9 11)
theorem t13934_ok : checkTreeNode 12 85 8 [1,0,3,7,0,5,0,2,0,6,4] [] [] t13934 = true := by
  decide +kernel
def t13933 : CertTree := (.conflictDup 1 3 9 11)
theorem t13933_ok : checkTreeNode 12 85 8 [1,7,3,0,0,5,0,2,0,6,4] [] [] t13933 = true := by
  decide +kernel
def t13932 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t13932_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,0,2,0,6,4] [7] [] t13932 = true := by
  decide +kernel
def t13542 : CertTree := (.dual 9998 [(714,p 0xb96838b41889e7922082),(238,p 0x890838841879248e1882),(2143,p 0x59238a1082),(238,p 0x1238a1082)] [])
theorem t13542_ok : checkTreeNode 12 85 8 [1,0,0,0,0,3,2,0,7,6,4] [] [] t13542 = true := by
  decide +kernel
def t13541 : CertTree := (.dual 10000 [(625,p 0x172d2816938b4988a27922082),(833,p 0xb4a469638e1882),(625,p 0x59238a1082),(209,p 0x1238a1082),(625,p 0x10840a1082)] [])
theorem t13541_ok : checkTreeNode 12 85 8 [1,0,0,0,0,3,2,7,0,6,4] [] [] t13541 = true := by
  decide +kernel
def t13540 : CertTree := (.conflictDup 4 6 9 11)
theorem t13540_ok : checkTreeNode 12 85 8 [1,0,0,0,7,3,2,0,0,6,4] [] [] t13540 = true := by
  decide +kernel
def t13539 : CertTree := (.dual 80 [(4,p 0x175cb41c5a0c44829079a3082),(2,p 0x175cb41c520c4472907922082),(5,p 0xa4a438a1082),(5,p 0x38a1082),(4,p 0xa1082)] [])
theorem t13539_ok : checkTreeNode 12 85 8 [1,0,0,7,0,3,2,0,0,6,4] [] [] t13539 = true := by
  decide +kernel
def t13538 : CertTree := (.dual 10006 [(313,p 0x175cb41c5a0c4d11c831e3882),(223,p 0x175cb41c5a0c44f1c83122082),(535,p 0x1744841c420c3c910830e1882),(268,p 0x1744841c420c34910830e1882),(849,p 0x4a5210840a1082)] [])
theorem t13538_ok : checkTreeNode 12 85 8 [1,0,7,0,0,3,2,0,0,6,4] [] [] t13538 = true := by
  decide +kernel
def t13537 : CertTree := (.advance 0 2 t27073)
theorem t13537_ok : checkTreeNode 12 85 8 [1,7,0,0,0,3,2,0,0,6,4] [] [] t13537 = true := by
  dsimp only [t13537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27073_ok]
  decide +kernel
def t13536 : CertTree := (.dual 48 [(2,p 0x2eb96838941889e6962882),(1,p 0x2eb92838841879a5922082),(2,p 0x2eb90838841879a4922082),(3,p 0x1744841c69638e1882),(1,p 0x10840b10840a1082)] [])
theorem t13536_ok : checkTreeNode 12 85 8 [1,0,0,0,0,3,2,0,0,6,4] [7] [] t13536 = true := by
  decide +kernel
def t6329 : CertTree := (.dual 48 [(2,p 0x5d344f1883162882),(1,p 0x4d13cd1483122082),(2,p 0x4513cd1083122082),(3,p 0x113cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t6329_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,0,2,6,5,4] [] [] t6329 = true := by
  decide +kernel
def t6328 : CertTree := (.dual 10000 [(357,p 0x172d2816939344f1883162882),(714,p 0x172d2816939144d1483122082),(358,p 0x3cb10840e1882),(714,p 0x34b10840a1082)] [])
theorem t6328_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,6,2,0,5,4] [] [] t6328 = true := by
  decide +kernel
def t6327 : CertTree := (.branch false t13944 [(1,t13945),(3,t13946),(4,t13947),(6,t13948),(8,t13949)])
theorem t6327_ok : checkTreeNode 12 85 7 [1,0,3,0,0,6,0,2,0,5,4] [] [] t6327 = true := by
  dsimp only [t6327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13944_ok,t13945_ok,t13946_ok,t13947_ok,t13948_ok,t13949_ok]
  decide +kernel
def t6326 : CertTree := (.branch false t13938 [(1,t13939),(3,t13940),(5,t13941),(6,t13942),(8,t13943)])
theorem t6326_ok : checkTreeNode 12 85 7 [1,0,3,0,6,0,0,2,0,5,4] [] [] t6326 = true := by
  dsimp only [t6326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13938_ok,t13939_ok,t13940_ok,t13941_ok,t13942_ok,t13943_ok]
  decide +kernel
def t6325 : CertTree := (.conflictDup 2 4 9 11)
theorem t6325_ok : checkTreeNode 12 85 7 [1,0,3,6,0,0,0,2,0,5,4] [] [] t6325 = true := by
  decide +kernel
def t6324 : CertTree := (.conflictDup 1 3 9 11)
theorem t6324_ok : checkTreeNode 12 85 7 [1,6,3,0,0,0,0,2,0,5,4] [] [] t6324 = true := by
  decide +kernel
def t6323 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t6323_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,0,2,0,5,4] [6] [] t6323 = true := by
  decide +kernel
def t6322 : CertTree := (.branch false t13932 [(1,t13933),(3,t13934),(4,t13935),(6,t13936),(8,t13937)])
theorem t6322_ok : checkTreeNode 12 85 7 [1,0,3,0,0,5,0,2,0,6,4] [] [] t6322 = true := by
  dsimp only [t6322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13932_ok,t13933_ok,t13934_ok,t13935_ok,t13936_ok,t13937_ok]
  decide +kernel
def t6321 : CertTree := (.dual 10002 [(625,p 0x2e5a922d482649cc44d1883122082),(625,p 0x2e5a922d482641cc3cd1483122082),(313,p 0x2e5a922d482241cc34910830e1882),(312,p 0x5a9418a50e1882)] [])
theorem t6321_ok : checkTreeNode 12 85 7 [1,0,3,0,0,5,0,2,6,0,4] [] [] t6321 = true := by
  decide +kernel
def t6320 : CertTree := (.dual 10006 [(455,p 0x2eb96940b49c5a4c4d11c831a3082),(1363,p 0xbaa4a5034910830e1882)] [])
theorem t6320_ok : checkTreeNode 12 85 7 [1,0,3,0,0,5,6,2,0,0,4] [] [] t6320 = true := by
  decide +kernel
def t6319 : CertTree := (.dual 16 [(2,p 0x2eb96941320e610728d1883122082),(1,p 0xba64a5020e70e1882)] [])
theorem t6319_ok : checkTreeNode 12 85 7 [1,0,3,0,6,5,0,2,0,0,4] [] [] t6319 = true := by
  decide +kernel
def t6318 : CertTree := (.dual 10002 [(556,p 0x2eb96941324e622314818a3122082),(555,p 0x2eb96941320e61e314818a3122082),(556,p 0x175494a0890730d14a4122082)] [])
theorem t6318_ok : checkTreeNode 12 85 7 [1,0,3,6,0,5,0,2,0,0,4] [] [] t6318 = true := by
  decide +kernel
def t6317 : CertTree := (.dual 10000 [(357,p 0x2eb96941324e62268c41852082902),(714,p 0x2eb96941320e61e68a41842082102),(358,p 0xba64a504483986922106),(714,p 0xba64a5020e71a2108),(1428,p 0x5294)] [])
theorem t6317_ok : checkTreeNode 12 85 7 [1,6,3,0,0,5,0,2,0,0,4] [] [] t6317 = true := by
  decide +kernel
def t6316 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t6316_ok : checkTreeNode 12 85 7 [1,0,3,0,0,5,0,2,0,0,4] [6] [] t6316 = true := by
  decide +kernel
def t6057 : CertTree := (.branch false t13536 [(1,t13537),(2,t13538),(3,t13539),(4,t13540),(7,t13541),(8,t13542)])
theorem t6057_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,2,0,0,6,4] [] [] t6057 = true := by
  dsimp only [t6057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13536_ok,t13537_ok,t13538_ok,t13539_ok,t13540_ok,t13541_ok,t13542_ok]
  decide +kernel
def t6056 : CertTree := (.dual 10005 [(327,p 0x5cb524b96838b418aa279e3882),(390,p 0x5cb524b96838a41889e6922082),(93,p 0xb96a48842079238e1882),(841,p 0x2d4a1238a1082),(841,p 0xa52838a1082)] [])
theorem t6056_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,2,0,6,0,4] [] [] t6056 = true := by
  decide +kernel
def t6055 : CertTree := (.dual 9998 [(833,p 0x5d72d2816938b4988a27922082),(834,p 0x16a50b10840a1082)] [])
theorem t6055_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,2,6,0,0,4] [] [] t6055 = true := by
  decide +kernel
def t6054 : CertTree := (.dual 9998 [(294,p 0x5d75cb41c520c29052279a3082),(294,p 0x5d75ca41c4a0c25051e69a3082),(294,p 0x175d321071a38e1882),(294,p 0x5d725081a38e1882),(883,p 0x174c842038a1082),(882,p 0x5294)] [])
theorem t6054_ok : checkTreeNode 12 85 7 [1,0,0,0,6,3,2,0,0,0,4] [] [] t6054 = true := by
  decide +kernel
def t6053 : CertTree := (.dual 40 [(1,p 0x5d75cb41c520c44729079e3882),(4,p 0x5d754941c4a0c3c72904922082),(1,p 0x5c94a438a1082)] [])
theorem t6053_ok : checkTreeNode 12 85 7 [1,0,0,6,0,3,2,0,0,0,4] [] [] t6053 = true := by
  decide +kernel
def t6052 : CertTree := (.dual 10000 [(511,p 0x5d75cb41c5a0c44f1c831a3082),(57,p 0x5d75cb41c5a0c44f1483122082),(227,p 0x5d74c841c420c3c91083121882),(569,p 0x5d744841c420c3c910830e1882),(568,p 0x2e4a5210840a1082)] [])
theorem t6052_ok : checkTreeNode 12 85 7 [1,0,6,0,0,3,2,0,0,0,4] [] [] t6052 = true := by
  decide +kernel
def t6051 : CertTree := (.dual 10005 [(323,p 0x5d75cb41c5a0c4d13c718838c2),(430,p 0x5d754941c4a0c3cf24418820c2),(537,p 0x5d74c841c420c3c924318818c2),(430,p 0x1725291218c6),(215,p 0x2a4a52),(1398,p 0x5294)] [])
theorem t6051_ok : checkTreeNode 12 85 7 [1,6,0,0,0,3,2,0,0,0,4] [] [] t6051 = true := by
  decide +kernel
def t6050 : CertTree := (.dual 48 [(2,p 0xbaeb96838941889e6962882),(1,p 0xbaeb92838841879a5922082),(2,p 0xbaeb90838841879a4922082),(3,p 0x5d744841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t6050_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,2,0,0,0,4] [6] [] t6050 = true := by
  decide +kernel
def t2349 : CertTree := (.branch false t6323 [(1,t6324),(3,t6325),(4,t6326),(5,t6327),(6,t6328),(8,t6329)])
theorem t2349_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,0,2,0,5,4] [] [] t2349 = true := by
  dsimp only [t2349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6323_ok,t6324_ok,t6325_ok,t6326_ok,t6327_ok,t6328_ok,t6329_ok]
  decide +kernel
def t2348 : CertTree := (.dual 10002 [(121,p 0x5cb5245a905d54cd1883162882),(1243,p 0x5cb5245a904d13cd1483122082),(91,p 0x172d4916a4113cd10840e1882),(212,p 0x2e529244f18a50e1882),(91,p 0x2e529244d18a50e1882)] [])
theorem t2348_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,0,2,5,0,4] [] [] t2348 = true := by
  decide +kernel
def t2347 : CertTree := (.dual 10004 [(703,p 0x5d72d2816939344f1883162882),(78,p 0x5d72d2816939344b1483162882),(78,p 0x5d72d2816939344b1483122082),(79,p 0x5d72d2816939144b1483122082),(703,p 0x2e4a523cb10840e1882)] [])
theorem t2347_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,5,2,0,0,4] [] [] t2347 = true := by
  decide +kernel
def t2346 : CertTree := (.branch false t6316 [(1,t6317),(3,t6318),(4,t6319),(6,t6320),(8,t6321),(9,t6322)])
theorem t2346_ok : checkTreeNode 12 85 6 [1,0,3,0,0,5,0,2,0,0,4] [] [] t2346 = true := by
  dsimp only [t2346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6316_ok,t6317_ok,t6318_ok,t6319_ok,t6320_ok,t6321_ok,t6322_ok]
  decide +kernel
def t2345 : CertTree := (.dual 20 [(2,p 0x5d72d282a990628d1883162882),(1,p 0xba64a5044d18c50e1882)] [])
theorem t2345_ok : checkTreeNode 12 85 6 [1,0,3,0,5,0,0,2,0,0,4] [] [] t2345 = true := by
  decide +kernel
def t2344 : CertTree := (.dual 10001 [(263,p 0x5d72d282e9a2394818a3162882),(1053,p 0x5d72d282689e314814a3122082),(789,p 0x5a943cd14a50a1082)] [])
theorem t2344_ok : checkTreeNode 12 85 6 [1,0,3,5,0,0,0,2,0,0,4] [] [] t2344 = true := by
  decide +kernel
def t2343 : CertTree := (.dual 2 [(1,p 0x174c94a089a6922106)] [])
theorem t2343_ok : checkTreeNode 12 85 6 [1,5,3,0,0,0,0,2,0,0,4] [] [] t2343 = true := by
  decide +kernel
def t2342 : CertTree := (.dual 48 [(2,p 0xbae5a505d344f1883162882),(1,p 0xbae5a504d13cd1483122082),(2,p 0xbae5a504513cd1083122082),(3,p 0xb9694913cd14840e1882),(1,p 0x16a50f34b10840a1082)] [])
theorem t2342_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,0,2,0,0,4] [5] [] t2342 = true := by
  decide +kernel
def t2242 : CertTree := (.branch false t6050 [(1,t6051),(2,t6052),(3,t6053),(4,t6054),(7,t6055),(8,t6056),(9,t6057)])
theorem t2242_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,2,0,0,0,4] [] [] t2242 = true := by
  dsimp only [t2242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6050_ok,t6051_ok,t6052_ok,t6053_ok,t6054_ok,t6055_ok,t6056_ok,t6057_ok]
  decide +kernel
def t691 : CertTree := (.branch false t2342 [(1,t2343),(3,t2344),(4,t2345),(5,t2346),(6,t2347),(8,t2348),(9,t2349)])
theorem t691_ok : checkTreeNode 12 85 5 [1,0,3,0,0,0,0,2,0,0,4] [] [] t691 = true := by
  dsimp only [t691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2342_ok,t2343_ok,t2344_ok,t2345_ok,t2346_ok,t2347_ok,t2348_ok,t2349_ok]
  decide +kernel
def t690 : CertTree := (.dual 10000 [(1146,p 0x172d6a2e5a504d144d1483122082),(104,p 0x172d6a2e5a504d144b1483122082),(208,p 0x172d6a2e5a504513cb1483122082),(105,p 0xb96b51134b10840e1882),(208,p 0xb96b50d14a50e1882)] [])
theorem t690_ok : checkTreeNode 12 85 5 [1,0,3,0,0,0,0,2,0,4,0] [] [] t690 = true := by
  decide +kernel
def t689 : CertTree := (.dual 10003 [(435,p 0x175cb5245a905d344d1883162882),(435,p 0x175cb5245a904d144d1883162082),(869,p 0xbae529244f34910830e1882),(1304,p 0x2e5294)] [])
theorem t689_ok : checkTreeNode 12 85 5 [1,0,3,0,0,0,0,2,4,0,0] [] [] t689 = true := by
  decide +kernel
def t688 : CertTree := (.dual 10003 [(435,p 0x175d72d2816939344d1883162882),(435,p 0x175d72d2812939144d1883162082),(869,p 0xbaea92940f34910830e1882),(1304,p 0x2e5294)] [])
theorem t688_ok : checkTreeNode 12 85 5 [1,0,3,0,0,0,4,2,0,0,0] [] [] t688 = true := by
  decide +kernel
def t687 : CertTree := (.dual 10001 [(769,p 0x175d72d282641cc44d1883122082),(385,p 0x175d72d282641cc3cd1483122082),(577,p 0x175d525282241cc34910830e1882),(192,p 0xbae4a5218a50e1882),(962,p 0x2e5294)] [])
theorem t687_ok : checkTreeNode 12 85 5 [1,0,3,0,0,4,0,2,0,0,0] [] [] t687 = true := by
  decide +kernel
def t686 : CertTree := (.dual 20 [(2,p 0x175d72d282e990628d1883162882),(1,p 0xb96a50d18c50e1882),(2,p 0x2e5294)] [])
theorem t686_ok : checkTreeNode 12 85 5 [1,0,3,0,4,0,0,2,0,0,0] [] [] t686 = true := by
  decide +kernel
def t685 : CertTree := (.dual 25 [(1,p 0x175d72d282eaa2414818a31a2882),(2,p 0x175d72d282689e314814a3122082),(2,p 0x17294a0a1082)] [])
theorem t685_ok : checkTreeNode 12 85 5 [1,0,3,4,0,0,0,2,0,0,0] [] [] t685 = true := by
  decide +kernel
def t684 : CertTree := (.dual 10003 [(435,p 0x175d72d282e9a268c41852082902),(435,p 0x175d72d28268a268c41852082102),(869,p 0x5d75494a089e6922106),(1304,p 0x2e5294)] [])
theorem t684_ok : checkTreeNode 12 85 5 [1,4,3,0,0,0,0,2,0,0,0] [] [] t684 = true := by
  decide +kernel
def t683 : CertTree := (.dual 48 [(2,p 0x2ebae5a505d344f1883162882),(1,p 0x2ebae5a504d13cd1483122082),(2,p 0x2ebae5a504513cd1083122082),(3,p 0x2eb9694913cd14840e1882),(1,p 0xb96a50f34b10840a1082),(15,p 0x5ad6)] [])
theorem t683_ok : checkTreeNode 12 85 5 [1,0,3,0,0,0,0,2,0,0,0] [4] [] t683 = true := by
  decide +kernel
def t654 : CertTree := (.advance 5 7 t2242)
theorem t654_ok : checkTreeNode 12 85 5 [1,0,0,0,0,3,2,0,0,0,4] [] [] t654 = true := by
  dsimp only [t654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2242_ok]
  decide +kernel
def t653 : CertTree := (.dual 9998 [(312,p 0x172d6a2eb96838b4189a279e3882),(521,p 0x172d6a2ea92838941879e4922082),(417,p 0x172d6a2e990838841879248e1882),(208,p 0x2e5ad429291238a1082),(104,p 0xb96b50a4a438a1082),(209,p 0xb5ac38a1082),(208,p 0x2d6b0a1082),(4271,p 0x5ad6)] [])
theorem t653_ok : checkTreeNode 12 85 5 [1,0,0,0,0,3,2,0,0,4,0] [] [] t653 = true := by
  decide +kernel
def t652 : CertTree := (.dual 10002 [(6,p 0x175cb524b96838b418a9e79a3082),(177,p 0x175cb524b96838b41899e79a3082),(6,p 0x175cb524b96838b41899e6922082),(865,p 0x175cb524a92838941879e4922082),(384,p 0xbae5a924c841c79248e1882),(143,p 0x2eb96a48842079238e1882),(418,p 0x175cb52459238a1082)] [])
theorem t652_ok : checkTreeNode 12 85 5 [1,0,0,0,0,3,2,0,4,0,0] [] [] t652 = true := by
  decide +kernel
def t651 : CertTree := (.dual 48 [(2,p 0x175d72d2816938949889e6962882),(1,p 0xbaeb96940949c79a5922082),(2,p 0x5d75cb4a079a4922082),(3,p 0x175cb4a469638e1882),(1,p 0xb96a50b10840a1082),(15,p 0x5ad6)] [])
theorem t651_ok : checkTreeNode 12 85 5 [1,0,0,0,0,3,2,4,0,0,0] [] [] t651 = true := by
  decide +kernel
def t650 : CertTree := (.dual 10005 [(110,p 0x175d75cb41c5a0c29052689e3882),(74,p 0x175d75cb41c5a0c29052679e3882),(111,p 0x175d75cb41c5a0c29052279e3882),(92,p 0x175d75cb41c5a0c21051e6922082),(129,p 0xbaebae520e29061e4922082),(792,p 0xbaeba2420e2106124921882),(128,p 0x2ebaa421010840a1082),(332,p 0xbae525210840a1082),(129,p 0x2e5a9410840a1082),(3609,p 0x5ad6)] [])
theorem t650_ok : checkTreeNode 12 85 5 [1,0,0,0,4,3,2,0,0,0,0] [] [] t650 = true := by
  decide +kernel
def t649 : CertTree := (.dual 10003 [(952,p 0x175d75ca41c420c3c72905922082),(477,p 0x175d74c941c420c3c72905922082),(1428,p 0x5ca5281084)] [])
theorem t649_ok : checkTreeNode 12 85 5 [1,0,0,4,0,3,2,0,0,0,0] [] [] t649 = true := by
  decide +kernel
def t648 : CertTree := (.dual 20 [(1,p 0x175d754941c4a0c3cf1883122082),(1,p 0x175d74c941c420c3cd1483122082),(2,p 0x175d74c841c420c3c910830e1882),(3,p 0x2e5294)] [])
theorem t648_ok : checkTreeNode 12 85 5 [1,0,4,0,0,3,2,0,0,0,0] [] [] t648 = true := by
  decide +kernel
def t647 : CertTree := (.conflictDup 0 2 5 7)
theorem t647_ok : checkTreeNode 12 85 5 [1,4,0,0,0,3,2,0,0,0,0] [] [] t647 = true := by
  decide +kernel
def t646 : CertTree := (.dual 48 [(2,p 0x2ebaeb96838941889e6962882),(1,p 0x2ebaeb92838841879a5922082),(2,p 0x2ebaeb90838841879a4922082),(3,p 0x175d744841c69638e1882),(1,p 0x172d4a10840b10840a1082),(15,p 0x5ad6)] [])
theorem t646_ok : checkTreeNode 12 85 5 [1,0,0,0,0,3,2,0,0,0,0] [4] [] t646 = true := by
  decide +kernel
def t122 : CertTree := (.branch false t683 [(1,t684),(3,t685),(4,t686),(5,t687),(6,t688),(8,t689),(9,t690),(10,t691)])
theorem t122_ok : checkTreeNode 12 85 4 [1,0,3,0,0,0,0,2,0,0,0] [] [] t122 = true := by
  dsimp only [t122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t683_ok,t684_ok,t685_ok,t686_ok,t687_ok,t688_ok,t689_ok,t690_ok,t691_ok]
  decide +kernel
def t120 : CertTree := (.dual 48 [(2,p 0x5d75cb4a0ba689e6962882),(1,p 0x5d75cb4a09a279a5922082),(2,p 0x5d75cb4a08a279a4922082),(3,p 0x175cb4a489e69638e1882),(1,p 0xb96a50f34b10840a1082),(15,p 0x5ad6)] [])
theorem t120_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,0,2,0,0,0] [3] [] t120 = true := by
  decide +kernel
def t116 : CertTree := (.dual 9998 [(526,p 0x2ebae5a502d272689e6962882),(181,p 0x2ebae5a502d27268965962882),(115,p 0x2ebae5a502d27268965922082),(181,p 0x2ebae5a502d27228965922082),(148,p 0x5d725292259248e1882),(148,p 0x172d4a2259238e1882),(543,p 0x2e5a9434b10840a1082),(148,p 0xb96a50d14a50a1082)] [])
theorem t116_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,2,3,0,0,0] [] [] t116 = true := by
  decide +kernel
def t115 : CertTree := (.branch false t646 [(1,t647),(2,t648),(3,t649),(4,t650),(7,t651),(8,t652),(9,t653),(10,t654)])
theorem t115_ok : checkTreeNode 12 85 4 [1,0,0,0,0,3,2,0,0,0,0] [] [] t115 = true := by
  dsimp only [t115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t646_ok,t647_ok,t648_ok,t649_ok,t650_ok,t651_ok,t652_ok,t653_ok,t654_ok]
  decide +kernel
end Pure12L85
