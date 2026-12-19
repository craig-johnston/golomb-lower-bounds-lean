import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228676 : CertTree := (.conflictDup 5 7 7 10)
theorem t228676_ok : checkTreeNode 11 72 17 [1,3,11,9,8,2,16,6,7,5] [] [] t228676 = true := by
  decide +kernel
def t228675 : CertTree := (.dual 4 [(1,p 0x2241cc)] [])
theorem t228675_ok : checkTreeNode 11 72 17 [1,3,11,9,8,2,0,6,7,5] [16] [] t228675 = true := by
  decide +kernel
def t226173 : CertTree := (.branch false t228675 [(6,t228676)])
theorem t226173_ok : checkTreeNode 11 72 16 [1,3,11,9,8,2,0,6,7,5] [] [] t226173 = true := by
  dsimp only [t226173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228675_ok,t228676_ok]
  decide +kernel
def t221142 : CertTree := (.conflictDup 1 5 6 10)
theorem t221142_ok : checkTreeNode 11 72 15 [1,3,12,9,8,2,14,7,6,5] [] [] t221142 = true := by
  decide +kernel
def t221141 : CertTree := (.dual 4 [(1,p 0x2241cc)] [])
theorem t221141_ok : checkTreeNode 11 72 15 [1,3,12,9,8,2,0,7,6,5] [14] [] t221141 = true := by
  decide +kernel
def t221140 : CertTree := (.conflictDup 3 6 7 10)
theorem t221140_ok : checkTreeNode 11 72 15 [1,3,12,14,8,2,7,13,6,5] [] [] t221140 = true := by
  decide +kernel
def t221139 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t221139_ok : checkTreeNode 11 72 15 [1,3,12,0,8,2,7,13,6,5] [14] [] t221139 = true := by
  decide +kernel
def t221138 : CertTree := (.conflictDup 2 4 7 10)
theorem t221138_ok : checkTreeNode 11 72 15 [1,3,12,13,8,2,7,14,6,5] [] [] t221138 = true := by
  decide +kernel
def t221137 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t221137_ok : checkTreeNode 11 72 15 [1,3,12,13,8,2,7,0,6,5] [14] [] t221137 = true := by
  decide +kernel
def t221136 : CertTree := (.conflictDup 0 4 7 10)
theorem t221136_ok : checkTreeNode 11 72 15 [1,3,13,8,10,2,7,14,6,5] [] [] t221136 = true := by
  decide +kernel
def t221135 : CertTree := (.dual 12 [(1,p 0x1529071483094144208)] [])
theorem t221135_ok : checkTreeNode 11 72 15 [1,3,13,8,10,2,7,0,6,5] [14] [] t221135 = true := by
  decide +kernel
def t221134 : CertTree := (.conflictDup 3 5 6 8)
theorem t221134_ok : checkTreeNode 11 72 15 [1,3,12,14,7,2,8,13,6,5] [] [] t221134 = true := by
  decide +kernel
def t221133 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t221133_ok : checkTreeNode 11 72 15 [1,3,12,0,7,2,8,13,6,5] [14] [] t221133 = true := by
  decide +kernel
def t221132 : CertTree := (.conflictDup 2 4 7 10)
theorem t221132_ok : checkTreeNode 11 72 15 [1,3,12,13,7,2,8,14,6,5] [] [] t221132 = true := by
  decide +kernel
def t221131 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t221131_ok : checkTreeNode 11 72 15 [1,3,12,13,7,2,8,0,6,5] [14] [] t221131 = true := by
  decide +kernel
def t221130 : CertTree := (.conflictDup 0 4 7 9)
theorem t221130_ok : checkTreeNode 11 72 15 [1,3,9,7,0,2,8,14,6,5] [] [] t221130 = true := by
  decide +kernel
def t221129 : CertTree := (.conflictDup 2 4 4 6)
theorem t221129_ok : checkTreeNode 11 72 15 [1,3,9,7,14,2,8,0,6,5] [] [] t221129 = true := by
  decide +kernel
def t221128 : CertTree := (.dual 11 [(1,p 0x2a520e25061e3148),(3,p 0x8420314a)] [])
theorem t221128_ok : checkTreeNode 11 72 15 [1,3,9,7,0,2,8,0,6,5] [14] [] t221128 = true := by
  decide +kernel
def t221127 : CertTree := (.advance 0 3 t226173)
theorem t221127_ok : checkTreeNode 11 72 15 [1,3,11,9,8,2,0,6,7,5] [] [] t221127 = true := by
  dsimp only [t221127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226173_ok]
  decide +kernel
def t209500 : CertTree := (.branch false t221141 [(6,t221142)])
theorem t209500_ok : checkTreeNode 11 72 14 [1,3,12,9,8,2,0,7,6,5] [] [] t209500 = true := by
  dsimp only [t209500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221141_ok,t221142_ok]
  decide +kernel
def t209499 : CertTree := (.conflictDup 3 6 7 10)
theorem t209499_ok : checkTreeNode 11 72 14 [1,3,0,13,8,2,7,12,6,5] [] [] t209499 = true := by
  decide +kernel
def t209498 : CertTree := (.conflictDup 0 3 4 7)
theorem t209498_ok : checkTreeNode 11 72 14 [1,3,13,0,8,2,7,12,6,5] [] [] t209498 = true := by
  decide +kernel
def t209497 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t209497_ok : checkTreeNode 11 72 14 [1,3,0,0,8,2,7,12,6,5] [13] [] t209497 = true := by
  decide +kernel
def t209496 : CertTree := (.conflictDup 3 5 6 8)
theorem t209496_ok : checkTreeNode 11 72 14 [1,3,0,12,8,2,7,13,6,5] [] [] t209496 = true := by
  decide +kernel
def t209495 : CertTree := (.conflictDup 0 3 4 7)
theorem t209495_ok : checkTreeNode 11 72 14 [1,3,13,12,8,2,7,0,6,5] [] [] t209495 = true := by
  decide +kernel
def t209494 : CertTree := (.dual 1 [] [])
theorem t209494_ok : checkTreeNode 11 72 14 [1,3,0,12,8,2,7,0,6,5] [13] [] t209494 = true := by
  decide +kernel
def t209493 : CertTree := (.branch false t221139 [(3,t221140)])
theorem t209493_ok : checkTreeNode 11 72 14 [1,3,12,0,8,2,7,13,6,5] [] [] t209493 = true := by
  dsimp only [t209493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221139_ok,t221140_ok]
  decide +kernel
def t209492 : CertTree := (.branch false t221137 [(7,t221138)])
theorem t209492_ok : checkTreeNode 11 72 14 [1,3,12,13,8,2,7,0,6,5] [] [] t209492 = true := by
  dsimp only [t209492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221137_ok,t221138_ok]
  decide +kernel
def t209491 : CertTree := (.dual 1 [] [])
theorem t209491_ok : checkTreeNode 11 72 14 [1,3,12,0,8,2,7,0,6,5] [13] [] t209491 = true := by
  decide +kernel
def t209490 : CertTree := (.conflictDup 4 7 7 9)
theorem t209490_ok : checkTreeNode 11 72 14 [1,3,0,8,10,2,7,13,6,5] [] [] t209490 = true := by
  decide +kernel
def t209489 : CertTree := (.branch false t221135 [(7,t221136)])
theorem t209489_ok : checkTreeNode 11 72 14 [1,3,13,8,10,2,7,0,6,5] [] [] t209489 = true := by
  dsimp only [t209489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221135_ok,t221136_ok]
  decide +kernel
def t209488 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t209488_ok : checkTreeNode 11 72 14 [1,3,0,8,10,2,7,0,6,5] [13] [] t209488 = true := by
  decide +kernel
def t209487 : CertTree := (.conflictDup 3 5 6 8)
theorem t209487_ok : checkTreeNode 11 72 14 [1,3,0,13,7,2,8,12,6,5] [] [] t209487 = true := by
  decide +kernel
def t209486 : CertTree := (.conflictDup 0 3 4 7)
theorem t209486_ok : checkTreeNode 11 72 14 [1,3,13,0,7,2,8,12,6,5] [] [] t209486 = true := by
  decide +kernel
def t209485 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t209485_ok : checkTreeNode 11 72 14 [1,3,0,0,7,2,8,12,6,5] [13] [] t209485 = true := by
  decide +kernel
def t209484 : CertTree := (.conflictDup 3 5 7 9)
theorem t209484_ok : checkTreeNode 11 72 14 [1,3,0,12,7,2,8,13,6,5] [] [] t209484 = true := by
  decide +kernel
def t209483 : CertTree := (.conflictDup 0 3 4 7)
theorem t209483_ok : checkTreeNode 11 72 14 [1,3,13,12,7,2,8,0,6,5] [] [] t209483 = true := by
  decide +kernel
def t209482 : CertTree := (.dual 1 [] [])
theorem t209482_ok : checkTreeNode 11 72 14 [1,3,0,12,7,2,8,0,6,5] [13] [] t209482 = true := by
  decide +kernel
def t209481 : CertTree := (.branch false t221133 [(3,t221134)])
theorem t209481_ok : checkTreeNode 11 72 14 [1,3,12,0,7,2,8,13,6,5] [] [] t209481 = true := by
  dsimp only [t209481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221133_ok,t221134_ok]
  decide +kernel
def t209480 : CertTree := (.branch false t221131 [(7,t221132)])
theorem t209480_ok : checkTreeNode 11 72 14 [1,3,12,13,7,2,8,0,6,5] [] [] t209480 = true := by
  dsimp only [t209480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221131_ok,t221132_ok]
  decide +kernel
def t209479 : CertTree := (.dual 1 [] [])
theorem t209479_ok : checkTreeNode 11 72 14 [1,3,12,0,7,2,8,0,6,5] [13] [] t209479 = true := by
  decide +kernel
def t209478 : CertTree := (.conflictDup 4 7 7 9)
theorem t209478_ok : checkTreeNode 11 72 14 [1,3,0,8,7,2,10,13,6,5] [] [] t209478 = true := by
  decide +kernel
def t209477 : CertTree := (.conflictDup 0 3 3 6)
theorem t209477_ok : checkTreeNode 11 72 14 [1,3,13,8,7,2,10,0,6,5] [] [] t209477 = true := by
  decide +kernel
def t209476 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t209476_ok : checkTreeNode 11 72 14 [1,3,0,8,7,2,10,0,6,5] [13] [] t209476 = true := by
  decide +kernel
def t209475 : CertTree := (.branch false t221128 [(4,t221129),(7,t221130)])
theorem t209475_ok : checkTreeNode 11 72 14 [1,3,9,7,0,2,8,0,6,5] [] [] t209475 = true := by
  dsimp only [t209475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221128_ok,t221129_ok,t221130_ok]
  decide +kernel
def t209474 : CertTree := (.advance 1 3 t221127)
theorem t209474_ok : checkTreeNode 11 72 14 [1,3,11,9,8,2,0,6,7,5] [] [] t209474 = true := by
  dsimp only [t209474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221127_ok]
  decide +kernel
def t209473 : CertTree := (.conflictDup 5 7 8 10)
theorem t209473_ok : checkTreeNode 11 72 14 [1,3,8,0,7,2,13,6,10,5] [] [] t209473 = true := by
  decide +kernel
def t209472 : CertTree := (.conflictDup 2 4 7 10)
theorem t209472_ok : checkTreeNode 11 72 14 [1,3,8,13,7,2,0,6,10,5] [] [] t209472 = true := by
  decide +kernel
def t209471 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t209471_ok : checkTreeNode 11 72 14 [1,3,8,0,7,2,0,6,10,5] [13] [] t209471 = true := by
  decide +kernel
def t187137 : CertTree := (.conflictDup 3 5 6 9)
theorem t187137_ok : checkTreeNode 11 72 13 [1,3,0,9,12,2,8,7,6,5] [] [] t187137 = true := by
  decide +kernel
def t187136 : CertTree := (.conflictDup 2 4 6 9)
theorem t187136_ok : checkTreeNode 11 72 13 [1,3,12,9,0,2,8,7,6,5] [] [] t187136 = true := by
  decide +kernel
def t187135 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187135_ok : checkTreeNode 11 72 13 [1,3,0,9,0,2,8,7,6,5] [12] [] t187135 = true := by
  decide +kernel
def t187134 : CertTree := (.conflictDup 3 6 6 8)
theorem t187134_ok : checkTreeNode 11 72 13 [1,3,0,9,8,2,12,7,6,5] [] [] t187134 = true := by
  decide +kernel
def t187133 : CertTree := (.advance 7 9 t209500)
theorem t187133_ok : checkTreeNode 11 72 13 [1,3,12,9,8,2,0,7,6,5] [] [] t187133 = true := by
  dsimp only [t187133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209500_ok]
  decide +kernel
def t187132 : CertTree := (.dual 10000 [(3333,p 0x1e39cc1c318818c2),(3334,p 0x39ce)] [])
theorem t187132_ok : checkTreeNode 11 72 13 [1,3,0,9,8,2,0,7,6,5] [12] [] t187132 = true := by
  decide +kernel
def t187131 : CertTree := (.conflictDup 4 6 7 9)
theorem t187131_ok : checkTreeNode 11 72 13 [1,3,0,10,12,2,7,8,6,5] [] [] t187131 = true := by
  decide +kernel
def t187130 : CertTree := (.conflictDup 0 4 6 10)
theorem t187130_ok : checkTreeNode 11 72 13 [1,3,12,10,0,2,7,8,6,5] [] [] t187130 = true := by
  decide +kernel
def t187129 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187129_ok : checkTreeNode 11 72 13 [1,3,0,10,0,2,7,8,6,5] [12] [] t187129 = true := by
  decide +kernel
def t187128 : CertTree := (.branch false t209497 [(2,t209498),(3,t209499)])
theorem t187128_ok : checkTreeNode 11 72 13 [1,3,0,0,8,2,7,12,6,5] [] [] t187128 = true := by
  dsimp only [t187128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209497_ok,t209498_ok,t209499_ok]
  decide +kernel
def t187127 : CertTree := (.branch false t209494 [(2,t209495),(7,t209496)])
theorem t187127_ok : checkTreeNode 11 72 13 [1,3,0,12,8,2,7,0,6,5] [] [] t187127 = true := by
  dsimp only [t187127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209494_ok,t209495_ok,t209496_ok]
  decide +kernel
def t187126 : CertTree := (.branch false t209491 [(3,t209492),(7,t209493)])
theorem t187126_ok : checkTreeNode 11 72 13 [1,3,12,0,8,2,7,0,6,5] [] [] t187126 = true := by
  dsimp only [t187126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209491_ok,t209492_ok,t209493_ok]
  decide +kernel
def t187125 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t187125_ok : checkTreeNode 11 72 13 [1,3,0,0,8,2,7,0,6,5] [12] [] t187125 = true := by
  decide +kernel
def t187124 : CertTree := (.conflictDup 4 7 7 10)
theorem t187124_ok : checkTreeNode 11 72 13 [1,3,0,8,12,2,7,10,6,5] [] [] t187124 = true := by
  decide +kernel
def t187123 : CertTree := (.conflictDup 0 3 7 9)
theorem t187123_ok : checkTreeNode 11 72 13 [1,3,12,8,0,2,7,10,6,5] [] [] t187123 = true := by
  decide +kernel
def t187122 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187122_ok : checkTreeNode 11 72 13 [1,3,0,8,0,2,7,10,6,5] [12] [] t187122 = true := by
  decide +kernel
def t187121 : CertTree := (.branch false t209488 [(2,t209489),(7,t209490)])
theorem t187121_ok : checkTreeNode 11 72 13 [1,3,0,8,10,2,7,0,6,5] [] [] t187121 = true := by
  dsimp only [t187121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209488_ok,t209489_ok,t209490_ok]
  decide +kernel
def t187120 : CertTree := (.conflictDup 2 4 7 9)
theorem t187120_ok : checkTreeNode 11 72 13 [1,3,10,8,0,2,7,12,6,5] [] [] t187120 = true := by
  decide +kernel
def t187119 : CertTree := (.conflictDup 1 4 4 7)
theorem t187119_ok : checkTreeNode 11 72 13 [1,3,10,8,12,2,7,0,6,5] [] [] t187119 = true := by
  decide +kernel
def t187118 : CertTree := (.dual 10 [(1,p 0x2a520e25061e3948),(2,p 0x8420314a)] [])
theorem t187118_ok : checkTreeNode 11 72 13 [1,3,10,8,0,2,7,0,6,5] [12] [] t187118 = true := by
  decide +kernel
def t187117 : CertTree := (.branch false t209485 [(2,t209486),(3,t209487)])
theorem t187117_ok : checkTreeNode 11 72 13 [1,3,0,0,7,2,8,12,6,5] [] [] t187117 = true := by
  dsimp only [t187117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209485_ok,t209486_ok,t209487_ok]
  decide +kernel
def t187116 : CertTree := (.branch false t209482 [(2,t209483),(7,t209484)])
theorem t187116_ok : checkTreeNode 11 72 13 [1,3,0,12,7,2,8,0,6,5] [] [] t187116 = true := by
  dsimp only [t187116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209482_ok,t209483_ok,t209484_ok]
  decide +kernel
def t187115 : CertTree := (.branch false t209479 [(3,t209480),(7,t209481)])
theorem t187115_ok : checkTreeNode 11 72 13 [1,3,12,0,7,2,8,0,6,5] [] [] t187115 = true := by
  dsimp only [t187115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209479_ok,t209480_ok,t209481_ok]
  decide +kernel
def t187114 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t187114_ok : checkTreeNode 11 72 13 [1,3,0,0,7,2,8,0,6,5] [12] [] t187114 = true := by
  decide +kernel
def t187113 : CertTree := (.conflictDup 4 7 7 10)
theorem t187113_ok : checkTreeNode 11 72 13 [1,3,0,8,7,2,12,10,6,5] [] [] t187113 = true := by
  decide +kernel
def t187112 : CertTree := (.conflictDup 0 3 7 9)
theorem t187112_ok : checkTreeNode 11 72 13 [1,3,12,8,7,2,0,10,6,5] [] [] t187112 = true := by
  decide +kernel
def t187111 : CertTree := (.dual 2 [(1,p 0xf1ce60e18c4)] [])
theorem t187111_ok : checkTreeNode 11 72 13 [1,3,0,8,7,2,0,10,6,5] [12] [] t187111 = true := by
  decide +kernel
def t187110 : CertTree := (.branch false t209476 [(2,t209477),(7,t209478)])
theorem t187110_ok : checkTreeNode 11 72 13 [1,3,0,8,7,2,10,0,6,5] [] [] t187110 = true := by
  dsimp only [t187110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209476_ok,t209477_ok,t209478_ok]
  decide +kernel
def t187109 : CertTree := (.conflictDup 3 5 5 8)
theorem t187109_ok : checkTreeNode 11 72 13 [1,3,0,7,12,2,8,9,6,5] [] [] t187109 = true := by
  decide +kernel
def t187108 : CertTree := (.conflictDup 1 3 7 9)
theorem t187108_ok : checkTreeNode 11 72 13 [1,3,12,7,0,2,8,9,6,5] [] [] t187108 = true := by
  decide +kernel
def t187107 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187107_ok : checkTreeNode 11 72 13 [1,3,0,7,0,2,8,9,6,5] [12] [] t187107 = true := by
  decide +kernel
def t187106 : CertTree := (.advance 0 3 t209475)
theorem t187106_ok : checkTreeNode 11 72 13 [1,3,9,7,0,2,8,0,6,5] [] [] t187106 = true := by
  dsimp only [t187106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209475_ok]
  decide +kernel
def t187105 : CertTree := (.advance 7 9 t209474)
theorem t187105_ok : checkTreeNode 11 72 13 [1,3,11,9,8,2,0,6,7,5] [] [] t187105 = true := by
  dsimp only [t187105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209474_ok]
  decide +kernel
def t187104 : CertTree := (.conflictDup 4 7 8 10)
theorem t187104_ok : checkTreeNode 11 72 13 [1,3,0,11,8,2,7,6,12,5] [] [] t187104 = true := by
  decide +kernel
def t187103 : CertTree := (.conflictDup 1 3 5 8)
theorem t187103_ok : checkTreeNode 11 72 13 [1,3,12,11,8,2,7,6,0,5] [] [] t187103 = true := by
  decide +kernel
def t187102 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t187102_ok : checkTreeNode 11 72 13 [1,3,0,11,8,2,7,6,0,5] [12] [] t187102 = true := by
  decide +kernel
def t187101 : CertTree := (.conflictDup 4 7 8 10)
theorem t187101_ok : checkTreeNode 11 72 13 [1,3,0,11,7,2,8,6,12,5] [] [] t187101 = true := by
  decide +kernel
def t187100 : CertTree := (.conflictDup 0 3 5 8)
theorem t187100_ok : checkTreeNode 11 72 13 [1,3,12,11,7,2,8,6,0,5] [] [] t187100 = true := by
  decide +kernel
def t187099 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t187099_ok : checkTreeNode 11 72 13 [1,3,0,11,7,2,8,6,0,5] [12] [] t187099 = true := by
  decide +kernel
def t187098 : CertTree := (.branch false t209471 [(3,t209472),(6,t209473)])
theorem t187098_ok : checkTreeNode 11 72 13 [1,3,8,0,7,2,0,6,10,5] [] [] t187098 = true := by
  dsimp only [t187098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209471_ok,t209472_ok,t209473_ok]
  decide +kernel
def t156072 : CertTree := (.branch false t187135 [(2,t187136),(4,t187137)])
theorem t156072_ok : checkTreeNode 11 72 12 [1,3,0,9,0,2,8,7,6,5] [] [] t156072 = true := by
  dsimp only [t156072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187135_ok,t187136_ok,t187137_ok]
  decide +kernel
def t156071 : CertTree := (.branch false t187132 [(2,t187133),(6,t187134)])
theorem t156071_ok : checkTreeNode 11 72 12 [1,3,0,9,8,2,0,7,6,5] [] [] t156071 = true := by
  dsimp only [t156071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187132_ok,t187133_ok,t187134_ok]
  decide +kernel
def t156070 : CertTree := (.branch false t187129 [(2,t187130),(4,t187131)])
theorem t156070_ok : checkTreeNode 11 72 12 [1,3,0,10,0,2,7,8,6,5] [] [] t156070 = true := by
  dsimp only [t156070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187129_ok,t187130_ok,t187131_ok]
  decide +kernel
def t156069 : CertTree := (.branch false t187125 [(2,t187126),(3,t187127),(7,t187128)])
theorem t156069_ok : checkTreeNode 11 72 12 [1,3,0,0,8,2,7,0,6,5] [] [] t156069 = true := by
  dsimp only [t156069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187125_ok,t187126_ok,t187127_ok,t187128_ok]
  decide +kernel
def t156068 : CertTree := (.branch false t187122 [(2,t187123),(4,t187124)])
theorem t156068_ok : checkTreeNode 11 72 12 [1,3,0,8,0,2,7,10,6,5] [] [] t156068 = true := by
  dsimp only [t156068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187122_ok,t187123_ok,t187124_ok]
  decide +kernel
def t156067 : CertTree := (.advance 4 6 t187121)
theorem t156067_ok : checkTreeNode 11 72 12 [1,3,0,8,10,2,7,0,6,5] [] [] t156067 = true := by
  dsimp only [t156067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187121_ok]
  decide +kernel
def t156066 : CertTree := (.branch false t187118 [(4,t187119),(7,t187120)])
theorem t156066_ok : checkTreeNode 11 72 12 [1,3,10,8,0,2,7,0,6,5] [] [] t156066 = true := by
  dsimp only [t156066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187118_ok,t187119_ok,t187120_ok]
  decide +kernel
def t156065 : CertTree := (.branch false t187114 [(2,t187115),(3,t187116),(7,t187117)])
theorem t156065_ok : checkTreeNode 11 72 12 [1,3,0,0,7,2,8,0,6,5] [] [] t156065 = true := by
  dsimp only [t156065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187114_ok,t187115_ok,t187116_ok,t187117_ok]
  decide +kernel
def t156064 : CertTree := (.branch false t187111 [(2,t187112),(6,t187113)])
theorem t156064_ok : checkTreeNode 11 72 12 [1,3,0,8,7,2,0,10,6,5] [] [] t156064 = true := by
  dsimp only [t156064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187111_ok,t187112_ok,t187113_ok]
  decide +kernel
def t156063 : CertTree := (.advance 5 7 t187110)
theorem t156063_ok : checkTreeNode 11 72 12 [1,3,0,8,7,2,10,0,6,5] [] [] t156063 = true := by
  dsimp only [t156063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187110_ok]
  decide +kernel
def t156062 : CertTree := (.branch false t187107 [(2,t187108),(4,t187109)])
theorem t156062_ok : checkTreeNode 11 72 12 [1,3,0,7,0,2,8,9,6,5] [] [] t156062 = true := by
  dsimp only [t156062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187107_ok,t187108_ok,t187109_ok]
  decide +kernel
def t156061 : CertTree := (.advance 1 3 t187106)
theorem t156061_ok : checkTreeNode 11 72 12 [1,3,9,7,0,2,8,0,6,5] [] [] t156061 = true := by
  dsimp only [t156061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187106_ok]
  decide +kernel
def t156060 : CertTree := (.conflictDup 5 7 7 9)
theorem t156060_ok : checkTreeNode 11 72 12 [1,3,0,9,8,2,11,6,7,5] [] [] t156060 = true := by
  decide +kernel
def t156059 : CertTree := (.advance 8 10 t187105)
theorem t156059_ok : checkTreeNode 11 72 12 [1,3,11,9,8,2,0,6,7,5] [] [] t156059 = true := by
  dsimp only [t156059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187105_ok]
  decide +kernel
def t156058 : CertTree := (.dual 10000 [(3333,p 0x1e39cc1c318818c2),(3334,p 0x39ce)] [])
theorem t156058_ok : checkTreeNode 11 72 12 [1,3,0,9,8,2,0,6,7,5] [11] [] t156058 = true := by
  decide +kernel
def t156057 : CertTree := (.conflictDup 4 7 7 9)
theorem t156057_ok : checkTreeNode 11 72 12 [1,3,0,0,8,2,7,6,11,5] [] [] t156057 = true := by
  decide +kernel
def t156056 : CertTree := (.branch false t187102 [(2,t187103),(8,t187104)])
theorem t156056_ok : checkTreeNode 11 72 12 [1,3,0,11,8,2,7,6,0,5] [] [] t156056 = true := by
  dsimp only [t156056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187102_ok,t187103_ok,t187104_ok]
  decide +kernel
def t156055 : CertTree := (.conflictDup 0 3 5 8)
theorem t156055_ok : checkTreeNode 11 72 12 [1,3,11,0,8,2,7,6,0,5] [] [] t156055 = true := by
  decide +kernel
def t156054 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t156054_ok : checkTreeNode 11 72 12 [1,3,0,0,8,2,7,6,0,5] [11] [] t156054 = true := by
  decide +kernel
def t156053 : CertTree := (.dual 6 [(1,p 0x24418820c2)] [])
theorem t156053_ok : checkTreeNode 11 72 12 [1,3,0,8,10,2,7,6,11,5] [] [] t156053 = true := by
  decide +kernel
def t156052 : CertTree := (.conflictDup 0 3 5 8)
theorem t156052_ok : checkTreeNode 11 72 12 [1,3,11,8,10,2,7,6,0,5] [] [] t156052 = true := by
  decide +kernel
def t156051 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t156051_ok : checkTreeNode 11 72 12 [1,3,0,8,10,2,7,6,0,5] [11] [] t156051 = true := by
  decide +kernel
def t156050 : CertTree := (.conflictDup 5 8 8 10)
theorem t156050_ok : checkTreeNode 11 72 12 [1,3,0,0,7,2,8,6,11,5] [] [] t156050 = true := by
  decide +kernel
def t156049 : CertTree := (.branch false t187099 [(2,t187100),(8,t187101)])
theorem t156049_ok : checkTreeNode 11 72 12 [1,3,0,11,7,2,8,6,0,5] [] [] t156049 = true := by
  dsimp only [t156049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187099_ok,t187100_ok,t187101_ok]
  decide +kernel
def t156048 : CertTree := (.conflictDup 1 3 6 8)
theorem t156048_ok : checkTreeNode 11 72 12 [1,3,11,0,7,2,8,6,0,5] [] [] t156048 = true := by
  decide +kernel
def t156047 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t156047_ok : checkTreeNode 11 72 12 [1,3,0,0,7,2,8,6,0,5] [11] [] t156047 = true := by
  decide +kernel
def t156046 : CertTree := (.conflictDup 6 8 8 10)
theorem t156046_ok : checkTreeNode 11 72 12 [1,3,0,8,7,2,10,6,11,5] [] [] t156046 = true := by
  decide +kernel
def t156045 : CertTree := (.conflictDup 2 4 4 7)
theorem t156045_ok : checkTreeNode 11 72 12 [1,3,11,8,7,2,10,6,0,5] [] [] t156045 = true := by
  decide +kernel
def t156044 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t156044_ok : checkTreeNode 11 72 12 [1,3,0,8,7,2,10,6,0,5] [11] [] t156044 = true := by
  decide +kernel
def t156043 : CertTree := (.advance 0 3 t187098)
theorem t156043_ok : checkTreeNode 11 72 12 [1,3,8,0,7,2,0,6,10,5] [] [] t156043 = true := by
  dsimp only [t156043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187098_ok]
  decide +kernel
def t118828 : CertTree := (.advance 8 10 t156072)
theorem t118828_ok : checkTreeNode 11 72 11 [1,3,0,9,0,2,8,7,6,5] [] [] t118828 = true := by
  dsimp only [t118828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156072_ok]
  decide +kernel
def t118827 : CertTree := (.advance 8 10 t156071)
theorem t118827_ok : checkTreeNode 11 72 11 [1,3,0,9,8,2,0,7,6,5] [] [] t118827 = true := by
  dsimp only [t118827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156071_ok]
  decide +kernel
def t118826 : CertTree := (.conflictDup 4 7 7 10)
theorem t118826_ok : checkTreeNode 11 72 11 [1,3,0,0,10,2,7,8,6,5] [] [] t118826 = true := by
  decide +kernel
def t118825 : CertTree := (.advance 8 10 t156070)
theorem t118825_ok : checkTreeNode 11 72 11 [1,3,0,10,0,2,7,8,6,5] [] [] t118825 = true := by
  dsimp only [t118825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156070_ok]
  decide +kernel
def t118824 : CertTree := (.conflictDup 0 3 7 9)
theorem t118824_ok : checkTreeNode 11 72 11 [1,3,10,0,0,2,7,8,6,5] [] [] t118824 = true := by
  decide +kernel
def t118823 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t118823_ok : checkTreeNode 11 72 11 [1,3,0,0,0,2,7,8,6,5] [10] [] t118823 = true := by
  decide +kernel
def t118822 : CertTree := (.advance 8 10 t156069)
theorem t118822_ok : checkTreeNode 11 72 11 [1,3,0,0,8,2,7,0,6,5] [] [] t118822 = true := by
  dsimp only [t118822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156069_ok]
  decide +kernel
def t118821 : CertTree := (.advance 8 10 t156068)
theorem t118821_ok : checkTreeNode 11 72 11 [1,3,0,8,0,2,7,10,6,5] [] [] t118821 = true := by
  dsimp only [t118821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156068_ok]
  decide +kernel
def t118820 : CertTree := (.advance 8 10 t156067)
theorem t118820_ok : checkTreeNode 11 72 11 [1,3,0,8,10,2,7,0,6,5] [] [] t118820 = true := by
  dsimp only [t118820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156067_ok]
  decide +kernel
def t118819 : CertTree := (.advance 8 10 t156066)
theorem t118819_ok : checkTreeNode 11 72 11 [1,3,10,8,0,2,7,0,6,5] [] [] t118819 = true := by
  dsimp only [t118819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156066_ok]
  decide +kernel
def t118818 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t118818_ok : checkTreeNode 11 72 11 [1,3,0,8,0,2,7,0,6,5] [10] [] t118818 = true := by
  decide +kernel
def t118817 : CertTree := (.conflictDup 4 7 7 10)
theorem t118817_ok : checkTreeNode 11 72 11 [1,3,0,0,7,2,10,8,6,5] [] [] t118817 = true := by
  decide +kernel
def t118816 : CertTree := (.conflictDup 3 6 7 10)
theorem t118816_ok : checkTreeNode 11 72 11 [1,3,0,10,7,2,0,8,6,5] [] [] t118816 = true := by
  decide +kernel
def t118815 : CertTree := (.conflictDup 0 3 7 9)
theorem t118815_ok : checkTreeNode 11 72 11 [1,3,10,0,7,2,0,8,6,5] [] [] t118815 = true := by
  decide +kernel
def t118814 : CertTree := (.dual 10001 [(1429,p 0x111ce60e728d1c318818c2),(1428,p 0x78e730b1c318818c2),(1429,p 0x1ce71618c6)] [])
theorem t118814_ok : checkTreeNode 11 72 11 [1,3,0,0,7,2,0,8,6,5] [10] [] t118814 = true := by
  decide +kernel
def t118813 : CertTree := (.advance 8 10 t156065)
theorem t118813_ok : checkTreeNode 11 72 11 [1,3,0,0,7,2,8,0,6,5] [] [] t118813 = true := by
  dsimp only [t118813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156065_ok]
  decide +kernel
def t118812 : CertTree := (.advance 8 10 t156064)
theorem t118812_ok : checkTreeNode 11 72 11 [1,3,0,8,7,2,0,10,6,5] [] [] t118812 = true := by
  dsimp only [t118812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156064_ok]
  decide +kernel
def t118811 : CertTree := (.advance 8 10 t156063)
theorem t118811_ok : checkTreeNode 11 72 11 [1,3,0,8,7,2,10,0,6,5] [] [] t118811 = true := by
  dsimp only [t118811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156063_ok]
  decide +kernel
def t118810 : CertTree := (.dual 2 [(1,p 0x99e39cc)] [])
theorem t118810_ok : checkTreeNode 11 72 11 [1,3,10,8,7,2,0,0,6,5] [] [] t118810 = true := by
  decide +kernel
def t118809 : CertTree := (.dual 10005 [(667,p 0x2aa94730a39441c83c618830c2),(1333,p 0x842018c6)] [])
theorem t118809_ok : checkTreeNode 11 72 11 [1,3,0,8,7,2,0,0,6,5] [10] [] t118809 = true := by
  decide +kernel
def t118808 : CertTree := (.advance 8 10 t156062)
theorem t118808_ok : checkTreeNode 11 72 11 [1,3,0,7,0,2,8,9,6,5] [] [] t118808 = true := by
  dsimp only [t118808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156062_ok]
  decide +kernel
def t118807 : CertTree := (.advance 8 10 t156061)
theorem t118807_ok : checkTreeNode 11 72 11 [1,3,9,7,0,2,8,0,6,5] [] [] t118807 = true := by
  dsimp only [t118807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156061_ok]
  decide +kernel
def t118806 : CertTree := (.branch false t156058 [(2,t156059),(6,t156060)])
theorem t118806_ok : checkTreeNode 11 72 11 [1,3,0,9,8,2,0,6,7,5] [] [] t118806 = true := by
  dsimp only [t118806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156058_ok,t156059_ok,t156060_ok]
  decide +kernel
def t118805 : CertTree := (.conflictDup 4 6 8 10)
theorem t118805_ok : checkTreeNode 11 72 11 [1,3,0,8,10,2,9,6,7,5] [] [] t118805 = true := by
  decide +kernel
def t118804 : CertTree := (.conflictDup 2 4 7 10)
theorem t118804_ok : checkTreeNode 11 72 11 [1,3,10,8,0,2,9,6,7,5] [] [] t118804 = true := by
  decide +kernel
def t118803 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t118803_ok : checkTreeNode 11 72 11 [1,3,0,8,0,2,9,6,7,5] [10] [] t118803 = true := by
  decide +kernel
def t118802 : CertTree := (.conflictDup 5 7 8 10)
theorem t118802_ok : checkTreeNode 11 72 11 [1,3,0,8,9,2,10,6,7,5] [] [] t118802 = true := by
  decide +kernel
def t118801 : CertTree := (.conflictDup 2 4 7 10)
theorem t118801_ok : checkTreeNode 11 72 11 [1,3,10,8,9,2,0,6,7,5] [] [] t118801 = true := by
  decide +kernel
def t118800 : CertTree := (.dual 10001 [(1429,p 0x44739839ca1c318818c2),(1428,p 0x1e39cc1c318818c2),(1429,p 0x739c18c6)] [])
theorem t118800_ok : checkTreeNode 11 72 11 [1,3,0,8,9,2,0,6,7,5] [10] [] t118800 = true := by
  decide +kernel
def t118799 : CertTree := (.branch false t156054 [(2,t156055),(3,t156056),(8,t156057)])
theorem t118799_ok : checkTreeNode 11 72 11 [1,3,0,0,8,2,7,6,0,5] [] [] t118799 = true := by
  dsimp only [t118799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156054_ok,t156055_ok,t156056_ok,t156057_ok]
  decide +kernel
def t118798 : CertTree := (.conflictDup 5 8 8 10)
theorem t118798_ok : checkTreeNode 11 72 11 [1,3,0,8,0,2,7,6,10,5] [] [] t118798 = true := by
  decide +kernel
def t118797 : CertTree := (.branch false t156051 [(2,t156052),(8,t156053)])
theorem t118797_ok : checkTreeNode 11 72 11 [1,3,0,8,10,2,7,6,0,5] [] [] t118797 = true := by
  dsimp only [t118797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156051_ok,t156052_ok,t156053_ok]
  decide +kernel
def t118796 : CertTree := (.conflictDup 1 3 6 8)
theorem t118796_ok : checkTreeNode 11 72 11 [1,3,10,8,0,2,7,6,0,5] [] [] t118796 = true := by
  decide +kernel
def t118795 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t118795_ok : checkTreeNode 11 72 11 [1,3,0,8,0,2,7,6,0,5] [10] [] t118795 = true := by
  decide +kernel
def t118794 : CertTree := (.conflictDup 4 7 7 10)
theorem t118794_ok : checkTreeNode 11 72 11 [1,3,0,0,7,2,10,6,8,5] [] [] t118794 = true := by
  decide +kernel
def t118793 : CertTree := (.conflictDup 3 6 7 10)
theorem t118793_ok : checkTreeNode 11 72 11 [1,3,0,10,7,2,0,6,8,5] [] [] t118793 = true := by
  decide +kernel
def t118792 : CertTree := (.conflictDup 1 3 8 10)
theorem t118792_ok : checkTreeNode 11 72 11 [1,3,10,0,7,2,0,6,8,5] [] [] t118792 = true := by
  decide +kernel
def t118791 : CertTree := (.dual 10001 [(1429,p 0x111ce60e728d1c318818c2),(1428,p 0x78e730b1c318818c2),(1429,p 0x1ce71618c6)] [])
theorem t118791_ok : checkTreeNode 11 72 11 [1,3,0,0,7,2,0,6,8,5] [10] [] t118791 = true := by
  decide +kernel
def t118790 : CertTree := (.branch false t156047 [(2,t156048),(3,t156049),(8,t156050)])
theorem t118790_ok : checkTreeNode 11 72 11 [1,3,0,0,7,2,8,6,0,5] [] [] t118790 = true := by
  dsimp only [t118790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156047_ok,t156048_ok,t156049_ok,t156050_ok]
  decide +kernel
def t118789 : CertTree := (.conflictDup 3 5 8 10)
theorem t118789_ok : checkTreeNode 11 72 11 [1,3,0,8,7,2,0,6,10,5] [] [] t118789 = true := by
  decide +kernel
def t118788 : CertTree := (.branch false t156044 [(2,t156045),(8,t156046)])
theorem t118788_ok : checkTreeNode 11 72 11 [1,3,0,8,7,2,10,6,0,5] [] [] t118788 = true := by
  dsimp only [t118788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156044_ok,t156045_ok,t156046_ok]
  decide +kernel
def t118787 : CertTree := (.dual 10001 [(2000,p 0x2a525044839839ca),(667,p 0x2a4a50)] [])
theorem t118787_ok : checkTreeNode 11 72 11 [1,3,10,8,7,2,0,6,0,5] [] [] t118787 = true := by
  decide +kernel
def t118786 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t118786_ok : checkTreeNode 11 72 11 [1,3,0,8,7,2,0,6,0,5] [10] [] t118786 = true := by
  decide +kernel
def t118785 : CertTree := (.advance 1 3 t156043)
theorem t118785_ok : checkTreeNode 11 72 11 [1,3,8,0,7,2,0,6,10,5] [] [] t118785 = true := by
  dsimp only [t118785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156043_ok]
  decide +kernel
def t118784 : CertTree := (.conflictDup 0 3 5 7)
theorem t118784_ok : checkTreeNode 11 72 11 [1,3,8,0,7,2,10,6,0,5] [] [] t118784 = true := by
  decide +kernel
def t118783 : CertTree := (.dual 10001 [(2000,p 0x2a525044839839ca),(667,p 0x2a4a50)] [])
theorem t118783_ok : checkTreeNode 11 72 11 [1,3,8,10,7,2,0,6,0,5] [] [] t118783 = true := by
  decide +kernel
def t118782 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t118782_ok : checkTreeNode 11 72 11 [1,3,8,0,7,2,0,6,0,5] [10] [] t118782 = true := by
  decide +kernel
def t118781 : CertTree := (.conflictDup 3 6 7 10)
theorem t118781_ok : checkTreeNode 11 72 11 [1,3,0,7,10,2,9,6,8,5] [] [] t118781 = true := by
  decide +kernel
def t118780 : CertTree := (.conflictDup 1 3 8 10)
theorem t118780_ok : checkTreeNode 11 72 11 [1,3,10,7,0,2,9,6,8,5] [] [] t118780 = true := by
  decide +kernel
def t118779 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t118779_ok : checkTreeNode 11 72 11 [1,3,0,7,0,2,9,6,8,5] [10] [] t118779 = true := by
  decide +kernel
def t118778 : CertTree := (.conflictDup 3 5 6 8)
theorem t118778_ok : checkTreeNode 11 72 11 [1,3,0,7,9,2,10,6,8,5] [] [] t118778 = true := by
  decide +kernel
def t118777 : CertTree := (.conflictDup 1 3 8 10)
theorem t118777_ok : checkTreeNode 11 72 11 [1,3,10,7,9,2,0,6,8,5] [] [] t118777 = true := by
  decide +kernel
def t118776 : CertTree := (.dual 12 [(1,p 0xa92730939441c834618830c2)] [])
theorem t118776_ok : checkTreeNode 11 72 11 [1,3,0,7,9,2,0,6,8,5] [10] [] t118776 = true := by
  decide +kernel
def t80236 : CertTree := (.conflictDup 4 6 8 10)
theorem t80236_ok : checkTreeNode 11 72 10 [1,3,0,0,9,2,8,7,6,5] [] [] t80236 = true := by
  decide +kernel
def t80235 : CertTree := (.advance 5 7 t118828)
theorem t80235_ok : checkTreeNode 11 72 10 [1,3,0,9,0,2,8,7,6,5] [] [] t80235 = true := by
  dsimp only [t80235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118828_ok]
  decide +kernel
def t80234 : CertTree := (.conflictDup 0 3 7 9)
theorem t80234_ok : checkTreeNode 11 72 10 [1,3,9,0,0,2,8,7,6,5] [] [] t80234 = true := by
  decide +kernel
def t80233 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t80233_ok : checkTreeNode 11 72 10 [1,3,0,0,0,2,8,7,6,5] [9] [] t80233 = true := by
  decide +kernel
def t80232 : CertTree := (.conflictDup 5 7 8 10)
theorem t80232_ok : checkTreeNode 11 72 10 [1,3,0,0,8,2,9,7,6,5] [] [] t80232 = true := by
  decide +kernel
def t80231 : CertTree := (.advance 4 6 t118827)
theorem t80231_ok : checkTreeNode 11 72 10 [1,3,0,9,8,2,0,7,6,5] [] [] t80231 = true := by
  dsimp only [t80231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118827_ok]
  decide +kernel
def t80230 : CertTree := (.conflictDup 0 3 7 9)
theorem t80230_ok : checkTreeNode 11 72 10 [1,3,9,0,8,2,0,7,6,5] [] [] t80230 = true := by
  decide +kernel
def t80229 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t80229_ok : checkTreeNode 11 72 10 [1,3,0,0,8,2,0,7,6,5] [9] [] t80229 = true := by
  decide +kernel
def t80228 : CertTree := (.conflictDup 5 7 8 10)
theorem t80228_ok : checkTreeNode 11 72 10 [1,3,0,8,0,2,9,7,6,5] [] [] t80228 = true := by
  decide +kernel
def t80227 : CertTree := (.conflictDup 4 6 8 10)
theorem t80227_ok : checkTreeNode 11 72 10 [1,3,0,8,9,2,0,7,6,5] [] [] t80227 = true := by
  decide +kernel
def t80226 : CertTree := (.conflictDup 0 3 7 9)
theorem t80226_ok : checkTreeNode 11 72 10 [1,3,9,8,0,2,0,7,6,5] [] [] t80226 = true := by
  decide +kernel
def t80225 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t80225_ok : checkTreeNode 11 72 10 [1,3,0,8,0,2,0,7,6,5] [9] [] t80225 = true := by
  decide +kernel
def t80224 : CertTree := (.branch false t118823 [(2,t118824),(3,t118825),(4,t118826)])
theorem t80224_ok : checkTreeNode 11 72 10 [1,3,0,0,0,2,7,8,6,5] [] [] t80224 = true := by
  dsimp only [t80224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118823_ok,t118824_ok,t118825_ok,t118826_ok]
  decide +kernel
def t80223 : CertTree := (.advance 4 6 t118822)
theorem t80223_ok : checkTreeNode 11 72 10 [1,3,0,0,8,2,7,0,6,5] [] [] t80223 = true := by
  dsimp only [t80223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118822_ok]
  decide +kernel
def t80222 : CertTree := (.branch false t118818 [(2,t118819),(4,t118820),(7,t118821)])
theorem t80222_ok : checkTreeNode 11 72 10 [1,3,0,8,0,2,7,0,6,5] [] [] t80222 = true := by
  dsimp only [t80222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118818_ok,t118819_ok,t118820_ok,t118821_ok]
  decide +kernel
def t80221 : CertTree := (.branch false t118814 [(2,t118815),(3,t118816),(6,t118817)])
theorem t80221_ok : checkTreeNode 11 72 10 [1,3,0,0,7,2,0,8,6,5] [] [] t80221 = true := by
  dsimp only [t80221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118814_ok,t118815_ok,t118816_ok,t118817_ok]
  decide +kernel
def t80220 : CertTree := (.advance 5 7 t118813)
theorem t80220_ok : checkTreeNode 11 72 10 [1,3,0,0,7,2,8,0,6,5] [] [] t80220 = true := by
  dsimp only [t80220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118813_ok]
  decide +kernel
def t80219 : CertTree := (.branch false t118809 [(2,t118810),(6,t118811),(7,t118812)])
theorem t80219_ok : checkTreeNode 11 72 10 [1,3,0,8,7,2,0,0,6,5] [] [] t80219 = true := by
  dsimp only [t80219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118809_ok,t118810_ok,t118811_ok,t118812_ok]
  decide +kernel
def t80218 : CertTree := (.conflictDup 5 7 8 10)
theorem t80218_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,9,8,6,5] [] [] t80218 = true := by
  decide +kernel
def t80217 : CertTree := (.conflictDup 4 6 8 10)
theorem t80217_ok : checkTreeNode 11 72 10 [1,3,0,7,9,2,0,8,6,5] [] [] t80217 = true := by
  decide +kernel
def t80216 : CertTree := (.conflictDup 1 4 7 10)
theorem t80216_ok : checkTreeNode 11 72 10 [1,3,9,7,0,2,0,8,6,5] [] [] t80216 = true := by
  decide +kernel
def t80215 : CertTree := (.dual 10002 [(909,p 0x1320e61e314824418820c2),(455,p 0x1120e61a314824418820c2),(909,p 0x2239cc34629020c6)] [])
theorem t80215_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,0,8,6,5] [9] [] t80215 = true := by
  decide +kernel
def t80214 : CertTree := (.advance 5 7 t118808)
theorem t80214_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,8,9,6,5] [] [] t80214 = true := by
  dsimp only [t80214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118808_ok]
  decide +kernel
def t80213 : CertTree := (.conflictDup 4 6 8 10)
theorem t80213_ok : checkTreeNode 11 72 10 [1,3,0,7,9,2,8,0,6,5] [] [] t80213 = true := by
  decide +kernel
def t80212 : CertTree := (.advance 5 7 t118807)
theorem t80212_ok : checkTreeNode 11 72 10 [1,3,9,7,0,2,8,0,6,5] [] [] t80212 = true := by
  dsimp only [t80212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118807_ok]
  decide +kernel
def t80211 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t80211_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,8,0,6,5] [9] [] t80211 = true := by
  decide +kernel
def t80210 : CertTree := (.conflictDup 3 5 7 9)
theorem t80210_ok : checkTreeNode 11 72 10 [1,3,0,7,8,2,0,9,6,5] [] [] t80210 = true := by
  decide +kernel
def t80209 : CertTree := (.conflictDup 5 7 8 10)
theorem t80209_ok : checkTreeNode 11 72 10 [1,3,0,7,8,2,9,0,6,5] [] [] t80209 = true := by
  decide +kernel
def t80208 : CertTree := (.dual 1 [(1,p 0x2239ce)] [])
theorem t80208_ok : checkTreeNode 11 72 10 [1,3,9,7,8,2,0,0,6,5] [] [] t80208 = true := by
  decide +kernel
def t80207 : CertTree := (.dual 9999 [(667,p 0x2aa94730939441c834618830c2),(166,p 0x2a990730839439c834618830c2)] [])
theorem t80207_ok : checkTreeNode 11 72 10 [1,3,0,7,8,2,0,0,6,5] [9] [] t80207 = true := by
  decide +kernel
def t80206 : CertTree := (.dual 4 [(1,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t80206_ok : checkTreeNode 11 72 10 [1,3,0,0,8,2,9,6,7,5] [] [] t80206 = true := by
  decide +kernel
def t80205 : CertTree := (.advance 4 6 t118806)
theorem t80205_ok : checkTreeNode 11 72 10 [1,3,0,9,8,2,0,6,7,5] [] [] t80205 = true := by
  dsimp only [t80205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118806_ok]
  decide +kernel
def t80204 : CertTree := (.conflictDup 1 3 8 10)
theorem t80204_ok : checkTreeNode 11 72 10 [1,3,9,0,8,2,0,6,7,5] [] [] t80204 = true := by
  decide +kernel
def t80203 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t80203_ok : checkTreeNode 11 72 10 [1,3,0,0,8,2,0,6,7,5] [9] [] t80203 = true := by
  decide +kernel
def t80202 : CertTree := (.branch false t118803 [(2,t118804),(4,t118805)])
theorem t80202_ok : checkTreeNode 11 72 10 [1,3,0,8,0,2,9,6,7,5] [] [] t80202 = true := by
  dsimp only [t80202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118803_ok,t118804_ok,t118805_ok]
  decide +kernel
def t80201 : CertTree := (.branch false t118800 [(2,t118801),(6,t118802)])
theorem t80201_ok : checkTreeNode 11 72 10 [1,3,0,8,9,2,0,6,7,5] [] [] t80201 = true := by
  dsimp only [t80201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118800_ok,t118801_ok,t118802_ok]
  decide +kernel
def t80200 : CertTree := (.conflictDup 1 3 8 10)
theorem t80200_ok : checkTreeNode 11 72 10 [1,3,9,8,0,2,0,6,7,5] [] [] t80200 = true := by
  decide +kernel
def t80199 : CertTree := (.dual 10002 [(909,p 0x1320e61e314824418820c2),(455,p 0x1120e61a314824418820c2),(909,p 0x2239cc34629020c6)] [])
theorem t80199_ok : checkTreeNode 11 72 10 [1,3,0,8,0,2,0,6,7,5] [9] [] t80199 = true := by
  decide +kernel
def t80198 : CertTree := (.advance 4 6 t118799)
theorem t80198_ok : checkTreeNode 11 72 10 [1,3,0,0,8,2,7,6,0,5] [] [] t80198 = true := by
  dsimp only [t80198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118799_ok]
  decide +kernel
def t80197 : CertTree := (.branch false t118795 [(2,t118796),(4,t118797),(8,t118798)])
theorem t80197_ok : checkTreeNode 11 72 10 [1,3,0,8,0,2,7,6,0,5] [] [] t80197 = true := by
  dsimp only [t80197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118795_ok,t118796_ok,t118797_ok,t118798_ok]
  decide +kernel
def t80196 : CertTree := (.branch false t118791 [(2,t118792),(3,t118793),(6,t118794)])
theorem t80196_ok : checkTreeNode 11 72 10 [1,3,0,0,7,2,0,6,8,5] [] [] t80196 = true := by
  dsimp only [t80196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118791_ok,t118792_ok,t118793_ok,t118794_ok]
  decide +kernel
def t80195 : CertTree := (.advance 5 7 t118790)
theorem t80195_ok : checkTreeNode 11 72 10 [1,3,0,0,7,2,8,6,0,5] [] [] t80195 = true := by
  dsimp only [t80195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118790_ok]
  decide +kernel
def t80194 : CertTree := (.branch false t118786 [(2,t118787),(6,t118788),(8,t118789)])
theorem t80194_ok : checkTreeNode 11 72 10 [1,3,0,8,7,2,0,6,0,5] [] [] t80194 = true := by
  dsimp only [t80194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118786_ok,t118787_ok,t118788_ok,t118789_ok]
  decide +kernel
def t80193 : CertTree := (.branch false t118782 [(3,t118783),(6,t118784),(8,t118785)])
theorem t80193_ok : checkTreeNode 11 72 10 [1,3,8,0,7,2,0,6,0,5] [] [] t80193 = true := by
  dsimp only [t80193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118782_ok,t118783_ok,t118784_ok,t118785_ok]
  decide +kernel
def t80192 : CertTree := (.branch false t118779 [(2,t118780),(4,t118781)])
theorem t80192_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,9,6,8,5] [] [] t80192 = true := by
  dsimp only [t80192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118779_ok,t118780_ok,t118781_ok]
  decide +kernel
def t80191 : CertTree := (.branch false t118776 [(2,t118777),(6,t118778)])
theorem t80191_ok : checkTreeNode 11 72 10 [1,3,0,7,9,2,0,6,8,5] [] [] t80191 = true := by
  dsimp only [t80191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118776_ok,t118777_ok,t118778_ok]
  decide +kernel
def t80190 : CertTree := (.conflictDup 0 3 8 10)
theorem t80190_ok : checkTreeNode 11 72 10 [1,3,9,7,0,2,0,6,8,5] [] [] t80190 = true := by
  decide +kernel
def t80189 : CertTree := (.dual 10002 [(909,p 0x1320e61e314824418820c2),(455,p 0x1120e61a314824418820c2),(909,p 0x2239cc34629020c6)] [])
theorem t80189_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,0,6,8,5] [9] [] t80189 = true := by
  decide +kernel
def t80188 : CertTree := (.conflictDup 6 8 8 10)
theorem t80188_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,8,6,9,5] [] [] t80188 = true := by
  decide +kernel
def t80187 : CertTree := (.conflictDup 3 5 5 8)
theorem t80187_ok : checkTreeNode 11 72 10 [1,3,0,7,9,2,8,6,0,5] [] [] t80187 = true := by
  decide +kernel
def t80186 : CertTree := (.conflictDup 2 4 5 8)
theorem t80186_ok : checkTreeNode 11 72 10 [1,3,9,7,0,2,8,6,0,5] [] [] t80186 = true := by
  decide +kernel
def t80185 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t80185_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,8,6,0,5] [9] [] t80185 = true := by
  decide +kernel
def t80184 : CertTree := (.conflictDup 3 5 7 9)
theorem t80184_ok : checkTreeNode 11 72 10 [1,3,0,7,8,2,0,6,9,5] [] [] t80184 = true := by
  decide +kernel
def t80183 : CertTree := (.conflictDup 3 5 6 8)
theorem t80183_ok : checkTreeNode 11 72 10 [1,3,0,7,8,2,9,6,0,5] [] [] t80183 = true := by
  decide +kernel
def t80182 : CertTree := (.dual 10001 [(1667,p 0x2a525044839839ca),(833,p 0x54a4a041ce)] [])
theorem t80182_ok : checkTreeNode 11 72 10 [1,3,9,7,8,2,0,6,0,5] [] [] t80182 = true := by
  decide +kernel
def t80181 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t80181_ok : checkTreeNode 11 72 10 [1,3,0,7,8,2,0,6,0,5] [9] [] t80181 = true := by
  decide +kernel
def t80180 : CertTree := (.conflictDup 0 3 5 7)
theorem t80180_ok : checkTreeNode 11 72 10 [1,3,7,0,0,2,9,6,8,5] [] [] t80180 = true := by
  decide +kernel
def t80179 : CertTree := (.conflictDup 0 3 4 6)
theorem t80179_ok : checkTreeNode 11 72 10 [1,3,7,0,9,2,0,6,8,5] [] [] t80179 = true := by
  decide +kernel
def t80178 : CertTree := (.conflictDup 1 4 7 10)
theorem t80178_ok : checkTreeNode 11 72 10 [1,3,7,9,0,2,0,6,8,5] [] [] t80178 = true := by
  decide +kernel
def t80177 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t80177_ok : checkTreeNode 11 72 10 [1,3,7,0,0,2,0,6,8,5] [9] [] t80177 = true := by
  decide +kernel
def t46567 : CertTree := (.branch false t80233 [(2,t80234),(3,t80235),(4,t80236)])
theorem t46567_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,8,7,6,5] [] [] t46567 = true := by
  dsimp only [t46567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80233_ok,t80234_ok,t80235_ok,t80236_ok]
  decide +kernel
def t46566 : CertTree := (.branch false t80229 [(2,t80230),(3,t80231),(6,t80232)])
theorem t46566_ok : checkTreeNode 11 72 9 [1,3,0,0,8,2,0,7,6,5] [] [] t46566 = true := by
  dsimp only [t46566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80229_ok,t80230_ok,t80231_ok,t80232_ok]
  decide +kernel
def t46565 : CertTree := (.branch false t80225 [(2,t80226),(4,t80227),(6,t80228)])
theorem t46565_ok : checkTreeNode 11 72 9 [1,3,0,8,0,2,0,7,6,5] [] [] t46565 = true := by
  dsimp only [t46565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80225_ok,t80226_ok,t80227_ok,t80228_ok]
  decide +kernel
def t46564 : CertTree := (.conflictDup 1 3 8 10)
theorem t46564_ok : checkTreeNode 11 72 9 [1,3,8,0,0,2,0,7,6,5] [] [] t46564 = true := by
  decide +kernel
def t46563 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t46563_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,0,7,6,5] [8] [] t46563 = true := by
  decide +kernel
def t46562 : CertTree := (.advance 5 7 t80224)
theorem t46562_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,7,8,6,5] [] [] t46562 = true := by
  dsimp only [t46562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80224_ok]
  decide +kernel
def t46561 : CertTree := (.advance 5 7 t80223)
theorem t46561_ok : checkTreeNode 11 72 9 [1,3,0,0,8,2,7,0,6,5] [] [] t46561 = true := by
  dsimp only [t46561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80223_ok]
  decide +kernel
def t46560 : CertTree := (.advance 5 7 t80222)
theorem t46560_ok : checkTreeNode 11 72 9 [1,3,0,8,0,2,7,0,6,5] [] [] t46560 = true := by
  dsimp only [t46560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80222_ok]
  decide +kernel
def t46559 : CertTree := (.conflictDup 1 3 8 10)
theorem t46559_ok : checkTreeNode 11 72 9 [1,3,8,0,0,2,7,0,6,5] [] [] t46559 = true := by
  decide +kernel
def t46558 : CertTree := (.dual 10002 [(667,p 0x54a41c4a0c3cd24418820c2),(2000,p 0x42103491c318818c2),(2666,p 0x2108162108)] [])
theorem t46558_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,7,0,6,5] [8] [] t46558 = true := by
  decide +kernel
def t46557 : CertTree := (.advance 4 6 t80221)
theorem t46557_ok : checkTreeNode 11 72 9 [1,3,0,0,7,2,0,8,6,5] [] [] t46557 = true := by
  dsimp only [t46557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80221_ok]
  decide +kernel
def t46556 : CertTree := (.advance 4 6 t80220)
theorem t46556_ok : checkTreeNode 11 72 9 [1,3,0,0,7,2,8,0,6,5] [] [] t46556 = true := by
  dsimp only [t46556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80220_ok]
  decide +kernel
def t46555 : CertTree := (.advance 4 6 t80219)
theorem t46555_ok : checkTreeNode 11 72 9 [1,3,0,8,7,2,0,0,6,5] [] [] t46555 = true := by
  dsimp only [t46555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80219_ok]
  decide +kernel
def t46554 : CertTree := (.conflictDup 1 3 8 10)
theorem t46554_ok : checkTreeNode 11 72 9 [1,3,8,0,7,2,0,0,6,5] [] [] t46554 = true := by
  decide +kernel
def t46553 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t46553_ok : checkTreeNode 11 72 9 [1,3,0,0,7,2,0,0,6,5] [8] [] t46553 = true := by
  decide +kernel
def t46552 : CertTree := (.branch false t80215 [(2,t80216),(4,t80217),(6,t80218)])
theorem t46552_ok : checkTreeNode 11 72 9 [1,3,0,7,0,2,0,8,6,5] [] [] t46552 = true := by
  dsimp only [t46552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80215_ok,t80216_ok,t80217_ok,t80218_ok]
  decide +kernel
def t46551 : CertTree := (.branch false t80211 [(2,t80212),(4,t80213),(7,t80214)])
theorem t46551_ok : checkTreeNode 11 72 9 [1,3,0,7,0,2,8,0,6,5] [] [] t46551 = true := by
  dsimp only [t46551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80211_ok,t80212_ok,t80213_ok,t80214_ok]
  decide +kernel
def t46550 : CertTree := (.branch false t80207 [(2,t80208),(6,t80209),(7,t80210)])
theorem t46550_ok : checkTreeNode 11 72 9 [1,3,0,7,8,2,0,0,6,5] [] [] t46550 = true := by
  dsimp only [t46550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80207_ok,t80208_ok,t80209_ok,t80210_ok]
  decide +kernel
def t46549 : CertTree := (.conflictDup 1 3 8 10)
theorem t46549_ok : checkTreeNode 11 72 9 [1,3,8,7,0,2,0,0,6,5] [] [] t46549 = true := by
  decide +kernel
def t46548 : CertTree := (.dual 10002 [(833,p 0x55320e61e314824418820c2),(834,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] [])
theorem t46548_ok : checkTreeNode 11 72 9 [1,3,0,7,0,2,0,0,6,5] [8] [] t46548 = true := by
  decide +kernel
def t46547 : CertTree := (.dual 6 [(1,p 0x44d24418820c2)] [])
theorem t46547_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,8,6,7,5] [] [] t46547 = true := by
  decide +kernel
def t46546 : CertTree := (.branch false t80203 [(2,t80204),(3,t80205),(6,t80206)])
theorem t46546_ok : checkTreeNode 11 72 9 [1,3,0,0,8,2,0,6,7,5] [] [] t46546 = true := by
  dsimp only [t46546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80203_ok,t80204_ok,t80205_ok,t80206_ok]
  decide +kernel
def t46545 : CertTree := (.branch false t80199 [(2,t80200),(4,t80201),(6,t80202)])
theorem t46545_ok : checkTreeNode 11 72 9 [1,3,0,8,0,2,0,6,7,5] [] [] t46545 = true := by
  dsimp only [t46545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80199_ok,t80200_ok,t80201_ok,t80202_ok]
  decide +kernel
def t46544 : CertTree := (.conflictDup 0 3 8 10)
theorem t46544_ok : checkTreeNode 11 72 9 [1,3,8,0,0,2,0,6,7,5] [] [] t46544 = true := by
  decide +kernel
def t46543 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t46543_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,0,6,7,5] [8] [] t46543 = true := by
  decide +kernel
def t46542 : CertTree := (.conflictDup 6 8 8 10)
theorem t46542_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,7,6,8,5] [] [] t46542 = true := by
  decide +kernel
def t46541 : CertTree := (.advance 5 7 t80198)
theorem t46541_ok : checkTreeNode 11 72 9 [1,3,0,0,8,2,7,6,0,5] [] [] t46541 = true := by
  dsimp only [t46541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80198_ok]
  decide +kernel
def t46540 : CertTree := (.advance 5 7 t80197)
theorem t46540_ok : checkTreeNode 11 72 9 [1,3,0,8,0,2,7,6,0,5] [] [] t46540 = true := by
  dsimp only [t46540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80197_ok]
  decide +kernel
def t46539 : CertTree := (.dual 1 [(1,p 0x2529162108)] [])
theorem t46539_ok : checkTreeNode 11 72 9 [1,3,8,0,0,2,7,6,0,5] [] [] t46539 = true := by
  decide +kernel
def t46538 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t46538_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,7,6,0,5] [8] [] t46538 = true := by
  decide +kernel
def t46537 : CertTree := (.advance 4 6 t80196)
theorem t46537_ok : checkTreeNode 11 72 9 [1,3,0,0,7,2,0,6,8,5] [] [] t46537 = true := by
  dsimp only [t46537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80196_ok]
  decide +kernel
def t46536 : CertTree := (.advance 4 6 t80195)
theorem t46536_ok : checkTreeNode 11 72 9 [1,3,0,0,7,2,8,6,0,5] [] [] t46536 = true := by
  dsimp only [t46536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80195_ok]
  decide +kernel
def t46535 : CertTree := (.advance 4 6 t80194)
theorem t46535_ok : checkTreeNode 11 72 9 [1,3,0,8,7,2,0,6,0,5] [] [] t46535 = true := by
  dsimp only [t46535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80194_ok]
  decide +kernel
def t46534 : CertTree := (.advance 4 6 t80193)
theorem t46534_ok : checkTreeNode 11 72 9 [1,3,8,0,7,2,0,6,0,5] [] [] t46534 = true := by
  dsimp only [t46534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80193_ok]
  decide +kernel
def t46533 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t46533_ok : checkTreeNode 11 72 9 [1,3,0,0,7,2,0,6,0,5] [8] [] t46533 = true := by
  decide +kernel
def t46532 : CertTree := (.branch false t80189 [(2,t80190),(4,t80191),(6,t80192)])
theorem t46532_ok : checkTreeNode 11 72 9 [1,3,0,7,0,2,0,6,8,5] [] [] t46532 = true := by
  dsimp only [t46532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80189_ok,t80190_ok,t80191_ok,t80192_ok]
  decide +kernel
def t46531 : CertTree := (.branch false t80185 [(2,t80186),(4,t80187),(8,t80188)])
theorem t46531_ok : checkTreeNode 11 72 9 [1,3,0,7,0,2,8,6,0,5] [] [] t46531 = true := by
  dsimp only [t46531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80185_ok,t80186_ok,t80187_ok,t80188_ok]
  decide +kernel
def t46530 : CertTree := (.branch false t80181 [(2,t80182),(6,t80183),(8,t80184)])
theorem t46530_ok : checkTreeNode 11 72 9 [1,3,0,7,8,2,0,6,0,5] [] [] t46530 = true := by
  dsimp only [t46530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80181_ok,t80182_ok,t80183_ok,t80184_ok]
  decide +kernel
def t46529 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t46529_ok : checkTreeNode 11 72 9 [1,3,8,7,0,2,0,6,0,5] [] [] t46529 = true := by
  decide +kernel
def t46528 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t46528_ok : checkTreeNode 11 72 9 [1,3,0,7,0,2,0,6,0,5] [8] [] t46528 = true := by
  decide +kernel
def t46527 : CertTree := (.branch false t80177 [(3,t80178),(4,t80179),(6,t80180)])
theorem t46527_ok : checkTreeNode 11 72 9 [1,3,7,0,0,2,0,6,8,5] [] [] t46527 = true := by
  dsimp only [t46527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80177_ok,t80178_ok,t80179_ok,t80180_ok]
  decide +kernel
def t46526 : CertTree := (.conflictDup 1 3 5 7)
theorem t46526_ok : checkTreeNode 11 72 9 [1,3,7,0,0,2,8,6,0,5] [] [] t46526 = true := by
  decide +kernel
def t46525 : CertTree := (.conflictDup 1 3 4 6)
theorem t46525_ok : checkTreeNode 11 72 9 [1,3,7,0,8,2,0,6,0,5] [] [] t46525 = true := by
  decide +kernel
def t46524 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t46524_ok : checkTreeNode 11 72 9 [1,3,7,8,0,2,0,6,0,5] [] [] t46524 = true := by
  decide +kernel
def t46523 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t46523_ok : checkTreeNode 11 72 9 [1,3,7,0,0,2,0,6,0,5] [8] [] t46523 = true := by
  decide +kernel
def t23141 : CertTree := (.branch false t46563 [(2,t46564),(3,t46565),(4,t46566),(6,t46567)])
theorem t23141_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,0,7,6,5] [] [] t23141 = true := by
  dsimp only [t23141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46563_ok,t46564_ok,t46565_ok,t46566_ok,t46567_ok]
  decide +kernel
def t23140 : CertTree := (.branch false t46558 [(2,t46559),(3,t46560),(4,t46561),(7,t46562)])
theorem t23140_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,7,0,6,5] [] [] t23140 = true := by
  dsimp only [t23140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46558_ok,t46559_ok,t46560_ok,t46561_ok,t46562_ok]
  decide +kernel
def t23139 : CertTree := (.branch false t46553 [(2,t46554),(3,t46555),(6,t46556),(7,t46557)])
theorem t23139_ok : checkTreeNode 11 72 8 [1,3,0,0,7,2,0,0,6,5] [] [] t23139 = true := by
  dsimp only [t23139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46553_ok,t46554_ok,t46555_ok,t46556_ok,t46557_ok]
  decide +kernel
def t23138 : CertTree := (.branch false t46548 [(2,t46549),(4,t46550),(6,t46551),(7,t46552)])
theorem t23138_ok : checkTreeNode 11 72 8 [1,3,0,7,0,2,0,0,6,5] [] [] t23138 = true := by
  dsimp only [t23138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46548_ok,t46549_ok,t46550_ok,t46551_ok,t46552_ok]
  decide +kernel
def t23137 : CertTree := (.conflictDup 0 3 8 10)
theorem t23137_ok : checkTreeNode 11 72 8 [1,3,7,0,0,2,0,0,6,5] [] [] t23137 = true := by
  decide +kernel
def t23136 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t23136_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,0,0,6,5] [7] [] t23136 = true := by
  decide +kernel
def t23135 : CertTree := (.branch false t46543 [(2,t46544),(3,t46545),(4,t46546),(6,t46547)])
theorem t23135_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,0,6,7,5] [] [] t23135 = true := by
  dsimp only [t23135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46543_ok,t46544_ok,t46545_ok,t46546_ok,t46547_ok]
  decide +kernel
def t23134 : CertTree := (.branch false t46538 [(2,t46539),(3,t46540),(4,t46541),(8,t46542)])
theorem t23134_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,7,6,0,5] [] [] t23134 = true := by
  dsimp only [t23134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46538_ok,t46539_ok,t46540_ok,t46541_ok,t46542_ok]
  decide +kernel
def t23133 : CertTree := (.branch false t46533 [(2,t46534),(3,t46535),(6,t46536),(8,t46537)])
theorem t23133_ok : checkTreeNode 11 72 8 [1,3,0,0,7,2,0,6,0,5] [] [] t23133 = true := by
  dsimp only [t23133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46533_ok,t46534_ok,t46535_ok,t46536_ok,t46537_ok]
  decide +kernel
def t23132 : CertTree := (.branch false t46528 [(2,t46529),(4,t46530),(6,t46531),(8,t46532)])
theorem t23132_ok : checkTreeNode 11 72 8 [1,3,0,7,0,2,0,6,0,5] [] [] t23132 = true := by
  dsimp only [t23132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46528_ok,t46529_ok,t46530_ok,t46531_ok,t46532_ok]
  decide +kernel
def t23131 : CertTree := (.branch false t46523 [(3,t46524),(4,t46525),(6,t46526),(8,t46527)])
theorem t23131_ok : checkTreeNode 11 72 8 [1,3,7,0,0,2,0,6,0,5] [] [] t23131 = true := by
  dsimp only [t23131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46523_ok,t46524_ok,t46525_ok,t46526_ok,t46527_ok]
  decide +kernel
def t23130 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t23130_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,0,6,0,5] [7] [] t23130 = true := by
  decide +kernel
def t9129 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc20e51e6962882),(2,p 0x2aaaa41cc1ce51a5922082),(2,p 0x1554f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t9129_ok : checkTreeNode 11 72 7 [1,0,0,0,3,2,0,0,0,4] [6] [] t9129 = true := by
  decide +kernel
def t8939 : CertTree := (.branch false t23136 [(2,t23137),(3,t23138),(4,t23139),(6,t23140),(7,t23141)])
theorem t8939_ok : checkTreeNode 11 72 7 [1,3,0,0,0,2,0,0,6,5] [] [] t8939 = true := by
  dsimp only [t8939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23136_ok,t23137_ok,t23138_ok,t23139_ok,t23140_ok,t23141_ok]
  decide +kernel
def t8938 : CertTree := (.branch false t23130 [(2,t23131),(3,t23132),(4,t23133),(6,t23134),(8,t23135)])
theorem t8938_ok : checkTreeNode 11 72 7 [1,3,0,0,0,2,0,6,0,5] [] [] t8938 = true := by
  dsimp only [t8938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23130_ok,t23131_ok,t23132_ok,t23133_ok,t23134_ok,t23135_ok]
  decide +kernel
end Pure11L72
