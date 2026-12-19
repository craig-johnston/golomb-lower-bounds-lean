import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t223904 : CertTree := (.conflictDup 3 5 7 10)
theorem t223904_ok : checkTreeNode 11 72 15 [2,1,7,14,9,4,11,5,12,6] [] [] t223904 = true := by
  decide +kernel
def t223903 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t223903_ok : checkTreeNode 11 72 15 [2,1,7,0,9,4,11,5,12,6] [14] [] t223903 = true := by
  decide +kernel
def t215403 : CertTree := (.branch false t223903 [(3,t223904)])
theorem t215403_ok : checkTreeNode 11 72 14 [2,1,7,0,9,4,11,5,12,6] [] [] t215403 = true := by
  dsimp only [t215403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223903_ok,t223904_ok]
  decide +kernel
def t197994 : CertTree := (.conflictDup 6 8 8 10)
theorem t197994_ok : checkTreeNode 11 72 13 [2,1,7,0,9,4,12,5,11,6] [] [] t197994 = true := by
  decide +kernel
def t197993 : CertTree := (.conflictDup 0 4 7 10)
theorem t197993_ok : checkTreeNode 11 72 13 [2,1,7,12,9,4,0,5,11,6] [] [] t197993 = true := by
  decide +kernel
def t197992 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t197992_ok : checkTreeNode 11 72 13 [2,1,7,0,9,4,0,5,11,6] [12] [] t197992 = true := by
  decide +kernel
def t197991 : CertTree := (.advance 4 6 t215403)
theorem t197991_ok : checkTreeNode 11 72 13 [2,1,7,0,9,4,11,5,12,6] [] [] t197991 = true := by
  dsimp only [t197991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215403_ok]
  decide +kernel
def t197990 : CertTree := (.conflictDup 1 4 5 8)
theorem t197990_ok : checkTreeNode 11 72 13 [2,1,7,12,9,4,11,5,0,6] [] [] t197990 = true := by
  decide +kernel
def t197989 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t197989_ok : checkTreeNode 11 72 13 [2,1,7,0,9,4,11,5,0,6] [12] [] t197989 = true := by
  decide +kernel
def t197988 : CertTree := (.conflictDup 2 4 8 10)
theorem t197988_ok : checkTreeNode 11 72 13 [2,1,7,11,9,4,0,5,12,6] [] [] t197988 = true := by
  decide +kernel
def t197987 : CertTree := (.conflictDup 0 4 5 8)
theorem t197987_ok : checkTreeNode 11 72 13 [2,1,7,11,9,4,12,5,0,6] [] [] t197987 = true := by
  decide +kernel
def t197986 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t197986_ok : checkTreeNode 11 72 13 [2,1,7,11,9,4,0,5,0,6] [12] [] t197986 = true := by
  decide +kernel
def t170067 : CertTree := (.conflictDup 5 7 8 10)
theorem t170067_ok : checkTreeNode 11 72 12 [2,1,7,0,0,4,11,5,9,6] [] [] t170067 = true := by
  decide +kernel
def t170066 : CertTree := (.conflictDup 4 6 8 10)
theorem t170066_ok : checkTreeNode 11 72 12 [2,1,7,0,11,4,0,5,9,6] [] [] t170066 = true := by
  decide +kernel
def t170065 : CertTree := (.dual 4 [(1,p 0x1120e61a2948)] [])
theorem t170065_ok : checkTreeNode 11 72 12 [2,1,7,11,0,4,0,5,9,6] [] [] t170065 = true := by
  decide +kernel
def t170064 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t170064_ok : checkTreeNode 11 72 12 [2,1,7,0,0,4,0,5,9,6] [11] [] t170064 = true := by
  decide +kernel
def t170063 : CertTree := (.branch false t197992 [(3,t197993),(6,t197994)])
theorem t170063_ok : checkTreeNode 11 72 12 [2,1,7,0,9,4,0,5,11,6] [] [] t170063 = true := by
  dsimp only [t170063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197992_ok,t197993_ok,t197994_ok]
  decide +kernel
def t170062 : CertTree := (.branch false t197989 [(3,t197990),(8,t197991)])
theorem t170062_ok : checkTreeNode 11 72 12 [2,1,7,0,9,4,11,5,0,6] [] [] t170062 = true := by
  dsimp only [t170062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197989_ok,t197990_ok,t197991_ok]
  decide +kernel
def t170061 : CertTree := (.branch false t197986 [(6,t197987),(8,t197988)])
theorem t170061_ok : checkTreeNode 11 72 12 [2,1,7,11,9,4,0,5,0,6] [] [] t170061 = true := by
  dsimp only [t170061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197986_ok,t197987_ok,t197988_ok]
  decide +kernel
def t170060 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t170060_ok : checkTreeNode 11 72 12 [2,1,7,0,9,4,0,5,0,6] [11] [] t170060 = true := by
  decide +kernel
def t133661 : CertTree := (.conflictDup 5 7 8 10)
theorem t133661_ok : checkTreeNode 11 72 11 [2,1,0,9,7,4,10,5,8,6] [] [] t133661 = true := by
  decide +kernel
def t133660 : CertTree := (.conflictDup 2 4 7 10)
theorem t133660_ok : checkTreeNode 11 72 11 [2,1,10,9,7,4,0,5,8,6] [] [] t133660 = true := by
  decide +kernel
def t133659 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133659_ok : checkTreeNode 11 72 11 [2,1,0,9,7,4,0,5,8,6] [10] [] t133659 = true := by
  decide +kernel
def t133658 : CertTree := (.conflictDup 3 5 8 10)
theorem t133658_ok : checkTreeNode 11 72 11 [2,1,0,9,7,4,8,5,10,6] [] [] t133658 = true := by
  decide +kernel
def t133657 : CertTree := (.conflictDup 0 3 6 8)
theorem t133657_ok : checkTreeNode 11 72 11 [2,1,10,9,7,4,8,5,0,6] [] [] t133657 = true := by
  decide +kernel
def t133656 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133656_ok : checkTreeNode 11 72 11 [2,1,0,9,7,4,8,5,0,6] [10] [] t133656 = true := by
  decide +kernel
def t133655 : CertTree := (.conflictDup 3 5 7 9)
theorem t133655_ok : checkTreeNode 11 72 11 [2,1,0,8,7,4,9,5,10,6] [] [] t133655 = true := by
  decide +kernel
def t133654 : CertTree := (.conflictDup 2 4 5 8)
theorem t133654_ok : checkTreeNode 11 72 11 [2,1,10,8,7,4,9,5,0,6] [] [] t133654 = true := by
  decide +kernel
def t133653 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133653_ok : checkTreeNode 11 72 11 [2,1,0,8,7,4,9,5,0,6] [10] [] t133653 = true := by
  decide +kernel
def t133652 : CertTree := (.conflictDup 4 6 7 9)
theorem t133652_ok : checkTreeNode 11 72 11 [2,1,0,7,10,4,8,5,9,6] [] [] t133652 = true := by
  decide +kernel
def t133651 : CertTree := (.conflictDup 0 4 7 10)
theorem t133651_ok : checkTreeNode 11 72 11 [2,1,10,7,0,4,8,5,9,6] [] [] t133651 = true := by
  decide +kernel
def t133650 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133650_ok : checkTreeNode 11 72 11 [2,1,0,7,0,4,8,5,9,6] [10] [] t133650 = true := by
  decide +kernel
def t133649 : CertTree := (.conflictDup 4 7 7 10)
theorem t133649_ok : checkTreeNode 11 72 11 [2,1,0,7,8,4,9,5,10,6] [] [] t133649 = true := by
  decide +kernel
def t133648 : CertTree := (.conflictDup 1 4 5 8)
theorem t133648_ok : checkTreeNode 11 72 11 [2,1,10,7,8,4,9,5,0,6] [] [] t133648 = true := by
  decide +kernel
def t133647 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133647_ok : checkTreeNode 11 72 11 [2,1,0,7,8,4,9,5,0,6] [10] [] t133647 = true := by
  decide +kernel
def t133646 : CertTree := (.branch false t170064 [(3,t170065),(4,t170066),(6,t170067)])
theorem t133646_ok : checkTreeNode 11 72 11 [2,1,7,0,0,4,0,5,9,6] [] [] t133646 = true := by
  dsimp only [t133646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170064_ok,t170065_ok,t170066_ok,t170067_ok]
  decide +kernel
def t133645 : CertTree := (.branch false t170060 [(3,t170061),(6,t170062),(8,t170063)])
theorem t133645_ok : checkTreeNode 11 72 11 [2,1,7,0,9,4,0,5,0,6] [] [] t133645 = true := by
  dsimp only [t133645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170060_ok,t170061_ok,t170062_ok,t170063_ok]
  decide +kernel
def t133644 : CertTree := (.conflictDup 3 6 6 9)
theorem t133644_ok : checkTreeNode 11 72 11 [2,1,0,9,8,4,10,5,6,7] [] [] t133644 = true := by
  decide +kernel
def t133643 : CertTree := (.conflictDup 0 3 8 10)
theorem t133643_ok : checkTreeNode 11 72 11 [2,1,10,9,8,4,0,5,6,7] [] [] t133643 = true := by
  decide +kernel
def t133642 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133642_ok : checkTreeNode 11 72 11 [2,1,0,9,8,4,0,5,6,7] [10] [] t133642 = true := by
  decide +kernel
def t133641 : CertTree := (.conflictDup 5 7 8 10)
theorem t133641_ok : checkTreeNode 11 72 11 [2,1,0,7,9,4,10,5,6,8] [] [] t133641 = true := by
  decide +kernel
def t133640 : CertTree := (.conflictDup 1 3 7 9)
theorem t133640_ok : checkTreeNode 11 72 11 [2,1,10,7,9,4,0,5,6,8] [] [] t133640 = true := by
  decide +kernel
def t133639 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133639_ok : checkTreeNode 11 72 11 [2,1,0,7,9,4,0,5,6,8] [10] [] t133639 = true := by
  decide +kernel
def t94138 : CertTree := (.conflictDup 5 7 8 10)
theorem t94138_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,9,5,7,6] [] [] t94138 = true := by
  decide +kernel
def t94137 : CertTree := (.conflictDup 4 6 8 10)
theorem t94137_ok : checkTreeNode 11 72 10 [2,1,0,8,9,4,0,5,7,6] [] [] t94137 = true := by
  decide +kernel
def t94136 : CertTree := (.conflictDup 1 4 7 10)
theorem t94136_ok : checkTreeNode 11 72 10 [2,1,9,8,0,4,0,5,7,6] [] [] t94136 = true := by
  decide +kernel
def t94135 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94135_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,0,5,7,6] [9] [] t94135 = true := by
  decide +kernel
def t94134 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t94134_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,7,5,9,6] [] [] t94134 = true := by
  decide +kernel
def t94133 : CertTree := (.dual 10004 [(455,p 0xa94940a49c524c34518828c2),(909,p 0xa94940a49c4a4c24418820c2)] [])
theorem t94133_ok : checkTreeNode 11 72 10 [2,1,0,8,9,4,7,5,0,6] [] [] t94133 = true := by
  decide +kernel
def t94132 : CertTree := (.conflictDup 0 3 6 8)
theorem t94132_ok : checkTreeNode 11 72 10 [2,1,9,8,0,4,7,5,0,6] [] [] t94132 = true := by
  decide +kernel
def t94131 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94131_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,7,5,0,6] [9] [] t94131 = true := by
  decide +kernel
def t94130 : CertTree := (.conflictDup 6 8 8 10)
theorem t94130_ok : checkTreeNode 11 72 10 [2,1,0,0,7,4,9,5,8,6] [] [] t94130 = true := by
  decide +kernel
def t94129 : CertTree := (.branch false t133659 [(2,t133660),(6,t133661)])
theorem t94129_ok : checkTreeNode 11 72 10 [2,1,0,9,7,4,0,5,8,6] [] [] t94129 = true := by
  dsimp only [t94129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133659_ok,t133660_ok,t133661_ok]
  decide +kernel
def t94128 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t94128_ok : checkTreeNode 11 72 10 [2,1,9,0,7,4,0,5,8,6] [] [] t94128 = true := by
  decide +kernel
def t94127 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t94127_ok : checkTreeNode 11 72 10 [2,1,0,0,7,4,0,5,8,6] [9] [] t94127 = true := by
  decide +kernel
def t94126 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t94126_ok : checkTreeNode 11 72 10 [2,1,0,0,7,4,8,5,9,6] [] [] t94126 = true := by
  decide +kernel
def t94125 : CertTree := (.branch false t133656 [(2,t133657),(8,t133658)])
theorem t94125_ok : checkTreeNode 11 72 10 [2,1,0,9,7,4,8,5,0,6] [] [] t94125 = true := by
  dsimp only [t94125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133656_ok,t133657_ok,t133658_ok]
  decide +kernel
def t94124 : CertTree := (.conflictDup 0 3 5 7)
theorem t94124_ok : checkTreeNode 11 72 10 [2,1,9,0,7,4,8,5,0,6] [] [] t94124 = true := by
  decide +kernel
def t94123 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t94123_ok : checkTreeNode 11 72 10 [2,1,0,0,7,4,8,5,0,6] [9] [] t94123 = true := by
  decide +kernel
def t94122 : CertTree := (.conflictDup 3 5 8 10)
theorem t94122_ok : checkTreeNode 11 72 10 [2,1,0,8,7,4,0,5,9,6] [] [] t94122 = true := by
  decide +kernel
def t94121 : CertTree := (.branch false t133653 [(2,t133654),(8,t133655)])
theorem t94121_ok : checkTreeNode 11 72 10 [2,1,0,8,7,4,9,5,0,6] [] [] t94121 = true := by
  dsimp only [t94121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133653_ok,t133654_ok,t133655_ok]
  decide +kernel
def t94120 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t94120_ok : checkTreeNode 11 72 10 [2,1,9,8,7,4,0,5,0,6] [] [] t94120 = true := by
  decide +kernel
def t94119 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t94119_ok : checkTreeNode 11 72 10 [2,1,0,8,7,4,0,5,0,6] [9] [] t94119 = true := by
  decide +kernel
def t94118 : CertTree := (.conflictDup 6 8 8 10)
theorem t94118_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,9,5,8,6] [] [] t94118 = true := by
  decide +kernel
def t94117 : CertTree := (.conflictDup 4 6 7 9)
theorem t94117_ok : checkTreeNode 11 72 10 [2,1,0,7,9,4,0,5,8,6] [] [] t94117 = true := by
  decide +kernel
def t94116 : CertTree := (.conflictDup 0 4 7 10)
theorem t94116_ok : checkTreeNode 11 72 10 [2,1,9,7,0,4,0,5,8,6] [] [] t94116 = true := by
  decide +kernel
def t94115 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94115_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,0,5,8,6] [9] [] t94115 = true := by
  decide +kernel
def t94114 : CertTree := (.branch false t133650 [(2,t133651),(4,t133652)])
theorem t94114_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,8,5,9,6] [] [] t94114 = true := by
  dsimp only [t94114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133650_ok,t133651_ok,t133652_ok]
  decide +kernel
def t94113 : CertTree := (.conflictDup 4 6 6 8)
theorem t94113_ok : checkTreeNode 11 72 10 [2,1,0,7,9,4,8,5,0,6] [] [] t94113 = true := by
  decide +kernel
def t94112 : CertTree := (.conflictDup 1 4 5 8)
theorem t94112_ok : checkTreeNode 11 72 10 [2,1,9,7,0,4,8,5,0,6] [] [] t94112 = true := by
  decide +kernel
def t94111 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94111_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,8,5,0,6] [9] [] t94111 = true := by
  decide +kernel
def t94110 : CertTree := (.conflictDup 3 5 8 10)
theorem t94110_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,0,5,9,6] [] [] t94110 = true := by
  decide +kernel
def t94109 : CertTree := (.branch false t133647 [(2,t133648),(8,t133649)])
theorem t94109_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,9,5,0,6] [] [] t94109 = true := by
  dsimp only [t94109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133647_ok,t133648_ok,t133649_ok]
  decide +kernel
def t94108 : CertTree := (.conflictDup 0 3 4 6)
theorem t94108_ok : checkTreeNode 11 72 10 [2,1,9,7,8,4,0,5,0,6] [] [] t94108 = true := by
  decide +kernel
def t94107 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t94107_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,0,5,0,6] [9] [] t94107 = true := by
  decide +kernel
def t94106 : CertTree := (.advance 0 3 t133646)
theorem t94106_ok : checkTreeNode 11 72 10 [2,1,7,0,0,4,0,5,9,6] [] [] t94106 = true := by
  dsimp only [t94106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133646_ok]
  decide +kernel
def t94105 : CertTree := (.dual 4 [(1,p 0xa92940d24420c2104),(1,p 0x25291a2108)] [])
theorem t94105_ok : checkTreeNode 11 72 10 [2,1,7,0,0,4,9,5,0,6] [] [] t94105 = true := by
  decide +kernel
def t94104 : CertTree := (.advance 0 3 t133645)
theorem t94104_ok : checkTreeNode 11 72 10 [2,1,7,0,9,4,0,5,0,6] [] [] t94104 = true := by
  dsimp only [t94104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133645_ok]
  decide +kernel
def t94103 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t94103_ok : checkTreeNode 11 72 10 [2,1,7,9,0,4,0,5,0,6] [] [] t94103 = true := by
  decide +kernel
def t94102 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t94102_ok : checkTreeNode 11 72 10 [2,1,7,0,0,4,0,5,0,6] [9] [] t94102 = true := by
  decide +kernel
def t94101 : CertTree := (.conflictDup 5 7 8 10)
theorem t94101_ok : checkTreeNode 11 72 10 [2,1,0,0,8,4,9,5,6,7] [] [] t94101 = true := by
  decide +kernel
def t94100 : CertTree := (.branch false t133642 [(2,t133643),(6,t133644)])
theorem t94100_ok : checkTreeNode 11 72 10 [2,1,0,9,8,4,0,5,6,7] [] [] t94100 = true := by
  dsimp only [t94100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133642_ok,t133643_ok,t133644_ok]
  decide +kernel
def t94099 : CertTree := (.conflictDup 0 3 4 6)
theorem t94099_ok : checkTreeNode 11 72 10 [2,1,9,0,8,4,0,5,6,7] [] [] t94099 = true := by
  decide +kernel
def t94098 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t94098_ok : checkTreeNode 11 72 10 [2,1,0,0,8,4,0,5,6,7] [9] [] t94098 = true := by
  decide +kernel
def t94097 : CertTree := (.conflictDup 5 7 8 10)
theorem t94097_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,9,5,6,7] [] [] t94097 = true := by
  decide +kernel
def t94096 : CertTree := (.conflictDup 4 6 8 10)
theorem t94096_ok : checkTreeNode 11 72 10 [2,1,0,8,9,4,0,5,6,7] [] [] t94096 = true := by
  decide +kernel
def t94095 : CertTree := (.conflictDup 1 4 7 10)
theorem t94095_ok : checkTreeNode 11 72 10 [2,1,9,8,0,4,0,5,6,7] [] [] t94095 = true := by
  decide +kernel
def t94094 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94094_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,0,5,6,7] [9] [] t94094 = true := by
  decide +kernel
def t94093 : CertTree := (.conflictDup 6 8 8 10)
theorem t94093_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,9,5,6,8] [] [] t94093 = true := by
  decide +kernel
def t94092 : CertTree := (.branch false t133639 [(2,t133640),(6,t133641)])
theorem t94092_ok : checkTreeNode 11 72 10 [2,1,0,7,9,4,0,5,6,8] [] [] t94092 = true := by
  dsimp only [t94092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133639_ok,t133640_ok,t133641_ok]
  decide +kernel
def t94091 : CertTree := (.conflictDup 0 4 7 10)
theorem t94091_ok : checkTreeNode 11 72 10 [2,1,9,7,0,4,0,5,6,8] [] [] t94091 = true := by
  decide +kernel
def t94090 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94090_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,0,5,6,8] [9] [] t94090 = true := by
  decide +kernel
def t94089 : CertTree := (.conflictDup 3 5 8 10)
theorem t94089_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,0,5,6,9] [] [] t94089 = true := by
  decide +kernel
def t94088 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t94088_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,9,5,6,0] [] [] t94088 = true := by
  decide +kernel
def t94087 : CertTree := (.conflictDup 0 3 4 6)
theorem t94087_ok : checkTreeNode 11 72 10 [2,1,9,7,8,4,0,5,6,0] [] [] t94087 = true := by
  decide +kernel
def t94086 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t94086_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,0,5,6,0] [9] [] t94086 = true := by
  decide +kernel
def t94085 : CertTree := (.conflictDup 5 7 7 9)
theorem t94085_ok : checkTreeNode 11 72 10 [2,1,0,0,6,4,9,5,8,7] [] [] t94085 = true := by
  decide +kernel
def t94084 : CertTree := (.conflictDup 3 5 8 10)
theorem t94084_ok : checkTreeNode 11 72 10 [2,1,0,9,6,4,0,5,8,7] [] [] t94084 = true := by
  decide +kernel
def t94083 : CertTree := (.conflictDup 1 3 4 6)
theorem t94083_ok : checkTreeNode 11 72 10 [2,1,9,0,6,4,0,5,8,7] [] [] t94083 = true := by
  decide +kernel
def t94082 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t94082_ok : checkTreeNode 11 72 10 [2,1,0,0,6,4,0,5,8,7] [9] [] t94082 = true := by
  decide +kernel
def t94081 : CertTree := (.conflictDup 3 5 7 9)
theorem t94081_ok : checkTreeNode 11 72 10 [2,1,0,8,6,4,0,5,9,7] [] [] t94081 = true := by
  decide +kernel
def t94080 : CertTree := (.conflictDup 3 5 6 8)
theorem t94080_ok : checkTreeNode 11 72 10 [2,1,0,8,6,4,9,5,0,7] [] [] t94080 = true := by
  decide +kernel
def t94079 : CertTree := (.conflictDup 1 3 4 6)
theorem t94079_ok : checkTreeNode 11 72 10 [2,1,9,8,6,4,0,5,0,7] [] [] t94079 = true := by
  decide +kernel
def t94078 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t94078_ok : checkTreeNode 11 72 10 [2,1,0,8,6,4,0,5,0,7] [9] [] t94078 = true := by
  decide +kernel
def t94077 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t94077_ok : checkTreeNode 11 72 10 [2,1,0,0,6,4,9,5,7,8] [] [] t94077 = true := by
  decide +kernel
def t94076 : CertTree := (.conflictDup 3 5 8 10)
theorem t94076_ok : checkTreeNode 11 72 10 [2,1,0,9,6,4,0,5,7,8] [] [] t94076 = true := by
  decide +kernel
def t94075 : CertTree := (.conflictDup 0 3 7 9)
theorem t94075_ok : checkTreeNode 11 72 10 [2,1,9,0,6,4,0,5,7,8] [] [] t94075 = true := by
  decide +kernel
def t94074 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t94074_ok : checkTreeNode 11 72 10 [2,1,0,0,6,4,0,5,7,8] [9] [] t94074 = true := by
  decide +kernel
def t94073 : CertTree := (.conflictDup 5 7 7 9)
theorem t94073_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,9,5,8,7] [] [] t94073 = true := by
  decide +kernel
def t94072 : CertTree := (.conflictDup 3 5 8 10)
theorem t94072_ok : checkTreeNode 11 72 10 [2,1,0,6,9,4,0,5,8,7] [] [] t94072 = true := by
  decide +kernel
def t94071 : CertTree := (.conflictDup 2 4 8 10)
theorem t94071_ok : checkTreeNode 11 72 10 [2,1,9,6,0,4,0,5,8,7] [] [] t94071 = true := by
  decide +kernel
def t94070 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94070_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,0,5,8,7] [9] [] t94070 = true := by
  decide +kernel
def t94069 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t94069_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,8,5,9,7] [] [] t94069 = true := by
  decide +kernel
def t94068 : CertTree := (.conflictDup 4 6 6 8)
theorem t94068_ok : checkTreeNode 11 72 10 [2,1,0,6,9,4,8,5,0,7] [] [] t94068 = true := by
  decide +kernel
def t94067 : CertTree := (.conflictDup 0 3 5 7)
theorem t94067_ok : checkTreeNode 11 72 10 [2,1,9,6,0,4,8,5,0,7] [] [] t94067 = true := by
  decide +kernel
def t94066 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94066_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,8,5,0,7] [9] [] t94066 = true := by
  decide +kernel
def t94065 : CertTree := (.conflictDup 3 5 7 9)
theorem t94065_ok : checkTreeNode 11 72 10 [2,1,0,6,8,4,0,5,9,7] [] [] t94065 = true := by
  decide +kernel
def t94064 : CertTree := (.conflictDup 3 5 6 8)
theorem t94064_ok : checkTreeNode 11 72 10 [2,1,0,6,8,4,9,5,0,7] [] [] t94064 = true := by
  decide +kernel
def t94063 : CertTree := (.conflictDup 0 3 4 6)
theorem t94063_ok : checkTreeNode 11 72 10 [2,1,9,6,8,4,0,5,0,7] [] [] t94063 = true := by
  decide +kernel
def t94062 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t94062_ok : checkTreeNode 11 72 10 [2,1,0,6,8,4,0,5,0,7] [9] [] t94062 = true := by
  decide +kernel
def t94061 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t94061_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,9,5,7,8] [] [] t94061 = true := by
  decide +kernel
def t94060 : CertTree := (.conflictDup 3 5 8 10)
theorem t94060_ok : checkTreeNode 11 72 10 [2,1,0,6,9,4,0,5,7,8] [] [] t94060 = true := by
  decide +kernel
def t94059 : CertTree := (.conflictDup 2 4 8 10)
theorem t94059_ok : checkTreeNode 11 72 10 [2,1,9,6,0,4,0,5,7,8] [] [] t94059 = true := by
  decide +kernel
def t94058 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94058_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,0,5,7,8] [9] [] t94058 = true := by
  decide +kernel
def t57195 : CertTree := (.conflictDup 6 8 8 10)
theorem t57195_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,8,5,7,6] [] [] t57195 = true := by
  decide +kernel
def t57194 : CertTree := (.conflictDup 4 6 7 9)
theorem t57194_ok : checkTreeNode 11 72 9 [2,1,0,0,8,4,0,5,7,6] [] [] t57194 = true := by
  decide +kernel
def t57193 : CertTree := (.branch false t94135 [(2,t94136),(4,t94137),(6,t94138)])
theorem t57193_ok : checkTreeNode 11 72 9 [2,1,0,8,0,4,0,5,7,6] [] [] t57193 = true := by
  dsimp only [t57193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94135_ok,t94136_ok,t94137_ok,t94138_ok]
  decide +kernel
def t57192 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t57192_ok : checkTreeNode 11 72 9 [2,1,8,0,0,4,0,5,7,6] [] [] t57192 = true := by
  decide +kernel
def t57191 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t57191_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,0,5,7,6] [8] [] t57191 = true := by
  decide +kernel
def t57190 : CertTree := (.dual 9999 [(1333,p 0x44f24418820c2),(667,p 0x2c91c318818c2)] [])
theorem t57190_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,7,5,8,6] [] [] t57190 = true := by
  decide +kernel
def t57189 : CertTree := (.conflictDup 4 6 6 8)
theorem t57189_ok : checkTreeNode 11 72 9 [2,1,0,0,8,4,7,5,0,6] [] [] t57189 = true := by
  decide +kernel
def t57188 : CertTree := (.branch false t94131 [(2,t94132),(4,t94133),(8,t94134)])
theorem t57188_ok : checkTreeNode 11 72 9 [2,1,0,8,0,4,7,5,0,6] [] [] t57188 = true := by
  dsimp only [t57188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94131_ok,t94132_ok,t94133_ok,t94134_ok]
  decide +kernel
def t57187 : CertTree := (.conflictDup 0 3 5 7)
theorem t57187_ok : checkTreeNode 11 72 9 [2,1,8,0,0,4,7,5,0,6] [] [] t57187 = true := by
  decide +kernel
def t57186 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t57186_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,7,5,0,6] [8] [] t57186 = true := by
  decide +kernel
def t57185 : CertTree := (.branch false t94127 [(2,t94128),(3,t94129),(6,t94130)])
theorem t57185_ok : checkTreeNode 11 72 9 [2,1,0,0,7,4,0,5,8,6] [] [] t57185 = true := by
  dsimp only [t57185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94127_ok,t94128_ok,t94129_ok,t94130_ok]
  decide +kernel
def t57184 : CertTree := (.branch false t94123 [(2,t94124),(3,t94125),(8,t94126)])
theorem t57184_ok : checkTreeNode 11 72 9 [2,1,0,0,7,4,8,5,0,6] [] [] t57184 = true := by
  dsimp only [t57184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94123_ok,t94124_ok,t94125_ok,t94126_ok]
  decide +kernel
def t57183 : CertTree := (.branch false t94119 [(2,t94120),(6,t94121),(8,t94122)])
theorem t57183_ok : checkTreeNode 11 72 9 [2,1,0,8,7,4,0,5,0,6] [] [] t57183 = true := by
  dsimp only [t57183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94119_ok,t94120_ok,t94121_ok,t94122_ok]
  decide +kernel
def t57182 : CertTree := (.conflictDup 0 3 4 6)
theorem t57182_ok : checkTreeNode 11 72 9 [2,1,8,0,7,4,0,5,0,6] [] [] t57182 = true := by
  decide +kernel
def t57181 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t57181_ok : checkTreeNode 11 72 9 [2,1,0,0,7,4,0,5,0,6] [8] [] t57181 = true := by
  decide +kernel
def t57180 : CertTree := (.branch false t94115 [(2,t94116),(4,t94117),(6,t94118)])
theorem t57180_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,0,5,8,6] [] [] t57180 = true := by
  dsimp only [t57180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94115_ok,t94116_ok,t94117_ok,t94118_ok]
  decide +kernel
def t57179 : CertTree := (.branch false t94111 [(2,t94112),(4,t94113),(8,t94114)])
theorem t57179_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,8,5,0,6] [] [] t57179 = true := by
  dsimp only [t57179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94111_ok,t94112_ok,t94113_ok,t94114_ok]
  decide +kernel
def t57178 : CertTree := (.branch false t94107 [(2,t94108),(6,t94109),(8,t94110)])
theorem t57178_ok : checkTreeNode 11 72 9 [2,1,0,7,8,4,0,5,0,6] [] [] t57178 = true := by
  dsimp only [t57178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94107_ok,t94108_ok,t94109_ok,t94110_ok]
  decide +kernel
def t57177 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t57177_ok : checkTreeNode 11 72 9 [2,1,8,7,0,4,0,5,0,6] [] [] t57177 = true := by
  decide +kernel
def t57176 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t57176_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,0,5,0,6] [8] [] t57176 = true := by
  decide +kernel
def t57175 : CertTree := (.branch false t94102 [(3,t94103),(4,t94104),(6,t94105),(8,t94106)])
theorem t57175_ok : checkTreeNode 11 72 9 [2,1,7,0,0,4,0,5,0,6] [] [] t57175 = true := by
  dsimp only [t57175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94102_ok,t94103_ok,t94104_ok,t94105_ok,t94106_ok]
  decide +kernel
def t57174 : CertTree := (.conflictDup 6 8 8 10)
theorem t57174_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,8,5,6,7] [] [] t57174 = true := by
  decide +kernel
def t57173 : CertTree := (.branch false t94098 [(2,t94099),(3,t94100),(6,t94101)])
theorem t57173_ok : checkTreeNode 11 72 9 [2,1,0,0,8,4,0,5,6,7] [] [] t57173 = true := by
  dsimp only [t57173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94098_ok,t94099_ok,t94100_ok,t94101_ok]
  decide +kernel
def t57172 : CertTree := (.branch false t94094 [(2,t94095),(4,t94096),(6,t94097)])
theorem t57172_ok : checkTreeNode 11 72 9 [2,1,0,8,0,4,0,5,6,7] [] [] t57172 = true := by
  dsimp only [t57172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94094_ok,t94095_ok,t94096_ok,t94097_ok]
  decide +kernel
def t57171 : CertTree := (.conflictDup 0 3 7 9)
theorem t57171_ok : checkTreeNode 11 72 9 [2,1,8,0,0,4,0,5,6,7] [] [] t57171 = true := by
  decide +kernel
def t57170 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t57170_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,0,5,6,7] [8] [] t57170 = true := by
  decide +kernel
def t57169 : CertTree := (.branch false t94090 [(2,t94091),(4,t94092),(6,t94093)])
theorem t57169_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,0,5,6,8] [] [] t57169 = true := by
  dsimp only [t57169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94090_ok,t94091_ok,t94092_ok,t94093_ok]
  decide +kernel
def t57168 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t57168_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,8,5,6,0] [] [] t57168 = true := by
  decide +kernel
def t57167 : CertTree := (.branch false t94086 [(2,t94087),(6,t94088),(9,t94089)])
theorem t57167_ok : checkTreeNode 11 72 9 [2,1,0,7,8,4,0,5,6,0] [] [] t57167 = true := by
  dsimp only [t57167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94086_ok,t94087_ok,t94088_ok,t94089_ok]
  decide +kernel
def t57166 : CertTree := (.conflictDup 0 3 7 9)
theorem t57166_ok : checkTreeNode 11 72 9 [2,1,8,7,0,4,0,5,6,0] [] [] t57166 = true := by
  decide +kernel
def t57165 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t57165_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,0,5,6,0] [8] [] t57165 = true := by
  decide +kernel
def t57164 : CertTree := (.branch false t94082 [(2,t94083),(3,t94084),(6,t94085)])
theorem t57164_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,0,5,8,7] [] [] t57164 = true := by
  dsimp only [t57164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94082_ok,t94083_ok,t94084_ok,t94085_ok]
  decide +kernel
def t57163 : CertTree := (.dual 10006 [(556,p 0x54a4a0524e292614929134618830c2),(1111,p 0xa94940b1c318818c2)] [])
theorem t57163_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,8,5,0,7] [] [] t57163 = true := by
  decide +kernel
def t57162 : CertTree := (.branch false t94078 [(2,t94079),(6,t94080),(8,t94081)])
theorem t57162_ok : checkTreeNode 11 72 9 [2,1,0,8,6,4,0,5,0,7] [] [] t57162 = true := by
  dsimp only [t57162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94078_ok,t94079_ok,t94080_ok,t94081_ok]
  decide +kernel
def t57161 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t57161_ok : checkTreeNode 11 72 9 [2,1,8,0,6,4,0,5,0,7] [] [] t57161 = true := by
  decide +kernel
def t57160 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t57160_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,0,5,0,7] [8] [] t57160 = true := by
  decide +kernel
def t57159 : CertTree := (.branch false t94074 [(2,t94075),(3,t94076),(6,t94077)])
theorem t57159_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,0,5,7,8] [] [] t57159 = true := by
  dsimp only [t57159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94074_ok,t94075_ok,t94076_ok,t94077_ok]
  decide +kernel
def t57158 : CertTree := (.conflictDup 5 7 7 9)
theorem t57158_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,8,5,7,0] [] [] t57158 = true := by
  decide +kernel
def t57157 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t57157_ok : checkTreeNode 11 72 9 [2,1,0,8,6,4,0,5,7,0] [] [] t57157 = true := by
  decide +kernel
def t57156 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839478c41852082902),(2,p 0xa94a48a520a90730739468a41842082102),(2,p 0x54a52452903c73982908),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t57156_ok : checkTreeNode 11 72 9 [2,1,8,0,6,4,0,5,7,0] [] [] t57156 = true := by
  decide +kernel
def t57155 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t57155_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,0,5,7,0] [8] [] t57155 = true := by
  decide +kernel
def t57154 : CertTree := (.branch false t94070 [(2,t94071),(4,t94072),(6,t94073)])
theorem t57154_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,0,5,8,7] [] [] t57154 = true := by
  dsimp only [t57154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94070_ok,t94071_ok,t94072_ok,t94073_ok]
  decide +kernel
def t57153 : CertTree := (.branch false t94066 [(2,t94067),(4,t94068),(8,t94069)])
theorem t57153_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,8,5,0,7] [] [] t57153 = true := by
  dsimp only [t57153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94066_ok,t94067_ok,t94068_ok,t94069_ok]
  decide +kernel
def t57152 : CertTree := (.branch false t94062 [(2,t94063),(6,t94064),(8,t94065)])
theorem t57152_ok : checkTreeNode 11 72 9 [2,1,0,6,8,4,0,5,0,7] [] [] t57152 = true := by
  dsimp only [t57152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94062_ok,t94063_ok,t94064_ok,t94065_ok]
  decide +kernel
def t57151 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t57151_ok : checkTreeNode 11 72 9 [2,1,8,6,0,4,0,5,0,7] [] [] t57151 = true := by
  decide +kernel
def t57150 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t57150_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,0,5,0,7] [8] [] t57150 = true := by
  decide +kernel
def t57149 : CertTree := (.branch false t94058 [(2,t94059),(4,t94060),(6,t94061)])
theorem t57149_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,0,5,7,8] [] [] t57149 = true := by
  dsimp only [t57149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94058_ok,t94059_ok,t94060_ok,t94061_ok]
  decide +kernel
def t57148 : CertTree := (.conflictDup 5 7 7 9)
theorem t57148_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,8,5,7,0] [] [] t57148 = true := by
  decide +kernel
def t57147 : CertTree := (.conflictDup 4 6 7 9)
theorem t57147_ok : checkTreeNode 11 72 9 [2,1,0,6,8,4,0,5,7,0] [] [] t57147 = true := by
  decide +kernel
def t57146 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t57146_ok : checkTreeNode 11 72 9 [2,1,8,6,0,4,0,5,7,0] [] [] t57146 = true := by
  decide +kernel
def t57145 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t57145_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,0,5,7,0] [8] [] t57145 = true := by
  decide +kernel
def t29375 : CertTree := (.branch false t57191 [(2,t57192),(3,t57193),(4,t57194),(6,t57195)])
theorem t29375_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,0,5,7,6] [] [] t29375 = true := by
  dsimp only [t29375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57191_ok,t57192_ok,t57193_ok,t57194_ok,t57195_ok]
  decide +kernel
def t29374 : CertTree := (.branch false t57186 [(2,t57187),(3,t57188),(4,t57189),(8,t57190)])
theorem t29374_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,7,5,0,6] [] [] t29374 = true := by
  dsimp only [t29374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57186_ok,t57187_ok,t57188_ok,t57189_ok,t57190_ok]
  decide +kernel
def t29373 : CertTree := (.branch false t57181 [(2,t57182),(3,t57183),(6,t57184),(8,t57185)])
theorem t29373_ok : checkTreeNode 11 72 8 [2,1,0,0,7,4,0,5,0,6] [] [] t29373 = true := by
  dsimp only [t29373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57181_ok,t57182_ok,t57183_ok,t57184_ok,t57185_ok]
  decide +kernel
def t29372 : CertTree := (.branch false t57176 [(2,t57177),(4,t57178),(6,t57179),(8,t57180)])
theorem t29372_ok : checkTreeNode 11 72 8 [2,1,0,7,0,4,0,5,0,6] [] [] t29372 = true := by
  dsimp only [t29372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57176_ok,t57177_ok,t57178_ok,t57179_ok,t57180_ok]
  decide +kernel
def t29371 : CertTree := (.advance 1 3 t57175)
theorem t29371_ok : checkTreeNode 11 72 8 [2,1,7,0,0,4,0,5,0,6] [] [] t29371 = true := by
  dsimp only [t29371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57175_ok]
  decide +kernel
def t29370 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t29370_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,0,5,0,6] [7] [] t29370 = true := by
  decide +kernel
def t29369 : CertTree := (.branch false t57170 [(2,t57171),(3,t57172),(4,t57173),(6,t57174)])
theorem t29369_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,0,5,6,7] [] [] t29369 = true := by
  dsimp only [t29369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57170_ok,t57171_ok,t57172_ok,t57173_ok,t57174_ok]
  decide +kernel
def t29368 : CertTree := (.conflictDup 5 7 7 9)
theorem t29368_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,7,5,6,0] [] [] t29368 = true := by
  decide +kernel
def t29367 : CertTree := (.conflictDup 4 6 7 9)
theorem t29367_ok : checkTreeNode 11 72 8 [2,1,0,0,7,4,0,5,6,0] [] [] t29367 = true := by
  decide +kernel
def t29366 : CertTree := (.branch false t57165 [(2,t57166),(4,t57167),(6,t57168),(9,t57169)])
theorem t29366_ok : checkTreeNode 11 72 8 [2,1,0,7,0,4,0,5,6,0] [] [] t29366 = true := by
  dsimp only [t29366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57165_ok,t57166_ok,t57167_ok,t57168_ok,t57169_ok]
  decide +kernel
def t29365 : CertTree := (.dual 8 [(1,p 0x15294914a41324e61a68841842082102),(2,p 0x2a52921ce71a2108),(1,p 0x5294)] [])
theorem t29365_ok : checkTreeNode 11 72 8 [2,1,7,0,0,4,0,5,6,0] [] [] t29365 = true := by
  decide +kernel
def t29364 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t29364_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,0,5,6,0] [7] [] t29364 = true := by
  decide +kernel
def t29363 : CertTree := (.branch false t57160 [(2,t57161),(3,t57162),(6,t57163),(8,t57164)])
theorem t29363_ok : checkTreeNode 11 72 8 [2,1,0,0,6,4,0,5,0,7] [] [] t29363 = true := by
  dsimp only [t29363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57160_ok,t57161_ok,t57162_ok,t57163_ok,t57164_ok]
  decide +kernel
def t29362 : CertTree := (.branch false t57155 [(2,t57156),(3,t57157),(6,t57158),(9,t57159)])
theorem t29362_ok : checkTreeNode 11 72 8 [2,1,0,0,6,4,0,5,7,0] [] [] t29362 = true := by
  dsimp only [t29362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57155_ok,t57156_ok,t57157_ok,t57158_ok,t57159_ok]
  decide +kernel
def t29361 : CertTree := (.dual 9998 [(571,p 0x1554a4a0524e292614928f34618830c2),(858,p 0x2aa94940d1c318818c2),(285,p 0x1529290e18c4),(286,p 0x2a4a52),(2857,p 0x5294)] [])
theorem t29361_ok : checkTreeNode 11 72 8 [2,1,0,0,6,4,7,5,0,0] [] [] t29361 = true := by
  decide +kernel
def t29360 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t29360_ok : checkTreeNode 11 72 8 [2,1,0,7,6,4,0,5,0,0] [] [] t29360 = true := by
  decide +kernel
def t29359 : CertTree := (.conflictDup 0 3 4 6)
theorem t29359_ok : checkTreeNode 11 72 8 [2,1,7,0,6,4,0,5,0,0] [] [] t29359 = true := by
  decide +kernel
def t29358 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t29358_ok : checkTreeNode 11 72 8 [2,1,0,0,6,4,0,5,0,0] [7] [] t29358 = true := by
  decide +kernel
def t29357 : CertTree := (.branch false t57150 [(2,t57151),(4,t57152),(6,t57153),(8,t57154)])
theorem t29357_ok : checkTreeNode 11 72 8 [2,1,0,6,0,4,0,5,0,7] [] [] t29357 = true := by
  dsimp only [t29357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57150_ok,t57151_ok,t57152_ok,t57153_ok,t57154_ok]
  decide +kernel
def t29356 : CertTree := (.branch false t57145 [(2,t57146),(4,t57147),(6,t57148),(9,t57149)])
theorem t29356_ok : checkTreeNode 11 72 8 [2,1,0,6,0,4,0,5,7,0] [] [] t29356 = true := by
  dsimp only [t29356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57145_ok,t57146_ok,t57147_ok,t57148_ok,t57149_ok]
  decide +kernel
def t29355 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t29355_ok : checkTreeNode 11 72 8 [2,1,0,6,0,4,7,5,0,0] [] [] t29355 = true := by
  decide +kernel
def t29354 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t29354_ok : checkTreeNode 11 72 8 [2,1,0,6,7,4,0,5,0,0] [] [] t29354 = true := by
  decide +kernel
def t29353 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t29353_ok : checkTreeNode 11 72 8 [2,1,7,6,0,4,0,5,0,0] [] [] t29353 = true := by
  decide +kernel
def t29352 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t29352_ok : checkTreeNode 11 72 8 [2,1,0,6,0,4,0,5,0,0] [7] [] t29352 = true := by
  decide +kernel
def t12199 : CertTree := (.branch false t29370 [(2,t29371),(3,t29372),(4,t29373),(6,t29374),(8,t29375)])
theorem t12199_ok : checkTreeNode 11 72 7 [2,1,0,0,0,4,0,5,0,6] [] [] t12199 = true := by
  dsimp only [t12199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29370_ok,t29371_ok,t29372_ok,t29373_ok,t29374_ok,t29375_ok]
  decide +kernel
def t12198 : CertTree := (.branch false t29364 [(2,t29365),(3,t29366),(4,t29367),(6,t29368),(9,t29369)])
theorem t12198_ok : checkTreeNode 11 72 7 [2,1,0,0,0,4,0,5,6,0] [] [] t12198 = true := by
  dsimp only [t12198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29364_ok,t29365_ok,t29366_ok,t29367_ok,t29368_ok,t29369_ok]
  decide +kernel
def t12197 : CertTree := (.dual 6 [(1,p 0x2aa94940949c4a4c44d24418820c2)] [])
theorem t12197_ok : checkTreeNode 11 72 7 [2,1,0,0,0,4,6,5,0,0] [] [] t12197 = true := by
  decide +kernel
def t12196 : CertTree := (.branch false t29358 [(2,t29359),(3,t29360),(6,t29361),(8,t29362),(9,t29363)])
theorem t12196_ok : checkTreeNode 11 72 7 [2,1,0,0,6,4,0,5,0,0] [] [] t12196 = true := by
  dsimp only [t12196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29358_ok,t29359_ok,t29360_ok,t29361_ok,t29362_ok,t29363_ok]
  decide +kernel
def t12195 : CertTree := (.branch false t29352 [(2,t29353),(4,t29354),(6,t29355),(8,t29356),(9,t29357)])
theorem t12195_ok : checkTreeNode 11 72 7 [2,1,0,6,0,4,0,5,0,0] [] [] t12195 = true := by
  dsimp only [t12195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29352_ok,t29353_ok,t29354_ok,t29355_ok,t29356_ok,t29357_ok]
  decide +kernel
def t12194 : CertTree := (.dual 10001 [(1667,p 0x2aa94941120e61a58841842082102),(1666,p 0xaa64a5020e71a2108),(1667,p 0xa528294a)] [])
theorem t12194_ok : checkTreeNode 11 72 7 [2,1,6,0,0,4,0,5,0,0] [] [] t12194 = true := by
  decide +kernel
def t12193 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f34518828c2),(2,p 0x55529282a41cc3cd2c418820c2),(2,p 0x55529281e39cc34b1c318818c2),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t12193_ok : checkTreeNode 11 72 7 [2,1,0,0,0,4,0,5,0,0] [6] [] t12193 = true := by
  decide +kernel
def t3823 : CertTree := (.branch false t12193 [(2,t12194),(3,t12195),(4,t12196),(6,t12197),(8,t12198),(9,t12199)])
theorem t3823_ok : checkTreeNode 11 72 6 [2,1,0,0,0,4,0,5,0,0] [] [] t3823 = true := by
  dsimp only [t3823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12193_ok,t12194_ok,t12195_ok,t12196_ok,t12197_ok,t12198_ok,t12199_ok]
  decide +kernel
end Pure11L72
