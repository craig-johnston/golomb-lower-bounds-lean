import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209408 : CertTree := (.conflictDup 4 7 7 10)
theorem t209408_ok : checkTreeNode 12 85 16 [1,6,4,0,9,3,15,8,5,14,2] [] [] t209408 = true := by
  decide +kernel
def t209407 : CertTree := (.conflictDup 2 4 8 10)
theorem t209407_ok : checkTreeNode 12 85 16 [1,6,4,15,9,3,0,8,5,14,2] [] [] t209407 = true := by
  decide +kernel
def t209406 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209406_ok : checkTreeNode 12 85 16 [1,6,4,0,9,3,0,8,5,14,2] [15] [] t209406 = true := by
  decide +kernel
def t205475 : CertTree := (.branch false t209406 [(3,t209407),(6,t209408)])
theorem t205475_ok : checkTreeNode 12 85 15 [1,6,4,0,9,3,0,8,5,14,2] [] [] t205475 = true := by
  dsimp only [t205475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209406_ok,t209407_ok,t209408_ok]
  decide +kernel
def t205474 : CertTree := (.dual 10 [(1,p 0xb96a48b52068c41852082902)] [])
theorem t205474_ok : checkTreeNode 12 85 15 [1,6,4,0,9,3,14,8,5,0,2] [] [] t205474 = true := by
  decide +kernel
def t205473 : CertTree := (.dual 7 [(1,p 0x5cb5245a904c939839ca)] [])
theorem t205473_ok : checkTreeNode 12 85 15 [1,6,4,14,9,3,0,8,5,0,2] [] [] t205473 = true := by
  decide +kernel
def t205472 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t205472_ok : checkTreeNode 12 85 15 [1,6,4,0,9,3,0,8,5,0,2] [14] [] t205472 = true := by
  decide +kernel
def t195132 : CertTree := (.conflictDup 7 9 9 11)
theorem t195132_ok : checkTreeNode 12 85 14 [1,7,4,0,6,3,0,10,5,13,2] [] [] t195132 = true := by
  decide +kernel
def t195131 : CertTree := (.dual 10000 [(769,p 0xb96a48b52078c41862083102),(2693,p 0x5a94)] [])
theorem t195131_ok : checkTreeNode 12 85 14 [1,7,4,0,6,3,13,10,5,0,2] [] [] t195131 = true := by
  decide +kernel
def t195130 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t195130_ok : checkTreeNode 12 85 14 [1,7,4,13,6,3,0,10,5,0,2] [] [] t195130 = true := by
  decide +kernel
def t195129 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t195129_ok : checkTreeNode 12 85 14 [1,7,4,0,6,3,0,10,5,0,2] [13] [] t195129 = true := by
  decide +kernel
def t195128 : CertTree := (.branch false t205472 [(3,t205473),(6,t205474),(9,t205475)])
theorem t195128_ok : checkTreeNode 12 85 14 [1,6,4,0,9,3,0,8,5,0,2] [] [] t195128 = true := by
  dsimp only [t195128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205472_ok,t205473_ok,t205474_ok,t205475_ok]
  decide +kernel
def t174007 : CertTree := (.branch false t195129 [(3,t195130),(6,t195131),(9,t195132)])
theorem t174007_ok : checkTreeNode 12 85 13 [1,7,4,0,6,3,0,10,5,0,2] [] [] t174007 = true := by
  dsimp only [t174007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195129_ok,t195130_ok,t195131_ok,t195132_ok]
  decide +kernel
def t174006 : CertTree := (.advance 7 9 t195128)
theorem t174006_ok : checkTreeNode 12 85 13 [1,6,4,0,9,3,0,8,5,0,2] [] [] t174006 = true := by
  dsimp only [t174006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195128_ok]
  decide +kernel
def t139964 : CertTree := (.advance 0 3 t174007)
theorem t139964_ok : checkTreeNode 12 85 12 [1,7,4,0,6,3,0,10,5,0,2] [] [] t139964 = true := by
  dsimp only [t139964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174007_ok]
  decide +kernel
def t139963 : CertTree := (.advance 4 6 t174006)
theorem t139963_ok : checkTreeNode 12 85 12 [1,6,4,0,9,3,0,8,5,0,2] [] [] t139963 = true := by
  dsimp only [t139963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174006_ok]
  decide +kernel
def t101111 : CertTree := (.conflictDup 0 3 9 11)
theorem t101111_ok : checkTreeNode 12 85 11 [1,7,4,0,0,3,6,0,5,10,2] [] [] t101111 = true := by
  decide +kernel
def t101110 : CertTree := (.dual 10003 [(313,p 0x2e5a922d482268841842082102),(937,p 0x2e5a922d481e68841842082102),(313,p 0x172d491e68841842082102),(625,p 0x2d4a1e2108)] [])
theorem t101110_ok : checkTreeNode 12 85 11 [1,7,4,0,0,3,6,10,5,0,2] [] [] t101110 = true := by
  decide +kernel
def t101109 : CertTree := (.dual 10006 [(455,p 0xb96a4972d0716830941478e41872083902),(454,p 0x172d4926420e2106122106),(1818,p 0x16a5084202108)] [])
theorem t101109_ok : checkTreeNode 12 85 11 [1,7,4,0,10,3,6,0,5,0,2] [] [] t101109 = true := by
  decide +kernel
def t101108 : CertTree := (.dual 4 [(1,p 0x172d4926420e21061e2948)] [])
theorem t101108_ok : checkTreeNode 12 85 11 [1,7,4,10,0,3,6,0,5,0,2] [] [] t101108 = true := by
  decide +kernel
def t101107 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t101107_ok : checkTreeNode 12 85 11 [1,7,4,0,0,3,6,0,5,0,2] [10] [] t101107 = true := by
  decide +kernel
def t101106 : CertTree := (.conflictDup 0 3 9 11)
theorem t101106_ok : checkTreeNode 12 85 11 [1,7,4,0,6,3,0,0,5,10,2] [] [] t101106 = true := by
  decide +kernel
def t101105 : CertTree := (.advance 1 3 t139964)
theorem t101105_ok : checkTreeNode 12 85 11 [1,7,4,0,6,3,0,10,5,0,2] [] [] t101105 = true := by
  dsimp only [t101105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139964_ok]
  decide +kernel
def t101104 : CertTree := (.dual 10006 [(556,p 0xb96a4972d0714830941478e41862083102),(2222,p 0x16a5084202108),(555,p 0xa5284210)] [])
theorem t101104_ok : checkTreeNode 12 85 11 [1,7,4,0,6,3,10,0,5,0,2] [] [] t101104 = true := by
  decide +kernel
def t101103 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t101103_ok : checkTreeNode 12 85 11 [1,7,4,10,6,3,0,0,5,0,2] [] [] t101103 = true := by
  decide +kernel
def t101102 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t101102_ok : checkTreeNode 12 85 11 [1,7,4,0,6,3,0,0,5,0,2] [10] [] t101102 = true := by
  decide +kernel
def t101101 : CertTree := (.advance 0 3 t139963)
theorem t101101_ok : checkTreeNode 12 85 11 [1,6,4,0,9,3,0,8,5,0,2] [] [] t101101 = true := by
  dsimp only [t101101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139963_ok]
  decide +kernel
def t101100 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t101100_ok : checkTreeNode 12 85 11 [1,0,4,7,0,3,9,5,10,6,2] [] [] t101100 = true := by
  decide +kernel
def t101099 : CertTree := (.conflictDup 3 5 5 8)
theorem t101099_ok : checkTreeNode 12 85 11 [1,0,4,7,10,3,9,5,0,6,2] [] [] t101099 = true := by
  decide +kernel
def t101098 : CertTree := (.conflictDup 1 3 6 8)
theorem t101098_ok : checkTreeNode 12 85 11 [1,10,4,7,0,3,9,5,0,6,2] [] [] t101098 = true := by
  decide +kernel
def t101097 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t101097_ok : checkTreeNode 12 85 11 [1,0,4,7,0,3,9,5,0,6,2] [10] [] t101097 = true := by
  decide +kernel
def t63158 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t63158_ok : checkTreeNode 12 85 10 [1,0,4,0,0,3,7,9,5,6,2] [] [] t63158 = true := by
  decide +kernel
def t63157 : CertTree := (.dual 10000 [(312,p 0x2e5a0e2d0612828f1c831a3082),(313,p 0x2e5a0e2d0612828f1c83122082),(1250,p 0x10840910830e1882)] [])
theorem t63157_ok : checkTreeNode 12 85 10 [1,0,4,0,9,3,7,0,5,6,2] [] [] t63157 = true := by
  decide +kernel
def t63156 : CertTree := (.conflictDup 2 4 8 11)
theorem t63156_ok : checkTreeNode 12 85 10 [1,0,4,9,0,3,7,0,5,6,2] [] [] t63156 = true := by
  decide +kernel
def t63155 : CertTree := (.conflictDup 1 3 8 11)
theorem t63155_ok : checkTreeNode 12 85 10 [1,9,4,0,0,3,7,0,5,6,2] [] [] t63155 = true := by
  decide +kernel
def t63154 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t63154_ok : checkTreeNode 12 85 10 [1,0,4,0,0,3,7,0,5,6,2] [9] [] t63154 = true := by
  decide +kernel
def t63153 : CertTree := (.dual 8 [(1,p 0x111ce60e728d14830e1882),(1,p 0x111ce60e728b10830e1882)] [])
theorem t63153_ok : checkTreeNode 12 85 10 [1,0,4,0,7,3,0,9,5,6,2] [] [] t63153 = true := by
  decide +kernel
def t63152 : CertTree := (.dual 40 [(2,p 0x2e5a0e2d0614828f1c831a3082),(2,p 0x12840b10830e1882),(3,p 0x12840910830e1882)] [])
theorem t63152_ok : checkTreeNode 12 85 10 [1,0,4,0,7,3,9,0,5,6,2] [] [] t63152 = true := by
  decide +kernel
def t63151 : CertTree := (.conflictDup 2 4 8 11)
theorem t63151_ok : checkTreeNode 12 85 10 [1,0,4,9,7,3,0,0,5,6,2] [] [] t63151 = true := by
  decide +kernel
def t63150 : CertTree := (.conflictDup 1 3 8 11)
theorem t63150_ok : checkTreeNode 12 85 10 [1,9,4,0,7,3,0,0,5,6,2] [] [] t63150 = true := by
  decide +kernel
def t63149 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t63149_ok : checkTreeNode 12 85 10 [1,0,4,0,7,3,0,0,5,6,2] [9] [] t63149 = true := by
  decide +kernel
def t63148 : CertTree := (.branch false t101107 [(3,t101108),(4,t101109),(7,t101110),(9,t101111)])
theorem t63148_ok : checkTreeNode 12 85 10 [1,7,4,0,0,3,6,0,5,0,2] [] [] t63148 = true := by
  dsimp only [t63148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101107_ok,t101108_ok,t101109_ok,t101110_ok,t101111_ok]
  decide +kernel
def t63147 : CertTree := (.branch false t101102 [(3,t101103),(6,t101104),(7,t101105),(9,t101106)])
theorem t63147_ok : checkTreeNode 12 85 10 [1,7,4,0,6,3,0,0,5,0,2] [] [] t63147 = true := by
  dsimp only [t63147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101102_ok,t101103_ok,t101104_ok,t101105_ok,t101106_ok]
  decide +kernel
def t63146 : CertTree := (.conflictDup 0 3 9 11)
theorem t63146_ok : checkTreeNode 12 85 10 [1,6,4,0,0,3,0,8,5,9,2] [] [] t63146 = true := by
  decide +kernel
def t63145 : CertTree := (.dual 10001 [(1667,p 0x172d491e58841842082102),(1666,p 0x2d4a1a2108)] [])
theorem t63145_ok : checkTreeNode 12 85 10 [1,6,4,0,0,3,9,8,5,0,2] [] [] t63145 = true := by
  decide +kernel
def t63144 : CertTree := (.advance 1 3 t101101)
theorem t63144_ok : checkTreeNode 12 85 10 [1,6,4,0,9,3,0,8,5,0,2] [] [] t63144 = true := by
  dsimp only [t63144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101101_ok]
  decide +kernel
def t63143 : CertTree := (.conflictDup 2 4 7 9)
theorem t63143_ok : checkTreeNode 12 85 10 [1,6,4,9,0,3,0,8,5,0,2] [] [] t63143 = true := by
  decide +kernel
def t63142 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t63142_ok : checkTreeNode 12 85 10 [1,6,4,0,0,3,0,8,5,0,2] [9] [] t63142 = true := by
  decide +kernel
def t63141 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t63141_ok : checkTreeNode 12 85 10 [1,0,4,0,7,3,0,5,9,6,2] [] [] t63141 = true := by
  decide +kernel
def t63140 : CertTree := (.dual 9999 [(597,p 0x5cb4a05a4e2d2616929120831a3082),(149,p 0x5cb4a04a4e18840e1882),(1194,p 0xa1082)] [])
theorem t63140_ok : checkTreeNode 12 85 10 [1,0,4,0,7,3,9,5,0,6,2] [] [] t63140 = true := by
  decide +kernel
def t63139 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t63139_ok : checkTreeNode 12 85 10 [1,0,4,9,7,3,0,5,0,6,2] [] [] t63139 = true := by
  decide +kernel
def t63138 : CertTree := (.conflictDup 0 2 4 6)
theorem t63138_ok : checkTreeNode 12 85 10 [1,9,4,0,7,3,0,5,0,6,2] [] [] t63138 = true := by
  decide +kernel
def t63137 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63137_ok : checkTreeNode 12 85 10 [1,0,4,0,7,3,0,5,0,6,2] [9] [] t63137 = true := by
  decide +kernel
def t63136 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t63136_ok : checkTreeNode 12 85 10 [1,0,4,7,0,3,0,5,9,6,2] [] [] t63136 = true := by
  decide +kernel
def t63135 : CertTree := (.branch false t101097 [(1,t101098),(4,t101099),(8,t101100)])
theorem t63135_ok : checkTreeNode 12 85 10 [1,0,4,7,0,3,9,5,0,6,2] [] [] t63135 = true := by
  dsimp only [t63135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101097_ok,t101098_ok,t101099_ok,t101100_ok]
  decide +kernel
def t63134 : CertTree := (.dual 10001 [(536,p 0x2e5a505c939841ca1ce4162882),(357,p 0x2e5a504c839841ca1ce4162882),(357,p 0xb9694111ce6162882)] [])
theorem t63134_ok : checkTreeNode 12 85 10 [1,0,4,7,9,3,0,5,0,6,2] [] [] t63134 = true := by
  decide +kernel
def t63133 : CertTree := (.dual 10000 [(476,p 0x172d282241cc3c62903146),(476,p 0x172d282241cc3462902946),(1429,p 0xa92941120e61a2948)] [])
theorem t63133_ok : checkTreeNode 12 85 10 [1,9,4,7,0,3,0,5,0,6,2] [] [] t63133 = true := by
  decide +kernel
def t63132 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t63132_ok : checkTreeNode 12 85 10 [1,0,4,7,0,3,0,5,0,6,2] [9] [] t63132 = true := by
  decide +kernel
def t63131 : CertTree := (.conflictDup 0 3 9 11)
theorem t63131_ok : checkTreeNode 12 85 10 [1,6,4,0,0,3,0,5,8,9,2] [] [] t63131 = true := by
  decide +kernel
def t63130 : CertTree := (.dual 10001 [(1667,p 0x172d491e58841842082102),(1666,p 0x2d4a1a2108)] [])
theorem t63130_ok : checkTreeNode 12 85 10 [1,6,4,0,0,3,9,5,8,0,2] [] [] t63130 = true := by
  decide +kernel
def t63129 : CertTree := (.dual 10 [(1,p 0xb96a48b520992730839468c41842082102),(2,p 0x16a50739c2108)] [])
theorem t63129_ok : checkTreeNode 12 85 10 [1,6,4,0,9,3,0,5,8,0,2] [] [] t63129 = true := by
  decide +kernel
def t63128 : CertTree := (.conflictDup 2 4 7 9)
theorem t63128_ok : checkTreeNode 12 85 10 [1,6,4,9,0,3,0,5,8,0,2] [] [] t63128 = true := by
  decide +kernel
def t63127 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t63127_ok : checkTreeNode 12 85 10 [1,6,4,0,0,3,0,5,8,0,2] [9] [] t63127 = true := by
  decide +kernel
def t33706 : CertTree := (.branch false t63154 [(1,t63155),(3,t63156),(4,t63157),(7,t63158)])
theorem t33706_ok : checkTreeNode 12 85 9 [1,0,4,0,0,3,7,0,5,6,2] [] [] t33706 = true := by
  dsimp only [t33706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63154_ok,t63155_ok,t63156_ok,t63157_ok,t63158_ok]
  decide +kernel
def t33705 : CertTree := (.branch false t63149 [(1,t63150),(3,t63151),(6,t63152),(7,t63153)])
theorem t33705_ok : checkTreeNode 12 85 9 [1,0,4,0,7,3,0,0,5,6,2] [] [] t33705 = true := by
  dsimp only [t33705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63149_ok,t63150_ok,t63151_ok,t63152_ok,t63153_ok]
  decide +kernel
def t33704 : CertTree := (.advance 5 7 t63148)
theorem t33704_ok : checkTreeNode 12 85 9 [1,7,4,0,0,3,6,0,5,0,2] [] [] t33704 = true := by
  dsimp only [t33704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63148_ok]
  decide +kernel
def t33703 : CertTree := (.advance 4 6 t63147)
theorem t33703_ok : checkTreeNode 12 85 9 [1,7,4,0,6,3,0,0,5,0,2] [] [] t33703 = true := by
  dsimp only [t33703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63147_ok]
  decide +kernel
def t33702 : CertTree := (.conflictDup 1 3 9 11)
theorem t33702_ok : checkTreeNode 12 85 9 [1,6,4,0,0,3,0,0,5,8,2] [] [] t33702 = true := by
  decide +kernel
def t33701 : CertTree := (.branch false t63142 [(3,t63143),(4,t63144),(6,t63145),(9,t63146)])
theorem t33701_ok : checkTreeNode 12 85 9 [1,6,4,0,0,3,0,8,5,0,2] [] [] t33701 = true := by
  dsimp only [t33701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63142_ok,t63143_ok,t63144_ok,t63145_ok,t63146_ok]
  decide +kernel
def t33700 : CertTree := (.conflictDup 0 3 5 7)
theorem t33700_ok : checkTreeNode 12 85 9 [1,6,4,0,0,3,8,0,5,0,2] [] [] t33700 = true := by
  decide +kernel
def t33699 : CertTree := (.conflictDup 0 3 4 6)
theorem t33699_ok : checkTreeNode 12 85 9 [1,6,4,0,8,3,0,0,5,0,2] [] [] t33699 = true := by
  decide +kernel
def t33698 : CertTree := (.dual 10000 [(476,p 0x172d492e992730f18a40c51852882942),(476,p 0x2e5a924d320e61e3148),(596,p 0x2e5a924d120e61a2948),(119,p 0x2e5a924cf1ce61a2948),(595,p 0xb96a4933c7398314a)] [])
theorem t33698_ok : checkTreeNode 12 85 9 [1,6,4,8,0,3,0,0,5,0,2] [] [] t33698 = true := by
  decide +kernel
def t33697 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t33697_ok : checkTreeNode 12 85 9 [1,6,4,0,0,3,0,0,5,0,2] [8] [] t33697 = true := by
  decide +kernel
def t33696 : CertTree := (.branch false t63137 [(1,t63138),(3,t63139),(6,t63140),(8,t63141)])
theorem t33696_ok : checkTreeNode 12 85 9 [1,0,4,0,7,3,0,5,0,6,2] [] [] t33696 = true := by
  dsimp only [t33696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63137_ok,t63138_ok,t63139_ok,t63140_ok,t63141_ok]
  decide +kernel
def t33695 : CertTree := (.branch false t63132 [(1,t63133),(4,t63134),(6,t63135),(8,t63136)])
theorem t33695_ok : checkTreeNode 12 85 9 [1,0,4,7,0,3,0,5,0,6,2] [] [] t33695 = true := by
  dsimp only [t33695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63132_ok,t63133_ok,t63134_ok,t63135_ok,t63136_ok]
  decide +kernel
def t33694 : CertTree := (.dual 10000 [(263,p 0x1724e62241481ca3162882),(1316,p 0x1120e61a314814a3122082),(1316,p 0x39ce)] [])
theorem t33694_ok : checkTreeNode 12 85 9 [1,0,4,6,0,3,0,5,8,7,2] [] [] t33694 = true := by
  decide +kernel
def t33693 : CertTree := (.dual 40 [(1,p 0x5cb4a05a4e2d2622414820a31a3082),(4,p 0x2e5a5025271e314814a3122082),(3,p 0xa1082)] [])
theorem t33693_ok : checkTreeNode 12 85 9 [1,0,4,6,0,3,8,5,0,7,2] [] [] t33693 = true := by
  decide +kernel
def t33692 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t33692_ok : checkTreeNode 12 85 9 [1,0,4,6,8,3,0,5,0,7,2] [] [] t33692 = true := by
  decide +kernel
def t33691 : CertTree := (.conflictDup 0 2 9 11)
theorem t33691_ok : checkTreeNode 12 85 9 [1,8,4,6,0,3,0,5,0,7,2] [] [] t33691 = true := by
  decide +kernel
def t33690 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t33690_ok : checkTreeNode 12 85 9 [1,0,4,6,0,3,0,5,0,7,2] [8] [] t33690 = true := by
  decide +kernel
def t33689 : CertTree := (.conflictDup 1 3 9 11)
theorem t33689_ok : checkTreeNode 12 85 9 [1,6,4,0,0,3,0,5,0,8,2] [] [] t33689 = true := by
  decide +kernel
def t33688 : CertTree := (.branch false t63127 [(3,t63128),(4,t63129),(6,t63130),(9,t63131)])
theorem t33688_ok : checkTreeNode 12 85 9 [1,6,4,0,0,3,0,5,8,0,2] [] [] t33688 = true := by
  dsimp only [t33688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63127_ok,t63128_ok,t63129_ok,t63130_ok,t63131_ok]
  decide +kernel
def t33687 : CertTree := (.conflictDup 0 3 5 7)
theorem t33687_ok : checkTreeNode 12 85 9 [1,6,4,0,0,3,8,5,0,0,2] [] [] t33687 = true := by
  decide +kernel
def t33686 : CertTree := (.conflictDup 0 3 4 6)
theorem t33686_ok : checkTreeNode 12 85 9 [1,6,4,0,8,3,0,5,0,0,2] [] [] t33686 = true := by
  decide +kernel
def t33685 : CertTree := (.dual 10000 [(238,p 0x175cb4a0990730f18a40c51862883142),(952,p 0x2eb92941120e61a2948),(477,p 0x2ea92941120e61a2948),(952,p 0x2ea9294111ce61a2948),(238,p 0x5c94a4294a)] [])
theorem t33685_ok : checkTreeNode 12 85 9 [1,6,4,8,0,3,0,5,0,0,2] [] [] t33685 = true := by
  decide +kernel
def t33684 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t33684_ok : checkTreeNode 12 85 9 [1,6,4,0,0,3,0,5,0,0,2] [8] [] t33684 = true := by
  decide +kernel
def t16966 : CertTree := (.dual 10000 [(556,p 0x2641cc3cd1483122082),(555,p 0x2641cc3cd14830e1882),(1111,p 0x2239cc34b10830e1882)] [])
theorem t16966_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,0,7,5,6,2] [] [] t16966 = true := by
  decide +kernel
def t16965 : CertTree := (.advance 9 11 t33706)
theorem t16965_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,7,0,5,6,2] [] [] t16965 = true := by
  dsimp only [t16965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33706_ok]
  decide +kernel
def t16964 : CertTree := (.advance 9 11 t33705)
theorem t16964_ok : checkTreeNode 12 85 8 [1,0,4,0,7,3,0,0,5,6,2] [] [] t16964 = true := by
  dsimp only [t16964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33705_ok]
  decide +kernel
def t16963 : CertTree := (.conflictDup 2 4 8 10)
theorem t16963_ok : checkTreeNode 12 85 8 [1,0,4,7,0,3,0,0,5,6,2] [] [] t16963 = true := by
  decide +kernel
def t16962 : CertTree := (.conflictDup 0 2 9 11)
theorem t16962_ok : checkTreeNode 12 85 8 [1,7,4,0,0,3,0,0,5,6,2] [] [] t16962 = true := by
  decide +kernel
def t16961 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t16961_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,0,0,5,6,2] [7] [] t16961 = true := by
  decide +kernel
def t16960 : CertTree := (.conflictDup 5 7 9 11)
theorem t16960_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,6,0,5,7,2] [] [] t16960 = true := by
  decide +kernel
def t16959 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t16959_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,6,7,5,0,2] [] [] t16959 = true := by
  decide +kernel
def t16958 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t16958_ok : checkTreeNode 12 85 8 [1,0,4,0,7,3,6,0,5,0,2] [] [] t16958 = true := by
  decide +kernel
def t16957 : CertTree := (.dual 10001 [(1154,p 0x172d492e4a0e25061e394818a3122082),(769,p 0x5cb524421014a50e1882)] [])
theorem t16957_ok : checkTreeNode 12 85 8 [1,0,4,7,0,3,6,0,5,0,2] [] [] t16957 = true := by
  decide +kernel
def t16956 : CertTree := (.advance 0 2 t33704)
theorem t16956_ok : checkTreeNode 12 85 8 [1,7,4,0,0,3,6,0,5,0,2] [] [] t16956 = true := by
  dsimp only [t16956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33704_ok]
  decide +kernel
def t16955 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t16955_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,6,0,5,0,2] [7] [] t16955 = true := by
  decide +kernel
def t16954 : CertTree := (.conflictDup 4 6 9 11)
theorem t16954_ok : checkTreeNode 12 85 8 [1,0,4,0,6,3,0,0,5,7,2] [] [] t16954 = true := by
  decide +kernel
def t16953 : CertTree := (.dual 10001 [(1154,p 0x172d4916a41324e610728d1883122082),(769,p 0x5cb52439ce10840e1882)] [])
theorem t16953_ok : checkTreeNode 12 85 8 [1,0,4,0,6,3,0,7,5,0,2] [] [] t16953 = true := by
  decide +kernel
def t16952 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t16952_ok : checkTreeNode 12 85 8 [1,0,4,0,6,3,7,0,5,0,2] [] [] t16952 = true := by
  decide +kernel
def t16951 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t16951_ok : checkTreeNode 12 85 8 [1,0,4,7,6,3,0,0,5,0,2] [] [] t16951 = true := by
  decide +kernel
def t16950 : CertTree := (.advance 0 2 t33703)
theorem t16950_ok : checkTreeNode 12 85 8 [1,7,4,0,6,3,0,0,5,0,2] [] [] t16950 = true := by
  dsimp only [t16950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33703_ok]
  decide +kernel
def t16949 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t16949_ok : checkTreeNode 12 85 8 [1,0,4,0,6,3,0,0,5,0,2] [7] [] t16949 = true := by
  decide +kernel
def t16948 : CertTree := (.branch false t33697 [(3,t33698),(4,t33699),(6,t33700),(7,t33701),(9,t33702)])
theorem t16948_ok : checkTreeNode 12 85 8 [1,6,4,0,0,3,0,0,5,0,2] [] [] t16948 = true := by
  dsimp only [t16948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33697_ok,t33698_ok,t33699_ok,t33700_ok,t33701_ok,t33702_ok]
  decide +kernel
def t16947 : CertTree := (.dual 10000 [(556,p 0x2641cc3cd1483122082),(555,p 0x2641cc3cd14830e1882),(1111,p 0x2239cc34b10830e1882)] [])
theorem t16947_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,0,5,7,6,2] [] [] t16947 = true := by
  decide +kernel
def t16946 : CertTree := (.dual 9998 [(312,p 0xb96940b49c5a4c44f1c83162882),(417,p 0xb96940b49c5a4c44f1883122082),(1250,p 0x4a5234910830e1882)] [])
theorem t16946_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,7,5,0,6,2] [] [] t16946 = true := by
  decide +kernel
def t16945 : CertTree := (.advance 9 11 t33696)
theorem t16945_ok : checkTreeNode 12 85 8 [1,0,4,0,7,3,0,5,0,6,2] [] [] t16945 = true := by
  dsimp only [t16945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33696_ok]
  decide +kernel
def t16944 : CertTree := (.advance 9 11 t33695)
theorem t16944_ok : checkTreeNode 12 85 8 [1,0,4,7,0,3,0,5,0,6,2] [] [] t16944 = true := by
  dsimp only [t16944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33695_ok]
  decide +kernel
def t16943 : CertTree := (.conflictDup 0 2 9 11)
theorem t16943_ok : checkTreeNode 12 85 8 [1,7,4,0,0,3,0,5,0,6,2] [] [] t16943 = true := by
  decide +kernel
def t16942 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t16942_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,0,5,0,6,2] [7] [] t16942 = true := by
  decide +kernel
def t16941 : CertTree := (.dual 10000 [(556,p 0x2641cc3cd1483122082),(555,p 0x2641cc3cd14830e1882),(1111,p 0x2239cc34b10830e1882)] [])
theorem t16941_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,0,5,6,7,2] [] [] t16941 = true := by
  decide +kernel
def t16940 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t16940_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,7,5,6,0,2] [] [] t16940 = true := by
  decide +kernel
def t16939 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e610728d1883122082),(1,p 0x2d4a0a1082)] [])
theorem t16939_ok : checkTreeNode 12 85 8 [1,0,4,0,7,3,0,5,6,0,2] [] [] t16939 = true := by
  decide +kernel
def t16938 : CertTree := (.conflictDup 2 4 7 9)
theorem t16938_ok : checkTreeNode 12 85 8 [1,0,4,7,0,3,0,5,6,0,2] [] [] t16938 = true := by
  decide +kernel
def t16937 : CertTree := (.conflictDup 1 3 7 9)
theorem t16937_ok : checkTreeNode 12 85 8 [1,7,4,0,0,3,0,5,6,0,2] [] [] t16937 = true := by
  decide +kernel
def t16936 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f1883162882),(1,p 0x2e5a922d482641cc3cd1483122082),(2,p 0x2e5a922d482241cc3cd1083122082),(3,p 0x5cb52488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t16936_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,0,5,6,0,2] [7] [] t16936 = true := by
  decide +kernel
def t16935 : CertTree := (.conflictDup 4 6 9 11)
theorem t16935_ok : checkTreeNode 12 85 8 [1,0,4,0,6,3,0,5,0,7,2] [] [] t16935 = true := by
  decide +kernel
def t16934 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e610728d1883122082),(1,p 0x2d4a0a1082)] [])
theorem t16934_ok : checkTreeNode 12 85 8 [1,0,4,0,6,3,0,5,7,0,2] [] [] t16934 = true := by
  decide +kernel
def t16933 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t16933_ok : checkTreeNode 12 85 8 [1,0,4,0,6,3,7,5,0,0,2] [] [] t16933 = true := by
  decide +kernel
def t16932 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t16932_ok : checkTreeNode 12 85 8 [1,0,4,7,6,3,0,5,0,0,2] [] [] t16932 = true := by
  decide +kernel
def t16931 : CertTree := (.dual 10 [(1,p 0x175cb4a0992730839468c41852082902),(2,p 0x5c94a439ce)] [])
theorem t16931_ok : checkTreeNode 12 85 8 [1,7,4,0,6,3,0,5,0,0,2] [] [] t16931 = true := by
  decide +kernel
def t16930 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t16930_ok : checkTreeNode 12 85 8 [1,0,4,0,6,3,0,5,0,0,2] [7] [] t16930 = true := by
  decide +kernel
def t16929 : CertTree := (.branch false t33690 [(1,t33691),(4,t33692),(6,t33693),(8,t33694)])
theorem t16929_ok : checkTreeNode 12 85 8 [1,0,4,6,0,3,0,5,0,7,2] [] [] t16929 = true := by
  dsimp only [t16929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33690_ok,t33691_ok,t33692_ok,t33693_ok,t33694_ok]
  decide +kernel
def t16928 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314814a3122082)] [])
theorem t16928_ok : checkTreeNode 12 85 8 [1,0,4,6,0,3,0,5,7,0,2] [] [] t16928 = true := by
  decide +kernel
def t16927 : CertTree := (.conflictDup 2 4 5 7)
theorem t16927_ok : checkTreeNode 12 85 8 [1,0,4,6,0,3,7,5,0,0,2] [] [] t16927 = true := by
  decide +kernel
def t16926 : CertTree := (.conflictDup 2 4 4 6)
theorem t16926_ok : checkTreeNode 12 85 8 [1,0,4,6,7,3,0,5,0,0,2] [] [] t16926 = true := by
  decide +kernel
def t16925 : CertTree := (.dual 10001 [(1667,p 0x5d725282241cc3462902946),(833,p 0xbae4a50448398314a)] [])
theorem t16925_ok : checkTreeNode 12 85 8 [1,7,4,6,0,3,0,5,0,0,2] [] [] t16925 = true := by
  decide +kernel
def t16924 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394818a3162882),(1,p 0x2eb96941320e61e314814a3122082),(2,p 0x175cb4a0890730f18a4122082),(3,p 0x5cb4a488e730d14a40e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t16924_ok : checkTreeNode 12 85 8 [1,0,4,6,0,3,0,5,0,0,2] [7] [] t16924 = true := by
  decide +kernel
def t16923 : CertTree := (.branch false t33684 [(3,t33685),(4,t33686),(6,t33687),(8,t33688),(9,t33689)])
theorem t16923_ok : checkTreeNode 12 85 8 [1,6,4,0,0,3,0,5,0,0,2] [] [] t16923 = true := by
  dsimp only [t16923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33684_ok,t33685_ok,t33686_ok,t33687_ok,t33688_ok,t33689_ok]
  decide +kernel
def t7862 : CertTree := (.branch false t16961 [(1,t16962),(3,t16963),(4,t16964),(6,t16965),(7,t16966)])
theorem t7862_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,0,0,5,6,2] [] [] t7862 = true := by
  dsimp only [t7862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16961_ok,t16962_ok,t16963_ok,t16964_ok,t16965_ok,t16966_ok]
  decide +kernel
def t7861 : CertTree := (.dual 10001 [(385,p 0x2e5a922d482649cc44d1883122082),(769,p 0x2e5a922d482649cc3cd1883122082),(769,p 0x5cb52478e730d10840e1882)] [])
theorem t7861_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,0,6,5,0,2] [] [] t7861 = true := by
  decide +kernel
def t7860 : CertTree := (.branch false t16955 [(1,t16956),(3,t16957),(4,t16958),(7,t16959),(9,t16960)])
theorem t7860_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,6,0,5,0,2] [] [] t7860 = true := by
  dsimp only [t7860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16955_ok,t16956_ok,t16957_ok,t16958_ok,t16959_ok,t16960_ok]
  decide +kernel
def t7859 : CertTree := (.branch false t16949 [(1,t16950),(3,t16951),(6,t16952),(7,t16953),(9,t16954)])
theorem t7859_ok : checkTreeNode 12 85 7 [1,0,4,0,6,3,0,0,5,0,2] [] [] t7859 = true := by
  dsimp only [t7859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16949_ok,t16950_ok,t16951_ok,t16952_ok,t16953_ok,t16954_ok]
  decide +kernel
def t7858 : CertTree := (.dual 16 [(1,p 0x2e5a925d324e61e394818a3122082),(1,p 0x2e5a925d320e61e314818a3122082),(1,p 0x5cb52489e39cc14a50e1882)] [])
theorem t7858_ok : checkTreeNode 12 85 7 [1,0,4,6,0,3,0,0,5,0,2] [] [] t7858 = true := by
  decide +kernel
def t7857 : CertTree := (.advance 0 2 t16948)
theorem t7857_ok : checkTreeNode 12 85 7 [1,6,4,0,0,3,0,0,5,0,2] [] [] t7857 = true := by
  dsimp only [t7857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16948_ok]
  decide +kernel
def t7856 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f1883162882),(1,p 0x5cb524ba641cc3cd1483122082),(2,p 0x5cb524ba241cc3cd1083122082),(3,p 0x172d492288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t7856_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,0,0,5,0,2] [6] [] t7856 = true := by
  decide +kernel
def t7855 : CertTree := (.branch false t16942 [(1,t16943),(3,t16944),(4,t16945),(6,t16946),(8,t16947)])
theorem t7855_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,0,5,0,6,2] [] [] t7855 = true := by
  dsimp only [t7855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16942_ok,t16943_ok,t16944_ok,t16945_ok,t16946_ok,t16947_ok]
  decide +kernel
def t7854 : CertTree := (.branch false t16936 [(1,t16937),(3,t16938),(4,t16939),(6,t16940),(9,t16941)])
theorem t7854_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,0,5,6,0,2] [] [] t7854 = true := by
  dsimp only [t7854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16936_ok,t16937_ok,t16938_ok,t16939_ok,t16940_ok,t16941_ok]
  decide +kernel
def t7853 : CertTree := (.dual 10000 [(273,p 0x2eb96940b49c5a4c4512083162882),(454,p 0x2eb96940b49c5a4c44d1883122082),(1273,p 0x2e4a5234910830e1882)] [])
theorem t7853_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,6,5,0,0,2] [] [] t7853 = true := by
  decide +kernel
def t7852 : CertTree := (.branch false t16930 [(1,t16931),(3,t16932),(6,t16933),(8,t16934),(9,t16935)])
theorem t7852_ok : checkTreeNode 12 85 7 [1,0,4,0,6,3,0,5,0,0,2] [] [] t7852 = true := by
  dsimp only [t7852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16930_ok,t16931_ok,t16932_ok,t16933_ok,t16934_ok,t16935_ok]
  decide +kernel
def t7851 : CertTree := (.branch false t16924 [(1,t16925),(4,t16926),(6,t16927),(8,t16928),(9,t16929)])
theorem t7851_ok : checkTreeNode 12 85 7 [1,0,4,6,0,3,0,5,0,0,2] [] [] t7851 = true := by
  dsimp only [t7851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16924_ok,t16925_ok,t16926_ok,t16927_ok,t16928_ok,t16929_ok]
  decide +kernel
def t7850 : CertTree := (.advance 0 2 t16923)
theorem t7850_ok : checkTreeNode 12 85 7 [1,6,4,0,0,3,0,5,0,0,2] [] [] t7850 = true := by
  dsimp only [t7850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16923_ok]
  decide +kernel
def t7849 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t7849_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,0,5,0,0,2] [6] [] t7849 = true := by
  decide +kernel
def t3017 : CertTree := (.branch false t7856 [(1,t7857),(3,t7858),(4,t7859),(6,t7860),(7,t7861),(9,t7862)])
theorem t3017_ok : checkTreeNode 12 85 6 [1,0,4,0,0,3,0,0,5,0,2] [] [] t3017 = true := by
  dsimp only [t3017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7856_ok,t7857_ok,t7858_ok,t7859_ok,t7860_ok,t7861_ok,t7862_ok]
  decide +kernel
def t3016 : CertTree := (.branch false t7849 [(1,t7850),(3,t7851),(4,t7852),(6,t7853),(8,t7854),(9,t7855)])
theorem t3016_ok : checkTreeNode 12 85 6 [1,0,4,0,0,3,0,5,0,0,2] [] [] t3016 = true := by
  dsimp only [t3016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7849_ok,t7850_ok,t7851_ok,t7852_ok,t7853_ok,t7854_ok,t7855_ok]
  decide +kernel
end Pure12L85
