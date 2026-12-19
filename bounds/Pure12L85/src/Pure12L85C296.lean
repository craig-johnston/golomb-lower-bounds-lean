import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209304 : CertTree := (.dual 10000 [(10000,p 0x2108)] [])
theorem t209304_ok : checkTreeNode 12 85 16 [1,8,5,0,3,4,15,11,6,10,2] [] [] t209304 = true := by
  decide +kernel
def t209303 : CertTree := (.conflictDup 3 5 8 11)
theorem t209303_ok : checkTreeNode 12 85 16 [1,8,5,15,3,4,0,11,6,10,2] [] [] t209303 = true := by
  decide +kernel
def t209302 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209302_ok : checkTreeNode 12 85 16 [1,8,5,0,3,4,0,11,6,10,2] [15] [] t209302 = true := by
  decide +kernel
def t209301 : CertTree := (.conflictDup 6 8 8 10)
theorem t209301_ok : checkTreeNode 12 85 16 [1,8,5,0,3,4,15,6,11,10,2] [] [] t209301 = true := by
  decide +kernel
def t209300 : CertTree := (.conflictDup 2 5 8 11)
theorem t209300_ok : checkTreeNode 12 85 16 [1,8,5,15,3,4,0,6,11,10,2] [] [] t209300 = true := by
  decide +kernel
def t209299 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209299_ok : checkTreeNode 12 85 16 [1,8,5,0,3,4,0,6,11,10,2] [15] [] t209299 = true := by
  decide +kernel
def t205255 : CertTree := (.branch false t209302 [(3,t209303),(6,t209304)])
theorem t205255_ok : checkTreeNode 12 85 15 [1,8,5,0,3,4,0,11,6,10,2] [] [] t205255 = true := by
  dsimp only [t205255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209302_ok,t209303_ok,t209304_ok]
  decide +kernel
def t205254 : CertTree := (.branch false t209299 [(3,t209300),(6,t209301)])
theorem t205254_ok : checkTreeNode 12 85 15 [1,8,5,0,3,4,0,6,11,10,2] [] [] t205254 = true := by
  dsimp only [t205254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209299_ok,t209300_ok,t209301_ok]
  decide +kernel
def t194638 : CertTree := (.conflictDup 1 3 8 11)
theorem t194638_ok : checkTreeNode 12 85 14 [1,9,12,11,3,4,0,5,13,6,2] [] [] t194638 = true := by
  decide +kernel
def t194637 : CertTree := (.conflictDup 3 6 6 8)
theorem t194637_ok : checkTreeNode 12 85 14 [1,9,12,11,3,4,13,5,0,6,2] [] [] t194637 = true := by
  decide +kernel
def t194636 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t194636_ok : checkTreeNode 12 85 14 [1,9,12,11,3,4,0,5,0,6,2] [13] [] t194636 = true := by
  decide +kernel
def t194635 : CertTree := (.conflictDup 0 3 8 11)
theorem t194635_ok : checkTreeNode 12 85 14 [1,9,11,12,3,4,0,5,13,6,2] [] [] t194635 = true := by
  decide +kernel
def t194634 : CertTree := (.conflictDup 1 3 4 7)
theorem t194634_ok : checkTreeNode 12 85 14 [1,9,11,12,3,4,13,5,0,6,2] [] [] t194634 = true := by
  decide +kernel
def t194633 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t194633_ok : checkTreeNode 12 85 14 [1,9,11,12,3,4,0,5,0,6,2] [13] [] t194633 = true := by
  decide +kernel
def t194632 : CertTree := (.dual 5 [(1,p 0x1a2906)] [])
theorem t194632_ok : checkTreeNode 12 85 14 [1,8,6,0,3,4,13,5,11,10,2] [] [] t194632 = true := by
  decide +kernel
def t194631 : CertTree := (.conflictDup 0 4 7 11)
theorem t194631_ok : checkTreeNode 12 85 14 [1,8,6,13,3,4,0,5,11,10,2] [] [] t194631 = true := by
  decide +kernel
def t194630 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194630_ok : checkTreeNode 12 85 14 [1,8,6,0,3,4,0,5,11,10,2] [13] [] t194630 = true := by
  decide +kernel
def t194629 : CertTree := (.conflictDup 4 7 8 11)
theorem t194629_ok : checkTreeNode 12 85 14 [1,10,5,0,3,4,13,9,12,6,2] [] [] t194629 = true := by
  decide +kernel
def t194628 : CertTree := (.conflictDup 3 6 8 11)
theorem t194628_ok : checkTreeNode 12 85 14 [1,10,5,13,3,4,0,9,12,6,2] [] [] t194628 = true := by
  decide +kernel
def t194627 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194627_ok : checkTreeNode 12 85 14 [1,10,5,0,3,4,0,9,12,6,2] [13] [] t194627 = true := by
  decide +kernel
def t194626 : CertTree := (.conflictDup 5 7 8 10)
theorem t194626_ok : checkTreeNode 12 85 14 [1,9,5,0,3,4,13,12,11,6,2] [] [] t194626 = true := by
  decide +kernel
def t194625 : CertTree := (.conflictDup 0 5 7 11)
theorem t194625_ok : checkTreeNode 12 85 14 [1,9,5,13,3,4,0,12,11,6,2] [] [] t194625 = true := by
  decide +kernel
def t194624 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194624_ok : checkTreeNode 12 85 14 [1,9,5,0,3,4,0,12,11,6,2] [13] [] t194624 = true := by
  decide +kernel
def t194623 : CertTree := (.conflictDup 4 7 8 11)
theorem t194623_ok : checkTreeNode 12 85 14 [1,9,5,0,3,4,13,11,12,6,2] [] [] t194623 = true := by
  decide +kernel
def t194622 : CertTree := (.conflictDup 3 6 8 11)
theorem t194622_ok : checkTreeNode 12 85 14 [1,9,5,13,3,4,0,11,12,6,2] [] [] t194622 = true := by
  decide +kernel
def t194621 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194621_ok : checkTreeNode 12 85 14 [1,9,5,0,3,4,0,11,12,6,2] [13] [] t194621 = true := by
  decide +kernel
def t194620 : CertTree := (.conflictDup 4 7 8 10)
theorem t194620_ok : checkTreeNode 12 85 14 [1,9,5,0,3,4,12,11,13,6,2] [] [] t194620 = true := by
  decide +kernel
def t194619 : CertTree := (.conflictDup 1 4 5 8)
theorem t194619_ok : checkTreeNode 12 85 14 [1,9,5,13,3,4,12,11,0,6,2] [] [] t194619 = true := by
  decide +kernel
def t194618 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194618_ok : checkTreeNode 12 85 14 [1,9,5,0,3,4,12,11,0,6,2] [13] [] t194618 = true := by
  decide +kernel
def t194617 : CertTree := (.advance 0 3 t205255)
theorem t194617_ok : checkTreeNode 12 85 14 [1,8,5,0,3,4,0,11,6,10,2] [] [] t194617 = true := by
  dsimp only [t194617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205255_ok]
  decide +kernel
def t194616 : CertTree := (.advance 0 3 t205254)
theorem t194616_ok : checkTreeNode 12 85 14 [1,8,5,0,3,4,0,6,11,10,2] [] [] t194616 = true := by
  dsimp only [t194616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205254_ok]
  decide +kernel
def t173160 : CertTree := (.conflictDup 0 3 8 11)
theorem t173160_ok : checkTreeNode 12 85 13 [1,10,9,0,3,4,0,5,12,6,2] [] [] t173160 = true := by
  decide +kernel
def t173159 : CertTree := (.conflictDup 1 3 4 7)
theorem t173159_ok : checkTreeNode 12 85 13 [1,10,9,0,3,4,12,5,0,6,2] [] [] t173159 = true := by
  decide +kernel
def t173158 : CertTree := (.conflictDup 1 3 3 6)
theorem t173158_ok : checkTreeNode 12 85 13 [1,10,9,12,3,4,0,5,0,6,2] [] [] t173158 = true := by
  decide +kernel
def t173157 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173157_ok : checkTreeNode 12 85 13 [1,10,9,0,3,4,0,5,0,6,2] [12] [] t173157 = true := by
  decide +kernel
def t173156 : CertTree := (.conflictDup 4 7 8 11)
theorem t173156_ok : checkTreeNode 12 85 13 [1,9,0,0,3,4,12,5,11,6,2] [] [] t173156 = true := by
  decide +kernel
def t173155 : CertTree := (.conflictDup 3 6 8 11)
theorem t173155_ok : checkTreeNode 12 85 13 [1,9,0,12,3,4,0,5,11,6,2] [] [] t173155 = true := by
  decide +kernel
def t173154 : CertTree := (.conflictDup 0 3 7 10)
theorem t173154_ok : checkTreeNode 12 85 13 [1,9,12,0,3,4,0,5,11,6,2] [] [] t173154 = true := by
  decide +kernel
def t173153 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t173153_ok : checkTreeNode 12 85 13 [1,9,0,0,3,4,0,5,11,6,2] [12] [] t173153 = true := by
  decide +kernel
def t173152 : CertTree := (.conflictDup 3 6 8 10)
theorem t173152_ok : checkTreeNode 12 85 13 [1,9,0,11,3,4,0,5,12,6,2] [] [] t173152 = true := by
  decide +kernel
def t173151 : CertTree := (.dual 14 [(1,p 0x172d2816938b498524a3c618830c2)] [])
theorem t173151_ok : checkTreeNode 12 85 13 [1,9,0,11,3,4,12,5,0,6,2] [] [] t173151 = true := by
  decide +kernel
def t173150 : CertTree := (.branch false t194636 [(6,t194637),(8,t194638)])
theorem t173150_ok : checkTreeNode 12 85 13 [1,9,12,11,3,4,0,5,0,6,2] [] [] t173150 = true := by
  dsimp only [t173150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194636_ok,t194637_ok,t194638_ok]
  decide +kernel
def t173149 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t173149_ok : checkTreeNode 12 85 13 [1,9,0,11,3,4,0,5,0,6,2] [12] [] t173149 = true := by
  decide +kernel
def t173148 : CertTree := (.conflictDup 1 3 8 11)
theorem t173148_ok : checkTreeNode 12 85 13 [1,9,11,0,3,4,0,5,12,6,2] [] [] t173148 = true := by
  decide +kernel
def t173147 : CertTree := (.conflictDup 0 3 5 8)
theorem t173147_ok : checkTreeNode 12 85 13 [1,9,11,0,3,4,12,5,0,6,2] [] [] t173147 = true := by
  decide +kernel
def t173146 : CertTree := (.branch false t194633 [(6,t194634),(8,t194635)])
theorem t173146_ok : checkTreeNode 12 85 13 [1,9,11,12,3,4,0,5,0,6,2] [] [] t173146 = true := by
  dsimp only [t173146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194633_ok,t194634_ok,t194635_ok]
  decide +kernel
def t173145 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173145_ok : checkTreeNode 12 85 13 [1,9,11,0,3,4,0,5,0,6,2] [12] [] t173145 = true := by
  decide +kernel
def t173144 : CertTree := (.branch false t194630 [(3,t194631),(6,t194632)])
theorem t173144_ok : checkTreeNode 12 85 13 [1,8,6,0,3,4,0,5,11,10,2] [] [] t173144 = true := by
  dsimp only [t173144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194630_ok,t194631_ok,t194632_ok]
  decide +kernel
def t173143 : CertTree := (.branch false t194627 [(3,t194628),(6,t194629)])
theorem t173143_ok : checkTreeNode 12 85 13 [1,10,5,0,3,4,0,9,12,6,2] [] [] t173143 = true := by
  dsimp only [t173143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194627_ok,t194628_ok,t194629_ok]
  decide +kernel
def t173142 : CertTree := (.conflictDup 0 3 5 7)
theorem t173142_ok : checkTreeNode 12 85 13 [1,10,5,0,3,4,12,9,0,6,2] [] [] t173142 = true := by
  decide +kernel
def t173141 : CertTree := (.conflictDup 1 3 3 5)
theorem t173141_ok : checkTreeNode 12 85 13 [1,10,5,12,3,4,0,9,0,6,2] [] [] t173141 = true := by
  decide +kernel
def t173140 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173140_ok : checkTreeNode 12 85 13 [1,10,5,0,3,4,0,9,0,6,2] [12] [] t173140 = true := by
  decide +kernel
def t173139 : CertTree := (.branch false t194624 [(3,t194625),(6,t194626)])
theorem t173139_ok : checkTreeNode 12 85 13 [1,9,5,0,3,4,0,12,11,6,2] [] [] t173139 = true := by
  dsimp only [t173139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194624_ok,t194625_ok,t194626_ok]
  decide +kernel
def t173138 : CertTree := (.conflictDup 4 7 8 11)
theorem t173138_ok : checkTreeNode 12 85 13 [1,9,5,0,3,4,12,0,11,6,2] [] [] t173138 = true := by
  decide +kernel
def t173137 : CertTree := (.conflictDup 3 6 8 11)
theorem t173137_ok : checkTreeNode 12 85 13 [1,9,5,12,3,4,0,0,11,6,2] [] [] t173137 = true := by
  decide +kernel
def t173136 : CertTree := (.dual 48 [(2,p 0x2eb92730839478c41852082902),(1,p 0x2e990730739468a41842082102),(2,p 0x2e890730739468841842082102),(3,p 0x114473982908),(1,p 0x44739c2108)] [])
theorem t173136_ok : checkTreeNode 12 85 13 [1,9,5,0,3,4,0,0,11,6,2] [12] [] t173136 = true := by
  decide +kernel
def t173135 : CertTree := (.branch false t194621 [(3,t194622),(6,t194623)])
theorem t173135_ok : checkTreeNode 12 85 13 [1,9,5,0,3,4,0,11,12,6,2] [] [] t173135 = true := by
  dsimp only [t173135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194621_ok,t194622_ok,t194623_ok]
  decide +kernel
def t173134 : CertTree := (.branch false t194618 [(3,t194619),(8,t194620)])
theorem t173134_ok : checkTreeNode 12 85 13 [1,9,5,0,3,4,12,11,0,6,2] [] [] t173134 = true := by
  dsimp only [t173134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194618_ok,t194619_ok,t194620_ok]
  decide +kernel
def t173133 : CertTree := (.conflictDup 0 3 3 5)
theorem t173133_ok : checkTreeNode 12 85 13 [1,9,5,12,3,4,0,11,0,6,2] [] [] t173133 = true := by
  decide +kernel
def t173132 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173132_ok : checkTreeNode 12 85 13 [1,9,5,0,3,4,0,11,0,6,2] [12] [] t173132 = true := by
  decide +kernel
def t173131 : CertTree := (.advance 1 3 t194617)
theorem t173131_ok : checkTreeNode 12 85 13 [1,8,5,0,3,4,0,11,6,10,2] [] [] t173131 = true := by
  dsimp only [t173131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194617_ok]
  decide +kernel
def t173130 : CertTree := (.advance 1 3 t194616)
theorem t173130_ok : checkTreeNode 12 85 13 [1,8,5,0,3,4,0,6,11,10,2] [] [] t173130 = true := by
  dsimp only [t173130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194616_ok]
  decide +kernel
def t138954 : CertTree := (.branch false t173157 [(3,t173158),(6,t173159),(8,t173160)])
theorem t138954_ok : checkTreeNode 12 85 12 [1,10,9,0,3,4,0,5,0,6,2] [] [] t138954 = true := by
  dsimp only [t138954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173157_ok,t173158_ok,t173159_ok,t173160_ok]
  decide +kernel
def t138953 : CertTree := (.branch false t173153 [(2,t173154),(3,t173155),(6,t173156)])
theorem t138953_ok : checkTreeNode 12 85 12 [1,9,0,0,3,4,0,5,11,6,2] [] [] t138953 = true := by
  dsimp only [t138953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173153_ok,t173154_ok,t173155_ok,t173156_ok]
  decide +kernel
def t138952 : CertTree := (.dual 9999 [(526,p 0x5cb4a05a4e2d261492913c618830c2),(527,p 0xb94940d24318818c2)] [])
theorem t138952_ok : checkTreeNode 12 85 12 [1,9,0,0,3,4,11,5,0,6,2] [] [] t138952 = true := by
  decide +kernel
def t138951 : CertTree := (.branch false t173149 [(2,t173150),(6,t173151),(8,t173152)])
theorem t138951_ok : checkTreeNode 12 85 12 [1,9,0,11,3,4,0,5,0,6,2] [] [] t138951 = true := by
  dsimp only [t138951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173149_ok,t173150_ok,t173151_ok,t173152_ok]
  decide +kernel
def t138950 : CertTree := (.branch false t173145 [(3,t173146),(6,t173147),(8,t173148)])
theorem t138950_ok : checkTreeNode 12 85 12 [1,9,11,0,3,4,0,5,0,6,2] [] [] t138950 = true := by
  dsimp only [t138950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173145_ok,t173146_ok,t173147_ok,t173148_ok]
  decide +kernel
def t138949 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138949_ok : checkTreeNode 12 85 12 [1,9,0,0,3,4,0,5,0,6,2] [11] [] t138949 = true := by
  decide +kernel
def t138948 : CertTree := (.advance 9 11 t173144)
theorem t138948_ok : checkTreeNode 12 85 12 [1,8,6,0,3,4,0,5,11,10,2] [] [] t138948 = true := by
  dsimp only [t138948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173144_ok]
  decide +kernel
def t138947 : CertTree := (.conflictDup 0 3 5 7)
theorem t138947_ok : checkTreeNode 12 85 12 [1,8,6,0,3,4,11,5,0,10,2] [] [] t138947 = true := by
  decide +kernel
def t138946 : CertTree := (.conflictDup 1 3 3 5)
theorem t138946_ok : checkTreeNode 12 85 12 [1,8,6,11,3,4,0,5,0,10,2] [] [] t138946 = true := by
  decide +kernel
def t138945 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t138945_ok : checkTreeNode 12 85 12 [1,8,6,0,3,4,0,5,0,10,2] [11] [] t138945 = true := by
  decide +kernel
def t138944 : CertTree := (.conflictDup 5 7 8 10)
theorem t138944_ok : checkTreeNode 12 85 12 [1,0,5,0,3,4,11,10,9,6,2] [] [] t138944 = true := by
  decide +kernel
def t138943 : CertTree := (.conflictDup 2 5 7 9)
theorem t138943_ok : checkTreeNode 12 85 12 [1,0,5,11,3,4,0,10,9,6,2] [] [] t138943 = true := by
  decide +kernel
def t138942 : CertTree := (.conflictDup 0 3 8 11)
theorem t138942_ok : checkTreeNode 12 85 12 [1,11,5,0,3,4,0,10,9,6,2] [] [] t138942 = true := by
  decide +kernel
def t138941 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t138941_ok : checkTreeNode 12 85 12 [1,0,5,0,3,4,0,10,9,6,2] [11] [] t138941 = true := by
  decide +kernel
def t138940 : CertTree := (.conflictDup 4 7 8 11)
theorem t138940_ok : checkTreeNode 12 85 12 [1,0,5,0,3,4,11,9,10,6,2] [] [] t138940 = true := by
  decide +kernel
def t138939 : CertTree := (.conflictDup 3 6 8 11)
theorem t138939_ok : checkTreeNode 12 85 12 [1,0,5,11,3,4,0,9,10,6,2] [] [] t138939 = true := by
  decide +kernel
def t138938 : CertTree := (.conflictDup 1 3 8 10)
theorem t138938_ok : checkTreeNode 12 85 12 [1,11,5,0,3,4,0,9,10,6,2] [] [] t138938 = true := by
  decide +kernel
def t138937 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t138937_ok : checkTreeNode 12 85 12 [1,0,5,0,3,4,0,9,10,6,2] [11] [] t138937 = true := by
  decide +kernel
def t138936 : CertTree := (.conflictDup 6 8 8 11)
theorem t138936_ok : checkTreeNode 12 85 12 [1,0,5,0,3,4,10,9,11,6,2] [] [] t138936 = true := by
  decide +kernel
def t138935 : CertTree := (.conflictDup 2 5 6 8)
theorem t138935_ok : checkTreeNode 12 85 12 [1,0,5,11,3,4,10,9,0,6,2] [] [] t138935 = true := by
  decide +kernel
def t138934 : CertTree := (.conflictDup 0 3 4 7)
theorem t138934_ok : checkTreeNode 12 85 12 [1,11,5,0,3,4,10,9,0,6,2] [] [] t138934 = true := by
  decide +kernel
def t138933 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t138933_ok : checkTreeNode 12 85 12 [1,0,5,0,3,4,10,9,0,6,2] [11] [] t138933 = true := by
  decide +kernel
def t138932 : CertTree := (.branch false t173140 [(3,t173141),(6,t173142),(8,t173143)])
theorem t138932_ok : checkTreeNode 12 85 12 [1,10,5,0,3,4,0,9,0,6,2] [] [] t138932 = true := by
  dsimp only [t138932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173140_ok,t173141_ok,t173142_ok,t173143_ok]
  decide +kernel
def t138931 : CertTree := (.branch false t173136 [(3,t173137),(6,t173138),(7,t173139)])
theorem t138931_ok : checkTreeNode 12 85 12 [1,9,5,0,3,4,0,0,11,6,2] [] [] t138931 = true := by
  dsimp only [t138931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173136_ok,t173137_ok,t173138_ok,t173139_ok]
  decide +kernel
def t138930 : CertTree := (.branch false t173132 [(3,t173133),(6,t173134),(8,t173135)])
theorem t138930_ok : checkTreeNode 12 85 12 [1,9,5,0,3,4,0,11,0,6,2] [] [] t138930 = true := by
  dsimp only [t138930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173132_ok,t173133_ok,t173134_ok,t173135_ok]
  decide +kernel
def t138929 : CertTree := (.conflictDup 0 3 5 7)
theorem t138929_ok : checkTreeNode 12 85 12 [1,9,5,0,3,4,11,0,0,6,2] [] [] t138929 = true := by
  decide +kernel
def t138928 : CertTree := (.conflictDup 1 3 3 5)
theorem t138928_ok : checkTreeNode 12 85 12 [1,9,5,11,3,4,0,0,0,6,2] [] [] t138928 = true := by
  decide +kernel
def t138927 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t138927_ok : checkTreeNode 12 85 12 [1,9,5,0,3,4,0,0,0,6,2] [11] [] t138927 = true := by
  decide +kernel
def t138926 : CertTree := (.conflictDup 5 7 7 9)
theorem t138926_ok : checkTreeNode 12 85 12 [1,0,5,0,3,4,11,9,6,8,2] [] [] t138926 = true := by
  decide +kernel
def t138925 : CertTree := (.conflictDup 2 4 8 11)
theorem t138925_ok : checkTreeNode 12 85 12 [1,0,5,11,3,4,0,9,6,8,2] [] [] t138925 = true := by
  decide +kernel
def t138924 : CertTree := (.conflictDup 1 3 8 11)
theorem t138924_ok : checkTreeNode 12 85 12 [1,11,5,0,3,4,0,9,6,8,2] [] [] t138924 = true := by
  decide +kernel
def t138923 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t138923_ok : checkTreeNode 12 85 12 [1,0,5,0,3,4,0,9,6,8,2] [11] [] t138923 = true := by
  decide +kernel
def t138922 : CertTree := (.advance 9 11 t173131)
theorem t138922_ok : checkTreeNode 12 85 12 [1,8,5,0,3,4,0,11,6,10,2] [] [] t138922 = true := by
  dsimp only [t138922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173131_ok]
  decide +kernel
def t138921 : CertTree := (.conflictDup 4 7 8 11)
theorem t138921_ok : checkTreeNode 12 85 12 [1,8,5,0,3,4,11,0,6,10,2] [] [] t138921 = true := by
  decide +kernel
def t138920 : CertTree := (.conflictDup 3 6 8 11)
theorem t138920_ok : checkTreeNode 12 85 12 [1,8,5,11,3,4,0,0,6,10,2] [] [] t138920 = true := by
  decide +kernel
def t138919 : CertTree := (.dual 48 [(2,p 0x2eb92730839478c41852082902),(1,p 0x2e990730739468a41842082102),(2,p 0x2e890730739468841842082102),(3,p 0x114473982908),(1,p 0x44739c2108)] [])
theorem t138919_ok : checkTreeNode 12 85 12 [1,8,5,0,3,4,0,0,6,10,2] [11] [] t138919 = true := by
  decide +kernel
def t138918 : CertTree := (.conflictDup 1 3 9 11)
theorem t138918_ok : checkTreeNode 12 85 12 [1,8,5,0,3,4,0,10,6,11,2] [] [] t138918 = true := by
  decide +kernel
def t138917 : CertTree := (.dual 10000 [(769,p 0xb96a48b52078c41862083102),(2693,p 0x5a94)] [])
theorem t138917_ok : checkTreeNode 12 85 12 [1,8,5,0,3,4,11,10,6,0,2] [] [] t138917 = true := by
  decide +kernel
def t138916 : CertTree := (.conflictDup 2 4 7 9)
theorem t138916_ok : checkTreeNode 12 85 12 [1,8,5,11,3,4,0,10,6,0,2] [] [] t138916 = true := by
  decide +kernel
def t138915 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t138915_ok : checkTreeNode 12 85 12 [1,8,5,0,3,4,0,10,6,0,2] [11] [] t138915 = true := by
  decide +kernel
def t138914 : CertTree := (.advance 9 11 t173130)
theorem t138914_ok : checkTreeNode 12 85 12 [1,8,5,0,3,4,0,6,11,10,2] [] [] t138914 = true := by
  dsimp only [t138914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173130_ok]
  decide +kernel
def t138913 : CertTree := (.dual 5004 [(278,p 0x2e5a502d2716930b49489041872083902),(833,p 0x4a52)] [])
theorem t138913_ok : checkTreeNode 12 85 12 [1,8,5,0,3,4,11,6,0,10,2] [] [] t138913 = true := by
  decide +kernel
def t138912 : CertTree := (.conflictDup 0 3 3 5)
theorem t138912_ok : checkTreeNode 12 85 12 [1,8,5,11,3,4,0,6,0,10,2] [] [] t138912 = true := by
  decide +kernel
def t138911 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t138911_ok : checkTreeNode 12 85 12 [1,8,5,0,3,4,0,6,0,10,2] [11] [] t138911 = true := by
  decide +kernel
def t138910 : CertTree := (.conflictDup 1 3 9 11)
theorem t138910_ok : checkTreeNode 12 85 12 [1,8,5,0,3,4,0,6,10,11,2] [] [] t138910 = true := by
  decide +kernel
def t138909 : CertTree := (.dual 10000 [(769,p 0xb96a48b52078c41862083102),(2693,p 0x5a94)] [])
theorem t138909_ok : checkTreeNode 12 85 12 [1,8,5,0,3,4,11,6,10,0,2] [] [] t138909 = true := by
  decide +kernel
def t138908 : CertTree := (.conflictDup 2 4 7 9)
theorem t138908_ok : checkTreeNode 12 85 12 [1,8,5,11,3,4,0,6,10,0,2] [] [] t138908 = true := by
  decide +kernel
def t138907 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t138907_ok : checkTreeNode 12 85 12 [1,8,5,0,3,4,0,6,10,0,2] [11] [] t138907 = true := by
  decide +kernel
def t100184 : CertTree := (.dual 10001 [(588,p 0x1320e610728d18830e1882),(588,p 0x1120e60e728d18830e1882),(589,p 0x1120e60e728d14830e1882)] [])
theorem t100184_ok : checkTreeNode 12 85 11 [1,0,9,0,3,4,0,5,10,6,2] [] [] t100184 = true := by
  decide +kernel
def t100183 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692911c831a3082)] [])
theorem t100183_ok : checkTreeNode 12 85 11 [1,0,9,0,3,4,10,5,0,6,2] [] [] t100183 = true := by
  decide +kernel
def t100182 : CertTree := (.dual 10000 [(208,p 0x5cb4a0b92730939441c820e31a3082),(105,p 0x5cb4a0992730839441c81ce31a3082),(1145,p 0x172d282241cc1ce5122082)] [])
theorem t100182_ok : checkTreeNode 12 85 11 [1,0,9,10,3,4,0,5,0,6,2] [] [] t100182 = true := by
  decide +kernel
def t100181 : CertTree := (.advance 0 2 t138954)
theorem t100181_ok : checkTreeNode 12 85 11 [1,10,9,0,3,4,0,5,0,6,2] [] [] t100181 = true := by
  dsimp only [t100181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138954_ok]
  decide +kernel
def t100180 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t100180_ok : checkTreeNode 12 85 11 [1,0,9,0,3,4,0,5,0,6,2] [10] [] t100180 = true := by
  decide +kernel
def t100179 : CertTree := (.branch false t138949 [(2,t138950),(3,t138951),(6,t138952),(8,t138953)])
theorem t100179_ok : checkTreeNode 12 85 11 [1,9,0,0,3,4,0,5,0,6,2] [] [] t100179 = true := by
  dsimp only [t100179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138949_ok,t138950_ok,t138951_ok,t138952_ok,t138953_ok]
  decide +kernel
def t100178 : CertTree := (.dual 10003 [(1429,p 0x1320e610728d2c318818c2),(2857,p 0x1218c6)] [])
theorem t100178_ok : checkTreeNode 12 85 11 [1,8,0,0,3,4,0,5,6,10,2] [] [] t100178 = true := by
  decide +kernel
def t100177 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t100177_ok : checkTreeNode 12 85 11 [1,8,0,0,3,4,10,5,6,0,2] [] [] t100177 = true := by
  decide +kernel
def t100176 : CertTree := (.dual 12 [(1,p 0xb96a48b520a92730939441c834618830c2)] [])
theorem t100176_ok : checkTreeNode 12 85 11 [1,8,0,10,3,4,0,5,6,0,2] [] [] t100176 = true := by
  decide +kernel
def t100175 : CertTree := (.dual 10001 [(299,p 0xb96a48b520b96730b39488c41862083102),(447,p 0xb96a48b520a92730939478c41862083102),(3284,p 0x5294)] [])
theorem t100175_ok : checkTreeNode 12 85 11 [1,8,10,0,3,4,0,5,6,0,2] [] [] t100175 = true := by
  decide +kernel
def t100174 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t100174_ok : checkTreeNode 12 85 11 [1,8,0,0,3,4,0,5,6,0,2] [10] [] t100174 = true := by
  decide +kernel
def t100173 : CertTree := (.branch false t138945 [(3,t138946),(6,t138947),(8,t138948)])
theorem t100173_ok : checkTreeNode 12 85 11 [1,8,6,0,3,4,0,5,0,10,2] [] [] t100173 = true := by
  dsimp only [t100173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138945_ok,t138946_ok,t138947_ok,t138948_ok]
  decide +kernel
def t100172 : CertTree := (.conflictDup 0 3 7 9)
theorem t100172_ok : checkTreeNode 12 85 11 [1,8,6,0,3,4,0,5,10,0,2] [] [] t100172 = true := by
  decide +kernel
def t100171 : CertTree := (.conflictDup 0 3 6 8)
theorem t100171_ok : checkTreeNode 12 85 11 [1,8,6,0,3,4,10,5,0,0,2] [] [] t100171 = true := by
  decide +kernel
def t100170 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t100170_ok : checkTreeNode 12 85 11 [1,8,6,10,3,4,0,5,0,0,2] [] [] t100170 = true := by
  decide +kernel
def t100169 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t100169_ok : checkTreeNode 12 85 11 [1,8,6,0,3,4,0,5,0,0,2] [10] [] t100169 = true := by
  decide +kernel
def t100168 : CertTree := (.branch false t138941 [(1,t138942),(3,t138943),(6,t138944)])
theorem t100168_ok : checkTreeNode 12 85 11 [1,0,5,0,3,4,0,10,9,6,2] [] [] t100168 = true := by
  dsimp only [t100168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138941_ok,t138942_ok,t138943_ok,t138944_ok]
  decide +kernel
def t100167 : CertTree := (.conflictDup 4 7 8 11)
theorem t100167_ok : checkTreeNode 12 85 11 [1,0,5,0,3,4,10,0,9,6,2] [] [] t100167 = true := by
  decide +kernel
def t100166 : CertTree := (.conflictDup 3 6 8 11)
theorem t100166_ok : checkTreeNode 12 85 11 [1,0,5,10,3,4,0,0,9,6,2] [] [] t100166 = true := by
  decide +kernel
def t100165 : CertTree := (.conflictDup 1 3 8 10)
theorem t100165_ok : checkTreeNode 12 85 11 [1,10,5,0,3,4,0,0,9,6,2] [] [] t100165 = true := by
  decide +kernel
def t100164 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t100164_ok : checkTreeNode 12 85 11 [1,0,5,0,3,4,0,0,9,6,2] [10] [] t100164 = true := by
  decide +kernel
def t100163 : CertTree := (.branch false t138937 [(1,t138938),(3,t138939),(6,t138940)])
theorem t100163_ok : checkTreeNode 12 85 11 [1,0,5,0,3,4,0,9,10,6,2] [] [] t100163 = true := by
  dsimp only [t100163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138937_ok,t138938_ok,t138939_ok,t138940_ok]
  decide +kernel
def t100162 : CertTree := (.branch false t138933 [(1,t138934),(3,t138935),(8,t138936)])
theorem t100162_ok : checkTreeNode 12 85 11 [1,0,5,0,3,4,10,9,0,6,2] [] [] t100162 = true := by
  dsimp only [t100162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138933_ok,t138934_ok,t138935_ok,t138936_ok]
  decide +kernel
def t100161 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t100161_ok : checkTreeNode 12 85 11 [1,0,5,10,3,4,0,9,0,6,2] [] [] t100161 = true := by
  decide +kernel
def t100160 : CertTree := (.advance 0 2 t138932)
theorem t100160_ok : checkTreeNode 12 85 11 [1,10,5,0,3,4,0,9,0,6,2] [] [] t100160 = true := by
  dsimp only [t100160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138932_ok]
  decide +kernel
def t100159 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t100159_ok : checkTreeNode 12 85 11 [1,0,5,0,3,4,0,9,0,6,2] [10] [] t100159 = true := by
  decide +kernel
def t100158 : CertTree := (.conflictDup 4 7 8 10)
theorem t100158_ok : checkTreeNode 12 85 11 [1,0,5,0,3,4,9,0,10,6,2] [] [] t100158 = true := by
  decide +kernel
def t100157 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692911c831a3082)] [])
theorem t100157_ok : checkTreeNode 12 85 11 [1,0,5,0,3,4,9,10,0,6,2] [] [] t100157 = true := by
  decide +kernel
def t100156 : CertTree := (.conflictDup 3 5 5 7)
theorem t100156_ok : checkTreeNode 12 85 11 [1,0,5,10,3,4,9,0,0,6,2] [] [] t100156 = true := by
  decide +kernel
def t100155 : CertTree := (.conflictDup 0 3 4 7)
theorem t100155_ok : checkTreeNode 12 85 11 [1,10,5,0,3,4,9,0,0,6,2] [] [] t100155 = true := by
  decide +kernel
def t100154 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t100154_ok : checkTreeNode 12 85 11 [1,0,5,0,3,4,9,0,0,6,2] [10] [] t100154 = true := by
  decide +kernel
def t100153 : CertTree := (.branch false t138927 [(3,t138928),(6,t138929),(7,t138930),(8,t138931)])
theorem t100153_ok : checkTreeNode 12 85 11 [1,9,5,0,3,4,0,0,0,6,2] [] [] t100153 = true := by
  dsimp only [t100153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138927_ok,t138928_ok,t138929_ok,t138930_ok,t138931_ok]
  decide +kernel
def t100152 : CertTree := (.branch false t138923 [(1,t138924),(3,t138925),(6,t138926)])
theorem t100152_ok : checkTreeNode 12 85 11 [1,0,5,0,3,4,0,9,6,8,2] [] [] t100152 = true := by
  dsimp only [t100152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138923_ok,t138924_ok,t138925_ok,t138926_ok]
  decide +kernel
def t100151 : CertTree := (.conflictDup 4 7 8 11)
theorem t100151_ok : checkTreeNode 12 85 11 [1,0,5,0,3,4,10,8,6,9,2] [] [] t100151 = true := by
  decide +kernel
def t100150 : CertTree := (.conflictDup 3 6 8 11)
theorem t100150_ok : checkTreeNode 12 85 11 [1,0,5,10,3,4,0,8,6,9,2] [] [] t100150 = true := by
  decide +kernel
def t100149 : CertTree := (.conflictDup 0 2 9 11)
theorem t100149_ok : checkTreeNode 12 85 11 [1,10,5,0,3,4,0,8,6,9,2] [] [] t100149 = true := by
  decide +kernel
def t100148 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t100148_ok : checkTreeNode 12 85 11 [1,0,5,0,3,4,0,8,6,9,2] [10] [] t100148 = true := by
  decide +kernel
def t100147 : CertTree := (.branch false t138919 [(3,t138920),(6,t138921),(7,t138922)])
theorem t100147_ok : checkTreeNode 12 85 11 [1,8,5,0,3,4,0,0,6,10,2] [] [] t100147 = true := by
  dsimp only [t100147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138919_ok,t138920_ok,t138921_ok,t138922_ok]
  decide +kernel
def t100146 : CertTree := (.branch false t138915 [(3,t138916),(6,t138917),(9,t138918)])
theorem t100146_ok : checkTreeNode 12 85 11 [1,8,5,0,3,4,0,10,6,0,2] [] [] t100146 = true := by
  dsimp only [t100146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138915_ok,t138916_ok,t138917_ok,t138918_ok]
  decide +kernel
def t100145 : CertTree := (.conflictDup 0 3 5 7)
theorem t100145_ok : checkTreeNode 12 85 11 [1,8,5,0,3,4,10,0,6,0,2] [] [] t100145 = true := by
  decide +kernel
def t100144 : CertTree := (.conflictDup 1 3 3 5)
theorem t100144_ok : checkTreeNode 12 85 11 [1,8,5,10,3,4,0,0,6,0,2] [] [] t100144 = true := by
  decide +kernel
def t100143 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t100143_ok : checkTreeNode 12 85 11 [1,8,5,0,3,4,0,0,6,0,2] [10] [] t100143 = true := by
  decide +kernel
def t100142 : CertTree := (.conflictDup 4 7 8 10)
theorem t100142_ok : checkTreeNode 12 85 11 [1,0,5,0,3,4,10,6,8,9,2] [] [] t100142 = true := by
  decide +kernel
def t100141 : CertTree := (.conflictDup 3 6 8 10)
theorem t100141_ok : checkTreeNode 12 85 11 [1,0,5,10,3,4,0,6,8,9,2] [] [] t100141 = true := by
  decide +kernel
def t100140 : CertTree := (.conflictDup 0 2 9 11)
theorem t100140_ok : checkTreeNode 12 85 11 [1,10,5,0,3,4,0,6,8,9,2] [] [] t100140 = true := by
  decide +kernel
def t100139 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t100139_ok : checkTreeNode 12 85 11 [1,0,5,0,3,4,0,6,8,9,2] [10] [] t100139 = true := by
  decide +kernel
def t100138 : CertTree := (.branch false t138911 [(3,t138912),(6,t138913),(8,t138914)])
theorem t100138_ok : checkTreeNode 12 85 11 [1,8,5,0,3,4,0,6,0,10,2] [] [] t100138 = true := by
  dsimp only [t100138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138911_ok,t138912_ok,t138913_ok,t138914_ok]
  decide +kernel
def t100137 : CertTree := (.branch false t138907 [(3,t138908),(6,t138909),(9,t138910)])
theorem t100137_ok : checkTreeNode 12 85 11 [1,8,5,0,3,4,0,6,10,0,2] [] [] t100137 = true := by
  dsimp only [t100137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138907_ok,t138908_ok,t138909_ok,t138910_ok]
  decide +kernel
def t100136 : CertTree := (.conflictDup 0 3 5 7)
theorem t100136_ok : checkTreeNode 12 85 11 [1,8,5,0,3,4,10,6,0,0,2] [] [] t100136 = true := by
  decide +kernel
def t100135 : CertTree := (.conflictDup 1 3 3 5)
theorem t100135_ok : checkTreeNode 12 85 11 [1,8,5,10,3,4,0,6,0,0,2] [] [] t100135 = true := by
  decide +kernel
def t100134 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t100134_ok : checkTreeNode 12 85 11 [1,8,5,0,3,4,0,6,0,0,2] [10] [] t100134 = true := by
  decide +kernel
def t62240 : CertTree := (.dual 5 [(1,p 0x2241cc1ce51a58e1882)] [])
theorem t62240_ok : checkTreeNode 12 85 10 [1,0,0,0,3,4,0,5,9,6,2] [] [] t62240 = true := by
  decide +kernel
def t62239 : CertTree := (.dual 9998 [(294,p 0xb96940b49c524c29252279a3082),(294,p 0xb96940a49c4a4c25251e69a3082),(588,p 0x1725281a38e1882),(883,p 0x94a438a1082)] [])
theorem t62239_ok : checkTreeNode 12 85 10 [1,0,0,0,3,4,9,5,0,6,2] [] [] t62239 = true := by
  decide +kernel
def t62238 : CertTree := (.dual 9998 [(625,p 0xb96941724e612728839069a3082),(312,p 0x5cb4a0890730839458e1882),(938,p 0x94a438a1082),(312,p 0x25290a1082)] [])
theorem t62238_ok : checkTreeNode 12 85 10 [1,0,0,9,3,4,0,5,0,6,2] [] [] t62238 = true := by
  decide +kernel
def t62237 : CertTree := (.branch false t100180 [(1,t100181),(3,t100182),(6,t100183),(8,t100184)])
theorem t62237_ok : checkTreeNode 12 85 10 [1,0,9,0,3,4,0,5,0,6,2] [] [] t62237 = true := by
  dsimp only [t62237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100180_ok,t100181_ok,t100182_ok,t100183_ok,t100184_ok]
  decide +kernel
def t62236 : CertTree := (.advance 0 2 t100179)
theorem t62236_ok : checkTreeNode 12 85 10 [1,9,0,0,3,4,0,5,0,6,2] [] [] t62236 = true := by
  dsimp only [t62236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100179_ok]
  decide +kernel
def t62235 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t62235_ok : checkTreeNode 12 85 10 [1,0,0,0,3,4,0,5,0,6,2] [9] [] t62235 = true := by
  decide +kernel
def t62234 : CertTree := (.branch false t100174 [(2,t100175),(3,t100176),(6,t100177),(9,t100178)])
theorem t62234_ok : checkTreeNode 12 85 10 [1,8,0,0,3,4,0,5,6,0,2] [] [] t62234 = true := by
  dsimp only [t62234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100174_ok,t100175_ok,t100176_ok,t100177_ok,t100178_ok]
  decide +kernel
def t62233 : CertTree := (.dual 10002 [(1667,p 0x1120e610728d18830e1882),(1666,p 0xa1082)] [])
theorem t62233_ok : checkTreeNode 12 85 10 [1,0,6,0,3,4,0,5,9,8,2] [] [] t62233 = true := by
  decide +kernel
def t62232 : CertTree := (.dual 2501 [(139,p 0x5cb4a05a4e2d261292911c83162882),(347,p 0x14948910830e1882)] [])
theorem t62232_ok : checkTreeNode 12 85 10 [1,0,6,0,3,4,9,5,0,8,2] [] [] t62232 = true := by
  decide +kernel
def t62231 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t62231_ok : checkTreeNode 12 85 10 [1,0,6,9,3,4,0,5,0,8,2] [] [] t62231 = true := by
  decide +kernel
def t62230 : CertTree := (.conflictDup 0 2 9 11)
theorem t62230_ok : checkTreeNode 12 85 10 [1,9,6,0,3,4,0,5,0,8,2] [] [] t62230 = true := by
  decide +kernel
def t62229 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t62229_ok : checkTreeNode 12 85 10 [1,0,6,0,3,4,0,5,0,8,2] [9] [] t62229 = true := by
  decide +kernel
def t62228 : CertTree := (.dual 10002 [(1667,p 0x1120e610728d18830e1882),(1666,p 0xa1082)] [])
theorem t62228_ok : checkTreeNode 12 85 10 [1,0,6,0,3,4,0,5,8,9,2] [] [] t62228 = true := by
  decide +kernel
def t62227 : CertTree := (.conflictDup 5 7 7 9)
theorem t62227_ok : checkTreeNode 12 85 10 [1,0,6,0,3,4,9,5,8,0,2] [] [] t62227 = true := by
  decide +kernel
def t62226 : CertTree := (.dual 48 [(2,p 0x5cb5245a905c939841ca1ce4162882),(1,p 0x2e5a922d482641cc1ce5122082),(2,p 0x2e5a922d482241cc1ce5122082),(3,p 0xb96a4911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t62226_ok : checkTreeNode 12 85 10 [1,0,6,9,3,4,0,5,8,0,2] [] [] t62226 = true := by
  decide +kernel
def t62225 : CertTree := (.dual 10001 [(857,p 0xb96a48b520992730939468c41852082902),(286,p 0x2e5a922d482649cc20e51a2906),(3143,p 0x5294)] [])
theorem t62225_ok : checkTreeNode 12 85 10 [1,9,6,0,3,4,0,5,8,0,2] [] [] t62225 = true := by
  decide +kernel
def t62224 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t62224_ok : checkTreeNode 12 85 10 [1,0,6,0,3,4,0,5,8,0,2] [9] [] t62224 = true := by
  decide +kernel
def t62223 : CertTree := (.branch false t100169 [(3,t100170),(6,t100171),(8,t100172),(9,t100173)])
theorem t62223_ok : checkTreeNode 12 85 10 [1,8,6,0,3,4,0,5,0,0,2] [] [] t62223 = true := by
  dsimp only [t62223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100169_ok,t100170_ok,t100171_ok,t100172_ok,t100173_ok]
  decide +kernel
def t62222 : CertTree := (.branch false t100164 [(1,t100165),(3,t100166),(6,t100167),(7,t100168)])
theorem t62222_ok : checkTreeNode 12 85 10 [1,0,5,0,3,4,0,0,9,6,2] [] [] t62222 = true := by
  dsimp only [t62222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100164_ok,t100165_ok,t100166_ok,t100167_ok,t100168_ok]
  decide +kernel
def t62221 : CertTree := (.branch false t100159 [(1,t100160),(3,t100161),(6,t100162),(8,t100163)])
theorem t62221_ok : checkTreeNode 12 85 10 [1,0,5,0,3,4,0,9,0,6,2] [] [] t62221 = true := by
  dsimp only [t62221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100159_ok,t100160_ok,t100161_ok,t100162_ok,t100163_ok]
  decide +kernel
def t62220 : CertTree := (.branch false t100154 [(1,t100155),(3,t100156),(7,t100157),(8,t100158)])
theorem t62220_ok : checkTreeNode 12 85 10 [1,0,5,0,3,4,9,0,0,6,2] [] [] t62220 = true := by
  dsimp only [t62220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100154_ok,t100155_ok,t100156_ok,t100157_ok,t100158_ok]
  decide +kernel
def t62219 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t62219_ok : checkTreeNode 12 85 10 [1,0,5,9,3,4,0,0,0,6,2] [] [] t62219 = true := by
  decide +kernel
def t62218 : CertTree := (.advance 0 2 t100153)
theorem t62218_ok : checkTreeNode 12 85 10 [1,9,5,0,3,4,0,0,0,6,2] [] [] t62218 = true := by
  dsimp only [t62218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100153_ok]
  decide +kernel
def t62217 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t62217_ok : checkTreeNode 12 85 10 [1,0,5,0,3,4,0,0,0,6,2] [9] [] t62217 = true := by
  decide +kernel
def t62216 : CertTree := (.advance 9 11 t100152)
theorem t62216_ok : checkTreeNode 12 85 10 [1,0,5,0,3,4,0,9,6,8,2] [] [] t62216 = true := by
  dsimp only [t62216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100152_ok]
  decide +kernel
def t62215 : CertTree := (.conflictDup 4 7 8 11)
theorem t62215_ok : checkTreeNode 12 85 10 [1,0,5,0,3,4,9,0,6,8,2] [] [] t62215 = true := by
  decide +kernel
def t62214 : CertTree := (.conflictDup 3 6 8 11)
theorem t62214_ok : checkTreeNode 12 85 10 [1,0,5,9,3,4,0,0,6,8,2] [] [] t62214 = true := by
  decide +kernel
def t62213 : CertTree := (.conflictDup 0 2 9 11)
theorem t62213_ok : checkTreeNode 12 85 10 [1,9,5,0,3,4,0,0,6,8,2] [] [] t62213 = true := by
  decide +kernel
def t62212 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t62212_ok : checkTreeNode 12 85 10 [1,0,5,0,3,4,0,0,6,8,2] [9] [] t62212 = true := by
  decide +kernel
def t62211 : CertTree := (.branch false t100148 [(1,t100149),(3,t100150),(6,t100151)])
theorem t62211_ok : checkTreeNode 12 85 10 [1,0,5,0,3,4,0,8,6,9,2] [] [] t62211 = true := by
  dsimp only [t62211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100148_ok,t100149_ok,t100150_ok,t100151_ok]
  decide +kernel
def t62210 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f1883162882),(1,p 0x172d4916a40d1483122082),(2,p 0x172d4916a40d1083122082),(3,p 0x2e5a9214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t62210_ok : checkTreeNode 12 85 10 [1,0,5,0,3,4,9,8,6,0,2] [] [] t62210 = true := by
  decide +kernel
def t62209 : CertTree := (.conflictDup 2 4 7 9)
theorem t62209_ok : checkTreeNode 12 85 10 [1,0,5,9,3,4,0,8,6,0,2] [] [] t62209 = true := by
  decide +kernel
def t62208 : CertTree := (.conflictDup 1 3 7 9)
theorem t62208_ok : checkTreeNode 12 85 10 [1,9,5,0,3,4,0,8,6,0,2] [] [] t62208 = true := by
  decide +kernel
def t62207 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t62207_ok : checkTreeNode 12 85 10 [1,0,5,0,3,4,0,8,6,0,2] [9] [] t62207 = true := by
  decide +kernel
def t62206 : CertTree := (.branch false t100143 [(3,t100144),(6,t100145),(7,t100146),(9,t100147)])
theorem t62206_ok : checkTreeNode 12 85 10 [1,8,5,0,3,4,0,0,6,0,2] [] [] t62206 = true := by
  dsimp only [t62206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100143_ok,t100144_ok,t100145_ok,t100146_ok,t100147_ok]
  decide +kernel
def t62205 : CertTree := (.dual 10002 [(1667,p 0x1120e610728d18830e1882),(1666,p 0xa1082)] [])
theorem t62205_ok : checkTreeNode 12 85 10 [1,0,5,0,3,4,0,6,9,8,2] [] [] t62205 = true := by
  decide +kernel
def t62204 : CertTree := (.dual 10006 [(455,p 0x5cb4a05a4e2d2616929120831a3082),(454,p 0x16948910830e1882),(909,p 0x14948910830e1882)] [])
theorem t62204_ok : checkTreeNode 12 85 10 [1,0,5,0,3,4,9,6,0,8,2] [] [] t62204 = true := by
  decide +kernel
def t62203 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t62203_ok : checkTreeNode 12 85 10 [1,0,5,9,3,4,0,6,0,8,2] [] [] t62203 = true := by
  decide +kernel
def t62202 : CertTree := (.conflictDup 0 2 9 11)
theorem t62202_ok : checkTreeNode 12 85 10 [1,9,5,0,3,4,0,6,0,8,2] [] [] t62202 = true := by
  decide +kernel
def t62201 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t62201_ok : checkTreeNode 12 85 10 [1,0,5,0,3,4,0,6,0,8,2] [9] [] t62201 = true := by
  decide +kernel
def t62200 : CertTree := (.branch false t100139 [(1,t100140),(3,t100141),(6,t100142)])
theorem t62200_ok : checkTreeNode 12 85 10 [1,0,5,0,3,4,0,6,8,9,2] [] [] t62200 = true := by
  dsimp only [t62200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100139_ok,t100140_ok,t100141_ok,t100142_ok]
  decide +kernel
def t62199 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f1883162882),(1,p 0x172d4916a40d1483122082),(2,p 0x172d4916a40d1083122082),(3,p 0x2e5a9214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t62199_ok : checkTreeNode 12 85 10 [1,0,5,0,3,4,9,6,8,0,2] [] [] t62199 = true := by
  decide +kernel
def t62198 : CertTree := (.conflictDup 2 4 7 9)
theorem t62198_ok : checkTreeNode 12 85 10 [1,0,5,9,3,4,0,6,8,0,2] [] [] t62198 = true := by
  decide +kernel
def t62197 : CertTree := (.conflictDup 1 3 7 9)
theorem t62197_ok : checkTreeNode 12 85 10 [1,9,5,0,3,4,0,6,8,0,2] [] [] t62197 = true := by
  decide +kernel
def t62196 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t62196_ok : checkTreeNode 12 85 10 [1,0,5,0,3,4,0,6,8,0,2] [9] [] t62196 = true := by
  decide +kernel
def t62195 : CertTree := (.branch false t100134 [(3,t100135),(6,t100136),(8,t100137),(9,t100138)])
theorem t62195_ok : checkTreeNode 12 85 10 [1,8,5,0,3,4,0,6,0,0,2] [] [] t62195 = true := by
  dsimp only [t62195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100134_ok,t100135_ok,t100136_ok,t100137_ok,t100138_ok]
  decide +kernel
def t33098 : CertTree := (.branch false t62235 [(1,t62236),(2,t62237),(3,t62238),(6,t62239),(8,t62240)])
theorem t33098_ok : checkTreeNode 12 85 9 [1,0,0,0,3,4,0,5,0,6,2] [] [] t33098 = true := by
  dsimp only [t33098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62235_ok,t62236_ok,t62237_ok,t62238_ok,t62239_ok,t62240_ok]
  decide +kernel
def t33097 : CertTree := (.dual 4 [(1,p 0x2239cc1ce51a48e1882)] [])
theorem t33097_ok : checkTreeNode 12 85 9 [1,0,0,0,3,4,0,5,6,8,2] [] [] t33097 = true := by
  decide +kernel
def t33096 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d471e6962882),(1,p 0x2e5a922d481a5922082),(2,p 0x2e5a922d481a4922082),(3,p 0x172d491638e1882),(1,p 0x5a9410840a1082)] [])
theorem t33096_ok : checkTreeNode 12 85 9 [1,0,0,0,3,4,8,5,6,0,2] [] [] t33096 = true := by
  decide +kernel
def t33095 : CertTree := (.conflictDup 3 5 7 9)
theorem t33095_ok : checkTreeNode 12 85 9 [1,0,0,8,3,4,0,5,6,0,2] [] [] t33095 = true := by
  decide +kernel
def t33094 : CertTree := (.dual 10000 [(545,p 0x172d4916a41724e612728f18831a3082),(182,p 0x172d4916a41320e610728d18830e1882),(182,p 0x172d4916a41320e610728d14830e1882),(182,p 0x172d4916a41120e60e728d14830e1882),(1182,p 0x2d4a0a1082)] [])
theorem t33094_ok : checkTreeNode 12 85 9 [1,0,8,0,3,4,0,5,6,0,2] [] [] t33094 = true := by
  decide +kernel
def t33093 : CertTree := (.advance 0 2 t62234)
theorem t33093_ok : checkTreeNode 12 85 9 [1,8,0,0,3,4,0,5,6,0,2] [] [] t33093 = true := by
  dsimp only [t33093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62234_ok]
  decide +kernel
def t33092 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc20e51e6962882),(1,p 0x2e5a922d482641cc1ce51a5922082),(2,p 0x2e5a922d482241cc1ce51a4922082),(3,p 0xb96a4911ce61638e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t33092_ok : checkTreeNode 12 85 9 [1,0,0,0,3,4,0,5,6,0,2] [8] [] t33092 = true := by
  decide +kernel
def t33091 : CertTree := (.branch false t62229 [(1,t62230),(3,t62231),(6,t62232),(8,t62233)])
theorem t33091_ok : checkTreeNode 12 85 9 [1,0,6,0,3,4,0,5,0,8,2] [] [] t33091 = true := by
  dsimp only [t33091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62229_ok,t62230_ok,t62231_ok,t62232_ok,t62233_ok]
  decide +kernel
def t33090 : CertTree := (.branch false t62224 [(1,t62225),(3,t62226),(6,t62227),(9,t62228)])
theorem t33090_ok : checkTreeNode 12 85 9 [1,0,6,0,3,4,0,5,8,0,2] [] [] t33090 = true := by
  dsimp only [t33090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62224_ok,t62225_ok,t62226_ok,t62227_ok,t62228_ok]
  decide +kernel
def t33089 : CertTree := (.dual 9998 [(294,p 0x175cb4a05a4e29261492911c831a3082),(294,p 0x175cb4a0524e252612928f18831a3082),(588,p 0xbae4a5018840e1882),(883,p 0x1725290a1082),(882,p 0x5294)] [])
theorem t33089_ok : checkTreeNode 12 85 9 [1,0,6,0,3,4,8,5,0,0,2] [] [] t33089 = true := by
  decide +kernel
def t33088 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t33088_ok : checkTreeNode 12 85 9 [1,0,6,8,3,4,0,5,0,0,2] [] [] t33088 = true := by
  decide +kernel
def t33087 : CertTree := (.advance 0 2 t62223)
theorem t33087_ok : checkTreeNode 12 85 9 [1,8,6,0,3,4,0,5,0,0,2] [] [] t33087 = true := by
  dsimp only [t33087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62223_ok]
  decide +kernel
def t33086 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t33086_ok : checkTreeNode 12 85 9 [1,0,6,0,3,4,0,5,0,0,2] [8] [] t33086 = true := by
  decide +kernel
def t33085 : CertTree := (.branch false t62217 [(1,t62218),(3,t62219),(6,t62220),(7,t62221),(8,t62222)])
theorem t33085_ok : checkTreeNode 12 85 9 [1,0,5,0,3,4,0,0,0,6,2] [] [] t33085 = true := by
  dsimp only [t33085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62217_ok,t62218_ok,t62219_ok,t62220_ok,t62221_ok,t62222_ok]
  decide +kernel
def t33084 : CertTree := (.branch false t62212 [(1,t62213),(3,t62214),(6,t62215),(7,t62216)])
theorem t33084_ok : checkTreeNode 12 85 9 [1,0,5,0,3,4,0,0,6,8,2] [] [] t33084 = true := by
  dsimp only [t33084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62212_ok,t62213_ok,t62214_ok,t62215_ok,t62216_ok]
  decide +kernel
def t33083 : CertTree := (.branch false t62207 [(1,t62208),(3,t62209),(6,t62210),(9,t62211)])
theorem t33083_ok : checkTreeNode 12 85 9 [1,0,5,0,3,4,0,8,6,0,2] [] [] t33083 = true := by
  dsimp only [t33083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62207_ok,t62208_ok,t62209_ok,t62210_ok,t62211_ok]
  decide +kernel
def t33082 : CertTree := (.dual 10007 [(455,p 0x172d492e5a0e2d061682911c831e3882),(1136,p 0x172d4922420e14840e1882)] [])
theorem t33082_ok : checkTreeNode 12 85 9 [1,0,5,0,3,4,8,0,6,0,2] [] [] t33082 = true := by
  decide +kernel
def t33081 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t33081_ok : checkTreeNode 12 85 9 [1,0,5,8,3,4,0,0,6,0,2] [] [] t33081 = true := by
  decide +kernel
def t33080 : CertTree := (.advance 0 2 t62206)
theorem t33080_ok : checkTreeNode 12 85 9 [1,8,5,0,3,4,0,0,6,0,2] [] [] t33080 = true := by
  dsimp only [t33080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62206_ok]
  decide +kernel
def t33079 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t33079_ok : checkTreeNode 12 85 9 [1,0,5,0,3,4,0,0,6,0,2] [8] [] t33079 = true := by
  decide +kernel
def t33078 : CertTree := (.branch false t62201 [(1,t62202),(3,t62203),(6,t62204),(8,t62205)])
theorem t33078_ok : checkTreeNode 12 85 9 [1,0,5,0,3,4,0,6,0,8,2] [] [] t33078 = true := by
  dsimp only [t33078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62201_ok,t62202_ok,t62203_ok,t62204_ok,t62205_ok]
  decide +kernel
def t33077 : CertTree := (.branch false t62196 [(1,t62197),(3,t62198),(6,t62199),(9,t62200)])
theorem t33077_ok : checkTreeNode 12 85 9 [1,0,5,0,3,4,0,6,8,0,2] [] [] t33077 = true := by
  dsimp only [t33077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62196_ok,t62197_ok,t62198_ok,t62199_ok,t62200_ok]
  decide +kernel
def t33076 : CertTree := (.dual 9998 [(294,p 0x175cb4a05a4e29261492911c831a3082),(294,p 0x175cb4a0524e252612928f18831a3082),(588,p 0xbae4a5018840e1882),(883,p 0x1725290a1082),(882,p 0x5294)] [])
theorem t33076_ok : checkTreeNode 12 85 9 [1,0,5,0,3,4,8,6,0,0,2] [] [] t33076 = true := by
  decide +kernel
def t33075 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t33075_ok : checkTreeNode 12 85 9 [1,0,5,8,3,4,0,6,0,0,2] [] [] t33075 = true := by
  decide +kernel
def t33074 : CertTree := (.advance 0 2 t62195)
theorem t33074_ok : checkTreeNode 12 85 9 [1,8,5,0,3,4,0,6,0,0,2] [] [] t33074 = true := by
  dsimp only [t33074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62195_ok]
  decide +kernel
def t33073 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t33073_ok : checkTreeNode 12 85 9 [1,0,5,0,3,4,0,6,0,0,2] [8] [] t33073 = true := by
  decide +kernel
def t16586 : CertTree := (.advance 9 11 t33098)
theorem t16586_ok : checkTreeNode 12 85 8 [1,0,0,0,3,4,0,5,0,6,2] [] [] t16586 = true := by
  dsimp only [t16586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33098_ok]
  decide +kernel
def t16585 : CertTree := (.branch false t33092 [(1,t33093),(2,t33094),(3,t33095),(6,t33096),(9,t33097)])
theorem t16585_ok : checkTreeNode 12 85 8 [1,0,0,0,3,4,0,5,6,0,2] [] [] t16585 = true := by
  dsimp only [t16585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33092_ok,t33093_ok,t33094_ok,t33095_ok,t33096_ok,t33097_ok]
  decide +kernel
def t16584 : CertTree := (.branch false t33086 [(1,t33087),(3,t33088),(6,t33089),(8,t33090),(9,t33091)])
theorem t16584_ok : checkTreeNode 12 85 8 [1,0,6,0,3,4,0,5,0,0,2] [] [] t16584 = true := by
  dsimp only [t16584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33086_ok,t33087_ok,t33088_ok,t33089_ok,t33090_ok,t33091_ok]
  decide +kernel
def t16583 : CertTree := (.advance 9 11 t33085)
theorem t16583_ok : checkTreeNode 12 85 8 [1,0,5,0,3,4,0,0,0,6,2] [] [] t16583 = true := by
  dsimp only [t16583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33085_ok]
  decide +kernel
def t16582 : CertTree := (.branch false t33079 [(1,t33080),(3,t33081),(6,t33082),(7,t33083),(9,t33084)])
theorem t16582_ok : checkTreeNode 12 85 8 [1,0,5,0,3,4,0,0,6,0,2] [] [] t16582 = true := by
  dsimp only [t16582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33079_ok,t33080_ok,t33081_ok,t33082_ok,t33083_ok,t33084_ok]
  decide +kernel
def t16581 : CertTree := (.branch false t33073 [(1,t33074),(3,t33075),(6,t33076),(8,t33077),(9,t33078)])
theorem t16581_ok : checkTreeNode 12 85 8 [1,0,5,0,3,4,0,6,0,0,2] [] [] t16581 = true := by
  dsimp only [t16581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33073_ok,t33074_ok,t33075_ok,t33076_ok,t33077_ok,t33078_ok]
  decide +kernel
def t7683 : CertTree := (.advance 4 6 t16586)
theorem t7683_ok : checkTreeNode 12 85 7 [1,0,0,0,3,4,0,5,0,6,2] [] [] t7683 = true := by
  dsimp only [t7683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16586_ok]
  decide +kernel
def t7682 : CertTree := (.advance 4 6 t16585)
theorem t7682_ok : checkTreeNode 12 85 7 [1,0,0,0,3,4,0,5,6,0,2] [] [] t7682 = true := by
  dsimp only [t7682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16585_ok]
  decide +kernel
def t7681 : CertTree := (.dual 9998 [(294,p 0x2eb96940b49c524c29252279a3082),(294,p 0x2eb96940a49c4a4c25251e69a3082),(588,p 0x5d725281a38e1882),(883,p 0x5c94a438a1082),(882,p 0x5294)] [])
theorem t7681_ok : checkTreeNode 12 85 7 [1,0,0,0,3,4,6,5,0,0,2] [] [] t7681 = true := by
  decide +kernel
def t7680 : CertTree := (.dual 10000 [(278,p 0x2eb96941324e610728839069a3082),(555,p 0x2eb96941324e61072873906922082),(278,p 0x2eb96941320e61072873906922082),(93,p 0x5d725280a1082),(1018,p 0x1725290a1082)] [])
theorem t7680_ok : checkTreeNode 12 85 7 [1,0,0,6,3,4,0,5,0,0,2] [] [] t7680 = true := by
  decide +kernel
def t7679 : CertTree := (.advance 4 6 t16584)
theorem t7679_ok : checkTreeNode 12 85 7 [1,0,6,0,3,4,0,5,0,0,2] [] [] t7679 = true := by
  dsimp only [t7679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16584_ok]
  decide +kernel
def t7678 : CertTree := (.conflictDup 0 2 4 6)
theorem t7678_ok : checkTreeNode 12 85 7 [1,6,0,0,3,4,0,5,0,0,2] [] [] t7678 = true := by
  decide +kernel
def t7677 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc20e51e6962882),(1,p 0x5d72d282641cc1ce51a5922082),(2,p 0x5d72d282241cc1ce51a4922082),(3,p 0xb9694911ce61638e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t7677_ok : checkTreeNode 12 85 7 [1,0,0,0,3,4,0,5,0,0,2] [6] [] t7677 = true := by
  decide +kernel
def t7676 : CertTree := (.advance 4 6 t16583)
theorem t7676_ok : checkTreeNode 12 85 7 [1,0,5,0,3,4,0,0,0,6,2] [] [] t7676 = true := by
  dsimp only [t7676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16583_ok]
  decide +kernel
def t7675 : CertTree := (.advance 4 6 t16582)
theorem t7675_ok : checkTreeNode 12 85 7 [1,0,5,0,3,4,0,0,6,0,2] [] [] t7675 = true := by
  dsimp only [t7675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16582_ok]
  decide +kernel
def t7674 : CertTree := (.advance 4 6 t16581)
theorem t7674_ok : checkTreeNode 12 85 7 [1,0,5,0,3,4,0,6,0,0,2] [] [] t7674 = true := by
  dsimp only [t7674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16581_ok]
  decide +kernel
def t7673 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0616829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t7673_ok : checkTreeNode 12 85 7 [1,0,5,0,3,4,6,0,0,0,2] [] [] t7673 = true := by
  decide +kernel
def t7672 : CertTree := (.dual 48 [(2,p 0x175d75c939841ca1ce4162882),(1,p 0xbaeba641cc1ce5122082),(2,p 0xbaeba241cc1ce5122082),(3,p 0x5d74511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t7672_ok : checkTreeNode 12 85 7 [1,0,5,6,3,4,0,0,0,0,2] [] [] t7672 = true := by
  decide +kernel
def t7671 : CertTree := (.conflictDup 0 2 4 6)
theorem t7671_ok : checkTreeNode 12 85 7 [1,6,5,0,3,4,0,0,0,0,2] [] [] t7671 = true := by
  decide +kernel
def t7670 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f1883162882),(1,p 0x5d75d320e60e728d1483122082),(2,p 0x5d75d120e60e728d1083122082),(3,p 0xbae8a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t7670_ok : checkTreeNode 12 85 7 [1,0,5,0,3,4,0,0,0,0,2] [6] [] t7670 = true := by
  decide +kernel
def t2975 : CertTree := (.branch false t7677 [(1,t7678),(2,t7679),(3,t7680),(6,t7681),(8,t7682),(9,t7683)])
theorem t2975_ok : checkTreeNode 12 85 6 [1,0,0,0,3,4,0,5,0,0,2] [] [] t2975 = true := by
  dsimp only [t2975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7677_ok,t7678_ok,t7679_ok,t7680_ok,t7681_ok,t7682_ok,t7683_ok]
  decide +kernel
def t2974 : CertTree := (.dual 9998 [(185,p 0x5d75cb41c5a0c2d052e8a24082),(185,p 0x5d75cb41c5a0c2d052279e3882),(1297,p 0x175d121071638e1882)] [])
theorem t2974_ok : checkTreeNode 12 85 6 [1,0,0,0,3,4,5,0,0,0,2] [] [] t2974 = true := by
  decide +kernel
def t2973 : CertTree := (.dual 9999 [(279,p 0x5d75d728e612728939079e3882),(199,p 0x5d75d724e610728839069a3082),(20,p 0x5d75d324e610728839069a3082),(199,p 0x5d75d324e61072873906962882),(598,p 0x5d744739c48a1082),(836,p 0x5d321080a1082)] [])
theorem t2973_ok : checkTreeNode 12 85 6 [1,0,0,5,3,4,0,0,0,0,2] [] [] t2973 = true := by
  decide +kernel
def t2972 : CertTree := (.branch false t7670 [(1,t7671),(3,t7672),(6,t7673),(7,t7674),(8,t7675),(9,t7676)])
theorem t2972_ok : checkTreeNode 12 85 6 [1,0,5,0,3,4,0,0,0,0,2] [] [] t2972 = true := by
  dsimp only [t2972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7670_ok,t7671_ok,t7672_ok,t7673_ok,t7674_ok,t7675_ok,t7676_ok]
  decide +kernel
end Pure12L85
