import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t160483 : CertTree := (.conflictDup 5 7 8 11)
theorem t160483_ok : checkTreeNode 12 85 13 [1,3,0,0,2,8,12,7,9,5,6] [] [] t160483 = true := by
  decide +kernel
def t160482 : CertTree := (.conflictDup 3 5 8 10)
theorem t160482_ok : checkTreeNode 12 85 13 [1,3,0,12,2,8,0,7,9,5,6] [] [] t160482 = true := by
  decide +kernel
def t160481 : CertTree := (.conflictDup 0 3 7 9)
theorem t160481_ok : checkTreeNode 12 85 13 [1,3,12,0,2,8,0,7,9,5,6] [] [] t160481 = true := by
  decide +kernel
def t160480 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t160480_ok : checkTreeNode 12 85 13 [1,3,0,0,2,8,0,7,9,5,6] [12] [] t160480 = true := by
  decide +kernel
def t160479 : CertTree := (.conflictDup 4 7 8 11)
theorem t160479_ok : checkTreeNode 12 85 13 [1,3,0,0,2,7,12,8,10,5,6] [] [] t160479 = true := by
  decide +kernel
def t160478 : CertTree := (.conflictDup 3 6 8 11)
theorem t160478_ok : checkTreeNode 12 85 13 [1,3,0,12,2,7,0,8,10,5,6] [] [] t160478 = true := by
  decide +kernel
def t160477 : CertTree := (.conflictDup 1 3 8 10)
theorem t160477_ok : checkTreeNode 12 85 13 [1,3,12,0,2,7,0,8,10,5,6] [] [] t160477 = true := by
  decide +kernel
def t160476 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t160476_ok : checkTreeNode 12 85 13 [1,3,0,0,2,7,0,8,10,5,6] [12] [] t160476 = true := by
  decide +kernel
def t122154 : CertTree := (.branch false t160480 [(2,t160481),(3,t160482),(6,t160483)])
theorem t122154_ok : checkTreeNode 12 85 12 [1,3,0,0,2,8,0,7,9,5,6] [] [] t122154 = true := by
  dsimp only [t122154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160480_ok,t160481_ok,t160482_ok,t160483_ok]
  decide +kernel
def t122153 : CertTree := (.branch false t160476 [(2,t160477),(3,t160478),(6,t160479)])
theorem t122153_ok : checkTreeNode 12 85 12 [1,3,0,0,2,7,0,8,10,5,6] [] [] t122153 = true := by
  dsimp only [t122153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160476_ok,t160477_ok,t160478_ok,t160479_ok]
  decide +kernel
def t85139 : CertTree := (.advance 9 11 t122154)
theorem t85139_ok : checkTreeNode 12 85 11 [1,3,0,0,2,8,0,7,9,5,6] [] [] t85139 = true := by
  dsimp only [t85139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122154_ok]
  decide +kernel
def t85138 : CertTree := (.advance 9 11 t122153)
theorem t85138_ok : checkTreeNode 12 85 11 [1,3,0,0,2,7,0,8,10,5,6] [] [] t85138 = true := by
  dsimp only [t85138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122153_ok]
  decide +kernel
def t85137 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292614929134618830c2),(277,p 0xb92940b1c318818c2),(834,p 0x14948b1c318818c2)] [])
theorem t85137_ok : checkTreeNode 12 85 11 [1,3,0,0,2,7,10,8,0,5,6] [] [] t85137 = true := by
  decide +kernel
def t85136 : CertTree := (.dual 9997 [(833,p 0x5cb4a0992730939441c834618830c2),(2500,p 0x4a52)] [])
theorem t85136_ok : checkTreeNode 12 85 11 [1,3,0,10,2,7,0,8,0,5,6] [] [] t85136 = true := by
  decide +kernel
def t85135 : CertTree := (.dual 2 [(1,p 0x12948739c2908),(1,p 0x94a439ce)] [])
theorem t85135_ok : checkTreeNode 12 85 11 [1,3,10,0,2,7,0,8,0,5,6] [] [] t85135 = true := by
  decide +kernel
def t85134 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t85134_ok : checkTreeNode 12 85 11 [1,3,0,0,2,7,0,8,0,5,6] [10] [] t85134 = true := by
  decide +kernel
def t49169 : CertTree := (.dual 10000 [(476,p 0x992628f2c518828c2),(476,p 0x890628d2c518828c2),(477,p 0x78e628b1c318818c2)] [])
theorem t49169_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,8,9,7,5,6] [] [] t49169 = true := by
  decide +kernel
def t49168 : CertTree := (.conflictDup 4 6 9 11)
theorem t49168_ok : checkTreeNode 12 85 10 [1,3,0,0,2,9,8,0,7,5,6] [] [] t49168 = true := by
  decide +kernel
def t49167 : CertTree := (.conflictDup 3 5 9 11)
theorem t49167_ok : checkTreeNode 12 85 10 [1,3,0,9,2,0,8,0,7,5,6] [] [] t49167 = true := by
  decide +kernel
def t49166 : CertTree := (.conflictDup 1 3 8 10)
theorem t49166_ok : checkTreeNode 12 85 10 [1,3,9,0,2,0,8,0,7,5,6] [] [] t49166 = true := by
  decide +kernel
def t49165 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49165_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,8,0,7,5,6] [9] [] t49165 = true := by
  decide +kernel
def t49164 : CertTree := (.dual 10000 [(476,p 0x992628f2c518828c2),(476,p 0x890628d2c518828c2),(477,p 0x78e628b1c318818c2)] [])
theorem t49164_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,9,7,8,5,6] [] [] t49164 = true := by
  decide +kernel
def t49163 : CertTree := (.conflictDup 4 6 9 11)
theorem t49163_ok : checkTreeNode 12 85 10 [1,3,0,0,2,9,0,7,8,5,6] [] [] t49163 = true := by
  decide +kernel
def t49162 : CertTree := (.conflictDup 3 5 9 11)
theorem t49162_ok : checkTreeNode 12 85 10 [1,3,0,9,2,0,0,7,8,5,6] [] [] t49162 = true := by
  decide +kernel
def t49161 : CertTree := (.conflictDup 0 3 8 10)
theorem t49161_ok : checkTreeNode 12 85 10 [1,3,9,0,2,0,0,7,8,5,6] [] [] t49161 = true := by
  decide +kernel
def t49160 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t49160_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,0,7,8,5,6] [9] [] t49160 = true := by
  decide +kernel
def t49159 : CertTree := (.dual 10000 [(476,p 0x992628f2c518828c2),(476,p 0x890628d2c518828c2),(477,p 0x78e628b1c318818c2)] [])
theorem t49159_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,8,7,9,5,6] [] [] t49159 = true := by
  decide +kernel
def t49158 : CertTree := (.conflictDup 4 6 9 11)
theorem t49158_ok : checkTreeNode 12 85 10 [1,3,0,0,2,9,8,7,0,5,6] [] [] t49158 = true := by
  decide +kernel
def t49157 : CertTree := (.conflictDup 3 5 9 11)
theorem t49157_ok : checkTreeNode 12 85 10 [1,3,0,9,2,0,8,7,0,5,6] [] [] t49157 = true := by
  decide +kernel
def t49156 : CertTree := (.dual 9 [(1,p 0x5cb4a0524e44831468a41852082902),(1,p 0x25291a318a)] [])
theorem t49156_ok : checkTreeNode 12 85 10 [1,3,9,0,2,0,8,7,0,5,6] [] [] t49156 = true := by
  decide +kernel
def t49155 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t49155_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,8,7,0,5,6] [9] [] t49155 = true := by
  decide +kernel
def t49154 : CertTree := (.advance 4 6 t85139)
theorem t49154_ok : checkTreeNode 12 85 10 [1,3,0,0,2,8,0,7,9,5,6] [] [] t49154 = true := by
  dsimp only [t49154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85139_ok]
  decide +kernel
def t49153 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e292614929134618830c2),(1,p 0xa92940b1c318818c2),(1,p 0x18c6)] [])
theorem t49153_ok : checkTreeNode 12 85 10 [1,3,0,0,2,8,9,7,0,5,6] [] [] t49153 = true := by
  decide +kernel
def t49152 : CertTree := (.conflictDup 3 5 9 11)
theorem t49152_ok : checkTreeNode 12 85 10 [1,3,0,9,2,8,0,7,0,5,6] [] [] t49152 = true := by
  decide +kernel
def t49151 : CertTree := (.dual 10 [(1,p 0x5cb4a0a90730839468c41852082902),(2,p 0x94a439ce)] [])
theorem t49151_ok : checkTreeNode 12 85 10 [1,3,9,0,2,8,0,7,0,5,6] [] [] t49151 = true := by
  decide +kernel
def t49150 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t49150_ok : checkTreeNode 12 85 10 [1,3,0,0,2,8,0,7,0,5,6] [9] [] t49150 = true := by
  decide +kernel
def t49149 : CertTree := (.dual 10000 [(476,p 0x992628f2c518828c2),(476,p 0x890628d2c518828c2),(477,p 0x78e628b1c318818c2)] [])
theorem t49149_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,7,9,8,5,6] [] [] t49149 = true := by
  decide +kernel
def t49148 : CertTree := (.conflictDup 4 6 9 11)
theorem t49148_ok : checkTreeNode 12 85 10 [1,3,0,0,2,9,7,0,8,5,6] [] [] t49148 = true := by
  decide +kernel
def t49147 : CertTree := (.conflictDup 3 5 9 11)
theorem t49147_ok : checkTreeNode 12 85 10 [1,3,0,9,2,0,7,0,8,5,6] [] [] t49147 = true := by
  decide +kernel
def t49146 : CertTree := (.conflictDup 0 3 8 10)
theorem t49146_ok : checkTreeNode 12 85 10 [1,3,9,0,2,0,7,0,8,5,6] [] [] t49146 = true := by
  decide +kernel
def t49145 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49145_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,7,0,8,5,6] [9] [] t49145 = true := by
  decide +kernel
def t49144 : CertTree := (.dual 10000 [(476,p 0x992628f2c518828c2),(476,p 0x890628d2c518828c2),(477,p 0x78e628b1c318818c2)] [])
theorem t49144_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,7,8,9,5,6] [] [] t49144 = true := by
  decide +kernel
def t49143 : CertTree := (.conflictDup 4 6 9 11)
theorem t49143_ok : checkTreeNode 12 85 10 [1,3,0,0,2,9,7,8,0,5,6] [] [] t49143 = true := by
  decide +kernel
def t49142 : CertTree := (.conflictDup 3 5 9 11)
theorem t49142_ok : checkTreeNode 12 85 10 [1,3,0,9,2,0,7,8,0,5,6] [] [] t49142 = true := by
  decide +kernel
def t49141 : CertTree := (.dual 9 [(1,p 0x5cb4a0524e44831468a41852082902),(1,p 0x25291a318a)] [])
theorem t49141_ok : checkTreeNode 12 85 10 [1,3,9,0,2,0,7,8,0,5,6] [] [] t49141 = true := by
  decide +kernel
def t49140 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t49140_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,7,8,0,5,6] [9] [] t49140 = true := by
  decide +kernel
def t49139 : CertTree := (.branch false t85134 [(2,t85135),(3,t85136),(6,t85137),(8,t85138)])
theorem t49139_ok : checkTreeNode 12 85 10 [1,3,0,0,2,7,0,8,0,5,6] [] [] t49139 = true := by
  dsimp only [t49139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85134_ok,t85135_ok,t85136_ok,t85137_ok,t85138_ok]
  decide +kernel
def t49138 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t49138_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,8,9,5,7,6] [] [] t49138 = true := by
  decide +kernel
def t49137 : CertTree := (.dual 9 [(1,p 0xa92838d1c318818c2),(2,p 0x12840d1c318818c2)] [])
theorem t49137_ok : checkTreeNode 12 85 10 [1,3,0,0,2,9,8,0,5,7,6] [] [] t49137 = true := by
  decide +kernel
def t49136 : CertTree := (.dual 40 [(2,p 0x2e5a0e4c8314398834518828c2),(2,p 0x2e520e448314398834518828c2),(1,p 0x1a318a)] [])
theorem t49136_ok : checkTreeNode 12 85 10 [1,3,0,9,2,0,8,0,5,7,6] [] [] t49136 = true := by
  decide +kernel
def t49135 : CertTree := (.conflictDup 0 3 9 11)
theorem t49135_ok : checkTreeNode 12 85 10 [1,3,9,0,2,0,8,0,5,7,6] [] [] t49135 = true := by
  decide +kernel
def t49134 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49134_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,8,0,5,7,6] [9] [] t49134 = true := by
  decide +kernel
def t25312 : CertTree := (.dual 10002 [(417,p 0x2e990628f2c518828c2),(416,p 0x2278c628b1c318818c2),(1667,p 0x2268c628b1c318818c2),(833,p 0xf3463142908)] [])
theorem t25312_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,0,8,7,5,6] [] [] t25312 = true := by
  decide +kernel
def t25311 : CertTree := (.branch false t49165 [(2,t49166),(3,t49167),(5,t49168),(7,t49169)])
theorem t25311_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,8,0,7,5,6] [] [] t25311 = true := by
  dsimp only [t25311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49165_ok,t49166_ok,t49167_ok,t49168_ok,t49169_ok]
  decide +kernel
def t25310 : CertTree := (.dual 10000 [(1538,p 0x5511ce60e728d1c318818c2),(770,p 0x4cf1ce60e728d1c318818c2),(769,p 0x98e738b1c318818c2),(769,p 0x111ce71618c6)] [])
theorem t25310_ok : checkTreeNode 12 85 9 [1,3,0,0,2,8,0,0,7,5,6] [] [] t25310 = true := by
  decide +kernel
def t25309 : CertTree := (.dual 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] [])
theorem t25309_ok : checkTreeNode 12 85 9 [1,3,0,8,2,0,0,0,7,5,6] [] [] t25309 = true := by
  decide +kernel
def t25308 : CertTree := (.conflictDup 1 3 9 11)
theorem t25308_ok : checkTreeNode 12 85 9 [1,3,8,0,2,0,0,0,7,5,6] [] [] t25308 = true := by
  decide +kernel
def t25307 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t25307_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,0,0,7,5,6] [8] [] t25307 = true := by
  decide +kernel
def t25306 : CertTree := (.branch false t49160 [(2,t49161),(3,t49162),(5,t49163),(6,t49164)])
theorem t25306_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,0,7,8,5,6] [] [] t25306 = true := by
  dsimp only [t25306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49160_ok,t49161_ok,t49162_ok,t49163_ok,t49164_ok]
  decide +kernel
def t25305 : CertTree := (.branch false t49155 [(2,t49156),(3,t49157),(5,t49158),(8,t49159)])
theorem t25305_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,8,7,0,5,6] [] [] t25305 = true := by
  dsimp only [t25305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49155_ok,t49156_ok,t49157_ok,t49158_ok,t49159_ok]
  decide +kernel
def t25304 : CertTree := (.branch false t49150 [(2,t49151),(3,t49152),(6,t49153),(8,t49154)])
theorem t25304_ok : checkTreeNode 12 85 9 [1,3,0,0,2,8,0,7,0,5,6] [] [] t25304 = true := by
  dsimp only [t25304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49150_ok,t49151_ok,t49152_ok,t49153_ok,t49154_ok]
  decide +kernel
def t25303 : CertTree := (.dual 9 [(1,p 0xb96941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t25303_ok : checkTreeNode 12 85 9 [1,3,0,8,2,0,0,7,0,5,6] [] [] t25303 = true := by
  decide +kernel
def t25302 : CertTree := (.conflictDup 1 3 9 11)
theorem t25302_ok : checkTreeNode 12 85 9 [1,3,8,0,2,0,0,7,0,5,6] [] [] t25302 = true := by
  decide +kernel
def t25301 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t25301_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,0,7,0,5,6] [8] [] t25301 = true := by
  decide +kernel
def t25300 : CertTree := (.branch false t49145 [(2,t49146),(3,t49147),(5,t49148),(7,t49149)])
theorem t25300_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,7,0,8,5,6] [] [] t25300 = true := by
  dsimp only [t25300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49145_ok,t49146_ok,t49147_ok,t49148_ok,t49149_ok]
  decide +kernel
def t25299 : CertTree := (.branch false t49140 [(2,t49141),(3,t49142),(5,t49143),(8,t49144)])
theorem t25299_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,7,8,0,5,6] [] [] t25299 = true := by
  dsimp only [t25299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49140_ok,t49141_ok,t49142_ok,t49143_ok,t49144_ok]
  decide +kernel
def t25298 : CertTree := (.dual 9997 [(526,p 0xbae5a0e29061482913c618830c2),(1053,p 0x2e890838b1c318818c2)] [])
theorem t25298_ok : checkTreeNode 12 85 9 [1,3,0,0,2,8,7,0,0,5,6] [] [] t25298 = true := by
  decide +kernel
def t25297 : CertTree := (.dual 9 [(1,p 0xbae520e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t25297_ok : checkTreeNode 12 85 9 [1,3,0,8,2,0,7,0,0,5,6] [] [] t25297 = true := by
  decide +kernel
def t25296 : CertTree := (.conflictDup 1 3 9 11)
theorem t25296_ok : checkTreeNode 12 85 9 [1,3,8,0,2,0,7,0,0,5,6] [] [] t25296 = true := by
  decide +kernel
def t25295 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t25295_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,7,0,0,5,6] [8] [] t25295 = true := by
  decide +kernel
def t25294 : CertTree := (.dual 9998 [(317,p 0x5d520e610728f34618830c2),(1588,p 0x5511ce60e728d1c318818c2),(158,p 0x4cf1ce60e728d1c318818c2),(159,p 0x98e738b1c318818c2),(159,p 0x88e738b1c318818c2)] [])
theorem t25294_ok : checkTreeNode 12 85 9 [1,3,0,0,2,7,0,0,8,5,6] [] [] t25294 = true := by
  decide +kernel
def t25293 : CertTree := (.advance 4 6 t49139)
theorem t25293_ok : checkTreeNode 12 85 9 [1,3,0,0,2,7,0,8,0,5,6] [] [] t25293 = true := by
  dsimp only [t25293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49139_ok]
  decide +kernel
def t25292 : CertTree := (.dual 9997 [(526,p 0xbae5a0e29061482913c618830c2),(1053,p 0x2e890838b1c318818c2)] [])
theorem t25292_ok : checkTreeNode 12 85 9 [1,3,0,0,2,7,8,0,0,5,6] [] [] t25292 = true := by
  decide +kernel
def t25291 : CertTree := (.dual 10 [(1,p 0xbae990730739439c834518828c2),(3,p 0x9a239ce)] [])
theorem t25291_ok : checkTreeNode 12 85 9 [1,3,0,8,2,7,0,0,0,5,6] [] [] t25291 = true := by
  decide +kernel
def t25290 : CertTree := (.conflictDup 1 3 9 11)
theorem t25290_ok : checkTreeNode 12 85 9 [1,3,8,0,2,7,0,0,0,5,6] [] [] t25290 = true := by
  decide +kernel
def t25289 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t25289_ok : checkTreeNode 12 85 9 [1,3,0,0,2,7,0,0,0,5,6] [8] [] t25289 = true := by
  decide +kernel
def t25288 : CertTree := (.conflictDup 7 9 9 11)
theorem t25288_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,0,8,5,7,6] [] [] t25288 = true := by
  decide +kernel
def t25287 : CertTree := (.branch false t49134 [(2,t49135),(3,t49136),(5,t49137),(7,t49138)])
theorem t25287_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,8,0,5,7,6] [] [] t25287 = true := by
  dsimp only [t25287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49134_ok,t49135_ok,t49136_ok,t49137_ok,t49138_ok]
  decide +kernel
def t25286 : CertTree := (.dual 10003 [(417,p 0x5d724e612728f34618830c2),(833,p 0x5511ce60e728d1c318818c2),(417,p 0x4cf1ce60e728d1c318818c2),(416,p 0x98e738b1c318818c2)] [])
theorem t25286_ok : checkTreeNode 12 85 9 [1,3,0,0,2,8,0,0,5,7,6] [] [] t25286 = true := by
  decide +kernel
def t25285 : CertTree := (.dual 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] [])
theorem t25285_ok : checkTreeNode 12 85 9 [1,3,0,8,2,0,0,0,5,7,6] [] [] t25285 = true := by
  decide +kernel
def t25284 : CertTree := (.conflictDup 0 3 8 10)
theorem t25284_ok : checkTreeNode 12 85 9 [1,3,8,0,2,0,0,0,5,7,6] [] [] t25284 = true := by
  decide +kernel
def t25283 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t25283_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,0,0,5,7,6] [8] [] t25283 = true := by
  decide +kernel
def t25282 : CertTree := (.dual 40 [(1,p 0x2a49cc3c62905922082),(3,p 0x2641cc3c62905922082),(1,p 0x2641cc3462904922082),(3,p 0x2239cc34629048a1082)] [])
theorem t25282_ok : checkTreeNode 12 85 9 [1,0,0,2,0,6,0,8,5,4,3] [] [] t25282 = true := by
  decide +kernel
def t25281 : CertTree := (.dual 10000 [(769,p 0x5cb41c4a0c3c72905922082),(2308,p 0x42102c529048a1082),(385,p 0xa1082)] [])
theorem t25281_ok : checkTreeNode 12 85 9 [1,0,0,2,0,6,8,0,5,4,3] [] [] t25281 = true := by
  decide +kernel
def t25280 : CertTree := (.dual 2 [(1,p 0x133c739848a1082)] [])
theorem t25280_ok : checkTreeNode 12 85 9 [1,0,0,2,8,6,0,0,5,4,3] [] [] t25280 = true := by
  decide +kernel
def t25279 : CertTree := (.dual 10002 [(1364,p 0x5d320e61e314818a3122082),(454,p 0x89e39cc14a50e1882),(909,p 0x39ce)] [])
theorem t25279_ok : checkTreeNode 12 85 9 [1,0,8,2,0,6,0,0,5,4,3] [] [] t25279 = true := by
  decide +kernel
def t25278 : CertTree := (.conflictDup 0 2 8 10)
theorem t25278_ok : checkTreeNode 12 85 9 [1,8,0,2,0,6,0,0,5,4,3] [] [] t25278 = true := by
  decide +kernel
def t25277 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t25277_ok : checkTreeNode 12 85 9 [1,0,0,2,0,6,0,0,5,4,3] [8] [] t25277 = true := by
  decide +kernel
def t12356 : CertTree := (.branch false t25307 [(2,t25308),(3,t25309),(5,t25310),(6,t25311),(7,t25312)])
theorem t12356_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,0,0,7,5,6] [] [] t12356 = true := by
  dsimp only [t12356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25307_ok,t25308_ok,t25309_ok,t25310_ok,t25311_ok,t25312_ok]
  decide +kernel
def t12355 : CertTree := (.branch false t25301 [(2,t25302),(3,t25303),(5,t25304),(6,t25305),(8,t25306)])
theorem t12355_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,0,7,0,5,6] [] [] t12355 = true := by
  dsimp only [t12355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25301_ok,t25302_ok,t25303_ok,t25304_ok,t25305_ok,t25306_ok]
  decide +kernel
def t12354 : CertTree := (.branch false t25295 [(2,t25296),(3,t25297),(5,t25298),(7,t25299),(8,t25300)])
theorem t12354_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,7,0,0,5,6] [] [] t12354 = true := by
  dsimp only [t12354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25295_ok,t25296_ok,t25297_ok,t25298_ok,t25299_ok,t25300_ok]
  decide +kernel
def t12353 : CertTree := (.branch false t25289 [(2,t25290),(3,t25291),(6,t25292),(7,t25293),(8,t25294)])
theorem t12353_ok : checkTreeNode 12 85 8 [1,3,0,0,2,7,0,0,0,5,6] [] [] t12353 = true := by
  dsimp only [t12353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25289_ok,t25290_ok,t25291_ok,t25292_ok,t25293_ok,t25294_ok]
  decide +kernel
def t12352 : CertTree := (.dual 9 [(1,p 0x175d344731439882c518828c2),(1,p 0x2a89e318c),(1,p 0x89e318c)] [])
theorem t12352_ok : checkTreeNode 12 85 8 [1,3,0,7,2,0,0,0,0,5,6] [] [] t12352 = true := by
  decide +kernel
def t12351 : CertTree := (.conflictDup 0 3 9 11)
theorem t12351_ok : checkTreeNode 12 85 8 [1,3,7,0,2,0,0,0,0,5,6] [] [] t12351 = true := by
  decide +kernel
def t12350 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t12350_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,0,0,0,5,6] [7] [] t12350 = true := by
  decide +kernel
def t12349 : CertTree := (.branch false t25283 [(2,t25284),(3,t25285),(5,t25286),(6,t25287),(7,t25288)])
theorem t12349_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,0,0,5,7,6] [] [] t12349 = true := by
  dsimp only [t12349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25283_ok,t25284_ok,t25285_ok,t25286_ok,t25287_ok,t25288_ok]
  decide +kernel
def t12348 : CertTree := (.dual 10 [(1,p 0x2e5a922d482a992628d34518828c2)] [])
theorem t12348_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,0,7,5,0,6] [] [] t12348 = true := by
  decide +kernel
def t12347 : CertTree := (.dual 10001 [(702,p 0x2e5a925ca41c990628f2c518828c2),(175,p 0x2e5a9254941c78e628d2c518828c2),(702,p 0x2e5a924c841c78e628b1c318818c2)] [])
theorem t12347_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,7,0,5,0,6] [] [] t12347 = true := by
  decide +kernel
def t12346 : CertTree := (.dual 10005 [(556,p 0x2e5a925d524e612728f34618830c2),(555,p 0x2e5a925531ce60e728d1c318818c2),(556,p 0x172d492678e730b1c318818c2)] [])
theorem t12346_ok : checkTreeNode 12 85 8 [1,3,0,0,2,7,0,0,5,0,6] [] [] t12346 = true := by
  decide +kernel
def t12345 : CertTree := (.dual 10003 [(128,p 0x2e5a925d74c8314398834518828c2),(641,p 0x2e5a925d54c7314398834518828c2),(257,p 0x2e5a925d544731439882c518828c2),(384,p 0x172d492679a318a),(385,p 0x1729491e318c)] [])
theorem t12345_ok : checkTreeNode 12 85 8 [1,3,0,7,2,0,0,0,5,0,6] [] [] t12345 = true := by
  decide +kernel
def t12344 : CertTree := (.dual 10002 [(309,p 0x2e5a925d544831468a41852082902),(206,p 0x2e5a925d344831468a41852082902),(310,p 0x2e5a925d344731468a41852082902),(103,p 0x2e5a9255344731468a41852082902),(825,p 0x2e5a924d13c73142908),(309,p 0x1729492279a318a)] [])
theorem t12344_ok : checkTreeNode 12 85 8 [1,3,7,0,2,0,0,0,5,0,6] [] [] t12344 = true := by
  decide +kernel
def t12343 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t12343_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,0,0,5,0,6] [7] [] t12343 = true := by
  decide +kernel
def t12342 : CertTree := (.branch false t25277 [(1,t25278),(2,t25279),(4,t25280),(6,t25281),(7,t25282)])
theorem t12342_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,0,0,5,4,3] [] [] t12342 = true := by
  dsimp only [t12342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25277_ok,t25278_ok,t25279_ok,t25280_ok,t25281_ok,t25282_ok]
  decide +kernel
def t5241 : CertTree := (.branch false t12350 [(2,t12351),(3,t12352),(5,t12353),(6,t12354),(7,t12355),(8,t12356)])
theorem t5241_ok : checkTreeNode 12 85 7 [1,3,0,0,2,0,0,0,0,5,6] [] [] t5241 = true := by
  dsimp only [t5241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12350_ok,t12351_ok,t12352_ok,t12353_ok,t12354_ok,t12355_ok,t12356_ok]
  decide +kernel
def t5240 : CertTree := (.dual 10000 [(769,p 0xb96b50b5a4baa890628f2c518828c2),(257,p 0xb96b50b5a4aa278e628d1c318818c2),(256,p 0xb96b50b5a4aa278e628b1c318818c2),(513,p 0xb96b50b5a499e78c628b1c318818c2)] [])
theorem t5240_ok : checkTreeNode 12 85 7 [1,3,0,0,2,0,0,0,6,5,0] [] [] t5240 = true := by
  decide +kernel
def t5239 : CertTree := (.dual 9998 [(227,p 0xb96b5172d282ea94628f34618830c2),(228,p 0xb96b5172d282a992628d34518828c2),(227,p 0xb96b5172d282a890628d34518828c2),(227,p 0xb96b5172d282a890628d2c518828c2),(227,p 0xb96b51729282278e628b1c318818c2)] [])
theorem t5239_ok : checkTreeNode 12 85 7 [1,3,0,0,2,0,0,6,0,5,0] [] [] t5239 = true := by
  decide +kernel
def t5238 : CertTree := (.dual 10000 [(833,p 0xb96b5175ca41c890628f2c518828c2),(834,p 0xb96b5174c841c78e628b1c318818c2)] [])
theorem t5238_ok : checkTreeNode 12 85 7 [1,3,0,0,2,0,6,0,0,5,0] [] [] t5238 = true := by
  decide +kernel
def t5237 : CertTree := (.dual 9997 [(294,p 0xb96b5175d728e61472913c618830c2),(294,p 0xb96b5175d524e612728f34618830c2),(294,p 0xb96b5174d11ce60e728d1c318818c2),(294,p 0xb96b5174cf1ce60e728d1c318818c2),(883,p 0x2e5ad44c842018c6),(882,p 0x5ad6)] [])
theorem t5237_ok : checkTreeNode 12 85 7 [1,3,0,0,2,6,0,0,0,5,0] [] [] t5237 = true := by
  decide +kernel
def t5236 : CertTree := (.dual 10000 [(556,p 0xb96b5175d544831439882c518828c2),(555,p 0xb96b5175d544731439882c518828c2),(556,p 0x5cb5a8aa279a318a),(555,p 0xb5ac318c)] [])
theorem t5236_ok : checkTreeNode 12 85 7 [1,3,0,6,2,0,0,0,0,5,0] [] [] t5236 = true := by
  decide +kernel
def t5235 : CertTree := (.dual 10000 [(468,p 0xb96b5175d74c831478c41852082902),(292,p 0xb96b51755144731468a41852082902),(1345,p 0xb96b51544f3463142108),(877,p 0x2e5ad44d13c63182108),(293,p 0x5cb5a89a239ce),(877,p 0x172d6a2239ce)] [])
theorem t5235_ok : checkTreeNode 12 85 7 [1,3,6,0,2,0,0,0,0,5,0] [] [] t5235 = true := by
  decide +kernel
def t5234 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae990628f34518828c2),(1,p 0x172d6a2eba688e628d2c418820c2),(2,p 0x172d6a2eba288e628d24418820c2),(3,p 0x172d6a2e8a278c628b1c318818c2),(1,p 0xb96b5113c63182108),(15,p 0x5ad6)] [])
theorem t5234_ok : checkTreeNode 12 85 7 [1,3,0,0,2,0,0,0,0,5,0] [6] [] t5234 = true := by
  decide +kernel
def t5233 : CertTree := (.branch false t12343 [(2,t12344),(3,t12345),(5,t12346),(6,t12347),(7,t12348),(9,t12349)])
theorem t5233_ok : checkTreeNode 12 85 7 [1,3,0,0,2,0,0,0,5,0,6] [] [] t5233 = true := by
  dsimp only [t5233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12343_ok,t12344_ok,t12345_ok,t12346_ok,t12347_ok,t12348_ok,t12349_ok]
  decide +kernel
def t5232 : CertTree := (.dual 13 [(1,p 0xb96b50b5a4bae990628f34518828c2),(1,p 0xb96b50b5a499e78c628b1c318818c2)] [])
theorem t5232_ok : checkTreeNode 12 85 7 [1,3,0,0,2,0,0,0,5,6,0] [] [] t5232 = true := by
  decide +kernel
def t5231 : CertTree := (.dual 10000 [(833,p 0xbae5a922d482a890628d2c518828c2),(417,p 0xbae5a922d482a890628d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t5231_ok : checkTreeNode 12 85 7 [1,3,0,0,2,0,0,6,5,0,0] [] [] t5231 = true := by
  decide +kernel
def t5230 : CertTree := (.dual 10000 [(714,p 0xbae5a925cb41c990628f34518828c2),(715,p 0xbae5a924c841c78e628b24318818c2),(1428,p 0x2e5294)] [])
theorem t5230_ok : checkTreeNode 12 85 7 [1,3,0,0,2,0,6,0,5,0,0] [] [] t5230 = true := by
  decide +kernel
def t5229 : CertTree := (.dual 9998 [(294,p 0xbae5a925d728e61472913c618830c2),(294,p 0xbae5a925d524e612728f34618830c2),(294,p 0xbae5a924d11ce60e728d1c318818c2),(294,p 0xbae5a924cf1ce60e728d1c318818c2),(883,p 0xb96a50842018c6),(882,p 0x2e5294)] [])
theorem t5229_ok : checkTreeNode 12 85 7 [1,3,0,0,2,6,0,0,5,0,0] [] [] t5229 = true := by
  decide +kernel
def t5228 : CertTree := (.dual 8 [(1,p 0xbae5a925d544731439882c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t5228_ok : checkTreeNode 12 85 7 [1,3,0,6,2,0,0,0,5,0,0] [] [] t5228 = true := by
  decide +kernel
def t5227 : CertTree := (.dual 9999 [(238,p 0xbae5a925d74c831478c41862083102),(159,p 0xbae5a925d74c831478c41852082902),(238,p 0xbae5a925d34c831478c41852082902),(317,p 0xbae5a925533c731458a41852082902),(1905,p 0x1754a52489e318c)] [])
theorem t5227_ok : checkTreeNode 12 85 7 [1,3,6,0,2,0,0,0,5,0,0] [] [] t5227 = true := by
  decide +kernel
def t5226 : CertTree := (.dual 48 [(2,p 0x175cb524bae990628f34518828c2),(1,p 0x175cb524ba688e628d2c418820c2),(2,p 0x175cb524ba288e628d24418820c2),(3,p 0x175cb5248a278c628b1c318818c2),(1,p 0xb96a5113c63182108),(15,p 0x5ad6)] [])
theorem t5226_ok : checkTreeNode 12 85 7 [1,3,0,0,2,0,0,0,5,0,0] [6] [] t5226 = true := by
  decide +kernel
def t5225 : CertTree := (.dual 10001 [(234,p 0x5d73c72906922082),(351,p 0x54f3c62905922082),(351,p 0x4cf3c629058e1882),(204,p 0x4cf3c629048e1882),(410,p 0x3cf34529048e1882),(146,p 0x3cf34529048a1082),(29,p 0x3cf34529038a1082),(1140,p 0xf34529438a1082)] [])
theorem t5225_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,0,6,5,4,3] [] [] t5225 = true := by
  decide +kernel
def t5224 : CertTree := (.dual 10000 [(909,p 0xb9683913c72905922082),(1818,p 0x10840f2c529048a1082),(455,p 0xa1082)] [])
theorem t5224_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,6,0,5,4,3] [] [] t5224 = true := by
  decide +kernel
def t5223 : CertTree := (.advance 9 11 t12342)
theorem t5223_ok : checkTreeNode 12 85 7 [1,0,0,2,0,6,0,0,5,4,3] [] [] t5223 = true := by
  dsimp only [t5223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12342_ok]
  decide +kernel
def t5222 : CertTree := (.dual 10002 [(455,p 0xbae99062873106962882),(454,p 0xbae78e62873106962882),(455,p 0x89e68c628631048a1082),(909,p 0x44f18c60a1082)] [])
theorem t5222_ok : checkTreeNode 12 85 7 [1,0,0,2,6,0,0,0,5,4,3] [] [] t5222 = true := by
  decide +kernel
def t5221 : CertTree := (.dual 10002 [(476,p 0xba689e314818a3122082),(476,p 0xba689e314814a3122082),(477,p 0xba679e314814a3122082),(238,p 0x99e79a294814a3122082),(714,p 0x1e318c)] [])
theorem t5221_ok : checkTreeNode 12 85 7 [1,0,6,2,0,0,0,0,5,4,3] [] [] t5221 = true := by
  decide +kernel
def t5220 : CertTree := (.conflictDup 0 2 9 11)
theorem t5220_ok : checkTreeNode 12 85 7 [1,6,0,2,0,0,0,0,5,4,3] [] [] t5220 = true := by
  decide +kernel
def t5219 : CertTree := (.dual 48 [(2,p 0x175d34472906962882),(1,p 0x174d13c62905922082),(2,p 0x174513c62904922082),(3,p 0x1144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t5219_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,0,0,5,4,3] [6] [] t5219 = true := by
  decide +kernel
def t1882 : CertTree := (.dual 48 [(2,p 0xbaeb96839320c51e6962882),(1,p 0xbaeb9283911cc51a5922082),(2,p 0xbaeb9083911cc51a4922082),(3,p 0xbae890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t1882_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,3,0,0,0,4] [5] [] t1882 = true := by
  decide +kernel
def t1856 : CertTree := (.branch false t5234 [(2,t5235),(3,t5236),(5,t5237),(6,t5238),(7,t5239),(8,t5240),(10,t5241)])
theorem t1856_ok : checkTreeNode 12 85 6 [1,3,0,0,2,0,0,0,0,5,0] [] [] t1856 = true := by
  dsimp only [t1856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5234_ok,t5235_ok,t5236_ok,t5237_ok,t5238_ok,t5239_ok,t5240_ok,t5241_ok]
  decide +kernel
def t1855 : CertTree := (.branch false t5226 [(2,t5227),(3,t5228),(5,t5229),(6,t5230),(7,t5231),(9,t5232),(10,t5233)])
theorem t1855_ok : checkTreeNode 12 85 6 [1,3,0,0,2,0,0,0,5,0,0] [] [] t1855 = true := by
  dsimp only [t1855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5226_ok,t5227_ok,t5228_ok,t5229_ok,t5230_ok,t5231_ok,t5232_ok,t5233_ok]
  decide +kernel
def t1854 : CertTree := (.dual 9 [(1,p 0x175d72d282a990628d2c518828c2),(1,p 0x5ca528318c),(1,p 0x2e5294)] [])
theorem t1854_ok : checkTreeNode 12 85 6 [1,3,0,0,2,0,0,5,0,0,0] [] [] t1854 = true := by
  decide +kernel
def t1853 : CertTree := (.dual 10000 [(833,p 0x175d75ca41c890628f2c518828c2),(834,p 0x175d74c841c78e628b1c318818c2),(833,p 0x2e5294)] [])
theorem t1853_ok : checkTreeNode 12 85 6 [1,3,0,0,2,0,5,0,0,0,0] [] [] t1853 = true := by
  decide +kernel
def t1852 : CertTree := (.dual 9998 [(294,p 0x175d75d728e61472913c618830c2),(294,p 0x175d75d524e612728f34618830c2),(294,p 0x175d74d11ce60e728d1c318818c2),(294,p 0x175d74cf1ce60e728d1c318818c2),(883,p 0x5d74c842018c6),(882,p 0x2e5294)] [])
theorem t1852_ok : checkTreeNode 12 85 6 [1,3,0,0,2,5,0,0,0,0,0] [] [] t1852 = true := by
  decide +kernel
def t1851 : CertTree := (.dual 9999 [(690,p 0x175d75d74c8314398834518828c2),(344,p 0x175d75d33c731439882c518828c2),(345,p 0x2eba689e318c),(345,p 0x175494a4318c),(345,p 0x5ca528318c)] [])
theorem t1851_ok : checkTreeNode 12 85 6 [1,3,0,5,2,0,0,0,0,0,0] [] [] t1851 = true := by
  decide +kernel
def t1850 : CertTree := (.dual 10004 [(435,p 0x175d75d74c831478c41852082902),(435,p 0x175d75d544731458a41852082902),(1739,p 0x175d344f3463142108)] [])
theorem t1850_ok : checkTreeNode 12 85 6 [1,3,5,0,2,0,0,0,0,0,0] [] [] t1850 = true := by
  decide +kernel
def t1849 : CertTree := (.dual 48 [(2,p 0x2ebaebae990628f34518828c2),(1,p 0x2ebaeba688e628d2c418820c2),(2,p 0x2ebaeba288e628d24418820c2),(3,p 0x2ebae8a278c628b1c318818c2),(1,p 0xb96a5113c63182108),(15,p 0x5ad6)] [])
theorem t1849_ok : checkTreeNode 12 85 6 [1,3,0,0,2,0,0,0,0,0,0] [5] [] t1849 = true := by
  decide +kernel
def t1848 : CertTree := (.branch false t5219 [(1,t5220),(2,t5221),(4,t5222),(5,t5223),(6,t5224),(7,t5225)])
theorem t1848_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,0,0,5,4,3] [] [] t1848 = true := by
  dsimp only [t1848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5219_ok,t5220_ok,t5221_ok,t5222_ok,t5223_ok,t5224_ok,t5225_ok]
  decide +kernel
end Pure12L85
