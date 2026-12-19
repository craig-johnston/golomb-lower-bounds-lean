import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202331 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t202331_ok : checkTreeNode 12 85 15 [1,3,0,11,8,2,14,9,6,7,5] [] [] t202331 = true := by
  decide +kernel
def t202330 : CertTree := (.conflictDup 0 3 8 11)
theorem t202330_ok : checkTreeNode 12 85 15 [1,3,14,11,8,2,0,9,6,7,5] [] [] t202330 = true := by
  decide +kernel
def t202329 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t202329_ok : checkTreeNode 12 85 15 [1,3,0,11,8,2,0,9,6,7,5] [14] [] t202329 = true := by
  decide +kernel
def t202328 : CertTree := (.conflictDup 5 7 7 9)
theorem t202328_ok : checkTreeNode 12 85 15 [1,3,0,8,9,2,14,10,6,7,5] [] [] t202328 = true := by
  decide +kernel
def t202327 : CertTree := (.conflictDup 0 3 8 11)
theorem t202327_ok : checkTreeNode 12 85 15 [1,3,14,8,9,2,0,10,6,7,5] [] [] t202327 = true := by
  decide +kernel
def t202326 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t202326_ok : checkTreeNode 12 85 15 [1,3,0,8,9,2,0,10,6,7,5] [14] [] t202326 = true := by
  decide +kernel
def t188415 : CertTree := (.branch false t202329 [(2,t202330),(6,t202331)])
theorem t188415_ok : checkTreeNode 12 85 14 [1,3,0,11,8,2,0,9,6,7,5] [] [] t188415 = true := by
  dsimp only [t188415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202329_ok,t202330_ok,t202331_ok]
  decide +kernel
def t188414 : CertTree := (.branch false t202326 [(2,t202327),(6,t202328)])
theorem t188414_ok : checkTreeNode 12 85 14 [1,3,0,8,9,2,0,10,6,7,5] [] [] t188414 = true := by
  dsimp only [t188414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202326_ok,t202327_ok,t202328_ok]
  decide +kernel
def t161364 : CertTree := (.advance 8 10 t188415)
theorem t161364_ok : checkTreeNode 12 85 13 [1,3,0,11,8,2,0,9,6,7,5] [] [] t161364 = true := by
  dsimp only [t161364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188415_ok]
  decide +kernel
def t161363 : CertTree := (.advance 8 10 t188414)
theorem t161363_ok : checkTreeNode 12 85 13 [1,3,0,8,9,2,0,10,6,7,5] [] [] t161363 = true := by
  dsimp only [t161363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188414_ok]
  decide +kernel
def t161362 : CertTree := (.conflictDup 5 7 8 10)
theorem t161362_ok : checkTreeNode 12 85 13 [1,3,0,11,7,2,12,10,6,8,5] [] [] t161362 = true := by
  decide +kernel
def t161361 : CertTree := (.conflictDup 0 3 7 9)
theorem t161361_ok : checkTreeNode 12 85 13 [1,3,12,11,7,2,0,10,6,8,5] [] [] t161361 = true := by
  decide +kernel
def t161360 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161360_ok : checkTreeNode 12 85 13 [1,3,0,11,7,2,0,10,6,8,5] [12] [] t161360 = true := by
  decide +kernel
def t123163 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t123163_ok : checkTreeNode 12 85 12 [1,3,0,9,0,2,8,11,6,7,5] [] [] t123163 = true := by
  decide +kernel
def t123162 : CertTree := (.conflictDup 4 6 8 10)
theorem t123162_ok : checkTreeNode 12 85 12 [1,3,0,9,11,2,8,0,6,7,5] [] [] t123162 = true := by
  decide +kernel
def t123161 : CertTree := (.dual 20 [(1,p 0x2e4a0e25061e3148),(3,p 0x26420e21061e3148)] [])
theorem t123161_ok : checkTreeNode 12 85 12 [1,3,11,9,0,2,8,0,6,7,5] [] [] t123161 = true := by
  decide +kernel
def t123160 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123160_ok : checkTreeNode 12 85 12 [1,3,0,9,0,2,8,0,6,7,5] [11] [] t123160 = true := by
  decide +kernel
def t123159 : CertTree := (.conflictDup 5 7 8 10)
theorem t123159_ok : checkTreeNode 12 85 12 [1,3,0,0,8,2,11,9,6,7,5] [] [] t123159 = true := by
  decide +kernel
def t123158 : CertTree := (.advance 9 11 t161364)
theorem t123158_ok : checkTreeNode 12 85 12 [1,3,0,11,8,2,0,9,6,7,5] [] [] t123158 = true := by
  dsimp only [t123158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161364_ok]
  decide +kernel
def t123157 : CertTree := (.conflictDup 0 3 7 9)
theorem t123157_ok : checkTreeNode 12 85 12 [1,3,11,0,8,2,0,9,6,7,5] [] [] t123157 = true := by
  decide +kernel
def t123156 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123156_ok : checkTreeNode 12 85 12 [1,3,0,0,8,2,0,9,6,7,5] [11] [] t123156 = true := by
  decide +kernel
def t123155 : CertTree := (.conflictDup 3 5 7 9)
theorem t123155_ok : checkTreeNode 12 85 12 [1,3,0,9,8,2,0,11,6,7,5] [] [] t123155 = true := by
  decide +kernel
def t123154 : CertTree := (.conflictDup 5 7 8 10)
theorem t123154_ok : checkTreeNode 12 85 12 [1,3,0,9,8,2,11,0,6,7,5] [] [] t123154 = true := by
  decide +kernel
def t123153 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c8),(1,p 0x174c839839ca),(2,p 0x1744839839ca),(3,p 0x8a239cc),(1,p 0x2239ce)] [])
theorem t123153_ok : checkTreeNode 12 85 12 [1,3,11,9,8,2,0,0,6,7,5] [] [] t123153 = true := by
  decide +kernel
def t123152 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t123152_ok : checkTreeNode 12 85 12 [1,3,0,9,8,2,0,0,6,7,5] [11] [] t123152 = true := by
  decide +kernel
def t123151 : CertTree := (.advance 9 11 t161363)
theorem t123151_ok : checkTreeNode 12 85 12 [1,3,0,8,9,2,0,10,6,7,5] [] [] t123151 = true := by
  dsimp only [t123151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161363_ok]
  decide +kernel
def t123150 : CertTree := (.conflictDup 5 8 8 11)
theorem t123150_ok : checkTreeNode 12 85 12 [1,3,0,0,8,2,11,7,6,9,5] [] [] t123150 = true := by
  decide +kernel
def t123149 : CertTree := (.dual 12 [(1,p 0xa94730939439c834618830c2)] [])
theorem t123149_ok : checkTreeNode 12 85 12 [1,3,0,11,8,2,0,7,6,9,5] [] [] t123149 = true := by
  decide +kernel
def t123148 : CertTree := (.conflictDup 1 3 9 11)
theorem t123148_ok : checkTreeNode 12 85 12 [1,3,11,0,8,2,0,7,6,9,5] [] [] t123148 = true := by
  decide +kernel
def t123147 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123147_ok : checkTreeNode 12 85 12 [1,3,0,0,8,2,0,7,6,9,5] [11] [] t123147 = true := by
  decide +kernel
def t123146 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t123146_ok : checkTreeNode 12 85 12 [1,3,0,10,0,2,7,11,6,8,5] [] [] t123146 = true := by
  decide +kernel
def t123145 : CertTree := (.conflictDup 4 6 9 11)
theorem t123145_ok : checkTreeNode 12 85 12 [1,3,0,10,11,2,7,0,6,8,5] [] [] t123145 = true := by
  decide +kernel
def t123144 : CertTree := (.conflictDup 1 3 8 10)
theorem t123144_ok : checkTreeNode 12 85 12 [1,3,11,10,0,2,7,0,6,8,5] [] [] t123144 = true := by
  decide +kernel
def t123143 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123143_ok : checkTreeNode 12 85 12 [1,3,0,10,0,2,7,0,6,8,5] [11] [] t123143 = true := by
  decide +kernel
def t123142 : CertTree := (.conflictDup 5 7 9 11)
theorem t123142_ok : checkTreeNode 12 85 12 [1,3,0,0,7,2,11,10,6,8,5] [] [] t123142 = true := by
  decide +kernel
def t123141 : CertTree := (.branch false t161360 [(2,t161361),(6,t161362)])
theorem t123141_ok : checkTreeNode 12 85 12 [1,3,0,11,7,2,0,10,6,8,5] [] [] t123141 = true := by
  dsimp only [t123141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161360_ok,t161361_ok,t161362_ok]
  decide +kernel
def t123140 : CertTree := (.conflictDup 1 3 8 10)
theorem t123140_ok : checkTreeNode 12 85 12 [1,3,11,0,7,2,0,10,6,8,5] [] [] t123140 = true := by
  decide +kernel
def t123139 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123139_ok : checkTreeNode 12 85 12 [1,3,0,0,7,2,0,10,6,8,5] [11] [] t123139 = true := by
  decide +kernel
def t86171 : CertTree := (.conflictDup 5 7 9 11)
theorem t86171_ok : checkTreeNode 12 85 11 [1,3,0,0,9,2,10,8,6,7,5] [] [] t86171 = true := by
  decide +kernel
def t86170 : CertTree := (.conflictDup 3 6 7 10)
theorem t86170_ok : checkTreeNode 12 85 11 [1,3,0,10,9,2,0,8,6,7,5] [] [] t86170 = true := by
  decide +kernel
def t86169 : CertTree := (.conflictDup 1 3 8 10)
theorem t86169_ok : checkTreeNode 12 85 11 [1,3,10,0,9,2,0,8,6,7,5] [] [] t86169 = true := by
  decide +kernel
def t86168 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t86168_ok : checkTreeNode 12 85 11 [1,3,0,0,9,2,0,8,6,7,5] [10] [] t86168 = true := by
  decide +kernel
def t86167 : CertTree := (.conflictDup 5 7 9 11)
theorem t86167_ok : checkTreeNode 12 85 11 [1,3,0,9,0,2,10,8,6,7,5] [] [] t86167 = true := by
  decide +kernel
def t86166 : CertTree := (.conflictDup 4 6 9 11)
theorem t86166_ok : checkTreeNode 12 85 11 [1,3,0,9,10,2,0,8,6,7,5] [] [] t86166 = true := by
  decide +kernel
def t86165 : CertTree := (.conflictDup 1 3 8 10)
theorem t86165_ok : checkTreeNode 12 85 11 [1,3,10,9,0,2,0,8,6,7,5] [] [] t86165 = true := by
  decide +kernel
def t86164 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86164_ok : checkTreeNode 12 85 11 [1,3,0,9,0,2,0,8,6,7,5] [10] [] t86164 = true := by
  decide +kernel
def t86163 : CertTree := (.branch false t123160 [(2,t123161),(4,t123162),(7,t123163)])
theorem t86163_ok : checkTreeNode 12 85 11 [1,3,0,9,0,2,8,0,6,7,5] [] [] t86163 = true := by
  dsimp only [t86163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123160_ok,t123161_ok,t123162_ok,t123163_ok]
  decide +kernel
def t86162 : CertTree := (.branch false t123156 [(2,t123157),(3,t123158),(6,t123159)])
theorem t86162_ok : checkTreeNode 12 85 11 [1,3,0,0,8,2,0,9,6,7,5] [] [] t86162 = true := by
  dsimp only [t86162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123156_ok,t123157_ok,t123158_ok,t123159_ok]
  decide +kernel
def t86161 : CertTree := (.branch false t123152 [(2,t123153),(6,t123154),(7,t123155)])
theorem t86161_ok : checkTreeNode 12 85 11 [1,3,0,9,8,2,0,0,6,7,5] [] [] t86161 = true := by
  dsimp only [t86161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123152_ok,t123153_ok,t123154_ok,t123155_ok]
  decide +kernel
def t86160 : CertTree := (.conflictDup 5 7 9 11)
theorem t86160_ok : checkTreeNode 12 85 11 [1,3,0,8,0,2,10,9,6,7,5] [] [] t86160 = true := by
  decide +kernel
def t86159 : CertTree := (.conflictDup 4 6 9 11)
theorem t86159_ok : checkTreeNode 12 85 11 [1,3,0,8,10,2,0,9,6,7,5] [] [] t86159 = true := by
  decide +kernel
def t86158 : CertTree := (.conflictDup 2 4 8 11)
theorem t86158_ok : checkTreeNode 12 85 11 [1,3,10,8,0,2,0,9,6,7,5] [] [] t86158 = true := by
  decide +kernel
def t86157 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86157_ok : checkTreeNode 12 85 11 [1,3,0,8,0,2,0,9,6,7,5] [10] [] t86157 = true := by
  decide +kernel
def t86156 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t86156_ok : checkTreeNode 12 85 11 [1,3,0,8,0,2,9,10,6,7,5] [] [] t86156 = true := by
  decide +kernel
def t86155 : CertTree := (.conflictDup 4 6 9 11)
theorem t86155_ok : checkTreeNode 12 85 11 [1,3,0,8,10,2,9,0,6,7,5] [] [] t86155 = true := by
  decide +kernel
def t86154 : CertTree := (.conflictDup 2 4 8 11)
theorem t86154_ok : checkTreeNode 12 85 11 [1,3,10,8,0,2,9,0,6,7,5] [] [] t86154 = true := by
  decide +kernel
def t86153 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t86153_ok : checkTreeNode 12 85 11 [1,3,0,8,0,2,9,0,6,7,5] [10] [] t86153 = true := by
  decide +kernel
def t86152 : CertTree := (.advance 4 6 t123151)
theorem t86152_ok : checkTreeNode 12 85 11 [1,3,0,8,9,2,0,10,6,7,5] [] [] t86152 = true := by
  dsimp only [t86152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123151_ok]
  decide +kernel
def t86151 : CertTree := (.conflictDup 5 7 9 11)
theorem t86151_ok : checkTreeNode 12 85 11 [1,3,0,8,9,2,10,0,6,7,5] [] [] t86151 = true := by
  decide +kernel
def t86150 : CertTree := (.conflictDup 2 4 8 11)
theorem t86150_ok : checkTreeNode 12 85 11 [1,3,10,8,9,2,0,0,6,7,5] [] [] t86150 = true := by
  decide +kernel
def t86149 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t86149_ok : checkTreeNode 12 85 11 [1,3,0,8,9,2,0,0,6,7,5] [10] [] t86149 = true := by
  decide +kernel
def t86148 : CertTree := (.branch false t123147 [(2,t123148),(3,t123149),(6,t123150)])
theorem t86148_ok : checkTreeNode 12 85 11 [1,3,0,0,8,2,0,7,6,9,5] [] [] t86148 = true := by
  dsimp only [t86148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123147_ok,t123148_ok,t123149_ok,t123150_ok]
  decide +kernel
def t86147 : CertTree := (.conflictDup 5 8 8 11)
theorem t86147_ok : checkTreeNode 12 85 11 [1,3,0,0,0,2,7,10,6,8,5] [] [] t86147 = true := by
  decide +kernel
def t86146 : CertTree := (.conflictDup 4 7 8 11)
theorem t86146_ok : checkTreeNode 12 85 11 [1,3,0,0,10,2,7,0,6,8,5] [] [] t86146 = true := by
  decide +kernel
def t86145 : CertTree := (.branch false t123143 [(2,t123144),(4,t123145),(7,t123146)])
theorem t86145_ok : checkTreeNode 12 85 11 [1,3,0,10,0,2,7,0,6,8,5] [] [] t86145 = true := by
  dsimp only [t86145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123143_ok,t123144_ok,t123145_ok,t123146_ok]
  decide +kernel
def t86144 : CertTree := (.conflictDup 1 3 9 11)
theorem t86144_ok : checkTreeNode 12 85 11 [1,3,10,0,0,2,7,0,6,8,5] [] [] t86144 = true := by
  decide +kernel
def t86143 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t86143_ok : checkTreeNode 12 85 11 [1,3,0,0,0,2,7,0,6,8,5] [10] [] t86143 = true := by
  decide +kernel
def t86142 : CertTree := (.branch false t123139 [(2,t123140),(3,t123141),(6,t123142)])
theorem t86142_ok : checkTreeNode 12 85 11 [1,3,0,0,7,2,0,10,6,8,5] [] [] t86142 = true := by
  dsimp only [t86142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123139_ok,t123140_ok,t123141_ok,t123142_ok]
  decide +kernel
def t86141 : CertTree := (.conflictDup 4 7 8 11)
theorem t86141_ok : checkTreeNode 12 85 11 [1,3,0,0,7,2,10,0,6,8,5] [] [] t86141 = true := by
  decide +kernel
def t86140 : CertTree := (.conflictDup 3 6 8 11)
theorem t86140_ok : checkTreeNode 12 85 11 [1,3,0,10,7,2,0,0,6,8,5] [] [] t86140 = true := by
  decide +kernel
def t86139 : CertTree := (.conflictDup 1 3 9 11)
theorem t86139_ok : checkTreeNode 12 85 11 [1,3,10,0,7,2,0,0,6,8,5] [] [] t86139 = true := by
  decide +kernel
def t86138 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t86138_ok : checkTreeNode 12 85 11 [1,3,0,0,7,2,0,0,6,8,5] [10] [] t86138 = true := by
  decide +kernel
def t86137 : CertTree := (.conflictDup 6 8 8 11)
theorem t86137_ok : checkTreeNode 12 85 11 [1,3,0,7,0,2,10,9,6,8,5] [] [] t86137 = true := by
  decide +kernel
def t86136 : CertTree := (.conflictDup 3 6 8 11)
theorem t86136_ok : checkTreeNode 12 85 11 [1,3,0,7,10,2,0,9,6,8,5] [] [] t86136 = true := by
  decide +kernel
def t86135 : CertTree := (.conflictDup 1 3 9 11)
theorem t86135_ok : checkTreeNode 12 85 11 [1,3,10,7,0,2,0,9,6,8,5] [] [] t86135 = true := by
  decide +kernel
def t86134 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86134_ok : checkTreeNode 12 85 11 [1,3,0,7,0,2,0,9,6,8,5] [10] [] t86134 = true := by
  decide +kernel
def t86133 : CertTree := (.conflictDup 6 8 8 11)
theorem t86133_ok : checkTreeNode 12 85 11 [1,3,0,7,0,2,9,10,6,8,5] [] [] t86133 = true := by
  decide +kernel
def t86132 : CertTree := (.conflictDup 3 6 8 11)
theorem t86132_ok : checkTreeNode 12 85 11 [1,3,0,7,10,2,9,0,6,8,5] [] [] t86132 = true := by
  decide +kernel
def t86131 : CertTree := (.conflictDup 1 3 9 11)
theorem t86131_ok : checkTreeNode 12 85 11 [1,3,10,7,0,2,9,0,6,8,5] [] [] t86131 = true := by
  decide +kernel
def t86130 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t86130_ok : checkTreeNode 12 85 11 [1,3,0,7,0,2,9,0,6,8,5] [10] [] t86130 = true := by
  decide +kernel
def t86129 : CertTree := (.conflictDup 3 5 7 9)
theorem t86129_ok : checkTreeNode 12 85 11 [1,3,0,7,9,2,0,10,6,8,5] [] [] t86129 = true := by
  decide +kernel
def t86128 : CertTree := (.dual 9997 [(526,p 0x172d0716830941442083c618830c2),(1053,p 0x4a101c318818c2)] [])
theorem t86128_ok : checkTreeNode 12 85 11 [1,3,0,7,9,2,10,0,6,8,5] [] [] t86128 = true := by
  decide +kernel
def t86127 : CertTree := (.conflictDup 1 3 9 11)
theorem t86127_ok : checkTreeNode 12 85 11 [1,3,10,7,9,2,0,0,6,8,5] [] [] t86127 = true := by
  decide +kernel
def t86126 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t86126_ok : checkTreeNode 12 85 11 [1,3,0,7,9,2,0,0,6,8,5] [10] [] t86126 = true := by
  decide +kernel
def t50327 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t50327_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,9,8,6,7,5] [] [] t50327 = true := by
  decide +kernel
def t50326 : CertTree := (.branch false t86168 [(2,t86169),(3,t86170),(6,t86171)])
theorem t50326_ok : checkTreeNode 12 85 10 [1,3,0,0,9,2,0,8,6,7,5] [] [] t50326 = true := by
  dsimp only [t50326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86168_ok,t86169_ok,t86170_ok,t86171_ok]
  decide +kernel
def t50325 : CertTree := (.branch false t86164 [(2,t86165),(4,t86166),(6,t86167)])
theorem t50325_ok : checkTreeNode 12 85 10 [1,3,0,9,0,2,0,8,6,7,5] [] [] t50325 = true := by
  dsimp only [t50325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86164_ok,t86165_ok,t86166_ok,t86167_ok]
  decide +kernel
def t50324 : CertTree := (.conflictDup 1 3 9 11)
theorem t50324_ok : checkTreeNode 12 85 10 [1,3,9,0,0,2,0,8,6,7,5] [] [] t50324 = true := by
  decide +kernel
def t50323 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t50323_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,0,8,6,7,5] [9] [] t50323 = true := by
  decide +kernel
def t50322 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t50322_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,8,9,6,7,5] [] [] t50322 = true := by
  decide +kernel
def t50321 : CertTree := (.dual 10000 [(3333,p 0x890838b1c318818c2),(3334,p 0x84202108)] [])
theorem t50321_ok : checkTreeNode 12 85 10 [1,3,0,0,9,2,8,0,6,7,5] [] [] t50321 = true := by
  decide +kernel
def t50320 : CertTree := (.advance 5 7 t86163)
theorem t50320_ok : checkTreeNode 12 85 10 [1,3,0,9,0,2,8,0,6,7,5] [] [] t50320 = true := by
  dsimp only [t50320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86163_ok]
  decide +kernel
def t50319 : CertTree := (.conflictDup 1 3 9 11)
theorem t50319_ok : checkTreeNode 12 85 10 [1,3,9,0,0,2,8,0,6,7,5] [] [] t50319 = true := by
  decide +kernel
def t50318 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t50318_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,8,0,6,7,5] [9] [] t50318 = true := by
  decide +kernel
def t50317 : CertTree := (.advance 4 6 t86162)
theorem t50317_ok : checkTreeNode 12 85 10 [1,3,0,0,8,2,0,9,6,7,5] [] [] t50317 = true := by
  dsimp only [t50317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86162_ok]
  decide +kernel
def t50316 : CertTree := (.dual 9 [(1,p 0xa92838d1c318818c2),(2,p 0x12840d1c318818c2)] [])
theorem t50316_ok : checkTreeNode 12 85 10 [1,3,0,0,8,2,9,0,6,7,5] [] [] t50316 = true := by
  decide +kernel
def t50315 : CertTree := (.advance 4 6 t86161)
theorem t50315_ok : checkTreeNode 12 85 10 [1,3,0,9,8,2,0,0,6,7,5] [] [] t50315 = true := by
  dsimp only [t50315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86161_ok]
  decide +kernel
def t50314 : CertTree := (.conflictDup 1 3 9 11)
theorem t50314_ok : checkTreeNode 12 85 10 [1,3,9,0,8,2,0,0,6,7,5] [] [] t50314 = true := by
  decide +kernel
def t50313 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t50313_ok : checkTreeNode 12 85 10 [1,3,0,0,8,2,0,0,6,7,5] [9] [] t50313 = true := by
  decide +kernel
def t50312 : CertTree := (.branch false t86157 [(2,t86158),(4,t86159),(6,t86160)])
theorem t50312_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,0,9,6,7,5] [] [] t50312 = true := by
  dsimp only [t50312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86157_ok,t86158_ok,t86159_ok,t86160_ok]
  decide +kernel
def t50311 : CertTree := (.branch false t86153 [(2,t86154),(4,t86155),(7,t86156)])
theorem t50311_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,9,0,6,7,5] [] [] t50311 = true := by
  dsimp only [t50311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86153_ok,t86154_ok,t86155_ok,t86156_ok]
  decide +kernel
def t50310 : CertTree := (.branch false t86149 [(2,t86150),(6,t86151),(7,t86152)])
theorem t50310_ok : checkTreeNode 12 85 10 [1,3,0,8,9,2,0,0,6,7,5] [] [] t50310 = true := by
  dsimp only [t50310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86149_ok,t86150_ok,t86151_ok,t86152_ok]
  decide +kernel
def t50309 : CertTree := (.conflictDup 1 3 9 11)
theorem t50309_ok : checkTreeNode 12 85 10 [1,3,9,8,0,2,0,0,6,7,5] [] [] t50309 = true := by
  decide +kernel
def t50308 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50308_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,0,0,6,7,5] [9] [] t50308 = true := by
  decide +kernel
def t50307 : CertTree := (.advance 4 6 t86148)
theorem t50307_ok : checkTreeNode 12 85 10 [1,3,0,0,8,2,0,7,6,9,5] [] [] t50307 = true := by
  dsimp only [t50307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86148_ok]
  decide +kernel
def t50306 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t50306_ok : checkTreeNode 12 85 10 [1,3,0,0,8,2,9,7,6,0,5] [] [] t50306 = true := by
  decide +kernel
def t50305 : CertTree := (.dual 9999 [(667,p 0xb96a48b520b92730939441c834618830c2),(166,p 0xb96a48b520990730839439c834618830c2),(1500,p 0x5294)] [])
theorem t50305_ok : checkTreeNode 12 85 10 [1,3,0,9,8,2,0,7,6,0,5] [] [] t50305 = true := by
  decide +kernel
def t50304 : CertTree := (.conflictDup 0 3 7 9)
theorem t50304_ok : checkTreeNode 12 85 10 [1,3,9,0,8,2,0,7,6,0,5] [] [] t50304 = true := by
  decide +kernel
def t50303 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t50303_ok : checkTreeNode 12 85 10 [1,3,0,0,8,2,0,7,6,0,5] [9] [] t50303 = true := by
  decide +kernel
def t50302 : CertTree := (.branch false t86143 [(2,t86144),(3,t86145),(4,t86146),(7,t86147)])
theorem t50302_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,7,0,6,8,5] [] [] t50302 = true := by
  dsimp only [t50302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86143_ok,t86144_ok,t86145_ok,t86146_ok,t86147_ok]
  decide +kernel
def t50301 : CertTree := (.branch false t86138 [(2,t86139),(3,t86140),(6,t86141),(7,t86142)])
theorem t50301_ok : checkTreeNode 12 85 10 [1,3,0,0,7,2,0,0,6,8,5] [] [] t50301 = true := by
  dsimp only [t50301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86138_ok,t86139_ok,t86140_ok,t86141_ok,t86142_ok]
  decide +kernel
def t50300 : CertTree := (.branch false t86134 [(2,t86135),(4,t86136),(6,t86137)])
theorem t50300_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,0,9,6,8,5] [] [] t50300 = true := by
  dsimp only [t50300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86134_ok,t86135_ok,t86136_ok,t86137_ok]
  decide +kernel
def t50299 : CertTree := (.branch false t86130 [(2,t86131),(4,t86132),(7,t86133)])
theorem t50299_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,9,0,6,8,5] [] [] t50299 = true := by
  dsimp only [t50299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86130_ok,t86131_ok,t86132_ok,t86133_ok]
  decide +kernel
def t50298 : CertTree := (.branch false t86126 [(2,t86127),(6,t86128),(7,t86129)])
theorem t50298_ok : checkTreeNode 12 85 10 [1,3,0,7,9,2,0,0,6,8,5] [] [] t50298 = true := by
  dsimp only [t50298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86126_ok,t86127_ok,t86128_ok,t86129_ok]
  decide +kernel
def t50297 : CertTree := (.conflictDup 0 3 9 11)
theorem t50297_ok : checkTreeNode 12 85 10 [1,3,9,7,0,2,0,0,6,8,5] [] [] t50297 = true := by
  decide +kernel
def t50296 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50296_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,0,0,6,8,5] [9] [] t50296 = true := by
  decide +kernel
def t26175 : CertTree := (.branch false t50323 [(2,t50324),(3,t50325),(4,t50326),(6,t50327)])
theorem t26175_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,8,6,7,5] [] [] t26175 = true := by
  dsimp only [t26175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50323_ok,t50324_ok,t50325_ok,t50326_ok,t50327_ok]
  decide +kernel
def t26174 : CertTree := (.branch false t50318 [(2,t50319),(3,t50320),(4,t50321),(7,t50322)])
theorem t26174_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,8,0,6,7,5] [] [] t26174 = true := by
  dsimp only [t26174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50318_ok,t50319_ok,t50320_ok,t50321_ok,t50322_ok]
  decide +kernel
def t26173 : CertTree := (.branch false t50313 [(2,t50314),(3,t50315),(6,t50316),(7,t50317)])
theorem t26173_ok : checkTreeNode 12 85 9 [1,3,0,0,8,2,0,0,6,7,5] [] [] t26173 = true := by
  dsimp only [t26173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50313_ok,t50314_ok,t50315_ok,t50316_ok,t50317_ok]
  decide +kernel
def t26172 : CertTree := (.branch false t50308 [(2,t50309),(4,t50310),(6,t50311),(7,t50312)])
theorem t26172_ok : checkTreeNode 12 85 9 [1,3,0,8,0,2,0,0,6,7,5] [] [] t26172 = true := by
  dsimp only [t26172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50308_ok,t50309_ok,t50310_ok,t50311_ok,t50312_ok]
  decide +kernel
def t26171 : CertTree := (.conflictDup 0 3 9 11)
theorem t26171_ok : checkTreeNode 12 85 9 [1,3,8,0,0,2,0,0,6,7,5] [] [] t26171 = true := by
  decide +kernel
def t26170 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t26170_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,0,6,7,5] [8] [] t26170 = true := by
  decide +kernel
def t26169 : CertTree := (.conflictDup 7 9 9 11)
theorem t26169_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,7,6,8,5] [] [] t26169 = true := by
  decide +kernel
def t26168 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t26168_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,8,7,6,0,5] [] [] t26168 = true := by
  decide +kernel
def t26167 : CertTree := (.branch false t50303 [(2,t50304),(3,t50305),(6,t50306),(9,t50307)])
theorem t26167_ok : checkTreeNode 12 85 9 [1,3,0,0,8,2,0,7,6,0,5] [] [] t26167 = true := by
  dsimp only [t26167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50303_ok,t50304_ok,t50305_ok,t50306_ok,t50307_ok]
  decide +kernel
def t26166 : CertTree := (.dual 9996 [(333,p 0x172d4916a41728e626414834618830c2),(334,p 0x172d4916a41320e61e314824418820c2),(666,p 0x172d4916a41120e61e314824418820c2)] [])
theorem t26166_ok : checkTreeNode 12 85 9 [1,3,0,8,0,2,0,7,6,0,5] [] [] t26166 = true := by
  decide +kernel
def t26165 : CertTree := (.dual 9999 [(667,p 0x172d4916a41324e62268a41842082102),(666,p 0x172d4916a41320e61e68a41842082102),(667,p 0x2e52921ce71a2108)] [])
theorem t26165_ok : checkTreeNode 12 85 9 [1,3,8,0,0,2,0,7,6,0,5] [] [] t26165 = true := by
  decide +kernel
def t26164 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t26164_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,7,6,0,5] [8] [] t26164 = true := by
  decide +kernel
def t26163 : CertTree := (.advance 5 7 t50302)
theorem t26163_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,7,0,6,8,5] [] [] t26163 = true := by
  dsimp only [t26163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50302_ok]
  decide +kernel
def t26162 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t26162_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,7,8,6,0,5] [] [] t26162 = true := by
  decide +kernel
def t26161 : CertTree := (.dual 10003 [(417,p 0x172d492e5a0e250612828f34618830c2),(1250,p 0x5cb524990838d1c318818c2),(416,p 0x5cb524990838b1c318818c2)] [])
theorem t26161_ok : checkTreeNode 12 85 9 [1,3,0,0,8,2,7,0,6,0,5] [] [] t26161 = true := by
  decide +kernel
def t26160 : CertTree := (.dual 9999 [(145,p 0x172d492e5a0e2d062641483c718838c2),(869,p 0x172d492a4a0e25061e394824418820c2),(435,p 0x172d4926420e21061e314824418820c2)] [])
theorem t26160_ok : checkTreeNode 12 85 9 [1,3,0,8,0,2,7,0,6,0,5] [] [] t26160 = true := by
  decide +kernel
def t26159 : CertTree := (.dual 10002 [(1429,p 0x172d49264a0e25061e68841842082102),(1428,p 0x2e529221081a2108)] [])
theorem t26159_ok : checkTreeNode 12 85 9 [1,3,8,0,0,2,7,0,6,0,5] [] [] t26159 = true := by
  decide +kernel
def t26158 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t26158_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,7,0,6,0,5] [8] [] t26158 = true := by
  decide +kernel
def t26157 : CertTree := (.advance 4 6 t50301)
theorem t26157_ok : checkTreeNode 12 85 9 [1,3,0,0,7,2,0,0,6,8,5] [] [] t26157 = true := by
  dsimp only [t26157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50301_ok]
  decide +kernel
def t26156 : CertTree := (.dual 4999 [(119,p 0x172d4916a4172ce614729134618830c2),(238,p 0x172d4916a41524e612728f34618830c2),(238,p 0x5ca52478e73091c318818c2),(1310,p 0x5294)] [])
theorem t26156_ok : checkTreeNode 12 85 9 [1,3,0,0,7,2,0,8,6,0,5] [] [] t26156 = true := by
  decide +kernel
def t26155 : CertTree := (.dual 10003 [(417,p 0x172d492e5a0e250612828f34618830c2),(1250,p 0x5cb524990838d1c318818c2),(416,p 0x5cb524990838b1c318818c2)] [])
theorem t26155_ok : checkTreeNode 12 85 9 [1,3,0,0,7,2,8,0,6,0,5] [] [] t26155 = true := by
  decide +kernel
def t26154 : CertTree := (.dual 9998 [(769,p 0x172d492ea92730939439c834618830c2),(769,p 0xb96a4933c739818c6),(1539,p 0x5294)] [])
theorem t26154_ok : checkTreeNode 12 85 9 [1,3,0,8,7,2,0,0,6,0,5] [] [] t26154 = true := by
  decide +kernel
def t26153 : CertTree := (.dual 10000 [(588,p 0x172d492ea92730939478c41862083102),(1177,p 0x172d492678e73073942908),(1176,p 0xa5284210)] [])
theorem t26153_ok : checkTreeNode 12 85 9 [1,3,8,0,7,2,0,0,6,0,5] [] [] t26153 = true := by
  decide +kernel
def t26152 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t26152_ok : checkTreeNode 12 85 9 [1,3,0,0,7,2,0,0,6,0,5] [8] [] t26152 = true := by
  decide +kernel
def t26151 : CertTree := (.branch false t50296 [(2,t50297),(4,t50298),(6,t50299),(7,t50300)])
theorem t26151_ok : checkTreeNode 12 85 9 [1,3,0,7,0,2,0,0,6,8,5] [] [] t26151 = true := by
  dsimp only [t26151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50296_ok,t50297_ok,t50298_ok,t50299_ok,t50300_ok]
  decide +kernel
def t26150 : CertTree := (.dual 9996 [(333,p 0x172d4916a41728e626414834618830c2),(334,p 0x172d4916a41320e61e314824418820c2),(666,p 0x172d4916a41120e61e314824418820c2)] [])
theorem t26150_ok : checkTreeNode 12 85 9 [1,3,0,7,0,2,0,8,6,0,5] [] [] t26150 = true := by
  decide +kernel
def t26149 : CertTree := (.dual 9999 [(145,p 0x172d492e5a0e2d062641483c718838c2),(869,p 0x172d492a4a0e25061e394824418820c2),(435,p 0x172d4926420e21061e314824418820c2)] [])
theorem t26149_ok : checkTreeNode 12 85 9 [1,3,0,7,0,2,8,0,6,0,5] [] [] t26149 = true := by
  decide +kernel
def t26148 : CertTree := (.dual 9998 [(769,p 0x172d492ea92730939439c834618830c2),(769,p 0xb96a4933c739818c6),(1539,p 0x5294)] [])
theorem t26148_ok : checkTreeNode 12 85 9 [1,3,0,7,8,2,0,0,6,0,5] [] [] t26148 = true := by
  decide +kernel
def t26147 : CertTree := (.dual 10001 [(263,p 0x172d492eb9273111ca40c51852882942),(790,p 0x5cb524ba641cc3c62902946),(789,p 0x2e5a924511ce61a2948)] [])
theorem t26147_ok : checkTreeNode 12 85 9 [1,3,8,7,0,2,0,0,6,0,5] [] [] t26147 = true := by
  decide +kernel
def t26146 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t26146_ok : checkTreeNode 12 85 9 [1,3,0,7,0,2,0,0,6,0,5] [8] [] t26146 = true := by
  decide +kernel
def t12886 : CertTree := (.branch false t26170 [(2,t26171),(3,t26172),(4,t26173),(6,t26174),(7,t26175)])
theorem t12886_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,0,0,6,7,5] [] [] t12886 = true := by
  dsimp only [t12886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26170_ok,t26171_ok,t26172_ok,t26173_ok,t26174_ok,t26175_ok]
  decide +kernel
def t12885 : CertTree := (.branch false t26164 [(2,t26165),(3,t26166),(4,t26167),(6,t26168),(9,t26169)])
theorem t12885_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,0,7,6,0,5] [] [] t12885 = true := by
  dsimp only [t12885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26164_ok,t26165_ok,t26166_ok,t26167_ok,t26168_ok,t26169_ok]
  decide +kernel
def t12884 : CertTree := (.branch false t26158 [(2,t26159),(3,t26160),(4,t26161),(7,t26162),(9,t26163)])
theorem t12884_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,7,0,6,0,5] [] [] t12884 = true := by
  dsimp only [t12884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26158_ok,t26159_ok,t26160_ok,t26161_ok,t26162_ok,t26163_ok]
  decide +kernel
def t12883 : CertTree := (.branch false t26152 [(2,t26153),(3,t26154),(6,t26155),(7,t26156),(9,t26157)])
theorem t12883_ok : checkTreeNode 12 85 8 [1,3,0,0,7,2,0,0,6,0,5] [] [] t12883 = true := by
  dsimp only [t12883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26152_ok,t26153_ok,t26154_ok,t26155_ok,t26156_ok,t26157_ok]
  decide +kernel
def t12882 : CertTree := (.branch false t26146 [(2,t26147),(4,t26148),(6,t26149),(7,t26150),(9,t26151)])
theorem t12882_ok : checkTreeNode 12 85 8 [1,3,0,7,0,2,0,0,6,0,5] [] [] t12882 = true := by
  dsimp only [t12882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26146_ok,t26147_ok,t26148_ok,t26149_ok,t26150_ok,t26151_ok]
  decide +kernel
def t12881 : CertTree := (.dual 10002 [(98,p 0x2e5a925d324e62278c41862083102),(196,p 0x2e5a925d324e61e68a41842082102),(294,p 0x2e5a925d320e61e68a41842082102),(196,p 0x2e5a9255320e61e68841842082102),(491,p 0x2e5a924d120e61e68841842082102),(1176,p 0x2e52924cf1ce61a2108)] [])
theorem t12881_ok : checkTreeNode 12 85 8 [1,3,7,0,0,2,0,0,6,0,5] [] [] t12881 = true := by
  decide +kernel
def t12880 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t12880_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,0,0,6,0,5] [7] [] t12880 = true := by
  decide +kernel
def t5603 : CertTree := (.branch false t12880 [(2,t12881),(3,t12882),(4,t12883),(6,t12884),(7,t12885),(9,t12886)])
theorem t5603_ok : checkTreeNode 12 85 7 [1,3,0,0,0,2,0,0,6,0,5] [] [] t5603 = true := by
  dsimp only [t5603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12880_ok,t12881_ok,t12882_ok,t12883_ok,t12884_ok,t12885_ok,t12886_ok]
  decide +kernel
end Pure12L85
