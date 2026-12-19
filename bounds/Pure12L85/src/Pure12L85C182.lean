import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202322 : CertTree := (.conflictDup 2 5 7 10)
theorem t202322_ok : checkTreeNode 12 85 15 [1,10,8,13,2,0,6,14,5,4,3] [] [] t202322 = true := by
  decide +kernel
def t202321 : CertTree := (.dual 3 [(1,p 0x26420e)] [])
theorem t202321_ok : checkTreeNode 12 85 15 [1,10,8,13,2,14,6,0,5,4,3] [] [] t202321 = true := by
  decide +kernel
def t202320 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t202320_ok : checkTreeNode 12 85 15 [1,10,8,13,2,0,6,0,5,4,3] [14] [] t202320 = true := by
  decide +kernel
def t188403 : CertTree := (.conflictDup 1 3 7 9)
theorem t188403_ok : checkTreeNode 12 85 14 [1,10,8,0,2,0,6,13,5,4,3] [] [] t188403 = true := by
  decide +kernel
def t188402 : CertTree := (.conflictDup 0 3 5 7)
theorem t188402_ok : checkTreeNode 12 85 14 [1,10,8,0,2,13,6,0,5,4,3] [] [] t188402 = true := by
  decide +kernel
def t188401 : CertTree := (.branch false t202320 [(5,t202321),(7,t202322)])
theorem t188401_ok : checkTreeNode 12 85 14 [1,10,8,13,2,0,6,0,5,4,3] [] [] t188401 = true := by
  dsimp only [t188401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202320_ok,t202321_ok,t202322_ok]
  decide +kernel
def t188400 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t188400_ok : checkTreeNode 12 85 14 [1,10,8,0,2,0,6,0,5,4,3] [13] [] t188400 = true := by
  decide +kernel
def t161333 : CertTree := (.branch false t188400 [(3,t188401),(5,t188402),(7,t188403)])
theorem t161333_ok : checkTreeNode 12 85 13 [1,10,8,0,2,0,6,0,5,4,3] [] [] t161333 = true := by
  dsimp only [t161333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188400_ok,t188401_ok,t188402_ok,t188403_ok]
  decide +kernel
def t123096 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t123096_ok : checkTreeNode 12 85 12 [1,3,0,9,0,2,8,11,5,7,6] [] [] t123096 = true := by
  decide +kernel
def t123095 : CertTree := (.conflictDup 4 6 9 11)
theorem t123095_ok : checkTreeNode 12 85 12 [1,3,0,9,11,2,8,0,5,7,6] [] [] t123095 = true := by
  decide +kernel
def t123094 : CertTree := (.dual 20 [(1,p 0x2e4a0e25061e3148),(3,p 0x26420e21061e3148)] [])
theorem t123094_ok : checkTreeNode 12 85 12 [1,3,11,9,0,2,8,0,5,7,6] [] [] t123094 = true := by
  decide +kernel
def t123093 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123093_ok : checkTreeNode 12 85 12 [1,3,0,9,0,2,8,0,5,7,6] [11] [] t123093 = true := by
  decide +kernel
def t123092 : CertTree := (.advance 8 11 t161333)
theorem t123092_ok : checkTreeNode 12 85 12 [1,10,8,0,2,0,6,0,5,4,3] [] [] t123092 = true := by
  dsimp only [t123092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161333_ok]
  decide +kernel
def t86030 : CertTree := (.branch false t123093 [(2,t123094),(4,t123095),(7,t123096)])
theorem t86030_ok : checkTreeNode 12 85 11 [1,3,0,9,0,2,8,0,5,7,6] [] [] t86030 = true := by
  dsimp only [t86030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123093_ok,t123094_ok,t123095_ok,t123096_ok]
  decide +kernel
def t86029 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t86029_ok : checkTreeNode 12 85 11 [1,3,0,8,0,2,9,10,5,7,6] [] [] t86029 = true := by
  decide +kernel
def t86028 : CertTree := (.conflictDup 3 5 8 11)
theorem t86028_ok : checkTreeNode 12 85 11 [1,3,0,8,10,2,9,0,5,7,6] [] [] t86028 = true := by
  decide +kernel
def t86027 : CertTree := (.conflictDup 1 3 9 11)
theorem t86027_ok : checkTreeNode 12 85 11 [1,3,10,8,0,2,9,0,5,7,6] [] [] t86027 = true := by
  decide +kernel
def t86026 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t86026_ok : checkTreeNode 12 85 11 [1,3,0,8,0,2,9,0,5,7,6] [10] [] t86026 = true := by
  decide +kernel
def t86025 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t86025_ok : checkTreeNode 12 85 11 [1,0,8,0,2,0,6,10,5,4,3] [] [] t86025 = true := by
  decide +kernel
def t86024 : CertTree := (.conflictDup 4 6 8 11)
theorem t86024_ok : checkTreeNode 12 85 11 [1,0,8,0,2,10,6,0,5,4,3] [] [] t86024 = true := by
  decide +kernel
def t86023 : CertTree := (.conflictDup 3 5 8 11)
theorem t86023_ok : checkTreeNode 12 85 11 [1,0,8,10,2,0,6,0,5,4,3] [] [] t86023 = true := by
  decide +kernel
def t86022 : CertTree := (.advance 0 2 t123092)
theorem t86022_ok : checkTreeNode 12 85 11 [1,10,8,0,2,0,6,0,5,4,3] [] [] t86022 = true := by
  dsimp only [t86022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123092_ok]
  decide +kernel
def t86021 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t86021_ok : checkTreeNode 12 85 11 [1,0,8,0,2,0,6,0,5,4,3] [10] [] t86021 = true := by
  decide +kernel
def t50188 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t50188_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,8,9,5,7,6] [] [] t50188 = true := by
  decide +kernel
def t50187 : CertTree := (.dual 9 [(1,p 0xa92838d1c318818c2),(2,p 0x12840d1c318818c2)] [])
theorem t50187_ok : checkTreeNode 12 85 10 [1,3,0,0,9,2,8,0,5,7,6] [] [] t50187 = true := by
  decide +kernel
def t50186 : CertTree := (.advance 5 7 t86030)
theorem t50186_ok : checkTreeNode 12 85 10 [1,3,0,9,0,2,8,0,5,7,6] [] [] t50186 = true := by
  dsimp only [t50186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86030_ok]
  decide +kernel
def t50185 : CertTree := (.conflictDup 0 3 9 11)
theorem t50185_ok : checkTreeNode 12 85 10 [1,3,9,0,0,2,8,0,5,7,6] [] [] t50185 = true := by
  decide +kernel
def t50184 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t50184_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,8,0,5,7,6] [9] [] t50184 = true := by
  decide +kernel
def t50183 : CertTree := (.dual 10002 [(238,p 0x172ce62a494834618830c2),(1191,p 0x1120e61e314824418820c2)] [])
theorem t50183_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,0,9,5,7,6] [] [] t50183 = true := by
  decide +kernel
def t50182 : CertTree := (.branch false t86026 [(2,t86027),(4,t86028),(7,t86029)])
theorem t50182_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,9,0,5,7,6] [] [] t50182 = true := by
  dsimp only [t50182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86026_ok,t86027_ok,t86028_ok,t86029_ok]
  decide +kernel
def t50181 : CertTree := (.dual 9996 [(208,p 0x2eb96730939441c834618830c2),(625,p 0x2ea94730839439c834618830c2)] [])
theorem t50181_ok : checkTreeNode 12 85 10 [1,3,0,8,9,2,0,0,5,7,6] [] [] t50181 = true := by
  decide +kernel
def t50180 : CertTree := (.conflictDup 0 3 9 11)
theorem t50180_ok : checkTreeNode 12 85 10 [1,3,9,8,0,2,0,0,5,7,6] [] [] t50180 = true := by
  decide +kernel
def t50179 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50179_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,0,0,5,7,6] [9] [] t50179 = true := by
  decide +kernel
def t50178 : CertTree := (.branch false t86021 [(1,t86022),(3,t86023),(5,t86024),(7,t86025)])
theorem t50178_ok : checkTreeNode 12 85 10 [1,0,8,0,2,0,6,0,5,4,3] [] [] t50178 = true := by
  dsimp only [t50178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86021_ok,t86022_ok,t86023_ok,t86024_ok,t86025_ok]
  decide +kernel
def t26064 : CertTree := (.conflictDup 7 9 9 11)
theorem t26064_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,8,5,7,6] [] [] t26064 = true := by
  decide +kernel
def t26063 : CertTree := (.branch false t50184 [(2,t50185),(3,t50186),(4,t50187),(7,t50188)])
theorem t26063_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,8,0,5,7,6] [] [] t26063 = true := by
  dsimp only [t26063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50184_ok,t50185_ok,t50186_ok,t50187_ok,t50188_ok]
  decide +kernel
def t26062 : CertTree := (.dual 10001 [(1429,p 0x55120e60e728d24318818c2),(1428,p 0x2678e730d1c318818c2)] [])
theorem t26062_ok : checkTreeNode 12 85 9 [1,3,0,0,8,2,0,0,5,7,6] [] [] t26062 = true := by
  decide +kernel
def t26061 : CertTree := (.branch false t50179 [(2,t50180),(4,t50181),(6,t50182),(7,t50183)])
theorem t26061_ok : checkTreeNode 12 85 9 [1,3,0,8,0,2,0,0,5,7,6] [] [] t26061 = true := by
  dsimp only [t26061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50179_ok,t50180_ok,t50181_ok,t50182_ok,t50183_ok]
  decide +kernel
def t26060 : CertTree := (.conflictDup 0 3 8 10)
theorem t26060_ok : checkTreeNode 12 85 9 [1,3,8,0,0,2,0,0,5,7,6] [] [] t26060 = true := by
  decide +kernel
def t26059 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t26059_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,0,5,7,6] [8] [] t26059 = true := by
  decide +kernel
def t26058 : CertTree := (.conflictDup 7 9 9 11)
theorem t26058_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,5,8,7,6] [] [] t26058 = true := by
  decide +kernel
def t26057 : CertTree := (.conflictDup 6 8 9 11)
theorem t26057_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,8,5,0,7,6] [] [] t26057 = true := by
  decide +kernel
def t26056 : CertTree := (.dual 33 [(2,p 0xb96941528e612728f34618830c2),(1,p 0xb96941320e610728d24418820c2),(1,p 0x5494a078e73091c318818c2)] [])
theorem t26056_ok : checkTreeNode 12 85 9 [1,3,0,0,8,2,0,5,0,7,6] [] [] t26056 = true := by
  decide +kernel
def t26055 : CertTree := (.dual 10002 [(238,p 0xb96941524e622414834618830c2),(357,p 0xb96941324e622394824418820c2),(834,p 0xb96941120e61e314824418820c2)] [])
theorem t26055_ok : checkTreeNode 12 85 9 [1,3,0,8,0,2,0,5,0,7,6] [] [] t26055 = true := by
  decide +kernel
def t26054 : CertTree := (.dual 10002 [(1429,p 0xb94941120e61e68841842082102),(1428,p 0x992940f1ce61a2108)] [])
theorem t26054_ok : checkTreeNode 12 85 9 [1,3,8,0,0,2,0,5,0,7,6] [] [] t26054 = true := by
  decide +kernel
def t26053 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t26053_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,5,0,7,6] [8] [] t26053 = true := by
  decide +kernel
def t26052 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t26052_ok : checkTreeNode 12 85 9 [1,0,0,0,2,0,6,8,5,4,3] [] [] t26052 = true := by
  decide +kernel
def t26051 : CertTree := (.dual 10000 [(476,p 0x5cb41c5a0c29052279a3082),(1191,p 0x1121071638e1882),(238,p 0x1638a1082)] [])
theorem t26051_ok : checkTreeNode 12 85 9 [1,0,0,0,2,8,6,0,5,4,3] [] [] t26051 = true := by
  decide +kernel
def t26050 : CertTree := (.dual 9998 [(882,p 0x5cb41c99062873106962882),(294,p 0x421034631438a1082),(148,p 0x34631438a1082),(294,p 0x631838a1082),(441,p 0x38a1082),(294,p 0xa1082)] [])
theorem t26050_ok : checkTreeNode 12 85 9 [1,0,0,8,2,0,6,0,5,4,3] [] [] t26050 = true := by
  decide +kernel
def t26049 : CertTree := (.advance 8 10 t50178)
theorem t26049_ok : checkTreeNode 12 85 9 [1,0,8,0,2,0,6,0,5,4,3] [] [] t26049 = true := by
  dsimp only [t26049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50178_ok]
  decide +kernel
def t26048 : CertTree := (.conflictDup 0 2 8 10)
theorem t26048_ok : checkTreeNode 12 85 9 [1,8,0,0,2,0,6,0,5,4,3] [] [] t26048 = true := by
  decide +kernel
def t26047 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t26047_ok : checkTreeNode 12 85 9 [1,0,0,0,2,0,6,0,5,4,3] [8] [] t26047 = true := by
  decide +kernel
def t12837 : CertTree := (.branch false t26059 [(2,t26060),(3,t26061),(4,t26062),(6,t26063),(7,t26064)])
theorem t12837_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,0,0,5,7,6] [] [] t12837 = true := by
  dsimp only [t12837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26059_ok,t26060_ok,t26061_ok,t26062_ok,t26063_ok,t26064_ok]
  decide +kernel
def t12836 : CertTree := (.dual 9998 [(769,p 0x2e5a922d482649cc44d2c418820c2),(769,p 0x2e5a922d482241cc3cd24418820c2),(770,p 0xa528294a)] [])
theorem t12836_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,0,7,5,0,6] [] [] t12836 = true := by
  decide +kernel
def t12835 : CertTree := (.dual 9999 [(270,p 0x2e5a925cb41c5a0c4cf3c618830c2),(811,p 0x2e5a9254941c4a0c3cf24418820c2),(541,p 0x5ca52442103491c318818c2)] [])
theorem t12835_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,7,0,5,0,6] [] [] t12835 = true := by
  decide +kernel
def t12834 : CertTree := (.dual 10003 [(667,p 0x2e5a925d528e612728f34618830c2),(666,p 0x2e5a924cf1ce60e728b1c318818c2)] [])
theorem t12834_ok : checkTreeNode 12 85 8 [1,3,0,0,7,2,0,0,5,0,6] [] [] t12834 = true := by
  decide +kernel
def t12833 : CertTree := (.dual 10002 [(417,p 0x2e5a925d528e622394834618830c2),(416,p 0x2e5a925d324e61e394824418820c2),(417,p 0x2e5a9255120e61e314824418820c2)] [])
theorem t12833_ok : checkTreeNode 12 85 8 [1,3,0,7,0,2,0,0,5,0,6] [] [] t12833 = true := by
  decide +kernel
def t12832 : CertTree := (.dual 9999 [(180,p 0x2e5a925d72ce62678c41862083102),(901,p 0x2e5a925d320e61e68a41842082102),(90,p 0x2e5a924d120e61e68841842082102),(811,p 0x2e529244f1ce61a2108)] [])
theorem t12832_ok : checkTreeNode 12 85 8 [1,3,7,0,0,2,0,0,5,0,6] [] [] t12832 = true := by
  decide +kernel
def t12831 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t12831_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,0,0,5,0,6] [7] [] t12831 = true := by
  decide +kernel
def t12830 : CertTree := (.branch false t26053 [(2,t26054),(3,t26055),(4,t26056),(6,t26057),(8,t26058)])
theorem t12830_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,0,5,0,7,6] [] [] t12830 = true := by
  dsimp only [t12830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26053_ok,t26054_ok,t26055_ok,t26056_ok,t26057_ok,t26058_ok]
  decide +kernel
def t12829 : CertTree := (.dual 9998 [(769,p 0x2e5a922d482649cc44d2c418820c2),(769,p 0x2e5a922d482241cc3cd24418820c2),(770,p 0xa528294a)] [])
theorem t12829_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,0,5,7,0,6] [] [] t12829 = true := by
  decide +kernel
def t12828 : CertTree := (.dual 9999 [(357,p 0x2eb96940b49c5a4c4d13c618830c2),(357,p 0x2eb96940a49c4a4c44d24418820c2),(1072,p 0xba64a503491c318818c2)] [])
theorem t12828_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,7,5,0,0,6] [] [] t12828 = true := by
  decide +kernel
def t12827 : CertTree := (.dual 9997 [(256,p 0x2eb9694172ce614728f34618830c2),(513,p 0x2eb96941528e612728f34618830c2),(769,p 0x5494a418c6)] [])
theorem t12827_ok : checkTreeNode 12 85 8 [1,3,0,0,7,2,0,5,0,0,6] [] [] t12827 = true := by
  decide +kernel
def t12826 : CertTree := (.dual 25 [(1,p 0x2eb96941728e622414834618830c2),(1,p 0x2eb96941320e61e31482c418820c2),(1,p 0x2eb96941320e61e314824418820c2)] [])
theorem t12826_ok : checkTreeNode 12 85 8 [1,3,0,7,0,2,0,5,0,0,6] [] [] t12826 = true := by
  decide +kernel
def t12825 : CertTree := (.dual 33 [(1,p 0x2eb96941524e62268c41862083102),(3,p 0x2eb96941320e61e68841842082102),(3,p 0xb92948f1ce61a2108)] [])
theorem t12825_ok : checkTreeNode 12 85 8 [1,3,7,0,0,2,0,5,0,0,6] [] [] t12825 = true := by
  decide +kernel
def t12824 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t12824_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,0,5,0,0,6] [7] [] t12824 = true := by
  decide +kernel
def t12823 : CertTree := (.branch false t26047 [(1,t26048),(2,t26049),(3,t26050),(5,t26051),(7,t26052)])
theorem t12823_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,6,0,5,4,3] [] [] t12823 = true := by
  dsimp only [t12823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26047_ok,t26048_ok,t26049_ok,t26050_ok,t26051_ok,t26052_ok]
  decide +kernel
def t5588 : CertTree := (.branch false t12831 [(2,t12832),(3,t12833),(4,t12834),(6,t12835),(7,t12836),(9,t12837)])
theorem t5588_ok : checkTreeNode 12 85 7 [1,3,0,0,0,2,0,0,5,0,6] [] [] t5588 = true := by
  dsimp only [t5588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12831_ok,t12832_ok,t12833_ok,t12834_ok,t12835_ok,t12836_ok,t12837_ok]
  decide +kernel
def t5587 : CertTree := (.dual 9996 [(370,p 0xb96b50b5a4bae51cc4cf34618830c2),(741,p 0xb96b50b5a4aa641cc3cd24418820c2),(370,p 0xb96b50b5a499e39cc34b1c318818c2)] [])
theorem t5587_ok : checkTreeNode 12 85 7 [1,3,0,0,0,2,0,0,5,6,0] [] [] t5587 = true := by
  decide +kernel
def t5586 : CertTree := (.dual 10001 [(127,p 0xbae5a922d482e59cc5533c718838c2),(126,p 0xbae5a922d482e59cc4cf34618830c2),(253,p 0xbae5a922d482641cc3cd2c418820c2),(633,p 0xbae5a922d482241cc3cd24418820c2),(507,p 0x2eb96a48f1ce61a48e18c4),(3417,p 0x5ad6)] [])
theorem t5586_ok : checkTreeNode 12 85 7 [1,3,0,0,0,2,0,6,5,0,0] [] [] t5586 = true := by
  decide +kernel
def t5585 : CertTree := (.dual 10002 [(213,p 0xbae5a925cb41c5a0c5513c718838c2),(851,p 0xbae5a9254941c420c3cd24418820c2),(213,p 0x5d72d49264a0e3cb24318818c2),(212,p 0x5d72d4926420e3cb24318818c2),(1702,p 0x2e5294)] [])
theorem t5585_ok : checkTreeNode 12 85 7 [1,3,0,0,0,2,6,0,5,0,0] [] [] t5585 = true := by
  decide +kernel
def t5584 : CertTree := (.dual 9998 [(294,p 0xbae5a925d728e61472913c618830c2),(294,p 0xbae5a925d524e612728f34618830c2),(294,p 0xbae5a924d11ce60e728d1c318818c2),(294,p 0xbae5a924cf1ce60e728d1c318818c2),(883,p 0xb96a50842018c6),(882,p 0x2e5294)] [])
theorem t5584_ok : checkTreeNode 12 85 7 [1,3,0,0,6,2,0,0,5,0,0] [] [] t5584 = true := by
  decide +kernel
def t5583 : CertTree := (.dual 9997 [(169,p 0xbae5a925d728e626414834618830c2),(113,p 0xbae5a925d524e61e394834618830c2),(509,p 0xbae5a925d320e61e39482c418820c2),(508,p 0xbae5a9255320e61e314824418820c2),(2091,p 0x2e5294)] [])
theorem t5583_ok : checkTreeNode 12 85 7 [1,3,0,6,0,2,0,0,5,0,0] [] [] t5583 = true := by
  decide +kernel
def t5582 : CertTree := (.dual 10002 [(286,p 0xbae5a925d724e62278c41852082902),(857,p 0xbae5a925d320e61e68a41842082102),(857,p 0xbae529244f1ce61a2108)] [])
theorem t5582_ok : checkTreeNode 12 85 7 [1,3,6,0,0,2,0,0,5,0,0] [] [] t5582 = true := by
  decide +kernel
def t5581 : CertTree := (.dual 48 [(2,p 0x175cb524bae49cc44f34518828c2),(1,p 0x175cb524ba641cc3cd2c418820c2),(2,p 0x175cb524ba241cc3cd24418820c2),(3,p 0x175cb5248a239cc34b1c318818c2),(1,p 0xb96a5111ce7162108),(15,p 0x5ad6)] [])
theorem t5581_ok : checkTreeNode 12 85 7 [1,3,0,0,0,2,0,0,5,0,0] [6] [] t5581 = true := by
  decide +kernel
def t5580 : CertTree := (.branch false t12824 [(2,t12825),(3,t12826),(4,t12827),(6,t12828),(8,t12829),(9,t12830)])
theorem t5580_ok : checkTreeNode 12 85 7 [1,3,0,0,0,2,0,5,0,0,6] [] [] t5580 = true := by
  dsimp only [t5580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12824_ok,t12825_ok,t12826_ok,t12827_ok,t12828_ok,t12829_ok,t12830_ok]
  decide +kernel
def t5579 : CertTree := (.dual 9999 [(196,p 0xb96b5172d282e51cc4cf34618830c2),(196,p 0xb96b5172d282a51cc44f34618830c2),(392,p 0xb96b5172d282641cc44d24418820c2),(392,p 0xb96b5172d282241cc3cd24418820c2),(197,p 0xb96b51525282239cc3491c318818c2)] [])
theorem t5579_ok : checkTreeNode 12 85 7 [1,3,0,0,0,2,0,5,0,6,0] [] [] t5579 = true := by
  decide +kernel
def t5578 : CertTree := (.dual 10003 [(357,p 0xbae5a922d482e49cc44d2c418820c2),(1072,p 0xbae5a922d482641cc3cd2c418820c2),(357,p 0x5ca528314a),(357,p 0x5ca528294a)] [])
theorem t5578_ok : checkTreeNode 12 85 7 [1,3,0,0,0,2,0,5,6,0,0] [] [] t5578 = true := by
  decide +kernel
def t5577 : CertTree := (.dual 9999 [(109,p 0xbaeb96940b49c524c44f34518828c2),(656,p 0xbaeb96940b49c4a4c44f34518828c2),(109,p 0xbaeb96940b49c4a4c44d2c418820c2),(55,p 0x5d75cb4a04a4e3cd2c418820c2),(109,p 0x5d75cb4a04a4e3c924418820c2),(164,p 0x5cb528294a1c318818c2),(4590,p 0x5ad6)] [])
theorem t5577_ok : checkTreeNode 12 85 7 [1,3,0,0,0,2,6,5,0,0,0] [] [] t5577 = true := by
  decide +kernel
def t5576 : CertTree := (.dual 9998 [(294,p 0xbaeb96941728e61472913c618830c2),(294,p 0xbaeb96941524e612728f34618830c2),(294,p 0xbaeb9294111ce60e728d1c318818c2),(294,p 0xbaeb92940f1ce60e728d1c318818c2),(883,p 0x175c94a418c6),(882,p 0x2e5294)] [])
theorem t5576_ok : checkTreeNode 12 85 7 [1,3,0,0,6,2,0,5,0,0,0] [] [] t5576 = true := by
  decide +kernel
def t5575 : CertTree := (.dual 16 [(1,p 0xbaeb96941724e622394834518828c2),(1,p 0xbaeb96941120e61e314824418820c2)] [])
theorem t5575_ok : checkTreeNode 12 85 7 [1,3,0,6,0,2,0,5,0,0,0] [] [] t5575 = true := by
  decide +kernel
def t5574 : CertTree := (.dual 10003 [(233,p 0xbaeb96941528e62688e41862083102),(310,p 0xbaeb96941524e62268841842082102),(697,p 0xbaeb96941120e61e68841842082102),(465,p 0xbae4a521ce71a2108)] [])
theorem t5574_ok : checkTreeNode 12 85 7 [1,3,6,0,0,2,0,5,0,0,0] [] [] t5574 = true := by
  decide +kernel
def t5573 : CertTree := (.dual 48 [(2,p 0x175d72d282e49cc44f34518828c2),(1,p 0x175d72d282641cc3cd2c418820c2),(2,p 0x175d72d282241cc3cd24418820c2),(3,p 0x5d72d292239cc34b1c318818c2),(1,p 0x2e5a941ce7162108),(15,p 0x5ad6)] [])
theorem t5573_ok : checkTreeNode 12 85 7 [1,3,0,0,0,2,0,5,0,0,0] [6] [] t5573 = true := by
  decide +kernel
def t5572 : CertTree := (.dual 10001 [(234,p 0x5d71cc51e6922082),(351,p 0x54f1cc51a5922082),(351,p 0x4cf1cc51a58e1882),(204,p 0x4cf1cc51a48e1882),(410,p 0x3cf18c51648e1882),(146,p 0x3cf18c51648a1082),(29,p 0x3cf18c51638a1082),(1140,p 0xf18c61238a1082)] [])
theorem t5572_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,0,6,5,4,3] [] [] t5572 = true := by
  decide +kernel
def t5571 : CertTree := (.advance 9 11 t12823)
theorem t5571_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,6,0,5,4,3] [] [] t5571 = true := by
  dsimp only [t5571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12823_ok]
  decide +kernel
def t5570 : CertTree := (.dual 10001 [(110,p 0xbae59cc2ce52279a3082),(769,p 0xba239cc1ce51a58e1882),(275,p 0xa9e39cc1ce51a58e1882),(384,p 0xa9e39cc1ce51a38e1882),(330,p 0xa9e39cc1ce51638e1882),(275,p 0x99e39cc1ce51638e1882),(384,p 0x99e39cc1ce51638a1082)] [])
theorem t5570_ok : checkTreeNode 12 85 7 [1,0,0,0,2,6,0,0,5,4,3] [] [] t5570 = true := by
  decide +kernel
def t5569 : CertTree := (.dual 10002 [(455,p 0xbae99062873106962882),(454,p 0xbae78e62873106962882),(455,p 0x89e68c628631048a1082),(909,p 0x44f18c60a1082)] [])
theorem t5569_ok : checkTreeNode 12 85 7 [1,0,0,6,2,0,0,0,5,4,3] [] [] t5569 = true := by
  decide +kernel
def t5568 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t5568_ok : checkTreeNode 12 85 7 [1,0,6,0,2,0,0,0,5,4,3] [] [] t5568 = true := by
  decide +kernel
def t5567 : CertTree := (.conflictDup 0 2 9 11)
theorem t5567_ok : checkTreeNode 12 85 7 [1,6,0,0,2,0,0,0,5,4,3] [] [] t5567 = true := by
  decide +kernel
def t5566 : CertTree := (.dual 48 [(2,p 0x175d320c51e6962882),(1,p 0x174d11cc51a5922082),(2,p 0x174511cc51a4922082),(3,p 0x1144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t5566_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,0,0,5,4,3] [6] [] t5566 = true := by
  decide +kernel
def t2018 : CertTree := (.branch false t5581 [(2,t5582),(3,t5583),(4,t5584),(6,t5585),(7,t5586),(9,t5587),(10,t5588)])
theorem t2018_ok : checkTreeNode 12 85 6 [1,3,0,0,0,2,0,0,5,0,0] [] [] t2018 = true := by
  dsimp only [t2018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5581_ok,t5582_ok,t5583_ok,t5584_ok,t5585_ok,t5586_ok,t5587_ok,t5588_ok]
  decide +kernel
def t2017 : CertTree := (.branch false t5573 [(2,t5574),(3,t5575),(4,t5576),(6,t5577),(8,t5578),(9,t5579),(10,t5580)])
theorem t2017_ok : checkTreeNode 12 85 6 [1,3,0,0,0,2,0,5,0,0,0] [] [] t2017 = true := by
  dsimp only [t2017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5573_ok,t5574_ok,t5575_ok,t5576_ok,t5577_ok,t5578_ok,t5579_ok,t5580_ok]
  decide +kernel
def t2016 : CertTree := (.dual 10001 [(286,p 0x175d75cb41c5a0c4d13c718838c2),(228,p 0x175d754941c4a0c3cf24418820c2),(229,p 0x175d754941c4a0c3cd24418820c2),(228,p 0x175d74c841c420c3cd24418820c2),(400,p 0x175d74c841c420c3c924318818c2),(572,p 0xbaa4a52)] [])
theorem t2016_ok : checkTreeNode 12 85 6 [1,3,0,0,0,2,5,0,0,0,0] [] [] t2016 = true := by
  decide +kernel
def t2015 : CertTree := (.dual 9998 [(294,p 0x175d75d728e61472913c618830c2),(294,p 0x175d75d524e612728f34618830c2),(294,p 0x175d74d11ce60e728d1c318818c2),(294,p 0x175d74cf1ce60e728d1c318818c2),(883,p 0x5d74c842018c6),(882,p 0x2e5294)] [])
theorem t2015_ok : checkTreeNode 12 85 6 [1,3,0,0,5,2,0,0,0,0,0] [] [] t2015 = true := by
  decide +kernel
def t2014 : CertTree := (.dual 10003 [(417,p 0x175d75d72ce622414834618830c2),(833,p 0x175d755120e61e314824418820c2),(833,p 0xbaa4a52),(834,p 0x2e5294)] [])
theorem t2014_ok : checkTreeNode 12 85 6 [1,3,0,5,0,2,0,0,0,0,0] [] [] t2014 = true := by
  decide +kernel
def t2013 : CertTree := (.dual 10000 [(81,p 0x175d75d528e62268c41842082102),(204,p 0x175d75d324e62268c41842082102),(81,p 0x175d75d324e62268a41842082102),(569,p 0x175d75d320e61e68a41842082102),(81,p 0x5d75d74c83987922106),(244,p 0x5d75533c73986922106),(1260,p 0x5d74d13c73986922106),(244,p 0x5d74c8420314a),(2439,p 0x5ad6)] [])
theorem t2013_ok : checkTreeNode 12 85 6 [1,3,5,0,0,2,0,0,0,0,0] [] [] t2013 = true := by
  decide +kernel
def t2012 : CertTree := (.dual 48 [(2,p 0x2ebaebae49cc44f34518828c2),(1,p 0x2ebaeba641cc3cd2c418820c2),(2,p 0x2ebaeba241cc3cd24418820c2),(3,p 0x2ebae8a239cc34b1c318818c2),(1,p 0xb96a5111ce7162108),(15,p 0x5ad6)] [])
theorem t2012_ok : checkTreeNode 12 85 6 [1,3,0,0,0,2,0,0,0,0,0] [5] [] t2012 = true := by
  decide +kernel
def t2011 : CertTree := (.branch false t5566 [(1,t5567),(2,t5568),(3,t5569),(5,t5570),(6,t5571),(7,t5572)])
theorem t2011_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,0,5,4,3] [] [] t2011 = true := by
  dsimp only [t2011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5566_ok,t5567_ok,t5568_ok,t5569_ok,t5570_ok,t5571_ok,t5572_ok]
  decide +kernel
end Pure12L85
