import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t193975 : CertTree := (.conflictDup 1 3 6 8)
theorem t193975_ok : checkTreeNode 12 85 14 [1,7,12,3,0,4,6,13,5,9,2] [] [] t193975 = true := by
  decide +kernel
def t193974 : CertTree := (.conflictDup 3 5 8 11)
theorem t193974_ok : checkTreeNode 12 85 14 [1,7,12,3,13,4,6,0,5,9,2] [] [] t193974 = true := by
  decide +kernel
def t193973 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t193973_ok : checkTreeNode 12 85 14 [1,7,12,3,0,4,6,0,5,9,2] [13] [] t193973 = true := by
  decide +kernel
def t172184 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t172184_ok : checkTreeNode 12 85 13 [1,7,0,3,0,4,6,12,5,9,2] [] [] t172184 = true := by
  decide +kernel
def t172183 : CertTree := (.conflictDup 4 6 8 11)
theorem t172183_ok : checkTreeNode 12 85 13 [1,7,0,3,12,4,6,0,5,9,2] [] [] t172183 = true := by
  decide +kernel
def t172182 : CertTree := (.branch false t193973 [(4,t193974),(7,t193975)])
theorem t172182_ok : checkTreeNode 12 85 13 [1,7,12,3,0,4,6,0,5,9,2] [] [] t172182 = true := by
  dsimp only [t172182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193973_ok,t193974_ok,t193975_ok]
  decide +kernel
def t172181 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t172181_ok : checkTreeNode 12 85 13 [1,7,0,3,0,4,6,0,5,9,2] [12] [] t172181 = true := by
  decide +kernel
def t137589 : CertTree := (.branch false t172181 [(2,t172182),(4,t172183),(7,t172184)])
theorem t137589_ok : checkTreeNode 12 85 12 [1,7,0,3,0,4,6,0,5,9,2] [] [] t137589 = true := by
  dsimp only [t137589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172181_ok,t172182_ok,t172183_ok,t172184_ok]
  decide +kernel
def t137588 : CertTree := (.conflictDup 5 7 8 11)
theorem t137588_ok : checkTreeNode 12 85 12 [1,6,0,3,0,4,11,9,5,8,2] [] [] t137588 = true := by
  decide +kernel
def t137587 : CertTree := (.conflictDup 4 6 8 11)
theorem t137587_ok : checkTreeNode 12 85 12 [1,6,0,3,11,4,0,9,5,8,2] [] [] t137587 = true := by
  decide +kernel
def t137586 : CertTree := (.conflictDup 2 4 7 9)
theorem t137586_ok : checkTreeNode 12 85 12 [1,6,11,3,0,4,0,9,5,8,2] [] [] t137586 = true := by
  decide +kernel
def t137585 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137585_ok : checkTreeNode 12 85 12 [1,6,0,3,0,4,0,9,5,8,2] [11] [] t137585 = true := by
  decide +kernel
def t99066 : CertTree := (.conflictDup 3 5 9 11)
theorem t99066_ok : checkTreeNode 12 85 11 [1,7,0,3,9,4,0,6,5,10,2] [] [] t99066 = true := by
  decide +kernel
def t99065 : CertTree := (.conflictDup 3 6 6 8)
theorem t99065_ok : checkTreeNode 12 85 11 [1,7,0,3,9,4,10,6,5,0,2] [] [] t99065 = true := by
  decide +kernel
def t99064 : CertTree := (.conflictDup 2 4 4 6)
theorem t99064_ok : checkTreeNode 12 85 11 [1,7,10,3,9,4,0,6,5,0,2] [] [] t99064 = true := by
  decide +kernel
def t99063 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t99063_ok : checkTreeNode 12 85 11 [1,7,0,3,9,4,0,6,5,0,2] [10] [] t99063 = true := by
  decide +kernel
def t99062 : CertTree := (.advance 9 11 t137589)
theorem t99062_ok : checkTreeNode 12 85 11 [1,7,0,3,0,4,6,0,5,9,2] [] [] t99062 = true := by
  dsimp only [t99062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137589_ok]
  decide +kernel
def t99061 : CertTree := (.branch false t137585 [(2,t137586),(4,t137587),(6,t137588)])
theorem t99061_ok : checkTreeNode 12 85 11 [1,6,0,3,0,4,0,9,5,8,2] [] [] t99061 = true := by
  dsimp only [t99061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137585_ok,t137586_ok,t137587_ok,t137588_ok]
  decide +kernel
def t99060 : CertTree := (.conflictDup 5 7 8 10)
theorem t99060_ok : checkTreeNode 12 85 11 [1,6,0,3,0,4,10,8,5,9,2] [] [] t99060 = true := by
  decide +kernel
def t99059 : CertTree := (.conflictDup 4 6 8 10)
theorem t99059_ok : checkTreeNode 12 85 11 [1,6,0,3,10,4,0,8,5,9,2] [] [] t99059 = true := by
  decide +kernel
def t99058 : CertTree := (.conflictDup 1 3 8 11)
theorem t99058_ok : checkTreeNode 12 85 11 [1,6,10,3,0,4,0,8,5,9,2] [] [] t99058 = true := by
  decide +kernel
def t99057 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99057_ok : checkTreeNode 12 85 11 [1,6,0,3,0,4,0,8,5,9,2] [10] [] t99057 = true := by
  decide +kernel
def t99056 : CertTree := (.dual 10002 [(153,p 0x2649483c618830c2),(229,p 0x2241482c418820c2),(1068,p 0x1e314824418820c2)] [])
theorem t99056_ok : checkTreeNode 12 85 11 [1,6,0,3,0,4,8,10,5,9,2] [] [] t99056 = true := by
  decide +kernel
def t99055 : CertTree := (.conflictDup 4 6 8 10)
theorem t99055_ok : checkTreeNode 12 85 11 [1,6,0,3,10,4,8,0,5,9,2] [] [] t99055 = true := by
  decide +kernel
def t99054 : CertTree := (.conflictDup 1 3 8 11)
theorem t99054_ok : checkTreeNode 12 85 11 [1,6,10,3,0,4,8,0,5,9,2] [] [] t99054 = true := by
  decide +kernel
def t99053 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t99053_ok : checkTreeNode 12 85 11 [1,6,0,3,0,4,8,0,5,9,2] [10] [] t99053 = true := by
  decide +kernel
def t99052 : CertTree := (.conflictDup 4 6 9 11)
theorem t99052_ok : checkTreeNode 12 85 11 [1,6,0,3,8,4,0,9,5,10,2] [] [] t99052 = true := by
  decide +kernel
def t99051 : CertTree := (.conflictDup 5 7 7 9)
theorem t99051_ok : checkTreeNode 12 85 11 [1,6,0,3,8,4,10,9,5,0,2] [] [] t99051 = true := by
  decide +kernel
def t99050 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t99050_ok : checkTreeNode 12 85 11 [1,6,10,3,8,4,0,9,5,0,2] [] [] t99050 = true := by
  decide +kernel
def t99049 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t99049_ok : checkTreeNode 12 85 11 [1,6,0,3,8,4,0,9,5,0,2] [10] [] t99049 = true := by
  decide +kernel
def t61121 : CertTree := (.conflictDup 7 9 9 11)
theorem t61121_ok : checkTreeNode 12 85 10 [1,7,0,3,0,4,0,6,5,9,2] [] [] t61121 = true := by
  decide +kernel
def t61120 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61120_ok : checkTreeNode 12 85 10 [1,7,0,3,0,4,9,6,5,0,2] [] [] t61120 = true := by
  decide +kernel
def t61119 : CertTree := (.branch false t99063 [(2,t99064),(6,t99065),(9,t99066)])
theorem t61119_ok : checkTreeNode 12 85 10 [1,7,0,3,9,4,0,6,5,0,2] [] [] t61119 = true := by
  dsimp only [t61119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99063_ok,t99064_ok,t99065_ok,t99066_ok]
  decide +kernel
def t61118 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t61118_ok : checkTreeNode 12 85 10 [1,7,9,3,0,4,0,6,5,0,2] [] [] t61118 = true := by
  decide +kernel
def t61117 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t61117_ok : checkTreeNode 12 85 10 [1,7,0,3,0,4,0,6,5,0,2] [9] [] t61117 = true := by
  decide +kernel
def t61116 : CertTree := (.advance 5 7 t99062)
theorem t61116_ok : checkTreeNode 12 85 10 [1,7,0,3,0,4,6,0,5,9,2] [] [] t61116 = true := by
  dsimp only [t61116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99062_ok]
  decide +kernel
def t61115 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61115_ok : checkTreeNode 12 85 10 [1,7,0,3,0,4,6,9,5,0,2] [] [] t61115 = true := by
  decide +kernel
def t61114 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x2e5a924c841c420c2c418820c2),(1731,p 0x5a94)] [])
theorem t61114_ok : checkTreeNode 12 85 10 [1,7,0,3,9,4,6,0,5,0,2] [] [] t61114 = true := by
  decide +kernel
def t61113 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t61113_ok : checkTreeNode 12 85 10 [1,7,9,3,0,4,6,0,5,0,2] [] [] t61113 = true := by
  decide +kernel
def t61112 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t61112_ok : checkTreeNode 12 85 10 [1,7,0,3,0,4,6,0,5,0,2] [9] [] t61112 = true := by
  decide +kernel
def t61111 : CertTree := (.advance 9 11 t99061)
theorem t61111_ok : checkTreeNode 12 85 10 [1,6,0,3,0,4,0,9,5,8,2] [] [] t61111 = true := by
  dsimp only [t61111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99061_ok]
  decide +kernel
def t61110 : CertTree := (.conflictDup 5 7 8 10)
theorem t61110_ok : checkTreeNode 12 85 10 [1,6,0,3,0,4,9,0,5,8,2] [] [] t61110 = true := by
  decide +kernel
def t61109 : CertTree := (.conflictDup 4 6 8 10)
theorem t61109_ok : checkTreeNode 12 85 10 [1,6,0,3,9,4,0,0,5,8,2] [] [] t61109 = true := by
  decide +kernel
def t61108 : CertTree := (.conflictDup 1 3 8 11)
theorem t61108_ok : checkTreeNode 12 85 10 [1,6,9,3,0,4,0,0,5,8,2] [] [] t61108 = true := by
  decide +kernel
def t61107 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t61107_ok : checkTreeNode 12 85 10 [1,6,0,3,0,4,0,0,5,8,2] [9] [] t61107 = true := by
  decide +kernel
def t61106 : CertTree := (.branch false t99057 [(2,t99058),(4,t99059),(6,t99060)])
theorem t61106_ok : checkTreeNode 12 85 10 [1,6,0,3,0,4,0,8,5,9,2] [] [] t61106 = true := by
  dsimp only [t61106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99057_ok,t99058_ok,t99059_ok,t99060_ok]
  decide +kernel
def t61105 : CertTree := (.conflictDup 5 7 7 9)
theorem t61105_ok : checkTreeNode 12 85 10 [1,6,0,3,0,4,9,8,5,0,2] [] [] t61105 = true := by
  decide +kernel
def t61104 : CertTree := (.conflictDup 4 6 7 9)
theorem t61104_ok : checkTreeNode 12 85 10 [1,6,0,3,9,4,0,8,5,0,2] [] [] t61104 = true := by
  decide +kernel
def t61103 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t61103_ok : checkTreeNode 12 85 10 [1,6,9,3,0,4,0,8,5,0,2] [] [] t61103 = true := by
  decide +kernel
def t61102 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t61102_ok : checkTreeNode 12 85 10 [1,6,0,3,0,4,0,8,5,0,2] [9] [] t61102 = true := by
  decide +kernel
def t61101 : CertTree := (.branch false t99053 [(2,t99054),(4,t99055),(7,t99056)])
theorem t61101_ok : checkTreeNode 12 85 10 [1,6,0,3,0,4,8,0,5,9,2] [] [] t61101 = true := by
  dsimp only [t61101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99053_ok,t99054_ok,t99055_ok,t99056_ok]
  decide +kernel
def t61100 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61100_ok : checkTreeNode 12 85 10 [1,6,0,3,0,4,8,9,5,0,2] [] [] t61100 = true := by
  decide +kernel
def t61099 : CertTree := (.conflictDup 3 5 5 7)
theorem t61099_ok : checkTreeNode 12 85 10 [1,6,0,3,9,4,8,0,5,0,2] [] [] t61099 = true := by
  decide +kernel
def t61098 : CertTree := (.conflictDup 2 4 5 7)
theorem t61098_ok : checkTreeNode 12 85 10 [1,6,9,3,0,4,8,0,5,0,2] [] [] t61098 = true := by
  decide +kernel
def t61097 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t61097_ok : checkTreeNode 12 85 10 [1,6,0,3,0,4,8,0,5,0,2] [9] [] t61097 = true := by
  decide +kernel
def t61096 : CertTree := (.conflictDup 3 5 9 11)
theorem t61096_ok : checkTreeNode 12 85 10 [1,6,0,3,8,4,0,0,5,9,2] [] [] t61096 = true := by
  decide +kernel
def t61095 : CertTree := (.branch false t99049 [(2,t99050),(6,t99051),(9,t99052)])
theorem t61095_ok : checkTreeNode 12 85 10 [1,6,0,3,8,4,0,9,5,0,2] [] [] t61095 = true := by
  dsimp only [t61095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99049_ok,t99050_ok,t99051_ok,t99052_ok]
  decide +kernel
def t61094 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x2e5a924c841c420c2c418820c2),(1731,p 0x5a94)] [])
theorem t61094_ok : checkTreeNode 12 85 10 [1,6,0,3,8,4,9,0,5,0,2] [] [] t61094 = true := by
  decide +kernel
def t61093 : CertTree := (.conflictDup 2 4 4 6)
theorem t61093_ok : checkTreeNode 12 85 10 [1,6,9,3,8,4,0,0,5,0,2] [] [] t61093 = true := by
  decide +kernel
def t61092 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t61092_ok : checkTreeNode 12 85 10 [1,6,0,3,8,4,0,0,5,0,2] [9] [] t61092 = true := by
  decide +kernel
def t32415 : CertTree := (.branch false t61117 [(2,t61118),(4,t61119),(6,t61120),(9,t61121)])
theorem t32415_ok : checkTreeNode 12 85 9 [1,7,0,3,0,4,0,6,5,0,2] [] [] t32415 = true := by
  dsimp only [t32415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61117_ok,t61118_ok,t61119_ok,t61120_ok,t61121_ok]
  decide +kernel
def t32414 : CertTree := (.conflictDup 6 8 8 11)
theorem t32414_ok : checkTreeNode 12 85 9 [1,0,0,3,0,4,6,8,5,7,2] [] [] t32414 = true := by
  decide +kernel
def t32413 : CertTree := (.conflictDup 4 6 8 10)
theorem t32413_ok : checkTreeNode 12 85 9 [1,0,0,3,8,4,6,0,5,7,2] [] [] t32413 = true := by
  decide +kernel
def t32412 : CertTree := (.dual 20 [(2,p 0x2e520e25061e394818a3122082),(1,p 0x10840d14a40a1082),(1,p 0x421014a50a1082),(2,p 0xa1082)] [])
theorem t32412_ok : checkTreeNode 12 85 9 [1,0,8,3,0,4,6,0,5,7,2] [] [] t32412 = true := by
  decide +kernel
def t32411 : CertTree := (.conflictDup 0 2 9 11)
theorem t32411_ok : checkTreeNode 12 85 9 [1,8,0,3,0,4,6,0,5,7,2] [] [] t32411 = true := by
  decide +kernel
def t32410 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t32410_ok : checkTreeNode 12 85 9 [1,0,0,3,0,4,6,0,5,7,2] [8] [] t32410 = true := by
  decide +kernel
def t32409 : CertTree := (.branch false t61112 [(2,t61113),(4,t61114),(7,t61115),(9,t61116)])
theorem t32409_ok : checkTreeNode 12 85 9 [1,7,0,3,0,4,6,0,5,0,2] [] [] t32409 = true := by
  dsimp only [t32409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61112_ok,t61113_ok,t61114_ok,t61115_ok,t61116_ok]
  decide +kernel
def t32408 : CertTree := (.branch false t61107 [(2,t61108),(4,t61109),(6,t61110),(7,t61111)])
theorem t32408_ok : checkTreeNode 12 85 9 [1,6,0,3,0,4,0,0,5,8,2] [] [] t32408 = true := by
  dsimp only [t32408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61107_ok,t61108_ok,t61109_ok,t61110_ok,t61111_ok]
  decide +kernel
def t32407 : CertTree := (.branch false t61102 [(2,t61103),(4,t61104),(6,t61105),(9,t61106)])
theorem t32407_ok : checkTreeNode 12 85 9 [1,6,0,3,0,4,0,8,5,0,2] [] [] t32407 = true := by
  dsimp only [t32407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61102_ok,t61103_ok,t61104_ok,t61105_ok,t61106_ok]
  decide +kernel
def t32406 : CertTree := (.branch false t61097 [(2,t61098),(4,t61099),(7,t61100),(9,t61101)])
theorem t32406_ok : checkTreeNode 12 85 9 [1,6,0,3,0,4,8,0,5,0,2] [] [] t32406 = true := by
  dsimp only [t32406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61097_ok,t61098_ok,t61099_ok,t61100_ok,t61101_ok]
  decide +kernel
def t32405 : CertTree := (.branch false t61092 [(2,t61093),(6,t61094),(7,t61095),(9,t61096)])
theorem t32405_ok : checkTreeNode 12 85 9 [1,6,0,3,8,4,0,0,5,0,2] [] [] t32405 = true := by
  dsimp only [t32405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61092_ok,t61093_ok,t61094_ok,t61095_ok,t61096_ok]
  decide +kernel
def t32404 : CertTree := (.dual 10000 [(714,p 0x172d492e992730f18a40a51852882942),(1429,p 0x2e5a924d11ce61a2948)] [])
theorem t32404_ok : checkTreeNode 12 85 9 [1,6,8,3,0,4,0,0,5,0,2] [] [] t32404 = true := by
  decide +kernel
def t32403 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t32403_ok : checkTreeNode 12 85 9 [1,6,0,3,0,4,0,0,5,0,2] [8] [] t32403 = true := by
  decide +kernel
def t16240 : CertTree := (.dual 10000 [(417,p 0x2649cc3c62905922082),(416,p 0x2641cc3c62905922082),(417,p 0x2641cc3462904922082),(833,p 0x2239cc34629048a1082),(417,p 0xa1082)] [])
theorem t16240_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,0,7,5,6,2] [] [] t16240 = true := by
  decide +kernel
def t16239 : CertTree := (.conflictDup 5 7 8 10)
theorem t16239_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,7,0,5,6,2] [] [] t16239 = true := by
  decide +kernel
def t16238 : CertTree := (.conflictDup 4 6 8 10)
theorem t16238_ok : checkTreeNode 12 85 8 [1,0,0,3,7,4,0,0,5,6,2] [] [] t16238 = true := by
  decide +kernel
def t16237 : CertTree := (.dual 10003 [(1429,p 0x5d320e61e314818a3122082),(714,p 0xf1ce60a1082)] [])
theorem t16237_ok : checkTreeNode 12 85 8 [1,0,7,3,0,4,0,0,5,6,2] [] [] t16237 = true := by
  decide +kernel
def t16236 : CertTree := (.conflictDup 0 2 9 11)
theorem t16236_ok : checkTreeNode 12 85 8 [1,7,0,3,0,4,0,0,5,6,2] [] [] t16236 = true := by
  decide +kernel
def t16235 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t16235_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,0,0,5,6,2] [7] [] t16235 = true := by
  decide +kernel
def t16234 : CertTree := (.dual 10000 [(417,p 0x2649cc3c62905922082),(416,p 0x2641cc3c62905922082),(417,p 0x2641cc3462904922082),(833,p 0x2239cc34629048a1082),(417,p 0xa1082)] [])
theorem t16234_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,0,6,5,7,2] [] [] t16234 = true := by
  decide +kernel
def t16233 : CertTree := (.conflictDup 5 7 7 9)
theorem t16233_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,7,6,5,0,2] [] [] t16233 = true := by
  decide +kernel
def t16232 : CertTree := (.conflictDup 4 6 7 9)
theorem t16232_ok : checkTreeNode 12 85 8 [1,0,0,3,7,4,0,6,5,0,2] [] [] t16232 = true := by
  decide +kernel
def t16231 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314814a3122082)] [])
theorem t16231_ok : checkTreeNode 12 85 8 [1,0,7,3,0,4,0,6,5,0,2] [] [] t16231 = true := by
  decide +kernel
def t16230 : CertTree := (.advance 0 2 t32415)
theorem t16230_ok : checkTreeNode 12 85 8 [1,7,0,3,0,4,0,6,5,0,2] [] [] t16230 = true := by
  dsimp only [t16230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32415_ok]
  decide +kernel
def t16229 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc4472906962882),(1,p 0x2e5a922d482641cc3c62905922082),(2,p 0x2e5a922d482241cc3c62904922082),(3,p 0x172d492239cc34529038e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t16229_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,0,6,5,0,2] [7] [] t16229 = true := by
  decide +kernel
def t16228 : CertTree := (.branch false t32410 [(1,t32411),(2,t32412),(4,t32413),(7,t32414)])
theorem t16228_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,6,0,5,7,2] [] [] t16228 = true := by
  dsimp only [t16228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32410_ok,t32411_ok,t32412_ok,t32413_ok,t32414_ok]
  decide +kernel
def t16227 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t16227_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,6,7,5,0,2] [] [] t16227 = true := by
  decide +kernel
def t16226 : CertTree := (.conflictDup 3 5 5 7)
theorem t16226_ok : checkTreeNode 12 85 8 [1,0,0,3,7,4,6,0,5,0,2] [] [] t16226 = true := by
  decide +kernel
def t16225 : CertTree := (.conflictDup 2 4 5 7)
theorem t16225_ok : checkTreeNode 12 85 8 [1,0,7,3,0,4,6,0,5,0,2] [] [] t16225 = true := by
  decide +kernel
def t16224 : CertTree := (.advance 0 2 t32409)
theorem t16224_ok : checkTreeNode 12 85 8 [1,7,0,3,0,4,6,0,5,0,2] [] [] t16224 = true := by
  dsimp only [t16224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32409_ok]
  decide +kernel
def t16223 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t16223_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,6,0,5,0,2] [7] [] t16223 = true := by
  decide +kernel
def t16222 : CertTree := (.branch false t32403 [(2,t32404),(4,t32405),(6,t32406),(7,t32407),(9,t32408)])
theorem t16222_ok : checkTreeNode 12 85 8 [1,6,0,3,0,4,0,0,5,0,2] [] [] t16222 = true := by
  dsimp only [t16222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32403_ok,t32404_ok,t32405_ok,t32406_ok,t32407_ok,t32408_ok]
  decide +kernel
def t7489 : CertTree := (.branch false t16235 [(1,t16236),(2,t16237),(4,t16238),(6,t16239),(7,t16240)])
theorem t7489_ok : checkTreeNode 12 85 7 [1,0,0,3,0,4,0,0,5,6,2] [] [] t7489 = true := by
  dsimp only [t7489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16235_ok,t16236_ok,t16237_ok,t16238_ok,t16239_ok,t16240_ok]
  decide +kernel
def t7488 : CertTree := (.branch false t16229 [(1,t16230),(2,t16231),(4,t16232),(6,t16233),(9,t16234)])
theorem t7488_ok : checkTreeNode 12 85 7 [1,0,0,3,0,4,0,6,5,0,2] [] [] t7488 = true := by
  dsimp only [t7488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16229_ok,t16230_ok,t16231_ok,t16232_ok,t16233_ok,t16234_ok]
  decide +kernel
def t7487 : CertTree := (.branch false t16223 [(1,t16224),(2,t16225),(4,t16226),(7,t16227),(9,t16228)])
theorem t7487_ok : checkTreeNode 12 85 7 [1,0,0,3,0,4,6,0,5,0,2] [] [] t7487 = true := by
  dsimp only [t7487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16223_ok,t16224_ok,t16225_ok,t16226_ok,t16227_ok,t16228_ok]
  decide +kernel
def t7486 : CertTree := (.dual 10000 [(323,p 0x2e5a925d724e610728739069a3082),(161,p 0x2e5a925d724e61072873906962882),(322,p 0x2e5a925d324e61072873906962882),(323,p 0xb96a4933c739848a1082),(323,p 0x2e5a9244739c48a1082),(806,p 0x16a5111ce70a1082)] [])
theorem t7486_ok : checkTreeNode 12 85 7 [1,0,0,3,6,4,0,0,5,0,2] [] [] t7486 = true := by
  decide +kernel
def t7485 : CertTree := (.dual 50 [(4,p 0x2e5a925d324e61e394818a3122082),(2,p 0x2e5a925d320e61e314814a3122082),(2,p 0x172d492678e730d14a4122082),(1,p 0xb94a48f1ce60a1082)] [])
theorem t7485_ok : checkTreeNode 12 85 7 [1,0,6,3,0,4,0,0,5,0,2] [] [] t7485 = true := by
  decide +kernel
def t7484 : CertTree := (.advance 0 2 t16222)
theorem t7484_ok : checkTreeNode 12 85 7 [1,6,0,3,0,4,0,0,5,0,2] [] [] t7484 = true := by
  dsimp only [t7484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16222_ok]
  decide +kernel
def t7483 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t7483_ok : checkTreeNode 12 85 7 [1,0,0,3,0,4,0,0,5,0,2] [6] [] t7483 = true := by
  decide +kernel
def t2919 : CertTree := (.branch false t7483 [(1,t7484),(2,t7485),(4,t7486),(6,t7487),(7,t7488),(9,t7489)])
theorem t2919_ok : checkTreeNode 12 85 6 [1,0,0,3,0,4,0,0,5,0,2] [] [] t2919 = true := by
  dsimp only [t2919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7483_ok,t7484_ok,t7485_ok,t7486_ok,t7487_ok,t7488_ok,t7489_ok]
  decide +kernel
end Pure12L85
