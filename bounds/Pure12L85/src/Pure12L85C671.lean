import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209984 : CertTree := (.conflictDup 4 7 7 9)
theorem t209984_ok : checkTreeNode 12 85 16 [4,1,0,7,11,2,10,15,8,6,3] [] [] t209984 = true := by
  decide +kernel
def t209983 : CertTree := (.conflictDup 1 4 4 7)
theorem t209983_ok : checkTreeNode 12 85 16 [4,1,15,7,11,2,10,0,8,6,3] [] [] t209983 = true := by
  decide +kernel
def t209982 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209982_ok : checkTreeNode 12 85 16 [4,1,0,7,11,2,10,0,8,6,3] [15] [] t209982 = true := by
  decide +kernel
def t207143 : CertTree := (.conflictDup 0 3 5 7)
theorem t207143_ok : checkTreeNode 12 85 15 [4,1,11,0,8,2,14,7,13,6,3] [] [] t207143 = true := by
  decide +kernel
def t207142 : CertTree := (.conflictDup 3 5 8 11)
theorem t207142_ok : checkTreeNode 12 85 15 [4,1,11,14,8,2,0,7,13,6,3] [] [] t207142 = true := by
  decide +kernel
def t207141 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t207141_ok : checkTreeNode 12 85 15 [4,1,11,0,8,2,0,7,13,6,3] [14] [] t207141 = true := by
  decide +kernel
def t207140 : CertTree := (.conflictDup 3 6 8 11)
theorem t207140_ok : checkTreeNode 12 85 15 [4,1,11,13,8,2,0,7,14,6,3] [] [] t207140 = true := by
  decide +kernel
def t207139 : CertTree := (.conflictDup 3 5 6 8)
theorem t207139_ok : checkTreeNode 12 85 15 [4,1,11,13,8,2,14,7,0,6,3] [] [] t207139 = true := by
  decide +kernel
def t207138 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t207138_ok : checkTreeNode 12 85 15 [4,1,11,13,8,2,0,7,0,6,3] [14] [] t207138 = true := by
  decide +kernel
def t207137 : CertTree := (.branch false t209982 [(2,t209983),(7,t209984)])
theorem t207137_ok : checkTreeNode 12 85 15 [4,1,0,7,11,2,10,0,8,6,3] [] [] t207137 = true := by
  dsimp only [t207137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209982_ok,t209983_ok,t209984_ok]
  decide +kernel
def t199117 : CertTree := (.branch false t207141 [(3,t207142),(6,t207143)])
theorem t199117_ok : checkTreeNode 12 85 14 [4,1,11,0,8,2,0,7,13,6,3] [] [] t199117 = true := by
  dsimp only [t199117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207141_ok,t207142_ok,t207143_ok]
  decide +kernel
def t199116 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t199116_ok : checkTreeNode 12 85 14 [4,1,11,0,8,2,13,7,0,6,3] [] [] t199116 = true := by
  decide +kernel
def t199115 : CertTree := (.branch false t207138 [(6,t207139),(8,t207140)])
theorem t199115_ok : checkTreeNode 12 85 14 [4,1,11,13,8,2,0,7,0,6,3] [] [] t199115 = true := by
  dsimp only [t199115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207138_ok,t207139_ok,t207140_ok]
  decide +kernel
def t199114 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t199114_ok : checkTreeNode 12 85 14 [4,1,11,0,8,2,0,7,0,6,3] [13] [] t199114 = true := by
  decide +kernel
def t199113 : CertTree := (.advance 8 10 t207137)
theorem t199113_ok : checkTreeNode 12 85 14 [4,1,0,7,11,2,10,0,8,6,3] [] [] t199113 = true := by
  dsimp only [t199113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207137_ok]
  decide +kernel
def t199112 : CertTree := (.conflictDup 3 6 6 8)
theorem t199112_ok : checkTreeNode 12 85 14 [4,1,0,7,12,2,8,13,11,6,3] [] [] t199112 = true := by
  decide +kernel
def t199111 : CertTree := (.conflictDup 2 4 8 11)
theorem t199111_ok : checkTreeNode 12 85 14 [4,1,13,7,12,2,8,0,11,6,3] [] [] t199111 = true := by
  decide +kernel
def t199110 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199110_ok : checkTreeNode 12 85 14 [4,1,0,7,12,2,8,0,11,6,3] [13] [] t199110 = true := by
  decide +kernel
def t181195 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t181195_ok : checkTreeNode 12 85 13 [4,1,0,6,0,9,2,12,8,7,3] [] [] t181195 = true := by
  decide +kernel
def t181194 : CertTree := (.conflictDup 3 5 8 11)
theorem t181194_ok : checkTreeNode 12 85 13 [4,1,0,6,12,9,2,0,8,7,3] [] [] t181194 = true := by
  decide +kernel
def t181193 : CertTree := (.conflictDup 2 4 8 11)
theorem t181193_ok : checkTreeNode 12 85 13 [4,1,12,6,0,9,2,0,8,7,3] [] [] t181193 = true := by
  decide +kernel
def t181192 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181192_ok : checkTreeNode 12 85 13 [4,1,0,6,0,9,2,0,8,7,3] [12] [] t181192 = true := by
  decide +kernel
def t181125 : CertTree := (.dual 5 [(1,p 0xd24418818c2)] [])
theorem t181125_ok : checkTreeNode 12 85 13 [4,1,0,0,8,2,12,7,11,6,3] [] [] t181125 = true := by
  decide +kernel
def t181124 : CertTree := (.conflictDup 3 5 8 11)
theorem t181124_ok : checkTreeNode 12 85 13 [4,1,0,12,8,2,0,7,11,6,3] [] [] t181124 = true := by
  decide +kernel
def t181123 : CertTree := (.conflictDup 0 3 8 10)
theorem t181123_ok : checkTreeNode 12 85 13 [4,1,12,0,8,2,0,7,11,6,3] [] [] t181123 = true := by
  decide +kernel
def t181122 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t181122_ok : checkTreeNode 12 85 13 [4,1,0,0,8,2,0,7,11,6,3] [12] [] t181122 = true := by
  decide +kernel
def t181121 : CertTree := (.conflictDup 3 6 8 11)
theorem t181121_ok : checkTreeNode 12 85 13 [4,1,0,11,8,2,0,7,12,6,3] [] [] t181121 = true := by
  decide +kernel
def t181120 : CertTree := (.conflictDup 3 5 6 8)
theorem t181120_ok : checkTreeNode 12 85 13 [4,1,0,11,8,2,12,7,0,6,3] [] [] t181120 = true := by
  decide +kernel
def t181119 : CertTree := (.dual 9 [(1,p 0x5cb4a0992730839439c8)] [])
theorem t181119_ok : checkTreeNode 12 85 13 [4,1,12,11,8,2,0,7,0,6,3] [] [] t181119 = true := by
  decide +kernel
def t181118 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t181118_ok : checkTreeNode 12 85 13 [4,1,0,11,8,2,0,7,0,6,3] [12] [] t181118 = true := by
  decide +kernel
def t181117 : CertTree := (.branch false t199114 [(3,t199115),(6,t199116),(8,t199117)])
theorem t181117_ok : checkTreeNode 12 85 13 [4,1,11,0,8,2,0,7,0,6,3] [] [] t181117 = true := by
  dsimp only [t181117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199114_ok,t199115_ok,t199116_ok,t199117_ok]
  decide +kernel
def t181116 : CertTree := (.advance 4 6 t199113)
theorem t181116_ok : checkTreeNode 12 85 13 [4,1,0,7,11,2,10,0,8,6,3] [] [] t181116 = true := by
  dsimp only [t181116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199113_ok]
  decide +kernel
def t181115 : CertTree := (.conflictDup 6 8 8 11)
theorem t181115_ok : checkTreeNode 12 85 13 [4,1,0,7,0,2,8,12,11,6,3] [] [] t181115 = true := by
  decide +kernel
def t181114 : CertTree := (.branch false t199110 [(2,t199111),(7,t199112)])
theorem t181114_ok : checkTreeNode 12 85 13 [4,1,0,7,12,2,8,0,11,6,3] [] [] t181114 = true := by
  dsimp only [t181114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199110_ok,t199111_ok,t199112_ok]
  decide +kernel
def t181113 : CertTree := (.conflictDup 1 4 8 11)
theorem t181113_ok : checkTreeNode 12 85 13 [4,1,12,7,0,2,8,0,11,6,3] [] [] t181113 = true := by
  decide +kernel
def t181112 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181112_ok : checkTreeNode 12 85 13 [4,1,0,7,0,2,8,0,11,6,3] [12] [] t181112 = true := by
  decide +kernel
def t181111 : CertTree := (.conflictDup 5 8 8 11)
theorem t181111_ok : checkTreeNode 12 85 13 [4,1,0,7,0,2,8,11,12,6,3] [] [] t181111 = true := by
  decide +kernel
def t181110 : CertTree := (.conflictDup 3 5 6 8)
theorem t181110_ok : checkTreeNode 12 85 13 [4,1,0,7,12,2,8,11,0,6,3] [] [] t181110 = true := by
  decide +kernel
def t181109 : CertTree := (.conflictDup 2 4 6 8)
theorem t181109_ok : checkTreeNode 12 85 13 [4,1,12,7,0,2,8,11,0,6,3] [] [] t181109 = true := by
  decide +kernel
def t181108 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t181108_ok : checkTreeNode 12 85 13 [4,1,0,7,0,2,8,11,0,6,3] [12] [] t181108 = true := by
  decide +kernel
def t150188 : CertTree := (.dual 16 [(1,p 0x44831439882c518828c2),(1,p 0x44831439882c418820c2)] [])
theorem t150188_ok : checkTreeNode 12 85 12 [4,1,0,8,6,0,2,11,9,7,3] [] [] t150188 = true := by
  decide +kernel
def t150187 : CertTree := (.conflictDup 4 7 8 11)
theorem t150187_ok : checkTreeNode 12 85 12 [4,1,0,8,6,11,2,0,9,7,3] [] [] t150187 = true := by
  decide +kernel
def t150186 : CertTree := (.conflictDup 2 4 8 11)
theorem t150186_ok : checkTreeNode 12 85 12 [4,1,11,8,6,0,2,0,9,7,3] [] [] t150186 = true := by
  decide +kernel
def t150185 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t150185_ok : checkTreeNode 12 85 12 [4,1,0,8,6,0,2,0,9,7,3] [11] [] t150185 = true := by
  decide +kernel
def t150184 : CertTree := (.branch false t181192 [(2,t181193),(4,t181194),(7,t181195)])
theorem t150184_ok : checkTreeNode 12 85 12 [4,1,0,6,0,9,2,0,8,7,3] [] [] t150184 = true := by
  dsimp only [t150184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181192_ok,t181193_ok,t181194_ok,t181195_ok]
  decide +kernel
def t150183 : CertTree := (.dual 16 [(1,p 0x44831439882c518828c2),(1,p 0x44831439882c418820c2)] [])
theorem t150183_ok : checkTreeNode 12 85 12 [4,1,0,6,8,0,2,11,9,7,3] [] [] t150183 = true := by
  decide +kernel
def t150182 : CertTree := (.conflictDup 4 6 8 11)
theorem t150182_ok : checkTreeNode 12 85 12 [4,1,0,6,8,11,2,0,9,7,3] [] [] t150182 = true := by
  decide +kernel
def t150181 : CertTree := (.conflictDup 0 3 8 10)
theorem t150181_ok : checkTreeNode 12 85 12 [4,1,11,6,8,0,2,0,9,7,3] [] [] t150181 = true := by
  decide +kernel
def t150180 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t150180_ok : checkTreeNode 12 85 12 [4,1,0,6,8,0,2,0,9,7,3] [11] [] t150180 = true := by
  decide +kernel
def t150124 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t150124_ok : checkTreeNode 12 85 12 [4,1,0,8,0,2,10,11,7,6,3] [] [] t150124 = true := by
  decide +kernel
def t150123 : CertTree := (.conflictDup 4 6 8 10)
theorem t150123_ok : checkTreeNode 12 85 12 [4,1,0,8,11,2,10,0,7,6,3] [] [] t150123 = true := by
  decide +kernel
def t150122 : CertTree := (.conflictDup 0 3 8 11)
theorem t150122_ok : checkTreeNode 12 85 12 [4,1,11,8,0,2,10,0,7,6,3] [] [] t150122 = true := by
  decide +kernel
def t150121 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t150121_ok : checkTreeNode 12 85 12 [4,1,0,8,0,2,10,0,7,6,3] [11] [] t150121 = true := by
  decide +kernel
def t150120 : CertTree := (.branch false t181122 [(2,t181123),(3,t181124),(6,t181125)])
theorem t150120_ok : checkTreeNode 12 85 12 [4,1,0,0,8,2,0,7,11,6,3] [] [] t150120 = true := by
  dsimp only [t150120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181122_ok,t181123_ok,t181124_ok,t181125_ok]
  decide +kernel
def t150119 : CertTree := (.dual 33 [(2,p 0x5cb4a05a4e2d2612929134618830c2),(1,p 0xb92940b1c318818c2),(3,p 0x94a448e18c4)] [])
theorem t150119_ok : checkTreeNode 12 85 12 [4,1,0,0,8,2,11,7,0,6,3] [] [] t150119 = true := by
  decide +kernel
def t150118 : CertTree := (.branch false t181118 [(2,t181119),(6,t181120),(8,t181121)])
theorem t150118_ok : checkTreeNode 12 85 12 [4,1,0,11,8,2,0,7,0,6,3] [] [] t150118 = true := by
  dsimp only [t150118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181118_ok,t181119_ok,t181120_ok,t181121_ok]
  decide +kernel
def t150117 : CertTree := (.advance 1 3 t181117)
theorem t150117_ok : checkTreeNode 12 85 12 [4,1,11,0,8,2,0,7,0,6,3] [] [] t150117 = true := by
  dsimp only [t150117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181117_ok]
  decide +kernel
def t150116 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t150116_ok : checkTreeNode 12 85 12 [4,1,0,0,8,2,0,7,0,6,3] [11] [] t150116 = true := by
  decide +kernel
def t150115 : CertTree := (.conflictDup 6 8 8 10)
theorem t150115_ok : checkTreeNode 12 85 12 [4,1,0,8,0,2,10,7,11,6,3] [] [] t150115 = true := by
  decide +kernel
def t150114 : CertTree := (.conflictDup 3 5 5 8)
theorem t150114_ok : checkTreeNode 12 85 12 [4,1,0,8,11,2,10,7,0,6,3] [] [] t150114 = true := by
  decide +kernel
def t150113 : CertTree := (.conflictDup 2 4 5 8)
theorem t150113_ok : checkTreeNode 12 85 12 [4,1,11,8,0,2,10,7,0,6,3] [] [] t150113 = true := by
  decide +kernel
def t150112 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150112_ok : checkTreeNode 12 85 12 [4,1,0,8,0,2,10,7,0,6,3] [11] [] t150112 = true := by
  decide +kernel
def t150111 : CertTree := (.conflictDup 3 6 8 11)
theorem t150111_ok : checkTreeNode 12 85 12 [4,1,0,8,10,2,0,7,11,6,3] [] [] t150111 = true := by
  decide +kernel
def t150110 : CertTree := (.conflictDup 3 5 6 8)
theorem t150110_ok : checkTreeNode 12 85 12 [4,1,0,8,10,2,11,7,0,6,3] [] [] t150110 = true := by
  decide +kernel
def t150109 : CertTree := (.conflictDup 1 3 4 6)
theorem t150109_ok : checkTreeNode 12 85 12 [4,1,11,8,10,2,0,7,0,6,3] [] [] t150109 = true := by
  decide +kernel
def t150108 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150108_ok : checkTreeNode 12 85 12 [4,1,0,8,10,2,0,7,0,6,3] [11] [] t150108 = true := by
  decide +kernel
def t150107 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t150107_ok : checkTreeNode 12 85 12 [4,1,0,7,0,2,11,10,8,6,3] [] [] t150107 = true := by
  decide +kernel
def t150106 : CertTree := (.conflictDup 3 5 7 9)
theorem t150106_ok : checkTreeNode 12 85 12 [4,1,0,7,11,2,0,10,8,6,3] [] [] t150106 = true := by
  decide +kernel
def t150105 : CertTree := (.conflictDup 2 4 7 9)
theorem t150105_ok : checkTreeNode 12 85 12 [4,1,11,7,0,2,0,10,8,6,3] [] [] t150105 = true := by
  decide +kernel
def t150104 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t150104_ok : checkTreeNode 12 85 12 [4,1,0,7,0,2,0,10,8,6,3] [11] [] t150104 = true := by
  decide +kernel
def t150103 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t150103_ok : checkTreeNode 12 85 12 [4,1,0,7,0,2,10,11,8,6,3] [] [] t150103 = true := by
  decide +kernel
def t150102 : CertTree := (.advance 5 7 t181116)
theorem t150102_ok : checkTreeNode 12 85 12 [4,1,0,7,11,2,10,0,8,6,3] [] [] t150102 = true := by
  dsimp only [t150102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181116_ok]
  decide +kernel
def t150101 : CertTree := (.conflictDup 1 3 5 7)
theorem t150101_ok : checkTreeNode 12 85 12 [4,1,11,7,0,2,10,0,8,6,3] [] [] t150101 = true := by
  decide +kernel
def t150100 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t150100_ok : checkTreeNode 12 85 12 [4,1,0,7,0,2,10,0,8,6,3] [11] [] t150100 = true := by
  decide +kernel
def t150099 : CertTree := (.conflictDup 6 8 8 11)
theorem t150099_ok : checkTreeNode 12 85 12 [4,1,0,7,0,2,11,8,10,6,3] [] [] t150099 = true := by
  decide +kernel
def t150098 : CertTree := (.conflictDup 3 5 7 9)
theorem t150098_ok : checkTreeNode 12 85 12 [4,1,0,7,11,2,0,8,10,6,3] [] [] t150098 = true := by
  decide +kernel
def t150097 : CertTree := (.conflictDup 1 4 8 11)
theorem t150097_ok : checkTreeNode 12 85 12 [4,1,11,7,0,2,0,8,10,6,3] [] [] t150097 = true := by
  decide +kernel
def t150096 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t150096_ok : checkTreeNode 12 85 12 [4,1,0,7,0,2,0,8,10,6,3] [11] [] t150096 = true := by
  decide +kernel
def t150095 : CertTree := (.conflictDup 5 8 8 11)
theorem t150095_ok : checkTreeNode 12 85 12 [4,1,0,7,0,2,10,8,11,6,3] [] [] t150095 = true := by
  decide +kernel
def t150094 : CertTree := (.conflictDup 3 5 6 8)
theorem t150094_ok : checkTreeNode 12 85 12 [4,1,0,7,11,2,10,8,0,6,3] [] [] t150094 = true := by
  decide +kernel
def t150093 : CertTree := (.conflictDup 2 4 6 8)
theorem t150093_ok : checkTreeNode 12 85 12 [4,1,11,7,0,2,10,8,0,6,3] [] [] t150093 = true := by
  decide +kernel
def t150092 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150092_ok : checkTreeNode 12 85 12 [4,1,0,7,0,2,10,8,0,6,3] [11] [] t150092 = true := by
  decide +kernel
def t150091 : CertTree := (.conflictDup 3 5 8 10)
theorem t150091_ok : checkTreeNode 12 85 12 [4,1,0,7,10,2,0,8,11,6,3] [] [] t150091 = true := by
  decide +kernel
def t150090 : CertTree := (.conflictDup 3 6 6 8)
theorem t150090_ok : checkTreeNode 12 85 12 [4,1,0,7,10,2,11,8,0,6,3] [] [] t150090 = true := by
  decide +kernel
def t150089 : CertTree := (.conflictDup 1 3 4 6)
theorem t150089_ok : checkTreeNode 12 85 12 [4,1,11,7,10,2,0,8,0,6,3] [] [] t150089 = true := by
  decide +kernel
def t150088 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150088_ok : checkTreeNode 12 85 12 [4,1,0,7,10,2,0,8,0,6,3] [11] [] t150088 = true := by
  decide +kernel
def t150087 : CertTree := (.branch false t181112 [(2,t181113),(4,t181114),(7,t181115)])
theorem t150087_ok : checkTreeNode 12 85 12 [4,1,0,7,0,2,8,0,11,6,3] [] [] t150087 = true := by
  dsimp only [t150087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181112_ok,t181113_ok,t181114_ok,t181115_ok]
  decide +kernel
def t150086 : CertTree := (.branch false t181108 [(2,t181109),(4,t181110),(8,t181111)])
theorem t150086_ok : checkTreeNode 12 85 12 [4,1,0,7,0,2,8,11,0,6,3] [] [] t150086 = true := by
  dsimp only [t150086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181108_ok,t181109_ok,t181110_ok,t181111_ok]
  decide +kernel
def t150085 : CertTree := (.dual 5 [(1,p 0x174c841c420c24418818c2),(1,p 0x264210)] [])
theorem t150085_ok : checkTreeNode 12 85 12 [4,1,0,7,11,2,8,0,0,6,3] [] [] t150085 = true := by
  decide +kernel
def t150084 : CertTree := (.dual 10002 [(1667,p 0x174c841c420c3c62902946),(3333,p 0x264210)] [])
theorem t150084_ok : checkTreeNode 12 85 12 [4,1,11,7,0,2,8,0,0,6,3] [] [] t150084 = true := by
  decide +kernel
def t150083 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t150083_ok : checkTreeNode 12 85 12 [4,1,0,7,0,2,8,0,0,6,3] [11] [] t150083 = true := by
  decide +kernel
def t110752 : CertTree := (.branch false t150185 [(2,t150186),(5,t150187),(7,t150188)])
theorem t110752_ok : checkTreeNode 12 85 11 [4,1,0,8,6,0,2,0,9,7,3] [] [] t110752 = true := by
  dsimp only [t110752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150185_ok,t150186_ok,t150187_ok,t150188_ok]
  decide +kernel
def t110751 : CertTree := (.advance 5 7 t150184)
theorem t110751_ok : checkTreeNode 12 85 11 [4,1,0,6,0,9,2,0,8,7,3] [] [] t110751 = true := by
  dsimp only [t110751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150184_ok]
  decide +kernel
def t110750 : CertTree := (.branch false t150180 [(2,t150181),(5,t150182),(7,t150183)])
theorem t110750_ok : checkTreeNode 12 85 11 [4,1,0,6,8,0,2,0,9,7,3] [] [] t110750 = true := by
  dsimp only [t110750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150180_ok,t150181_ok,t150182_ok,t150183_ok]
  decide +kernel
def t110690 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t110690_ok : checkTreeNode 12 85 11 [4,1,0,8,0,2,0,10,7,6,3] [] [] t110690 = true := by
  decide +kernel
def t110689 : CertTree := (.branch false t150121 [(2,t150122),(4,t150123),(7,t150124)])
theorem t110689_ok : checkTreeNode 12 85 11 [4,1,0,8,0,2,10,0,7,6,3] [] [] t110689 = true := by
  dsimp only [t110689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150121_ok,t150122_ok,t150123_ok,t150124_ok]
  decide +kernel
def t110688 : CertTree := (.dual 2 [(1,p 0x4cf1ce60e18c4)] [])
theorem t110688_ok : checkTreeNode 12 85 11 [4,1,0,8,10,2,0,0,7,6,3] [] [] t110688 = true := by
  decide +kernel
def t110687 : CertTree := (.dual 2 [(1,p 0x133c7398314a)] [])
theorem t110687_ok : checkTreeNode 12 85 11 [4,1,10,8,0,2,0,0,7,6,3] [] [] t110687 = true := by
  decide +kernel
def t110686 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t110686_ok : checkTreeNode 12 85 11 [4,1,0,8,0,2,0,0,7,6,3] [10] [] t110686 = true := by
  decide +kernel
def t110685 : CertTree := (.branch false t150116 [(2,t150117),(3,t150118),(6,t150119),(8,t150120)])
theorem t110685_ok : checkTreeNode 12 85 11 [4,1,0,0,8,2,0,7,0,6,3] [] [] t110685 = true := by
  dsimp only [t110685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150116_ok,t150117_ok,t150118_ok,t150119_ok,t150120_ok]
  decide +kernel
def t110684 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t110684_ok : checkTreeNode 12 85 11 [4,1,0,8,0,2,0,7,10,6,3] [] [] t110684 = true := by
  decide +kernel
def t110683 : CertTree := (.branch false t150112 [(2,t150113),(4,t150114),(8,t150115)])
theorem t110683_ok : checkTreeNode 12 85 11 [4,1,0,8,0,2,10,7,0,6,3] [] [] t110683 = true := by
  dsimp only [t110683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150112_ok,t150113_ok,t150114_ok,t150115_ok]
  decide +kernel
def t110682 : CertTree := (.branch false t150108 [(2,t150109),(6,t150110),(8,t150111)])
theorem t110682_ok : checkTreeNode 12 85 11 [4,1,0,8,10,2,0,7,0,6,3] [] [] t110682 = true := by
  dsimp only [t110682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150108_ok,t150109_ok,t150110_ok,t150111_ok]
  decide +kernel
def t110681 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t110681_ok : checkTreeNode 12 85 11 [4,1,10,8,0,2,0,7,0,6,3] [] [] t110681 = true := by
  decide +kernel
def t110680 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t110680_ok : checkTreeNode 12 85 11 [4,1,0,8,0,2,0,7,0,6,3] [10] [] t110680 = true := by
  decide +kernel
def t110679 : CertTree := (.branch false t150104 [(2,t150105),(4,t150106),(6,t150107)])
theorem t110679_ok : checkTreeNode 12 85 11 [4,1,0,7,0,2,0,10,8,6,3] [] [] t110679 = true := by
  dsimp only [t110679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150104_ok,t150105_ok,t150106_ok,t150107_ok]
  decide +kernel
def t110678 : CertTree := (.branch false t150100 [(2,t150101),(4,t150102),(7,t150103)])
theorem t110678_ok : checkTreeNode 12 85 11 [4,1,0,7,0,2,10,0,8,6,3] [] [] t110678 = true := by
  dsimp only [t110678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150100_ok,t150101_ok,t150102_ok,t150103_ok]
  decide +kernel
def t110677 : CertTree := (.conflictDup 3 5 8 11)
theorem t110677_ok : checkTreeNode 12 85 11 [4,1,0,7,10,2,0,0,8,6,3] [] [] t110677 = true := by
  decide +kernel
def t110676 : CertTree := (.conflictDup 2 4 8 11)
theorem t110676_ok : checkTreeNode 12 85 11 [4,1,10,7,0,2,0,0,8,6,3] [] [] t110676 = true := by
  decide +kernel
def t110675 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t110675_ok : checkTreeNode 12 85 11 [4,1,0,7,0,2,0,0,8,6,3] [10] [] t110675 = true := by
  decide +kernel
def t110674 : CertTree := (.branch false t150096 [(2,t150097),(4,t150098),(6,t150099)])
theorem t110674_ok : checkTreeNode 12 85 11 [4,1,0,7,0,2,0,8,10,6,3] [] [] t110674 = true := by
  dsimp only [t110674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150096_ok,t150097_ok,t150098_ok,t150099_ok]
  decide +kernel
def t110673 : CertTree := (.branch false t150092 [(2,t150093),(4,t150094),(8,t150095)])
theorem t110673_ok : checkTreeNode 12 85 11 [4,1,0,7,0,2,10,8,0,6,3] [] [] t110673 = true := by
  dsimp only [t110673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150092_ok,t150093_ok,t150094_ok,t150095_ok]
  decide +kernel
def t110672 : CertTree := (.branch false t150088 [(2,t150089),(6,t150090),(8,t150091)])
theorem t110672_ok : checkTreeNode 12 85 11 [4,1,0,7,10,2,0,8,0,6,3] [] [] t110672 = true := by
  dsimp only [t110672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150088_ok,t150089_ok,t150090_ok,t150091_ok]
  decide +kernel
def t110671 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t110671_ok : checkTreeNode 12 85 11 [4,1,10,7,0,2,0,8,0,6,3] [] [] t110671 = true := by
  decide +kernel
def t110670 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t110670_ok : checkTreeNode 12 85 11 [4,1,0,7,0,2,0,8,0,6,3] [10] [] t110670 = true := by
  decide +kernel
def t110669 : CertTree := (.branch false t150083 [(2,t150084),(4,t150085),(7,t150086),(8,t150087)])
theorem t110669_ok : checkTreeNode 12 85 11 [4,1,0,7,0,2,8,0,0,6,3] [] [] t110669 = true := by
  dsimp only [t110669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150083_ok,t150084_ok,t150085_ok,t150086_ok,t150087_ok]
  decide +kernel
def t72726 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72726_ok : checkTreeNode 12 85 10 [4,1,0,0,6,0,2,9,8,7,3] [] [] t72726 = true := by
  decide +kernel
def t72725 : CertTree := (.conflictDup 4 6 8 10)
theorem t72725_ok : checkTreeNode 12 85 10 [4,1,0,0,6,9,2,0,8,7,3] [] [] t72725 = true := by
  decide +kernel
def t72724 : CertTree := (.conflictDup 3 5 8 10)
theorem t72724_ok : checkTreeNode 12 85 10 [4,1,0,9,6,0,2,0,8,7,3] [] [] t72724 = true := by
  decide +kernel
def t72723 : CertTree := (.conflictDup 1 3 9 11)
theorem t72723_ok : checkTreeNode 12 85 10 [4,1,9,0,6,0,2,0,8,7,3] [] [] t72723 = true := by
  decide +kernel
def t72722 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t72722_ok : checkTreeNode 12 85 10 [4,1,0,0,6,0,2,0,8,7,3] [9] [] t72722 = true := by
  decide +kernel
def t72721 : CertTree := (.advance 9 11 t110752)
theorem t72721_ok : checkTreeNode 12 85 10 [4,1,0,8,6,0,2,0,9,7,3] [] [] t72721 = true := by
  dsimp only [t72721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110752_ok]
  decide +kernel
def t72720 : CertTree := (.dual 9999 [(476,p 0x5cb4a05a4e4c8314398834518828c2),(476,p 0x5cb4a05a4e4c831439882c518820c2),(477,p 0x94a4398c1c318818c2)] [])
theorem t72720_ok : checkTreeNode 12 85 10 [4,1,0,8,6,0,2,9,0,7,3] [] [] t72720 = true := by
  decide +kernel
def t72719 : CertTree := (.dual 20 [(1,p 0x5d72d0716830a41442083c718830c2),(2,p 0xba2420e1c318818c2)] [])
theorem t72719_ok : checkTreeNode 12 85 10 [4,1,0,8,6,9,2,0,0,7,3] [] [] t72719 = true := by
  decide +kernel
def t72718 : CertTree := (.conflictDup 1 3 9 11)
theorem t72718_ok : checkTreeNode 12 85 10 [4,1,9,8,6,0,2,0,0,7,3] [] [] t72718 = true := by
  decide +kernel
def t72717 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t72717_ok : checkTreeNode 12 85 10 [4,1,0,8,6,0,2,0,0,7,3] [9] [] t72717 = true := by
  decide +kernel
def t72716 : CertTree := (.conflictDup 6 8 9 11)
theorem t72716_ok : checkTreeNode 12 85 10 [4,1,0,0,6,0,2,9,7,8,3] [] [] t72716 = true := by
  decide +kernel
def t72715 : CertTree := (.conflictDup 5 7 9 11)
theorem t72715_ok : checkTreeNode 12 85 10 [4,1,0,0,6,9,2,0,7,8,3] [] [] t72715 = true := by
  decide +kernel
def t72714 : CertTree := (.conflictDup 3 5 8 10)
theorem t72714_ok : checkTreeNode 12 85 10 [4,1,0,9,6,0,2,0,7,8,3] [] [] t72714 = true := by
  decide +kernel
def t72713 : CertTree := (.dual 11 [(2,p 0x264a0e3c731458841842082102),(1,p 0x26420e3c63142108)] [])
theorem t72713_ok : checkTreeNode 12 85 10 [4,1,9,0,6,0,2,0,7,8,3] [] [] t72713 = true := by
  decide +kernel
def t72712 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t72712_ok : checkTreeNode 12 85 10 [4,1,0,0,6,0,2,0,7,8,3] [9] [] t72712 = true := by
  decide +kernel
def t72711 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t72711_ok : checkTreeNode 12 85 10 [4,1,0,6,0,0,2,9,8,7,3] [] [] t72711 = true := by
  decide +kernel
def t72710 : CertTree := (.advance 9 11 t110751)
theorem t72710_ok : checkTreeNode 12 85 10 [4,1,0,6,0,9,2,0,8,7,3] [] [] t72710 = true := by
  dsimp only [t72710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110751_ok]
  decide +kernel
def t72709 : CertTree := (.conflictDup 3 5 8 10)
theorem t72709_ok : checkTreeNode 12 85 10 [4,1,0,6,9,0,2,0,8,7,3] [] [] t72709 = true := by
  decide +kernel
def t72708 : CertTree := (.conflictDup 1 3 9 11)
theorem t72708_ok : checkTreeNode 12 85 10 [4,1,9,6,0,0,2,0,8,7,3] [] [] t72708 = true := by
  decide +kernel
def t72707 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t72707_ok : checkTreeNode 12 85 10 [4,1,0,6,0,0,2,0,8,7,3] [9] [] t72707 = true := by
  decide +kernel
def t72706 : CertTree := (.advance 9 11 t110750)
theorem t72706_ok : checkTreeNode 12 85 10 [4,1,0,6,8,0,2,0,9,7,3] [] [] t72706 = true := by
  dsimp only [t72706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110750_ok]
  decide +kernel
def t72705 : CertTree := (.dual 9999 [(476,p 0x5cb4a05a4e4c8314398834518828c2),(476,p 0x5cb4a05a4e4c831439882c518820c2),(477,p 0x94a4398c1c318818c2)] [])
theorem t72705_ok : checkTreeNode 12 85 10 [4,1,0,6,8,0,2,9,0,7,3] [] [] t72705 = true := by
  decide +kernel
def t72704 : CertTree := (.dual 15 [(1,p 0x5d72d0716830941442083c718838c2)] [])
theorem t72704_ok : checkTreeNode 12 85 10 [4,1,0,6,8,9,2,0,0,7,3] [] [] t72704 = true := by
  decide +kernel
def t72703 : CertTree := (.conflictDup 1 3 9 11)
theorem t72703_ok : checkTreeNode 12 85 10 [4,1,9,6,8,0,2,0,0,7,3] [] [] t72703 = true := by
  decide +kernel
def t72702 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t72702_ok : checkTreeNode 12 85 10 [4,1,0,6,8,0,2,0,0,7,3] [9] [] t72702 = true := by
  decide +kernel
def t72701 : CertTree := (.conflictDup 6 8 9 11)
theorem t72701_ok : checkTreeNode 12 85 10 [4,1,0,6,0,0,2,9,7,8,3] [] [] t72701 = true := by
  decide +kernel
def t72700 : CertTree := (.conflictDup 5 7 9 11)
theorem t72700_ok : checkTreeNode 12 85 10 [4,1,0,6,0,9,2,0,7,8,3] [] [] t72700 = true := by
  decide +kernel
def t72699 : CertTree := (.conflictDup 3 5 8 10)
theorem t72699_ok : checkTreeNode 12 85 10 [4,1,0,6,9,0,2,0,7,8,3] [] [] t72699 = true := by
  decide +kernel
def t72698 : CertTree := (.conflictDup 2 4 8 10)
theorem t72698_ok : checkTreeNode 12 85 10 [4,1,9,6,0,0,2,0,7,8,3] [] [] t72698 = true := by
  decide +kernel
def t72697 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t72697_ok : checkTreeNode 12 85 10 [4,1,0,6,0,0,2,0,7,8,3] [9] [] t72697 = true := by
  decide +kernel
def t72639 : CertTree := (.branch false t110686 [(2,t110687),(4,t110688),(6,t110689),(7,t110690)])
theorem t72639_ok : checkTreeNode 12 85 10 [4,1,0,8,0,2,0,0,7,6,3] [] [] t72639 = true := by
  dsimp only [t72639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110686_ok,t110687_ok,t110688_ok,t110689_ok,t110690_ok]
  decide +kernel
def t72638 : CertTree := (.advance 4 6 t110685)
theorem t72638_ok : checkTreeNode 12 85 10 [4,1,0,0,8,2,0,7,0,6,3] [] [] t72638 = true := by
  dsimp only [t72638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110685_ok]
  decide +kernel
def t72637 : CertTree := (.branch false t110680 [(2,t110681),(4,t110682),(6,t110683),(8,t110684)])
theorem t72637_ok : checkTreeNode 12 85 10 [4,1,0,8,0,2,0,7,0,6,3] [] [] t72637 = true := by
  dsimp only [t72637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110680_ok,t110681_ok,t110682_ok,t110683_ok,t110684_ok]
  decide +kernel
def t72636 : CertTree := (.branch false t110675 [(2,t110676),(4,t110677),(6,t110678),(7,t110679)])
theorem t72636_ok : checkTreeNode 12 85 10 [4,1,0,7,0,2,0,0,8,6,3] [] [] t72636 = true := by
  dsimp only [t72636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110675_ok,t110676_ok,t110677_ok,t110678_ok,t110679_ok]
  decide +kernel
def t72635 : CertTree := (.branch false t110670 [(2,t110671),(4,t110672),(6,t110673),(8,t110674)])
theorem t72635_ok : checkTreeNode 12 85 10 [4,1,0,7,0,2,0,8,0,6,3] [] [] t72635 = true := by
  dsimp only [t72635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110670_ok,t110671_ok,t110672_ok,t110673_ok,t110674_ok]
  decide +kernel
def t72634 : CertTree := (.advance 5 7 t110669)
theorem t72634_ok : checkTreeNode 12 85 10 [4,1,0,7,0,2,8,0,0,6,3] [] [] t72634 = true := by
  dsimp only [t72634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110669_ok]
  decide +kernel
def t39280 : CertTree := (.branch false t72722 [(2,t72723),(3,t72724),(5,t72725),(7,t72726)])
theorem t39280_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,2,0,8,7,3] [] [] t39280 = true := by
  dsimp only [t39280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72722_ok,t72723_ok,t72724_ok,t72725_ok,t72726_ok]
  decide +kernel
def t39279 : CertTree := (.conflictDup 6 8 9 11)
theorem t39279_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,2,8,0,7,3] [] [] t39279 = true := by
  decide +kernel
def t39278 : CertTree := (.conflictDup 5 7 9 11)
theorem t39278_ok : checkTreeNode 12 85 9 [4,1,0,0,6,8,2,0,0,7,3] [] [] t39278 = true := by
  decide +kernel
def t39277 : CertTree := (.branch false t72717 [(2,t72718),(5,t72719),(7,t72720),(8,t72721)])
theorem t39277_ok : checkTreeNode 12 85 9 [4,1,0,8,6,0,2,0,0,7,3] [] [] t39277 = true := by
  dsimp only [t39277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72717_ok,t72718_ok,t72719_ok,t72720_ok,t72721_ok]
  decide +kernel
def t39276 : CertTree := (.dual 20 [(1,p 0xbae5a0e44831478a41852082902),(2,p 0x5d321071e398a2c420c2104),(1,p 0x2a89083873182108),(1,p 0x2689083873182108)] [])
theorem t39276_ok : checkTreeNode 12 85 9 [4,1,8,0,6,0,2,0,0,7,3] [] [] t39276 = true := by
  decide +kernel
def t39275 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t39275_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,2,0,0,7,3] [8] [] t39275 = true := by
  decide +kernel
def t39274 : CertTree := (.branch false t72712 [(2,t72713),(3,t72714),(5,t72715),(7,t72716)])
theorem t39274_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,2,0,7,8,3] [] [] t39274 = true := by
  dsimp only [t39274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72712_ok,t72713_ok,t72714_ok,t72715_ok,t72716_ok]
  decide +kernel
def t39273 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t39273_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,2,8,7,0,3] [] [] t39273 = true := by
  decide +kernel
def t39272 : CertTree := (.dual 9998 [(333,p 0x172d492e5a0e2d061282913c718838c2),(1000,p 0x5cb524990838d1c318818c2),(667,p 0x5cb524990838b1c318818c2)] [])
theorem t39272_ok : checkTreeNode 12 85 9 [4,1,0,0,6,8,2,0,7,0,3] [] [] t39272 = true := by
  decide +kernel
def t39271 : CertTree := (.dual 10000 [(741,p 0x172d492e520e4c831439882c518828c2),(370,p 0x172d492e4a0e44731439882c518828c2),(741,p 0xa528318c)] [])
theorem t39271_ok : checkTreeNode 12 85 9 [4,1,0,8,6,0,2,0,7,0,3] [] [] t39271 = true := by
  decide +kernel
def t39270 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a2c420c2104)] [])
theorem t39270_ok : checkTreeNode 12 85 9 [4,1,8,0,6,0,2,0,7,0,3] [] [] t39270 = true := by
  decide +kernel
def t39269 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t39269_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,2,0,7,0,3] [8] [] t39269 = true := by
  decide +kernel
def t39268 : CertTree := (.branch false t72707 [(2,t72708),(4,t72709),(5,t72710),(7,t72711)])
theorem t39268_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,2,0,8,7,3] [] [] t39268 = true := by
  dsimp only [t39268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72707_ok,t72708_ok,t72709_ok,t72710_ok,t72711_ok]
  decide +kernel
def t39267 : CertTree := (.conflictDup 6 8 9 11)
theorem t39267_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,2,8,0,7,3] [] [] t39267 = true := by
  decide +kernel
def t39266 : CertTree := (.conflictDup 5 7 9 11)
theorem t39266_ok : checkTreeNode 12 85 9 [4,1,0,6,0,8,2,0,0,7,3] [] [] t39266 = true := by
  decide +kernel
def t39265 : CertTree := (.branch false t72702 [(2,t72703),(5,t72704),(7,t72705),(8,t72706)])
theorem t39265_ok : checkTreeNode 12 85 9 [4,1,0,6,8,0,2,0,0,7,3] [] [] t39265 = true := by
  dsimp only [t39265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72702_ok,t72703_ok,t72704_ok,t72705_ok,t72706_ok]
  decide +kernel
def t39264 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t39264_ok : checkTreeNode 12 85 9 [4,1,8,6,0,0,2,0,0,7,3] [] [] t39264 = true := by
  decide +kernel
def t39263 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t39263_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,2,0,0,7,3] [8] [] t39263 = true := by
  decide +kernel
def t39262 : CertTree := (.branch false t72697 [(2,t72698),(4,t72699),(5,t72700),(7,t72701)])
theorem t39262_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,2,0,7,8,3] [] [] t39262 = true := by
  dsimp only [t39262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72697_ok,t72698_ok,t72699_ok,t72700_ok,t72701_ok]
  decide +kernel
def t39261 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t39261_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,2,8,7,0,3] [] [] t39261 = true := by
  decide +kernel
def t39260 : CertTree := (.dual 10002 [(833,p 0x172d492a4a0e25061e394824418820c2),(834,p 0x172d49264a0e21061e394824418820c2)] [])
theorem t39260_ok : checkTreeNode 12 85 9 [4,1,0,6,0,8,2,0,7,0,3] [] [] t39260 = true := by
  decide +kernel
def t39259 : CertTree := (.dual 10000 [(741,p 0x172d492e520e4c831439882c518828c2),(370,p 0x172d492e4a0e44731439882c518828c2),(741,p 0xa528318c)] [])
theorem t39259_ok : checkTreeNode 12 85 9 [4,1,0,6,8,0,2,0,7,0,3] [] [] t39259 = true := by
  decide +kernel
def t39258 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t39258_ok : checkTreeNode 12 85 9 [4,1,8,6,0,0,2,0,7,0,3] [] [] t39258 = true := by
  decide +kernel
def t39257 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t39257_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,2,0,7,0,3] [8] [] t39257 = true := by
  decide +kernel
def t39218 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] [])
theorem t39218_ok : checkTreeNode 12 85 9 [4,1,0,0,0,2,0,8,7,6,3] [] [] t39218 = true := by
  decide +kernel
def t39217 : CertTree := (.dual 10 [(1,p 0x5c941c4a0c3cf24418820c2),(2,p 0x21081a48e18c4),(1,p 0x2108)] [])
theorem t39217_ok : checkTreeNode 12 85 9 [4,1,0,0,0,2,8,0,7,6,3] [] [] t39217 = true := by
  decide +kernel
def t39216 : CertTree := (.dual 9 [(1,p 0x55120e60e728d1c318818c2),(2,p 0x2678e730d1c318818c2)] [])
theorem t39216_ok : checkTreeNode 12 85 9 [4,1,0,0,8,2,0,0,7,6,3] [] [] t39216 = true := by
  decide +kernel
def t39215 : CertTree := (.advance 9 11 t72639)
theorem t39215_ok : checkTreeNode 12 85 9 [4,1,0,8,0,2,0,0,7,6,3] [] [] t39215 = true := by
  dsimp only [t39215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72639_ok]
  decide +kernel
def t39214 : CertTree := (.conflictDup 1 3 9 11)
theorem t39214_ok : checkTreeNode 12 85 9 [4,1,8,0,0,2,0,0,7,6,3] [] [] t39214 = true := by
  decide +kernel
def t39213 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t39213_ok : checkTreeNode 12 85 9 [4,1,0,0,0,2,0,0,7,6,3] [8] [] t39213 = true := by
  decide +kernel
def t39212 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t39212_ok : checkTreeNode 12 85 9 [4,1,0,0,0,2,0,7,8,6,3] [] [] t39212 = true := by
  decide +kernel
def t39211 : CertTree := (.dual 9 [(1,p 0xb96940949c4a4c44f24418820c2),(1,p 0x4a523491c318818c2),(1,p 0x2108)] [])
theorem t39211_ok : checkTreeNode 12 85 9 [4,1,0,0,0,2,8,7,0,6,3] [] [] t39211 = true := by
  decide +kernel
def t39210 : CertTree := (.advance 9 11 t72638)
theorem t39210_ok : checkTreeNode 12 85 9 [4,1,0,0,8,2,0,7,0,6,3] [] [] t39210 = true := by
  dsimp only [t39210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72638_ok]
  decide +kernel
def t39209 : CertTree := (.advance 9 11 t72637)
theorem t39209_ok : checkTreeNode 12 85 9 [4,1,0,8,0,2,0,7,0,6,3] [] [] t39209 = true := by
  dsimp only [t39209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72637_ok]
  decide +kernel
def t39208 : CertTree := (.conflictDup 1 3 9 11)
theorem t39208_ok : checkTreeNode 12 85 9 [4,1,8,0,0,2,0,7,0,6,3] [] [] t39208 = true := by
  decide +kernel
def t39207 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t39207_ok : checkTreeNode 12 85 9 [4,1,0,0,0,2,0,7,0,6,3] [8] [] t39207 = true := by
  decide +kernel
def t39206 : CertTree := (.advance 9 11 t72636)
theorem t39206_ok : checkTreeNode 12 85 9 [4,1,0,7,0,2,0,0,8,6,3] [] [] t39206 = true := by
  dsimp only [t39206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72636_ok]
  decide +kernel
def t39205 : CertTree := (.advance 9 11 t72635)
theorem t39205_ok : checkTreeNode 12 85 9 [4,1,0,7,0,2,0,8,0,6,3] [] [] t39205 = true := by
  dsimp only [t39205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72635_ok]
  decide +kernel
def t39204 : CertTree := (.advance 9 11 t72634)
theorem t39204_ok : checkTreeNode 12 85 9 [4,1,0,7,0,2,8,0,0,6,3] [] [] t39204 = true := by
  dsimp only [t39204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72634_ok]
  decide +kernel
def t39203 : CertTree := (.dual 9999 [(769,p 0xbae992730839439c834618830c2),(385,p 0x1744f1ce60e18c4),(2308,p 0x9a239ce),(384,p 0x264210)] [])
theorem t39203_ok : checkTreeNode 12 85 9 [4,1,0,7,8,2,0,0,0,6,3] [] [] t39203 = true := by
  decide +kernel
def t39202 : CertTree := (.conflictDup 1 3 9 11)
theorem t39202_ok : checkTreeNode 12 85 9 [4,1,8,7,0,2,0,0,0,6,3] [] [] t39202 = true := by
  decide +kernel
def t39201 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t39201_ok : checkTreeNode 12 85 9 [4,1,0,7,0,2,0,0,0,6,3] [8] [] t39201 = true := by
  decide +kernel
def t19494 : CertTree := (.branch false t39275 [(2,t39276),(3,t39277),(5,t39278),(7,t39279),(8,t39280)])
theorem t19494_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,2,0,0,7,3] [] [] t19494 = true := by
  dsimp only [t19494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39275_ok,t39276_ok,t39277_ok,t39278_ok,t39279_ok,t39280_ok]
  decide +kernel
def t19493 : CertTree := (.branch false t39269 [(2,t39270),(3,t39271),(5,t39272),(7,t39273),(9,t39274)])
theorem t19493_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,2,0,7,0,3] [] [] t19493 = true := by
  dsimp only [t19493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39269_ok,t39270_ok,t39271_ok,t39272_ok,t39273_ok,t39274_ok]
  decide +kernel
def t19492 : CertTree := (.dual 10000 [(185,p 0x2eb96940b49c992628f2c518828c2),(371,p 0x2eb96940a49c990628f2c518828c2),(370,p 0x2eb96940a49c890628d2c518828c2),(555,p 0x175494a078e628b1c318818c2)] [])
theorem t19492_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,2,7,0,0,3] [] [] t19492 = true := by
  decide +kernel
def t19491 : CertTree := (.dual 5003 [(195,p 0x2ebae5a0e2d061682933c718838c2),(552,p 0xbae890838b1c318818c2),(97,p 0xba6890838b1c318818c2),(65,p 0x174d121071618c6),(65,p 0x5d321081218c6)] [])
theorem t19491_ok : checkTreeNode 12 85 8 [4,1,0,0,6,7,2,0,0,0,3] [] [] t19491 = true := by
  decide +kernel
def t19490 : CertTree := (.dual 10003 [(769,p 0x2ebae5a0e4c8314398834518828c2),(257,p 0x2ebaa4a0e44731439882c518828c2),(512,p 0x5494a4318c)] [])
theorem t19490_ok : checkTreeNode 12 85 8 [4,1,0,7,6,0,2,0,0,0,3] [] [] t19490 = true := by
  decide +kernel
def t19489 : CertTree := (.dual 8 [(1,p 0x2ebaa4a0e44731458a41852082102),(1,p 0x2e9a2420e3c63142108),(1,p 0x2a4a52)] [])
theorem t19489_ok : checkTreeNode 12 85 8 [4,1,7,0,6,0,2,0,0,0,3] [] [] t19489 = true := by
  decide +kernel
def t19488 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t19488_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,2,0,0,0,3] [7] [] t19488 = true := by
  decide +kernel
def t19487 : CertTree := (.branch false t39263 [(2,t39264),(4,t39265),(5,t39266),(7,t39267),(8,t39268)])
theorem t19487_ok : checkTreeNode 12 85 8 [4,1,0,6,0,0,2,0,0,7,3] [] [] t19487 = true := by
  dsimp only [t19487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39263_ok,t39264_ok,t39265_ok,t39266_ok,t39267_ok,t39268_ok]
  decide +kernel
def t19486 : CertTree := (.branch false t39257 [(2,t39258),(4,t39259),(5,t39260),(7,t39261),(9,t39262)])
theorem t19486_ok : checkTreeNode 12 85 8 [4,1,0,6,0,0,2,0,7,0,3] [] [] t19486 = true := by
  dsimp only [t19486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39257_ok,t39258_ok,t39259_ok,t39260_ok,t39261_ok,t39262_ok]
  decide +kernel
def t19485 : CertTree := (.dual 16 [(1,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb94940949c89e314824418820c2)] [])
theorem t19485_ok : checkTreeNode 12 85 8 [4,1,0,6,0,0,2,7,0,0,3] [] [] t19485 = true := by
  decide +kernel
def t19484 : CertTree := (.dual 10000 [(250,p 0x2ebae5a0e2d062641483c718830c2),(167,p 0x2ebae520e250622394824418820c2),(916,p 0x2eba64a0e21061e314824418820c2),(667,p 0x2a4a52)] [])
theorem t19484_ok : checkTreeNode 12 85 8 [4,1,0,6,0,7,2,0,0,0,3] [] [] t19484 = true := by
  decide +kernel
def t19483 : CertTree := (.dual 10003 [(769,p 0x2ebae5a0e4c8314398834518828c2),(257,p 0x2ebaa4a0e44731439882c518828c2),(512,p 0x5494a4318c)] [])
theorem t19483_ok : checkTreeNode 12 85 8 [4,1,0,6,7,0,2,0,0,0,3] [] [] t19483 = true := by
  decide +kernel
def t19482 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4d11ca40c51852882942),(1,p 0xbaeb9283913c62902946),(2,p 0x5d75c841c89e3148),(3,p 0x5d744841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t19482_ok : checkTreeNode 12 85 8 [4,1,7,6,0,0,2,0,0,0,3] [] [] t19482 = true := by
  decide +kernel
def t19481 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t19481_ok : checkTreeNode 12 85 8 [4,1,0,6,0,0,2,0,0,0,3] [7] [] t19481 = true := by
  decide +kernel
def t19464 : CertTree := (.branch false t39213 [(2,t39214),(3,t39215),(4,t39216),(6,t39217),(7,t39218)])
theorem t19464_ok : checkTreeNode 12 85 8 [4,1,0,0,0,2,0,0,7,6,3] [] [] t19464 = true := by
  dsimp only [t19464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39213_ok,t39214_ok,t39215_ok,t39216_ok,t39217_ok,t39218_ok]
  decide +kernel
def t19463 : CertTree := (.branch false t39207 [(2,t39208),(3,t39209),(4,t39210),(6,t39211),(8,t39212)])
theorem t19463_ok : checkTreeNode 12 85 8 [4,1,0,0,0,2,0,7,0,6,3] [] [] t19463 = true := by
  dsimp only [t19463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39207_ok,t39208_ok,t39209_ok,t39210_ok,t39211_ok,t39212_ok]
  decide +kernel
def t19462 : CertTree := (.conflictDup 5 7 9 11)
theorem t19462_ok : checkTreeNode 12 85 8 [4,1,0,0,0,2,7,0,0,6,3] [] [] t19462 = true := by
  decide +kernel
def t19461 : CertTree := (.conflictDup 4 6 9 11)
theorem t19461_ok : checkTreeNode 12 85 8 [4,1,0,0,7,2,0,0,0,6,3] [] [] t19461 = true := by
  decide +kernel
def t19460 : CertTree := (.branch false t39201 [(2,t39202),(4,t39203),(6,t39204),(7,t39205),(8,t39206)])
theorem t19460_ok : checkTreeNode 12 85 8 [4,1,0,7,0,2,0,0,0,6,3] [] [] t19460 = true := by
  dsimp only [t19460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39201_ok,t39202_ok,t39203_ok,t39204_ok,t39205_ok,t39206_ok]
  decide +kernel
def t19459 : CertTree := (.dual 10002 [(1429,p 0x175d120e61e68841842082102),(1428,p 0x1344f1ce61a2108)] [])
theorem t19459_ok : checkTreeNode 12 85 8 [4,1,7,0,0,2,0,0,0,6,3] [] [] t19459 = true := by
  decide +kernel
def t19458 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t19458_ok : checkTreeNode 12 85 8 [4,1,0,0,0,2,0,0,0,6,3] [7] [] t19458 = true := by
  decide +kernel
def t8955 : CertTree := (.branch false t19488 [(2,t19489),(3,t19490),(5,t19491),(7,t19492),(8,t19493),(9,t19494)])
theorem t8955_ok : checkTreeNode 12 85 7 [4,1,0,0,6,0,2,0,0,0,3] [] [] t8955 = true := by
  dsimp only [t8955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19488_ok,t19489_ok,t19490_ok,t19491_ok,t19492_ok,t19493_ok,t19494_ok]
  decide +kernel
def t8954 : CertTree := (.branch false t19481 [(2,t19482),(4,t19483),(5,t19484),(7,t19485),(8,t19486),(9,t19487)])
theorem t8954_ok : checkTreeNode 12 85 7 [4,1,0,6,0,0,2,0,0,0,3] [] [] t8954 = true := by
  dsimp only [t8954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19481_ok,t19482_ok,t19483_ok,t19484_ok,t19485_ok,t19486_ok,t19487_ok]
  decide +kernel
def t8953 : CertTree := (.dual 10000 [(370,p 0x5d754941c89e68a41852082102),(371,p 0x5d74c941c79e58a41852082102),(864,p 0x5d74c941c79e58841842082102),(123,p 0x5d344841c7962108),(1235,p 0x174d121071e294a),(123,p 0x5d321081a294a),(124,p 0x5494a4294a),(123,p 0xa528294a)] [])
theorem t8953_ok : checkTreeNode 12 85 7 [4,1,6,0,0,0,2,0,0,0,3] [] [] t8953 = true := by
  decide +kernel
def t8952 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f34518828c2),(1,p 0xbaeb9283913cd2c418820c2),(2,p 0xbaeb9083913cd24418820c2),(3,p 0xbae890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t8952_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,2,0,0,0,3] [6] [] t8952 = true := by
  decide +kernel
def t8941 : CertTree := (.branch false t19458 [(2,t19459),(3,t19460),(4,t19461),(6,t19462),(7,t19463),(8,t19464)])
theorem t8941_ok : checkTreeNode 12 85 7 [4,1,0,0,0,2,0,0,0,6,3] [] [] t8941 = true := by
  dsimp only [t8941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19458_ok,t19459_ok,t19460_ok,t19461_ok,t19462_ok,t19463_ok,t19464_ok]
  decide +kernel
end Pure12L85
