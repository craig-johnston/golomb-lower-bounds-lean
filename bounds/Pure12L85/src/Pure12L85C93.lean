import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t199132 : CertTree := (.conflictDup 6 8 8 10)
theorem t199132_ok : checkTreeNode 12 85 14 [5,1,0,11,12,2,8,9,13,4,3] [] [] t199132 = true := by
  decide +kernel
def t199131 : CertTree := (.conflictDup 0 3 5 8)
theorem t199131_ok : checkTreeNode 12 85 14 [5,1,13,11,12,2,8,9,0,4,3] [] [] t199131 = true := by
  decide +kernel
def t199130 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199130_ok : checkTreeNode 12 85 14 [5,1,0,11,12,2,8,9,0,4,3] [13] [] t199130 = true := by
  decide +kernel
def t199129 : CertTree := (.conflictDup 4 6 8 10)
theorem t199129_ok : checkTreeNode 12 85 14 [5,1,0,9,13,2,8,12,11,4,3] [] [] t199129 = true := by
  decide +kernel
def t199128 : CertTree := (.conflictDup 1 4 7 9)
theorem t199128_ok : checkTreeNode 12 85 14 [5,1,13,9,0,2,8,12,11,4,3] [] [] t199128 = true := by
  decide +kernel
def t199127 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199127_ok : checkTreeNode 12 85 14 [5,1,0,9,0,2,8,12,11,4,3] [13] [] t199127 = true := by
  decide +kernel
def t199126 : CertTree := (.conflictDup 3 7 7 11)
theorem t199126_ok : checkTreeNode 12 85 14 [5,1,0,9,12,2,8,13,11,4,3] [] [] t199126 = true := by
  decide +kernel
def t199125 : CertTree := (.conflictDup 2 4 4 7)
theorem t199125_ok : checkTreeNode 12 85 14 [5,1,13,9,12,2,8,0,11,4,3] [] [] t199125 = true := by
  decide +kernel
def t199124 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199124_ok : checkTreeNode 12 85 14 [5,1,0,9,12,2,8,0,11,4,3] [13] [] t199124 = true := by
  decide +kernel
def t199123 : CertTree := (.conflictDup 3 5 8 10)
theorem t199123_ok : checkTreeNode 12 85 14 [5,1,0,9,8,2,12,11,13,4,3] [] [] t199123 = true := by
  decide +kernel
def t199122 : CertTree := (.conflictDup 1 4 6 8)
theorem t199122_ok : checkTreeNode 12 85 14 [5,1,13,9,8,2,12,11,0,4,3] [] [] t199122 = true := by
  decide +kernel
def t199121 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199121_ok : checkTreeNode 12 85 14 [5,1,0,9,8,2,12,11,0,4,3] [13] [] t199121 = true := by
  decide +kernel
def t199120 : CertTree := (.conflictDup 3 5 6 8)
theorem t199120_ok : checkTreeNode 12 85 14 [5,1,0,8,13,2,9,12,10,4,3] [] [] t199120 = true := by
  decide +kernel
def t199119 : CertTree := (.conflictDup 1 3 8 10)
theorem t199119_ok : checkTreeNode 12 85 14 [5,1,13,8,0,2,9,12,10,4,3] [] [] t199119 = true := by
  decide +kernel
def t199118 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199118_ok : checkTreeNode 12 85 14 [5,1,0,8,0,2,9,12,10,4,3] [13] [] t199118 = true := by
  decide +kernel
def t181165 : CertTree := (.conflictDup 5 8 8 11)
theorem t181165_ok : checkTreeNode 12 85 13 [5,1,0,10,0,2,9,8,12,4,3] [] [] t181165 = true := by
  decide +kernel
def t181164 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t181164_ok : checkTreeNode 12 85 13 [5,1,0,10,12,2,9,8,0,4,3] [] [] t181164 = true := by
  decide +kernel
def t181163 : CertTree := (.dual 5 [(1,p 0x1729281e3148)] [])
theorem t181163_ok : checkTreeNode 12 85 13 [5,1,12,10,0,2,9,8,0,4,3] [] [] t181163 = true := by
  decide +kernel
def t181162 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t181162_ok : checkTreeNode 12 85 13 [5,1,0,10,0,2,9,8,0,4,3] [12] [] t181162 = true := by
  decide +kernel
def t181161 : CertTree := (.conflictDup 3 5 8 11)
theorem t181161_ok : checkTreeNode 12 85 13 [5,1,0,10,9,2,0,8,12,4,3] [] [] t181161 = true := by
  decide +kernel
def t181160 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t181160_ok : checkTreeNode 12 85 13 [5,1,0,10,9,2,12,8,0,4,3] [] [] t181160 = true := by
  decide +kernel
def t181159 : CertTree := (.dual 10002 [(714,p 0x5cb4a0992730839439c8),(715,p 0x2e5a5044839839ca)] [])
theorem t181159_ok : checkTreeNode 12 85 13 [5,1,12,10,9,2,0,8,0,4,3] [] [] t181159 = true := by
  decide +kernel
def t181158 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t181158_ok : checkTreeNode 12 85 13 [5,1,0,10,9,2,0,8,0,4,3] [12] [] t181158 = true := by
  decide +kernel
def t181157 : CertTree := (.conflictDup 5 8 8 11)
theorem t181157_ok : checkTreeNode 12 85 13 [5,1,0,11,0,2,8,9,12,4,3] [] [] t181157 = true := by
  decide +kernel
def t181156 : CertTree := (.branch false t199130 [(2,t199131),(8,t199132)])
theorem t181156_ok : checkTreeNode 12 85 13 [5,1,0,11,12,2,8,9,0,4,3] [] [] t181156 = true := by
  dsimp only [t181156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199130_ok,t199131_ok,t199132_ok]
  decide +kernel
def t181155 : CertTree := (.dual 2 [(1,p 0xa4a4314a)] [])
theorem t181155_ok : checkTreeNode 12 85 13 [5,1,12,11,0,2,8,9,0,4,3] [] [] t181155 = true := by
  decide +kernel
def t181154 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t181154_ok : checkTreeNode 12 85 13 [5,1,0,11,0,2,8,9,0,4,3] [12] [] t181154 = true := by
  decide +kernel
def t181153 : CertTree := (.branch false t199127 [(2,t199128),(4,t199129)])
theorem t181153_ok : checkTreeNode 12 85 13 [5,1,0,9,0,2,8,12,11,4,3] [] [] t181153 = true := by
  dsimp only [t181153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199127_ok,t199128_ok,t199129_ok]
  decide +kernel
def t181152 : CertTree := (.branch false t199124 [(2,t199125),(7,t199126)])
theorem t181152_ok : checkTreeNode 12 85 13 [5,1,0,9,12,2,8,0,11,4,3] [] [] t181152 = true := by
  dsimp only [t181152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199124_ok,t199125_ok,t199126_ok]
  decide +kernel
def t181151 : CertTree := (.conflictDup 0 3 8 11)
theorem t181151_ok : checkTreeNode 12 85 13 [5,1,12,9,0,2,8,0,11,4,3] [] [] t181151 = true := by
  decide +kernel
def t181150 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181150_ok : checkTreeNode 12 85 13 [5,1,0,9,0,2,8,0,11,4,3] [12] [] t181150 = true := by
  decide +kernel
def t181149 : CertTree := (.conflictDup 6 8 8 11)
theorem t181149_ok : checkTreeNode 12 85 13 [5,1,0,9,0,2,8,11,12,4,3] [] [] t181149 = true := by
  decide +kernel
def t181148 : CertTree := (.conflictDup 3 5 5 8)
theorem t181148_ok : checkTreeNode 12 85 13 [5,1,0,9,12,2,8,11,0,4,3] [] [] t181148 = true := by
  decide +kernel
def t181147 : CertTree := (.conflictDup 2 4 5 8)
theorem t181147_ok : checkTreeNode 12 85 13 [5,1,12,9,0,2,8,11,0,4,3] [] [] t181147 = true := by
  decide +kernel
def t181146 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t181146_ok : checkTreeNode 12 85 13 [5,1,0,9,0,2,8,11,0,4,3] [12] [] t181146 = true := by
  decide +kernel
def t181145 : CertTree := (.conflictDup 3 5 8 11)
theorem t181145_ok : checkTreeNode 12 85 13 [5,1,0,11,8,2,0,9,12,4,3] [] [] t181145 = true := by
  decide +kernel
def t181144 : CertTree := (.conflictDup 3 6 6 8)
theorem t181144_ok : checkTreeNode 12 85 13 [5,1,0,11,8,2,12,9,0,4,3] [] [] t181144 = true := by
  decide +kernel
def t181143 : CertTree := (.dual 10002 [(714,p 0x5cb4a0992730839439c8),(715,p 0x2e5a5044839839ca)] [])
theorem t181143_ok : checkTreeNode 12 85 13 [5,1,12,11,8,2,0,9,0,4,3] [] [] t181143 = true := by
  decide +kernel
def t181142 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t181142_ok : checkTreeNode 12 85 13 [5,1,0,11,8,2,0,9,0,4,3] [12] [] t181142 = true := by
  decide +kernel
def t181141 : CertTree := (.conflictDup 3 6 8 11)
theorem t181141_ok : checkTreeNode 12 85 13 [5,1,0,9,8,2,0,11,12,4,3] [] [] t181141 = true := by
  decide +kernel
def t181140 : CertTree := (.branch false t199121 [(2,t199122),(8,t199123)])
theorem t181140_ok : checkTreeNode 12 85 13 [5,1,0,9,8,2,12,11,0,4,3] [] [] t181140 = true := by
  dsimp only [t181140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199121_ok,t199122_ok,t199123_ok]
  decide +kernel
def t181139 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t181139_ok : checkTreeNode 12 85 13 [5,1,12,9,8,2,0,11,0,4,3] [] [] t181139 = true := by
  decide +kernel
def t181138 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t181138_ok : checkTreeNode 12 85 13 [5,1,0,9,8,2,0,11,0,4,3] [12] [] t181138 = true := by
  decide +kernel
def t181137 : CertTree := (.branch false t199118 [(2,t199119),(4,t199120)])
theorem t181137_ok : checkTreeNode 12 85 13 [5,1,0,8,0,2,9,12,10,4,3] [] [] t181137 = true := by
  dsimp only [t181137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199118_ok,t199119_ok,t199120_ok]
  decide +kernel
def t181136 : CertTree := (.conflictDup 4 6 8 10)
theorem t181136_ok : checkTreeNode 12 85 13 [5,1,0,8,12,2,9,0,10,4,3] [] [] t181136 = true := by
  decide +kernel
def t181135 : CertTree := (.dual 2 [(1,p 0x8420314a)] [])
theorem t181135_ok : checkTreeNode 12 85 13 [5,1,12,8,0,2,9,0,10,4,3] [] [] t181135 = true := by
  decide +kernel
def t181134 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181134_ok : checkTreeNode 12 85 13 [5,1,0,8,0,2,9,0,10,4,3] [12] [] t181134 = true := by
  decide +kernel
def t181133 : CertTree := (.conflictDup 6 8 8 11)
theorem t181133_ok : checkTreeNode 12 85 13 [5,1,0,8,0,2,9,10,12,4,3] [] [] t181133 = true := by
  decide +kernel
def t181132 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t181132_ok : checkTreeNode 12 85 13 [5,1,0,8,12,2,9,10,0,4,3] [] [] t181132 = true := by
  decide +kernel
def t181131 : CertTree := (.conflictDup 1 4 5 8)
theorem t181131_ok : checkTreeNode 12 85 13 [5,1,12,8,0,2,9,10,0,4,3] [] [] t181131 = true := by
  decide +kernel
def t181130 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t181130_ok : checkTreeNode 12 85 13 [5,1,0,8,0,2,9,10,0,4,3] [12] [] t181130 = true := by
  decide +kernel
def t181129 : CertTree := (.conflictDup 3 6 8 11)
theorem t181129_ok : checkTreeNode 12 85 13 [5,1,0,8,9,2,0,10,12,4,3] [] [] t181129 = true := by
  decide +kernel
def t181128 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t181128_ok : checkTreeNode 12 85 13 [5,1,0,8,9,2,12,10,0,4,3] [] [] t181128 = true := by
  decide +kernel
def t181127 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t181127_ok : checkTreeNode 12 85 13 [5,1,12,8,9,2,0,10,0,4,3] [] [] t181127 = true := by
  decide +kernel
def t181126 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t181126_ok : checkTreeNode 12 85 13 [5,1,0,8,9,2,0,10,0,4,3] [12] [] t181126 = true := by
  decide +kernel
def t150165 : CertTree := (.branch false t181162 [(2,t181163),(4,t181164),(8,t181165)])
theorem t150165_ok : checkTreeNode 12 85 12 [5,1,0,10,0,2,9,8,0,4,3] [] [] t150165 = true := by
  dsimp only [t150165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181162_ok,t181163_ok,t181164_ok,t181165_ok]
  decide +kernel
def t150164 : CertTree := (.branch false t181158 [(2,t181159),(6,t181160),(8,t181161)])
theorem t150164_ok : checkTreeNode 12 85 12 [5,1,0,10,9,2,0,8,0,4,3] [] [] t150164 = true := by
  dsimp only [t150164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181158_ok,t181159_ok,t181160_ok,t181161_ok]
  decide +kernel
def t150163 : CertTree := (.conflictDup 6 8 8 11)
theorem t150163_ok : checkTreeNode 12 85 12 [5,1,0,9,0,2,10,8,11,4,3] [] [] t150163 = true := by
  decide +kernel
def t150162 : CertTree := (.conflictDup 3 5 5 8)
theorem t150162_ok : checkTreeNode 12 85 12 [5,1,0,9,11,2,10,8,0,4,3] [] [] t150162 = true := by
  decide +kernel
def t150161 : CertTree := (.conflictDup 2 4 5 8)
theorem t150161_ok : checkTreeNode 12 85 12 [5,1,11,9,0,2,10,8,0,4,3] [] [] t150161 = true := by
  decide +kernel
def t150160 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150160_ok : checkTreeNode 12 85 12 [5,1,0,9,0,2,10,8,0,4,3] [11] [] t150160 = true := by
  decide +kernel
def t150159 : CertTree := (.conflictDup 3 5 7 9)
theorem t150159_ok : checkTreeNode 12 85 12 [5,1,0,9,10,2,0,8,11,4,3] [] [] t150159 = true := by
  decide +kernel
def t150158 : CertTree := (.conflictDup 3 5 6 8)
theorem t150158_ok : checkTreeNode 12 85 12 [5,1,0,9,10,2,11,8,0,4,3] [] [] t150158 = true := by
  decide +kernel
def t150157 : CertTree := (.conflictDup 1 3 4 6)
theorem t150157_ok : checkTreeNode 12 85 12 [5,1,11,9,10,2,0,8,0,4,3] [] [] t150157 = true := by
  decide +kernel
def t150156 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150156_ok : checkTreeNode 12 85 12 [5,1,0,9,10,2,0,8,0,4,3] [11] [] t150156 = true := by
  decide +kernel
def t150155 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t150155_ok : checkTreeNode 12 85 12 [5,1,0,0,0,2,8,9,11,4,3] [] [] t150155 = true := by
  decide +kernel
def t150154 : CertTree := (.dual 5 [(1,p 0xb92940d1c318818c2),(1,p 0x94a448e18c4)] [])
theorem t150154_ok : checkTreeNode 12 85 12 [5,1,0,0,11,2,8,9,0,4,3] [] [] t150154 = true := by
  decide +kernel
def t150153 : CertTree := (.branch false t181154 [(2,t181155),(4,t181156),(8,t181157)])
theorem t150153_ok : checkTreeNode 12 85 12 [5,1,0,11,0,2,8,9,0,4,3] [] [] t150153 = true := by
  dsimp only [t150153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181154_ok,t181155_ok,t181156_ok,t181157_ok]
  decide +kernel
def t150152 : CertTree := (.conflictDup 0 3 6 8)
theorem t150152_ok : checkTreeNode 12 85 12 [5,1,11,0,0,2,8,9,0,4,3] [] [] t150152 = true := by
  decide +kernel
def t150151 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t150151_ok : checkTreeNode 12 85 12 [5,1,0,0,0,2,8,9,0,4,3] [11] [] t150151 = true := by
  decide +kernel
def t150150 : CertTree := (.branch false t181150 [(2,t181151),(4,t181152),(7,t181153)])
theorem t150150_ok : checkTreeNode 12 85 12 [5,1,0,9,0,2,8,0,11,4,3] [] [] t150150 = true := by
  dsimp only [t150150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181150_ok,t181151_ok,t181152_ok,t181153_ok]
  decide +kernel
def t150149 : CertTree := (.branch false t181146 [(2,t181147),(4,t181148),(8,t181149)])
theorem t150149_ok : checkTreeNode 12 85 12 [5,1,0,9,0,2,8,11,0,4,3] [] [] t150149 = true := by
  dsimp only [t150149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181146_ok,t181147_ok,t181148_ok,t181149_ok]
  decide +kernel
def t150148 : CertTree := (.dual 5 [(1,p 0x174c841c420c24418818c2),(1,p 0x264210)] [])
theorem t150148_ok : checkTreeNode 12 85 12 [5,1,0,9,11,2,8,0,0,4,3] [] [] t150148 = true := by
  decide +kernel
def t150147 : CertTree := (.dual 5 [(1,p 0xbaa420e21061e3148)] [])
theorem t150147_ok : checkTreeNode 12 85 12 [5,1,11,9,0,2,8,0,0,4,3] [] [] t150147 = true := by
  decide +kernel
def t150146 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t150146_ok : checkTreeNode 12 85 12 [5,1,0,9,0,2,8,0,0,4,3] [11] [] t150146 = true := by
  decide +kernel
def t150145 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t150145_ok : checkTreeNode 12 85 12 [5,1,0,0,8,2,0,9,11,4,3] [] [] t150145 = true := by
  decide +kernel
def t150144 : CertTree := (.dual 5 [(1,p 0xb92940d1c318818c2),(1,p 0x94a448e18c4)] [])
theorem t150144_ok : checkTreeNode 12 85 12 [5,1,0,0,8,2,11,9,0,4,3] [] [] t150144 = true := by
  decide +kernel
def t150143 : CertTree := (.branch false t181142 [(2,t181143),(6,t181144),(8,t181145)])
theorem t150143_ok : checkTreeNode 12 85 12 [5,1,0,11,8,2,0,9,0,4,3] [] [] t150143 = true := by
  dsimp only [t150143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181142_ok,t181143_ok,t181144_ok,t181145_ok]
  decide +kernel
def t150142 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t150142_ok : checkTreeNode 12 85 12 [5,1,11,0,8,2,0,9,0,4,3] [] [] t150142 = true := by
  decide +kernel
def t150141 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t150141_ok : checkTreeNode 12 85 12 [5,1,0,0,8,2,0,9,0,4,3] [11] [] t150141 = true := by
  decide +kernel
def t150140 : CertTree := (.dual 2 [(1,p 0x44f1ce60e18c4)] [])
theorem t150140_ok : checkTreeNode 12 85 12 [5,1,0,9,8,2,0,0,11,4,3] [] [] t150140 = true := by
  decide +kernel
def t150139 : CertTree := (.branch false t181138 [(2,t181139),(6,t181140),(8,t181141)])
theorem t150139_ok : checkTreeNode 12 85 12 [5,1,0,9,8,2,0,11,0,4,3] [] [] t150139 = true := by
  dsimp only [t150139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181138_ok,t181139_ok,t181140_ok,t181141_ok]
  decide +kernel
def t150138 : CertTree := (.dual 5 [(1,p 0x174c841c420c24418818c2),(1,p 0x264210)] [])
theorem t150138_ok : checkTreeNode 12 85 12 [5,1,0,9,8,2,11,0,0,4,3] [] [] t150138 = true := by
  decide +kernel
def t150137 : CertTree := (.conflictDup 0 3 3 5)
theorem t150137_ok : checkTreeNode 12 85 12 [5,1,11,9,8,2,0,0,0,4,3] [] [] t150137 = true := by
  decide +kernel
def t150136 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t150136_ok : checkTreeNode 12 85 12 [5,1,0,9,8,2,0,0,0,4,3] [11] [] t150136 = true := by
  decide +kernel
def t150135 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t150135_ok : checkTreeNode 12 85 12 [5,1,0,8,0,2,10,9,11,4,3] [] [] t150135 = true := by
  decide +kernel
def t150134 : CertTree := (.conflictDup 3 5 6 8)
theorem t150134_ok : checkTreeNode 12 85 12 [5,1,0,8,11,2,10,9,0,4,3] [] [] t150134 = true := by
  decide +kernel
def t150133 : CertTree := (.conflictDup 2 4 6 8)
theorem t150133_ok : checkTreeNode 12 85 12 [5,1,11,8,0,2,10,9,0,4,3] [] [] t150133 = true := by
  decide +kernel
def t150132 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150132_ok : checkTreeNode 12 85 12 [5,1,0,8,0,2,10,9,0,4,3] [11] [] t150132 = true := by
  decide +kernel
def t150131 : CertTree := (.conflictDup 3 5 8 11)
theorem t150131_ok : checkTreeNode 12 85 12 [5,1,0,8,10,2,0,9,11,4,3] [] [] t150131 = true := by
  decide +kernel
def t150130 : CertTree := (.conflictDup 3 6 6 8)
theorem t150130_ok : checkTreeNode 12 85 12 [5,1,0,8,10,2,11,9,0,4,3] [] [] t150130 = true := by
  decide +kernel
def t150129 : CertTree := (.conflictDup 1 3 4 6)
theorem t150129_ok : checkTreeNode 12 85 12 [5,1,11,8,10,2,0,9,0,4,3] [] [] t150129 = true := by
  decide +kernel
def t150128 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150128_ok : checkTreeNode 12 85 12 [5,1,0,8,10,2,0,9,0,4,3] [11] [] t150128 = true := by
  decide +kernel
def t150127 : CertTree := (.branch false t181134 [(2,t181135),(4,t181136),(7,t181137)])
theorem t150127_ok : checkTreeNode 12 85 12 [5,1,0,8,0,2,9,0,10,4,3] [] [] t150127 = true := by
  dsimp only [t150127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181134_ok,t181135_ok,t181136_ok,t181137_ok]
  decide +kernel
def t150126 : CertTree := (.branch false t181130 [(2,t181131),(4,t181132),(8,t181133)])
theorem t150126_ok : checkTreeNode 12 85 12 [5,1,0,8,0,2,9,10,0,4,3] [] [] t150126 = true := by
  dsimp only [t150126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181130_ok,t181131_ok,t181132_ok,t181133_ok]
  decide +kernel
def t150125 : CertTree := (.branch false t181126 [(2,t181127),(6,t181128),(8,t181129)])
theorem t150125_ok : checkTreeNode 12 85 12 [5,1,0,8,9,2,0,10,0,4,3] [] [] t150125 = true := by
  dsimp only [t150125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181126_ok,t181127_ok,t181128_ok,t181129_ok]
  decide +kernel
def t110724 : CertTree := (.conflictDup 6 8 8 11)
theorem t110724_ok : checkTreeNode 12 85 11 [5,1,0,0,0,2,9,8,10,4,3] [] [] t110724 = true := by
  decide +kernel
def t110723 : CertTree := (.dual 5 [(1,p 0xb92940d1c318818c2),(1,p 0x94a448e18c4),(1,p 0x2108)] [])
theorem t110723_ok : checkTreeNode 12 85 11 [5,1,0,0,10,2,9,8,0,4,3] [] [] t110723 = true := by
  decide +kernel
def t110722 : CertTree := (.advance 5 7 t150165)
theorem t110722_ok : checkTreeNode 12 85 11 [5,1,0,10,0,2,9,8,0,4,3] [] [] t110722 = true := by
  dsimp only [t110722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150165_ok]
  decide +kernel
def t110721 : CertTree := (.conflictDup 1 3 5 7)
theorem t110721_ok : checkTreeNode 12 85 11 [5,1,10,0,0,2,9,8,0,4,3] [] [] t110721 = true := by
  decide +kernel
def t110720 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t110720_ok : checkTreeNode 12 85 11 [5,1,0,0,0,2,9,8,0,4,3] [10] [] t110720 = true := by
  decide +kernel
def t110719 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24318818c2),(1,p 0x1218c6)] [])
theorem t110719_ok : checkTreeNode 12 85 11 [5,1,0,0,9,2,0,8,10,4,3] [] [] t110719 = true := by
  decide +kernel
def t110718 : CertTree := (.dual 5 [(1,p 0xb92940d1c318818c2),(1,p 0x94a448e18c4),(1,p 0x2108)] [])
theorem t110718_ok : checkTreeNode 12 85 11 [5,1,0,0,9,2,10,8,0,4,3] [] [] t110718 = true := by
  decide +kernel
def t110717 : CertTree := (.advance 4 6 t150164)
theorem t110717_ok : checkTreeNode 12 85 11 [5,1,0,10,9,2,0,8,0,4,3] [] [] t110717 = true := by
  dsimp only [t110717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150164_ok]
  decide +kernel
def t110716 : CertTree := (.conflictDup 1 3 4 6)
theorem t110716_ok : checkTreeNode 12 85 11 [5,1,10,0,9,2,0,8,0,4,3] [] [] t110716 = true := by
  decide +kernel
def t110715 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110715_ok : checkTreeNode 12 85 11 [5,1,0,0,9,2,0,8,0,4,3] [10] [] t110715 = true := by
  decide +kernel
def t110714 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t110714_ok : checkTreeNode 12 85 11 [5,1,0,9,0,2,0,8,10,4,3] [] [] t110714 = true := by
  decide +kernel
def t110713 : CertTree := (.branch false t150160 [(2,t150161),(4,t150162),(8,t150163)])
theorem t110713_ok : checkTreeNode 12 85 11 [5,1,0,9,0,2,10,8,0,4,3] [] [] t110713 = true := by
  dsimp only [t110713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150160_ok,t150161_ok,t150162_ok,t150163_ok]
  decide +kernel
def t110712 : CertTree := (.branch false t150156 [(2,t150157),(6,t150158),(8,t150159)])
theorem t110712_ok : checkTreeNode 12 85 11 [5,1,0,9,10,2,0,8,0,4,3] [] [] t110712 = true := by
  dsimp only [t110712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150156_ok,t150157_ok,t150158_ok,t150159_ok]
  decide +kernel
def t110711 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t110711_ok : checkTreeNode 12 85 11 [5,1,10,9,0,2,0,8,0,4,3] [] [] t110711 = true := by
  decide +kernel
def t110710 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t110710_ok : checkTreeNode 12 85 11 [5,1,0,9,0,2,0,8,0,4,3] [10] [] t110710 = true := by
  decide +kernel
def t110709 : CertTree := (.branch false t150151 [(2,t150152),(3,t150153),(4,t150154),(8,t150155)])
theorem t110709_ok : checkTreeNode 12 85 11 [5,1,0,0,0,2,8,9,0,4,3] [] [] t110709 = true := by
  dsimp only [t110709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150151_ok,t150152_ok,t150153_ok,t150154_ok,t150155_ok]
  decide +kernel
def t110708 : CertTree := (.branch false t150146 [(2,t150147),(4,t150148),(7,t150149),(8,t150150)])
theorem t110708_ok : checkTreeNode 12 85 11 [5,1,0,9,0,2,8,0,0,4,3] [] [] t110708 = true := by
  dsimp only [t110708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150146_ok,t150147_ok,t150148_ok,t150149_ok,t150150_ok]
  decide +kernel
def t110707 : CertTree := (.branch false t150141 [(2,t150142),(3,t150143),(6,t150144),(8,t150145)])
theorem t110707_ok : checkTreeNode 12 85 11 [5,1,0,0,8,2,0,9,0,4,3] [] [] t110707 = true := by
  dsimp only [t110707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150141_ok,t150142_ok,t150143_ok,t150144_ok,t150145_ok]
  decide +kernel
def t110706 : CertTree := (.branch false t150136 [(2,t150137),(6,t150138),(7,t150139),(8,t150140)])
theorem t110706_ok : checkTreeNode 12 85 11 [5,1,0,9,8,2,0,0,0,4,3] [] [] t110706 = true := by
  dsimp only [t110706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150136_ok,t150137_ok,t150138_ok,t150139_ok,t150140_ok]
  decide +kernel
def t110705 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t110705_ok : checkTreeNode 12 85 11 [5,1,0,8,0,2,0,9,10,4,3] [] [] t110705 = true := by
  decide +kernel
def t110704 : CertTree := (.branch false t150132 [(2,t150133),(4,t150134),(8,t150135)])
theorem t110704_ok : checkTreeNode 12 85 11 [5,1,0,8,0,2,10,9,0,4,3] [] [] t110704 = true := by
  dsimp only [t110704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150132_ok,t150133_ok,t150134_ok,t150135_ok]
  decide +kernel
def t110703 : CertTree := (.branch false t150128 [(2,t150129),(6,t150130),(8,t150131)])
theorem t110703_ok : checkTreeNode 12 85 11 [5,1,0,8,10,2,0,9,0,4,3] [] [] t110703 = true := by
  dsimp only [t110703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150128_ok,t150129_ok,t150130_ok,t150131_ok]
  decide +kernel
def t110702 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t110702_ok : checkTreeNode 12 85 11 [5,1,10,8,0,2,0,9,0,4,3] [] [] t110702 = true := by
  decide +kernel
def t110701 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t110701_ok : checkTreeNode 12 85 11 [5,1,0,8,0,2,0,9,0,4,3] [10] [] t110701 = true := by
  decide +kernel
def t110700 : CertTree := (.advance 5 7 t150127)
theorem t110700_ok : checkTreeNode 12 85 11 [5,1,0,8,0,2,9,0,10,4,3] [] [] t110700 = true := by
  dsimp only [t110700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150127_ok]
  decide +kernel
def t110699 : CertTree := (.advance 5 7 t150126)
theorem t110699_ok : checkTreeNode 12 85 11 [5,1,0,8,0,2,9,10,0,4,3] [] [] t110699 = true := by
  dsimp only [t110699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150126_ok]
  decide +kernel
def t110698 : CertTree := (.dual 5 [(1,p 0x174c841c420c24418818c2),(1,p 0x264210)] [])
theorem t110698_ok : checkTreeNode 12 85 11 [5,1,0,8,10,2,9,0,0,4,3] [] [] t110698 = true := by
  decide +kernel
def t110697 : CertTree := (.conflictDup 1 3 5 7)
theorem t110697_ok : checkTreeNode 12 85 11 [5,1,10,8,0,2,9,0,0,4,3] [] [] t110697 = true := by
  decide +kernel
def t110696 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110696_ok : checkTreeNode 12 85 11 [5,1,0,8,0,2,9,0,0,4,3] [10] [] t110696 = true := by
  decide +kernel
def t110695 : CertTree := (.conflictDup 3 5 8 11)
theorem t110695_ok : checkTreeNode 12 85 11 [5,1,0,8,9,2,0,0,10,4,3] [] [] t110695 = true := by
  decide +kernel
def t110694 : CertTree := (.advance 4 6 t150125)
theorem t110694_ok : checkTreeNode 12 85 11 [5,1,0,8,9,2,0,10,0,4,3] [] [] t110694 = true := by
  dsimp only [t110694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150125_ok]
  decide +kernel
def t110693 : CertTree := (.dual 5 [(1,p 0x174c841c420c24418818c2),(1,p 0x264210)] [])
theorem t110693_ok : checkTreeNode 12 85 11 [5,1,0,8,9,2,10,0,0,4,3] [] [] t110693 = true := by
  decide +kernel
def t110692 : CertTree := (.conflictDup 1 3 4 6)
theorem t110692_ok : checkTreeNode 12 85 11 [5,1,10,8,9,2,0,0,0,4,3] [] [] t110692 = true := by
  decide +kernel
def t110691 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t110691_ok : checkTreeNode 12 85 11 [5,1,0,8,9,2,0,0,0,4,3] [10] [] t110691 = true := by
  decide +kernel
def t72663 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t72663_ok : checkTreeNode 12 85 10 [5,1,0,0,0,2,0,8,9,4,3] [] [] t72663 = true := by
  decide +kernel
def t72662 : CertTree := (.branch false t110720 [(2,t110721),(3,t110722),(4,t110723),(8,t110724)])
theorem t72662_ok : checkTreeNode 12 85 10 [5,1,0,0,0,2,9,8,0,4,3] [] [] t72662 = true := by
  dsimp only [t72662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110720_ok,t110721_ok,t110722_ok,t110723_ok,t110724_ok]
  decide +kernel
def t72661 : CertTree := (.branch false t110715 [(2,t110716),(3,t110717),(6,t110718),(8,t110719)])
theorem t72661_ok : checkTreeNode 12 85 10 [5,1,0,0,9,2,0,8,0,4,3] [] [] t72661 = true := by
  dsimp only [t72661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110715_ok,t110716_ok,t110717_ok,t110718_ok,t110719_ok]
  decide +kernel
def t72660 : CertTree := (.branch false t110710 [(2,t110711),(4,t110712),(6,t110713),(8,t110714)])
theorem t72660_ok : checkTreeNode 12 85 10 [5,1,0,9,0,2,0,8,0,4,3] [] [] t72660 = true := by
  dsimp only [t72660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110710_ok,t110711_ok,t110712_ok,t110713_ok,t110714_ok]
  decide +kernel
def t72659 : CertTree := (.dual 10002 [(1429,p 0xb96941120e61e68841842082102),(1428,p 0x12948f1ce61a2108)] [])
theorem t72659_ok : checkTreeNode 12 85 10 [5,1,9,0,0,2,0,8,0,4,3] [] [] t72659 = true := by
  decide +kernel
def t72658 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t72658_ok : checkTreeNode 12 85 10 [5,1,0,0,0,2,0,8,0,4,3] [9] [] t72658 = true := by
  decide +kernel
def t72657 : CertTree := (.dual 2 [(1,p 0x21081a48e18c4),(1,p 0x2108)] [])
theorem t72657_ok : checkTreeNode 12 85 10 [5,1,0,0,0,2,8,0,9,4,3] [] [] t72657 = true := by
  decide +kernel
def t72656 : CertTree := (.advance 5 7 t110709)
theorem t72656_ok : checkTreeNode 12 85 10 [5,1,0,0,0,2,8,9,0,4,3] [] [] t72656 = true := by
  dsimp only [t72656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110709_ok]
  decide +kernel
def t72655 : CertTree := (.dual 10000 [(3333,p 0x2e890838d1c318818c2),(3334,p 0x4210)] [])
theorem t72655_ok : checkTreeNode 12 85 10 [5,1,0,0,9,2,8,0,0,4,3] [] [] t72655 = true := by
  decide +kernel
def t72654 : CertTree := (.advance 5 7 t110708)
theorem t72654_ok : checkTreeNode 12 85 10 [5,1,0,9,0,2,8,0,0,4,3] [] [] t72654 = true := by
  dsimp only [t72654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110708_ok]
  decide +kernel
def t72653 : CertTree := (.conflictDup 1 3 5 7)
theorem t72653_ok : checkTreeNode 12 85 10 [5,1,9,0,0,2,8,0,0,4,3] [] [] t72653 = true := by
  decide +kernel
def t72652 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t72652_ok : checkTreeNode 12 85 10 [5,1,0,0,0,2,8,0,0,4,3] [9] [] t72652 = true := by
  decide +kernel
def t72651 : CertTree := (.dual 10000 [(1667,p 0x4d11ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2),(1667,p 0x4210)] [])
theorem t72651_ok : checkTreeNode 12 85 10 [5,1,0,0,8,2,0,0,9,4,3] [] [] t72651 = true := by
  decide +kernel
def t72650 : CertTree := (.advance 4 6 t110707)
theorem t72650_ok : checkTreeNode 12 85 10 [5,1,0,0,8,2,0,9,0,4,3] [] [] t72650 = true := by
  dsimp only [t72650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110707_ok]
  decide +kernel
def t72649 : CertTree := (.dual 10000 [(3333,p 0x2e890838d1c318818c2),(3334,p 0x4210)] [])
theorem t72649_ok : checkTreeNode 12 85 10 [5,1,0,0,8,2,9,0,0,4,3] [] [] t72649 = true := by
  decide +kernel
def t72648 : CertTree := (.advance 4 6 t110706)
theorem t72648_ok : checkTreeNode 12 85 10 [5,1,0,9,8,2,0,0,0,4,3] [] [] t72648 = true := by
  dsimp only [t72648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110706_ok]
  decide +kernel
def t72647 : CertTree := (.conflictDup 1 3 4 6)
theorem t72647_ok : checkTreeNode 12 85 10 [5,1,9,0,8,2,0,0,0,4,3] [] [] t72647 = true := by
  decide +kernel
def t72646 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t72646_ok : checkTreeNode 12 85 10 [5,1,0,0,8,2,0,0,0,4,3] [9] [] t72646 = true := by
  decide +kernel
def t72645 : CertTree := (.dual 10002 [(1429,p 0x5d120e61e314824418818c2),(1428,p 0x89e39cc18a50e18c4)] [])
theorem t72645_ok : checkTreeNode 12 85 10 [5,1,0,8,0,2,0,0,9,4,3] [] [] t72645 = true := by
  decide +kernel
def t72644 : CertTree := (.branch false t110701 [(2,t110702),(4,t110703),(6,t110704),(8,t110705)])
theorem t72644_ok : checkTreeNode 12 85 10 [5,1,0,8,0,2,0,9,0,4,3] [] [] t72644 = true := by
  dsimp only [t72644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110701_ok,t110702_ok,t110703_ok,t110704_ok,t110705_ok]
  decide +kernel
def t72643 : CertTree := (.branch false t110696 [(2,t110697),(4,t110698),(7,t110699),(8,t110700)])
theorem t72643_ok : checkTreeNode 12 85 10 [5,1,0,8,0,2,9,0,0,4,3] [] [] t72643 = true := by
  dsimp only [t72643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110696_ok,t110697_ok,t110698_ok,t110699_ok,t110700_ok]
  decide +kernel
def t72642 : CertTree := (.branch false t110691 [(2,t110692),(6,t110693),(7,t110694),(8,t110695)])
theorem t72642_ok : checkTreeNode 12 85 10 [5,1,0,8,9,2,0,0,0,4,3] [] [] t72642 = true := by
  dsimp only [t72642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110691_ok,t110692_ok,t110693_ok,t110694_ok,t110695_ok]
  decide +kernel
def t72641 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t72641_ok : checkTreeNode 12 85 10 [5,1,9,8,0,2,0,0,0,4,3] [] [] t72641 = true := by
  decide +kernel
def t72640 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t72640_ok : checkTreeNode 12 85 10 [5,1,0,8,0,2,0,0,0,4,3] [9] [] t72640 = true := by
  decide +kernel
def t39225 : CertTree := (.dual 10002 [(1429,p 0xba241cc3cd24418820c2),(714,p 0x44f1ce61a48e18c4),(714,p 0x44f1ce61a2108)] [])
theorem t39225_ok : checkTreeNode 12 85 9 [5,1,0,0,0,2,0,0,8,4,3] [] [] t39225 = true := by
  decide +kernel
def t39224 : CertTree := (.branch false t72658 [(2,t72659),(3,t72660),(4,t72661),(6,t72662),(8,t72663)])
theorem t39224_ok : checkTreeNode 12 85 9 [5,1,0,0,0,2,0,8,0,4,3] [] [] t39224 = true := by
  dsimp only [t39224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72658_ok,t72659_ok,t72660_ok,t72661_ok,t72662_ok,t72663_ok]
  decide +kernel
def t39223 : CertTree := (.branch false t72652 [(2,t72653),(3,t72654),(4,t72655),(7,t72656),(8,t72657)])
theorem t39223_ok : checkTreeNode 12 85 9 [5,1,0,0,0,2,8,0,0,4,3] [] [] t39223 = true := by
  dsimp only [t39223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72652_ok,t72653_ok,t72654_ok,t72655_ok,t72656_ok,t72657_ok]
  decide +kernel
def t39222 : CertTree := (.branch false t72646 [(2,t72647),(3,t72648),(6,t72649),(7,t72650),(8,t72651)])
theorem t39222_ok : checkTreeNode 12 85 9 [5,1,0,0,8,2,0,0,0,4,3] [] [] t39222 = true := by
  dsimp only [t39222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72646_ok,t72647_ok,t72648_ok,t72649_ok,t72650_ok,t72651_ok]
  decide +kernel
def t39221 : CertTree := (.branch false t72640 [(2,t72641),(4,t72642),(6,t72643),(7,t72644),(8,t72645)])
theorem t39221_ok : checkTreeNode 12 85 9 [5,1,0,8,0,2,0,0,0,4,3] [] [] t39221 = true := by
  dsimp only [t39221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72640_ok,t72641_ok,t72642_ok,t72643_ok,t72644_ok,t72645_ok]
  decide +kernel
def t39220 : CertTree := (.dual 10002 [(1429,p 0x175d120e61e68841842082102),(1428,p 0x1344f1ce61a2108)] [])
theorem t39220_ok : checkTreeNode 12 85 9 [5,1,8,0,0,2,0,0,0,4,3] [] [] t39220 = true := by
  decide +kernel
def t39219 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t39219_ok : checkTreeNode 12 85 9 [5,1,0,0,0,2,0,0,0,4,3] [8] [] t39219 = true := by
  decide +kernel
def t19465 : CertTree := (.branch false t39219 [(2,t39220),(3,t39221),(4,t39222),(6,t39223),(7,t39224),(8,t39225)])
theorem t19465_ok : checkTreeNode 12 85 8 [5,1,0,0,0,2,0,0,0,4,3] [] [] t19465 = true := by
  dsimp only [t19465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39219_ok,t39220_ok,t39221_ok,t39222_ok,t39223_ok,t39224_ok,t39225_ok]
  decide +kernel
def t8942 : CertTree := (.advance 9 11 t19465)
theorem t8942_ok : checkTreeNode 12 85 7 [5,1,0,0,0,2,0,0,0,4,3] [] [] t8942 = true := by
  dsimp only [t8942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19465_ok]
  decide +kernel
def t3361 : CertTree := (.dual 5 [(1,p 0x1544839879a4883107),(2,p 0x3)] [])
theorem t3361_ok : checkTreeNode 12 85 6 [0,1,0,0,0,2,0,0,5,4,3] [] [] t3361 = true := by
  decide +kernel
def t3360 : CertTree := (.dual 5 [(1,p 0x2e525044839879a4883107),(2,p 0x3)] [])
theorem t3360_ok : checkTreeNode 12 85 6 [0,1,0,0,0,2,0,5,0,4,3] [] [] t3360 = true := by
  decide +kernel
def t3359 : CertTree := (.conflictDup 5 7 9 11)
theorem t3359_ok : checkTreeNode 12 85 6 [0,1,0,0,0,2,5,0,0,4,3] [] [] t3359 = true := by
  decide +kernel
def t3358 : CertTree := (.conflictDup 4 6 9 11)
theorem t3358_ok : checkTreeNode 12 85 6 [0,1,0,0,5,2,0,0,0,4,3] [] [] t3358 = true := by
  decide +kernel
def t3357 : CertTree := (.dual 5 [(1,p 0x2eaa241cc3c62904883107),(2,p 0x3)] [])
theorem t3357_ok : checkTreeNode 12 85 6 [0,1,0,5,0,2,0,0,0,4,3] [] [] t3357 = true := by
  decide +kernel
def t3356 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f18830a410b),(1,p 0x2eba641cc3cd1483084109),(2,p 0x2eba241cc3cd1083084109),(3,p 0x5d144739868a4207),(1,p 0x44739c5884205),(15,p 0x3)] [])
theorem t3356_ok : checkTreeNode 12 85 6 [0,1,5,0,0,2,0,0,0,4,3] [] [] t3356 = true := by
  decide +kernel
def t3355 : CertTree := (.advance 0 2 t8942)
theorem t3355_ok : checkTreeNode 12 85 6 [5,1,0,0,0,2,0,0,0,4,3] [] [] t3355 = true := by
  dsimp only [t3355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8942_ok]
  decide +kernel
def t3354 : CertTree := (.dual 48 [(2,p 0x5d75c939889e68a310b),(1,p 0x5d74c839879a5883109),(2,p 0x5d744839879a4883109),(3,p 0x5d14473986963863107),(1,p 0x44739c5884205),(15,p 0x3)] [])
theorem t3354_ok : checkTreeNode 12 85 6 [0,1,0,0,0,2,0,0,0,4,3] [5] [] t3354 = true := by
  decide +kernel
def t994 : CertTree := (.dual 10000 [(113,p 0xb96a4972d072689e58a310b),(338,p 0xb96a4972d072679e58a310b),(112,p 0xb96a4972d072679e58a3109),(85,p 0xb96a49325072279e4883107),(789,p 0xb96a49325071e7964883107),(225,p 0xb96a49321071e7963863107),(366,p 0x1729491e5884205)] [])
theorem t994_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,2,0,4,0,3] [] [] t994 = true := by
  decide +kernel
def t993 : CertTree := (.dual 9999 [(109,p 0xbae5a502d272a89e68a310b),(656,p 0xbae5a502d272689e68a310b),(109,p 0xbae5a502d272689a5883109),(55,p 0xbae5a5025272279a5883109),(109,p 0xbae5a502527227924883109),(164,p 0x5a944452943863107),(4590,p 0x3)] [])
theorem t993_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,2,4,0,0,3] [] [] t993 = true := by
  decide +kernel
def t992 : CertTree := (.dual 10000 [(444,p 0xbaeb94838941879e4883109),(1334,p 0xbae990838841879a4883107),(222,p 0xbae89083884187923863107),(333,p 0x16a505)] [])
theorem t992_ok : checkTreeNode 12 85 5 [0,1,0,0,0,4,2,0,0,0,3] [] [] t992 = true := by
  decide +kernel
def t991 : CertTree := (.dual 10000 [(833,p 0xbaeb96839120c51e58a310b),(834,p 0xbae890838f1cc5163863107)] [])
theorem t991_ok : checkTreeNode 12 85 5 [0,1,0,0,4,0,2,0,0,0,3] [] [] t991 = true := by
  decide +kernel
def t990 : CertTree := (.dual 10003 [(476,p 0xbaeb9683913c72905883109),(953,p 0xbaea9283913c72905883109),(1428,p 0x14a503)] [])
theorem t990_ok : checkTreeNode 12 85 5 [0,1,0,4,0,0,2,0,0,0,3] [] [] t990 = true := by
  decide +kernel
def t989 : CertTree := (.dual 10001 [(357,p 0xbaeb9283913cd14830a4109),(357,p 0xbaeb9283913cd1483084109),(357,p 0xbae99283913cb1483084109),(358,p 0xbae99283913c91083084109),(1071,p 0x5d321081a6884207),(357,p 0x5d321080a5287)] [])
theorem t989_ok : checkTreeNode 12 85 5 [0,1,4,0,0,0,2,0,0,0,3] [] [] t989 = true := by
  decide +kernel
def t987 : CertTree := (.dual 48 [(2,p 0x175d72d072689e68a310b),(1,p 0x175d725072279a5883109),(2,p 0x175d721072279a4883109),(3,p 0x175d121071e6963863107),(1,p 0x5a9421081a5884205),(15,p 0x3)] [])
theorem t987_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,2,0,0,0,3] [4] [] t987 = true := by
  decide +kernel
def t976 : CertTree := (.branch false t3354 [(0,t3355),(2,t3356),(3,t3357),(4,t3358),(6,t3359),(7,t3360),(8,t3361)])
theorem t976_ok : checkTreeNode 12 85 5 [0,1,0,0,0,2,0,0,0,4,3] [] [] t976 = true := by
  dsimp only [t976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3354_ok,t3355_ok,t3356_ok,t3357_ok,t3358_ok,t3359_ok,t3360_ok,t3361_ok]
  decide +kernel
end Pure12L85
