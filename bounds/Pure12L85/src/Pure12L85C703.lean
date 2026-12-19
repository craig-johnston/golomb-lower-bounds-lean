import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t183957 : CertTree := (.conflictDup 3 5 8 10)
theorem t183957_ok : checkTreeNode 12 85 13 [4,1,0,3,12,6,10,11,8,7,2] [] [] t183957 = true := by
  decide +kernel
def t183956 : CertTree := (.conflictDup 0 3 8 11)
theorem t183956_ok : checkTreeNode 12 85 13 [4,1,12,3,0,6,10,11,8,7,2] [] [] t183956 = true := by
  decide +kernel
def t183955 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183955_ok : checkTreeNode 12 85 13 [4,1,0,3,0,6,10,11,8,7,2] [12] [] t183955 = true := by
  decide +kernel
def t183954 : CertTree := (.conflictDup 4 7 7 10)
theorem t183954_ok : checkTreeNode 12 85 13 [4,1,0,3,11,6,10,8,12,7,2] [] [] t183954 = true := by
  decide +kernel
def t183953 : CertTree := (.conflictDup 1 4 5 7)
theorem t183953_ok : checkTreeNode 12 85 13 [4,1,12,3,11,6,10,8,0,7,2] [] [] t183953 = true := by
  decide +kernel
def t183952 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183952_ok : checkTreeNode 12 85 13 [4,1,0,3,11,6,10,8,0,7,2] [12] [] t183952 = true := by
  decide +kernel
def t183951 : CertTree := (.conflictDup 6 8 8 11)
theorem t183951_ok : checkTreeNode 12 85 13 [4,1,0,3,10,6,8,12,11,7,2] [] [] t183951 = true := by
  decide +kernel
def t183950 : CertTree := (.conflictDup 0 4 8 11)
theorem t183950_ok : checkTreeNode 12 85 13 [4,1,12,3,10,6,8,0,11,7,2] [] [] t183950 = true := by
  decide +kernel
def t183949 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183949_ok : checkTreeNode 12 85 13 [4,1,0,3,10,6,8,0,11,7,2] [12] [] t183949 = true := by
  decide +kernel
def t183948 : CertTree := (.conflictDup 3 6 8 11)
theorem t183948_ok : checkTreeNode 12 85 13 [4,1,0,3,12,6,9,7,11,8,2] [] [] t183948 = true := by
  decide +kernel
def t183947 : CertTree := (.conflictDup 1 4 6 8)
theorem t183947_ok : checkTreeNode 12 85 13 [4,1,12,3,0,6,9,7,11,8,2] [] [] t183947 = true := by
  decide +kernel
def t183946 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183946_ok : checkTreeNode 12 85 13 [4,1,0,3,0,6,9,7,11,8,2] [12] [] t183946 = true := by
  decide +kernel
def t183945 : CertTree := (.conflictDup 3 7 7 10)
theorem t183945_ok : checkTreeNode 12 85 13 [4,1,0,3,12,6,7,11,9,8,2] [] [] t183945 = true := by
  decide +kernel
def t183944 : CertTree := (.conflictDup 0 3 8 10)
theorem t183944_ok : checkTreeNode 12 85 13 [4,1,12,3,0,6,7,11,9,8,2] [] [] t183944 = true := by
  decide +kernel
def t183943 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183943_ok : checkTreeNode 12 85 13 [4,1,0,3,0,6,7,11,9,8,2] [12] [] t183943 = true := by
  decide +kernel
def t183942 : CertTree := (.conflictDup 3 6 8 11)
theorem t183942_ok : checkTreeNode 12 85 13 [4,1,0,3,12,6,7,9,11,8,2] [] [] t183942 = true := by
  decide +kernel
def t183941 : CertTree := (.conflictDup 0 4 7 9)
theorem t183941_ok : checkTreeNode 12 85 13 [4,1,12,3,0,6,7,9,11,8,2] [] [] t183941 = true := by
  decide +kernel
def t183940 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183940_ok : checkTreeNode 12 85 13 [4,1,0,3,0,6,7,9,11,8,2] [12] [] t183940 = true := by
  decide +kernel
def t154225 : CertTree := (.conflictDup 5 7 8 11)
theorem t154225_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,11,10,8,7,2] [] [] t154225 = true := by
  decide +kernel
def t154224 : CertTree := (.conflictDup 4 6 8 11)
theorem t154224_ok : checkTreeNode 12 85 12 [4,1,0,3,11,6,0,10,8,7,2] [] [] t154224 = true := by
  decide +kernel
def t154223 : CertTree := (.conflictDup 1 4 8 10)
theorem t154223_ok : checkTreeNode 12 85 12 [4,1,11,3,0,6,0,10,8,7,2] [] [] t154223 = true := by
  decide +kernel
def t154222 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154222_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,0,10,8,7,2] [11] [] t154222 = true := by
  decide +kernel
def t154221 : CertTree := (.branch false t183955 [(2,t183956),(4,t183957)])
theorem t154221_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,10,11,8,7,2] [] [] t154221 = true := by
  dsimp only [t154221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183955_ok,t183956_ok,t183957_ok]
  decide +kernel
def t154220 : CertTree := (.conflictDup 4 6 8 11)
theorem t154220_ok : checkTreeNode 12 85 12 [4,1,0,3,11,6,10,0,8,7,2] [] [] t154220 = true := by
  decide +kernel
def t154219 : CertTree := (.conflictDup 1 4 8 10)
theorem t154219_ok : checkTreeNode 12 85 12 [4,1,11,3,0,6,10,0,8,7,2] [] [] t154219 = true := by
  decide +kernel
def t154218 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154218_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,10,0,8,7,2] [11] [] t154218 = true := by
  decide +kernel
def t154217 : CertTree := (.conflictDup 3 6 7 9)
theorem t154217_ok : checkTreeNode 12 85 12 [4,1,0,3,10,6,0,11,8,7,2] [] [] t154217 = true := by
  decide +kernel
def t154216 : CertTree := (.conflictDup 5 7 8 11)
theorem t154216_ok : checkTreeNode 12 85 12 [4,1,0,3,10,6,11,0,8,7,2] [] [] t154216 = true := by
  decide +kernel
def t154215 : CertTree := (.conflictDup 1 4 8 10)
theorem t154215_ok : checkTreeNode 12 85 12 [4,1,11,3,10,6,0,0,8,7,2] [] [] t154215 = true := by
  decide +kernel
def t154214 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t154214_ok : checkTreeNode 12 85 12 [4,1,0,3,10,6,0,0,8,7,2] [11] [] t154214 = true := by
  decide +kernel
def t154213 : CertTree := (.conflictDup 6 8 8 11)
theorem t154213_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,11,8,10,7,2] [] [] t154213 = true := by
  decide +kernel
def t154212 : CertTree := (.conflictDup 4 6 8 10)
theorem t154212_ok : checkTreeNode 12 85 12 [4,1,0,3,11,6,0,8,10,7,2] [] [] t154212 = true := by
  decide +kernel
def t154211 : CertTree := (.conflictDup 0 4 8 11)
theorem t154211_ok : checkTreeNode 12 85 12 [4,1,11,3,0,6,0,8,10,7,2] [] [] t154211 = true := by
  decide +kernel
def t154210 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154210_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,0,8,10,7,2] [11] [] t154210 = true := by
  decide +kernel
def t154209 : CertTree := (.conflictDup 6 8 8 10)
theorem t154209_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,10,8,11,7,2] [] [] t154209 = true := by
  decide +kernel
def t154208 : CertTree := (.branch false t183952 [(2,t183953),(8,t183954)])
theorem t154208_ok : checkTreeNode 12 85 12 [4,1,0,3,11,6,10,8,0,7,2] [] [] t154208 = true := by
  dsimp only [t154208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183952_ok,t183953_ok,t183954_ok]
  decide +kernel
def t154207 : CertTree := (.conflictDup 0 3 5 7)
theorem t154207_ok : checkTreeNode 12 85 12 [4,1,11,3,0,6,10,8,0,7,2] [] [] t154207 = true := by
  decide +kernel
def t154206 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154206_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,10,8,0,7,2] [11] [] t154206 = true := by
  decide +kernel
def t154205 : CertTree := (.conflictDup 3 6 7 9)
theorem t154205_ok : checkTreeNode 12 85 12 [4,1,0,3,10,6,0,8,11,7,2] [] [] t154205 = true := by
  decide +kernel
def t154204 : CertTree := (.conflictDup 3 6 6 8)
theorem t154204_ok : checkTreeNode 12 85 12 [4,1,0,3,10,6,11,8,0,7,2] [] [] t154204 = true := by
  decide +kernel
def t154203 : CertTree := (.conflictDup 0 3 4 6)
theorem t154203_ok : checkTreeNode 12 85 12 [4,1,11,3,10,6,0,8,0,7,2] [] [] t154203 = true := by
  decide +kernel
def t154202 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154202_ok : checkTreeNode 12 85 12 [4,1,0,3,10,6,0,8,0,7,2] [11] [] t154202 = true := by
  decide +kernel
def t154201 : CertTree := (.conflictDup 6 8 8 11)
theorem t154201_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,8,11,10,7,2] [] [] t154201 = true := by
  decide +kernel
def t154200 : CertTree := (.conflictDup 4 6 8 10)
theorem t154200_ok : checkTreeNode 12 85 12 [4,1,0,3,11,6,8,0,10,7,2] [] [] t154200 = true := by
  decide +kernel
def t154199 : CertTree := (.conflictDup 0 4 8 11)
theorem t154199_ok : checkTreeNode 12 85 12 [4,1,11,3,0,6,8,0,10,7,2] [] [] t154199 = true := by
  decide +kernel
def t154198 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154198_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,8,0,10,7,2] [11] [] t154198 = true := by
  decide +kernel
def t154197 : CertTree := (.conflictDup 6 8 8 10)
theorem t154197_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,8,10,11,7,2] [] [] t154197 = true := by
  decide +kernel
def t154196 : CertTree := (.conflictDup 3 5 5 7)
theorem t154196_ok : checkTreeNode 12 85 12 [4,1,0,3,11,6,8,10,0,7,2] [] [] t154196 = true := by
  decide +kernel
def t154195 : CertTree := (.conflictDup 2 4 5 7)
theorem t154195_ok : checkTreeNode 12 85 12 [4,1,11,3,0,6,8,10,0,7,2] [] [] t154195 = true := by
  decide +kernel
def t154194 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154194_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,8,10,0,7,2] [11] [] t154194 = true := by
  decide +kernel
def t154193 : CertTree := (.branch false t183949 [(2,t183950),(7,t183951)])
theorem t154193_ok : checkTreeNode 12 85 12 [4,1,0,3,10,6,8,0,11,7,2] [] [] t154193 = true := by
  dsimp only [t154193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183949_ok,t183950_ok,t183951_ok]
  decide +kernel
def t154192 : CertTree := (.conflictDup 3 6 6 8)
theorem t154192_ok : checkTreeNode 12 85 12 [4,1,0,3,10,6,8,11,0,7,2] [] [] t154192 = true := by
  decide +kernel
def t154191 : CertTree := (.conflictDup 2 4 5 7)
theorem t154191_ok : checkTreeNode 12 85 12 [4,1,11,3,10,6,8,0,0,7,2] [] [] t154191 = true := by
  decide +kernel
def t154190 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t154190_ok : checkTreeNode 12 85 12 [4,1,0,3,10,6,8,0,0,7,2] [11] [] t154190 = true := by
  decide +kernel
def t154189 : CertTree := (.conflictDup 5 7 8 11)
theorem t154189_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,11,9,7,8,2] [] [] t154189 = true := by
  decide +kernel
def t154188 : CertTree := (.conflictDup 4 6 8 11)
theorem t154188_ok : checkTreeNode 12 85 12 [4,1,0,3,11,6,0,9,7,8,2] [] [] t154188 = true := by
  decide +kernel
def t154187 : CertTree := (.conflictDup 1 4 8 10)
theorem t154187_ok : checkTreeNode 12 85 12 [4,1,11,3,0,6,0,9,7,8,2] [] [] t154187 = true := by
  decide +kernel
def t154186 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154186_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,0,9,7,8,2] [11] [] t154186 = true := by
  decide +kernel
def t154185 : CertTree := (.conflictDup 5 7 8 10)
theorem t154185_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,11,7,9,8,2] [] [] t154185 = true := by
  decide +kernel
def t154184 : CertTree := (.conflictDup 4 6 8 10)
theorem t154184_ok : checkTreeNode 12 85 12 [4,1,0,3,11,6,0,7,9,8,2] [] [] t154184 = true := by
  decide +kernel
def t154183 : CertTree := (.conflictDup 0 4 8 11)
theorem t154183_ok : checkTreeNode 12 85 12 [4,1,11,3,0,6,0,7,9,8,2] [] [] t154183 = true := by
  decide +kernel
def t154182 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154182_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,0,7,9,8,2] [11] [] t154182 = true := by
  decide +kernel
def t154181 : CertTree := (.branch false t183946 [(2,t183947),(4,t183948)])
theorem t154181_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,9,7,11,8,2] [] [] t154181 = true := by
  dsimp only [t154181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183946_ok,t183947_ok,t183948_ok]
  decide +kernel
def t154180 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t154180_ok : checkTreeNode 12 85 12 [4,1,0,3,11,6,9,7,0,8,2] [] [] t154180 = true := by
  decide +kernel
def t154179 : CertTree := (.conflictDup 0 3 6 8)
theorem t154179_ok : checkTreeNode 12 85 12 [4,1,11,3,0,6,9,7,0,8,2] [] [] t154179 = true := by
  decide +kernel
def t154178 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154178_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,9,7,0,8,2] [11] [] t154178 = true := by
  decide +kernel
def t154177 : CertTree := (.branch false t183943 [(2,t183944),(4,t183945)])
theorem t154177_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,7,11,9,8,2] [] [] t154177 = true := by
  dsimp only [t154177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183943_ok,t183944_ok,t183945_ok]
  decide +kernel
def t154176 : CertTree := (.conflictDup 4 6 8 10)
theorem t154176_ok : checkTreeNode 12 85 12 [4,1,0,3,11,6,7,0,9,8,2] [] [] t154176 = true := by
  decide +kernel
def t154175 : CertTree := (.conflictDup 0 4 8 11)
theorem t154175_ok : checkTreeNode 12 85 12 [4,1,11,3,0,6,7,0,9,8,2] [] [] t154175 = true := by
  decide +kernel
def t154174 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154174_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,7,0,9,8,2] [11] [] t154174 = true := by
  decide +kernel
def t154173 : CertTree := (.branch false t183940 [(2,t183941),(4,t183942)])
theorem t154173_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,7,9,11,8,2] [] [] t154173 = true := by
  dsimp only [t154173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183940_ok,t183941_ok,t183942_ok]
  decide +kernel
def t154172 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t154172_ok : checkTreeNode 12 85 12 [4,1,0,3,11,6,7,9,0,8,2] [] [] t154172 = true := by
  decide +kernel
def t154171 : CertTree := (.conflictDup 0 3 6 8)
theorem t154171_ok : checkTreeNode 12 85 12 [4,1,11,3,0,6,7,9,0,8,2] [] [] t154171 = true := by
  decide +kernel
def t154170 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154170_ok : checkTreeNode 12 85 12 [4,1,0,3,0,6,7,9,0,8,2] [11] [] t154170 = true := by
  decide +kernel
def t114368 : CertTree := (.branch false t154222 [(2,t154223),(4,t154224),(6,t154225)])
theorem t114368_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,0,10,8,7,2] [] [] t114368 = true := by
  dsimp only [t114368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154222_ok,t154223_ok,t154224_ok,t154225_ok]
  decide +kernel
def t114367 : CertTree := (.branch false t154218 [(2,t154219),(4,t154220),(7,t154221)])
theorem t114367_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,10,0,8,7,2] [] [] t114367 = true := by
  dsimp only [t114367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154218_ok,t154219_ok,t154220_ok,t154221_ok]
  decide +kernel
def t114366 : CertTree := (.branch false t154214 [(2,t154215),(6,t154216),(7,t154217)])
theorem t114366_ok : checkTreeNode 12 85 11 [4,1,0,3,10,6,0,0,8,7,2] [] [] t114366 = true := by
  dsimp only [t114366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154214_ok,t154215_ok,t154216_ok,t154217_ok]
  decide +kernel
def t114365 : CertTree := (.conflictDup 0 3 8 10)
theorem t114365_ok : checkTreeNode 12 85 11 [4,1,10,3,0,6,0,0,8,7,2] [] [] t114365 = true := by
  decide +kernel
def t114364 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t114364_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,0,0,8,7,2] [10] [] t114364 = true := by
  decide +kernel
def t114363 : CertTree := (.branch false t154210 [(2,t154211),(4,t154212),(6,t154213)])
theorem t114363_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,0,8,10,7,2] [] [] t114363 = true := by
  dsimp only [t114363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154210_ok,t154211_ok,t154212_ok,t154213_ok]
  decide +kernel
def t114362 : CertTree := (.branch false t154206 [(2,t154207),(4,t154208),(8,t154209)])
theorem t114362_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,10,8,0,7,2] [] [] t114362 = true := by
  dsimp only [t114362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154206_ok,t154207_ok,t154208_ok,t154209_ok]
  decide +kernel
def t114361 : CertTree := (.branch false t154202 [(2,t154203),(6,t154204),(8,t154205)])
theorem t114361_ok : checkTreeNode 12 85 11 [4,1,0,3,10,6,0,8,0,7,2] [] [] t114361 = true := by
  dsimp only [t114361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154202_ok,t154203_ok,t154204_ok,t154205_ok]
  decide +kernel
def t114360 : CertTree := (.dual 4 [(1,p 0xb9294111ce61a2948),(1,p 0x739c294a)] [])
theorem t114360_ok : checkTreeNode 12 85 11 [4,1,10,3,0,6,0,8,0,7,2] [] [] t114360 = true := by
  decide +kernel
def t114359 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t114359_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,0,8,0,7,2] [10] [] t114359 = true := by
  decide +kernel
def t114358 : CertTree := (.branch false t154198 [(2,t154199),(4,t154200),(7,t154201)])
theorem t114358_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,8,0,10,7,2] [] [] t114358 = true := by
  dsimp only [t114358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154198_ok,t154199_ok,t154200_ok,t154201_ok]
  decide +kernel
def t114357 : CertTree := (.branch false t154194 [(2,t154195),(4,t154196),(8,t154197)])
theorem t114357_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,8,10,0,7,2] [] [] t114357 = true := by
  dsimp only [t114357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154194_ok,t154195_ok,t154196_ok,t154197_ok]
  decide +kernel
def t114356 : CertTree := (.branch false t154190 [(2,t154191),(7,t154192),(8,t154193)])
theorem t114356_ok : checkTreeNode 12 85 11 [4,1,0,3,10,6,8,0,0,7,2] [] [] t114356 = true := by
  dsimp only [t114356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154190_ok,t154191_ok,t154192_ok,t154193_ok]
  decide +kernel
def t114355 : CertTree := (.conflictDup 1 4 5 7)
theorem t114355_ok : checkTreeNode 12 85 11 [4,1,10,3,0,6,8,0,0,7,2] [] [] t114355 = true := by
  decide +kernel
def t114354 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t114354_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,8,0,0,7,2] [10] [] t114354 = true := by
  decide +kernel
def t114353 : CertTree := (.branch false t154186 [(2,t154187),(4,t154188),(6,t154189)])
theorem t114353_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,0,9,7,8,2] [] [] t114353 = true := by
  dsimp only [t114353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154186_ok,t154187_ok,t154188_ok,t154189_ok]
  decide +kernel
def t114352 : CertTree := (.conflictDup 6 8 8 11)
theorem t114352_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,10,8,7,9,2] [] [] t114352 = true := by
  decide +kernel
def t114351 : CertTree := (.conflictDup 4 6 8 10)
theorem t114351_ok : checkTreeNode 12 85 11 [4,1,0,3,10,6,0,8,7,9,2] [] [] t114351 = true := by
  decide +kernel
def t114350 : CertTree := (.conflictDup 1 3 9 11)
theorem t114350_ok : checkTreeNode 12 85 11 [4,1,10,3,0,6,0,8,7,9,2] [] [] t114350 = true := by
  decide +kernel
def t114349 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t114349_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,0,8,7,9,2] [10] [] t114349 = true := by
  decide +kernel
def t114348 : CertTree := (.conflictDup 6 8 8 11)
theorem t114348_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,8,10,7,9,2] [] [] t114348 = true := by
  decide +kernel
def t114347 : CertTree := (.conflictDup 4 6 8 10)
theorem t114347_ok : checkTreeNode 12 85 11 [4,1,0,3,10,6,8,0,7,9,2] [] [] t114347 = true := by
  decide +kernel
def t114346 : CertTree := (.conflictDup 1 3 9 11)
theorem t114346_ok : checkTreeNode 12 85 11 [4,1,10,3,0,6,8,0,7,9,2] [] [] t114346 = true := by
  decide +kernel
def t114345 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t114345_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,8,0,7,9,2] [10] [] t114345 = true := by
  decide +kernel
def t114344 : CertTree := (.branch false t154182 [(2,t154183),(4,t154184),(6,t154185)])
theorem t114344_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,0,7,9,8,2] [] [] t114344 = true := by
  dsimp only [t114344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154182_ok,t154183_ok,t154184_ok,t154185_ok]
  decide +kernel
def t114343 : CertTree := (.branch false t154178 [(2,t154179),(4,t154180),(8,t154181)])
theorem t114343_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,9,7,0,8,2] [] [] t114343 = true := by
  dsimp only [t114343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154178_ok,t154179_ok,t154180_ok,t154181_ok]
  decide +kernel
def t114342 : CertTree := (.conflictDup 6 8 8 10)
theorem t114342_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,10,7,8,9,2] [] [] t114342 = true := by
  decide +kernel
def t114341 : CertTree := (.conflictDup 3 6 8 11)
theorem t114341_ok : checkTreeNode 12 85 11 [4,1,0,3,10,6,0,7,8,9,2] [] [] t114341 = true := by
  decide +kernel
def t114340 : CertTree := (.conflictDup 1 3 9 11)
theorem t114340_ok : checkTreeNode 12 85 11 [4,1,10,3,0,6,0,7,8,9,2] [] [] t114340 = true := by
  decide +kernel
def t114339 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t114339_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,0,7,8,9,2] [10] [] t114339 = true := by
  decide +kernel
def t114338 : CertTree := (.conflictDup 5 8 8 11)
theorem t114338_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,8,7,10,9,2] [] [] t114338 = true := by
  decide +kernel
def t114337 : CertTree := (.dual 23 [(1,p 0x172d2816938b4984a4a34618830c2),(1,p 0xb96940b49c4a4c34618828c2)] [])
theorem t114337_ok : checkTreeNode 12 85 11 [4,1,0,3,10,6,8,7,0,9,2] [] [] t114337 = true := by
  decide +kernel
def t114336 : CertTree := (.conflictDup 1 3 9 11)
theorem t114336_ok : checkTreeNode 12 85 11 [4,1,10,3,0,6,8,7,0,9,2] [] [] t114336 = true := by
  decide +kernel
def t114335 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t114335_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,8,7,0,9,2] [10] [] t114335 = true := by
  decide +kernel
def t114334 : CertTree := (.branch false t154174 [(2,t154175),(4,t154176),(7,t154177)])
theorem t114334_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,7,0,9,8,2] [] [] t114334 = true := by
  dsimp only [t114334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154174_ok,t154175_ok,t154176_ok,t154177_ok]
  decide +kernel
def t114333 : CertTree := (.branch false t154170 [(2,t154171),(4,t154172),(8,t154173)])
theorem t114333_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,7,9,0,8,2] [] [] t114333 = true := by
  dsimp only [t114333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154170_ok,t154171_ok,t154172_ok,t154173_ok]
  decide +kernel
def t114332 : CertTree := (.conflictDup 6 8 8 10)
theorem t114332_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,7,10,8,9,2] [] [] t114332 = true := by
  decide +kernel
def t114331 : CertTree := (.conflictDup 3 6 8 11)
theorem t114331_ok : checkTreeNode 12 85 11 [4,1,0,3,10,6,7,0,8,9,2] [] [] t114331 = true := by
  decide +kernel
def t114330 : CertTree := (.conflictDup 1 3 9 11)
theorem t114330_ok : checkTreeNode 12 85 11 [4,1,10,3,0,6,7,0,8,9,2] [] [] t114330 = true := by
  decide +kernel
def t114329 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t114329_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,7,0,8,9,2] [10] [] t114329 = true := by
  decide +kernel
def t114328 : CertTree := (.conflictDup 5 8 8 11)
theorem t114328_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,7,8,10,9,2] [] [] t114328 = true := by
  decide +kernel
def t114327 : CertTree := (.conflictDup 3 5 5 7)
theorem t114327_ok : checkTreeNode 12 85 11 [4,1,0,3,10,6,7,8,0,9,2] [] [] t114327 = true := by
  decide +kernel
def t114326 : CertTree := (.conflictDup 1 3 9 11)
theorem t114326_ok : checkTreeNode 12 85 11 [4,1,10,3,0,6,7,8,0,9,2] [] [] t114326 = true := by
  decide +kernel
def t114325 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t114325_ok : checkTreeNode 12 85 11 [4,1,0,3,0,6,7,8,0,9,2] [10] [] t114325 = true := by
  decide +kernel
def t75240 : CertTree := (.branch false t114364 [(2,t114365),(4,t114366),(6,t114367),(7,t114368)])
theorem t75240_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,0,0,8,7,2] [] [] t75240 = true := by
  dsimp only [t75240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114364_ok,t114365_ok,t114366_ok,t114367_ok,t114368_ok]
  decide +kernel
def t75239 : CertTree := (.branch false t114359 [(2,t114360),(4,t114361),(6,t114362),(8,t114363)])
theorem t75239_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,0,8,0,7,2] [] [] t75239 = true := by
  dsimp only [t75239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114359_ok,t114360_ok,t114361_ok,t114362_ok,t114363_ok]
  decide +kernel
def t75238 : CertTree := (.branch false t114354 [(2,t114355),(4,t114356),(7,t114357),(8,t114358)])
theorem t75238_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,8,0,0,7,2] [] [] t75238 = true := by
  dsimp only [t75238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114354_ok,t114355_ok,t114356_ok,t114357_ok,t114358_ok]
  decide +kernel
def t75237 : CertTree := (.advance 9 11 t114353)
theorem t75237_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,0,9,7,8,2] [] [] t75237 = true := by
  dsimp only [t75237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114353_ok]
  decide +kernel
def t75236 : CertTree := (.conflictDup 5 7 8 10)
theorem t75236_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,9,0,7,8,2] [] [] t75236 = true := by
  decide +kernel
def t75235 : CertTree := (.conflictDup 4 6 8 10)
theorem t75235_ok : checkTreeNode 12 85 10 [4,1,0,3,9,6,0,0,7,8,2] [] [] t75235 = true := by
  decide +kernel
def t75234 : CertTree := (.conflictDup 1 3 9 11)
theorem t75234_ok : checkTreeNode 12 85 10 [4,1,9,3,0,6,0,0,7,8,2] [] [] t75234 = true := by
  decide +kernel
def t75233 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t75233_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,0,0,7,8,2] [9] [] t75233 = true := by
  decide +kernel
def t75232 : CertTree := (.branch false t114349 [(2,t114350),(4,t114351),(6,t114352)])
theorem t75232_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,0,8,7,9,2] [] [] t75232 = true := by
  dsimp only [t75232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114349_ok,t114350_ok,t114351_ok,t114352_ok]
  decide +kernel
def t75231 : CertTree := (.conflictDup 5 7 7 9)
theorem t75231_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,9,8,7,0,2] [] [] t75231 = true := by
  decide +kernel
def t75230 : CertTree := (.conflictDup 4 6 7 9)
theorem t75230_ok : checkTreeNode 12 85 10 [4,1,0,3,9,6,0,8,7,0,2] [] [] t75230 = true := by
  decide +kernel
def t75229 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t75229_ok : checkTreeNode 12 85 10 [4,1,9,3,0,6,0,8,7,0,2] [] [] t75229 = true := by
  decide +kernel
def t75228 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t75228_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,0,8,7,0,2] [9] [] t75228 = true := by
  decide +kernel
def t75227 : CertTree := (.branch false t114345 [(2,t114346),(4,t114347),(7,t114348)])
theorem t75227_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,8,0,7,9,2] [] [] t75227 = true := by
  dsimp only [t75227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114345_ok,t114346_ok,t114347_ok,t114348_ok]
  decide +kernel
def t75226 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t75226_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,8,9,7,0,2] [] [] t75226 = true := by
  decide +kernel
def t75225 : CertTree := (.dual 15 [(1,p 0xb96a4972d0716830941442083c718838c2)] [])
theorem t75225_ok : checkTreeNode 12 85 10 [4,1,0,3,9,6,8,0,7,0,2] [] [] t75225 = true := by
  decide +kernel
def t75224 : CertTree := (.conflictDup 0 3 5 7)
theorem t75224_ok : checkTreeNode 12 85 10 [4,1,9,3,0,6,8,0,7,0,2] [] [] t75224 = true := by
  decide +kernel
def t75223 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t75223_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,8,0,7,0,2] [9] [] t75223 = true := by
  decide +kernel
def t75222 : CertTree := (.conflictDup 3 5 9 11)
theorem t75222_ok : checkTreeNode 12 85 10 [4,1,0,3,8,6,0,0,7,9,2] [] [] t75222 = true := by
  decide +kernel
def t75221 : CertTree := (.dual 9998 [(571,p 0xb96a48b520b92730939441c834618830c2),(286,p 0xb96a48b520992730839439c834618828c2),(1857,p 0x5a94)] [])
theorem t75221_ok : checkTreeNode 12 85 10 [4,1,0,3,8,6,0,9,7,0,2] [] [] t75221 = true := by
  decide +kernel
def t75220 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t75220_ok : checkTreeNode 12 85 10 [4,1,0,3,8,6,9,0,7,0,2] [] [] t75220 = true := by
  decide +kernel
def t75219 : CertTree := (.conflictDup 0 3 4 6)
theorem t75219_ok : checkTreeNode 12 85 10 [4,1,9,3,8,6,0,0,7,0,2] [] [] t75219 = true := by
  decide +kernel
def t75218 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t75218_ok : checkTreeNode 12 85 10 [4,1,0,3,8,6,0,0,7,0,2] [9] [] t75218 = true := by
  decide +kernel
def t75217 : CertTree := (.advance 9 11 t114344)
theorem t75217_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,0,7,9,8,2] [] [] t75217 = true := by
  dsimp only [t75217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114344_ok]
  decide +kernel
def t75216 : CertTree := (.advance 9 11 t114343)
theorem t75216_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,9,7,0,8,2] [] [] t75216 = true := by
  dsimp only [t75216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114343_ok]
  decide +kernel
def t75215 : CertTree := (.dual 9997 [(833,p 0x5cb4a0b92730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t75215_ok : checkTreeNode 12 85 10 [4,1,0,3,9,6,0,7,0,8,2] [] [] t75215 = true := by
  decide +kernel
def t75214 : CertTree := (.conflictDup 1 3 9 11)
theorem t75214_ok : checkTreeNode 12 85 10 [4,1,9,3,0,6,0,7,0,8,2] [] [] t75214 = true := by
  decide +kernel
def t75213 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t75213_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,0,7,0,8,2] [9] [] t75213 = true := by
  decide +kernel
def t75212 : CertTree := (.branch false t114339 [(2,t114340),(4,t114341),(6,t114342)])
theorem t75212_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,0,7,8,9,2] [] [] t75212 = true := by
  dsimp only [t75212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114339_ok,t114340_ok,t114341_ok,t114342_ok]
  decide +kernel
def t75211 : CertTree := (.conflictDup 5 7 7 9)
theorem t75211_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,9,7,8,0,2] [] [] t75211 = true := by
  decide +kernel
def t75210 : CertTree := (.conflictDup 4 6 7 9)
theorem t75210_ok : checkTreeNode 12 85 10 [4,1,0,3,9,6,0,7,8,0,2] [] [] t75210 = true := by
  decide +kernel
def t75209 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t75209_ok : checkTreeNode 12 85 10 [4,1,9,3,0,6,0,7,8,0,2] [] [] t75209 = true := by
  decide +kernel
def t75208 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t75208_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,0,7,8,0,2] [9] [] t75208 = true := by
  decide +kernel
def t75207 : CertTree := (.branch false t114335 [(2,t114336),(4,t114337),(8,t114338)])
theorem t75207_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,8,7,0,9,2] [] [] t75207 = true := by
  dsimp only [t75207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114335_ok,t114336_ok,t114337_ok,t114338_ok]
  decide +kernel
def t75206 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t75206_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,8,7,9,0,2] [] [] t75206 = true := by
  decide +kernel
def t75205 : CertTree := (.conflictDup 4 6 6 8)
theorem t75205_ok : checkTreeNode 12 85 10 [4,1,0,3,9,6,8,7,0,0,2] [] [] t75205 = true := by
  decide +kernel
def t75204 : CertTree := (.conflictDup 0 3 5 7)
theorem t75204_ok : checkTreeNode 12 85 10 [4,1,9,3,0,6,8,7,0,0,2] [] [] t75204 = true := by
  decide +kernel
def t75203 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75203_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,8,7,0,0,2] [9] [] t75203 = true := by
  decide +kernel
def t75202 : CertTree := (.advance 9 11 t114334)
theorem t75202_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,7,0,9,8,2] [] [] t75202 = true := by
  dsimp only [t75202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114334_ok]
  decide +kernel
def t75201 : CertTree := (.advance 9 11 t114333)
theorem t75201_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,7,9,0,8,2] [] [] t75201 = true := by
  dsimp only [t75201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114333_ok]
  decide +kernel
def t75200 : CertTree := (.dual 10002 [(1667,p 0x174c841c420c24418820c2),(3333,p 0x264210)] [])
theorem t75200_ok : checkTreeNode 12 85 10 [4,1,0,3,9,6,7,0,0,8,2] [] [] t75200 = true := by
  decide +kernel
def t75199 : CertTree := (.conflictDup 1 3 9 11)
theorem t75199_ok : checkTreeNode 12 85 10 [4,1,9,3,0,6,7,0,0,8,2] [] [] t75199 = true := by
  decide +kernel
def t75198 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t75198_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,7,0,0,8,2] [9] [] t75198 = true := by
  decide +kernel
def t75197 : CertTree := (.branch false t114329 [(2,t114330),(4,t114331),(7,t114332)])
theorem t75197_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,7,0,8,9,2] [] [] t75197 = true := by
  dsimp only [t75197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114329_ok,t114330_ok,t114331_ok,t114332_ok]
  decide +kernel
def t75196 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t75196_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,7,9,8,0,2] [] [] t75196 = true := by
  decide +kernel
def t75195 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t75195_ok : checkTreeNode 12 85 10 [4,1,0,3,9,6,7,0,8,0,2] [] [] t75195 = true := by
  decide +kernel
def t75194 : CertTree := (.conflictDup 1 4 5 7)
theorem t75194_ok : checkTreeNode 12 85 10 [4,1,9,3,0,6,7,0,8,0,2] [] [] t75194 = true := by
  decide +kernel
def t75193 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t75193_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,7,0,8,0,2] [9] [] t75193 = true := by
  decide +kernel
def t75192 : CertTree := (.branch false t114325 [(2,t114326),(4,t114327),(8,t114328)])
theorem t75192_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,7,8,0,9,2] [] [] t75192 = true := by
  dsimp only [t75192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114325_ok,t114326_ok,t114327_ok,t114328_ok]
  decide +kernel
def t75191 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t75191_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,7,8,9,0,2] [] [] t75191 = true := by
  decide +kernel
def t75190 : CertTree := (.conflictDup 4 6 6 8)
theorem t75190_ok : checkTreeNode 12 85 10 [4,1,0,3,9,6,7,8,0,0,2] [] [] t75190 = true := by
  decide +kernel
def t75189 : CertTree := (.conflictDup 1 4 5 7)
theorem t75189_ok : checkTreeNode 12 85 10 [4,1,9,3,0,6,7,8,0,0,2] [] [] t75189 = true := by
  decide +kernel
def t75188 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75188_ok : checkTreeNode 12 85 10 [4,1,0,3,0,6,7,8,0,0,2] [9] [] t75188 = true := by
  decide +kernel
def t40435 : CertTree := (.advance 9 11 t75240)
theorem t40435_ok : checkTreeNode 12 85 9 [4,1,0,3,0,6,0,0,8,7,2] [] [] t40435 = true := by
  dsimp only [t40435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75240_ok]
  decide +kernel
def t40434 : CertTree := (.advance 9 11 t75239)
theorem t40434_ok : checkTreeNode 12 85 9 [4,1,0,3,0,6,0,8,0,7,2] [] [] t40434 = true := by
  dsimp only [t40434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75239_ok]
  decide +kernel
def t40433 : CertTree := (.advance 9 11 t75238)
theorem t40433_ok : checkTreeNode 12 85 9 [4,1,0,3,0,6,8,0,0,7,2] [] [] t40433 = true := by
  dsimp only [t40433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75238_ok]
  decide +kernel
def t40432 : CertTree := (.dual 11 [(1,p 0xbae990730839439c834618828c2),(3,p 0x9a239ce),(1,p 0x4a52)] [])
theorem t40432_ok : checkTreeNode 12 85 9 [4,1,0,3,8,6,0,0,0,7,2] [] [] t40432 = true := by
  decide +kernel
def t40431 : CertTree := (.conflictDup 1 3 9 11)
theorem t40431_ok : checkTreeNode 12 85 9 [4,1,8,3,0,6,0,0,0,7,2] [] [] t40431 = true := by
  decide +kernel
def t40430 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t40430_ok : checkTreeNode 12 85 9 [4,1,0,3,0,6,0,0,0,7,2] [8] [] t40430 = true := by
  decide +kernel
def t40429 : CertTree := (.branch false t75233 [(2,t75234),(4,t75235),(6,t75236),(7,t75237)])
theorem t40429_ok : checkTreeNode 12 85 9 [4,1,0,3,0,6,0,0,7,8,2] [] [] t40429 = true := by
  dsimp only [t40429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75233_ok,t75234_ok,t75235_ok,t75236_ok,t75237_ok]
  decide +kernel
def t40428 : CertTree := (.branch false t75228 [(2,t75229),(4,t75230),(6,t75231),(9,t75232)])
theorem t40428_ok : checkTreeNode 12 85 9 [4,1,0,3,0,6,0,8,7,0,2] [] [] t40428 = true := by
  dsimp only [t40428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75228_ok,t75229_ok,t75230_ok,t75231_ok,t75232_ok]
  decide +kernel
def t40427 : CertTree := (.branch false t75223 [(2,t75224),(4,t75225),(7,t75226),(9,t75227)])
theorem t40427_ok : checkTreeNode 12 85 9 [4,1,0,3,0,6,8,0,7,0,2] [] [] t40427 = true := by
  dsimp only [t40427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75223_ok,t75224_ok,t75225_ok,t75226_ok,t75227_ok]
  decide +kernel
def t40426 : CertTree := (.branch false t75218 [(2,t75219),(6,t75220),(7,t75221),(9,t75222)])
theorem t40426_ok : checkTreeNode 12 85 9 [4,1,0,3,8,6,0,0,7,0,2] [] [] t40426 = true := by
  dsimp only [t40426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75218_ok,t75219_ok,t75220_ok,t75221_ok,t75222_ok]
  decide +kernel
def t40425 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t40425_ok : checkTreeNode 12 85 9 [4,1,8,3,0,6,0,0,7,0,2] [] [] t40425 = true := by
  decide +kernel
def t40424 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t40424_ok : checkTreeNode 12 85 9 [4,1,0,3,0,6,0,0,7,0,2] [8] [] t40424 = true := by
  decide +kernel
def t40423 : CertTree := (.branch false t75213 [(2,t75214),(4,t75215),(6,t75216),(8,t75217)])
theorem t40423_ok : checkTreeNode 12 85 9 [4,1,0,3,0,6,0,7,0,8,2] [] [] t40423 = true := by
  dsimp only [t40423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75213_ok,t75214_ok,t75215_ok,t75216_ok,t75217_ok]
  decide +kernel
def t40422 : CertTree := (.branch false t75208 [(2,t75209),(4,t75210),(6,t75211),(9,t75212)])
theorem t40422_ok : checkTreeNode 12 85 9 [4,1,0,3,0,6,0,7,8,0,2] [] [] t40422 = true := by
  dsimp only [t40422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75208_ok,t75209_ok,t75210_ok,t75211_ok,t75212_ok]
  decide +kernel
def t40421 : CertTree := (.branch false t75203 [(2,t75204),(4,t75205),(8,t75206),(9,t75207)])
theorem t40421_ok : checkTreeNode 12 85 9 [4,1,0,3,0,6,8,7,0,0,2] [] [] t40421 = true := by
  dsimp only [t40421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75203_ok,t75204_ok,t75205_ok,t75206_ok,t75207_ok]
  decide +kernel
def t40420 : CertTree := (.dual 10000 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0992730839439c834618830c2),(834,p 0x5c94a439ce),(1250,p 0x2e4a52)] [])
theorem t40420_ok : checkTreeNode 12 85 9 [4,1,0,3,8,6,0,7,0,0,2] [] [] t40420 = true := by
  decide +kernel
def t40419 : CertTree := (.dual 48 [(2,p 0x175cb4a0b9273111ca40c51852882942),(1,p 0x5d72d282641cc3c62902946),(2,p 0x2eb96941120e61e3148),(3,p 0xb9694911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t40419_ok : checkTreeNode 12 85 9 [4,1,8,3,0,6,0,7,0,0,2] [] [] t40419 = true := by
  decide +kernel
def t40418 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t40418_ok : checkTreeNode 12 85 9 [4,1,0,3,0,6,0,7,0,0,2] [8] [] t40418 = true := by
  decide +kernel
def t40417 : CertTree := (.branch false t75198 [(2,t75199),(4,t75200),(7,t75201),(8,t75202)])
theorem t40417_ok : checkTreeNode 12 85 9 [4,1,0,3,0,6,7,0,0,8,2] [] [] t40417 = true := by
  dsimp only [t40417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75198_ok,t75199_ok,t75200_ok,t75201_ok,t75202_ok]
  decide +kernel
def t40416 : CertTree := (.branch false t75193 [(2,t75194),(4,t75195),(7,t75196),(9,t75197)])
theorem t40416_ok : checkTreeNode 12 85 9 [4,1,0,3,0,6,7,0,8,0,2] [] [] t40416 = true := by
  dsimp only [t40416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75193_ok,t75194_ok,t75195_ok,t75196_ok,t75197_ok]
  decide +kernel
def t40415 : CertTree := (.branch false t75188 [(2,t75189),(4,t75190),(8,t75191),(9,t75192)])
theorem t40415_ok : checkTreeNode 12 85 9 [4,1,0,3,0,6,7,8,0,0,2] [] [] t40415 = true := by
  dsimp only [t40415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75188_ok,t75189_ok,t75190_ok,t75191_ok,t75192_ok]
  decide +kernel
def t40414 : CertTree := (.dual 9998 [(714,p 0x175d72d0712830941442083c718830c2),(715,p 0xba64210),(1428,p 0x2e4a52)] [])
theorem t40414_ok : checkTreeNode 12 85 9 [4,1,0,3,8,6,7,0,0,0,2] [] [] t40414 = true := by
  decide +kernel
def t40413 : CertTree := (.conflictDup 0 3 5 7)
theorem t40413_ok : checkTreeNode 12 85 9 [4,1,8,3,0,6,7,0,0,0,2] [] [] t40413 = true := by
  decide +kernel
def t40412 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t40412_ok : checkTreeNode 12 85 9 [4,1,0,3,0,6,7,0,0,0,2] [8] [] t40412 = true := by
  decide +kernel
def t19872 : CertTree := (.branch false t40430 [(2,t40431),(4,t40432),(6,t40433),(7,t40434),(8,t40435)])
theorem t19872_ok : checkTreeNode 12 85 8 [4,1,0,3,0,6,0,0,0,7,2] [] [] t19872 = true := by
  dsimp only [t19872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40430_ok,t40431_ok,t40432_ok,t40433_ok,t40434_ok,t40435_ok]
  decide +kernel
def t19871 : CertTree := (.branch false t40424 [(2,t40425),(4,t40426),(6,t40427),(7,t40428),(9,t40429)])
theorem t19871_ok : checkTreeNode 12 85 8 [4,1,0,3,0,6,0,0,7,0,2] [] [] t19871 = true := by
  dsimp only [t19871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40424_ok,t40425_ok,t40426_ok,t40427_ok,t40428_ok,t40429_ok]
  decide +kernel
def t19870 : CertTree := (.branch false t40418 [(2,t40419),(4,t40420),(6,t40421),(8,t40422),(9,t40423)])
theorem t19870_ok : checkTreeNode 12 85 8 [4,1,0,3,0,6,0,7,0,0,2] [] [] t19870 = true := by
  dsimp only [t19870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40418_ok,t40419_ok,t40420_ok,t40421_ok,t40422_ok,t40423_ok]
  decide +kernel
def t19869 : CertTree := (.branch false t40412 [(2,t40413),(4,t40414),(7,t40415),(8,t40416),(9,t40417)])
theorem t19869_ok : checkTreeNode 12 85 8 [4,1,0,3,0,6,7,0,0,0,2] [] [] t19869 = true := by
  dsimp only [t19869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40412_ok,t40413_ok,t40414_ok,t40415_ok,t40416_ok,t40417_ok]
  decide +kernel
def t19868 : CertTree := (.dual 10003 [(179,p 0x2ebaeb92730839441c834618830c2),(714,p 0x2ebae990730839439c834618828c2),(2143,p 0x2e9a239ce)] [])
theorem t19868_ok : checkTreeNode 12 85 8 [4,1,0,3,7,6,0,0,0,0,2] [] [] t19868 = true := by
  decide +kernel
def t19867 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t19867_ok : checkTreeNode 12 85 8 [4,1,7,3,0,6,0,0,0,0,2] [] [] t19867 = true := by
  decide +kernel
def t19866 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t19866_ok : checkTreeNode 12 85 8 [4,1,0,3,0,6,0,0,0,0,2] [7] [] t19866 = true := by
  decide +kernel
def t9108 : CertTree := (.branch false t19866 [(2,t19867),(4,t19868),(6,t19869),(7,t19870),(8,t19871),(9,t19872)])
theorem t9108_ok : checkTreeNode 12 85 7 [4,1,0,3,0,6,0,0,0,0,2] [] [] t9108 = true := by
  dsimp only [t9108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19866_ok,t19867_ok,t19868_ok,t19869_ok,t19870_ok,t19871_ok,t19872_ok]
  decide +kernel
end Pure12L85
