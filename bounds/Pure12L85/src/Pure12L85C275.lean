import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210555 : CertTree := (.conflictDup 0 5 7 11)
theorem t210555_ok : checkTreeNode 12 85 17 [1,5,16,3,10,4,8,15,11,7,2] [] [] t210555 = true := by
  decide +kernel
def t210554 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210554_ok : checkTreeNode 12 85 17 [1,5,0,3,10,4,8,15,11,7,2] [16] [] t210554 = true := by
  decide +kernel
def t210553 : CertTree := (.conflictDup 2 4 8 11)
theorem t210553_ok : checkTreeNode 12 85 17 [1,5,16,3,8,4,14,13,10,7,2] [] [] t210553 = true := by
  decide +kernel
def t210552 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210552_ok : checkTreeNode 12 85 17 [1,5,0,3,8,4,14,13,10,7,2] [16] [] t210552 = true := by
  decide +kernel
def t209198 : CertTree := (.branch false t210554 [(2,t210555)])
theorem t209198_ok : checkTreeNode 12 85 16 [1,5,0,3,10,4,8,15,11,7,2] [] [] t209198 = true := by
  dsimp only [t209198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210554_ok,t210555_ok]
  decide +kernel
def t209197 : CertTree := (.conflictDup 1 3 8 11)
theorem t209197_ok : checkTreeNode 12 85 16 [1,5,15,3,10,4,8,0,11,7,2] [] [] t209197 = true := by
  decide +kernel
def t209196 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209196_ok : checkTreeNode 12 85 16 [1,5,0,3,10,4,8,0,11,7,2] [15] [] t209196 = true := by
  decide +kernel
def t209195 : CertTree := (.conflictDup 4 7 8 10)
theorem t209195_ok : checkTreeNode 12 85 16 [1,5,0,3,10,4,8,11,15,7,2] [] [] t209195 = true := by
  decide +kernel
def t209194 : CertTree := (.conflictDup 1 4 5 8)
theorem t209194_ok : checkTreeNode 12 85 16 [1,5,15,3,10,4,8,11,0,7,2] [] [] t209194 = true := by
  decide +kernel
def t209193 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209193_ok : checkTreeNode 12 85 16 [1,5,0,3,10,4,8,11,0,7,2] [15] [] t209193 = true := by
  decide +kernel
def t209192 : CertTree := (.branch false t210552 [(2,t210553)])
theorem t209192_ok : checkTreeNode 12 85 16 [1,5,0,3,8,4,14,13,10,7,2] [] [] t209192 = true := by
  dsimp only [t209192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210552_ok,t210553_ok]
  decide +kernel
def t209191 : CertTree := (.conflictDup 4 7 7 9)
theorem t209191_ok : checkTreeNode 12 85 16 [1,5,0,3,10,4,8,15,7,9,2] [] [] t209191 = true := by
  decide +kernel
def t209190 : CertTree := (.conflictDup 2 4 8 11)
theorem t209190_ok : checkTreeNode 12 85 16 [1,5,15,3,10,4,8,0,7,9,2] [] [] t209190 = true := by
  decide +kernel
def t209189 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209189_ok : checkTreeNode 12 85 16 [1,5,0,3,10,4,8,0,7,9,2] [15] [] t209189 = true := by
  decide +kernel
def t204970 : CertTree := (.branch false t209196 [(2,t209197),(7,t209198)])
theorem t204970_ok : checkTreeNode 12 85 15 [1,5,0,3,10,4,8,0,11,7,2] [] [] t204970 = true := by
  dsimp only [t204970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209196_ok,t209197_ok,t209198_ok]
  decide +kernel
def t204969 : CertTree := (.branch false t209193 [(2,t209194),(8,t209195)])
theorem t204969_ok : checkTreeNode 12 85 15 [1,5,0,3,10,4,8,11,0,7,2] [] [] t204969 = true := by
  dsimp only [t204969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209193_ok,t209194_ok,t209195_ok]
  decide +kernel
def t204968 : CertTree := (.advance 3 6 t209192)
theorem t204968_ok : checkTreeNode 12 85 15 [1,5,0,3,8,4,14,13,10,7,2] [] [] t204968 = true := by
  dsimp only [t204968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209192_ok]
  decide +kernel
def t204967 : CertTree := (.conflictDup 1 3 8 11)
theorem t204967_ok : checkTreeNode 12 85 15 [1,5,14,3,8,4,0,13,10,7,2] [] [] t204967 = true := by
  decide +kernel
def t204966 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204966_ok : checkTreeNode 12 85 15 [1,5,0,3,8,4,0,13,10,7,2] [14] [] t204966 = true := by
  decide +kernel
def t204965 : CertTree := (.conflictDup 5 7 7 9)
theorem t204965_ok : checkTreeNode 12 85 15 [1,5,0,3,9,4,14,11,7,8,2] [] [] t204965 = true := by
  decide +kernel
def t204964 : CertTree := (.conflictDup 2 4 8 11)
theorem t204964_ok : checkTreeNode 12 85 15 [1,5,14,3,9,4,0,11,7,8,2] [] [] t204964 = true := by
  decide +kernel
def t204963 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204963_ok : checkTreeNode 12 85 15 [1,5,0,3,9,4,0,11,7,8,2] [14] [] t204963 = true := by
  decide +kernel
def t204962 : CertTree := (.branch false t209189 [(2,t209190),(7,t209191)])
theorem t204962_ok : checkTreeNode 12 85 15 [1,5,0,3,10,4,8,0,7,9,2] [] [] t204962 = true := by
  dsimp only [t204962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209189_ok,t209190_ok,t209191_ok]
  decide +kernel
def t204961 : CertTree := (.conflictDup 6 8 8 11)
theorem t204961_ok : checkTreeNode 12 85 15 [1,5,0,3,9,4,14,7,11,8,2] [] [] t204961 = true := by
  decide +kernel
def t204960 : CertTree := (.conflictDup 1 3 8 10)
theorem t204960_ok : checkTreeNode 12 85 15 [1,5,14,3,9,4,0,7,11,8,2] [] [] t204960 = true := by
  decide +kernel
def t204959 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204959_ok : checkTreeNode 12 85 15 [1,5,0,3,9,4,0,7,11,8,2] [14] [] t204959 = true := by
  decide +kernel
def t204958 : CertTree := (.conflictDup 4 7 8 11)
theorem t204958_ok : checkTreeNode 12 85 15 [1,5,0,3,9,4,11,7,14,8,2] [] [] t204958 = true := by
  decide +kernel
def t204957 : CertTree := (.conflictDup 1 4 5 8)
theorem t204957_ok : checkTreeNode 12 85 15 [1,5,14,3,9,4,11,7,0,8,2] [] [] t204957 = true := by
  decide +kernel
def t204956 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204956_ok : checkTreeNode 12 85 15 [1,5,0,3,9,4,11,7,0,8,2] [14] [] t204956 = true := by
  decide +kernel
def t193965 : CertTree := (.conflictDup 4 7 7 9)
theorem t193965_ok : checkTreeNode 12 85 14 [1,5,0,3,11,4,8,13,10,7,2] [] [] t193965 = true := by
  decide +kernel
def t193964 : CertTree := (.conflictDup 0 3 8 11)
theorem t193964_ok : checkTreeNode 12 85 14 [1,5,13,3,11,4,8,0,10,7,2] [] [] t193964 = true := by
  decide +kernel
def t193963 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193963_ok : checkTreeNode 12 85 14 [1,5,0,3,11,4,8,0,10,7,2] [13] [] t193963 = true := by
  decide +kernel
def t193962 : CertTree := (.advance 4 6 t204970)
theorem t193962_ok : checkTreeNode 12 85 14 [1,5,0,3,10,4,8,0,11,7,2] [] [] t193962 = true := by
  dsimp only [t193962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204970_ok]
  decide +kernel
def t193961 : CertTree := (.advance 4 6 t204969)
theorem t193961_ok : checkTreeNode 12 85 14 [1,5,0,3,10,4,8,11,0,7,2] [] [] t193961 = true := by
  dsimp only [t193961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204969_ok]
  decide +kernel
def t193960 : CertTree := (.branch false t204966 [(2,t204967),(6,t204968)])
theorem t193960_ok : checkTreeNode 12 85 14 [1,5,0,3,8,4,0,13,10,7,2] [] [] t193960 = true := by
  dsimp only [t193960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204966_ok,t204967_ok,t204968_ok]
  decide +kernel
def t193959 : CertTree := (.conflictDup 5 7 8 10)
theorem t193959_ok : checkTreeNode 12 85 14 [1,5,0,3,8,4,13,0,10,7,2] [] [] t193959 = true := by
  decide +kernel
def t193958 : CertTree := (.conflictDup 0 3 8 11)
theorem t193958_ok : checkTreeNode 12 85 14 [1,5,13,3,8,4,0,0,10,7,2] [] [] t193958 = true := by
  decide +kernel
def t193957 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t193957_ok : checkTreeNode 12 85 14 [1,5,0,3,8,4,0,0,10,7,2] [13] [] t193957 = true := by
  decide +kernel
def t193956 : CertTree := (.branch false t204963 [(2,t204964),(6,t204965)])
theorem t193956_ok : checkTreeNode 12 85 14 [1,5,0,3,9,4,0,11,7,8,2] [] [] t193956 = true := by
  dsimp only [t193956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204963_ok,t204964_ok,t204965_ok]
  decide +kernel
def t193955 : CertTree := (.advance 4 6 t204962)
theorem t193955_ok : checkTreeNode 12 85 14 [1,5,0,3,10,4,8,0,7,9,2] [] [] t193955 = true := by
  dsimp only [t193955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204962_ok]
  decide +kernel
def t193954 : CertTree := (.branch false t204959 [(2,t204960),(6,t204961)])
theorem t193954_ok : checkTreeNode 12 85 14 [1,5,0,3,9,4,0,7,11,8,2] [] [] t193954 = true := by
  dsimp only [t193954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204959_ok,t204960_ok,t204961_ok]
  decide +kernel
def t193953 : CertTree := (.branch false t204956 [(2,t204957),(8,t204958)])
theorem t193953_ok : checkTreeNode 12 85 14 [1,5,0,3,9,4,11,7,0,8,2] [] [] t193953 = true := by
  dsimp only [t193953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204956_ok,t204957_ok,t204958_ok]
  decide +kernel
def t172159 : CertTree := (.conflictDup 3 5 8 10)
theorem t172159_ok : checkTreeNode 12 85 13 [1,5,0,3,12,4,10,11,8,7,2] [] [] t172159 = true := by
  decide +kernel
def t172158 : CertTree := (.conflictDup 1 3 8 11)
theorem t172158_ok : checkTreeNode 12 85 13 [1,5,12,3,0,4,10,11,8,7,2] [] [] t172158 = true := by
  decide +kernel
def t172157 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172157_ok : checkTreeNode 12 85 13 [1,5,0,3,0,4,10,11,8,7,2] [12] [] t172157 = true := by
  decide +kernel
def t172156 : CertTree := (.conflictDup 6 8 8 11)
theorem t172156_ok : checkTreeNode 12 85 13 [1,5,0,3,10,4,12,8,11,7,2] [] [] t172156 = true := by
  decide +kernel
def t172155 : CertTree := (.conflictDup 1 4 8 11)
theorem t172155_ok : checkTreeNode 12 85 13 [1,5,12,3,10,4,0,8,11,7,2] [] [] t172155 = true := by
  decide +kernel
def t172154 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t172154_ok : checkTreeNode 12 85 13 [1,5,0,3,10,4,0,8,11,7,2] [12] [] t172154 = true := by
  decide +kernel
def t172153 : CertTree := (.conflictDup 6 8 8 10)
theorem t172153_ok : checkTreeNode 12 85 13 [1,5,0,3,10,4,11,8,12,7,2] [] [] t172153 = true := by
  decide +kernel
def t172152 : CertTree := (.conflictDup 2 4 5 7)
theorem t172152_ok : checkTreeNode 12 85 13 [1,5,12,3,10,4,11,8,0,7,2] [] [] t172152 = true := by
  decide +kernel
def t172151 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172151_ok : checkTreeNode 12 85 13 [1,5,0,3,10,4,11,8,0,7,2] [12] [] t172151 = true := by
  decide +kernel
def t172150 : CertTree := (.branch false t193963 [(2,t193964),(7,t193965)])
theorem t172150_ok : checkTreeNode 12 85 13 [1,5,0,3,11,4,8,0,10,7,2] [] [] t172150 = true := by
  dsimp only [t172150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193963_ok,t193964_ok,t193965_ok]
  decide +kernel
def t172149 : CertTree := (.advance 3 5 t193962)
theorem t172149_ok : checkTreeNode 12 85 13 [1,5,0,3,10,4,8,0,11,7,2] [] [] t172149 = true := by
  dsimp only [t172149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193962_ok]
  decide +kernel
def t172148 : CertTree := (.advance 3 5 t193961)
theorem t172148_ok : checkTreeNode 12 85 13 [1,5,0,3,10,4,8,11,0,7,2] [] [] t172148 = true := by
  dsimp only [t172148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193961_ok]
  decide +kernel
def t172147 : CertTree := (.branch false t193957 [(2,t193958),(6,t193959),(7,t193960)])
theorem t172147_ok : checkTreeNode 12 85 13 [1,5,0,3,8,4,0,0,10,7,2] [] [] t172147 = true := by
  dsimp only [t172147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193957_ok,t193958_ok,t193959_ok,t193960_ok]
  decide +kernel
def t172146 : CertTree := (.conflictDup 3 5 8 10)
theorem t172146_ok : checkTreeNode 12 85 13 [1,5,0,3,12,4,9,11,7,8,2] [] [] t172146 = true := by
  decide +kernel
def t172145 : CertTree := (.conflictDup 1 3 8 11)
theorem t172145_ok : checkTreeNode 12 85 13 [1,5,12,3,0,4,9,11,7,8,2] [] [] t172145 = true := by
  decide +kernel
def t172144 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172144_ok : checkTreeNode 12 85 13 [1,5,0,3,0,4,9,11,7,8,2] [12] [] t172144 = true := by
  decide +kernel
def t172143 : CertTree := (.advance 4 6 t193956)
theorem t172143_ok : checkTreeNode 12 85 13 [1,5,0,3,9,4,0,11,7,8,2] [] [] t172143 = true := by
  dsimp only [t172143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193956_ok]
  decide +kernel
def t172142 : CertTree := (.conflictDup 5 7 8 10)
theorem t172142_ok : checkTreeNode 12 85 13 [1,5,0,3,10,4,12,8,7,9,2] [] [] t172142 = true := by
  decide +kernel
def t172141 : CertTree := (.conflictDup 0 3 8 11)
theorem t172141_ok : checkTreeNode 12 85 13 [1,5,12,3,10,4,0,8,7,9,2] [] [] t172141 = true := by
  decide +kernel
def t172140 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t172140_ok : checkTreeNode 12 85 13 [1,5,0,3,10,4,0,8,7,9,2] [12] [] t172140 = true := by
  decide +kernel
def t172139 : CertTree := (.advance 3 5 t193955)
theorem t172139_ok : checkTreeNode 12 85 13 [1,5,0,3,10,4,8,0,7,9,2] [] [] t172139 = true := by
  dsimp only [t172139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193955_ok]
  decide +kernel
def t172138 : CertTree := (.conflictDup 3 6 8 11)
theorem t172138_ok : checkTreeNode 12 85 13 [1,5,0,3,12,4,11,7,9,8,2] [] [] t172138 = true := by
  decide +kernel
def t172137 : CertTree := (.conflictDup 1 3 8 10)
theorem t172137_ok : checkTreeNode 12 85 13 [1,5,12,3,0,4,11,7,9,8,2] [] [] t172137 = true := by
  decide +kernel
def t172136 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172136_ok : checkTreeNode 12 85 13 [1,5,0,3,0,4,11,7,9,8,2] [12] [] t172136 = true := by
  decide +kernel
def t172135 : CertTree := (.conflictDup 6 8 8 11)
theorem t172135_ok : checkTreeNode 12 85 13 [1,5,0,3,11,4,12,7,9,8,2] [] [] t172135 = true := by
  decide +kernel
def t172134 : CertTree := (.conflictDup 1 3 8 10)
theorem t172134_ok : checkTreeNode 12 85 13 [1,5,12,3,11,4,0,7,9,8,2] [] [] t172134 = true := by
  decide +kernel
def t172133 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t172133_ok : checkTreeNode 12 85 13 [1,5,0,3,11,4,0,7,9,8,2] [12] [] t172133 = true := by
  decide +kernel
def t172132 : CertTree := (.conflictDup 3 6 8 10)
theorem t172132_ok : checkTreeNode 12 85 13 [1,5,0,3,12,4,9,7,11,8,2] [] [] t172132 = true := by
  decide +kernel
def t172131 : CertTree := (.conflictDup 0 4 8 11)
theorem t172131_ok : checkTreeNode 12 85 13 [1,5,12,3,0,4,9,7,11,8,2] [] [] t172131 = true := by
  decide +kernel
def t172130 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172130_ok : checkTreeNode 12 85 13 [1,5,0,3,0,4,9,7,11,8,2] [12] [] t172130 = true := by
  decide +kernel
def t172129 : CertTree := (.conflictDup 5 8 8 10)
theorem t172129_ok : checkTreeNode 12 85 13 [1,5,0,3,11,4,9,7,12,8,2] [] [] t172129 = true := by
  decide +kernel
def t172128 : CertTree := (.conflictDup 1 4 5 8)
theorem t172128_ok : checkTreeNode 12 85 13 [1,5,12,3,11,4,9,7,0,8,2] [] [] t172128 = true := by
  decide +kernel
def t172127 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172127_ok : checkTreeNode 12 85 13 [1,5,0,3,11,4,9,7,0,8,2] [12] [] t172127 = true := by
  decide +kernel
def t172126 : CertTree := (.advance 4 6 t193954)
theorem t172126_ok : checkTreeNode 12 85 13 [1,5,0,3,9,4,0,7,11,8,2] [] [] t172126 = true := by
  dsimp only [t172126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193954_ok]
  decide +kernel
def t172125 : CertTree := (.advance 4 6 t193953)
theorem t172125_ok : checkTreeNode 12 85 13 [1,5,0,3,9,4,11,7,0,8,2] [] [] t172125 = true := by
  dsimp only [t172125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193953_ok]
  decide +kernel
def t172124 : CertTree := (.conflictDup 6 8 8 11)
theorem t172124_ok : checkTreeNode 12 85 13 [1,5,0,3,0,4,7,12,9,8,2] [] [] t172124 = true := by
  decide +kernel
def t172123 : CertTree := (.conflictDup 3 6 8 11)
theorem t172123_ok : checkTreeNode 12 85 13 [1,5,0,3,12,4,7,0,9,8,2] [] [] t172123 = true := by
  decide +kernel
def t172122 : CertTree := (.conflictDup 1 3 8 10)
theorem t172122_ok : checkTreeNode 12 85 13 [1,5,12,3,0,4,7,0,9,8,2] [] [] t172122 = true := by
  decide +kernel
def t172121 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t172121_ok : checkTreeNode 12 85 13 [1,5,0,3,0,4,7,0,9,8,2] [12] [] t172121 = true := by
  decide +kernel
def t172120 : CertTree := (.conflictDup 5 8 8 10)
theorem t172120_ok : checkTreeNode 12 85 13 [1,5,0,3,0,4,7,9,12,8,2] [] [] t172120 = true := by
  decide +kernel
def t172119 : CertTree := (.conflictDup 4 6 6 8)
theorem t172119_ok : checkTreeNode 12 85 13 [1,5,0,3,12,4,7,9,0,8,2] [] [] t172119 = true := by
  decide +kernel
def t172118 : CertTree := (.conflictDup 1 4 5 8)
theorem t172118_ok : checkTreeNode 12 85 13 [1,5,12,3,0,4,7,9,0,8,2] [] [] t172118 = true := by
  decide +kernel
def t172117 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t172117_ok : checkTreeNode 12 85 13 [1,5,0,3,0,4,7,9,0,8,2] [12] [] t172117 = true := by
  decide +kernel
def t137545 : CertTree := (.conflictDup 5 7 8 10)
theorem t137545_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,11,10,8,7,2] [] [] t137545 = true := by
  decide +kernel
def t137544 : CertTree := (.conflictDup 4 6 8 10)
theorem t137544_ok : checkTreeNode 12 85 12 [1,5,0,3,11,4,0,10,8,7,2] [] [] t137544 = true := by
  decide +kernel
def t137543 : CertTree := (.conflictDup 0 3 8 11)
theorem t137543_ok : checkTreeNode 12 85 12 [1,5,11,3,0,4,0,10,8,7,2] [] [] t137543 = true := by
  decide +kernel
def t137542 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137542_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,0,10,8,7,2] [11] [] t137542 = true := by
  decide +kernel
def t137541 : CertTree := (.branch false t172157 [(2,t172158),(4,t172159)])
theorem t137541_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,10,11,8,7,2] [] [] t137541 = true := by
  dsimp only [t137541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172157_ok,t172158_ok,t172159_ok]
  decide +kernel
def t137540 : CertTree := (.conflictDup 4 6 8 10)
theorem t137540_ok : checkTreeNode 12 85 12 [1,5,0,3,11,4,10,0,8,7,2] [] [] t137540 = true := by
  decide +kernel
def t137539 : CertTree := (.conflictDup 0 3 8 11)
theorem t137539_ok : checkTreeNode 12 85 12 [1,5,11,3,0,4,10,0,8,7,2] [] [] t137539 = true := by
  decide +kernel
def t137538 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137538_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,10,0,8,7,2] [11] [] t137538 = true := by
  decide +kernel
def t137537 : CertTree := (.conflictDup 6 8 8 11)
theorem t137537_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,11,8,10,7,2] [] [] t137537 = true := by
  decide +kernel
def t137536 : CertTree := (.conflictDup 3 6 7 9)
theorem t137536_ok : checkTreeNode 12 85 12 [1,5,0,3,11,4,0,8,10,7,2] [] [] t137536 = true := by
  decide +kernel
def t137535 : CertTree := (.conflictDup 1 4 8 11)
theorem t137535_ok : checkTreeNode 12 85 12 [1,5,11,3,0,4,0,8,10,7,2] [] [] t137535 = true := by
  decide +kernel
def t137534 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137534_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,0,8,10,7,2] [11] [] t137534 = true := by
  decide +kernel
def t137533 : CertTree := (.conflictDup 6 8 8 10)
theorem t137533_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,10,8,11,7,2] [] [] t137533 = true := by
  decide +kernel
def t137532 : CertTree := (.conflictDup 3 6 6 8)
theorem t137532_ok : checkTreeNode 12 85 12 [1,5,0,3,11,4,10,8,0,7,2] [] [] t137532 = true := by
  decide +kernel
def t137531 : CertTree := (.conflictDup 2 4 5 7)
theorem t137531_ok : checkTreeNode 12 85 12 [1,5,11,3,0,4,10,8,0,7,2] [] [] t137531 = true := by
  decide +kernel
def t137530 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137530_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,10,8,0,7,2] [11] [] t137530 = true := by
  decide +kernel
def t137529 : CertTree := (.branch false t172154 [(2,t172155),(6,t172156)])
theorem t137529_ok : checkTreeNode 12 85 12 [1,5,0,3,10,4,0,8,11,7,2] [] [] t137529 = true := by
  dsimp only [t137529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172154_ok,t172155_ok,t172156_ok]
  decide +kernel
def t137528 : CertTree := (.branch false t172151 [(2,t172152),(8,t172153)])
theorem t137528_ok : checkTreeNode 12 85 12 [1,5,0,3,10,4,11,8,0,7,2] [] [] t137528 = true := by
  dsimp only [t137528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172151_ok,t172152_ok,t172153_ok]
  decide +kernel
def t137527 : CertTree := (.conflictDup 2 4 4 6)
theorem t137527_ok : checkTreeNode 12 85 12 [1,5,11,3,10,4,0,8,0,7,2] [] [] t137527 = true := by
  decide +kernel
def t137526 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t137526_ok : checkTreeNode 12 85 12 [1,5,0,3,10,4,0,8,0,7,2] [11] [] t137526 = true := by
  decide +kernel
def t137525 : CertTree := (.conflictDup 6 8 8 11)
theorem t137525_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,8,11,10,7,2] [] [] t137525 = true := by
  decide +kernel
def t137524 : CertTree := (.advance 5 7 t172150)
theorem t137524_ok : checkTreeNode 12 85 12 [1,5,0,3,11,4,8,0,10,7,2] [] [] t137524 = true := by
  dsimp only [t137524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172150_ok]
  decide +kernel
def t137523 : CertTree := (.conflictDup 1 4 8 11)
theorem t137523_ok : checkTreeNode 12 85 12 [1,5,11,3,0,4,8,0,10,7,2] [] [] t137523 = true := by
  decide +kernel
def t137522 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137522_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,8,0,10,7,2] [11] [] t137522 = true := by
  decide +kernel
def t137521 : CertTree := (.conflictDup 6 8 8 10)
theorem t137521_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,8,10,11,7,2] [] [] t137521 = true := by
  decide +kernel
def t137520 : CertTree := (.conflictDup 3 6 6 8)
theorem t137520_ok : checkTreeNode 12 85 12 [1,5,0,3,11,4,8,10,0,7,2] [] [] t137520 = true := by
  decide +kernel
def t137519 : CertTree := (.dual 4 [(1,p 0x1725281a3148)] [])
theorem t137519_ok : checkTreeNode 12 85 12 [1,5,11,3,0,4,8,10,0,7,2] [] [] t137519 = true := by
  decide +kernel
def t137518 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137518_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,8,10,0,7,2] [11] [] t137518 = true := by
  decide +kernel
def t137517 : CertTree := (.advance 5 7 t172149)
theorem t137517_ok : checkTreeNode 12 85 12 [1,5,0,3,10,4,8,0,11,7,2] [] [] t137517 = true := by
  dsimp only [t137517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172149_ok]
  decide +kernel
def t137516 : CertTree := (.advance 5 7 t172148)
theorem t137516_ok : checkTreeNode 12 85 12 [1,5,0,3,10,4,8,11,0,7,2] [] [] t137516 = true := by
  dsimp only [t137516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172148_ok]
  decide +kernel
def t137515 : CertTree := (.conflictDup 2 4 4 6)
theorem t137515_ok : checkTreeNode 12 85 12 [1,5,11,3,10,4,8,0,0,7,2] [] [] t137515 = true := by
  decide +kernel
def t137514 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t137514_ok : checkTreeNode 12 85 12 [1,5,0,3,10,4,8,0,0,7,2] [11] [] t137514 = true := by
  decide +kernel
def t137513 : CertTree := (.advance 4 6 t172147)
theorem t137513_ok : checkTreeNode 12 85 12 [1,5,0,3,8,4,0,0,10,7,2] [] [] t137513 = true := by
  dsimp only [t137513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172147_ok]
  decide +kernel
def t137512 : CertTree := (.conflictDup 5 7 8 10)
theorem t137512_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,11,9,7,8,2] [] [] t137512 = true := by
  decide +kernel
def t137511 : CertTree := (.conflictDup 4 6 8 10)
theorem t137511_ok : checkTreeNode 12 85 12 [1,5,0,3,11,4,0,9,7,8,2] [] [] t137511 = true := by
  decide +kernel
def t137510 : CertTree := (.conflictDup 0 3 8 11)
theorem t137510_ok : checkTreeNode 12 85 12 [1,5,11,3,0,4,0,9,7,8,2] [] [] t137510 = true := by
  decide +kernel
def t137509 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137509_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,0,9,7,8,2] [11] [] t137509 = true := by
  decide +kernel
def t137508 : CertTree := (.branch false t172144 [(2,t172145),(4,t172146)])
theorem t137508_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,9,11,7,8,2] [] [] t137508 = true := by
  dsimp only [t137508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172144_ok,t172145_ok,t172146_ok]
  decide +kernel
def t137507 : CertTree := (.conflictDup 4 6 8 10)
theorem t137507_ok : checkTreeNode 12 85 12 [1,5,0,3,11,4,9,0,7,8,2] [] [] t137507 = true := by
  decide +kernel
def t137506 : CertTree := (.conflictDup 0 3 8 11)
theorem t137506_ok : checkTreeNode 12 85 12 [1,5,11,3,0,4,9,0,7,8,2] [] [] t137506 = true := by
  decide +kernel
def t137505 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137505_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,9,0,7,8,2] [11] [] t137505 = true := by
  decide +kernel
def t137504 : CertTree := (.advance 3 5 t172143)
theorem t137504_ok : checkTreeNode 12 85 12 [1,5,0,3,9,4,0,11,7,8,2] [] [] t137504 = true := by
  dsimp only [t137504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172143_ok]
  decide +kernel
def t137503 : CertTree := (.conflictDup 5 7 8 10)
theorem t137503_ok : checkTreeNode 12 85 12 [1,5,0,3,9,4,11,0,7,8,2] [] [] t137503 = true := by
  decide +kernel
def t137502 : CertTree := (.conflictDup 0 3 8 11)
theorem t137502_ok : checkTreeNode 12 85 12 [1,5,11,3,9,4,0,0,7,8,2] [] [] t137502 = true := by
  decide +kernel
def t137501 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t137501_ok : checkTreeNode 12 85 12 [1,5,0,3,9,4,0,0,7,8,2] [11] [] t137501 = true := by
  decide +kernel
def t137500 : CertTree := (.branch false t172140 [(2,t172141),(6,t172142)])
theorem t137500_ok : checkTreeNode 12 85 12 [1,5,0,3,10,4,0,8,7,9,2] [] [] t137500 = true := by
  dsimp only [t137500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172140_ok,t172141_ok,t172142_ok]
  decide +kernel
def t137499 : CertTree := (.advance 5 7 t172139)
theorem t137499_ok : checkTreeNode 12 85 12 [1,5,0,3,10,4,8,0,7,9,2] [] [] t137499 = true := by
  dsimp only [t137499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172139_ok]
  decide +kernel
def t137498 : CertTree := (.branch false t172136 [(2,t172137),(4,t172138)])
theorem t137498_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,11,7,9,8,2] [] [] t137498 = true := by
  dsimp only [t137498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172136_ok,t172137_ok,t172138_ok]
  decide +kernel
def t137497 : CertTree := (.branch false t172133 [(2,t172134),(6,t172135)])
theorem t137497_ok : checkTreeNode 12 85 12 [1,5,0,3,11,4,0,7,9,8,2] [] [] t137497 = true := by
  dsimp only [t137497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172133_ok,t172134_ok,t172135_ok]
  decide +kernel
def t137496 : CertTree := (.conflictDup 1 4 8 11)
theorem t137496_ok : checkTreeNode 12 85 12 [1,5,11,3,0,4,0,7,9,8,2] [] [] t137496 = true := by
  decide +kernel
def t137495 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137495_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,0,7,9,8,2] [11] [] t137495 = true := by
  decide +kernel
def t137494 : CertTree := (.branch false t172130 [(2,t172131),(4,t172132)])
theorem t137494_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,9,7,11,8,2] [] [] t137494 = true := by
  dsimp only [t137494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172130_ok,t172131_ok,t172132_ok]
  decide +kernel
def t137493 : CertTree := (.branch false t172127 [(2,t172128),(8,t172129)])
theorem t137493_ok : checkTreeNode 12 85 12 [1,5,0,3,11,4,9,7,0,8,2] [] [] t137493 = true := by
  dsimp only [t137493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172127_ok,t172128_ok,t172129_ok]
  decide +kernel
def t137492 : CertTree := (.conflictDup 1 3 6 8)
theorem t137492_ok : checkTreeNode 12 85 12 [1,5,11,3,0,4,9,7,0,8,2] [] [] t137492 = true := by
  decide +kernel
def t137491 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137491_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,9,7,0,8,2] [11] [] t137491 = true := by
  decide +kernel
def t137490 : CertTree := (.advance 3 5 t172126)
theorem t137490_ok : checkTreeNode 12 85 12 [1,5,0,3,9,4,0,7,11,8,2] [] [] t137490 = true := by
  dsimp only [t137490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172126_ok]
  decide +kernel
def t137489 : CertTree := (.advance 3 5 t172125)
theorem t137489_ok : checkTreeNode 12 85 12 [1,5,0,3,9,4,11,7,0,8,2] [] [] t137489 = true := by
  dsimp only [t137489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172125_ok]
  decide +kernel
def t137488 : CertTree := (.conflictDup 1 3 3 6)
theorem t137488_ok : checkTreeNode 12 85 12 [1,5,11,3,9,4,0,7,0,8,2] [] [] t137488 = true := by
  decide +kernel
def t137487 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t137487_ok : checkTreeNode 12 85 12 [1,5,0,3,9,4,0,7,0,8,2] [11] [] t137487 = true := by
  decide +kernel
def t137486 : CertTree := (.branch false t172121 [(2,t172122),(4,t172123),(7,t172124)])
theorem t137486_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,7,0,9,8,2] [] [] t137486 = true := by
  dsimp only [t137486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172121_ok,t172122_ok,t172123_ok,t172124_ok]
  decide +kernel
def t137485 : CertTree := (.branch false t172117 [(2,t172118),(4,t172119),(8,t172120)])
theorem t137485_ok : checkTreeNode 12 85 12 [1,5,0,3,0,4,7,9,0,8,2] [] [] t137485 = true := by
  dsimp only [t137485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172117_ok,t172118_ok,t172119_ok,t172120_ok]
  decide +kernel
def t99014 : CertTree := (.branch false t137542 [(2,t137543),(4,t137544),(6,t137545)])
theorem t99014_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,0,10,8,7,2] [] [] t99014 = true := by
  dsimp only [t99014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137542_ok,t137543_ok,t137544_ok,t137545_ok]
  decide +kernel
def t99013 : CertTree := (.branch false t137538 [(2,t137539),(4,t137540),(7,t137541)])
theorem t99013_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,10,0,8,7,2] [] [] t99013 = true := by
  dsimp only [t99013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137538_ok,t137539_ok,t137540_ok,t137541_ok]
  decide +kernel
def t99012 : CertTree := (.conflictDup 3 6 8 11)
theorem t99012_ok : checkTreeNode 12 85 11 [1,5,0,3,10,4,0,0,8,7,2] [] [] t99012 = true := by
  decide +kernel
def t99011 : CertTree := (.conflictDup 1 3 8 10)
theorem t99011_ok : checkTreeNode 12 85 11 [1,5,10,3,0,4,0,0,8,7,2] [] [] t99011 = true := by
  decide +kernel
def t99010 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t99010_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,0,0,8,7,2] [10] [] t99010 = true := by
  decide +kernel
def t99009 : CertTree := (.branch false t137534 [(2,t137535),(4,t137536),(6,t137537)])
theorem t99009_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,0,8,10,7,2] [] [] t99009 = true := by
  dsimp only [t99009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137534_ok,t137535_ok,t137536_ok,t137537_ok]
  decide +kernel
def t99008 : CertTree := (.branch false t137530 [(2,t137531),(4,t137532),(8,t137533)])
theorem t99008_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,10,8,0,7,2] [] [] t99008 = true := by
  dsimp only [t99008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137530_ok,t137531_ok,t137532_ok,t137533_ok]
  decide +kernel
def t99007 : CertTree := (.branch false t137526 [(2,t137527),(6,t137528),(8,t137529)])
theorem t99007_ok : checkTreeNode 12 85 11 [1,5,0,3,10,4,0,8,0,7,2] [] [] t99007 = true := by
  dsimp only [t99007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137526_ok,t137527_ok,t137528_ok,t137529_ok]
  decide +kernel
def t99006 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t99006_ok : checkTreeNode 12 85 11 [1,5,10,3,0,4,0,8,0,7,2] [] [] t99006 = true := by
  decide +kernel
def t99005 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99005_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,0,8,0,7,2] [10] [] t99005 = true := by
  decide +kernel
def t99004 : CertTree := (.branch false t137522 [(2,t137523),(4,t137524),(7,t137525)])
theorem t99004_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,8,0,10,7,2] [] [] t99004 = true := by
  dsimp only [t99004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137522_ok,t137523_ok,t137524_ok,t137525_ok]
  decide +kernel
def t99003 : CertTree := (.branch false t137518 [(2,t137519),(4,t137520),(8,t137521)])
theorem t99003_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,8,10,0,7,2] [] [] t99003 = true := by
  dsimp only [t99003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137518_ok,t137519_ok,t137520_ok,t137521_ok]
  decide +kernel
def t99002 : CertTree := (.branch false t137514 [(2,t137515),(7,t137516),(8,t137517)])
theorem t99002_ok : checkTreeNode 12 85 11 [1,5,0,3,10,4,8,0,0,7,2] [] [] t99002 = true := by
  dsimp only [t99002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137514_ok,t137515_ok,t137516_ok,t137517_ok]
  decide +kernel
def t99001 : CertTree := (.dual 8 [(1,p 0xbaa420e21061a3148),(1,p 0xba2420e21061a3148)] [])
theorem t99001_ok : checkTreeNode 12 85 11 [1,5,10,3,0,4,8,0,0,7,2] [] [] t99001 = true := by
  decide +kernel
def t99000 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t99000_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,8,0,0,7,2] [10] [] t99000 = true := by
  decide +kernel
def t98999 : CertTree := (.advance 3 5 t137513)
theorem t98999_ok : checkTreeNode 12 85 11 [1,5,0,3,8,4,0,0,10,7,2] [] [] t98999 = true := by
  dsimp only [t98999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137513_ok]
  decide +kernel
def t98998 : CertTree := (.dual 9998 [(833,p 0x5cb4a0992730839441c834618830c2),(1667,p 0x94a439ce),(1667,p 0x4a52)] [])
theorem t98998_ok : checkTreeNode 12 85 11 [1,5,0,3,8,4,0,10,0,7,2] [] [] t98998 = true := by
  decide +kernel
def t98997 : CertTree := (.dual 10003 [(1429,p 0x174c841c420c2c418820c2),(4285,p 0x264210)] [])
theorem t98997_ok : checkTreeNode 12 85 11 [1,5,0,3,8,4,10,0,0,7,2] [] [] t98997 = true := by
  decide +kernel
def t98996 : CertTree := (.conflictDup 1 3 3 6)
theorem t98996_ok : checkTreeNode 12 85 11 [1,5,10,3,8,4,0,0,0,7,2] [] [] t98996 = true := by
  decide +kernel
def t98995 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t98995_ok : checkTreeNode 12 85 11 [1,5,0,3,8,4,0,0,0,7,2] [10] [] t98995 = true := by
  decide +kernel
def t98994 : CertTree := (.branch false t137509 [(2,t137510),(4,t137511),(6,t137512)])
theorem t98994_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,0,9,7,8,2] [] [] t98994 = true := by
  dsimp only [t98994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137509_ok,t137510_ok,t137511_ok,t137512_ok]
  decide +kernel
def t98993 : CertTree := (.branch false t137505 [(2,t137506),(4,t137507),(7,t137508)])
theorem t98993_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,9,0,7,8,2] [] [] t98993 = true := by
  dsimp only [t98993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137505_ok,t137506_ok,t137507_ok,t137508_ok]
  decide +kernel
def t98992 : CertTree := (.branch false t137501 [(2,t137502),(6,t137503),(7,t137504)])
theorem t98992_ok : checkTreeNode 12 85 11 [1,5,0,3,9,4,0,0,7,8,2] [] [] t98992 = true := by
  dsimp only [t98992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137501_ok,t137502_ok,t137503_ok,t137504_ok]
  decide +kernel
def t98991 : CertTree := (.conflictDup 6 8 8 11)
theorem t98991_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,10,8,7,9,2] [] [] t98991 = true := by
  decide +kernel
def t98990 : CertTree := (.advance 9 11 t137500)
theorem t98990_ok : checkTreeNode 12 85 11 [1,5,0,3,10,4,0,8,7,9,2] [] [] t98990 = true := by
  dsimp only [t98990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137500_ok]
  decide +kernel
def t98989 : CertTree := (.conflictDup 1 4 8 11)
theorem t98989_ok : checkTreeNode 12 85 11 [1,5,10,3,0,4,0,8,7,9,2] [] [] t98989 = true := by
  decide +kernel
def t98988 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98988_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,0,8,7,9,2] [10] [] t98988 = true := by
  decide +kernel
def t98987 : CertTree := (.conflictDup 3 5 9 11)
theorem t98987_ok : checkTreeNode 12 85 11 [1,5,0,3,9,4,0,8,7,10,2] [] [] t98987 = true := by
  decide +kernel
def t98986 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t98986_ok : checkTreeNode 12 85 11 [1,5,0,3,9,4,10,8,7,0,2] [] [] t98986 = true := by
  decide +kernel
def t98985 : CertTree := (.conflictDup 1 3 7 9)
theorem t98985_ok : checkTreeNode 12 85 11 [1,5,10,3,9,4,0,8,7,0,2] [] [] t98985 = true := by
  decide +kernel
def t98984 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t98984_ok : checkTreeNode 12 85 11 [1,5,0,3,9,4,0,8,7,0,2] [10] [] t98984 = true := by
  decide +kernel
def t98983 : CertTree := (.conflictDup 6 8 8 11)
theorem t98983_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,8,10,7,9,2] [] [] t98983 = true := by
  decide +kernel
def t98982 : CertTree := (.advance 9 11 t137499)
theorem t98982_ok : checkTreeNode 12 85 11 [1,5,0,3,10,4,8,0,7,9,2] [] [] t98982 = true := by
  dsimp only [t98982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137499_ok]
  decide +kernel
def t98981 : CertTree := (.conflictDup 1 4 8 11)
theorem t98981_ok : checkTreeNode 12 85 11 [1,5,10,3,0,4,8,0,7,9,2] [] [] t98981 = true := by
  decide +kernel
def t98980 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t98980_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,8,0,7,9,2] [10] [] t98980 = true := by
  decide +kernel
def t98979 : CertTree := (.conflictDup 4 6 9 11)
theorem t98979_ok : checkTreeNode 12 85 11 [1,5,0,3,8,4,0,9,7,10,2] [] [] t98979 = true := by
  decide +kernel
def t98978 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t98978_ok : checkTreeNode 12 85 11 [1,5,0,3,8,4,10,9,7,0,2] [] [] t98978 = true := by
  decide +kernel
def t98977 : CertTree := (.conflictDup 0 3 7 9)
theorem t98977_ok : checkTreeNode 12 85 11 [1,5,10,3,8,4,0,9,7,0,2] [] [] t98977 = true := by
  decide +kernel
def t98976 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t98976_ok : checkTreeNode 12 85 11 [1,5,0,3,8,4,0,9,7,0,2] [10] [] t98976 = true := by
  decide +kernel
def t98975 : CertTree := (.branch false t137495 [(2,t137496),(4,t137497),(6,t137498)])
theorem t98975_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,0,7,9,8,2] [] [] t98975 = true := by
  dsimp only [t98975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137495_ok,t137496_ok,t137497_ok,t137498_ok]
  decide +kernel
def t98974 : CertTree := (.branch false t137491 [(2,t137492),(4,t137493),(8,t137494)])
theorem t98974_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,9,7,0,8,2] [] [] t98974 = true := by
  dsimp only [t98974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137491_ok,t137492_ok,t137493_ok,t137494_ok]
  decide +kernel
def t98973 : CertTree := (.branch false t137487 [(2,t137488),(6,t137489),(8,t137490)])
theorem t98973_ok : checkTreeNode 12 85 11 [1,5,0,3,9,4,0,7,0,8,2] [] [] t98973 = true := by
  dsimp only [t98973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137487_ok,t137488_ok,t137489_ok,t137490_ok]
  decide +kernel
def t98972 : CertTree := (.conflictDup 6 8 8 10)
theorem t98972_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,10,7,8,9,2] [] [] t98972 = true := by
  decide +kernel
def t98971 : CertTree := (.conflictDup 3 6 8 10)
theorem t98971_ok : checkTreeNode 12 85 11 [1,5,0,3,10,4,0,7,8,9,2] [] [] t98971 = true := by
  decide +kernel
def t98970 : CertTree := (.conflictDup 0 4 8 11)
theorem t98970_ok : checkTreeNode 12 85 11 [1,5,10,3,0,4,0,7,8,9,2] [] [] t98970 = true := by
  decide +kernel
def t98969 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98969_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,0,7,8,9,2] [10] [] t98969 = true := by
  decide +kernel
def t98968 : CertTree := (.conflictDup 3 5 9 11)
theorem t98968_ok : checkTreeNode 12 85 11 [1,5,0,3,9,4,0,7,8,10,2] [] [] t98968 = true := by
  decide +kernel
def t98967 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t98967_ok : checkTreeNode 12 85 11 [1,5,0,3,9,4,10,7,8,0,2] [] [] t98967 = true := by
  decide +kernel
def t98966 : CertTree := (.conflictDup 1 3 7 9)
theorem t98966_ok : checkTreeNode 12 85 11 [1,5,10,3,9,4,0,7,8,0,2] [] [] t98966 = true := by
  decide +kernel
def t98965 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t98965_ok : checkTreeNode 12 85 11 [1,5,0,3,9,4,0,7,8,0,2] [10] [] t98965 = true := by
  decide +kernel
def t98964 : CertTree := (.conflictDup 5 8 8 10)
theorem t98964_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,8,7,10,9,2] [] [] t98964 = true := by
  decide +kernel
def t98963 : CertTree := (.dual 9997 [(333,p 0xb96940b49c4a4c34518828c2),(667,p 0x5cb4a04a4e2c418820c2),(333,p 0x2e5a5024418820c2)] [])
theorem t98963_ok : checkTreeNode 12 85 11 [1,5,0,3,10,4,8,7,0,9,2] [] [] t98963 = true := by
  decide +kernel
def t98962 : CertTree := (.conflictDup 1 3 6 8)
theorem t98962_ok : checkTreeNode 12 85 11 [1,5,10,3,0,4,8,7,0,9,2] [] [] t98962 = true := by
  decide +kernel
def t98961 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t98961_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,8,7,0,9,2] [10] [] t98961 = true := by
  decide +kernel
def t98960 : CertTree := (.advance 5 7 t137486)
theorem t98960_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,7,0,9,8,2] [] [] t98960 = true := by
  dsimp only [t98960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137486_ok]
  decide +kernel
def t98959 : CertTree := (.advance 5 7 t137485)
theorem t98959_ok : checkTreeNode 12 85 11 [1,5,0,3,0,4,7,9,0,8,2] [] [] t98959 = true := by
  dsimp only [t98959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137485_ok]
  decide +kernel
def t61060 : CertTree := (.branch false t99010 [(2,t99011),(4,t99012),(6,t99013),(7,t99014)])
theorem t61060_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,0,0,8,7,2] [] [] t61060 = true := by
  dsimp only [t61060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99010_ok,t99011_ok,t99012_ok,t99013_ok,t99014_ok]
  decide +kernel
def t61059 : CertTree := (.branch false t99005 [(2,t99006),(4,t99007),(6,t99008),(8,t99009)])
theorem t61059_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,0,8,0,7,2] [] [] t61059 = true := by
  dsimp only [t61059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99005_ok,t99006_ok,t99007_ok,t99008_ok,t99009_ok]
  decide +kernel
def t61058 : CertTree := (.branch false t99000 [(2,t99001),(4,t99002),(7,t99003),(8,t99004)])
theorem t61058_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,8,0,0,7,2] [] [] t61058 = true := by
  dsimp only [t61058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99000_ok,t99001_ok,t99002_ok,t99003_ok,t99004_ok]
  decide +kernel
def t61057 : CertTree := (.branch false t98995 [(2,t98996),(6,t98997),(7,t98998),(8,t98999)])
theorem t61057_ok : checkTreeNode 12 85 10 [1,5,0,3,8,4,0,0,0,7,2] [] [] t61057 = true := by
  dsimp only [t61057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98995_ok,t98996_ok,t98997_ok,t98998_ok,t98999_ok]
  decide +kernel
def t61056 : CertTree := (.advance 9 11 t98994)
theorem t61056_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,0,9,7,8,2] [] [] t61056 = true := by
  dsimp only [t61056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98994_ok]
  decide +kernel
def t61055 : CertTree := (.advance 9 11 t98993)
theorem t61055_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,9,0,7,8,2] [] [] t61055 = true := by
  dsimp only [t61055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98993_ok]
  decide +kernel
def t61054 : CertTree := (.advance 9 11 t98992)
theorem t61054_ok : checkTreeNode 12 85 10 [1,5,0,3,9,4,0,0,7,8,2] [] [] t61054 = true := by
  dsimp only [t61054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98992_ok]
  decide +kernel
def t61053 : CertTree := (.conflictDup 1 4 8 11)
theorem t61053_ok : checkTreeNode 12 85 10 [1,5,9,3,0,4,0,0,7,8,2] [] [] t61053 = true := by
  decide +kernel
def t61052 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t61052_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,0,0,7,8,2] [9] [] t61052 = true := by
  decide +kernel
def t61051 : CertTree := (.branch false t98988 [(2,t98989),(4,t98990),(6,t98991)])
theorem t61051_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,0,8,7,9,2] [] [] t61051 = true := by
  dsimp only [t61051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98988_ok,t98989_ok,t98990_ok,t98991_ok]
  decide +kernel
def t61050 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61050_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,9,8,7,0,2] [] [] t61050 = true := by
  decide +kernel
def t61049 : CertTree := (.branch false t98984 [(2,t98985),(6,t98986),(9,t98987)])
theorem t61049_ok : checkTreeNode 12 85 10 [1,5,0,3,9,4,0,8,7,0,2] [] [] t61049 = true := by
  dsimp only [t61049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98984_ok,t98985_ok,t98986_ok,t98987_ok]
  decide +kernel
def t61048 : CertTree := (.conflictDup 0 3 7 9)
theorem t61048_ok : checkTreeNode 12 85 10 [1,5,9,3,0,4,0,8,7,0,2] [] [] t61048 = true := by
  decide +kernel
def t61047 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t61047_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,0,8,7,0,2] [9] [] t61047 = true := by
  decide +kernel
def t61046 : CertTree := (.branch false t98980 [(2,t98981),(4,t98982),(7,t98983)])
theorem t61046_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,8,0,7,9,2] [] [] t61046 = true := by
  dsimp only [t61046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98980_ok,t98981_ok,t98982_ok,t98983_ok]
  decide +kernel
def t61045 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61045_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,8,9,7,0,2] [] [] t61045 = true := by
  decide +kernel
def t61044 : CertTree := (.conflictDup 3 5 5 7)
theorem t61044_ok : checkTreeNode 12 85 10 [1,5,0,3,9,4,8,0,7,0,2] [] [] t61044 = true := by
  decide +kernel
def t61043 : CertTree := (.conflictDup 2 4 5 7)
theorem t61043_ok : checkTreeNode 12 85 10 [1,5,9,3,0,4,8,0,7,0,2] [] [] t61043 = true := by
  decide +kernel
def t61042 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t61042_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,8,0,7,0,2] [9] [] t61042 = true := by
  decide +kernel
def t61041 : CertTree := (.conflictDup 3 5 9 11)
theorem t61041_ok : checkTreeNode 12 85 10 [1,5,0,3,8,4,0,0,7,9,2] [] [] t61041 = true := by
  decide +kernel
def t61040 : CertTree := (.branch false t98976 [(2,t98977),(6,t98978),(9,t98979)])
theorem t61040_ok : checkTreeNode 12 85 10 [1,5,0,3,8,4,0,9,7,0,2] [] [] t61040 = true := by
  dsimp only [t61040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98976_ok,t98977_ok,t98978_ok,t98979_ok]
  decide +kernel
def t61039 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x2e5a924c841c420c2c418820c2),(1731,p 0x5a94)] [])
theorem t61039_ok : checkTreeNode 12 85 10 [1,5,0,3,8,4,9,0,7,0,2] [] [] t61039 = true := by
  decide +kernel
def t61038 : CertTree := (.conflictDup 2 4 4 6)
theorem t61038_ok : checkTreeNode 12 85 10 [1,5,9,3,8,4,0,0,7,0,2] [] [] t61038 = true := by
  decide +kernel
def t61037 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t61037_ok : checkTreeNode 12 85 10 [1,5,0,3,8,4,0,0,7,0,2] [9] [] t61037 = true := by
  decide +kernel
def t61036 : CertTree := (.advance 9 11 t98975)
theorem t61036_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,0,7,9,8,2] [] [] t61036 = true := by
  dsimp only [t61036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98975_ok]
  decide +kernel
def t61035 : CertTree := (.advance 9 11 t98974)
theorem t61035_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,9,7,0,8,2] [] [] t61035 = true := by
  dsimp only [t61035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98974_ok]
  decide +kernel
def t61034 : CertTree := (.advance 9 11 t98973)
theorem t61034_ok : checkTreeNode 12 85 10 [1,5,0,3,9,4,0,7,0,8,2] [] [] t61034 = true := by
  dsimp only [t61034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98973_ok]
  decide +kernel
def t61033 : CertTree := (.dual 10000 [(1429,p 0xb92941120e61a3148),(1428,p 0xa9294111ce61a2948)] [])
theorem t61033_ok : checkTreeNode 12 85 10 [1,5,9,3,0,4,0,7,0,8,2] [] [] t61033 = true := by
  decide +kernel
def t61032 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t61032_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,0,7,0,8,2] [9] [] t61032 = true := by
  decide +kernel
def t61031 : CertTree := (.branch false t98969 [(2,t98970),(4,t98971),(6,t98972)])
theorem t61031_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,0,7,8,9,2] [] [] t61031 = true := by
  dsimp only [t61031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98969_ok,t98970_ok,t98971_ok,t98972_ok]
  decide +kernel
def t61030 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61030_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,9,7,8,0,2] [] [] t61030 = true := by
  decide +kernel
def t61029 : CertTree := (.branch false t98965 [(2,t98966),(6,t98967),(9,t98968)])
theorem t61029_ok : checkTreeNode 12 85 10 [1,5,0,3,9,4,0,7,8,0,2] [] [] t61029 = true := by
  dsimp only [t61029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98965_ok,t98966_ok,t98967_ok,t98968_ok]
  decide +kernel
def t61028 : CertTree := (.conflictDup 0 3 7 9)
theorem t61028_ok : checkTreeNode 12 85 10 [1,5,9,3,0,4,0,7,8,0,2] [] [] t61028 = true := by
  decide +kernel
def t61027 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t61027_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,0,7,8,0,2] [9] [] t61027 = true := by
  decide +kernel
def t61026 : CertTree := (.branch false t98961 [(2,t98962),(4,t98963),(8,t98964)])
theorem t61026_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,8,7,0,9,2] [] [] t61026 = true := by
  dsimp only [t61026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98961_ok,t98962_ok,t98963_ok,t98964_ok]
  decide +kernel
def t61025 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61025_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,8,7,9,0,2] [] [] t61025 = true := by
  decide +kernel
def t61024 : CertTree := (.conflictDup 3 5 5 7)
theorem t61024_ok : checkTreeNode 12 85 10 [1,5,0,3,9,4,8,7,0,0,2] [] [] t61024 = true := by
  decide +kernel
def t61023 : CertTree := (.conflictDup 0 3 6 8)
theorem t61023_ok : checkTreeNode 12 85 10 [1,5,9,3,0,4,8,7,0,0,2] [] [] t61023 = true := by
  decide +kernel
def t61022 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t61022_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,8,7,0,0,2] [9] [] t61022 = true := by
  decide +kernel
def t61021 : CertTree := (.advance 9 11 t98960)
theorem t61021_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,7,0,9,8,2] [] [] t61021 = true := by
  dsimp only [t61021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98960_ok]
  decide +kernel
def t61020 : CertTree := (.advance 9 11 t98959)
theorem t61020_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,7,9,0,8,2] [] [] t61020 = true := by
  dsimp only [t61020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98959_ok]
  decide +kernel
def t61019 : CertTree := (.dual 9998 [(833,p 0x2eb928388418420a34618830c2),(3334,p 0x264210),(833,p 0x4a52)] [])
theorem t61019_ok : checkTreeNode 12 85 10 [1,5,0,3,9,4,7,0,0,8,2] [] [] t61019 = true := by
  decide +kernel
def t61018 : CertTree := (.dual 3 [(1,p 0xba2420e21061a2948)] [])
theorem t61018_ok : checkTreeNode 12 85 10 [1,5,9,3,0,4,7,0,0,8,2] [] [] t61018 = true := by
  decide +kernel
def t61017 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t61017_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,7,0,0,8,2] [9] [] t61017 = true := by
  decide +kernel
def t61016 : CertTree := (.conflictDup 5 7 9 11)
theorem t61016_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,7,0,8,9,2] [] [] t61016 = true := by
  decide +kernel
def t61015 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61015_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,7,9,8,0,2] [] [] t61015 = true := by
  decide +kernel
def t61014 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x2e5a924c841c420c2c418820c2),(1731,p 0x5a94)] [])
theorem t61014_ok : checkTreeNode 12 85 10 [1,5,0,3,9,4,7,0,8,0,2] [] [] t61014 = true := by
  decide +kernel
def t61013 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t61013_ok : checkTreeNode 12 85 10 [1,5,9,3,0,4,7,0,8,0,2] [] [] t61013 = true := by
  decide +kernel
def t61012 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t61012_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,7,0,8,0,2] [9] [] t61012 = true := by
  decide +kernel
def t61011 : CertTree := (.conflictDup 5 7 9 11)
theorem t61011_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,7,8,0,9,2] [] [] t61011 = true := by
  decide +kernel
def t61010 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61010_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,7,8,9,0,2] [] [] t61010 = true := by
  decide +kernel
def t61009 : CertTree := (.dual 9998 [(769,p 0x5d72d2816938b4984a4a3c618830c2),(1154,p 0x5a94)] [])
theorem t61009_ok : checkTreeNode 12 85 10 [1,5,0,3,9,4,7,8,0,0,2] [] [] t61009 = true := by
  decide +kernel
def t61008 : CertTree := (.conflictDup 0 3 6 8)
theorem t61008_ok : checkTreeNode 12 85 10 [1,5,9,3,0,4,7,8,0,0,2] [] [] t61008 = true := by
  decide +kernel
def t61007 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t61007_ok : checkTreeNode 12 85 10 [1,5,0,3,0,4,7,8,0,0,2] [9] [] t61007 = true := by
  decide +kernel
def t32385 : CertTree := (.advance 9 11 t61060)
theorem t32385_ok : checkTreeNode 12 85 9 [1,5,0,3,0,4,0,0,8,7,2] [] [] t32385 = true := by
  dsimp only [t32385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61060_ok]
  decide +kernel
def t32384 : CertTree := (.advance 9 11 t61059)
theorem t32384_ok : checkTreeNode 12 85 9 [1,5,0,3,0,4,0,8,0,7,2] [] [] t32384 = true := by
  dsimp only [t32384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61059_ok]
  decide +kernel
def t32383 : CertTree := (.advance 9 11 t61058)
theorem t32383_ok : checkTreeNode 12 85 9 [1,5,0,3,0,4,8,0,0,7,2] [] [] t32383 = true := by
  dsimp only [t32383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61058_ok]
  decide +kernel
def t32382 : CertTree := (.advance 9 11 t61057)
theorem t32382_ok : checkTreeNode 12 85 9 [1,5,0,3,8,4,0,0,0,7,2] [] [] t32382 = true := by
  dsimp only [t32382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61057_ok]
  decide +kernel
def t32381 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t32381_ok : checkTreeNode 12 85 9 [1,5,8,3,0,4,0,0,0,7,2] [] [] t32381 = true := by
  decide +kernel
def t32380 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t32380_ok : checkTreeNode 12 85 9 [1,5,0,3,0,4,0,0,0,7,2] [8] [] t32380 = true := by
  decide +kernel
def t32379 : CertTree := (.branch false t61052 [(2,t61053),(4,t61054),(6,t61055),(7,t61056)])
theorem t32379_ok : checkTreeNode 12 85 9 [1,5,0,3,0,4,0,0,7,8,2] [] [] t32379 = true := by
  dsimp only [t32379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61052_ok,t61053_ok,t61054_ok,t61055_ok,t61056_ok]
  decide +kernel
def t32378 : CertTree := (.branch false t61047 [(2,t61048),(4,t61049),(6,t61050),(9,t61051)])
theorem t32378_ok : checkTreeNode 12 85 9 [1,5,0,3,0,4,0,8,7,0,2] [] [] t32378 = true := by
  dsimp only [t32378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61047_ok,t61048_ok,t61049_ok,t61050_ok,t61051_ok]
  decide +kernel
def t32377 : CertTree := (.branch false t61042 [(2,t61043),(4,t61044),(7,t61045),(9,t61046)])
theorem t32377_ok : checkTreeNode 12 85 9 [1,5,0,3,0,4,8,0,7,0,2] [] [] t32377 = true := by
  dsimp only [t32377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61042_ok,t61043_ok,t61044_ok,t61045_ok,t61046_ok]
  decide +kernel
def t32376 : CertTree := (.branch false t61037 [(2,t61038),(6,t61039),(7,t61040),(9,t61041)])
theorem t32376_ok : checkTreeNode 12 85 9 [1,5,0,3,8,4,0,0,7,0,2] [] [] t32376 = true := by
  dsimp only [t32376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61037_ok,t61038_ok,t61039_ok,t61040_ok,t61041_ok]
  decide +kernel
def t32375 : CertTree := (.dual 10000 [(714,p 0x172d492e992730f18a40a51852882942),(1429,p 0x2e5a924d11ce61a2948)] [])
theorem t32375_ok : checkTreeNode 12 85 9 [1,5,8,3,0,4,0,0,7,0,2] [] [] t32375 = true := by
  decide +kernel
def t32374 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t32374_ok : checkTreeNode 12 85 9 [1,5,0,3,0,4,0,0,7,0,2] [8] [] t32374 = true := by
  decide +kernel
def t32373 : CertTree := (.branch false t61032 [(2,t61033),(4,t61034),(6,t61035),(8,t61036)])
theorem t32373_ok : checkTreeNode 12 85 9 [1,5,0,3,0,4,0,7,0,8,2] [] [] t32373 = true := by
  dsimp only [t32373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61032_ok,t61033_ok,t61034_ok,t61035_ok,t61036_ok]
  decide +kernel
def t32372 : CertTree := (.branch false t61027 [(2,t61028),(4,t61029),(6,t61030),(9,t61031)])
theorem t32372_ok : checkTreeNode 12 85 9 [1,5,0,3,0,4,0,7,8,0,2] [] [] t32372 = true := by
  dsimp only [t32372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61027_ok,t61028_ok,t61029_ok,t61030_ok,t61031_ok]
  decide +kernel
def t32371 : CertTree := (.branch false t61022 [(2,t61023),(4,t61024),(8,t61025),(9,t61026)])
theorem t32371_ok : checkTreeNode 12 85 9 [1,5,0,3,0,4,8,7,0,0,2] [] [] t32371 = true := by
  dsimp only [t32371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61022_ok,t61023_ok,t61024_ok,t61025_ok,t61026_ok]
  decide +kernel
def t32370 : CertTree := (.dual 9999 [(833,p 0x175cb4a0a92730839441c834618830c2),(834,p 0x5c94a439ce),(1250,p 0x2e4a52)] [])
theorem t32370_ok : checkTreeNode 12 85 9 [1,5,0,3,8,4,0,7,0,0,2] [] [] t32370 = true := by
  decide +kernel
def t32369 : CertTree := (.dual 10000 [(238,p 0x175cb4a0990730f18a40c51862883142),(952,p 0x2eb92941120e61a2948),(477,p 0x2ea92941120e61a2948),(952,p 0x2ea9294111ce61a2948),(238,p 0x5c94a4294a)] [])
theorem t32369_ok : checkTreeNode 12 85 9 [1,5,8,3,0,4,0,7,0,0,2] [] [] t32369 = true := by
  decide +kernel
def t32368 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t32368_ok : checkTreeNode 12 85 9 [1,5,0,3,0,4,0,7,0,0,2] [8] [] t32368 = true := by
  decide +kernel
def t32367 : CertTree := (.branch false t61017 [(2,t61018),(4,t61019),(7,t61020),(8,t61021)])
theorem t32367_ok : checkTreeNode 12 85 9 [1,5,0,3,0,4,7,0,0,8,2] [] [] t32367 = true := by
  dsimp only [t32367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61017_ok,t61018_ok,t61019_ok,t61020_ok,t61021_ok]
  decide +kernel
def t32366 : CertTree := (.branch false t61012 [(2,t61013),(4,t61014),(7,t61015),(9,t61016)])
theorem t32366_ok : checkTreeNode 12 85 9 [1,5,0,3,0,4,7,0,8,0,2] [] [] t32366 = true := by
  dsimp only [t32366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61012_ok,t61013_ok,t61014_ok,t61015_ok,t61016_ok]
  decide +kernel
def t32365 : CertTree := (.branch false t61007 [(2,t61008),(4,t61009),(8,t61010),(9,t61011)])
theorem t32365_ok : checkTreeNode 12 85 9 [1,5,0,3,0,4,7,8,0,0,2] [] [] t32365 = true := by
  dsimp only [t32365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61007_ok,t61008_ok,t61009_ok,t61010_ok,t61011_ok]
  decide +kernel
def t32364 : CertTree := (.conflictDup 3 5 5 7)
theorem t32364_ok : checkTreeNode 12 85 9 [1,5,0,3,8,4,7,0,0,0,2] [] [] t32364 = true := by
  decide +kernel
def t32363 : CertTree := (.conflictDup 2 4 5 7)
theorem t32363_ok : checkTreeNode 12 85 9 [1,5,8,3,0,4,7,0,0,0,2] [] [] t32363 = true := by
  decide +kernel
def t32362 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t32362_ok : checkTreeNode 12 85 9 [1,5,0,3,0,4,7,0,0,0,2] [8] [] t32362 = true := by
  decide +kernel
def t16195 : CertTree := (.branch false t32380 [(2,t32381),(4,t32382),(6,t32383),(7,t32384),(8,t32385)])
theorem t16195_ok : checkTreeNode 12 85 8 [1,5,0,3,0,4,0,0,0,7,2] [] [] t16195 = true := by
  dsimp only [t16195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32380_ok,t32381_ok,t32382_ok,t32383_ok,t32384_ok,t32385_ok]
  decide +kernel
def t16194 : CertTree := (.branch false t32374 [(2,t32375),(4,t32376),(6,t32377),(7,t32378),(9,t32379)])
theorem t16194_ok : checkTreeNode 12 85 8 [1,5,0,3,0,4,0,0,7,0,2] [] [] t16194 = true := by
  dsimp only [t16194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32374_ok,t32375_ok,t32376_ok,t32377_ok,t32378_ok,t32379_ok]
  decide +kernel
def t16193 : CertTree := (.branch false t32368 [(2,t32369),(4,t32370),(6,t32371),(8,t32372),(9,t32373)])
theorem t16193_ok : checkTreeNode 12 85 8 [1,5,0,3,0,4,0,7,0,0,2] [] [] t16193 = true := by
  dsimp only [t16193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32368_ok,t32369_ok,t32370_ok,t32371_ok,t32372_ok,t32373_ok]
  decide +kernel
def t16192 : CertTree := (.branch false t32362 [(2,t32363),(4,t32364),(7,t32365),(8,t32366),(9,t32367)])
theorem t16192_ok : checkTreeNode 12 85 8 [1,5,0,3,0,4,7,0,0,0,2] [] [] t16192 = true := by
  dsimp only [t16192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32362_ok,t32363_ok,t32364_ok,t32365_ok,t32366_ok,t32367_ok]
  decide +kernel
def t16191 : CertTree := (.dual 10001 [(455,p 0x2ebae992730839441c834618830c2),(454,p 0x2ebae990730739439c834518828c2),(2273,p 0x2e9a239ce)] [])
theorem t16191_ok : checkTreeNode 12 85 8 [1,5,0,3,7,4,0,0,0,0,2] [] [] t16191 = true := by
  decide +kernel
def t16190 : CertTree := (.dual 8 [(1,p 0xbae9a641cc3462902946),(1,p 0x5d74511ce61a2948)] [])
theorem t16190_ok : checkTreeNode 12 85 8 [1,5,7,3,0,4,0,0,0,0,2] [] [] t16190 = true := by
  decide +kernel
def t16189 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t16189_ok : checkTreeNode 12 85 8 [1,5,0,3,0,4,0,0,0,0,2] [7] [] t16189 = true := by
  decide +kernel
def t7468 : CertTree := (.conflictDup 2 4 9 11)
theorem t7468_ok : checkTreeNode 12 85 7 [1,0,5,3,0,4,0,0,0,6,2] [] [] t7468 = true := by
  decide +kernel
def t7467 : CertTree := (.dual 10002 [(682,p 0x2e5a925d324e61e314818a3122082),(682,p 0x2e5a9255320e61e314818a3122082),(454,p 0x5cb52489e39cc14a50e1882),(227,p 0xb52839ce)] [])
theorem t7467_ok : checkTreeNode 12 85 7 [1,0,5,3,0,4,0,0,6,0,2] [] [] t7467 = true := by
  decide +kernel
def t7466 : CertTree := (.dual 10005 [(31,p 0x2eb9694172ce622414820a31a3082),(1227,p 0x2eb96941320e61e314818a3122082),(184,p 0x2eb92941120e61a314814a3122082),(306,p 0xb9294911ce60e1882),(491,p 0xb52839ce)] [])
theorem t7466_ok : checkTreeNode 12 85 7 [1,0,5,3,0,4,0,6,0,0,2] [] [] t7466 = true := by
  decide +kernel
def t7465 : CertTree := (.dual 10002 [(882,p 0x2ebae4a0e25061e394818a3122082),(589,p 0x2eba6420e21061a314814a3122082),(588,p 0x5d321080a1082)] [])
theorem t7465_ok : checkTreeNode 12 85 7 [1,0,5,3,0,4,6,0,0,0,2] [] [] t7465 = true := by
  decide +kernel
def t7464 : CertTree := (.dual 48 [(2,p 0x175d75c939841ca1ce4162882),(1,p 0xbaeba641cc1ce5122082),(2,p 0xbaeba241cc1ce5122082),(3,p 0x5d74511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t7464_ok : checkTreeNode 12 85 7 [1,0,5,3,6,4,0,0,0,0,2] [] [] t7464 = true := by
  decide +kernel
def t7463 : CertTree := (.dual 10000 [(64,p 0x2ebae990730f18a40c51852882942),(1019,p 0xbaeba641cc3c62902946),(63,p 0xbae9a641cc3c62902946),(128,p 0x5d74d120e61e2948),(382,p 0x5d74511ce61a2948),(382,p 0x5d344739c314a),(64,p 0x55344739c314a),(382,p 0x529444739c294a)] [])
theorem t7463_ok : checkTreeNode 12 85 7 [1,6,5,3,0,4,0,0,0,0,2] [] [] t7463 = true := by
  decide +kernel
def t7462 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394818a3162882),(1,p 0x5d75d320e61e314814a3122082),(2,p 0x2ebae890730f18a4122082),(3,p 0x2eba288e730d14a40e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t7462_ok : checkTreeNode 12 85 7 [1,0,5,3,0,4,0,0,0,0,2] [6] [] t7462 = true := by
  decide +kernel
def t7461 : CertTree := (.branch false t16189 [(2,t16190),(4,t16191),(6,t16192),(7,t16193),(8,t16194),(9,t16195)])
theorem t7461_ok : checkTreeNode 12 85 7 [1,5,0,3,0,4,0,0,0,0,2] [] [] t7461 = true := by
  dsimp only [t7461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16189_ok,t16190_ok,t16191_ok,t16192_ok,t16193_ok,t16194_ok,t16195_ok]
  decide +kernel
def t2916 : CertTree := (.dual 9999 [(279,p 0x5d75d728e612728939079e3882),(199,p 0x5d75d724e610728839069a3082),(20,p 0x5d75d324e610728839069a3082),(199,p 0x5d75d324e61072873906962882),(598,p 0x5d744739c48a1082),(836,p 0x5d321080a1082)] [])
theorem t2916_ok : checkTreeNode 12 85 6 [1,0,0,3,5,4,0,0,0,0,2] [] [] t2916 = true := by
  decide +kernel
def t2915 : CertTree := (.branch false t7462 [(1,t7463),(4,t7464),(6,t7465),(7,t7466),(8,t7467),(9,t7468)])
theorem t2915_ok : checkTreeNode 12 85 6 [1,0,5,3,0,4,0,0,0,0,2] [] [] t2915 = true := by
  dsimp only [t2915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7462_ok,t7463_ok,t7464_ok,t7465_ok,t7466_ok,t7467_ok,t7468_ok]
  decide +kernel
def t2914 : CertTree := (.advance 0 2 t7461)
theorem t2914_ok : checkTreeNode 12 85 6 [1,5,0,3,0,4,0,0,0,0,2] [] [] t2914 = true := by
  dsimp only [t2914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7461_ok]
  decide +kernel
end Pure12L85
