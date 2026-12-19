import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205083 : CertTree := (.conflictDup 1 4 8 11)
theorem t205083_ok : checkTreeNode 12 85 15 [1,7,10,3,9,0,5,11,14,4,2] [] [] t205083 = true := by
  decide +kernel
def t205082 : CertTree := (.conflictDup 0 5 5 8)
theorem t205082_ok : checkTreeNode 12 85 15 [1,7,10,3,9,14,5,11,0,4,2] [] [] t205082 = true := by
  decide +kernel
def t205081 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t205081_ok : checkTreeNode 12 85 15 [1,7,10,3,9,0,5,11,0,4,2] [14] [] t205081 = true := by
  decide +kernel
def t204955 : CertTree := (.conflictDup 5 7 7 11)
theorem t204955_ok : checkTreeNode 12 85 15 [1,4,0,3,9,14,11,10,7,6,2] [] [] t204955 = true := by
  decide +kernel
def t204954 : CertTree := (.conflictDup 2 4 7 9)
theorem t204954_ok : checkTreeNode 12 85 15 [1,4,14,3,9,0,11,10,7,6,2] [] [] t204954 = true := by
  decide +kernel
def t204953 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204953_ok : checkTreeNode 12 85 15 [1,4,0,3,9,0,11,10,7,6,2] [14] [] t204953 = true := by
  decide +kernel
def t204952 : CertTree := (.conflictDup 3 6 7 11)
theorem t204952_ok : checkTreeNode 12 85 15 [1,4,0,3,9,14,10,11,7,6,2] [] [] t204952 = true := by
  decide +kernel
def t204951 : CertTree := (.conflictDup 2 5 7 11)
theorem t204951_ok : checkTreeNode 12 85 15 [1,4,14,3,9,0,10,11,7,6,2] [] [] t204951 = true := by
  decide +kernel
def t204950 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204950_ok : checkTreeNode 12 85 15 [1,4,0,3,9,0,10,11,7,6,2] [14] [] t204950 = true := by
  decide +kernel
def t204949 : CertTree := (.conflictDup 5 7 7 9)
theorem t204949_ok : checkTreeNode 12 85 15 [1,4,0,3,9,11,10,14,7,6,2] [] [] t204949 = true := by
  decide +kernel
def t204948 : CertTree := (.conflictDup 1 4 5 7)
theorem t204948_ok : checkTreeNode 12 85 15 [1,4,14,3,9,11,10,0,7,6,2] [] [] t204948 = true := by
  decide +kernel
def t204947 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204947_ok : checkTreeNode 12 85 15 [1,4,0,3,9,11,10,0,7,6,2] [14] [] t204947 = true := by
  decide +kernel
def t204946 : CertTree := (.conflictDup 5 7 7 10)
theorem t204946_ok : checkTreeNode 12 85 15 [1,4,0,3,9,10,14,11,7,6,2] [] [] t204946 = true := by
  decide +kernel
def t204945 : CertTree := (.conflictDup 2 5 7 11)
theorem t204945_ok : checkTreeNode 12 85 15 [1,4,14,3,9,10,0,11,7,6,2] [] [] t204945 = true := by
  decide +kernel
def t204944 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204944_ok : checkTreeNode 12 85 15 [1,4,0,3,9,10,0,11,7,6,2] [14] [] t204944 = true := by
  decide +kernel
def t204943 : CertTree := (.conflictDup 5 7 7 9)
theorem t204943_ok : checkTreeNode 12 85 15 [1,4,0,3,9,10,11,14,7,6,2] [] [] t204943 = true := by
  decide +kernel
def t204942 : CertTree := (.conflictDup 1 4 5 7)
theorem t204942_ok : checkTreeNode 12 85 15 [1,4,14,3,9,10,11,0,7,6,2] [] [] t204942 = true := by
  decide +kernel
def t204941 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204941_ok : checkTreeNode 12 85 15 [1,4,0,3,9,10,11,0,7,6,2] [14] [] t204941 = true := by
  decide +kernel
def t194177 : CertTree := (.conflictDup 4 6 8 11)
theorem t194177_ok : checkTreeNode 12 85 14 [1,8,0,3,7,12,5,11,13,4,2] [] [] t194177 = true := by
  decide +kernel
def t194176 : CertTree := (.conflictDup 2 4 6 8)
theorem t194176_ok : checkTreeNode 12 85 14 [1,8,13,3,7,12,5,11,0,4,2] [] [] t194176 = true := by
  decide +kernel
def t194175 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194175_ok : checkTreeNode 12 85 14 [1,8,0,3,7,12,5,11,0,4,2] [13] [] t194175 = true := by
  decide +kernel
def t194174 : CertTree := (.conflictDup 1 5 7 11)
theorem t194174_ok : checkTreeNode 12 85 14 [1,8,12,3,7,0,5,11,13,4,2] [] [] t194174 = true := by
  decide +kernel
def t194173 : CertTree := (.conflictDup 1 3 4 6)
theorem t194173_ok : checkTreeNode 12 85 14 [1,8,12,3,7,13,5,11,0,4,2] [] [] t194173 = true := by
  decide +kernel
def t194172 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194172_ok : checkTreeNode 12 85 14 [1,8,12,3,7,0,5,11,0,4,2] [13] [] t194172 = true := by
  decide +kernel
def t194171 : CertTree := (.conflictDup 6 8 8 10)
theorem t194171_ok : checkTreeNode 12 85 14 [1,8,0,3,7,11,5,12,13,4,2] [] [] t194171 = true := by
  decide +kernel
def t194170 : CertTree := (.conflictDup 2 4 5 7)
theorem t194170_ok : checkTreeNode 12 85 14 [1,8,13,3,7,11,5,12,0,4,2] [] [] t194170 = true := by
  decide +kernel
def t194169 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194169_ok : checkTreeNode 12 85 14 [1,8,0,3,7,11,5,12,0,4,2] [13] [] t194169 = true := by
  decide +kernel
def t194168 : CertTree := (.conflictDup 3 6 7 9)
theorem t194168_ok : checkTreeNode 12 85 14 [1,7,0,3,9,11,5,10,13,4,2] [] [] t194168 = true := by
  decide +kernel
def t194167 : CertTree := (.conflictDup 2 4 5 7)
theorem t194167_ok : checkTreeNode 12 85 14 [1,7,13,3,9,11,5,10,0,4,2] [] [] t194167 = true := by
  decide +kernel
def t194166 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194166_ok : checkTreeNode 12 85 14 [1,7,0,3,9,11,5,10,0,4,2] [13] [] t194166 = true := by
  decide +kernel
def t194165 : CertTree := (.conflictDup 0 3 8 11)
theorem t194165_ok : checkTreeNode 12 85 14 [1,7,11,3,9,0,5,10,13,4,2] [] [] t194165 = true := by
  decide +kernel
def t194164 : CertTree := (.conflictDup 1 3 5 7)
theorem t194164_ok : checkTreeNode 12 85 14 [1,7,11,3,9,13,5,10,0,4,2] [] [] t194164 = true := by
  decide +kernel
def t194163 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194163_ok : checkTreeNode 12 85 14 [1,7,11,3,9,0,5,10,0,4,2] [13] [] t194163 = true := by
  decide +kernel
def t194162 : CertTree := (.conflictDup 4 6 8 11)
theorem t194162_ok : checkTreeNode 12 85 14 [1,7,0,3,9,10,5,11,13,4,2] [] [] t194162 = true := by
  decide +kernel
def t194161 : CertTree := (.conflictDup 2 4 6 8)
theorem t194161_ok : checkTreeNode 12 85 14 [1,7,13,3,9,10,5,11,0,4,2] [] [] t194161 = true := by
  decide +kernel
def t194160 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194160_ok : checkTreeNode 12 85 14 [1,7,0,3,9,10,5,11,0,4,2] [13] [] t194160 = true := by
  decide +kernel
def t194159 : CertTree := (.branch false t205081 [(5,t205082),(8,t205083)])
theorem t194159_ok : checkTreeNode 12 85 14 [1,7,10,3,9,0,5,11,0,4,2] [] [] t194159 = true := by
  dsimp only [t194159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205081_ok,t205082_ok,t205083_ok]
  decide +kernel
def t193952 : CertTree := (.branch false t204953 [(2,t204954),(5,t204955)])
theorem t193952_ok : checkTreeNode 12 85 14 [1,4,0,3,9,0,11,10,7,6,2] [] [] t193952 = true := by
  dsimp only [t193952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204953_ok,t204954_ok,t204955_ok]
  decide +kernel
def t193951 : CertTree := (.branch false t204950 [(2,t204951),(5,t204952)])
theorem t193951_ok : checkTreeNode 12 85 14 [1,4,0,3,9,0,10,11,7,6,2] [] [] t193951 = true := by
  dsimp only [t193951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204950_ok,t204951_ok,t204952_ok]
  decide +kernel
def t193950 : CertTree := (.branch false t204947 [(2,t204948),(7,t204949)])
theorem t193950_ok : checkTreeNode 12 85 14 [1,4,0,3,9,11,10,0,7,6,2] [] [] t193950 = true := by
  dsimp only [t193950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204947_ok,t204948_ok,t204949_ok]
  decide +kernel
def t193949 : CertTree := (.branch false t204944 [(2,t204945),(6,t204946)])
theorem t193949_ok : checkTreeNode 12 85 14 [1,4,0,3,9,10,0,11,7,6,2] [] [] t193949 = true := by
  dsimp only [t193949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204944_ok,t204945_ok,t204946_ok]
  decide +kernel
def t193948 : CertTree := (.branch false t204941 [(2,t204942),(7,t204943)])
theorem t193948_ok : checkTreeNode 12 85 14 [1,4,0,3,9,10,11,0,7,6,2] [] [] t193948 = true := by
  dsimp only [t193948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204941_ok,t204942_ok,t204943_ok]
  decide +kernel
def t172531 : CertTree := (.conflictDup 6 8 8 11)
theorem t172531_ok : checkTreeNode 12 85 13 [1,8,0,3,7,0,5,12,11,4,2] [] [] t172531 = true := by
  decide +kernel
def t172530 : CertTree := (.conflictDup 5 7 8 11)
theorem t172530_ok : checkTreeNode 12 85 13 [1,8,0,3,7,12,5,0,11,4,2] [] [] t172530 = true := by
  decide +kernel
def t172529 : CertTree := (.conflictDup 2 4 8 10)
theorem t172529_ok : checkTreeNode 12 85 13 [1,8,12,3,7,0,5,0,11,4,2] [] [] t172529 = true := by
  decide +kernel
def t172528 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t172528_ok : checkTreeNode 12 85 13 [1,8,0,3,7,0,5,0,11,4,2] [12] [] t172528 = true := by
  decide +kernel
def t172527 : CertTree := (.conflictDup 6 8 8 10)
theorem t172527_ok : checkTreeNode 12 85 13 [1,8,0,3,7,0,5,11,12,4,2] [] [] t172527 = true := by
  decide +kernel
def t172526 : CertTree := (.branch false t194175 [(2,t194176),(8,t194177)])
theorem t172526_ok : checkTreeNode 12 85 13 [1,8,0,3,7,12,5,11,0,4,2] [] [] t172526 = true := by
  dsimp only [t172526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194175_ok,t194176_ok,t194177_ok]
  decide +kernel
def t172525 : CertTree := (.branch false t194172 [(5,t194173),(8,t194174)])
theorem t172525_ok : checkTreeNode 12 85 13 [1,8,12,3,7,0,5,11,0,4,2] [] [] t172525 = true := by
  dsimp only [t172525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194172_ok,t194173_ok,t194174_ok]
  decide +kernel
def t172524 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t172524_ok : checkTreeNode 12 85 13 [1,8,0,3,7,0,5,11,0,4,2] [12] [] t172524 = true := by
  decide +kernel
def t172523 : CertTree := (.conflictDup 4 6 8 11)
theorem t172523_ok : checkTreeNode 12 85 13 [1,8,0,3,7,11,5,0,12,4,2] [] [] t172523 = true := by
  decide +kernel
def t172522 : CertTree := (.branch false t194169 [(2,t194170),(8,t194171)])
theorem t172522_ok : checkTreeNode 12 85 13 [1,8,0,3,7,11,5,12,0,4,2] [] [] t172522 = true := by
  dsimp only [t172522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194169_ok,t194170_ok,t194171_ok]
  decide +kernel
def t172521 : CertTree := (.conflictDup 1 4 4 7)
theorem t172521_ok : checkTreeNode 12 85 13 [1,8,12,3,7,11,5,0,0,4,2] [] [] t172521 = true := by
  decide +kernel
def t172520 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t172520_ok : checkTreeNode 12 85 13 [1,8,0,3,7,11,5,0,0,4,2] [12] [] t172520 = true := by
  decide +kernel
def t172519 : CertTree := (.conflictDup 5 7 8 11)
theorem t172519_ok : checkTreeNode 12 85 13 [1,7,0,3,10,12,5,9,11,4,2] [] [] t172519 = true := by
  decide +kernel
def t172518 : CertTree := (.conflictDup 2 4 8 10)
theorem t172518_ok : checkTreeNode 12 85 13 [1,7,12,3,10,0,5,9,11,4,2] [] [] t172518 = true := by
  decide +kernel
def t172517 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172517_ok : checkTreeNode 12 85 13 [1,7,0,3,10,0,5,9,11,4,2] [12] [] t172517 = true := by
  decide +kernel
def t172516 : CertTree := (.conflictDup 5 7 8 10)
theorem t172516_ok : checkTreeNode 12 85 13 [1,7,0,3,10,11,5,9,12,4,2] [] [] t172516 = true := by
  decide +kernel
def t172515 : CertTree := (.conflictDup 2 5 5 8)
theorem t172515_ok : checkTreeNode 12 85 13 [1,7,12,3,10,11,5,9,0,4,2] [] [] t172515 = true := by
  decide +kernel
def t172514 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172514_ok : checkTreeNode 12 85 13 [1,7,0,3,10,11,5,9,0,4,2] [12] [] t172514 = true := by
  decide +kernel
def t172513 : CertTree := (.conflictDup 0 3 8 11)
theorem t172513_ok : checkTreeNode 12 85 13 [1,7,10,3,0,11,5,9,12,4,2] [] [] t172513 = true := by
  decide +kernel
def t172512 : CertTree := (.conflictDup 2 5 5 8)
theorem t172512_ok : checkTreeNode 12 85 13 [1,7,10,3,12,11,5,9,0,4,2] [] [] t172512 = true := by
  decide +kernel
def t172511 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t172511_ok : checkTreeNode 12 85 13 [1,7,10,3,0,11,5,9,0,4,2] [12] [] t172511 = true := by
  decide +kernel
def t172510 : CertTree := (.conflictDup 6 8 8 11)
theorem t172510_ok : checkTreeNode 12 85 13 [1,7,0,3,10,9,5,12,11,4,2] [] [] t172510 = true := by
  decide +kernel
def t172509 : CertTree := (.conflictDup 2 4 8 10)
theorem t172509_ok : checkTreeNode 12 85 13 [1,7,12,3,10,9,5,0,11,4,2] [] [] t172509 = true := by
  decide +kernel
def t172508 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t172508_ok : checkTreeNode 12 85 13 [1,7,0,3,10,9,5,0,11,4,2] [12] [] t172508 = true := by
  decide +kernel
def t172507 : CertTree := (.conflictDup 6 8 8 10)
theorem t172507_ok : checkTreeNode 12 85 13 [1,7,0,3,10,9,5,11,12,4,2] [] [] t172507 = true := by
  decide +kernel
def t172506 : CertTree := (.conflictDup 2 5 5 8)
theorem t172506_ok : checkTreeNode 12 85 13 [1,7,12,3,10,9,5,11,0,4,2] [] [] t172506 = true := by
  decide +kernel
def t172505 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172505_ok : checkTreeNode 12 85 13 [1,7,0,3,10,9,5,11,0,4,2] [12] [] t172505 = true := by
  decide +kernel
def t172504 : CertTree := (.conflictDup 0 3 8 11)
theorem t172504_ok : checkTreeNode 12 85 13 [1,7,10,3,0,9,5,11,12,4,2] [] [] t172504 = true := by
  decide +kernel
def t172503 : CertTree := (.conflictDup 2 5 5 8)
theorem t172503_ok : checkTreeNode 12 85 13 [1,7,10,3,12,9,5,11,0,4,2] [] [] t172503 = true := by
  decide +kernel
def t172502 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t172502_ok : checkTreeNode 12 85 13 [1,7,10,3,0,9,5,11,0,4,2] [12] [] t172502 = true := by
  decide +kernel
def t172501 : CertTree := (.branch false t194166 [(2,t194167),(8,t194168)])
theorem t172501_ok : checkTreeNode 12 85 13 [1,7,0,3,9,11,5,10,0,4,2] [] [] t172501 = true := by
  dsimp only [t172501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194166_ok,t194167_ok,t194168_ok]
  decide +kernel
def t172500 : CertTree := (.branch false t194163 [(5,t194164),(8,t194165)])
theorem t172500_ok : checkTreeNode 12 85 13 [1,7,11,3,9,0,5,10,0,4,2] [] [] t172500 = true := by
  dsimp only [t172500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194163_ok,t194164_ok,t194165_ok]
  decide +kernel
def t172499 : CertTree := (.branch false t194160 [(2,t194161),(8,t194162)])
theorem t172499_ok : checkTreeNode 12 85 13 [1,7,0,3,9,10,5,11,0,4,2] [] [] t172499 = true := by
  dsimp only [t172499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194160_ok,t194161_ok,t194162_ok]
  decide +kernel
def t172498 : CertTree := (.advance 2 4 t194159)
theorem t172498_ok : checkTreeNode 12 85 13 [1,7,10,3,9,0,5,11,0,4,2] [] [] t172498 = true := by
  dsimp only [t172498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194159_ok]
  decide +kernel
def t172116 : CertTree := (.conflictDup 3 5 8 11)
theorem t172116_ok : checkTreeNode 12 85 13 [1,4,0,3,12,11,10,9,7,6,2] [] [] t172116 = true := by
  decide +kernel
def t172115 : CertTree := (.conflictDup 2 4 8 11)
theorem t172115_ok : checkTreeNode 12 85 13 [1,4,12,3,0,11,10,9,7,6,2] [] [] t172115 = true := by
  decide +kernel
def t172114 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172114_ok : checkTreeNode 12 85 13 [1,4,0,3,0,11,10,9,7,6,2] [12] [] t172114 = true := by
  decide +kernel
def t172113 : CertTree := (.conflictDup 5 7 7 10)
theorem t172113_ok : checkTreeNode 12 85 13 [1,4,0,3,11,12,10,9,7,6,2] [] [] t172113 = true := by
  decide +kernel
def t172112 : CertTree := (.conflictDup 2 4 8 11)
theorem t172112_ok : checkTreeNode 12 85 13 [1,4,12,3,11,0,10,9,7,6,2] [] [] t172112 = true := by
  decide +kernel
def t172111 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172111_ok : checkTreeNode 12 85 13 [1,4,0,3,11,0,10,9,7,6,2] [12] [] t172111 = true := by
  decide +kernel
def t172110 : CertTree := (.conflictDup 3 5 8 11)
theorem t172110_ok : checkTreeNode 12 85 13 [1,4,0,3,12,10,11,9,7,6,2] [] [] t172110 = true := by
  decide +kernel
def t172109 : CertTree := (.conflictDup 2 4 8 11)
theorem t172109_ok : checkTreeNode 12 85 13 [1,4,12,3,0,10,11,9,7,6,2] [] [] t172109 = true := by
  decide +kernel
def t172108 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172108_ok : checkTreeNode 12 85 13 [1,4,0,3,0,10,11,9,7,6,2] [12] [] t172108 = true := by
  decide +kernel
def t172107 : CertTree := (.conflictDup 3 5 8 11)
theorem t172107_ok : checkTreeNode 12 85 13 [1,4,0,3,12,11,9,10,7,6,2] [] [] t172107 = true := by
  decide +kernel
def t172106 : CertTree := (.conflictDup 2 4 8 11)
theorem t172106_ok : checkTreeNode 12 85 13 [1,4,12,3,0,11,9,10,7,6,2] [] [] t172106 = true := by
  decide +kernel
def t172105 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172105_ok : checkTreeNode 12 85 13 [1,4,0,3,0,11,9,10,7,6,2] [12] [] t172105 = true := by
  decide +kernel
def t172104 : CertTree := (.conflictDup 4 6 7 10)
theorem t172104_ok : checkTreeNode 12 85 13 [1,4,0,3,11,12,9,10,7,6,2] [] [] t172104 = true := by
  decide +kernel
def t172103 : CertTree := (.conflictDup 2 4 8 11)
theorem t172103_ok : checkTreeNode 12 85 13 [1,4,12,3,11,0,9,10,7,6,2] [] [] t172103 = true := by
  decide +kernel
def t172102 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172102_ok : checkTreeNode 12 85 13 [1,4,0,3,11,0,9,10,7,6,2] [12] [] t172102 = true := by
  decide +kernel
def t172101 : CertTree := (.conflictDup 3 5 8 11)
theorem t172101_ok : checkTreeNode 12 85 13 [1,4,0,3,12,10,9,11,7,6,2] [] [] t172101 = true := by
  decide +kernel
def t172100 : CertTree := (.conflictDup 2 4 8 11)
theorem t172100_ok : checkTreeNode 12 85 13 [1,4,12,3,0,10,9,11,7,6,2] [] [] t172100 = true := by
  decide +kernel
def t172099 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172099_ok : checkTreeNode 12 85 13 [1,4,0,3,0,10,9,11,7,6,2] [12] [] t172099 = true := by
  decide +kernel
def t172098 : CertTree := (.conflictDup 5 7 7 9)
theorem t172098_ok : checkTreeNode 12 85 13 [1,4,0,3,11,10,9,12,7,6,2] [] [] t172098 = true := by
  decide +kernel
def t172097 : CertTree := (.conflictDup 2 4 8 11)
theorem t172097_ok : checkTreeNode 12 85 13 [1,4,12,3,11,10,9,0,7,6,2] [] [] t172097 = true := by
  decide +kernel
def t172096 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t172096_ok : checkTreeNode 12 85 13 [1,4,0,3,11,10,9,0,7,6,2] [12] [] t172096 = true := by
  decide +kernel
def t172095 : CertTree := (.conflictDup 3 5 8 11)
theorem t172095_ok : checkTreeNode 12 85 13 [1,4,0,3,12,9,11,10,7,6,2] [] [] t172095 = true := by
  decide +kernel
def t172094 : CertTree := (.conflictDup 2 4 8 11)
theorem t172094_ok : checkTreeNode 12 85 13 [1,4,12,3,0,9,11,10,7,6,2] [] [] t172094 = true := by
  decide +kernel
def t172093 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172093_ok : checkTreeNode 12 85 13 [1,4,0,3,0,9,11,10,7,6,2] [12] [] t172093 = true := by
  decide +kernel
def t172092 : CertTree := (.conflictDup 3 5 8 11)
theorem t172092_ok : checkTreeNode 12 85 13 [1,4,0,3,12,9,10,11,7,6,2] [] [] t172092 = true := by
  decide +kernel
def t172091 : CertTree := (.conflictDup 2 4 8 11)
theorem t172091_ok : checkTreeNode 12 85 13 [1,4,12,3,0,9,10,11,7,6,2] [] [] t172091 = true := by
  decide +kernel
def t172090 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172090_ok : checkTreeNode 12 85 13 [1,4,0,3,0,9,10,11,7,6,2] [12] [] t172090 = true := by
  decide +kernel
def t172089 : CertTree := (.conflictDup 5 7 7 9)
theorem t172089_ok : checkTreeNode 12 85 13 [1,4,0,3,11,9,10,12,7,6,2] [] [] t172089 = true := by
  decide +kernel
def t172088 : CertTree := (.conflictDup 2 4 8 11)
theorem t172088_ok : checkTreeNode 12 85 13 [1,4,12,3,11,9,10,0,7,6,2] [] [] t172088 = true := by
  decide +kernel
def t172087 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t172087_ok : checkTreeNode 12 85 13 [1,4,0,3,11,9,10,0,7,6,2] [12] [] t172087 = true := by
  decide +kernel
def t172086 : CertTree := (.advance 8 10 t193952)
theorem t172086_ok : checkTreeNode 12 85 13 [1,4,0,3,9,0,11,10,7,6,2] [] [] t172086 = true := by
  dsimp only [t172086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193952_ok]
  decide +kernel
def t172085 : CertTree := (.advance 8 10 t193951)
theorem t172085_ok : checkTreeNode 12 85 13 [1,4,0,3,9,0,10,11,7,6,2] [] [] t172085 = true := by
  dsimp only [t172085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193951_ok]
  decide +kernel
def t172084 : CertTree := (.advance 8 10 t193950)
theorem t172084_ok : checkTreeNode 12 85 13 [1,4,0,3,9,11,10,0,7,6,2] [] [] t172084 = true := by
  dsimp only [t172084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193950_ok]
  decide +kernel
def t172083 : CertTree := (.advance 8 10 t193949)
theorem t172083_ok : checkTreeNode 12 85 13 [1,4,0,3,9,10,0,11,7,6,2] [] [] t172083 = true := by
  dsimp only [t172083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193949_ok]
  decide +kernel
def t172082 : CertTree := (.advance 8 10 t193948)
theorem t172082_ok : checkTreeNode 12 85 13 [1,4,0,3,9,10,11,0,7,6,2] [] [] t172082 = true := by
  dsimp only [t172082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193948_ok]
  decide +kernel
def t138128 : CertTree := (.branch false t172528 [(2,t172529),(5,t172530),(7,t172531)])
theorem t138128_ok : checkTreeNode 12 85 12 [1,8,0,3,7,0,5,0,11,4,2] [] [] t138128 = true := by
  dsimp only [t138128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172528_ok,t172529_ok,t172530_ok,t172531_ok]
  decide +kernel
def t138127 : CertTree := (.branch false t172524 [(2,t172525),(5,t172526),(8,t172527)])
theorem t138127_ok : checkTreeNode 12 85 12 [1,8,0,3,7,0,5,11,0,4,2] [] [] t138127 = true := by
  dsimp only [t138127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172524_ok,t172525_ok,t172526_ok,t172527_ok]
  decide +kernel
def t138126 : CertTree := (.branch false t172520 [(2,t172521),(7,t172522),(8,t172523)])
theorem t138126_ok : checkTreeNode 12 85 12 [1,8,0,3,7,11,5,0,0,4,2] [] [] t138126 = true := by
  dsimp only [t138126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172520_ok,t172521_ok,t172522_ok,t172523_ok]
  decide +kernel
def t138125 : CertTree := (.dual 8 [(1,p 0x175ca41c88e62873103186)] [])
theorem t138125_ok : checkTreeNode 12 85 12 [1,8,11,3,7,0,5,0,0,4,2] [] [] t138125 = true := by
  decide +kernel
def t138124 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t138124_ok : checkTreeNode 12 85 12 [1,8,0,3,7,0,5,0,0,4,2] [11] [] t138124 = true := by
  decide +kernel
def t138123 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t138123_ok : checkTreeNode 12 85 12 [1,0,7,3,0,9,5,8,11,4,2] [] [] t138123 = true := by
  decide +kernel
def t138122 : CertTree := (.conflictDup 3 5 5 7)
theorem t138122_ok : checkTreeNode 12 85 12 [1,0,7,3,11,9,5,8,0,4,2] [] [] t138122 = true := by
  decide +kernel
def t138121 : CertTree := (.conflictDup 0 4 5 8)
theorem t138121_ok : checkTreeNode 12 85 12 [1,11,7,3,0,9,5,8,0,4,2] [] [] t138121 = true := by
  decide +kernel
def t138120 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t138120_ok : checkTreeNode 12 85 12 [1,0,7,3,0,9,5,8,0,4,2] [11] [] t138120 = true := by
  decide +kernel
def t138119 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t138119_ok : checkTreeNode 12 85 12 [1,0,7,3,0,8,5,9,11,4,2] [] [] t138119 = true := by
  decide +kernel
def t138118 : CertTree := (.conflictDup 3 5 6 8)
theorem t138118_ok : checkTreeNode 12 85 12 [1,0,7,3,11,8,5,9,0,4,2] [] [] t138118 = true := by
  decide +kernel
def t138117 : CertTree := (.conflictDup 0 4 5 8)
theorem t138117_ok : checkTreeNode 12 85 12 [1,11,7,3,0,8,5,9,0,4,2] [] [] t138117 = true := by
  decide +kernel
def t138116 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t138116_ok : checkTreeNode 12 85 12 [1,0,7,3,0,8,5,9,0,4,2] [11] [] t138116 = true := by
  decide +kernel
def t138115 : CertTree := (.conflictDup 5 7 8 10)
theorem t138115_ok : checkTreeNode 12 85 12 [1,7,0,3,0,10,5,9,11,4,2] [] [] t138115 = true := by
  decide +kernel
def t138114 : CertTree := (.conflictDup 3 5 6 8)
theorem t138114_ok : checkTreeNode 12 85 12 [1,7,0,3,11,10,5,9,0,4,2] [] [] t138114 = true := by
  decide +kernel
def t138113 : CertTree := (.conflictDup 2 4 6 8)
theorem t138113_ok : checkTreeNode 12 85 12 [1,7,11,3,0,10,5,9,0,4,2] [] [] t138113 = true := by
  decide +kernel
def t138112 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t138112_ok : checkTreeNode 12 85 12 [1,7,0,3,0,10,5,9,0,4,2] [11] [] t138112 = true := by
  decide +kernel
def t138111 : CertTree := (.branch false t172517 [(2,t172518),(5,t172519)])
theorem t138111_ok : checkTreeNode 12 85 12 [1,7,0,3,10,0,5,9,11,4,2] [] [] t138111 = true := by
  dsimp only [t138111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172517_ok,t172518_ok,t172519_ok]
  decide +kernel
def t138110 : CertTree := (.branch false t172514 [(2,t172515),(8,t172516)])
theorem t138110_ok : checkTreeNode 12 85 12 [1,7,0,3,10,11,5,9,0,4,2] [] [] t138110 = true := by
  dsimp only [t138110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172514_ok,t172515_ok,t172516_ok]
  decide +kernel
def t138109 : CertTree := (.conflictDup 2 4 6 8)
theorem t138109_ok : checkTreeNode 12 85 12 [1,7,11,3,10,0,5,9,0,4,2] [] [] t138109 = true := by
  decide +kernel
def t138108 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t138108_ok : checkTreeNode 12 85 12 [1,7,0,3,10,0,5,9,0,4,2] [11] [] t138108 = true := by
  decide +kernel
def t138107 : CertTree := (.conflictDup 1 3 8 11)
theorem t138107_ok : checkTreeNode 12 85 12 [1,7,10,3,0,0,5,9,11,4,2] [] [] t138107 = true := by
  decide +kernel
def t138106 : CertTree := (.branch false t172511 [(4,t172512),(8,t172513)])
theorem t138106_ok : checkTreeNode 12 85 12 [1,7,10,3,0,11,5,9,0,4,2] [] [] t138106 = true := by
  dsimp only [t138106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172511_ok,t172512_ok,t172513_ok]
  decide +kernel
def t138105 : CertTree := (.conflictDup 3 5 6 8)
theorem t138105_ok : checkTreeNode 12 85 12 [1,7,10,3,11,0,5,9,0,4,2] [] [] t138105 = true := by
  decide +kernel
def t138104 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t138104_ok : checkTreeNode 12 85 12 [1,7,10,3,0,0,5,9,0,4,2] [11] [] t138104 = true := by
  decide +kernel
def t138103 : CertTree := (.conflictDup 6 8 8 10)
theorem t138103_ok : checkTreeNode 12 85 12 [1,7,0,3,0,9,5,10,11,4,2] [] [] t138103 = true := by
  decide +kernel
def t138102 : CertTree := (.conflictDup 3 5 5 7)
theorem t138102_ok : checkTreeNode 12 85 12 [1,7,0,3,11,9,5,10,0,4,2] [] [] t138102 = true := by
  decide +kernel
def t138101 : CertTree := (.conflictDup 2 4 5 7)
theorem t138101_ok : checkTreeNode 12 85 12 [1,7,11,3,0,9,5,10,0,4,2] [] [] t138101 = true := by
  decide +kernel
def t138100 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t138100_ok : checkTreeNode 12 85 12 [1,7,0,3,0,9,5,10,0,4,2] [11] [] t138100 = true := by
  decide +kernel
def t138099 : CertTree := (.branch false t172508 [(2,t172509),(7,t172510)])
theorem t138099_ok : checkTreeNode 12 85 12 [1,7,0,3,10,9,5,0,11,4,2] [] [] t138099 = true := by
  dsimp only [t138099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172508_ok,t172509_ok,t172510_ok]
  decide +kernel
def t138098 : CertTree := (.branch false t172505 [(2,t172506),(8,t172507)])
theorem t138098_ok : checkTreeNode 12 85 12 [1,7,0,3,10,9,5,11,0,4,2] [] [] t138098 = true := by
  dsimp only [t138098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172505_ok,t172506_ok,t172507_ok]
  decide +kernel
def t138097 : CertTree := (.conflictDup 2 4 5 7)
theorem t138097_ok : checkTreeNode 12 85 12 [1,7,11,3,10,9,5,0,0,4,2] [] [] t138097 = true := by
  decide +kernel
def t138096 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t138096_ok : checkTreeNode 12 85 12 [1,7,0,3,10,9,5,0,0,4,2] [11] [] t138096 = true := by
  decide +kernel
def t138095 : CertTree := (.conflictDup 1 3 8 11)
theorem t138095_ok : checkTreeNode 12 85 12 [1,7,10,3,0,9,5,0,11,4,2] [] [] t138095 = true := by
  decide +kernel
def t138094 : CertTree := (.branch false t172502 [(4,t172503),(8,t172504)])
theorem t138094_ok : checkTreeNode 12 85 12 [1,7,10,3,0,9,5,11,0,4,2] [] [] t138094 = true := by
  dsimp only [t138094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172502_ok,t172503_ok,t172504_ok]
  decide +kernel
def t138093 : CertTree := (.conflictDup 3 5 5 7)
theorem t138093_ok : checkTreeNode 12 85 12 [1,7,10,3,11,9,5,0,0,4,2] [] [] t138093 = true := by
  decide +kernel
def t138092 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t138092_ok : checkTreeNode 12 85 12 [1,7,10,3,0,9,5,0,0,4,2] [11] [] t138092 = true := by
  decide +kernel
def t138091 : CertTree := (.conflictDup 6 8 8 11)
theorem t138091_ok : checkTreeNode 12 85 12 [1,7,0,3,9,0,5,11,10,4,2] [] [] t138091 = true := by
  decide +kernel
def t138090 : CertTree := (.conflictDup 5 7 8 11)
theorem t138090_ok : checkTreeNode 12 85 12 [1,7,0,3,9,11,5,0,10,4,2] [] [] t138090 = true := by
  decide +kernel
def t138089 : CertTree := (.conflictDup 2 4 8 10)
theorem t138089_ok : checkTreeNode 12 85 12 [1,7,11,3,9,0,5,0,10,4,2] [] [] t138089 = true := by
  decide +kernel
def t138088 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t138088_ok : checkTreeNode 12 85 12 [1,7,0,3,9,0,5,0,10,4,2] [11] [] t138088 = true := by
  decide +kernel
def t138087 : CertTree := (.conflictDup 6 8 8 10)
theorem t138087_ok : checkTreeNode 12 85 12 [1,7,0,3,9,0,5,10,11,4,2] [] [] t138087 = true := by
  decide +kernel
def t138086 : CertTree := (.advance 3 5 t172501)
theorem t138086_ok : checkTreeNode 12 85 12 [1,7,0,3,9,11,5,10,0,4,2] [] [] t138086 = true := by
  dsimp only [t138086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172501_ok]
  decide +kernel
def t138085 : CertTree := (.advance 3 5 t172500)
theorem t138085_ok : checkTreeNode 12 85 12 [1,7,11,3,9,0,5,10,0,4,2] [] [] t138085 = true := by
  dsimp only [t138085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172500_ok]
  decide +kernel
def t138084 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t138084_ok : checkTreeNode 12 85 12 [1,7,0,3,9,0,5,10,0,4,2] [11] [] t138084 = true := by
  decide +kernel
def t138083 : CertTree := (.conflictDup 5 7 8 10)
theorem t138083_ok : checkTreeNode 12 85 12 [1,7,0,3,9,10,5,0,11,4,2] [] [] t138083 = true := by
  decide +kernel
def t138082 : CertTree := (.advance 3 5 t172499)
theorem t138082_ok : checkTreeNode 12 85 12 [1,7,0,3,9,10,5,11,0,4,2] [] [] t138082 = true := by
  dsimp only [t138082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172499_ok]
  decide +kernel
def t138081 : CertTree := (.conflictDup 0 3 4 6)
theorem t138081_ok : checkTreeNode 12 85 12 [1,7,11,3,9,10,5,0,0,4,2] [] [] t138081 = true := by
  decide +kernel
def t138080 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t138080_ok : checkTreeNode 12 85 12 [1,7,0,3,9,10,5,0,0,4,2] [11] [] t138080 = true := by
  decide +kernel
def t138079 : CertTree := (.conflictDup 1 3 8 11)
theorem t138079_ok : checkTreeNode 12 85 12 [1,7,10,3,9,0,5,0,11,4,2] [] [] t138079 = true := by
  decide +kernel
def t138078 : CertTree := (.advance 3 5 t172498)
theorem t138078_ok : checkTreeNode 12 85 12 [1,7,10,3,9,0,5,11,0,4,2] [] [] t138078 = true := by
  dsimp only [t138078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172498_ok]
  decide +kernel
def t138077 : CertTree := (.conflictDup 1 4 4 6)
theorem t138077_ok : checkTreeNode 12 85 12 [1,7,10,3,9,11,5,0,0,4,2] [] [] t138077 = true := by
  decide +kernel
def t138076 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t138076_ok : checkTreeNode 12 85 12 [1,7,10,3,9,0,5,0,0,4,2] [11] [] t138076 = true := by
  decide +kernel
def t137480 : CertTree := (.branch false t172114 [(2,t172115),(4,t172116)])
theorem t137480_ok : checkTreeNode 12 85 12 [1,4,0,3,0,11,10,9,7,6,2] [] [] t137480 = true := by
  dsimp only [t137480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172114_ok,t172115_ok,t172116_ok]
  decide +kernel
def t137479 : CertTree := (.branch false t172111 [(2,t172112),(5,t172113)])
theorem t137479_ok : checkTreeNode 12 85 12 [1,4,0,3,11,0,10,9,7,6,2] [] [] t137479 = true := by
  dsimp only [t137479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172111_ok,t172112_ok,t172113_ok]
  decide +kernel
def t137478 : CertTree := (.conflictDup 1 3 8 11)
theorem t137478_ok : checkTreeNode 12 85 12 [1,4,11,3,0,0,10,9,7,6,2] [] [] t137478 = true := by
  decide +kernel
def t137477 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137477_ok : checkTreeNode 12 85 12 [1,4,0,3,0,0,10,9,7,6,2] [11] [] t137477 = true := by
  decide +kernel
def t137476 : CertTree := (.branch false t172108 [(2,t172109),(4,t172110)])
theorem t137476_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,11,9,7,6,2] [] [] t137476 = true := by
  dsimp only [t137476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172108_ok,t172109_ok,t172110_ok]
  decide +kernel
def t137475 : CertTree := (.conflictDup 3 6 7 11)
theorem t137475_ok : checkTreeNode 12 85 12 [1,4,0,3,11,10,0,9,7,6,2] [] [] t137475 = true := by
  decide +kernel
def t137474 : CertTree := (.conflictDup 1 3 8 11)
theorem t137474_ok : checkTreeNode 12 85 12 [1,4,11,3,0,10,0,9,7,6,2] [] [] t137474 = true := by
  decide +kernel
def t137473 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137473_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,0,9,7,6,2] [11] [] t137473 = true := by
  decide +kernel
def t137472 : CertTree := (.branch false t172105 [(2,t172106),(4,t172107)])
theorem t137472_ok : checkTreeNode 12 85 12 [1,4,0,3,0,11,9,10,7,6,2] [] [] t137472 = true := by
  dsimp only [t137472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172105_ok,t172106_ok,t172107_ok]
  decide +kernel
def t137471 : CertTree := (.branch false t172102 [(2,t172103),(5,t172104)])
theorem t137471_ok : checkTreeNode 12 85 12 [1,4,0,3,11,0,9,10,7,6,2] [] [] t137471 = true := by
  dsimp only [t137471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172102_ok,t172103_ok,t172104_ok]
  decide +kernel
def t137470 : CertTree := (.conflictDup 1 3 8 11)
theorem t137470_ok : checkTreeNode 12 85 12 [1,4,11,3,0,0,9,10,7,6,2] [] [] t137470 = true := by
  decide +kernel
def t137469 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137469_ok : checkTreeNode 12 85 12 [1,4,0,3,0,0,9,10,7,6,2] [11] [] t137469 = true := by
  decide +kernel
def t137468 : CertTree := (.branch false t172099 [(2,t172100),(4,t172101)])
theorem t137468_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,9,11,7,6,2] [] [] t137468 = true := by
  dsimp only [t137468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172099_ok,t172100_ok,t172101_ok]
  decide +kernel
def t137467 : CertTree := (.branch false t172096 [(2,t172097),(7,t172098)])
theorem t137467_ok : checkTreeNode 12 85 12 [1,4,0,3,11,10,9,0,7,6,2] [] [] t137467 = true := by
  dsimp only [t137467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172096_ok,t172097_ok,t172098_ok]
  decide +kernel
def t137466 : CertTree := (.conflictDup 1 3 8 11)
theorem t137466_ok : checkTreeNode 12 85 12 [1,4,11,3,0,10,9,0,7,6,2] [] [] t137466 = true := by
  decide +kernel
def t137465 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137465_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,9,0,7,6,2] [11] [] t137465 = true := by
  decide +kernel
def t137464 : CertTree := (.branch false t172093 [(2,t172094),(4,t172095)])
theorem t137464_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,11,10,7,6,2] [] [] t137464 = true := by
  dsimp only [t137464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172093_ok,t172094_ok,t172095_ok]
  decide +kernel
def t137463 : CertTree := (.conflictDup 3 6 7 10)
theorem t137463_ok : checkTreeNode 12 85 12 [1,4,0,3,11,9,0,10,7,6,2] [] [] t137463 = true := by
  decide +kernel
def t137462 : CertTree := (.conflictDup 1 3 8 11)
theorem t137462_ok : checkTreeNode 12 85 12 [1,4,11,3,0,9,0,10,7,6,2] [] [] t137462 = true := by
  decide +kernel
def t137461 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137461_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,0,10,7,6,2] [11] [] t137461 = true := by
  decide +kernel
def t137460 : CertTree := (.branch false t172090 [(2,t172091),(4,t172092)])
theorem t137460_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,10,11,7,6,2] [] [] t137460 = true := by
  dsimp only [t137460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172090_ok,t172091_ok,t172092_ok]
  decide +kernel
def t137459 : CertTree := (.branch false t172087 [(2,t172088),(7,t172089)])
theorem t137459_ok : checkTreeNode 12 85 12 [1,4,0,3,11,9,10,0,7,6,2] [] [] t137459 = true := by
  dsimp only [t137459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172087_ok,t172088_ok,t172089_ok]
  decide +kernel
def t137458 : CertTree := (.conflictDup 1 3 8 11)
theorem t137458_ok : checkTreeNode 12 85 12 [1,4,11,3,0,9,10,0,7,6,2] [] [] t137458 = true := by
  decide +kernel
def t137457 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137457_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,10,0,7,6,2] [11] [] t137457 = true := by
  decide +kernel
def t137456 : CertTree := (.advance 3 5 t172086)
theorem t137456_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,11,10,7,6,2] [] [] t137456 = true := by
  dsimp only [t137456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172086_ok]
  decide +kernel
def t137455 : CertTree := (.conflictDup 3 6 7 10)
theorem t137455_ok : checkTreeNode 12 85 12 [1,4,0,3,9,11,0,10,7,6,2] [] [] t137455 = true := by
  decide +kernel
def t137454 : CertTree := (.conflictDup 1 3 8 11)
theorem t137454_ok : checkTreeNode 12 85 12 [1,4,11,3,9,0,0,10,7,6,2] [] [] t137454 = true := by
  decide +kernel
def t137453 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t137453_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,0,10,7,6,2] [11] [] t137453 = true := by
  decide +kernel
def t137452 : CertTree := (.advance 3 5 t172085)
theorem t137452_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,10,11,7,6,2] [] [] t137452 = true := by
  dsimp only [t137452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172085_ok]
  decide +kernel
def t137451 : CertTree := (.advance 3 5 t172084)
theorem t137451_ok : checkTreeNode 12 85 12 [1,4,0,3,9,11,10,0,7,6,2] [] [] t137451 = true := by
  dsimp only [t137451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172084_ok]
  decide +kernel
def t137450 : CertTree := (.conflictDup 1 3 8 11)
theorem t137450_ok : checkTreeNode 12 85 12 [1,4,11,3,9,0,10,0,7,6,2] [] [] t137450 = true := by
  decide +kernel
def t137449 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t137449_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,10,0,7,6,2] [11] [] t137449 = true := by
  decide +kernel
def t137448 : CertTree := (.advance 3 5 t172083)
theorem t137448_ok : checkTreeNode 12 85 12 [1,4,0,3,9,10,0,11,7,6,2] [] [] t137448 = true := by
  dsimp only [t137448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172083_ok]
  decide +kernel
def t137447 : CertTree := (.advance 3 5 t172082)
theorem t137447_ok : checkTreeNode 12 85 12 [1,4,0,3,9,10,11,0,7,6,2] [] [] t137447 = true := by
  dsimp only [t137447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172082_ok]
  decide +kernel
def t137446 : CertTree := (.conflictDup 1 3 8 11)
theorem t137446_ok : checkTreeNode 12 85 12 [1,4,11,3,9,10,0,0,7,6,2] [] [] t137446 = true := by
  decide +kernel
def t137445 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t137445_ok : checkTreeNode 12 85 12 [1,4,0,3,9,10,0,0,7,6,2] [11] [] t137445 = true := by
  decide +kernel
def t99541 : CertTree := (.branch false t138124 [(2,t138125),(5,t138126),(7,t138127),(8,t138128)])
theorem t99541_ok : checkTreeNode 12 85 11 [1,8,0,3,7,0,5,0,0,4,2] [] [] t99541 = true := by
  dsimp only [t99541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138124_ok,t138125_ok,t138126_ok,t138127_ok,t138128_ok]
  decide +kernel
def t99540 : CertTree := (.branch false t138120 [(1,t138121),(4,t138122),(8,t138123)])
theorem t99540_ok : checkTreeNode 12 85 11 [1,0,7,3,0,9,5,8,0,4,2] [] [] t99540 = true := by
  dsimp only [t99540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138120_ok,t138121_ok,t138122_ok,t138123_ok]
  decide +kernel
def t99539 : CertTree := (.branch false t138116 [(1,t138117),(4,t138118),(8,t138119)])
theorem t99539_ok : checkTreeNode 12 85 11 [1,0,7,3,0,8,5,9,0,4,2] [] [] t99539 = true := by
  dsimp only [t99539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138116_ok,t138117_ok,t138118_ok,t138119_ok]
  decide +kernel
def t99538 : CertTree := (.conflictDup 6 8 8 11)
theorem t99538_ok : checkTreeNode 12 85 11 [1,7,0,3,0,0,5,10,9,4,2] [] [] t99538 = true := by
  decide +kernel
def t99537 : CertTree := (.conflictDup 5 7 8 11)
theorem t99537_ok : checkTreeNode 12 85 11 [1,7,0,3,0,10,5,0,9,4,2] [] [] t99537 = true := by
  decide +kernel
def t99536 : CertTree := (.conflictDup 3 5 8 10)
theorem t99536_ok : checkTreeNode 12 85 11 [1,7,0,3,10,0,5,0,9,4,2] [] [] t99536 = true := by
  decide +kernel
def t99535 : CertTree := (.conflictDup 2 4 8 10)
theorem t99535_ok : checkTreeNode 12 85 11 [1,7,10,3,0,0,5,0,9,4,2] [] [] t99535 = true := by
  decide +kernel
def t99534 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t99534_ok : checkTreeNode 12 85 11 [1,7,0,3,0,0,5,0,9,4,2] [10] [] t99534 = true := by
  decide +kernel
def t99533 : CertTree := (.conflictDup 6 8 8 10)
theorem t99533_ok : checkTreeNode 12 85 11 [1,7,0,3,0,0,5,9,10,4,2] [] [] t99533 = true := by
  decide +kernel
def t99532 : CertTree := (.branch false t138112 [(2,t138113),(4,t138114),(8,t138115)])
theorem t99532_ok : checkTreeNode 12 85 11 [1,7,0,3,0,10,5,9,0,4,2] [] [] t99532 = true := by
  dsimp only [t99532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138112_ok,t138113_ok,t138114_ok,t138115_ok]
  decide +kernel
def t99531 : CertTree := (.branch false t138108 [(2,t138109),(5,t138110),(8,t138111)])
theorem t99531_ok : checkTreeNode 12 85 11 [1,7,0,3,10,0,5,9,0,4,2] [] [] t99531 = true := by
  dsimp only [t99531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138108_ok,t138109_ok,t138110_ok,t138111_ok]
  decide +kernel
def t99530 : CertTree := (.branch false t138104 [(4,t138105),(5,t138106),(8,t138107)])
theorem t99530_ok : checkTreeNode 12 85 11 [1,7,10,3,0,0,5,9,0,4,2] [] [] t99530 = true := by
  dsimp only [t99530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138104_ok,t138105_ok,t138106_ok,t138107_ok]
  decide +kernel
def t99529 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t99529_ok : checkTreeNode 12 85 11 [1,7,0,3,0,0,5,9,0,4,2] [10] [] t99529 = true := by
  decide +kernel
def t99528 : CertTree := (.conflictDup 5 7 8 10)
theorem t99528_ok : checkTreeNode 12 85 11 [1,7,0,3,0,9,5,0,10,4,2] [] [] t99528 = true := by
  decide +kernel
def t99527 : CertTree := (.branch false t138100 [(2,t138101),(4,t138102),(8,t138103)])
theorem t99527_ok : checkTreeNode 12 85 11 [1,7,0,3,0,9,5,10,0,4,2] [] [] t99527 = true := by
  dsimp only [t99527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138100_ok,t138101_ok,t138102_ok,t138103_ok]
  decide +kernel
def t99526 : CertTree := (.branch false t138096 [(2,t138097),(7,t138098),(8,t138099)])
theorem t99526_ok : checkTreeNode 12 85 11 [1,7,0,3,10,9,5,0,0,4,2] [] [] t99526 = true := by
  dsimp only [t99526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138096_ok,t138097_ok,t138098_ok,t138099_ok]
  decide +kernel
def t99525 : CertTree := (.branch false t138092 [(4,t138093),(7,t138094),(8,t138095)])
theorem t99525_ok : checkTreeNode 12 85 11 [1,7,10,3,0,9,5,0,0,4,2] [] [] t99525 = true := by
  dsimp only [t99525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138092_ok,t138093_ok,t138094_ok,t138095_ok]
  decide +kernel
def t99524 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t99524_ok : checkTreeNode 12 85 11 [1,7,0,3,0,9,5,0,0,4,2] [10] [] t99524 = true := by
  decide +kernel
def t99523 : CertTree := (.branch false t138088 [(2,t138089),(5,t138090),(7,t138091)])
theorem t99523_ok : checkTreeNode 12 85 11 [1,7,0,3,9,0,5,0,10,4,2] [] [] t99523 = true := by
  dsimp only [t99523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138088_ok,t138089_ok,t138090_ok,t138091_ok]
  decide +kernel
def t99522 : CertTree := (.branch false t138084 [(2,t138085),(5,t138086),(8,t138087)])
theorem t99522_ok : checkTreeNode 12 85 11 [1,7,0,3,9,0,5,10,0,4,2] [] [] t99522 = true := by
  dsimp only [t99522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138084_ok,t138085_ok,t138086_ok,t138087_ok]
  decide +kernel
def t99521 : CertTree := (.branch false t138080 [(2,t138081),(7,t138082),(8,t138083)])
theorem t99521_ok : checkTreeNode 12 85 11 [1,7,0,3,9,10,5,0,0,4,2] [] [] t99521 = true := by
  dsimp only [t99521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138080_ok,t138081_ok,t138082_ok,t138083_ok]
  decide +kernel
def t99520 : CertTree := (.branch false t138076 [(5,t138077),(7,t138078),(8,t138079)])
theorem t99520_ok : checkTreeNode 12 85 11 [1,7,10,3,9,0,5,0,0,4,2] [] [] t99520 = true := by
  dsimp only [t99520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138076_ok,t138077_ok,t138078_ok,t138079_ok]
  decide +kernel
def t99519 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t99519_ok : checkTreeNode 12 85 11 [1,7,0,3,9,0,5,0,0,4,2] [10] [] t99519 = true := by
  decide +kernel
def t98953 : CertTree := (.branch false t137477 [(2,t137478),(4,t137479),(5,t137480)])
theorem t98953_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,10,9,7,6,2] [] [] t98953 = true := by
  dsimp only [t98953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137477_ok,t137478_ok,t137479_ok,t137480_ok]
  decide +kernel
def t98952 : CertTree := (.branch false t137473 [(2,t137474),(4,t137475),(6,t137476)])
theorem t98952_ok : checkTreeNode 12 85 11 [1,4,0,3,0,10,0,9,7,6,2] [] [] t98952 = true := by
  dsimp only [t98952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137473_ok,t137474_ok,t137475_ok,t137476_ok]
  decide +kernel
def t98951 : CertTree := (.conflictDup 3 5 8 10)
theorem t98951_ok : checkTreeNode 12 85 11 [1,4,0,3,10,0,0,9,7,6,2] [] [] t98951 = true := by
  decide +kernel
def t98950 : CertTree := (.conflictDup 0 3 8 11)
theorem t98950_ok : checkTreeNode 12 85 11 [1,4,10,3,0,0,0,9,7,6,2] [] [] t98950 = true := by
  decide +kernel
def t98949 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t98949_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,0,9,7,6,2] [10] [] t98949 = true := by
  decide +kernel
def t98948 : CertTree := (.branch false t137469 [(2,t137470),(4,t137471),(5,t137472)])
theorem t98948_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,9,10,7,6,2] [] [] t98948 = true := by
  dsimp only [t98948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137469_ok,t137470_ok,t137471_ok,t137472_ok]
  decide +kernel
def t98947 : CertTree := (.branch false t137465 [(2,t137466),(4,t137467),(7,t137468)])
theorem t98947_ok : checkTreeNode 12 85 11 [1,4,0,3,0,10,9,0,7,6,2] [] [] t98947 = true := by
  dsimp only [t98947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137465_ok,t137466_ok,t137467_ok,t137468_ok]
  decide +kernel
def t98946 : CertTree := (.conflictDup 3 5 8 10)
theorem t98946_ok : checkTreeNode 12 85 11 [1,4,0,3,10,0,9,0,7,6,2] [] [] t98946 = true := by
  decide +kernel
def t98945 : CertTree := (.conflictDup 0 3 8 11)
theorem t98945_ok : checkTreeNode 12 85 11 [1,4,10,3,0,0,9,0,7,6,2] [] [] t98945 = true := by
  decide +kernel
def t98944 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t98944_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,9,0,7,6,2] [10] [] t98944 = true := by
  decide +kernel
def t98943 : CertTree := (.branch false t137461 [(2,t137462),(4,t137463),(6,t137464)])
theorem t98943_ok : checkTreeNode 12 85 11 [1,4,0,3,0,9,0,10,7,6,2] [] [] t98943 = true := by
  dsimp only [t98943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137461_ok,t137462_ok,t137463_ok,t137464_ok]
  decide +kernel
def t98942 : CertTree := (.branch false t137457 [(2,t137458),(4,t137459),(7,t137460)])
theorem t98942_ok : checkTreeNode 12 85 11 [1,4,0,3,0,9,10,0,7,6,2] [] [] t98942 = true := by
  dsimp only [t98942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137457_ok,t137458_ok,t137459_ok,t137460_ok]
  decide +kernel
def t98941 : CertTree := (.conflictDup 3 5 8 10)
theorem t98941_ok : checkTreeNode 12 85 11 [1,4,0,3,10,9,0,0,7,6,2] [] [] t98941 = true := by
  decide +kernel
def t98940 : CertTree := (.conflictDup 0 3 8 11)
theorem t98940_ok : checkTreeNode 12 85 11 [1,4,10,3,0,9,0,0,7,6,2] [] [] t98940 = true := by
  decide +kernel
def t98939 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t98939_ok : checkTreeNode 12 85 11 [1,4,0,3,0,9,0,0,7,6,2] [10] [] t98939 = true := by
  decide +kernel
def t98938 : CertTree := (.branch false t137453 [(2,t137454),(5,t137455),(6,t137456)])
theorem t98938_ok : checkTreeNode 12 85 11 [1,4,0,3,9,0,0,10,7,6,2] [] [] t98938 = true := by
  dsimp only [t98938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137453_ok,t137454_ok,t137455_ok,t137456_ok]
  decide +kernel
def t98937 : CertTree := (.branch false t137449 [(2,t137450),(5,t137451),(7,t137452)])
theorem t98937_ok : checkTreeNode 12 85 11 [1,4,0,3,9,0,10,0,7,6,2] [] [] t98937 = true := by
  dsimp only [t98937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137449_ok,t137450_ok,t137451_ok,t137452_ok]
  decide +kernel
def t98936 : CertTree := (.branch false t137445 [(2,t137446),(6,t137447),(7,t137448)])
theorem t98936_ok : checkTreeNode 12 85 11 [1,4,0,3,9,10,0,0,7,6,2] [] [] t98936 = true := by
  dsimp only [t98936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137445_ok,t137446_ok,t137447_ok,t137448_ok]
  decide +kernel
def t98935 : CertTree := (.conflictDup 0 3 8 11)
theorem t98935_ok : checkTreeNode 12 85 11 [1,4,10,3,9,0,0,0,7,6,2] [] [] t98935 = true := by
  decide +kernel
def t98934 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t98934_ok : checkTreeNode 12 85 11 [1,4,0,3,9,0,0,0,7,6,2] [10] [] t98934 = true := by
  decide +kernel
def t61634 : CertTree := (.conflictDup 6 8 8 11)
theorem t61634_ok : checkTreeNode 12 85 10 [1,0,0,3,7,0,5,9,8,4,2] [] [] t61634 = true := by
  decide +kernel
def t61633 : CertTree := (.conflictDup 5 7 8 11)
theorem t61633_ok : checkTreeNode 12 85 10 [1,0,0,3,7,9,5,0,8,4,2] [] [] t61633 = true := by
  decide +kernel
def t61632 : CertTree := (.conflictDup 2 4 8 10)
theorem t61632_ok : checkTreeNode 12 85 10 [1,0,9,3,7,0,5,0,8,4,2] [] [] t61632 = true := by
  decide +kernel
def t61631 : CertTree := (.conflictDup 0 2 3 5)
theorem t61631_ok : checkTreeNode 12 85 10 [1,9,0,3,7,0,5,0,8,4,2] [] [] t61631 = true := by
  decide +kernel
def t61630 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t61630_ok : checkTreeNode 12 85 10 [1,0,0,3,7,0,5,0,8,4,2] [9] [] t61630 = true := by
  decide +kernel
def t61629 : CertTree := (.conflictDup 4 6 8 11)
theorem t61629_ok : checkTreeNode 12 85 10 [1,0,0,3,7,8,5,0,9,4,2] [] [] t61629 = true := by
  decide +kernel
def t61628 : CertTree := (.dual 10003 [(526,p 0x172d281693894986962882),(527,p 0xb96940b49c5962882)] [])
theorem t61628_ok : checkTreeNode 12 85 10 [1,0,0,3,7,8,5,9,0,4,2] [] [] t61628 = true := by
  decide +kernel
def t61627 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t61627_ok : checkTreeNode 12 85 10 [1,0,9,3,7,8,5,0,0,4,2] [] [] t61627 = true := by
  decide +kernel
def t61626 : CertTree := (.conflictDup 0 2 3 5)
theorem t61626_ok : checkTreeNode 12 85 10 [1,9,0,3,7,8,5,0,0,4,2] [] [] t61626 = true := by
  decide +kernel
def t61625 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t61625_ok : checkTreeNode 12 85 10 [1,0,0,3,7,8,5,0,0,4,2] [9] [] t61625 = true := by
  decide +kernel
def t61624 : CertTree := (.advance 3 5 t99541)
theorem t61624_ok : checkTreeNode 12 85 10 [1,8,0,3,7,0,5,0,0,4,2] [] [] t61624 = true := by
  dsimp only [t61624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99541_ok]
  decide +kernel
def t61623 : CertTree := (.conflictDup 6 8 8 11)
theorem t61623_ok : checkTreeNode 12 85 10 [1,0,7,3,0,0,5,9,8,4,2] [] [] t61623 = true := by
  decide +kernel
def t61622 : CertTree := (.conflictDup 5 7 8 11)
theorem t61622_ok : checkTreeNode 12 85 10 [1,0,7,3,0,9,5,0,8,4,2] [] [] t61622 = true := by
  decide +kernel
def t61621 : CertTree := (.conflictDup 3 5 8 10)
theorem t61621_ok : checkTreeNode 12 85 10 [1,0,7,3,9,0,5,0,8,4,2] [] [] t61621 = true := by
  decide +kernel
def t61620 : CertTree := (.conflictDup 0 2 2 4)
theorem t61620_ok : checkTreeNode 12 85 10 [1,9,7,3,0,0,5,0,8,4,2] [] [] t61620 = true := by
  decide +kernel
def t61619 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t61619_ok : checkTreeNode 12 85 10 [1,0,7,3,0,0,5,0,8,4,2] [9] [] t61619 = true := by
  decide +kernel
def t61618 : CertTree := (.conflictDup 6 8 8 10)
theorem t61618_ok : checkTreeNode 12 85 10 [1,0,7,3,0,0,5,8,9,4,2] [] [] t61618 = true := by
  decide +kernel
def t61617 : CertTree := (.advance 2 4 t99540)
theorem t61617_ok : checkTreeNode 12 85 10 [1,0,7,3,0,9,5,8,0,4,2] [] [] t61617 = true := by
  dsimp only [t61617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99540_ok]
  decide +kernel
def t61616 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t61616_ok : checkTreeNode 12 85 10 [1,0,7,3,9,0,5,8,0,4,2] [] [] t61616 = true := by
  decide +kernel
def t61615 : CertTree := (.conflictDup 0 2 2 4)
theorem t61615_ok : checkTreeNode 12 85 10 [1,9,7,3,0,0,5,8,0,4,2] [] [] t61615 = true := by
  decide +kernel
def t61614 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t61614_ok : checkTreeNode 12 85 10 [1,0,7,3,0,0,5,8,0,4,2] [9] [] t61614 = true := by
  decide +kernel
def t61613 : CertTree := (.conflictDup 5 7 8 10)
theorem t61613_ok : checkTreeNode 12 85 10 [1,0,7,3,0,8,5,0,9,4,2] [] [] t61613 = true := by
  decide +kernel
def t61612 : CertTree := (.advance 2 4 t99539)
theorem t61612_ok : checkTreeNode 12 85 10 [1,0,7,3,0,8,5,9,0,4,2] [] [] t61612 = true := by
  dsimp only [t61612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99539_ok]
  decide +kernel
def t61611 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t61611_ok : checkTreeNode 12 85 10 [1,0,7,3,9,8,5,0,0,4,2] [] [] t61611 = true := by
  decide +kernel
def t61610 : CertTree := (.conflictDup 0 2 2 4)
theorem t61610_ok : checkTreeNode 12 85 10 [1,9,7,3,0,8,5,0,0,4,2] [] [] t61610 = true := by
  decide +kernel
def t61609 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t61609_ok : checkTreeNode 12 85 10 [1,0,7,3,0,8,5,0,0,4,2] [9] [] t61609 = true := by
  decide +kernel
def t61608 : CertTree := (.branch false t99534 [(2,t99535),(4,t99536),(5,t99537),(7,t99538)])
theorem t61608_ok : checkTreeNode 12 85 10 [1,7,0,3,0,0,5,0,9,4,2] [] [] t61608 = true := by
  dsimp only [t61608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99534_ok,t99535_ok,t99536_ok,t99537_ok,t99538_ok]
  decide +kernel
def t61607 : CertTree := (.branch false t99529 [(2,t99530),(4,t99531),(5,t99532),(8,t99533)])
theorem t61607_ok : checkTreeNode 12 85 10 [1,7,0,3,0,0,5,9,0,4,2] [] [] t61607 = true := by
  dsimp only [t61607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99529_ok,t99530_ok,t99531_ok,t99532_ok,t99533_ok]
  decide +kernel
def t61606 : CertTree := (.branch false t99524 [(2,t99525),(4,t99526),(7,t99527),(8,t99528)])
theorem t61606_ok : checkTreeNode 12 85 10 [1,7,0,3,0,9,5,0,0,4,2] [] [] t61606 = true := by
  dsimp only [t61606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99524_ok,t99525_ok,t99526_ok,t99527_ok,t99528_ok]
  decide +kernel
def t61605 : CertTree := (.branch false t99519 [(2,t99520),(5,t99521),(7,t99522),(8,t99523)])
theorem t61605_ok : checkTreeNode 12 85 10 [1,7,0,3,9,0,5,0,0,4,2] [] [] t61605 = true := by
  dsimp only [t61605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99519_ok,t99520_ok,t99521_ok,t99522_ok,t99523_ok]
  decide +kernel
def t61604 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t61604_ok : checkTreeNode 12 85 10 [1,7,9,3,0,0,5,0,0,4,2] [] [] t61604 = true := by
  decide +kernel
def t61603 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t61603_ok : checkTreeNode 12 85 10 [1,7,0,3,0,0,5,0,0,4,2] [9] [] t61603 = true := by
  decide +kernel
def t60995 : CertTree := (.branch false t98949 [(2,t98950),(4,t98951),(5,t98952),(6,t98953)])
theorem t60995_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,0,9,7,6,2] [] [] t60995 = true := by
  dsimp only [t60995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98949_ok,t98950_ok,t98951_ok,t98952_ok,t98953_ok]
  decide +kernel
def t60994 : CertTree := (.branch false t98944 [(2,t98945),(4,t98946),(5,t98947),(7,t98948)])
theorem t60994_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,9,0,7,6,2] [] [] t60994 = true := by
  dsimp only [t60994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98944_ok,t98945_ok,t98946_ok,t98947_ok,t98948_ok]
  decide +kernel
def t60993 : CertTree := (.branch false t98939 [(2,t98940),(4,t98941),(6,t98942),(7,t98943)])
theorem t60993_ok : checkTreeNode 12 85 10 [1,4,0,3,0,9,0,0,7,6,2] [] [] t60993 = true := by
  dsimp only [t60993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98939_ok,t98940_ok,t98941_ok,t98942_ok,t98943_ok]
  decide +kernel
def t60992 : CertTree := (.branch false t98934 [(2,t98935),(5,t98936),(6,t98937),(7,t98938)])
theorem t60992_ok : checkTreeNode 12 85 10 [1,4,0,3,9,0,0,0,7,6,2] [] [] t60992 = true := by
  dsimp only [t60992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98934_ok,t98935_ok,t98936_ok,t98937_ok,t98938_ok]
  decide +kernel
def t60991 : CertTree := (.conflictDup 1 3 8 10)
theorem t60991_ok : checkTreeNode 12 85 10 [1,4,9,3,0,0,0,0,7,6,2] [] [] t60991 = true := by
  decide +kernel
def t60990 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t60990_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,0,0,7,6,2] [9] [] t60990 = true := by
  decide +kernel
def t32722 : CertTree := (.branch false t61630 [(1,t61631),(2,t61632),(5,t61633),(7,t61634)])
theorem t32722_ok : checkTreeNode 12 85 9 [1,0,0,3,7,0,5,0,8,4,2] [] [] t32722 = true := by
  dsimp only [t32722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61630_ok,t61631_ok,t61632_ok,t61633_ok,t61634_ok]
  decide +kernel
def t32721 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t32721_ok : checkTreeNode 12 85 9 [1,0,0,3,7,0,5,8,0,4,2] [] [] t32721 = true := by
  decide +kernel
def t32720 : CertTree := (.branch false t61625 [(1,t61626),(2,t61627),(7,t61628),(8,t61629)])
theorem t32720_ok : checkTreeNode 12 85 9 [1,0,0,3,7,8,5,0,0,4,2] [] [] t32720 = true := by
  dsimp only [t32720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61625_ok,t61626_ok,t61627_ok,t61628_ok,t61629_ok]
  decide +kernel
def t32719 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t32719_ok : checkTreeNode 12 85 9 [1,0,8,3,7,0,5,0,0,4,2] [] [] t32719 = true := by
  decide +kernel
def t32718 : CertTree := (.advance 0 2 t61624)
theorem t32718_ok : checkTreeNode 12 85 9 [1,8,0,3,7,0,5,0,0,4,2] [] [] t32718 = true := by
  dsimp only [t32718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61624_ok]
  decide +kernel
def t32717 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t32717_ok : checkTreeNode 12 85 9 [1,0,0,3,7,0,5,0,0,4,2] [8] [] t32717 = true := by
  decide +kernel
def t32716 : CertTree := (.branch false t61619 [(1,t61620),(4,t61621),(5,t61622),(7,t61623)])
theorem t32716_ok : checkTreeNode 12 85 9 [1,0,7,3,0,0,5,0,8,4,2] [] [] t32716 = true := by
  dsimp only [t32716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61619_ok,t61620_ok,t61621_ok,t61622_ok,t61623_ok]
  decide +kernel
def t32715 : CertTree := (.branch false t61614 [(1,t61615),(4,t61616),(5,t61617),(8,t61618)])
theorem t32715_ok : checkTreeNode 12 85 9 [1,0,7,3,0,0,5,8,0,4,2] [] [] t32715 = true := by
  dsimp only [t32715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61614_ok,t61615_ok,t61616_ok,t61617_ok,t61618_ok]
  decide +kernel
def t32714 : CertTree := (.branch false t61609 [(1,t61610),(4,t61611),(7,t61612),(8,t61613)])
theorem t32714_ok : checkTreeNode 12 85 9 [1,0,7,3,0,8,5,0,0,4,2] [] [] t32714 = true := by
  dsimp only [t32714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61609_ok,t61610_ok,t61611_ok,t61612_ok,t61613_ok]
  decide +kernel
def t32713 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t32713_ok : checkTreeNode 12 85 9 [1,0,7,3,8,0,5,0,0,4,2] [] [] t32713 = true := by
  decide +kernel
def t32712 : CertTree := (.dual 10001 [(1667,p 0x1744841c79a2948),(1666,p 0x1744841c7962948),(834,p 0x1121071e294a),(833,p 0x44841c294a)] [])
theorem t32712_ok : checkTreeNode 12 85 9 [1,8,7,3,0,0,5,0,0,4,2] [] [] t32712 = true := by
  decide +kernel
def t32711 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t32711_ok : checkTreeNode 12 85 9 [1,0,7,3,0,0,5,0,0,4,2] [8] [] t32711 = true := by
  decide +kernel
def t32710 : CertTree := (.branch false t61603 [(2,t61604),(4,t61605),(5,t61606),(7,t61607),(8,t61608)])
theorem t32710_ok : checkTreeNode 12 85 9 [1,7,0,3,0,0,5,0,0,4,2] [] [] t32710 = true := by
  dsimp only [t32710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61603_ok,t61604_ok,t61605_ok,t61606_ok,t61607_ok,t61608_ok]
  decide +kernel
def t32354 : CertTree := (.branch false t60990 [(2,t60991),(4,t60992),(5,t60993),(6,t60994),(7,t60995)])
theorem t32354_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,0,0,7,6,2] [] [] t32354 = true := by
  dsimp only [t32354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60990_ok,t60991_ok,t60992_ok,t60993_ok,t60994_ok,t60995_ok]
  decide +kernel
def t16420 : CertTree := (.branch false t32717 [(1,t32718),(2,t32719),(5,t32720),(7,t32721),(8,t32722)])
theorem t16420_ok : checkTreeNode 12 85 8 [1,0,0,3,7,0,5,0,0,4,2] [] [] t16420 = true := by
  dsimp only [t16420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32717_ok,t32718_ok,t32719_ok,t32720_ok,t32721_ok,t32722_ok]
  decide +kernel
def t16419 : CertTree := (.branch false t32711 [(1,t32712),(4,t32713),(5,t32714),(7,t32715),(8,t32716)])
theorem t16419_ok : checkTreeNode 12 85 8 [1,0,7,3,0,0,5,0,0,4,2] [] [] t16419 = true := by
  dsimp only [t16419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32711_ok,t32712_ok,t32713_ok,t32714_ok,t32715_ok,t32716_ok]
  decide +kernel
def t16418 : CertTree := (.advance 0 2 t32710)
theorem t16418_ok : checkTreeNode 12 85 8 [1,7,0,3,0,0,5,0,0,4,2] [] [] t16418 = true := by
  dsimp only [t16418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32710_ok]
  decide +kernel
def t16417 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t16417_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,5,0,0,4,2] [7] [] t16417 = true := by
  decide +kernel
def t16186 : CertTree := (.advance 9 11 t32354)
theorem t16186_ok : checkTreeNode 12 85 8 [1,4,0,3,0,0,0,0,7,6,2] [] [] t16186 = true := by
  dsimp only [t16186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32354_ok]
  decide +kernel
end Pure12L85
