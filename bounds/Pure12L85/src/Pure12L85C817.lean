import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t204940 : CertTree := (.conflictDup 0 3 8 11)
theorem t204940_ok : checkTreeNode 12 85 15 [1,4,14,3,10,12,9,7,11,6,2] [] [] t204940 = true := by
  decide +kernel
def t204939 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204939_ok : checkTreeNode 12 85 15 [1,4,0,3,10,12,9,7,11,6,2] [14] [] t204939 = true := by
  decide +kernel
def t204938 : CertTree := (.conflictDup 2 4 8 11)
theorem t204938_ok : checkTreeNode 12 85 15 [1,4,14,3,10,12,7,11,9,6,2] [] [] t204938 = true := by
  decide +kernel
def t204937 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204937_ok : checkTreeNode 12 85 15 [1,4,0,3,10,12,7,11,9,6,2] [14] [] t204937 = true := by
  decide +kernel
def t193947 : CertTree := (.branch false t204939 [(2,t204940)])
theorem t193947_ok : checkTreeNode 12 85 14 [1,4,0,3,10,12,9,7,11,6,2] [] [] t193947 = true := by
  dsimp only [t193947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204939_ok,t204940_ok]
  decide +kernel
def t193946 : CertTree := (.conflictDup 5 7 8 11)
theorem t193946_ok : checkTreeNode 12 85 14 [1,4,0,3,9,11,10,7,13,6,2] [] [] t193946 = true := by
  decide +kernel
def t193945 : CertTree := (.conflictDup 1 3 6 8)
theorem t193945_ok : checkTreeNode 12 85 14 [1,4,13,3,9,11,10,7,0,6,2] [] [] t193945 = true := by
  decide +kernel
def t193944 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193944_ok : checkTreeNode 12 85 14 [1,4,0,3,9,11,10,7,0,6,2] [13] [] t193944 = true := by
  decide +kernel
def t193943 : CertTree := (.conflictDup 5 7 8 11)
theorem t193943_ok : checkTreeNode 12 85 14 [1,4,0,3,9,10,11,7,13,6,2] [] [] t193943 = true := by
  decide +kernel
def t193942 : CertTree := (.conflictDup 0 3 6 8)
theorem t193942_ok : checkTreeNode 12 85 14 [1,4,13,3,9,10,11,7,0,6,2] [] [] t193942 = true := by
  decide +kernel
def t193941 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193941_ok : checkTreeNode 12 85 14 [1,4,0,3,9,10,11,7,0,6,2] [13] [] t193941 = true := by
  decide +kernel
def t193940 : CertTree := (.branch false t204937 [(2,t204938)])
theorem t193940_ok : checkTreeNode 12 85 14 [1,4,0,3,10,12,7,11,9,6,2] [] [] t193940 = true := by
  dsimp only [t193940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204937_ok,t204938_ok]
  decide +kernel
def t193939 : CertTree := (.conflictDup 3 6 7 9)
theorem t193939_ok : checkTreeNode 12 85 14 [1,4,0,3,9,11,7,10,13,6,2] [] [] t193939 = true := by
  decide +kernel
def t193938 : CertTree := (.conflictDup 1 3 6 8)
theorem t193938_ok : checkTreeNode 12 85 14 [1,4,13,3,9,11,7,10,0,6,2] [] [] t193938 = true := by
  decide +kernel
def t193937 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193937_ok : checkTreeNode 12 85 14 [1,4,0,3,9,11,7,10,0,6,2] [13] [] t193937 = true := by
  decide +kernel
def t193936 : CertTree := (.conflictDup 4 6 8 10)
theorem t193936_ok : checkTreeNode 12 85 14 [1,4,0,3,9,10,7,11,13,6,2] [] [] t193936 = true := by
  decide +kernel
def t193935 : CertTree := (.conflictDup 0 3 6 8)
theorem t193935_ok : checkTreeNode 12 85 14 [1,4,13,3,9,10,7,11,0,6,2] [] [] t193935 = true := by
  decide +kernel
def t193934 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193934_ok : checkTreeNode 12 85 14 [1,4,0,3,9,10,7,11,0,6,2] [13] [] t193934 = true := by
  decide +kernel
def t193933 : CertTree := (.conflictDup 6 8 8 11)
theorem t193933_ok : checkTreeNode 12 85 14 [1,4,0,3,9,7,11,10,13,6,2] [] [] t193933 = true := by
  decide +kernel
def t193932 : CertTree := (.conflictDup 0 4 6 8)
theorem t193932_ok : checkTreeNode 12 85 14 [1,4,13,3,9,7,11,10,0,6,2] [] [] t193932 = true := by
  decide +kernel
def t193931 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193931_ok : checkTreeNode 12 85 14 [1,4,0,3,9,7,11,10,0,6,2] [13] [] t193931 = true := by
  decide +kernel
def t193930 : CertTree := (.conflictDup 6 8 8 11)
theorem t193930_ok : checkTreeNode 12 85 14 [1,4,0,3,9,7,10,11,13,6,2] [] [] t193930 = true := by
  decide +kernel
def t193929 : CertTree := (.conflictDup 0 4 6 8)
theorem t193929_ok : checkTreeNode 12 85 14 [1,4,13,3,9,7,10,11,0,6,2] [] [] t193929 = true := by
  decide +kernel
def t193928 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193928_ok : checkTreeNode 12 85 14 [1,4,0,3,9,7,10,11,0,6,2] [13] [] t193928 = true := by
  decide +kernel
def t172081 : CertTree := (.conflictDup 3 5 8 10)
theorem t172081_ok : checkTreeNode 12 85 13 [1,4,0,3,12,10,11,7,9,6,2] [] [] t172081 = true := by
  decide +kernel
def t172080 : CertTree := (.conflictDup 0 3 8 11)
theorem t172080_ok : checkTreeNode 12 85 13 [1,4,12,3,0,10,11,7,9,6,2] [] [] t172080 = true := by
  decide +kernel
def t172079 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172079_ok : checkTreeNode 12 85 13 [1,4,0,3,0,10,11,7,9,6,2] [12] [] t172079 = true := by
  decide +kernel
def t172078 : CertTree := (.conflictDup 4 6 7 10)
theorem t172078_ok : checkTreeNode 12 85 13 [1,4,0,3,10,12,11,7,9,6,2] [] [] t172078 = true := by
  decide +kernel
def t172077 : CertTree := (.conflictDup 0 3 8 11)
theorem t172077_ok : checkTreeNode 12 85 13 [1,4,12,3,10,0,11,7,9,6,2] [] [] t172077 = true := by
  decide +kernel
def t172076 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172076_ok : checkTreeNode 12 85 13 [1,4,0,3,10,0,11,7,9,6,2] [12] [] t172076 = true := by
  decide +kernel
def t172075 : CertTree := (.conflictDup 5 7 7 9)
theorem t172075_ok : checkTreeNode 12 85 13 [1,4,0,3,11,10,9,7,12,6,2] [] [] t172075 = true := by
  decide +kernel
def t172074 : CertTree := (.conflictDup 1 3 6 8)
theorem t172074_ok : checkTreeNode 12 85 13 [1,4,12,3,11,10,9,7,0,6,2] [] [] t172074 = true := by
  decide +kernel
def t172073 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172073_ok : checkTreeNode 12 85 13 [1,4,0,3,11,10,9,7,0,6,2] [12] [] t172073 = true := by
  decide +kernel
def t172072 : CertTree := (.advance 3 5 t193947)
theorem t172072_ok : checkTreeNode 12 85 13 [1,4,0,3,10,12,9,7,11,6,2] [] [] t172072 = true := by
  dsimp only [t172072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193947_ok]
  decide +kernel
def t172071 : CertTree := (.conflictDup 1 4 8 11)
theorem t172071_ok : checkTreeNode 12 85 13 [1,4,12,3,10,0,9,7,11,6,2] [] [] t172071 = true := by
  decide +kernel
def t172070 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172070_ok : checkTreeNode 12 85 13 [1,4,0,3,10,0,9,7,11,6,2] [12] [] t172070 = true := by
  decide +kernel
def t172069 : CertTree := (.conflictDup 5 7 8 11)
theorem t172069_ok : checkTreeNode 12 85 13 [1,4,0,3,10,11,9,7,12,6,2] [] [] t172069 = true := by
  decide +kernel
def t172068 : CertTree := (.conflictDup 1 3 6 8)
theorem t172068_ok : checkTreeNode 12 85 13 [1,4,12,3,10,11,9,7,0,6,2] [] [] t172068 = true := by
  decide +kernel
def t172067 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172067_ok : checkTreeNode 12 85 13 [1,4,0,3,10,11,9,7,0,6,2] [12] [] t172067 = true := by
  decide +kernel
def t172066 : CertTree := (.conflictDup 4 6 8 11)
theorem t172066_ok : checkTreeNode 12 85 13 [1,4,0,3,11,9,10,7,12,6,2] [] [] t172066 = true := by
  decide +kernel
def t172065 : CertTree := (.conflictDup 0 3 6 8)
theorem t172065_ok : checkTreeNode 12 85 13 [1,4,12,3,11,9,10,7,0,6,2] [] [] t172065 = true := by
  decide +kernel
def t172064 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172064_ok : checkTreeNode 12 85 13 [1,4,0,3,11,9,10,7,0,6,2] [12] [] t172064 = true := by
  decide +kernel
def t172063 : CertTree := (.conflictDup 5 7 8 11)
theorem t172063_ok : checkTreeNode 12 85 13 [1,4,0,3,10,9,11,7,12,6,2] [] [] t172063 = true := by
  decide +kernel
def t172062 : CertTree := (.conflictDup 0 4 5 7)
theorem t172062_ok : checkTreeNode 12 85 13 [1,4,12,3,10,9,11,7,0,6,2] [] [] t172062 = true := by
  decide +kernel
def t172061 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172061_ok : checkTreeNode 12 85 13 [1,4,0,3,10,9,11,7,0,6,2] [12] [] t172061 = true := by
  decide +kernel
def t172060 : CertTree := (.branch false t193944 [(2,t193945),(8,t193946)])
theorem t172060_ok : checkTreeNode 12 85 13 [1,4,0,3,9,11,10,7,0,6,2] [] [] t172060 = true := by
  dsimp only [t172060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193944_ok,t193945_ok,t193946_ok]
  decide +kernel
def t172059 : CertTree := (.branch false t193941 [(2,t193942),(8,t193943)])
theorem t172059_ok : checkTreeNode 12 85 13 [1,4,0,3,9,10,11,7,0,6,2] [] [] t172059 = true := by
  dsimp only [t172059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193941_ok,t193942_ok,t193943_ok]
  decide +kernel
def t172058 : CertTree := (.advance 3 5 t193940)
theorem t172058_ok : checkTreeNode 12 85 13 [1,4,0,3,10,12,7,11,9,6,2] [] [] t172058 = true := by
  dsimp only [t172058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193940_ok]
  decide +kernel
def t172057 : CertTree := (.conflictDup 0 3 8 11)
theorem t172057_ok : checkTreeNode 12 85 13 [1,4,12,3,10,0,7,11,9,6,2] [] [] t172057 = true := by
  decide +kernel
def t172056 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172056_ok : checkTreeNode 12 85 13 [1,4,0,3,10,0,7,11,9,6,2] [12] [] t172056 = true := by
  decide +kernel
def t172055 : CertTree := (.conflictDup 4 6 7 9)
theorem t172055_ok : checkTreeNode 12 85 13 [1,4,0,3,10,11,7,12,9,6,2] [] [] t172055 = true := by
  decide +kernel
def t172054 : CertTree := (.conflictDup 0 3 8 11)
theorem t172054_ok : checkTreeNode 12 85 13 [1,4,12,3,10,11,7,0,9,6,2] [] [] t172054 = true := by
  decide +kernel
def t172053 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t172053_ok : checkTreeNode 12 85 13 [1,4,0,3,10,11,7,0,9,6,2] [12] [] t172053 = true := by
  decide +kernel
def t172052 : CertTree := (.conflictDup 4 6 7 9)
theorem t172052_ok : checkTreeNode 12 85 13 [1,4,0,3,11,10,7,9,12,6,2] [] [] t172052 = true := by
  decide +kernel
def t172051 : CertTree := (.conflictDup 1 3 6 8)
theorem t172051_ok : checkTreeNode 12 85 13 [1,4,12,3,11,10,7,9,0,6,2] [] [] t172051 = true := by
  decide +kernel
def t172050 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172050_ok : checkTreeNode 12 85 13 [1,4,0,3,11,10,7,9,0,6,2] [12] [] t172050 = true := by
  decide +kernel
def t172049 : CertTree := (.conflictDup 5 7 8 11)
theorem t172049_ok : checkTreeNode 12 85 13 [1,4,0,3,10,12,7,9,11,6,2] [] [] t172049 = true := by
  decide +kernel
def t172048 : CertTree := (.conflictDup 1 4 8 11)
theorem t172048_ok : checkTreeNode 12 85 13 [1,4,12,3,10,0,7,9,11,6,2] [] [] t172048 = true := by
  decide +kernel
def t172047 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172047_ok : checkTreeNode 12 85 13 [1,4,0,3,10,0,7,9,11,6,2] [12] [] t172047 = true := by
  decide +kernel
def t172046 : CertTree := (.conflictDup 5 7 8 10)
theorem t172046_ok : checkTreeNode 12 85 13 [1,4,0,3,10,11,7,9,12,6,2] [] [] t172046 = true := by
  decide +kernel
def t172045 : CertTree := (.conflictDup 1 3 6 8)
theorem t172045_ok : checkTreeNode 12 85 13 [1,4,12,3,10,11,7,9,0,6,2] [] [] t172045 = true := by
  decide +kernel
def t172044 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172044_ok : checkTreeNode 12 85 13 [1,4,0,3,10,11,7,9,0,6,2] [12] [] t172044 = true := by
  decide +kernel
def t172043 : CertTree := (.conflictDup 4 6 8 11)
theorem t172043_ok : checkTreeNode 12 85 13 [1,4,0,3,11,9,7,10,12,6,2] [] [] t172043 = true := by
  decide +kernel
def t172042 : CertTree := (.conflictDup 0 3 6 8)
theorem t172042_ok : checkTreeNode 12 85 13 [1,4,12,3,11,9,7,10,0,6,2] [] [] t172042 = true := by
  decide +kernel
def t172041 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172041_ok : checkTreeNode 12 85 13 [1,4,0,3,11,9,7,10,0,6,2] [12] [] t172041 = true := by
  decide +kernel
def t172040 : CertTree := (.conflictDup 6 8 8 10)
theorem t172040_ok : checkTreeNode 12 85 13 [1,4,0,3,10,9,7,11,12,6,2] [] [] t172040 = true := by
  decide +kernel
def t172039 : CertTree := (.conflictDup 1 3 5 7)
theorem t172039_ok : checkTreeNode 12 85 13 [1,4,12,3,10,9,7,11,0,6,2] [] [] t172039 = true := by
  decide +kernel
def t172038 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172038_ok : checkTreeNode 12 85 13 [1,4,0,3,10,9,7,11,0,6,2] [12] [] t172038 = true := by
  decide +kernel
def t172037 : CertTree := (.branch false t193937 [(2,t193938),(8,t193939)])
theorem t172037_ok : checkTreeNode 12 85 13 [1,4,0,3,9,11,7,10,0,6,2] [] [] t172037 = true := by
  dsimp only [t172037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193937_ok,t193938_ok,t193939_ok]
  decide +kernel
def t172036 : CertTree := (.branch false t193934 [(2,t193935),(8,t193936)])
theorem t172036_ok : checkTreeNode 12 85 13 [1,4,0,3,9,10,7,11,0,6,2] [] [] t172036 = true := by
  dsimp only [t172036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193934_ok,t193935_ok,t193936_ok]
  decide +kernel
def t172035 : CertTree := (.conflictDup 3 5 8 10)
theorem t172035_ok : checkTreeNode 12 85 13 [1,4,0,3,12,7,11,10,9,6,2] [] [] t172035 = true := by
  decide +kernel
def t172034 : CertTree := (.conflictDup 0 3 8 11)
theorem t172034_ok : checkTreeNode 12 85 13 [1,4,12,3,0,7,11,10,9,6,2] [] [] t172034 = true := by
  decide +kernel
def t172033 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172033_ok : checkTreeNode 12 85 13 [1,4,0,3,0,7,11,10,9,6,2] [12] [] t172033 = true := by
  decide +kernel
def t172032 : CertTree := (.conflictDup 5 7 7 9)
theorem t172032_ok : checkTreeNode 12 85 13 [1,4,0,3,11,7,12,10,9,6,2] [] [] t172032 = true := by
  decide +kernel
def t172031 : CertTree := (.conflictDup 0 3 8 11)
theorem t172031_ok : checkTreeNode 12 85 13 [1,4,12,3,11,7,0,10,9,6,2] [] [] t172031 = true := by
  decide +kernel
def t172030 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t172030_ok : checkTreeNode 12 85 13 [1,4,0,3,11,7,0,10,9,6,2] [12] [] t172030 = true := by
  decide +kernel
def t172029 : CertTree := (.conflictDup 4 6 8 10)
theorem t172029_ok : checkTreeNode 12 85 13 [1,4,0,3,11,7,10,9,12,6,2] [] [] t172029 = true := by
  decide +kernel
def t172028 : CertTree := (.conflictDup 1 4 6 8)
theorem t172028_ok : checkTreeNode 12 85 13 [1,4,12,3,11,7,10,9,0,6,2] [] [] t172028 = true := by
  decide +kernel
def t172027 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172027_ok : checkTreeNode 12 85 13 [1,4,0,3,11,7,10,9,0,6,2] [12] [] t172027 = true := by
  decide +kernel
def t172026 : CertTree := (.conflictDup 4 6 8 10)
theorem t172026_ok : checkTreeNode 12 85 13 [1,4,0,3,11,7,9,10,12,6,2] [] [] t172026 = true := by
  decide +kernel
def t172025 : CertTree := (.conflictDup 1 4 6 8)
theorem t172025_ok : checkTreeNode 12 85 13 [1,4,12,3,11,7,9,10,0,6,2] [] [] t172025 = true := by
  decide +kernel
def t172024 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172024_ok : checkTreeNode 12 85 13 [1,4,0,3,11,7,9,10,0,6,2] [12] [] t172024 = true := by
  decide +kernel
def t172023 : CertTree := (.branch false t193931 [(2,t193932),(8,t193933)])
theorem t172023_ok : checkTreeNode 12 85 13 [1,4,0,3,9,7,11,10,0,6,2] [] [] t172023 = true := by
  dsimp only [t172023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193931_ok,t193932_ok,t193933_ok]
  decide +kernel
def t172022 : CertTree := (.branch false t193928 [(2,t193929),(8,t193930)])
theorem t172022_ok : checkTreeNode 12 85 13 [1,4,0,3,9,7,10,11,0,6,2] [] [] t172022 = true := by
  dsimp only [t172022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193928_ok,t193929_ok,t193930_ok]
  decide +kernel
def t137444 : CertTree := (.branch false t172079 [(2,t172080),(4,t172081)])
theorem t137444_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,11,7,9,6,2] [] [] t137444 = true := by
  dsimp only [t137444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172079_ok,t172080_ok,t172081_ok]
  decide +kernel
def t137443 : CertTree := (.conflictDup 3 6 7 11)
theorem t137443_ok : checkTreeNode 12 85 12 [1,4,0,3,11,10,0,7,9,6,2] [] [] t137443 = true := by
  decide +kernel
def t137442 : CertTree := (.conflictDup 1 3 8 10)
theorem t137442_ok : checkTreeNode 12 85 12 [1,4,11,3,0,10,0,7,9,6,2] [] [] t137442 = true := by
  decide +kernel
def t137441 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137441_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,0,7,9,6,2] [11] [] t137441 = true := by
  decide +kernel
def t137440 : CertTree := (.branch false t172076 [(2,t172077),(5,t172078)])
theorem t137440_ok : checkTreeNode 12 85 12 [1,4,0,3,10,0,11,7,9,6,2] [] [] t137440 = true := by
  dsimp only [t137440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172076_ok,t172077_ok,t172078_ok]
  decide +kernel
def t137439 : CertTree := (.conflictDup 3 6 7 11)
theorem t137439_ok : checkTreeNode 12 85 12 [1,4,0,3,10,11,0,7,9,6,2] [] [] t137439 = true := by
  decide +kernel
def t137438 : CertTree := (.conflictDup 1 3 8 10)
theorem t137438_ok : checkTreeNode 12 85 12 [1,4,11,3,10,0,0,7,9,6,2] [] [] t137438 = true := by
  decide +kernel
def t137437 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t137437_ok : checkTreeNode 12 85 12 [1,4,0,3,10,0,0,7,9,6,2] [11] [] t137437 = true := by
  decide +kernel
def t137436 : CertTree := (.conflictDup 5 7 8 11)
theorem t137436_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,9,7,11,6,2] [] [] t137436 = true := by
  decide +kernel
def t137435 : CertTree := (.branch false t172073 [(2,t172074),(8,t172075)])
theorem t137435_ok : checkTreeNode 12 85 12 [1,4,0,3,11,10,9,7,0,6,2] [] [] t137435 = true := by
  dsimp only [t137435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172073_ok,t172074_ok,t172075_ok]
  decide +kernel
def t137434 : CertTree := (.conflictDup 0 3 6 8)
theorem t137434_ok : checkTreeNode 12 85 12 [1,4,11,3,0,10,9,7,0,6,2] [] [] t137434 = true := by
  decide +kernel
def t137433 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137433_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,9,7,0,6,2] [11] [] t137433 = true := by
  decide +kernel
def t137432 : CertTree := (.branch false t172070 [(2,t172071),(5,t172072)])
theorem t137432_ok : checkTreeNode 12 85 12 [1,4,0,3,10,0,9,7,11,6,2] [] [] t137432 = true := by
  dsimp only [t137432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172070_ok,t172071_ok,t172072_ok]
  decide +kernel
def t137431 : CertTree := (.branch false t172067 [(2,t172068),(8,t172069)])
theorem t137431_ok : checkTreeNode 12 85 12 [1,4,0,3,10,11,9,7,0,6,2] [] [] t137431 = true := by
  dsimp only [t137431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172067_ok,t172068_ok,t172069_ok]
  decide +kernel
def t137430 : CertTree := (.conflictDup 0 3 6 8)
theorem t137430_ok : checkTreeNode 12 85 12 [1,4,11,3,10,0,9,7,0,6,2] [] [] t137430 = true := by
  decide +kernel
def t137429 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t137429_ok : checkTreeNode 12 85 12 [1,4,0,3,10,0,9,7,0,6,2] [11] [] t137429 = true := by
  decide +kernel
def t137428 : CertTree := (.conflictDup 6 8 8 11)
theorem t137428_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,11,7,10,6,2] [] [] t137428 = true := by
  decide +kernel
def t137427 : CertTree := (.conflictDup 3 6 7 10)
theorem t137427_ok : checkTreeNode 12 85 12 [1,4,0,3,11,9,0,7,10,6,2] [] [] t137427 = true := by
  decide +kernel
def t137426 : CertTree := (.conflictDup 1 4 8 11)
theorem t137426_ok : checkTreeNode 12 85 12 [1,4,11,3,0,9,0,7,10,6,2] [] [] t137426 = true := by
  decide +kernel
def t137425 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137425_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,0,7,10,6,2] [11] [] t137425 = true := by
  decide +kernel
def t137424 : CertTree := (.conflictDup 5 7 8 11)
theorem t137424_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,10,7,11,6,2] [] [] t137424 = true := by
  decide +kernel
def t137423 : CertTree := (.branch false t172064 [(2,t172065),(8,t172066)])
theorem t137423_ok : checkTreeNode 12 85 12 [1,4,0,3,11,9,10,7,0,6,2] [] [] t137423 = true := by
  dsimp only [t137423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172064_ok,t172065_ok,t172066_ok]
  decide +kernel
def t137422 : CertTree := (.conflictDup 0 4 5 7)
theorem t137422_ok : checkTreeNode 12 85 12 [1,4,11,3,0,9,10,7,0,6,2] [] [] t137422 = true := by
  decide +kernel
def t137421 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137421_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,10,7,0,6,2] [11] [] t137421 = true := by
  decide +kernel
def t137420 : CertTree := (.conflictDup 4 6 8 11)
theorem t137420_ok : checkTreeNode 12 85 12 [1,4,0,3,10,9,0,7,11,6,2] [] [] t137420 = true := by
  decide +kernel
def t137419 : CertTree := (.branch false t172061 [(2,t172062),(8,t172063)])
theorem t137419_ok : checkTreeNode 12 85 12 [1,4,0,3,10,9,11,7,0,6,2] [] [] t137419 = true := by
  dsimp only [t137419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172061_ok,t172062_ok,t172063_ok]
  decide +kernel
def t137418 : CertTree := (.conflictDup 0 4 4 6)
theorem t137418_ok : checkTreeNode 12 85 12 [1,4,11,3,10,9,0,7,0,6,2] [] [] t137418 = true := by
  decide +kernel
def t137417 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t137417_ok : checkTreeNode 12 85 12 [1,4,0,3,10,9,0,7,0,6,2] [11] [] t137417 = true := by
  decide +kernel
def t137416 : CertTree := (.conflictDup 6 8 8 11)
theorem t137416_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,11,7,10,6,2] [] [] t137416 = true := by
  decide +kernel
def t137415 : CertTree := (.conflictDup 3 6 7 10)
theorem t137415_ok : checkTreeNode 12 85 12 [1,4,0,3,9,11,0,7,10,6,2] [] [] t137415 = true := by
  decide +kernel
def t137414 : CertTree := (.conflictDup 1 4 8 11)
theorem t137414_ok : checkTreeNode 12 85 12 [1,4,11,3,9,0,0,7,10,6,2] [] [] t137414 = true := by
  decide +kernel
def t137413 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t137413_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,0,7,10,6,2] [11] [] t137413 = true := by
  decide +kernel
def t137412 : CertTree := (.conflictDup 6 8 8 10)
theorem t137412_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,10,7,11,6,2] [] [] t137412 = true := by
  decide +kernel
def t137411 : CertTree := (.advance 3 5 t172060)
theorem t137411_ok : checkTreeNode 12 85 12 [1,4,0,3,9,11,10,7,0,6,2] [] [] t137411 = true := by
  dsimp only [t137411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172060_ok]
  decide +kernel
def t137410 : CertTree := (.dual 11 [(1,p 0x2e5a503c73143988),(1,p 0x2e52503c73143188)] [])
theorem t137410_ok : checkTreeNode 12 85 12 [1,4,11,3,9,0,10,7,0,6,2] [] [] t137410 = true := by
  decide +kernel
def t137409 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t137409_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,10,7,0,6,2] [11] [] t137409 = true := by
  decide +kernel
def t137408 : CertTree := (.conflictDup 4 6 8 11)
theorem t137408_ok : checkTreeNode 12 85 12 [1,4,0,3,9,10,0,7,11,6,2] [] [] t137408 = true := by
  decide +kernel
def t137407 : CertTree := (.advance 3 5 t172059)
theorem t137407_ok : checkTreeNode 12 85 12 [1,4,0,3,9,10,11,7,0,6,2] [] [] t137407 = true := by
  dsimp only [t137407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172059_ok]
  decide +kernel
def t137406 : CertTree := (.conflictDup 0 4 4 6)
theorem t137406_ok : checkTreeNode 12 85 12 [1,4,11,3,9,10,0,7,0,6,2] [] [] t137406 = true := by
  decide +kernel
def t137405 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t137405_ok : checkTreeNode 12 85 12 [1,4,0,3,9,10,0,7,0,6,2] [11] [] t137405 = true := by
  decide +kernel
def t137404 : CertTree := (.branch false t172056 [(2,t172057),(5,t172058)])
theorem t137404_ok : checkTreeNode 12 85 12 [1,4,0,3,10,0,7,11,9,6,2] [] [] t137404 = true := by
  dsimp only [t137404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172056_ok,t172057_ok,t172058_ok]
  decide +kernel
def t137403 : CertTree := (.branch false t172053 [(2,t172054),(7,t172055)])
theorem t137403_ok : checkTreeNode 12 85 12 [1,4,0,3,10,11,7,0,9,6,2] [] [] t137403 = true := by
  dsimp only [t137403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172053_ok,t172054_ok,t172055_ok]
  decide +kernel
def t137402 : CertTree := (.conflictDup 1 3 8 10)
theorem t137402_ok : checkTreeNode 12 85 12 [1,4,11,3,10,0,7,0,9,6,2] [] [] t137402 = true := by
  decide +kernel
def t137401 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t137401_ok : checkTreeNode 12 85 12 [1,4,0,3,10,0,7,0,9,6,2] [11] [] t137401 = true := by
  decide +kernel
def t137400 : CertTree := (.conflictDup 5 7 8 10)
theorem t137400_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,7,9,11,6,2] [] [] t137400 = true := by
  decide +kernel
def t137399 : CertTree := (.branch false t172050 [(2,t172051),(8,t172052)])
theorem t137399_ok : checkTreeNode 12 85 12 [1,4,0,3,11,10,7,9,0,6,2] [] [] t137399 = true := by
  dsimp only [t137399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172050_ok,t172051_ok,t172052_ok]
  decide +kernel
def t137398 : CertTree := (.conflictDup 0 3 6 8)
theorem t137398_ok : checkTreeNode 12 85 12 [1,4,11,3,0,10,7,9,0,6,2] [] [] t137398 = true := by
  decide +kernel
def t137397 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137397_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,7,9,0,6,2] [11] [] t137397 = true := by
  decide +kernel
def t137396 : CertTree := (.branch false t172047 [(2,t172048),(5,t172049)])
theorem t137396_ok : checkTreeNode 12 85 12 [1,4,0,3,10,0,7,9,11,6,2] [] [] t137396 = true := by
  dsimp only [t137396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172047_ok,t172048_ok,t172049_ok]
  decide +kernel
def t137395 : CertTree := (.branch false t172044 [(2,t172045),(8,t172046)])
theorem t137395_ok : checkTreeNode 12 85 12 [1,4,0,3,10,11,7,9,0,6,2] [] [] t137395 = true := by
  dsimp only [t137395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172044_ok,t172045_ok,t172046_ok]
  decide +kernel
def t137394 : CertTree := (.conflictDup 0 3 6 8)
theorem t137394_ok : checkTreeNode 12 85 12 [1,4,11,3,10,0,7,9,0,6,2] [] [] t137394 = true := by
  decide +kernel
def t137393 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t137393_ok : checkTreeNode 12 85 12 [1,4,0,3,10,0,7,9,0,6,2] [11] [] t137393 = true := by
  decide +kernel
def t137392 : CertTree := (.conflictDup 6 8 8 10)
theorem t137392_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,7,10,11,6,2] [] [] t137392 = true := by
  decide +kernel
def t137391 : CertTree := (.branch false t172041 [(2,t172042),(8,t172043)])
theorem t137391_ok : checkTreeNode 12 85 12 [1,4,0,3,11,9,7,10,0,6,2] [] [] t137391 = true := by
  dsimp only [t137391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172041_ok,t172042_ok,t172043_ok]
  decide +kernel
def t137390 : CertTree := (.conflictDup 0 3 5 7)
theorem t137390_ok : checkTreeNode 12 85 12 [1,4,11,3,0,9,7,10,0,6,2] [] [] t137390 = true := by
  decide +kernel
def t137389 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137389_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,7,10,0,6,2] [11] [] t137389 = true := by
  decide +kernel
def t137388 : CertTree := (.conflictDup 4 6 8 11)
theorem t137388_ok : checkTreeNode 12 85 12 [1,4,0,3,10,9,7,0,11,6,2] [] [] t137388 = true := by
  decide +kernel
def t137387 : CertTree := (.branch false t172038 [(2,t172039),(8,t172040)])
theorem t137387_ok : checkTreeNode 12 85 12 [1,4,0,3,10,9,7,11,0,6,2] [] [] t137387 = true := by
  dsimp only [t137387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172038_ok,t172039_ok,t172040_ok]
  decide +kernel
def t137386 : CertTree := (.conflictDup 0 3 5 7)
theorem t137386_ok : checkTreeNode 12 85 12 [1,4,11,3,10,9,7,0,0,6,2] [] [] t137386 = true := by
  decide +kernel
def t137385 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t137385_ok : checkTreeNode 12 85 12 [1,4,0,3,10,9,7,0,0,6,2] [11] [] t137385 = true := by
  decide +kernel
def t137384 : CertTree := (.conflictDup 6 8 8 11)
theorem t137384_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,7,11,10,6,2] [] [] t137384 = true := by
  decide +kernel
def t137383 : CertTree := (.conflictDup 5 7 8 11)
theorem t137383_ok : checkTreeNode 12 85 12 [1,4,0,3,9,11,7,0,10,6,2] [] [] t137383 = true := by
  decide +kernel
def t137382 : CertTree := (.conflictDup 1 4 8 11)
theorem t137382_ok : checkTreeNode 12 85 12 [1,4,11,3,9,0,7,0,10,6,2] [] [] t137382 = true := by
  decide +kernel
def t137381 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t137381_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,7,0,10,6,2] [11] [] t137381 = true := by
  decide +kernel
def t137380 : CertTree := (.conflictDup 6 8 8 10)
theorem t137380_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,7,10,11,6,2] [] [] t137380 = true := by
  decide +kernel
def t137379 : CertTree := (.advance 3 5 t172037)
theorem t137379_ok : checkTreeNode 12 85 12 [1,4,0,3,9,11,7,10,0,6,2] [] [] t137379 = true := by
  dsimp only [t137379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172037_ok]
  decide +kernel
def t137378 : CertTree := (.dual 11 [(1,p 0x2e5a503c73143988),(1,p 0x2e52503c73143188)] [])
theorem t137378_ok : checkTreeNode 12 85 12 [1,4,11,3,9,0,7,10,0,6,2] [] [] t137378 = true := by
  decide +kernel
def t137377 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t137377_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,7,10,0,6,2] [11] [] t137377 = true := by
  decide +kernel
def t137376 : CertTree := (.conflictDup 4 6 8 11)
theorem t137376_ok : checkTreeNode 12 85 12 [1,4,0,3,9,10,7,0,11,6,2] [] [] t137376 = true := by
  decide +kernel
def t137375 : CertTree := (.advance 3 5 t172036)
theorem t137375_ok : checkTreeNode 12 85 12 [1,4,0,3,9,10,7,11,0,6,2] [] [] t137375 = true := by
  dsimp only [t137375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172036_ok]
  decide +kernel
def t137374 : CertTree := (.conflictDup 0 4 4 6)
theorem t137374_ok : checkTreeNode 12 85 12 [1,4,11,3,9,10,7,0,0,6,2] [] [] t137374 = true := by
  decide +kernel
def t137373 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t137373_ok : checkTreeNode 12 85 12 [1,4,0,3,9,10,7,0,0,6,2] [11] [] t137373 = true := by
  decide +kernel
def t137372 : CertTree := (.branch false t172033 [(2,t172034),(4,t172035)])
theorem t137372_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,11,10,9,6,2] [] [] t137372 = true := by
  dsimp only [t137372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172033_ok,t172034_ok,t172035_ok]
  decide +kernel
def t137371 : CertTree := (.branch false t172030 [(2,t172031),(6,t172032)])
theorem t137371_ok : checkTreeNode 12 85 12 [1,4,0,3,11,7,0,10,9,6,2] [] [] t137371 = true := by
  dsimp only [t137371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172030_ok,t172031_ok,t172032_ok]
  decide +kernel
def t137370 : CertTree := (.conflictDup 1 3 8 10)
theorem t137370_ok : checkTreeNode 12 85 12 [1,4,11,3,0,7,0,10,9,6,2] [] [] t137370 = true := by
  decide +kernel
def t137369 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137369_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,0,10,9,6,2] [11] [] t137369 = true := by
  decide +kernel
def t137368 : CertTree := (.conflictDup 5 7 8 11)
theorem t137368_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,11,9,10,6,2] [] [] t137368 = true := by
  decide +kernel
def t137367 : CertTree := (.conflictDup 4 6 8 11)
theorem t137367_ok : checkTreeNode 12 85 12 [1,4,0,3,11,7,0,9,10,6,2] [] [] t137367 = true := by
  decide +kernel
def t137366 : CertTree := (.conflictDup 1 4 8 11)
theorem t137366_ok : checkTreeNode 12 85 12 [1,4,11,3,0,7,0,9,10,6,2] [] [] t137366 = true := by
  decide +kernel
def t137365 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137365_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,0,9,10,6,2] [11] [] t137365 = true := by
  decide +kernel
def t137364 : CertTree := (.conflictDup 6 8 8 11)
theorem t137364_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,10,9,11,6,2] [] [] t137364 = true := by
  decide +kernel
def t137363 : CertTree := (.branch false t172027 [(2,t172028),(8,t172029)])
theorem t137363_ok : checkTreeNode 12 85 12 [1,4,0,3,11,7,10,9,0,6,2] [] [] t137363 = true := by
  dsimp only [t137363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172027_ok,t172028_ok,t172029_ok]
  decide +kernel
def t137362 : CertTree := (.conflictDup 0 4 6 8)
theorem t137362_ok : checkTreeNode 12 85 12 [1,4,11,3,0,7,10,9,0,6,2] [] [] t137362 = true := by
  decide +kernel
def t137361 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137361_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,10,9,0,6,2] [11] [] t137361 = true := by
  decide +kernel
def t137360 : CertTree := (.conflictDup 4 6 8 10)
theorem t137360_ok : checkTreeNode 12 85 12 [1,4,0,3,10,7,0,9,11,6,2] [] [] t137360 = true := by
  decide +kernel
def t137359 : CertTree := (.conflictDup 3 6 6 8)
theorem t137359_ok : checkTreeNode 12 85 12 [1,4,0,3,10,7,11,9,0,6,2] [] [] t137359 = true := by
  decide +kernel
def t137358 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t137358_ok : checkTreeNode 12 85 12 [1,4,11,3,10,7,0,9,0,6,2] [] [] t137358 = true := by
  decide +kernel
def t137357 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t137357_ok : checkTreeNode 12 85 12 [1,4,0,3,10,7,0,9,0,6,2] [11] [] t137357 = true := by
  decide +kernel
def t137356 : CertTree := (.conflictDup 6 8 8 11)
theorem t137356_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,9,10,11,6,2] [] [] t137356 = true := by
  decide +kernel
def t137355 : CertTree := (.branch false t172024 [(2,t172025),(8,t172026)])
theorem t137355_ok : checkTreeNode 12 85 12 [1,4,0,3,11,7,9,10,0,6,2] [] [] t137355 = true := by
  dsimp only [t137355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172024_ok,t172025_ok,t172026_ok]
  decide +kernel
def t137354 : CertTree := (.conflictDup 0 4 6 8)
theorem t137354_ok : checkTreeNode 12 85 12 [1,4,11,3,0,7,9,10,0,6,2] [] [] t137354 = true := by
  decide +kernel
def t137353 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137353_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,9,10,0,6,2] [11] [] t137353 = true := by
  decide +kernel
def t137352 : CertTree := (.conflictDup 4 6 8 10)
theorem t137352_ok : checkTreeNode 12 85 12 [1,4,0,3,10,7,9,0,11,6,2] [] [] t137352 = true := by
  decide +kernel
def t137351 : CertTree := (.conflictDup 3 6 6 8)
theorem t137351_ok : checkTreeNode 12 85 12 [1,4,0,3,10,7,9,11,0,6,2] [] [] t137351 = true := by
  decide +kernel
def t137350 : CertTree := (.conflictDup 0 3 5 7)
theorem t137350_ok : checkTreeNode 12 85 12 [1,4,11,3,10,7,9,0,0,6,2] [] [] t137350 = true := by
  decide +kernel
def t137349 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t137349_ok : checkTreeNode 12 85 12 [1,4,0,3,10,7,9,0,0,6,2] [11] [] t137349 = true := by
  decide +kernel
def t137348 : CertTree := (.conflictDup 3 6 8 11)
theorem t137348_ok : checkTreeNode 12 85 12 [1,4,0,3,9,7,0,10,11,6,2] [] [] t137348 = true := by
  decide +kernel
def t137347 : CertTree := (.advance 3 5 t172023)
theorem t137347_ok : checkTreeNode 12 85 12 [1,4,0,3,9,7,11,10,0,6,2] [] [] t137347 = true := by
  dsimp only [t137347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172023_ok]
  decide +kernel
def t137346 : CertTree := (.conflictDup 0 3 4 6)
theorem t137346_ok : checkTreeNode 12 85 12 [1,4,11,3,9,7,0,10,0,6,2] [] [] t137346 = true := by
  decide +kernel
def t137345 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t137345_ok : checkTreeNode 12 85 12 [1,4,0,3,9,7,0,10,0,6,2] [11] [] t137345 = true := by
  decide +kernel
def t137344 : CertTree := (.conflictDup 3 6 8 11)
theorem t137344_ok : checkTreeNode 12 85 12 [1,4,0,3,9,7,10,0,11,6,2] [] [] t137344 = true := by
  decide +kernel
def t137343 : CertTree := (.advance 3 5 t172022)
theorem t137343_ok : checkTreeNode 12 85 12 [1,4,0,3,9,7,10,11,0,6,2] [] [] t137343 = true := by
  dsimp only [t137343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172022_ok]
  decide +kernel
def t137342 : CertTree := (.conflictDup 0 3 4 6)
theorem t137342_ok : checkTreeNode 12 85 12 [1,4,11,3,9,7,10,0,0,6,2] [] [] t137342 = true := by
  decide +kernel
def t137341 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t137341_ok : checkTreeNode 12 85 12 [1,4,0,3,9,7,10,0,0,6,2] [11] [] t137341 = true := by
  decide +kernel
def t98933 : CertTree := (.conflictDup 6 8 8 11)
theorem t98933_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,10,7,9,6,2] [] [] t98933 = true := by
  decide +kernel
def t98932 : CertTree := (.branch false t137441 [(2,t137442),(4,t137443),(6,t137444)])
theorem t98932_ok : checkTreeNode 12 85 11 [1,4,0,3,0,10,0,7,9,6,2] [] [] t98932 = true := by
  dsimp only [t98932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137441_ok,t137442_ok,t137443_ok,t137444_ok]
  decide +kernel
def t98931 : CertTree := (.branch false t137437 [(2,t137438),(5,t137439),(6,t137440)])
theorem t98931_ok : checkTreeNode 12 85 11 [1,4,0,3,10,0,0,7,9,6,2] [] [] t98931 = true := by
  dsimp only [t98931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137437_ok,t137438_ok,t137439_ok,t137440_ok]
  decide +kernel
def t98930 : CertTree := (.conflictDup 1 4 8 11)
theorem t98930_ok : checkTreeNode 12 85 11 [1,4,10,3,0,0,0,7,9,6,2] [] [] t98930 = true := by
  decide +kernel
def t98929 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t98929_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,0,7,9,6,2] [10] [] t98929 = true := by
  decide +kernel
def t98928 : CertTree := (.conflictDup 6 8 8 10)
theorem t98928_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,9,7,10,6,2] [] [] t98928 = true := by
  decide +kernel
def t98927 : CertTree := (.branch false t137433 [(2,t137434),(4,t137435),(8,t137436)])
theorem t98927_ok : checkTreeNode 12 85 11 [1,4,0,3,0,10,9,7,0,6,2] [] [] t98927 = true := by
  dsimp only [t98927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137433_ok,t137434_ok,t137435_ok,t137436_ok]
  decide +kernel
def t98926 : CertTree := (.branch false t137429 [(2,t137430),(5,t137431),(8,t137432)])
theorem t98926_ok : checkTreeNode 12 85 11 [1,4,0,3,10,0,9,7,0,6,2] [] [] t98926 = true := by
  dsimp only [t98926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137429_ok,t137430_ok,t137431_ok,t137432_ok]
  decide +kernel
def t98925 : CertTree := (.dual 5 [(1,p 0x5c94a079a2948),(1,p 0x94a46962948)] [])
theorem t98925_ok : checkTreeNode 12 85 11 [1,4,10,3,0,0,9,7,0,6,2] [] [] t98925 = true := by
  decide +kernel
def t98924 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t98924_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,9,7,0,6,2] [10] [] t98924 = true := by
  decide +kernel
def t98923 : CertTree := (.branch false t137425 [(2,t137426),(4,t137427),(6,t137428)])
theorem t98923_ok : checkTreeNode 12 85 11 [1,4,0,3,0,9,0,7,10,6,2] [] [] t98923 = true := by
  dsimp only [t98923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137425_ok,t137426_ok,t137427_ok,t137428_ok]
  decide +kernel
def t98922 : CertTree := (.branch false t137421 [(2,t137422),(4,t137423),(8,t137424)])
theorem t98922_ok : checkTreeNode 12 85 11 [1,4,0,3,0,9,10,7,0,6,2] [] [] t98922 = true := by
  dsimp only [t98922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137421_ok,t137422_ok,t137423_ok,t137424_ok]
  decide +kernel
def t98921 : CertTree := (.branch false t137417 [(2,t137418),(6,t137419),(8,t137420)])
theorem t98921_ok : checkTreeNode 12 85 11 [1,4,0,3,10,9,0,7,0,6,2] [] [] t98921 = true := by
  dsimp only [t98921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137417_ok,t137418_ok,t137419_ok,t137420_ok]
  decide +kernel
def t98920 : CertTree := (.dual 8 [(1,p 0x1725282241cc3462902946),(1,p 0xb9294111ce61a2948)] [])
theorem t98920_ok : checkTreeNode 12 85 11 [1,4,10,3,0,9,0,7,0,6,2] [] [] t98920 = true := by
  decide +kernel
def t98919 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98919_ok : checkTreeNode 12 85 11 [1,4,0,3,0,9,0,7,0,6,2] [10] [] t98919 = true := by
  decide +kernel
def t98918 : CertTree := (.branch false t137413 [(2,t137414),(5,t137415),(6,t137416)])
theorem t98918_ok : checkTreeNode 12 85 11 [1,4,0,3,9,0,0,7,10,6,2] [] [] t98918 = true := by
  dsimp only [t98918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137413_ok,t137414_ok,t137415_ok,t137416_ok]
  decide +kernel
def t98917 : CertTree := (.branch false t137409 [(2,t137410),(5,t137411),(8,t137412)])
theorem t98917_ok : checkTreeNode 12 85 11 [1,4,0,3,9,0,10,7,0,6,2] [] [] t98917 = true := by
  dsimp only [t98917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137409_ok,t137410_ok,t137411_ok,t137412_ok]
  decide +kernel
def t98916 : CertTree := (.branch false t137405 [(2,t137406),(6,t137407),(8,t137408)])
theorem t98916_ok : checkTreeNode 12 85 11 [1,4,0,3,9,10,0,7,0,6,2] [] [] t98916 = true := by
  dsimp only [t98916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137405_ok,t137406_ok,t137407_ok,t137408_ok]
  decide +kernel
def t98915 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t98915_ok : checkTreeNode 12 85 11 [1,4,10,3,9,0,0,7,0,6,2] [] [] t98915 = true := by
  decide +kernel
def t98914 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t98914_ok : checkTreeNode 12 85 11 [1,4,0,3,9,0,0,7,0,6,2] [10] [] t98914 = true := by
  decide +kernel
def t98913 : CertTree := (.conflictDup 6 8 8 11)
theorem t98913_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,7,10,9,6,2] [] [] t98913 = true := by
  decide +kernel
def t98912 : CertTree := (.conflictDup 5 7 8 11)
theorem t98912_ok : checkTreeNode 12 85 11 [1,4,0,3,0,10,7,0,9,6,2] [] [] t98912 = true := by
  decide +kernel
def t98911 : CertTree := (.branch false t137401 [(2,t137402),(5,t137403),(7,t137404)])
theorem t98911_ok : checkTreeNode 12 85 11 [1,4,0,3,10,0,7,0,9,6,2] [] [] t98911 = true := by
  dsimp only [t98911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137401_ok,t137402_ok,t137403_ok,t137404_ok]
  decide +kernel
def t98910 : CertTree := (.conflictDup 1 4 8 11)
theorem t98910_ok : checkTreeNode 12 85 11 [1,4,10,3,0,0,7,0,9,6,2] [] [] t98910 = true := by
  decide +kernel
def t98909 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t98909_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,7,0,9,6,2] [10] [] t98909 = true := by
  decide +kernel
def t98908 : CertTree := (.conflictDup 6 8 8 10)
theorem t98908_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,7,9,10,6,2] [] [] t98908 = true := by
  decide +kernel
def t98907 : CertTree := (.branch false t137397 [(2,t137398),(4,t137399),(8,t137400)])
theorem t98907_ok : checkTreeNode 12 85 11 [1,4,0,3,0,10,7,9,0,6,2] [] [] t98907 = true := by
  dsimp only [t98907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137397_ok,t137398_ok,t137399_ok,t137400_ok]
  decide +kernel
def t98906 : CertTree := (.branch false t137393 [(2,t137394),(5,t137395),(8,t137396)])
theorem t98906_ok : checkTreeNode 12 85 11 [1,4,0,3,10,0,7,9,0,6,2] [] [] t98906 = true := by
  dsimp only [t98906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137393_ok,t137394_ok,t137395_ok,t137396_ok]
  decide +kernel
def t98905 : CertTree := (.dual 5 [(1,p 0x5c94a079a2948),(1,p 0x94a46962948)] [])
theorem t98905_ok : checkTreeNode 12 85 11 [1,4,10,3,0,0,7,9,0,6,2] [] [] t98905 = true := by
  decide +kernel
def t98904 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t98904_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,7,9,0,6,2] [10] [] t98904 = true := by
  decide +kernel
def t98903 : CertTree := (.conflictDup 5 7 8 10)
theorem t98903_ok : checkTreeNode 12 85 11 [1,4,0,3,0,9,7,0,10,6,2] [] [] t98903 = true := by
  decide +kernel
def t98902 : CertTree := (.branch false t137389 [(2,t137390),(4,t137391),(8,t137392)])
theorem t98902_ok : checkTreeNode 12 85 11 [1,4,0,3,0,9,7,10,0,6,2] [] [] t98902 = true := by
  dsimp only [t98902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137389_ok,t137390_ok,t137391_ok,t137392_ok]
  decide +kernel
def t98901 : CertTree := (.branch false t137385 [(2,t137386),(7,t137387),(8,t137388)])
theorem t98901_ok : checkTreeNode 12 85 11 [1,4,0,3,10,9,7,0,0,6,2] [] [] t98901 = true := by
  dsimp only [t98901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137385_ok,t137386_ok,t137387_ok,t137388_ok]
  decide +kernel
def t98900 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t98900_ok : checkTreeNode 12 85 11 [1,4,10,3,0,9,7,0,0,6,2] [] [] t98900 = true := by
  decide +kernel
def t98899 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t98899_ok : checkTreeNode 12 85 11 [1,4,0,3,0,9,7,0,0,6,2] [10] [] t98899 = true := by
  decide +kernel
def t98898 : CertTree := (.branch false t137381 [(2,t137382),(5,t137383),(7,t137384)])
theorem t98898_ok : checkTreeNode 12 85 11 [1,4,0,3,9,0,7,0,10,6,2] [] [] t98898 = true := by
  dsimp only [t98898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137381_ok,t137382_ok,t137383_ok,t137384_ok]
  decide +kernel
def t98897 : CertTree := (.branch false t137377 [(2,t137378),(5,t137379),(8,t137380)])
theorem t98897_ok : checkTreeNode 12 85 11 [1,4,0,3,9,0,7,10,0,6,2] [] [] t98897 = true := by
  dsimp only [t98897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137377_ok,t137378_ok,t137379_ok,t137380_ok]
  decide +kernel
def t98896 : CertTree := (.branch false t137373 [(2,t137374),(7,t137375),(8,t137376)])
theorem t98896_ok : checkTreeNode 12 85 11 [1,4,0,3,9,10,7,0,0,6,2] [] [] t98896 = true := by
  dsimp only [t98896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137373_ok,t137374_ok,t137375_ok,t137376_ok]
  decide +kernel
def t98895 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t98895_ok : checkTreeNode 12 85 11 [1,4,10,3,9,0,7,0,0,6,2] [] [] t98895 = true := by
  decide +kernel
def t98894 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t98894_ok : checkTreeNode 12 85 11 [1,4,0,3,9,0,7,0,0,6,2] [10] [] t98894 = true := by
  decide +kernel
def t98893 : CertTree := (.branch false t137369 [(2,t137370),(4,t137371),(6,t137372)])
theorem t98893_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,0,10,9,6,2] [] [] t98893 = true := by
  dsimp only [t98893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137369_ok,t137370_ok,t137371_ok,t137372_ok]
  decide +kernel
def t98892 : CertTree := (.conflictDup 5 7 8 11)
theorem t98892_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,10,0,9,6,2] [] [] t98892 = true := by
  decide +kernel
def t98891 : CertTree := (.conflictDup 4 6 8 11)
theorem t98891_ok : checkTreeNode 12 85 11 [1,4,0,3,10,7,0,0,9,6,2] [] [] t98891 = true := by
  decide +kernel
def t98890 : CertTree := (.conflictDup 1 4 8 11)
theorem t98890_ok : checkTreeNode 12 85 11 [1,4,10,3,0,7,0,0,9,6,2] [] [] t98890 = true := by
  decide +kernel
def t98889 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t98889_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,0,0,9,6,2] [10] [] t98889 = true := by
  decide +kernel
def t98888 : CertTree := (.branch false t137365 [(2,t137366),(4,t137367),(6,t137368)])
theorem t98888_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,0,9,10,6,2] [] [] t98888 = true := by
  dsimp only [t98888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137365_ok,t137366_ok,t137367_ok,t137368_ok]
  decide +kernel
def t98887 : CertTree := (.branch false t137361 [(2,t137362),(4,t137363),(8,t137364)])
theorem t98887_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,10,9,0,6,2] [] [] t98887 = true := by
  dsimp only [t98887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137361_ok,t137362_ok,t137363_ok,t137364_ok]
  decide +kernel
def t98886 : CertTree := (.branch false t137357 [(2,t137358),(6,t137359),(8,t137360)])
theorem t98886_ok : checkTreeNode 12 85 11 [1,4,0,3,10,7,0,9,0,6,2] [] [] t98886 = true := by
  dsimp only [t98886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137357_ok,t137358_ok,t137359_ok,t137360_ok]
  decide +kernel
def t98885 : CertTree := (.dual 8 [(1,p 0x1725282241cc3462902946),(1,p 0xb9294111ce61a2948)] [])
theorem t98885_ok : checkTreeNode 12 85 11 [1,4,10,3,0,7,0,9,0,6,2] [] [] t98885 = true := by
  decide +kernel
def t98884 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98884_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,0,9,0,6,2] [10] [] t98884 = true := by
  decide +kernel
def t98883 : CertTree := (.conflictDup 5 7 8 10)
theorem t98883_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,9,0,10,6,2] [] [] t98883 = true := by
  decide +kernel
def t98882 : CertTree := (.branch false t137353 [(2,t137354),(4,t137355),(8,t137356)])
theorem t98882_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,9,10,0,6,2] [] [] t98882 = true := by
  dsimp only [t98882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137353_ok,t137354_ok,t137355_ok,t137356_ok]
  decide +kernel
def t98881 : CertTree := (.branch false t137349 [(2,t137350),(7,t137351),(8,t137352)])
theorem t98881_ok : checkTreeNode 12 85 11 [1,4,0,3,10,7,9,0,0,6,2] [] [] t98881 = true := by
  dsimp only [t98881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137349_ok,t137350_ok,t137351_ok,t137352_ok]
  decide +kernel
def t98880 : CertTree := (.dual 8 [(1,p 0xbaa420e21061a3148),(1,p 0xba2420e21061a3148)] [])
theorem t98880_ok : checkTreeNode 12 85 11 [1,4,10,3,0,7,9,0,0,6,2] [] [] t98880 = true := by
  decide +kernel
def t98879 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t98879_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,9,0,0,6,2] [10] [] t98879 = true := by
  decide +kernel
def t98878 : CertTree := (.conflictDup 4 6 8 10)
theorem t98878_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,0,0,10,6,2] [] [] t98878 = true := by
  decide +kernel
def t98877 : CertTree := (.branch false t137345 [(2,t137346),(6,t137347),(8,t137348)])
theorem t98877_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,0,10,0,6,2] [] [] t98877 = true := by
  dsimp only [t98877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137345_ok,t137346_ok,t137347_ok,t137348_ok]
  decide +kernel
def t98876 : CertTree := (.branch false t137341 [(2,t137342),(7,t137343),(8,t137344)])
theorem t98876_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,10,0,0,6,2] [] [] t98876 = true := by
  dsimp only [t98876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137341_ok,t137342_ok,t137343_ok,t137344_ok]
  decide +kernel
def t98875 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t98875_ok : checkTreeNode 12 85 11 [1,4,10,3,9,7,0,0,0,6,2] [] [] t98875 = true := by
  decide +kernel
def t98874 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t98874_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,0,0,0,6,2] [10] [] t98874 = true := by
  decide +kernel
def t60989 : CertTree := (.branch false t98929 [(2,t98930),(4,t98931),(5,t98932),(6,t98933)])
theorem t60989_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,0,7,9,6,2] [] [] t60989 = true := by
  dsimp only [t60989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98929_ok,t98930_ok,t98931_ok,t98932_ok,t98933_ok]
  decide +kernel
def t60988 : CertTree := (.branch false t98924 [(2,t98925),(4,t98926),(5,t98927),(8,t98928)])
theorem t60988_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,9,7,0,6,2] [] [] t60988 = true := by
  dsimp only [t60988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98924_ok,t98925_ok,t98926_ok,t98927_ok,t98928_ok]
  decide +kernel
def t60987 : CertTree := (.branch false t98919 [(2,t98920),(4,t98921),(6,t98922),(8,t98923)])
theorem t60987_ok : checkTreeNode 12 85 10 [1,4,0,3,0,9,0,7,0,6,2] [] [] t60987 = true := by
  dsimp only [t60987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98919_ok,t98920_ok,t98921_ok,t98922_ok,t98923_ok]
  decide +kernel
def t60986 : CertTree := (.branch false t98914 [(2,t98915),(5,t98916),(6,t98917),(8,t98918)])
theorem t60986_ok : checkTreeNode 12 85 10 [1,4,0,3,9,0,0,7,0,6,2] [] [] t60986 = true := by
  dsimp only [t60986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98914_ok,t98915_ok,t98916_ok,t98917_ok,t98918_ok]
  decide +kernel
def t60985 : CertTree := (.dual 3 [(1,p 0x2d292279a2948)] [])
theorem t60985_ok : checkTreeNode 12 85 10 [1,4,9,3,0,0,0,7,0,6,2] [] [] t60985 = true := by
  decide +kernel
def t60984 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t60984_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,0,7,0,6,2] [9] [] t60984 = true := by
  decide +kernel
def t60983 : CertTree := (.branch false t98909 [(2,t98910),(4,t98911),(5,t98912),(7,t98913)])
theorem t60983_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,7,0,9,6,2] [] [] t60983 = true := by
  dsimp only [t60983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98909_ok,t98910_ok,t98911_ok,t98912_ok,t98913_ok]
  decide +kernel
def t60982 : CertTree := (.branch false t98904 [(2,t98905),(4,t98906),(5,t98907),(8,t98908)])
theorem t60982_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,7,9,0,6,2] [] [] t60982 = true := by
  dsimp only [t60982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98904_ok,t98905_ok,t98906_ok,t98907_ok,t98908_ok]
  decide +kernel
def t60981 : CertTree := (.branch false t98899 [(2,t98900),(4,t98901),(7,t98902),(8,t98903)])
theorem t60981_ok : checkTreeNode 12 85 10 [1,4,0,3,0,9,7,0,0,6,2] [] [] t60981 = true := by
  dsimp only [t60981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98899_ok,t98900_ok,t98901_ok,t98902_ok,t98903_ok]
  decide +kernel
def t60980 : CertTree := (.branch false t98894 [(2,t98895),(5,t98896),(7,t98897),(8,t98898)])
theorem t60980_ok : checkTreeNode 12 85 10 [1,4,0,3,9,0,7,0,0,6,2] [] [] t60980 = true := by
  dsimp only [t60980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98894_ok,t98895_ok,t98896_ok,t98897_ok,t98898_ok]
  decide +kernel
def t60979 : CertTree := (.dual 10000 [(3333,p 0x1744841c7962948),(3334,p 0x21081a294a)] [])
theorem t60979_ok : checkTreeNode 12 85 10 [1,4,9,3,0,0,7,0,0,6,2] [] [] t60979 = true := by
  decide +kernel
def t60978 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t60978_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,7,0,0,6,2] [9] [] t60978 = true := by
  decide +kernel
def t60977 : CertTree := (.branch false t98889 [(2,t98890),(4,t98891),(6,t98892),(7,t98893)])
theorem t60977_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,0,0,9,6,2] [] [] t60977 = true := by
  dsimp only [t60977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98889_ok,t98890_ok,t98891_ok,t98892_ok,t98893_ok]
  decide +kernel
def t60976 : CertTree := (.branch false t98884 [(2,t98885),(4,t98886),(6,t98887),(8,t98888)])
theorem t60976_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,0,9,0,6,2] [] [] t60976 = true := by
  dsimp only [t60976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98884_ok,t98885_ok,t98886_ok,t98887_ok,t98888_ok]
  decide +kernel
def t60975 : CertTree := (.branch false t98879 [(2,t98880),(4,t98881),(7,t98882),(8,t98883)])
theorem t60975_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,9,0,0,6,2] [] [] t60975 = true := by
  dsimp only [t60975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98879_ok,t98880_ok,t98881_ok,t98882_ok,t98883_ok]
  decide +kernel
def t60974 : CertTree := (.branch false t98874 [(2,t98875),(6,t98876),(7,t98877),(8,t98878)])
theorem t60974_ok : checkTreeNode 12 85 10 [1,4,0,3,9,7,0,0,0,6,2] [] [] t60974 = true := by
  dsimp only [t60974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98874_ok,t98875_ok,t98876_ok,t98877_ok,t98878_ok]
  decide +kernel
def t60973 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t60973_ok : checkTreeNode 12 85 10 [1,4,9,3,0,7,0,0,0,6,2] [] [] t60973 = true := by
  decide +kernel
def t60972 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t60972_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,0,0,0,6,2] [9] [] t60972 = true := by
  decide +kernel
def t32353 : CertTree := (.branch false t60984 [(2,t60985),(4,t60986),(5,t60987),(6,t60988),(8,t60989)])
theorem t32353_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,0,7,0,6,2] [] [] t32353 = true := by
  dsimp only [t32353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60984_ok,t60985_ok,t60986_ok,t60987_ok,t60988_ok,t60989_ok]
  decide +kernel
def t32352 : CertTree := (.branch false t60978 [(2,t60979),(4,t60980),(5,t60981),(7,t60982),(8,t60983)])
theorem t32352_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,7,0,0,6,2] [] [] t32352 = true := by
  dsimp only [t32352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60978_ok,t60979_ok,t60980_ok,t60981_ok,t60982_ok,t60983_ok]
  decide +kernel
def t32351 : CertTree := (.branch false t60972 [(2,t60973),(4,t60974),(6,t60975),(7,t60976),(8,t60977)])
theorem t32351_ok : checkTreeNode 12 85 9 [1,4,0,3,0,7,0,0,0,6,2] [] [] t32351 = true := by
  dsimp only [t32351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60972_ok,t60973_ok,t60974_ok,t60975_ok,t60976_ok,t60977_ok]
  decide +kernel
def t16185 : CertTree := (.advance 9 11 t32353)
theorem t16185_ok : checkTreeNode 12 85 8 [1,4,0,3,0,0,0,7,0,6,2] [] [] t16185 = true := by
  dsimp only [t16185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32353_ok]
  decide +kernel
def t16184 : CertTree := (.advance 9 11 t32352)
theorem t16184_ok : checkTreeNode 12 85 8 [1,4,0,3,0,0,7,0,0,6,2] [] [] t16184 = true := by
  dsimp only [t16184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32352_ok]
  decide +kernel
def t16183 : CertTree := (.advance 9 11 t32351)
theorem t16183_ok : checkTreeNode 12 85 8 [1,4,0,3,0,7,0,0,0,6,2] [] [] t16183 = true := by
  dsimp only [t16183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32351_ok]
  decide +kernel
end Pure12L85
