import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210400 : CertTree := (.conflictDup 2 5 7 11)
theorem t210400_ok : checkTreeNode 12 85 17 [1,6,16,4,9,8,11,14,10,2,3] [] [] t210400 = true := by
  decide +kernel
def t210399 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210399_ok : checkTreeNode 12 85 17 [1,6,0,4,9,8,11,14,10,2,3] [16] [] t210399 = true := by
  decide +kernel
def t208840 : CertTree := (.conflictDup 2 5 7 11)
theorem t208840_ok : checkTreeNode 12 85 16 [1,6,13,4,12,10,8,15,9,2,3] [] [] t208840 = true := by
  decide +kernel
def t208839 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t208839_ok : checkTreeNode 12 85 16 [1,6,13,4,12,10,8,0,9,2,3] [15] [] t208839 = true := by
  decide +kernel
def t208838 : CertTree := (.conflictDup 1 4 7 10)
theorem t208838_ok : checkTreeNode 12 85 16 [1,6,15,4,10,8,9,12,11,2,3] [] [] t208838 = true := by
  decide +kernel
def t208837 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208837_ok : checkTreeNode 12 85 16 [1,6,0,4,10,8,9,12,11,2,3] [15] [] t208837 = true := by
  decide +kernel
def t208836 : CertTree := (.branch false t210399 [(2,t210400)])
theorem t208836_ok : checkTreeNode 12 85 16 [1,6,0,4,9,8,11,14,10,2,3] [] [] t208836 = true := by
  dsimp only [t208836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210399_ok,t210400_ok]
  decide +kernel
def t203569 : CertTree := (.conflictDup 4 6 7 11)
theorem t203569_ok : checkTreeNode 12 85 15 [1,6,0,4,9,14,11,8,10,2,3] [] [] t203569 = true := by
  decide +kernel
def t203568 : CertTree := (.conflictDup 1 3 7 10)
theorem t203568_ok : checkTreeNode 12 85 15 [1,6,14,4,9,0,11,8,10,2,3] [] [] t203568 = true := by
  decide +kernel
def t203567 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203567_ok : checkTreeNode 12 85 15 [1,6,0,4,9,0,11,8,10,2,3] [14] [] t203567 = true := by
  decide +kernel
def t203566 : CertTree := (.branch false t208839 [(7,t208840)])
theorem t203566_ok : checkTreeNode 12 85 15 [1,6,13,4,12,10,8,0,9,2,3] [] [] t203566 = true := by
  dsimp only [t203566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208839_ok,t208840_ok]
  decide +kernel
def t203565 : CertTree := (.conflictDup 4 6 7 10)
theorem t203565_ok : checkTreeNode 12 85 15 [1,6,0,4,9,14,8,11,10,2,3] [] [] t203565 = true := by
  decide +kernel
def t203564 : CertTree := (.conflictDup 0 3 7 9)
theorem t203564_ok : checkTreeNode 12 85 15 [1,6,14,4,9,0,8,11,10,2,3] [] [] t203564 = true := by
  decide +kernel
def t203563 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203563_ok : checkTreeNode 12 85 15 [1,6,0,4,9,0,8,11,10,2,3] [14] [] t203563 = true := by
  decide +kernel
def t203562 : CertTree := (.conflictDup 3 6 7 9)
theorem t203562_ok : checkTreeNode 12 85 15 [1,6,0,4,9,11,8,14,10,2,3] [] [] t203562 = true := by
  decide +kernel
def t203561 : CertTree := (.conflictDup 1 3 4 6)
theorem t203561_ok : checkTreeNode 12 85 15 [1,6,14,4,9,11,8,0,10,2,3] [] [] t203561 = true := by
  decide +kernel
def t203560 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203560_ok : checkTreeNode 12 85 15 [1,6,0,4,9,11,8,0,10,2,3] [14] [] t203560 = true := by
  decide +kernel
def t203559 : CertTree := (.branch false t208837 [(2,t208838)])
theorem t203559_ok : checkTreeNode 12 85 15 [1,6,0,4,10,8,9,12,11,2,3] [] [] t203559 = true := by
  dsimp only [t203559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208837_ok,t208838_ok]
  decide +kernel
def t203558 : CertTree := (.advance 8 11 t208836)
theorem t203558_ok : checkTreeNode 12 85 15 [1,6,0,4,9,8,11,14,10,2,3] [] [] t203558 = true := by
  dsimp only [t203558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208836_ok]
  decide +kernel
def t203557 : CertTree := (.conflictDup 0 3 3 6)
theorem t203557_ok : checkTreeNode 12 85 15 [1,6,14,4,9,8,11,0,10,2,3] [] [] t203557 = true := by
  decide +kernel
def t203556 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203556_ok : checkTreeNode 12 85 15 [1,6,0,4,9,8,11,0,10,2,3] [14] [] t203556 = true := by
  decide +kernel
def t191088 : CertTree := (.conflictDup 1 3 8 11)
theorem t191088_ok : checkTreeNode 12 85 14 [1,6,12,4,10,11,9,8,13,2,3] [] [] t191088 = true := by
  decide +kernel
def t191087 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t191087_ok : checkTreeNode 12 85 14 [1,6,12,4,10,11,9,8,0,2,3] [13] [] t191087 = true := by
  decide +kernel
def t191086 : CertTree := (.branch false t203567 [(2,t203568),(5,t203569)])
theorem t191086_ok : checkTreeNode 12 85 14 [1,6,0,4,9,0,11,8,10,2,3] [] [] t191086 = true := by
  dsimp only [t191086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203567_ok,t203568_ok,t203569_ok]
  decide +kernel
def t191085 : CertTree := (.conflictDup 3 6 6 10)
theorem t191085_ok : checkTreeNode 12 85 14 [1,6,0,4,13,12,8,10,9,2,3] [] [] t191085 = true := by
  decide +kernel
def t191084 : CertTree := (.conflictDup 0 4 7 11)
theorem t191084_ok : checkTreeNode 12 85 14 [1,6,13,4,0,12,8,10,9,2,3] [] [] t191084 = true := by
  decide +kernel
def t191083 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t191083_ok : checkTreeNode 12 85 14 [1,6,0,4,0,12,8,10,9,2,3] [13] [] t191083 = true := by
  decide +kernel
def t191082 : CertTree := (.conflictDup 5 7 7 10)
theorem t191082_ok : checkTreeNode 12 85 14 [1,6,0,4,12,13,8,10,9,2,3] [] [] t191082 = true := by
  decide +kernel
def t191081 : CertTree := (.conflictDup 0 4 7 11)
theorem t191081_ok : checkTreeNode 12 85 14 [1,6,13,4,12,0,8,10,9,2,3] [] [] t191081 = true := by
  decide +kernel
def t191080 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t191080_ok : checkTreeNode 12 85 14 [1,6,0,4,12,0,8,10,9,2,3] [13] [] t191080 = true := by
  decide +kernel
def t191079 : CertTree := (.conflictDup 4 6 7 10)
theorem t191079_ok : checkTreeNode 12 85 14 [1,6,0,4,13,10,8,12,9,2,3] [] [] t191079 = true := by
  decide +kernel
def t191078 : CertTree := (.conflictDup 1 4 7 10)
theorem t191078_ok : checkTreeNode 12 85 14 [1,6,13,4,0,10,8,12,9,2,3] [] [] t191078 = true := by
  decide +kernel
def t191077 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t191077_ok : checkTreeNode 12 85 14 [1,6,0,4,0,10,8,12,9,2,3] [13] [] t191077 = true := by
  decide +kernel
def t191076 : CertTree := (.conflictDup 4 6 7 9)
theorem t191076_ok : checkTreeNode 12 85 14 [1,6,0,4,12,10,8,13,9,2,3] [] [] t191076 = true := by
  decide +kernel
def t191075 : CertTree := (.advance 8 11 t203566)
theorem t191075_ok : checkTreeNode 12 85 14 [1,6,13,4,12,10,8,0,9,2,3] [] [] t191075 = true := by
  dsimp only [t191075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203566_ok]
  decide +kernel
def t191074 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t191074_ok : checkTreeNode 12 85 14 [1,6,0,4,12,10,8,0,9,2,3] [13] [] t191074 = true := by
  decide +kernel
def t191073 : CertTree := (.conflictDup 3 6 7 11)
theorem t191073_ok : checkTreeNode 12 85 14 [1,6,0,4,13,9,8,11,10,2,3] [] [] t191073 = true := by
  decide +kernel
def t191072 : CertTree := (.conflictDup 1 4 7 10)
theorem t191072_ok : checkTreeNode 12 85 14 [1,6,13,4,0,9,8,11,10,2,3] [] [] t191072 = true := by
  decide +kernel
def t191071 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t191071_ok : checkTreeNode 12 85 14 [1,6,0,4,0,9,8,11,10,2,3] [13] [] t191071 = true := by
  decide +kernel
def t191070 : CertTree := (.branch false t203563 [(2,t203564),(5,t203565)])
theorem t191070_ok : checkTreeNode 12 85 14 [1,6,0,4,9,0,8,11,10,2,3] [] [] t191070 = true := by
  dsimp only [t191070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203563_ok,t203564_ok,t203565_ok]
  decide +kernel
def t191069 : CertTree := (.branch false t203560 [(2,t203561),(7,t203562)])
theorem t191069_ok : checkTreeNode 12 85 14 [1,6,0,4,9,11,8,0,10,2,3] [] [] t191069 = true := by
  dsimp only [t191069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203560_ok,t203561_ok,t203562_ok]
  decide +kernel
def t191068 : CertTree := (.conflictDup 4 6 7 10)
theorem t191068_ok : checkTreeNode 12 85 14 [1,6,0,4,13,8,12,10,9,2,3] [] [] t191068 = true := by
  decide +kernel
def t191067 : CertTree := (.conflictDup 0 4 7 11)
theorem t191067_ok : checkTreeNode 12 85 14 [1,6,13,4,0,8,12,10,9,2,3] [] [] t191067 = true := by
  decide +kernel
def t191066 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t191066_ok : checkTreeNode 12 85 14 [1,6,0,4,0,8,12,10,9,2,3] [13] [] t191066 = true := by
  decide +kernel
def t191065 : CertTree := (.conflictDup 4 6 7 9)
theorem t191065_ok : checkTreeNode 12 85 14 [1,6,0,4,13,8,10,12,9,2,3] [] [] t191065 = true := by
  decide +kernel
def t191064 : CertTree := (.conflictDup 1 4 7 10)
theorem t191064_ok : checkTreeNode 12 85 14 [1,6,13,4,0,8,10,12,9,2,3] [] [] t191064 = true := by
  decide +kernel
def t191063 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t191063_ok : checkTreeNode 12 85 14 [1,6,0,4,0,8,10,12,9,2,3] [13] [] t191063 = true := by
  decide +kernel
def t191062 : CertTree := (.conflictDup 3 6 7 10)
theorem t191062_ok : checkTreeNode 12 85 14 [1,6,0,4,12,8,10,13,9,2,3] [] [] t191062 = true := by
  decide +kernel
def t191061 : CertTree := (.conflictDup 0 3 4 6)
theorem t191061_ok : checkTreeNode 12 85 14 [1,6,13,4,12,8,10,0,9,2,3] [] [] t191061 = true := by
  decide +kernel
def t191060 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t191060_ok : checkTreeNode 12 85 14 [1,6,0,4,12,8,10,0,9,2,3] [13] [] t191060 = true := by
  decide +kernel
def t191059 : CertTree := (.conflictDup 4 6 7 9)
theorem t191059_ok : checkTreeNode 12 85 14 [1,6,0,4,13,8,9,11,10,2,3] [] [] t191059 = true := by
  decide +kernel
def t191058 : CertTree := (.conflictDup 1 4 7 10)
theorem t191058_ok : checkTreeNode 12 85 14 [1,6,13,4,0,8,9,11,10,2,3] [] [] t191058 = true := by
  decide +kernel
def t191057 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t191057_ok : checkTreeNode 12 85 14 [1,6,0,4,0,8,9,11,10,2,3] [13] [] t191057 = true := by
  decide +kernel
def t191056 : CertTree := (.advance 3 5 t203559)
theorem t191056_ok : checkTreeNode 12 85 14 [1,6,0,4,10,8,9,12,11,2,3] [] [] t191056 = true := by
  dsimp only [t191056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203559_ok]
  decide +kernel
def t191055 : CertTree := (.branch false t203556 [(2,t203557),(7,t203558)])
theorem t191055_ok : checkTreeNode 12 85 14 [1,6,0,4,9,8,11,0,10,2,3] [] [] t191055 = true := by
  dsimp only [t191055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203556_ok,t203557_ok,t203558_ok]
  decide +kernel
def t166230 : CertTree := (.conflictDup 5 7 7 11)
theorem t166230_ok : checkTreeNode 12 85 13 [1,6,0,4,0,10,12,8,9,2,3] [] [] t166230 = true := by
  decide +kernel
def t166229 : CertTree := (.conflictDup 4 6 7 11)
theorem t166229_ok : checkTreeNode 12 85 13 [1,6,0,4,12,10,0,8,9,2,3] [] [] t166229 = true := by
  decide +kernel
def t166228 : CertTree := (.conflictDup 1 4 7 11)
theorem t166228_ok : checkTreeNode 12 85 13 [1,6,12,4,0,10,0,8,9,2,3] [] [] t166228 = true := by
  decide +kernel
def t166227 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t166227_ok : checkTreeNode 12 85 13 [1,6,0,4,0,10,0,8,9,2,3] [12] [] t166227 = true := by
  decide +kernel
def t166226 : CertTree := (.conflictDup 6 8 8 11)
theorem t166226_ok : checkTreeNode 12 85 13 [1,6,0,4,11,10,9,8,12,2,3] [] [] t166226 = true := by
  decide +kernel
def t166225 : CertTree := (.conflictDup 2 5 5 8)
theorem t166225_ok : checkTreeNode 12 85 13 [1,6,12,4,11,10,9,8,0,2,3] [] [] t166225 = true := by
  decide +kernel
def t166224 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166224_ok : checkTreeNode 12 85 13 [1,6,0,4,11,10,9,8,0,2,3] [12] [] t166224 = true := by
  decide +kernel
def t166223 : CertTree := (.conflictDup 5 7 7 10)
theorem t166223_ok : checkTreeNode 12 85 13 [1,6,0,4,10,12,9,8,11,2,3] [] [] t166223 = true := by
  decide +kernel
def t166222 : CertTree := (.conflictDup 2 4 8 11)
theorem t166222_ok : checkTreeNode 12 85 13 [1,6,12,4,10,0,9,8,11,2,3] [] [] t166222 = true := by
  decide +kernel
def t166221 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t166221_ok : checkTreeNode 12 85 13 [1,6,0,4,10,0,9,8,11,2,3] [12] [] t166221 = true := by
  decide +kernel
def t166220 : CertTree := (.conflictDup 6 8 8 11)
theorem t166220_ok : checkTreeNode 12 85 13 [1,6,0,4,10,11,9,8,12,2,3] [] [] t166220 = true := by
  decide +kernel
def t166219 : CertTree := (.branch false t191087 [(8,t191088)])
theorem t166219_ok : checkTreeNode 12 85 13 [1,6,12,4,10,11,9,8,0,2,3] [] [] t166219 = true := by
  dsimp only [t166219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191087_ok,t191088_ok]
  decide +kernel
def t166218 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166218_ok : checkTreeNode 12 85 13 [1,6,0,4,10,11,9,8,0,2,3] [12] [] t166218 = true := by
  decide +kernel
def t166217 : CertTree := (.conflictDup 4 6 7 9)
theorem t166217_ok : checkTreeNode 12 85 13 [1,6,0,4,11,9,10,8,12,2,3] [] [] t166217 = true := by
  decide +kernel
def t166216 : CertTree := (.conflictDup 1 3 6 8)
theorem t166216_ok : checkTreeNode 12 85 13 [1,6,12,4,11,9,10,8,0,2,3] [] [] t166216 = true := by
  decide +kernel
def t166215 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166215_ok : checkTreeNode 12 85 13 [1,6,0,4,11,9,10,8,0,2,3] [12] [] t166215 = true := by
  decide +kernel
def t166214 : CertTree := (.conflictDup 1 3 8 11)
theorem t166214_ok : checkTreeNode 12 85 13 [1,6,11,4,10,9,0,8,12,2,3] [] [] t166214 = true := by
  decide +kernel
def t166213 : CertTree := (.conflictDup 1 4 5 7)
theorem t166213_ok : checkTreeNode 12 85 13 [1,6,11,4,10,9,12,8,0,2,3] [] [] t166213 = true := by
  decide +kernel
def t166212 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166212_ok : checkTreeNode 12 85 13 [1,6,11,4,10,9,0,8,0,2,3] [12] [] t166212 = true := by
  decide +kernel
def t166211 : CertTree := (.advance 3 5 t191086)
theorem t166211_ok : checkTreeNode 12 85 13 [1,6,0,4,9,0,11,8,10,2,3] [] [] t166211 = true := by
  dsimp only [t166211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191086_ok]
  decide +kernel
def t166210 : CertTree := (.conflictDup 4 6 7 9)
theorem t166210_ok : checkTreeNode 12 85 13 [1,6,0,4,9,11,10,8,12,2,3] [] [] t166210 = true := by
  decide +kernel
def t166209 : CertTree := (.conflictDup 1 3 6 8)
theorem t166209_ok : checkTreeNode 12 85 13 [1,6,12,4,9,11,10,8,0,2,3] [] [] t166209 = true := by
  decide +kernel
def t166208 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166208_ok : checkTreeNode 12 85 13 [1,6,0,4,9,11,10,8,0,2,3] [12] [] t166208 = true := by
  decide +kernel
def t166207 : CertTree := (.conflictDup 0 4 7 9)
theorem t166207_ok : checkTreeNode 12 85 13 [1,6,9,4,0,11,10,8,12,2,3] [] [] t166207 = true := by
  decide +kernel
def t166206 : CertTree := (.conflictDup 0 3 3 5)
theorem t166206_ok : checkTreeNode 12 85 13 [1,6,9,4,12,11,10,8,0,2,3] [] [] t166206 = true := by
  decide +kernel
def t166205 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t166205_ok : checkTreeNode 12 85 13 [1,6,9,4,0,11,10,8,0,2,3] [12] [] t166205 = true := by
  decide +kernel
def t166204 : CertTree := (.branch false t191083 [(2,t191084),(4,t191085)])
theorem t166204_ok : checkTreeNode 12 85 13 [1,6,0,4,0,12,8,10,9,2,3] [] [] t166204 = true := by
  dsimp only [t166204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191083_ok,t191084_ok,t191085_ok]
  decide +kernel
def t166203 : CertTree := (.branch false t191080 [(2,t191081),(5,t191082)])
theorem t166203_ok : checkTreeNode 12 85 13 [1,6,0,4,12,0,8,10,9,2,3] [] [] t166203 = true := by
  dsimp only [t166203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191080_ok,t191081_ok,t191082_ok]
  decide +kernel
def t166202 : CertTree := (.conflictDup 0 3 7 9)
theorem t166202_ok : checkTreeNode 12 85 13 [1,6,12,4,0,0,8,10,9,2,3] [] [] t166202 = true := by
  decide +kernel
def t166201 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t166201_ok : checkTreeNode 12 85 13 [1,6,0,4,0,0,8,10,9,2,3] [12] [] t166201 = true := by
  decide +kernel
def t166200 : CertTree := (.branch false t191077 [(2,t191078),(4,t191079)])
theorem t166200_ok : checkTreeNode 12 85 13 [1,6,0,4,0,10,8,12,9,2,3] [] [] t166200 = true := by
  dsimp only [t166200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191077_ok,t191078_ok,t191079_ok]
  decide +kernel
def t166199 : CertTree := (.branch false t191074 [(2,t191075),(7,t191076)])
theorem t166199_ok : checkTreeNode 12 85 13 [1,6,0,4,12,10,8,0,9,2,3] [] [] t166199 = true := by
  dsimp only [t166199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191074_ok,t191075_ok,t191076_ok]
  decide +kernel
def t166198 : CertTree := (.conflictDup 1 3 5 7)
theorem t166198_ok : checkTreeNode 12 85 13 [1,6,12,4,0,10,8,0,9,2,3] [] [] t166198 = true := by
  decide +kernel
def t166197 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t166197_ok : checkTreeNode 12 85 13 [1,6,0,4,0,10,8,0,9,2,3] [12] [] t166197 = true := by
  decide +kernel
def t166196 : CertTree := (.conflictDup 3 5 8 11)
theorem t166196_ok : checkTreeNode 12 85 13 [1,6,0,4,12,10,8,9,11,2,3] [] [] t166196 = true := by
  decide +kernel
def t166195 : CertTree := (.conflictDup 2 4 8 11)
theorem t166195_ok : checkTreeNode 12 85 13 [1,6,12,4,0,10,8,9,11,2,3] [] [] t166195 = true := by
  decide +kernel
def t166194 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t166194_ok : checkTreeNode 12 85 13 [1,6,0,4,0,10,8,9,11,2,3] [12] [] t166194 = true := by
  decide +kernel
def t166193 : CertTree := (.conflictDup 6 8 8 11)
theorem t166193_ok : checkTreeNode 12 85 13 [1,6,0,4,11,10,8,9,12,2,3] [] [] t166193 = true := by
  decide +kernel
def t166192 : CertTree := (.conflictDup 2 5 5 8)
theorem t166192_ok : checkTreeNode 12 85 13 [1,6,12,4,11,10,8,9,0,2,3] [] [] t166192 = true := by
  decide +kernel
def t166191 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166191_ok : checkTreeNode 12 85 13 [1,6,0,4,11,10,8,9,0,2,3] [12] [] t166191 = true := by
  decide +kernel
def t166190 : CertTree := (.conflictDup 4 6 7 10)
theorem t166190_ok : checkTreeNode 12 85 13 [1,6,0,4,10,12,8,9,11,2,3] [] [] t166190 = true := by
  decide +kernel
def t166189 : CertTree := (.conflictDup 2 4 8 11)
theorem t166189_ok : checkTreeNode 12 85 13 [1,6,12,4,10,0,8,9,11,2,3] [] [] t166189 = true := by
  decide +kernel
def t166188 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t166188_ok : checkTreeNode 12 85 13 [1,6,0,4,10,0,8,9,11,2,3] [12] [] t166188 = true := by
  decide +kernel
def t166187 : CertTree := (.conflictDup 6 8 8 11)
theorem t166187_ok : checkTreeNode 12 85 13 [1,6,0,4,10,11,8,9,12,2,3] [] [] t166187 = true := by
  decide +kernel
def t166186 : CertTree := (.conflictDup 0 3 5 7)
theorem t166186_ok : checkTreeNode 12 85 13 [1,6,12,4,10,11,8,9,0,2,3] [] [] t166186 = true := by
  decide +kernel
def t166185 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166185_ok : checkTreeNode 12 85 13 [1,6,0,4,10,11,8,9,0,2,3] [12] [] t166185 = true := by
  decide +kernel
def t166184 : CertTree := (.branch false t191071 [(2,t191072),(4,t191073)])
theorem t166184_ok : checkTreeNode 12 85 13 [1,6,0,4,0,9,8,11,10,2,3] [] [] t166184 = true := by
  dsimp only [t166184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191071_ok,t191072_ok,t191073_ok]
  decide +kernel
def t166183 : CertTree := (.conflictDup 3 5 8 11)
theorem t166183_ok : checkTreeNode 12 85 13 [1,6,0,4,12,9,8,10,11,2,3] [] [] t166183 = true := by
  decide +kernel
def t166182 : CertTree := (.conflictDup 2 4 8 11)
theorem t166182_ok : checkTreeNode 12 85 13 [1,6,12,4,0,9,8,10,11,2,3] [] [] t166182 = true := by
  decide +kernel
def t166181 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t166181_ok : checkTreeNode 12 85 13 [1,6,0,4,0,9,8,10,11,2,3] [12] [] t166181 = true := by
  decide +kernel
def t166180 : CertTree := (.conflictDup 5 7 8 11)
theorem t166180_ok : checkTreeNode 12 85 13 [1,6,0,4,11,9,8,10,12,2,3] [] [] t166180 = true := by
  decide +kernel
def t166179 : CertTree := (.conflictDup 1 3 6 8)
theorem t166179_ok : checkTreeNode 12 85 13 [1,6,12,4,11,9,8,10,0,2,3] [] [] t166179 = true := by
  decide +kernel
def t166178 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166178_ok : checkTreeNode 12 85 13 [1,6,0,4,11,9,8,10,0,2,3] [12] [] t166178 = true := by
  decide +kernel
def t166177 : CertTree := (.conflictDup 3 6 7 9)
theorem t166177_ok : checkTreeNode 12 85 13 [1,6,0,4,10,9,8,12,11,2,3] [] [] t166177 = true := by
  decide +kernel
def t166176 : CertTree := (.conflictDup 2 4 8 11)
theorem t166176_ok : checkTreeNode 12 85 13 [1,6,12,4,10,9,8,0,11,2,3] [] [] t166176 = true := by
  decide +kernel
def t166175 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t166175_ok : checkTreeNode 12 85 13 [1,6,0,4,10,9,8,0,11,2,3] [12] [] t166175 = true := by
  decide +kernel
def t166174 : CertTree := (.advance 3 5 t191070)
theorem t166174_ok : checkTreeNode 12 85 13 [1,6,0,4,9,0,8,11,10,2,3] [] [] t166174 = true := by
  dsimp only [t166174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191070_ok]
  decide +kernel
def t166173 : CertTree := (.advance 3 5 t191069)
theorem t166173_ok : checkTreeNode 12 85 13 [1,6,0,4,9,11,8,0,10,2,3] [] [] t166173 = true := by
  dsimp only [t166173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191069_ok]
  decide +kernel
def t166172 : CertTree := (.conflictDup 3 6 7 10)
theorem t166172_ok : checkTreeNode 12 85 13 [1,6,0,4,9,11,8,10,12,2,3] [] [] t166172 = true := by
  decide +kernel
def t166171 : CertTree := (.conflictDup 1 3 6 8)
theorem t166171_ok : checkTreeNode 12 85 13 [1,6,12,4,9,11,8,10,0,2,3] [] [] t166171 = true := by
  decide +kernel
def t166170 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166170_ok : checkTreeNode 12 85 13 [1,6,0,4,9,11,8,10,0,2,3] [12] [] t166170 = true := by
  decide +kernel
def t166169 : CertTree := (.branch false t191066 [(2,t191067),(4,t191068)])
theorem t166169_ok : checkTreeNode 12 85 13 [1,6,0,4,0,8,12,10,9,2,3] [] [] t166169 = true := by
  dsimp only [t166169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191066_ok,t191067_ok,t191068_ok]
  decide +kernel
def t166168 : CertTree := (.conflictDup 3 6 7 11)
theorem t166168_ok : checkTreeNode 12 85 13 [1,6,0,4,12,8,0,10,9,2,3] [] [] t166168 = true := by
  decide +kernel
def t166167 : CertTree := (.conflictDup 0 3 7 9)
theorem t166167_ok : checkTreeNode 12 85 13 [1,6,12,4,0,8,0,10,9,2,3] [] [] t166167 = true := by
  decide +kernel
def t166166 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t166166_ok : checkTreeNode 12 85 13 [1,6,0,4,0,8,0,10,9,2,3] [12] [] t166166 = true := by
  decide +kernel
def t166165 : CertTree := (.branch false t191063 [(2,t191064),(4,t191065)])
theorem t166165_ok : checkTreeNode 12 85 13 [1,6,0,4,0,8,10,12,9,2,3] [] [] t166165 = true := by
  dsimp only [t166165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191063_ok,t191064_ok,t191065_ok]
  decide +kernel
def t166164 : CertTree := (.branch false t191060 [(2,t191061),(7,t191062)])
theorem t166164_ok : checkTreeNode 12 85 13 [1,6,0,4,12,8,10,0,9,2,3] [] [] t166164 = true := by
  dsimp only [t166164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191060_ok,t191061_ok,t191062_ok]
  decide +kernel
def t166163 : CertTree := (.conflictDup 1 3 5 7)
theorem t166163_ok : checkTreeNode 12 85 13 [1,6,12,4,0,8,10,0,9,2,3] [] [] t166163 = true := by
  decide +kernel
def t166162 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t166162_ok : checkTreeNode 12 85 13 [1,6,0,4,0,8,10,0,9,2,3] [12] [] t166162 = true := by
  decide +kernel
def t166161 : CertTree := (.conflictDup 3 5 8 11)
theorem t166161_ok : checkTreeNode 12 85 13 [1,6,0,4,12,8,10,9,11,2,3] [] [] t166161 = true := by
  decide +kernel
def t166160 : CertTree := (.conflictDup 2 4 8 11)
theorem t166160_ok : checkTreeNode 12 85 13 [1,6,12,4,0,8,10,9,11,2,3] [] [] t166160 = true := by
  decide +kernel
def t166159 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t166159_ok : checkTreeNode 12 85 13 [1,6,0,4,0,8,10,9,11,2,3] [12] [] t166159 = true := by
  decide +kernel
def t166158 : CertTree := (.conflictDup 3 5 8 10)
theorem t166158_ok : checkTreeNode 12 85 13 [1,6,0,4,10,8,11,9,12,2,3] [] [] t166158 = true := by
  decide +kernel
def t166157 : CertTree := (.conflictDup 0 3 5 7)
theorem t166157_ok : checkTreeNode 12 85 13 [1,6,12,4,10,8,11,9,0,2,3] [] [] t166157 = true := by
  decide +kernel
def t166156 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166156_ok : checkTreeNode 12 85 13 [1,6,0,4,10,8,11,9,0,2,3] [12] [] t166156 = true := by
  decide +kernel
def t166155 : CertTree := (.branch false t191057 [(2,t191058),(4,t191059)])
theorem t166155_ok : checkTreeNode 12 85 13 [1,6,0,4,0,8,9,11,10,2,3] [] [] t166155 = true := by
  dsimp only [t166155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191057_ok,t191058_ok,t191059_ok]
  decide +kernel
def t166154 : CertTree := (.conflictDup 3 5 8 11)
theorem t166154_ok : checkTreeNode 12 85 13 [1,6,0,4,12,8,9,10,11,2,3] [] [] t166154 = true := by
  decide +kernel
def t166153 : CertTree := (.conflictDup 2 4 8 11)
theorem t166153_ok : checkTreeNode 12 85 13 [1,6,12,4,0,8,9,10,11,2,3] [] [] t166153 = true := by
  decide +kernel
def t166152 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t166152_ok : checkTreeNode 12 85 13 [1,6,0,4,0,8,9,10,11,2,3] [12] [] t166152 = true := by
  decide +kernel
def t166151 : CertTree := (.advance 8 10 t191056)
theorem t166151_ok : checkTreeNode 12 85 13 [1,6,0,4,10,8,9,12,11,2,3] [] [] t166151 = true := by
  dsimp only [t166151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191056_ok]
  decide +kernel
def t166150 : CertTree := (.conflictDup 2 4 8 11)
theorem t166150_ok : checkTreeNode 12 85 13 [1,6,12,4,10,8,9,0,11,2,3] [] [] t166150 = true := by
  decide +kernel
def t166149 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t166149_ok : checkTreeNode 12 85 13 [1,6,0,4,10,8,9,0,11,2,3] [12] [] t166149 = true := by
  decide +kernel
def t166148 : CertTree := (.conflictDup 5 7 8 11)
theorem t166148_ok : checkTreeNode 12 85 13 [1,6,0,4,10,8,9,11,12,2,3] [] [] t166148 = true := by
  decide +kernel
def t166147 : CertTree := (.conflictDup 1 3 4 6)
theorem t166147_ok : checkTreeNode 12 85 13 [1,6,12,4,10,8,9,11,0,2,3] [] [] t166147 = true := by
  decide +kernel
def t166146 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166146_ok : checkTreeNode 12 85 13 [1,6,0,4,10,8,9,11,0,2,3] [12] [] t166146 = true := by
  decide +kernel
def t166145 : CertTree := (.advance 3 5 t191055)
theorem t166145_ok : checkTreeNode 12 85 13 [1,6,0,4,9,8,11,0,10,2,3] [] [] t166145 = true := by
  dsimp only [t166145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191055_ok]
  decide +kernel
def t130207 : CertTree := (.branch false t166227 [(2,t166228),(4,t166229),(6,t166230)])
theorem t130207_ok : checkTreeNode 12 85 12 [1,6,0,4,0,10,0,8,9,2,3] [] [] t130207 = true := by
  dsimp only [t130207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166227_ok,t166228_ok,t166229_ok,t166230_ok]
  decide +kernel
def t130206 : CertTree := (.conflictDup 5 7 7 10)
theorem t130206_ok : checkTreeNode 12 85 12 [1,6,0,4,0,11,9,8,10,2,3] [] [] t130206 = true := by
  decide +kernel
def t130205 : CertTree := (.conflictDup 3 5 8 11)
theorem t130205_ok : checkTreeNode 12 85 12 [1,6,0,4,11,0,9,8,10,2,3] [] [] t130205 = true := by
  decide +kernel
def t130204 : CertTree := (.conflictDup 2 4 8 11)
theorem t130204_ok : checkTreeNode 12 85 12 [1,6,11,4,0,0,9,8,10,2,3] [] [] t130204 = true := by
  decide +kernel
def t130203 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t130203_ok : checkTreeNode 12 85 12 [1,6,0,4,0,0,9,8,10,2,3] [11] [] t130203 = true := by
  decide +kernel
def t130202 : CertTree := (.conflictDup 5 7 7 9)
theorem t130202_ok : checkTreeNode 12 85 12 [1,6,0,4,0,10,9,8,11,2,3] [] [] t130202 = true := by
  decide +kernel
def t130201 : CertTree := (.branch false t166224 [(2,t166225),(8,t166226)])
theorem t130201_ok : checkTreeNode 12 85 12 [1,6,0,4,11,10,9,8,0,2,3] [] [] t130201 = true := by
  dsimp only [t130201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166224_ok,t166225_ok,t166226_ok]
  decide +kernel
def t130200 : CertTree := (.conflictDup 1 3 6 8)
theorem t130200_ok : checkTreeNode 12 85 12 [1,6,11,4,0,10,9,8,0,2,3] [] [] t130200 = true := by
  decide +kernel
def t130199 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130199_ok : checkTreeNode 12 85 12 [1,6,0,4,0,10,9,8,0,2,3] [11] [] t130199 = true := by
  decide +kernel
def t130198 : CertTree := (.branch false t166221 [(2,t166222),(5,t166223)])
theorem t130198_ok : checkTreeNode 12 85 12 [1,6,0,4,10,0,9,8,11,2,3] [] [] t130198 = true := by
  dsimp only [t130198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166221_ok,t166222_ok,t166223_ok]
  decide +kernel
def t130197 : CertTree := (.branch false t166218 [(2,t166219),(8,t166220)])
theorem t130197_ok : checkTreeNode 12 85 12 [1,6,0,4,10,11,9,8,0,2,3] [] [] t130197 = true := by
  dsimp only [t130197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166218_ok,t166219_ok,t166220_ok]
  decide +kernel
def t130196 : CertTree := (.conflictDup 1 3 6 8)
theorem t130196_ok : checkTreeNode 12 85 12 [1,6,11,4,10,0,9,8,0,2,3] [] [] t130196 = true := by
  decide +kernel
def t130195 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130195_ok : checkTreeNode 12 85 12 [1,6,0,4,10,0,9,8,0,2,3] [11] [] t130195 = true := by
  decide +kernel
def t130194 : CertTree := (.conflictDup 5 7 7 10)
theorem t130194_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,11,8,10,2,3] [] [] t130194 = true := by
  decide +kernel
def t130193 : CertTree := (.conflictDup 3 5 8 11)
theorem t130193_ok : checkTreeNode 12 85 12 [1,6,0,4,11,9,0,8,10,2,3] [] [] t130193 = true := by
  decide +kernel
def t130192 : CertTree := (.conflictDup 2 4 8 11)
theorem t130192_ok : checkTreeNode 12 85 12 [1,6,11,4,0,9,0,8,10,2,3] [] [] t130192 = true := by
  decide +kernel
def t130191 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t130191_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,0,8,10,2,3] [11] [] t130191 = true := by
  decide +kernel
def t130190 : CertTree := (.conflictDup 5 7 7 9)
theorem t130190_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,10,8,11,2,3] [] [] t130190 = true := by
  decide +kernel
def t130189 : CertTree := (.branch false t166215 [(2,t166216),(8,t166217)])
theorem t130189_ok : checkTreeNode 12 85 12 [1,6,0,4,11,9,10,8,0,2,3] [] [] t130189 = true := by
  dsimp only [t130189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166215_ok,t166216_ok,t166217_ok]
  decide +kernel
def t130188 : CertTree := (.conflictDup 0 3 6 8)
theorem t130188_ok : checkTreeNode 12 85 12 [1,6,11,4,0,9,10,8,0,2,3] [] [] t130188 = true := by
  decide +kernel
def t130187 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130187_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,10,8,0,2,3] [11] [] t130187 = true := by
  decide +kernel
def t130186 : CertTree := (.conflictDup 4 6 7 9)
theorem t130186_ok : checkTreeNode 12 85 12 [1,6,0,4,10,9,0,8,11,2,3] [] [] t130186 = true := by
  decide +kernel
def t130185 : CertTree := (.conflictDup 4 6 6 8)
theorem t130185_ok : checkTreeNode 12 85 12 [1,6,0,4,10,9,11,8,0,2,3] [] [] t130185 = true := by
  decide +kernel
def t130184 : CertTree := (.branch false t166212 [(6,t166213),(8,t166214)])
theorem t130184_ok : checkTreeNode 12 85 12 [1,6,11,4,10,9,0,8,0,2,3] [] [] t130184 = true := by
  dsimp only [t130184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166212_ok,t166213_ok,t166214_ok]
  decide +kernel
def t130183 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130183_ok : checkTreeNode 12 85 12 [1,6,0,4,10,9,0,8,0,2,3] [11] [] t130183 = true := by
  decide +kernel
def t130182 : CertTree := (.conflictDup 1 3 8 11)
theorem t130182_ok : checkTreeNode 12 85 12 [1,6,10,4,0,9,0,8,11,2,3] [] [] t130182 = true := by
  decide +kernel
def t130181 : CertTree := (.conflictDup 1 4 5 7)
theorem t130181_ok : checkTreeNode 12 85 12 [1,6,10,4,0,9,11,8,0,2,3] [] [] t130181 = true := by
  decide +kernel
def t130180 : CertTree := (.conflictDup 1 4 4 6)
theorem t130180_ok : checkTreeNode 12 85 12 [1,6,10,4,11,9,0,8,0,2,3] [] [] t130180 = true := by
  decide +kernel
def t130179 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t130179_ok : checkTreeNode 12 85 12 [1,6,10,4,0,9,0,8,0,2,3] [11] [] t130179 = true := by
  decide +kernel
def t130178 : CertTree := (.advance 8 10 t166211)
theorem t130178_ok : checkTreeNode 12 85 12 [1,6,0,4,9,0,11,8,10,2,3] [] [] t130178 = true := by
  dsimp only [t130178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166211_ok]
  decide +kernel
def t130177 : CertTree := (.conflictDup 4 6 7 10)
theorem t130177_ok : checkTreeNode 12 85 12 [1,6,0,4,9,11,0,8,10,2,3] [] [] t130177 = true := by
  decide +kernel
def t130176 : CertTree := (.conflictDup 2 4 8 11)
theorem t130176_ok : checkTreeNode 12 85 12 [1,6,11,4,9,0,0,8,10,2,3] [] [] t130176 = true := by
  decide +kernel
def t130175 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t130175_ok : checkTreeNode 12 85 12 [1,6,0,4,9,0,0,8,10,2,3] [11] [] t130175 = true := by
  decide +kernel
def t130174 : CertTree := (.conflictDup 3 5 8 10)
theorem t130174_ok : checkTreeNode 12 85 12 [1,6,0,4,9,0,10,8,11,2,3] [] [] t130174 = true := by
  decide +kernel
def t130173 : CertTree := (.branch false t166208 [(2,t166209),(8,t166210)])
theorem t130173_ok : checkTreeNode 12 85 12 [1,6,0,4,9,11,10,8,0,2,3] [] [] t130173 = true := by
  dsimp only [t130173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166208_ok,t166209_ok,t166210_ok]
  decide +kernel
def t130172 : CertTree := (.conflictDup 0 3 6 8)
theorem t130172_ok : checkTreeNode 12 85 12 [1,6,11,4,9,0,10,8,0,2,3] [] [] t130172 = true := by
  decide +kernel
def t130171 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130171_ok : checkTreeNode 12 85 12 [1,6,0,4,9,0,10,8,0,2,3] [11] [] t130171 = true := by
  decide +kernel
def t130170 : CertTree := (.conflictDup 3 5 8 10)
theorem t130170_ok : checkTreeNode 12 85 12 [1,6,0,4,9,10,0,8,11,2,3] [] [] t130170 = true := by
  decide +kernel
def t130169 : CertTree := (.conflictDup 4 6 6 8)
theorem t130169_ok : checkTreeNode 12 85 12 [1,6,0,4,9,10,11,8,0,2,3] [] [] t130169 = true := by
  decide +kernel
def t130168 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t130168_ok : checkTreeNode 12 85 12 [1,6,11,4,9,10,0,8,0,2,3] [] [] t130168 = true := by
  decide +kernel
def t130167 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130167_ok : checkTreeNode 12 85 12 [1,6,0,4,9,10,0,8,0,2,3] [11] [] t130167 = true := by
  decide +kernel
def t130166 : CertTree := (.conflictDup 0 3 8 11)
theorem t130166_ok : checkTreeNode 12 85 12 [1,6,9,4,0,0,10,8,11,2,3] [] [] t130166 = true := by
  decide +kernel
def t130165 : CertTree := (.branch false t166205 [(4,t166206),(8,t166207)])
theorem t130165_ok : checkTreeNode 12 85 12 [1,6,9,4,0,11,10,8,0,2,3] [] [] t130165 = true := by
  dsimp only [t130165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166205_ok,t166206_ok,t166207_ok]
  decide +kernel
def t130164 : CertTree := (.conflictDup 1 3 3 5)
theorem t130164_ok : checkTreeNode 12 85 12 [1,6,9,4,11,0,10,8,0,2,3] [] [] t130164 = true := by
  decide +kernel
def t130163 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t130163_ok : checkTreeNode 12 85 12 [1,6,9,4,0,0,10,8,0,2,3] [11] [] t130163 = true := by
  decide +kernel
def t130162 : CertTree := (.branch false t166201 [(2,t166202),(4,t166203),(5,t166204)])
theorem t130162_ok : checkTreeNode 12 85 12 [1,6,0,4,0,0,8,10,9,2,3] [] [] t130162 = true := by
  dsimp only [t130162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166201_ok,t166202_ok,t166203_ok,t166204_ok]
  decide +kernel
def t130161 : CertTree := (.branch false t166197 [(2,t166198),(4,t166199),(7,t166200)])
theorem t130161_ok : checkTreeNode 12 85 12 [1,6,0,4,0,10,8,0,9,2,3] [] [] t130161 = true := by
  dsimp only [t130161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166197_ok,t166198_ok,t166199_ok,t166200_ok]
  decide +kernel
def t130160 : CertTree := (.conflictDup 5 7 7 9)
theorem t130160_ok : checkTreeNode 12 85 12 [1,6,0,4,0,11,8,9,10,2,3] [] [] t130160 = true := by
  decide +kernel
def t130159 : CertTree := (.conflictDup 3 5 8 11)
theorem t130159_ok : checkTreeNode 12 85 12 [1,6,0,4,11,0,8,9,10,2,3] [] [] t130159 = true := by
  decide +kernel
def t130158 : CertTree := (.conflictDup 2 4 8 11)
theorem t130158_ok : checkTreeNode 12 85 12 [1,6,11,4,0,0,8,9,10,2,3] [] [] t130158 = true := by
  decide +kernel
def t130157 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t130157_ok : checkTreeNode 12 85 12 [1,6,0,4,0,0,8,9,10,2,3] [11] [] t130157 = true := by
  decide +kernel
def t130156 : CertTree := (.branch false t166194 [(2,t166195),(4,t166196)])
theorem t130156_ok : checkTreeNode 12 85 12 [1,6,0,4,0,10,8,9,11,2,3] [] [] t130156 = true := by
  dsimp only [t130156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166194_ok,t166195_ok,t166196_ok]
  decide +kernel
def t130155 : CertTree := (.branch false t166191 [(2,t166192),(8,t166193)])
theorem t130155_ok : checkTreeNode 12 85 12 [1,6,0,4,11,10,8,9,0,2,3] [] [] t130155 = true := by
  dsimp only [t130155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166191_ok,t166192_ok,t166193_ok]
  decide +kernel
def t130154 : CertTree := (.conflictDup 1 3 6 8)
theorem t130154_ok : checkTreeNode 12 85 12 [1,6,11,4,0,10,8,9,0,2,3] [] [] t130154 = true := by
  decide +kernel
def t130153 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130153_ok : checkTreeNode 12 85 12 [1,6,0,4,0,10,8,9,0,2,3] [11] [] t130153 = true := by
  decide +kernel
def t130152 : CertTree := (.branch false t166188 [(2,t166189),(5,t166190)])
theorem t130152_ok : checkTreeNode 12 85 12 [1,6,0,4,10,0,8,9,11,2,3] [] [] t130152 = true := by
  dsimp only [t130152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166188_ok,t166189_ok,t166190_ok]
  decide +kernel
def t130151 : CertTree := (.branch false t166185 [(2,t166186),(8,t166187)])
theorem t130151_ok : checkTreeNode 12 85 12 [1,6,0,4,10,11,8,9,0,2,3] [] [] t130151 = true := by
  dsimp only [t130151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166185_ok,t166186_ok,t166187_ok]
  decide +kernel
def t130150 : CertTree := (.conflictDup 1 3 6 8)
theorem t130150_ok : checkTreeNode 12 85 12 [1,6,11,4,10,0,8,9,0,2,3] [] [] t130150 = true := by
  decide +kernel
def t130149 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130149_ok : checkTreeNode 12 85 12 [1,6,0,4,10,0,8,9,0,2,3] [11] [] t130149 = true := by
  decide +kernel
def t130148 : CertTree := (.advance 8 10 t166184)
theorem t130148_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,8,11,10,2,3] [] [] t130148 = true := by
  dsimp only [t130148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166184_ok]
  decide +kernel
def t130147 : CertTree := (.conflictDup 3 5 8 11)
theorem t130147_ok : checkTreeNode 12 85 12 [1,6,0,4,11,9,8,0,10,2,3] [] [] t130147 = true := by
  decide +kernel
def t130146 : CertTree := (.conflictDup 2 4 8 11)
theorem t130146_ok : checkTreeNode 12 85 12 [1,6,11,4,0,9,8,0,10,2,3] [] [] t130146 = true := by
  decide +kernel
def t130145 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t130145_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,8,0,10,2,3] [11] [] t130145 = true := by
  decide +kernel
def t130144 : CertTree := (.branch false t166181 [(2,t166182),(4,t166183)])
theorem t130144_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,8,10,11,2,3] [] [] t130144 = true := by
  dsimp only [t130144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166181_ok,t166182_ok,t166183_ok]
  decide +kernel
def t130143 : CertTree := (.branch false t166178 [(2,t166179),(8,t166180)])
theorem t130143_ok : checkTreeNode 12 85 12 [1,6,0,4,11,9,8,10,0,2,3] [] [] t130143 = true := by
  dsimp only [t130143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166178_ok,t166179_ok,t166180_ok]
  decide +kernel
def t130142 : CertTree := (.conflictDup 0 3 6 8)
theorem t130142_ok : checkTreeNode 12 85 12 [1,6,11,4,0,9,8,10,0,2,3] [] [] t130142 = true := by
  decide +kernel
def t130141 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130141_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,8,10,0,2,3] [11] [] t130141 = true := by
  decide +kernel
def t130140 : CertTree := (.branch false t166175 [(2,t166176),(7,t166177)])
theorem t130140_ok : checkTreeNode 12 85 12 [1,6,0,4,10,9,8,0,11,2,3] [] [] t130140 = true := by
  dsimp only [t130140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166175_ok,t166176_ok,t166177_ok]
  decide +kernel
def t130139 : CertTree := (.conflictDup 4 6 6 8)
theorem t130139_ok : checkTreeNode 12 85 12 [1,6,0,4,10,9,8,11,0,2,3] [] [] t130139 = true := by
  decide +kernel
def t130138 : CertTree := (.conflictDup 1 3 5 7)
theorem t130138_ok : checkTreeNode 12 85 12 [1,6,11,4,10,9,8,0,0,2,3] [] [] t130138 = true := by
  decide +kernel
def t130137 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130137_ok : checkTreeNode 12 85 12 [1,6,0,4,10,9,8,0,0,2,3] [11] [] t130137 = true := by
  decide +kernel
def t130136 : CertTree := (.advance 8 10 t166174)
theorem t130136_ok : checkTreeNode 12 85 12 [1,6,0,4,9,0,8,11,10,2,3] [] [] t130136 = true := by
  dsimp only [t130136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166174_ok]
  decide +kernel
def t130135 : CertTree := (.advance 8 10 t166173)
theorem t130135_ok : checkTreeNode 12 85 12 [1,6,0,4,9,11,8,0,10,2,3] [] [] t130135 = true := by
  dsimp only [t130135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166173_ok]
  decide +kernel
def t130134 : CertTree := (.conflictDup 2 4 8 11)
theorem t130134_ok : checkTreeNode 12 85 12 [1,6,11,4,9,0,8,0,10,2,3] [] [] t130134 = true := by
  decide +kernel
def t130133 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t130133_ok : checkTreeNode 12 85 12 [1,6,0,4,9,0,8,0,10,2,3] [11] [] t130133 = true := by
  decide +kernel
def t130132 : CertTree := (.conflictDup 3 5 8 10)
theorem t130132_ok : checkTreeNode 12 85 12 [1,6,0,4,9,0,8,10,11,2,3] [] [] t130132 = true := by
  decide +kernel
def t130131 : CertTree := (.branch false t166170 [(2,t166171),(8,t166172)])
theorem t130131_ok : checkTreeNode 12 85 12 [1,6,0,4,9,11,8,10,0,2,3] [] [] t130131 = true := by
  dsimp only [t130131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166170_ok,t166171_ok,t166172_ok]
  decide +kernel
def t130130 : CertTree := (.conflictDup 0 3 6 8)
theorem t130130_ok : checkTreeNode 12 85 12 [1,6,11,4,9,0,8,10,0,2,3] [] [] t130130 = true := by
  decide +kernel
def t130129 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130129_ok : checkTreeNode 12 85 12 [1,6,0,4,9,0,8,10,0,2,3] [11] [] t130129 = true := by
  decide +kernel
def t130128 : CertTree := (.conflictDup 3 5 8 10)
theorem t130128_ok : checkTreeNode 12 85 12 [1,6,0,4,9,10,8,0,11,2,3] [] [] t130128 = true := by
  decide +kernel
def t130127 : CertTree := (.conflictDup 4 6 6 8)
theorem t130127_ok : checkTreeNode 12 85 12 [1,6,0,4,9,10,8,11,0,2,3] [] [] t130127 = true := by
  decide +kernel
def t130126 : CertTree := (.conflictDup 0 3 5 7)
theorem t130126_ok : checkTreeNode 12 85 12 [1,6,11,4,9,10,8,0,0,2,3] [] [] t130126 = true := by
  decide +kernel
def t130125 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130125_ok : checkTreeNode 12 85 12 [1,6,0,4,9,10,8,0,0,2,3] [11] [] t130125 = true := by
  decide +kernel
def t130124 : CertTree := (.branch false t166166 [(2,t166167),(4,t166168),(6,t166169)])
theorem t130124_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,0,10,9,2,3] [] [] t130124 = true := by
  dsimp only [t130124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166166_ok,t166167_ok,t166168_ok,t166169_ok]
  decide +kernel
def t130123 : CertTree := (.branch false t166162 [(2,t166163),(4,t166164),(7,t166165)])
theorem t130123_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,10,0,9,2,3] [] [] t130123 = true := by
  dsimp only [t130123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166162_ok,t166163_ok,t166164_ok,t166165_ok]
  decide +kernel
def t130122 : CertTree := (.conflictDup 5 7 7 9)
theorem t130122_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,11,9,10,2,3] [] [] t130122 = true := by
  decide +kernel
def t130121 : CertTree := (.conflictDup 3 5 8 11)
theorem t130121_ok : checkTreeNode 12 85 12 [1,6,0,4,11,8,0,9,10,2,3] [] [] t130121 = true := by
  decide +kernel
def t130120 : CertTree := (.conflictDup 2 4 8 11)
theorem t130120_ok : checkTreeNode 12 85 12 [1,6,11,4,0,8,0,9,10,2,3] [] [] t130120 = true := by
  decide +kernel
def t130119 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t130119_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,0,9,10,2,3] [11] [] t130119 = true := by
  decide +kernel
def t130118 : CertTree := (.branch false t166159 [(2,t166160),(4,t166161)])
theorem t130118_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,10,9,11,2,3] [] [] t130118 = true := by
  dsimp only [t130118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166159_ok,t166160_ok,t166161_ok]
  decide +kernel
def t130117 : CertTree := (.conflictDup 4 6 6 8)
theorem t130117_ok : checkTreeNode 12 85 12 [1,6,0,4,11,8,10,9,0,2,3] [] [] t130117 = true := by
  decide +kernel
def t130116 : CertTree := (.conflictDup 0 3 5 7)
theorem t130116_ok : checkTreeNode 12 85 12 [1,6,11,4,0,8,10,9,0,2,3] [] [] t130116 = true := by
  decide +kernel
def t130115 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130115_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,10,9,0,2,3] [11] [] t130115 = true := by
  decide +kernel
def t130114 : CertTree := (.conflictDup 3 6 7 10)
theorem t130114_ok : checkTreeNode 12 85 12 [1,6,0,4,10,8,0,9,11,2,3] [] [] t130114 = true := by
  decide +kernel
def t130113 : CertTree := (.branch false t166156 [(2,t166157),(8,t166158)])
theorem t130113_ok : checkTreeNode 12 85 12 [1,6,0,4,10,8,11,9,0,2,3] [] [] t130113 = true := by
  dsimp only [t130113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166156_ok,t166157_ok,t166158_ok]
  decide +kernel
def t130112 : CertTree := (.conflictDup 0 3 4 6)
theorem t130112_ok : checkTreeNode 12 85 12 [1,6,11,4,10,8,0,9,0,2,3] [] [] t130112 = true := by
  decide +kernel
def t130111 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130111_ok : checkTreeNode 12 85 12 [1,6,0,4,10,8,0,9,0,2,3] [11] [] t130111 = true := by
  decide +kernel
def t130110 : CertTree := (.conflictDup 1 3 8 11)
theorem t130110_ok : checkTreeNode 12 85 12 [1,6,10,4,0,8,0,9,11,2,3] [] [] t130110 = true := by
  decide +kernel
def t130109 : CertTree := (.conflictDup 1 4 6 8)
theorem t130109_ok : checkTreeNode 12 85 12 [1,6,10,4,0,8,11,9,0,2,3] [] [] t130109 = true := by
  decide +kernel
def t130108 : CertTree := (.dual 3 [(1,p 0x2d292239cc)] [])
theorem t130108_ok : checkTreeNode 12 85 12 [1,6,10,4,11,8,0,9,0,2,3] [] [] t130108 = true := by
  decide +kernel
def t130107 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t130107_ok : checkTreeNode 12 85 12 [1,6,10,4,0,8,0,9,0,2,3] [11] [] t130107 = true := by
  decide +kernel
def t130106 : CertTree := (.advance 8 10 t166155)
theorem t130106_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,9,11,10,2,3] [] [] t130106 = true := by
  dsimp only [t130106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166155_ok]
  decide +kernel
def t130105 : CertTree := (.conflictDup 3 5 8 11)
theorem t130105_ok : checkTreeNode 12 85 12 [1,6,0,4,11,8,9,0,10,2,3] [] [] t130105 = true := by
  decide +kernel
def t130104 : CertTree := (.conflictDup 2 4 8 11)
theorem t130104_ok : checkTreeNode 12 85 12 [1,6,11,4,0,8,9,0,10,2,3] [] [] t130104 = true := by
  decide +kernel
def t130103 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t130103_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,9,0,10,2,3] [11] [] t130103 = true := by
  decide +kernel
def t130102 : CertTree := (.branch false t166152 [(2,t166153),(4,t166154)])
theorem t130102_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,9,10,11,2,3] [] [] t130102 = true := by
  dsimp only [t130102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166152_ok,t166153_ok,t166154_ok]
  decide +kernel
def t130101 : CertTree := (.conflictDup 4 6 6 8)
theorem t130101_ok : checkTreeNode 12 85 12 [1,6,0,4,11,8,9,10,0,2,3] [] [] t130101 = true := by
  decide +kernel
def t130100 : CertTree := (.conflictDup 1 3 5 7)
theorem t130100_ok : checkTreeNode 12 85 12 [1,6,11,4,0,8,9,10,0,2,3] [] [] t130100 = true := by
  decide +kernel
def t130099 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130099_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,9,10,0,2,3] [11] [] t130099 = true := by
  decide +kernel
def t130098 : CertTree := (.branch false t166149 [(2,t166150),(7,t166151)])
theorem t130098_ok : checkTreeNode 12 85 12 [1,6,0,4,10,8,9,0,11,2,3] [] [] t130098 = true := by
  dsimp only [t130098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166149_ok,t166150_ok,t166151_ok]
  decide +kernel
def t130097 : CertTree := (.branch false t166146 [(2,t166147),(8,t166148)])
theorem t130097_ok : checkTreeNode 12 85 12 [1,6,0,4,10,8,9,11,0,2,3] [] [] t130097 = true := by
  dsimp only [t130097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166146_ok,t166147_ok,t166148_ok]
  decide +kernel
def t130096 : CertTree := (.conflictDup 1 3 5 7)
theorem t130096_ok : checkTreeNode 12 85 12 [1,6,11,4,10,8,9,0,0,2,3] [] [] t130096 = true := by
  decide +kernel
def t130095 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130095_ok : checkTreeNode 12 85 12 [1,6,0,4,10,8,9,0,0,2,3] [11] [] t130095 = true := by
  decide +kernel
def t130094 : CertTree := (.conflictDup 3 6 7 9)
theorem t130094_ok : checkTreeNode 12 85 12 [1,6,0,4,9,8,0,11,10,2,3] [] [] t130094 = true := by
  decide +kernel
def t130093 : CertTree := (.advance 8 10 t166145)
theorem t130093_ok : checkTreeNode 12 85 12 [1,6,0,4,9,8,11,0,10,2,3] [] [] t130093 = true := by
  dsimp only [t130093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166145_ok]
  decide +kernel
def t130092 : CertTree := (.conflictDup 2 4 8 11)
theorem t130092_ok : checkTreeNode 12 85 12 [1,6,11,4,9,8,0,0,10,2,3] [] [] t130092 = true := by
  decide +kernel
def t130091 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t130091_ok : checkTreeNode 12 85 12 [1,6,0,4,9,8,0,0,10,2,3] [11] [] t130091 = true := by
  decide +kernel
def t130090 : CertTree := (.conflictDup 3 5 8 10)
theorem t130090_ok : checkTreeNode 12 85 12 [1,6,0,4,9,8,0,10,11,2,3] [] [] t130090 = true := by
  decide +kernel
def t130089 : CertTree := (.conflictDup 3 6 6 8)
theorem t130089_ok : checkTreeNode 12 85 12 [1,6,0,4,9,8,11,10,0,2,3] [] [] t130089 = true := by
  decide +kernel
def t130088 : CertTree := (.conflictDup 1 3 4 6)
theorem t130088_ok : checkTreeNode 12 85 12 [1,6,11,4,9,8,0,10,0,2,3] [] [] t130088 = true := by
  decide +kernel
def t130087 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130087_ok : checkTreeNode 12 85 12 [1,6,0,4,9,8,0,10,0,2,3] [11] [] t130087 = true := by
  decide +kernel
def t130086 : CertTree := (.conflictDup 3 5 8 10)
theorem t130086_ok : checkTreeNode 12 85 12 [1,6,0,4,9,8,10,0,11,2,3] [] [] t130086 = true := by
  decide +kernel
def t130085 : CertTree := (.conflictDup 3 6 6 8)
theorem t130085_ok : checkTreeNode 12 85 12 [1,6,0,4,9,8,10,11,0,2,3] [] [] t130085 = true := by
  decide +kernel
def t130084 : CertTree := (.conflictDup 0 3 5 7)
theorem t130084_ok : checkTreeNode 12 85 12 [1,6,11,4,9,8,10,0,0,2,3] [] [] t130084 = true := by
  decide +kernel
def t130083 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130083_ok : checkTreeNode 12 85 12 [1,6,0,4,9,8,10,0,0,2,3] [11] [] t130083 = true := by
  decide +kernel
def t92548 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t92548_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,10,8,9,2,3] [] [] t92548 = true := by
  decide +kernel
def t92547 : CertTree := (.advance 8 10 t130207)
theorem t92547_ok : checkTreeNode 12 85 11 [1,6,0,4,0,10,0,8,9,2,3] [] [] t92547 = true := by
  dsimp only [t92547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130207_ok]
  decide +kernel
def t92546 : CertTree := (.conflictDup 3 5 8 11)
theorem t92546_ok : checkTreeNode 12 85 11 [1,6,0,4,10,0,0,8,9,2,3] [] [] t92546 = true := by
  decide +kernel
def t92545 : CertTree := (.conflictDup 2 4 8 11)
theorem t92545_ok : checkTreeNode 12 85 11 [1,6,10,4,0,0,0,8,9,2,3] [] [] t92545 = true := by
  decide +kernel
def t92544 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t92544_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,0,8,9,2,3] [10] [] t92544 = true := by
  decide +kernel
def t92543 : CertTree := (.branch false t130203 [(2,t130204),(4,t130205),(5,t130206)])
theorem t92543_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,9,8,10,2,3] [] [] t92543 = true := by
  dsimp only [t92543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130203_ok,t130204_ok,t130205_ok,t130206_ok]
  decide +kernel
def t92542 : CertTree := (.branch false t130199 [(2,t130200),(4,t130201),(8,t130202)])
theorem t92542_ok : checkTreeNode 12 85 11 [1,6,0,4,0,10,9,8,0,2,3] [] [] t92542 = true := by
  dsimp only [t92542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130199_ok,t130200_ok,t130201_ok,t130202_ok]
  decide +kernel
def t92541 : CertTree := (.branch false t130195 [(2,t130196),(5,t130197),(8,t130198)])
theorem t92541_ok : checkTreeNode 12 85 11 [1,6,0,4,10,0,9,8,0,2,3] [] [] t92541 = true := by
  dsimp only [t92541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130195_ok,t130196_ok,t130197_ok,t130198_ok]
  decide +kernel
def t92540 : CertTree := (.conflictDup 0 3 6 8)
theorem t92540_ok : checkTreeNode 12 85 11 [1,6,10,4,0,0,9,8,0,2,3] [] [] t92540 = true := by
  decide +kernel
def t92539 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t92539_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,9,8,0,2,3] [10] [] t92539 = true := by
  decide +kernel
def t92538 : CertTree := (.branch false t130191 [(2,t130192),(4,t130193),(6,t130194)])
theorem t92538_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,0,8,10,2,3] [] [] t92538 = true := by
  dsimp only [t92538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130191_ok,t130192_ok,t130193_ok,t130194_ok]
  decide +kernel
def t92537 : CertTree := (.branch false t130187 [(2,t130188),(4,t130189),(8,t130190)])
theorem t92537_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,10,8,0,2,3] [] [] t92537 = true := by
  dsimp only [t92537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130187_ok,t130188_ok,t130189_ok,t130190_ok]
  decide +kernel
def t92536 : CertTree := (.branch false t130183 [(2,t130184),(6,t130185),(8,t130186)])
theorem t92536_ok : checkTreeNode 12 85 11 [1,6,0,4,10,9,0,8,0,2,3] [] [] t92536 = true := by
  dsimp only [t92536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130183_ok,t130184_ok,t130185_ok,t130186_ok]
  decide +kernel
def t92535 : CertTree := (.branch false t130179 [(4,t130180),(6,t130181),(8,t130182)])
theorem t92535_ok : checkTreeNode 12 85 11 [1,6,10,4,0,9,0,8,0,2,3] [] [] t92535 = true := by
  dsimp only [t92535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130179_ok,t130180_ok,t130181_ok,t130182_ok]
  decide +kernel
def t92534 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t92534_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,0,8,0,2,3] [10] [] t92534 = true := by
  decide +kernel
def t92533 : CertTree := (.branch false t130175 [(2,t130176),(5,t130177),(6,t130178)])
theorem t92533_ok : checkTreeNode 12 85 11 [1,6,0,4,9,0,0,8,10,2,3] [] [] t92533 = true := by
  dsimp only [t92533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130175_ok,t130176_ok,t130177_ok,t130178_ok]
  decide +kernel
def t92532 : CertTree := (.branch false t130171 [(2,t130172),(5,t130173),(8,t130174)])
theorem t92532_ok : checkTreeNode 12 85 11 [1,6,0,4,9,0,10,8,0,2,3] [] [] t92532 = true := by
  dsimp only [t92532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130171_ok,t130172_ok,t130173_ok,t130174_ok]
  decide +kernel
def t92531 : CertTree := (.branch false t130167 [(2,t130168),(6,t130169),(8,t130170)])
theorem t92531_ok : checkTreeNode 12 85 11 [1,6,0,4,9,10,0,8,0,2,3] [] [] t92531 = true := by
  dsimp only [t92531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130167_ok,t130168_ok,t130169_ok,t130170_ok]
  decide +kernel
def t92530 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t92530_ok : checkTreeNode 12 85 11 [1,6,10,4,9,0,0,8,0,2,3] [] [] t92530 = true := by
  decide +kernel
def t92529 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t92529_ok : checkTreeNode 12 85 11 [1,6,0,4,9,0,0,8,0,2,3] [10] [] t92529 = true := by
  decide +kernel
def t92528 : CertTree := (.conflictDup 1 3 8 11)
theorem t92528_ok : checkTreeNode 12 85 11 [1,6,9,4,0,0,0,8,10,2,3] [] [] t92528 = true := by
  decide +kernel
def t92527 : CertTree := (.branch false t130163 [(4,t130164),(5,t130165),(8,t130166)])
theorem t92527_ok : checkTreeNode 12 85 11 [1,6,9,4,0,0,10,8,0,2,3] [] [] t92527 = true := by
  dsimp only [t92527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130163_ok,t130164_ok,t130165_ok,t130166_ok]
  decide +kernel
def t92526 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t92526_ok : checkTreeNode 12 85 11 [1,6,9,4,0,10,0,8,0,2,3] [] [] t92526 = true := by
  decide +kernel
def t92525 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t92525_ok : checkTreeNode 12 85 11 [1,6,9,4,10,0,0,8,0,2,3] [] [] t92525 = true := by
  decide +kernel
def t92524 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t92524_ok : checkTreeNode 12 85 11 [1,6,9,4,0,0,0,8,0,2,3] [10] [] t92524 = true := by
  decide +kernel
def t92523 : CertTree := (.advance 8 10 t130162)
theorem t92523_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,8,10,9,2,3] [] [] t92523 = true := by
  dsimp only [t92523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130162_ok]
  decide +kernel
def t92522 : CertTree := (.advance 8 10 t130161)
theorem t92522_ok : checkTreeNode 12 85 11 [1,6,0,4,0,10,8,0,9,2,3] [] [] t92522 = true := by
  dsimp only [t92522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130161_ok]
  decide +kernel
def t92521 : CertTree := (.conflictDup 3 5 8 11)
theorem t92521_ok : checkTreeNode 12 85 11 [1,6,0,4,10,0,8,0,9,2,3] [] [] t92521 = true := by
  decide +kernel
def t92520 : CertTree := (.conflictDup 2 4 8 11)
theorem t92520_ok : checkTreeNode 12 85 11 [1,6,10,4,0,0,8,0,9,2,3] [] [] t92520 = true := by
  decide +kernel
def t92519 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t92519_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,8,0,9,2,3] [10] [] t92519 = true := by
  decide +kernel
def t92518 : CertTree := (.branch false t130157 [(2,t130158),(4,t130159),(5,t130160)])
theorem t92518_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,8,9,10,2,3] [] [] t92518 = true := by
  dsimp only [t92518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130157_ok,t130158_ok,t130159_ok,t130160_ok]
  decide +kernel
def t92517 : CertTree := (.branch false t130153 [(2,t130154),(4,t130155),(8,t130156)])
theorem t92517_ok : checkTreeNode 12 85 11 [1,6,0,4,0,10,8,9,0,2,3] [] [] t92517 = true := by
  dsimp only [t92517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130153_ok,t130154_ok,t130155_ok,t130156_ok]
  decide +kernel
def t92516 : CertTree := (.branch false t130149 [(2,t130150),(5,t130151),(8,t130152)])
theorem t92516_ok : checkTreeNode 12 85 11 [1,6,0,4,10,0,8,9,0,2,3] [] [] t92516 = true := by
  dsimp only [t92516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130149_ok,t130150_ok,t130151_ok,t130152_ok]
  decide +kernel
def t92515 : CertTree := (.conflictDup 0 3 6 8)
theorem t92515_ok : checkTreeNode 12 85 11 [1,6,10,4,0,0,8,9,0,2,3] [] [] t92515 = true := by
  decide +kernel
def t92514 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t92514_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,8,9,0,2,3] [10] [] t92514 = true := by
  decide +kernel
def t92513 : CertTree := (.branch false t130145 [(2,t130146),(4,t130147),(7,t130148)])
theorem t92513_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,8,0,10,2,3] [] [] t92513 = true := by
  dsimp only [t92513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130145_ok,t130146_ok,t130147_ok,t130148_ok]
  decide +kernel
def t92512 : CertTree := (.branch false t130141 [(2,t130142),(4,t130143),(8,t130144)])
theorem t92512_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,8,10,0,2,3] [] [] t92512 = true := by
  dsimp only [t92512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130141_ok,t130142_ok,t130143_ok,t130144_ok]
  decide +kernel
def t92511 : CertTree := (.branch false t130137 [(2,t130138),(7,t130139),(8,t130140)])
theorem t92511_ok : checkTreeNode 12 85 11 [1,6,0,4,10,9,8,0,0,2,3] [] [] t92511 = true := by
  dsimp only [t92511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130137_ok,t130138_ok,t130139_ok,t130140_ok]
  decide +kernel
def t92510 : CertTree := (.conflictDup 0 3 5 7)
theorem t92510_ok : checkTreeNode 12 85 11 [1,6,10,4,0,9,8,0,0,2,3] [] [] t92510 = true := by
  decide +kernel
def t92509 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t92509_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,8,0,0,2,3] [10] [] t92509 = true := by
  decide +kernel
def t92508 : CertTree := (.branch false t130133 [(2,t130134),(5,t130135),(7,t130136)])
theorem t92508_ok : checkTreeNode 12 85 11 [1,6,0,4,9,0,8,0,10,2,3] [] [] t92508 = true := by
  dsimp only [t92508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130133_ok,t130134_ok,t130135_ok,t130136_ok]
  decide +kernel
def t92507 : CertTree := (.branch false t130129 [(2,t130130),(5,t130131),(8,t130132)])
theorem t92507_ok : checkTreeNode 12 85 11 [1,6,0,4,9,0,8,10,0,2,3] [] [] t92507 = true := by
  dsimp only [t92507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130129_ok,t130130_ok,t130131_ok,t130132_ok]
  decide +kernel
def t92506 : CertTree := (.branch false t130125 [(2,t130126),(7,t130127),(8,t130128)])
theorem t92506_ok : checkTreeNode 12 85 11 [1,6,0,4,9,10,8,0,0,2,3] [] [] t92506 = true := by
  dsimp only [t92506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130125_ok,t130126_ok,t130127_ok,t130128_ok]
  decide +kernel
def t92505 : CertTree := (.dual 3 [(1,p 0x5d121071e318a)] [])
theorem t92505_ok : checkTreeNode 12 85 11 [1,6,10,4,9,0,8,0,0,2,3] [] [] t92505 = true := by
  decide +kernel
def t92504 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t92504_ok : checkTreeNode 12 85 11 [1,6,0,4,9,0,8,0,0,2,3] [10] [] t92504 = true := by
  decide +kernel
def t92503 : CertTree := (.advance 8 10 t130124)
theorem t92503_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,0,10,9,2,3] [] [] t92503 = true := by
  dsimp only [t92503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130124_ok]
  decide +kernel
def t92502 : CertTree := (.advance 8 10 t130123)
theorem t92502_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,10,0,9,2,3] [] [] t92502 = true := by
  dsimp only [t92502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130123_ok]
  decide +kernel
def t92501 : CertTree := (.conflictDup 3 5 8 11)
theorem t92501_ok : checkTreeNode 12 85 11 [1,6,0,4,10,8,0,0,9,2,3] [] [] t92501 = true := by
  decide +kernel
def t92500 : CertTree := (.conflictDup 2 4 8 11)
theorem t92500_ok : checkTreeNode 12 85 11 [1,6,10,4,0,8,0,0,9,2,3] [] [] t92500 = true := by
  decide +kernel
def t92499 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t92499_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,0,0,9,2,3] [10] [] t92499 = true := by
  decide +kernel
def t92498 : CertTree := (.branch false t130119 [(2,t130120),(4,t130121),(6,t130122)])
theorem t92498_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,0,9,10,2,3] [] [] t92498 = true := by
  dsimp only [t92498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130119_ok,t130120_ok,t130121_ok,t130122_ok]
  decide +kernel
def t92497 : CertTree := (.branch false t130115 [(2,t130116),(4,t130117),(8,t130118)])
theorem t92497_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,10,9,0,2,3] [] [] t92497 = true := by
  dsimp only [t92497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130115_ok,t130116_ok,t130117_ok,t130118_ok]
  decide +kernel
def t92496 : CertTree := (.branch false t130111 [(2,t130112),(6,t130113),(8,t130114)])
theorem t92496_ok : checkTreeNode 12 85 11 [1,6,0,4,10,8,0,9,0,2,3] [] [] t92496 = true := by
  dsimp only [t92496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130111_ok,t130112_ok,t130113_ok,t130114_ok]
  decide +kernel
def t92495 : CertTree := (.branch false t130107 [(4,t130108),(6,t130109),(8,t130110)])
theorem t92495_ok : checkTreeNode 12 85 11 [1,6,10,4,0,8,0,9,0,2,3] [] [] t92495 = true := by
  dsimp only [t92495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130107_ok,t130108_ok,t130109_ok,t130110_ok]
  decide +kernel
def t92494 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t92494_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,0,9,0,2,3] [10] [] t92494 = true := by
  decide +kernel
def t92493 : CertTree := (.branch false t130103 [(2,t130104),(4,t130105),(7,t130106)])
theorem t92493_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,9,0,10,2,3] [] [] t92493 = true := by
  dsimp only [t92493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130103_ok,t130104_ok,t130105_ok,t130106_ok]
  decide +kernel
def t92492 : CertTree := (.branch false t130099 [(2,t130100),(4,t130101),(8,t130102)])
theorem t92492_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,9,10,0,2,3] [] [] t92492 = true := by
  dsimp only [t92492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130099_ok,t130100_ok,t130101_ok,t130102_ok]
  decide +kernel
def t92491 : CertTree := (.branch false t130095 [(2,t130096),(7,t130097),(8,t130098)])
theorem t92491_ok : checkTreeNode 12 85 11 [1,6,0,4,10,8,9,0,0,2,3] [] [] t92491 = true := by
  dsimp only [t92491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130095_ok,t130096_ok,t130097_ok,t130098_ok]
  decide +kernel
def t92490 : CertTree := (.conflictDup 0 3 5 7)
theorem t92490_ok : checkTreeNode 12 85 11 [1,6,10,4,0,8,9,0,0,2,3] [] [] t92490 = true := by
  decide +kernel
def t92489 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t92489_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,9,0,0,2,3] [10] [] t92489 = true := by
  decide +kernel
def t92488 : CertTree := (.branch false t130091 [(2,t130092),(6,t130093),(7,t130094)])
theorem t92488_ok : checkTreeNode 12 85 11 [1,6,0,4,9,8,0,0,10,2,3] [] [] t92488 = true := by
  dsimp only [t92488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130091_ok,t130092_ok,t130093_ok,t130094_ok]
  decide +kernel
def t92487 : CertTree := (.branch false t130087 [(2,t130088),(6,t130089),(8,t130090)])
theorem t92487_ok : checkTreeNode 12 85 11 [1,6,0,4,9,8,0,10,0,2,3] [] [] t92487 = true := by
  dsimp only [t92487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130087_ok,t130088_ok,t130089_ok,t130090_ok]
  decide +kernel
def t92486 : CertTree := (.branch false t130083 [(2,t130084),(7,t130085),(8,t130086)])
theorem t92486_ok : checkTreeNode 12 85 11 [1,6,0,4,9,8,10,0,0,2,3] [] [] t92486 = true := by
  dsimp only [t92486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130083_ok,t130084_ok,t130085_ok,t130086_ok]
  decide +kernel
def t92485 : CertTree := (.conflictDup 0 3 4 6)
theorem t92485_ok : checkTreeNode 12 85 11 [1,6,10,4,9,8,0,0,0,2,3] [] [] t92485 = true := by
  decide +kernel
def t92484 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t92484_ok : checkTreeNode 12 85 11 [1,6,0,4,9,8,0,0,0,2,3] [10] [] t92484 = true := by
  decide +kernel
def t56006 : CertTree := (.branch false t92544 [(2,t92545),(4,t92546),(5,t92547),(6,t92548)])
theorem t56006_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,0,8,9,2,3] [] [] t56006 = true := by
  dsimp only [t56006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92544_ok,t92545_ok,t92546_ok,t92547_ok,t92548_ok]
  decide +kernel
def t56005 : CertTree := (.branch false t92539 [(2,t92540),(4,t92541),(5,t92542),(8,t92543)])
theorem t56005_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,9,8,0,2,3] [] [] t56005 = true := by
  dsimp only [t56005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92539_ok,t92540_ok,t92541_ok,t92542_ok,t92543_ok]
  decide +kernel
def t56004 : CertTree := (.branch false t92534 [(2,t92535),(4,t92536),(6,t92537),(8,t92538)])
theorem t56004_ok : checkTreeNode 12 85 10 [1,6,0,4,0,9,0,8,0,2,3] [] [] t56004 = true := by
  dsimp only [t56004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92534_ok,t92535_ok,t92536_ok,t92537_ok,t92538_ok]
  decide +kernel
def t56003 : CertTree := (.branch false t92529 [(2,t92530),(5,t92531),(6,t92532),(8,t92533)])
theorem t56003_ok : checkTreeNode 12 85 10 [1,6,0,4,9,0,0,8,0,2,3] [] [] t56003 = true := by
  dsimp only [t56003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92529_ok,t92530_ok,t92531_ok,t92532_ok,t92533_ok]
  decide +kernel
def t56002 : CertTree := (.branch false t92524 [(4,t92525),(5,t92526),(6,t92527),(8,t92528)])
theorem t56002_ok : checkTreeNode 12 85 10 [1,6,9,4,0,0,0,8,0,2,3] [] [] t56002 = true := by
  dsimp only [t56002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92524_ok,t92525_ok,t92526_ok,t92527_ok,t92528_ok]
  decide +kernel
def t56001 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t56001_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,0,8,0,2,3] [9] [] t56001 = true := by
  decide +kernel
def t56000 : CertTree := (.branch false t92519 [(2,t92520),(4,t92521),(5,t92522),(7,t92523)])
theorem t56000_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,8,0,9,2,3] [] [] t56000 = true := by
  dsimp only [t56000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92519_ok,t92520_ok,t92521_ok,t92522_ok,t92523_ok]
  decide +kernel
def t55999 : CertTree := (.branch false t92514 [(2,t92515),(4,t92516),(5,t92517),(8,t92518)])
theorem t55999_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,8,9,0,2,3] [] [] t55999 = true := by
  dsimp only [t55999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92514_ok,t92515_ok,t92516_ok,t92517_ok,t92518_ok]
  decide +kernel
def t55998 : CertTree := (.branch false t92509 [(2,t92510),(4,t92511),(7,t92512),(8,t92513)])
theorem t55998_ok : checkTreeNode 12 85 10 [1,6,0,4,0,9,8,0,0,2,3] [] [] t55998 = true := by
  dsimp only [t55998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92509_ok,t92510_ok,t92511_ok,t92512_ok,t92513_ok]
  decide +kernel
def t55997 : CertTree := (.branch false t92504 [(2,t92505),(5,t92506),(7,t92507),(8,t92508)])
theorem t55997_ok : checkTreeNode 12 85 10 [1,6,0,4,9,0,8,0,0,2,3] [] [] t55997 = true := by
  dsimp only [t55997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92504_ok,t92505_ok,t92506_ok,t92507_ok,t92508_ok]
  decide +kernel
def t55996 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t55996_ok : checkTreeNode 12 85 10 [1,6,9,4,0,0,8,0,0,2,3] [] [] t55996 = true := by
  decide +kernel
def t55995 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t55995_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,8,0,0,2,3] [9] [] t55995 = true := by
  decide +kernel
def t55994 : CertTree := (.branch false t92499 [(2,t92500),(4,t92501),(6,t92502),(7,t92503)])
theorem t55994_ok : checkTreeNode 12 85 10 [1,6,0,4,0,8,0,0,9,2,3] [] [] t55994 = true := by
  dsimp only [t55994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92499_ok,t92500_ok,t92501_ok,t92502_ok,t92503_ok]
  decide +kernel
def t55993 : CertTree := (.branch false t92494 [(2,t92495),(4,t92496),(6,t92497),(8,t92498)])
theorem t55993_ok : checkTreeNode 12 85 10 [1,6,0,4,0,8,0,9,0,2,3] [] [] t55993 = true := by
  dsimp only [t55993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92494_ok,t92495_ok,t92496_ok,t92497_ok,t92498_ok]
  decide +kernel
def t55992 : CertTree := (.branch false t92489 [(2,t92490),(4,t92491),(7,t92492),(8,t92493)])
theorem t55992_ok : checkTreeNode 12 85 10 [1,6,0,4,0,8,9,0,0,2,3] [] [] t55992 = true := by
  dsimp only [t55992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92489_ok,t92490_ok,t92491_ok,t92492_ok,t92493_ok]
  decide +kernel
def t55991 : CertTree := (.branch false t92484 [(2,t92485),(6,t92486),(7,t92487),(8,t92488)])
theorem t55991_ok : checkTreeNode 12 85 10 [1,6,0,4,9,8,0,0,0,2,3] [] [] t55991 = true := by
  dsimp only [t55991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92484_ok,t92485_ok,t92486_ok,t92487_ok,t92488_ok]
  decide +kernel
def t55990 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t55990_ok : checkTreeNode 12 85 10 [1,6,9,4,0,8,0,0,0,2,3] [] [] t55990 = true := by
  decide +kernel
def t55989 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t55989_ok : checkTreeNode 12 85 10 [1,6,0,4,0,8,0,0,0,2,3] [9] [] t55989 = true := by
  decide +kernel
def t30092 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t30092_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,0,0,0,2,3] [8] [] t30092 = true := by
  decide +kernel
def t29966 : CertTree := (.dual 1 [(1,p 0x44f34529418c6)] [])
theorem t29966_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,0,0,8,2,3] [] [] t29966 = true := by
  decide +kernel
def t29965 : CertTree := (.branch false t56001 [(2,t56002),(4,t56003),(5,t56004),(6,t56005),(8,t56006)])
theorem t29965_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,0,8,0,2,3] [] [] t29965 = true := by
  dsimp only [t29965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56001_ok,t56002_ok,t56003_ok,t56004_ok,t56005_ok,t56006_ok]
  decide +kernel
def t29964 : CertTree := (.branch false t55995 [(2,t55996),(4,t55997),(5,t55998),(7,t55999),(8,t56000)])
theorem t29964_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,8,0,0,2,3] [] [] t29964 = true := by
  dsimp only [t29964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55995_ok,t55996_ok,t55997_ok,t55998_ok,t55999_ok,t56000_ok]
  decide +kernel
def t29963 : CertTree := (.branch false t55989 [(2,t55990),(4,t55991),(6,t55992),(7,t55993),(8,t55994)])
theorem t29963_ok : checkTreeNode 12 85 9 [1,6,0,4,0,8,0,0,0,2,3] [] [] t29963 = true := by
  dsimp only [t29963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55989_ok,t55990_ok,t55991_ok,t55992_ok,t55993_ok,t55994_ok]
  decide +kernel
end Pure12L85
