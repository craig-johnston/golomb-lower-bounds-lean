import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210611 : CertTree := (.conflictDup 0 3 8 10)
theorem t210611_ok : checkTreeNode 12 85 17 [1,5,16,4,10,3,8,12,15,7,2] [] [] t210611 = true := by
  decide +kernel
def t210610 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210610_ok : checkTreeNode 12 85 17 [1,5,0,4,10,3,8,12,15,7,2] [16] [] t210610 = true := by
  decide +kernel
def t210609 : CertTree := (.conflictDup 0 3 8 11)
theorem t210609_ok : checkTreeNode 12 85 17 [1,5,16,4,8,3,14,10,13,7,2] [] [] t210609 = true := by
  decide +kernel
def t210608 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210608_ok : checkTreeNode 12 85 17 [1,5,0,4,8,3,14,10,13,7,2] [16] [] t210608 = true := by
  decide +kernel
def t209417 : CertTree := (.branch false t210610 [(2,t210611)])
theorem t209417_ok : checkTreeNode 12 85 16 [1,5,0,4,10,3,8,12,15,7,2] [] [] t209417 = true := by
  dsimp only [t209417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210610_ok,t210611_ok]
  decide +kernel
def t209416 : CertTree := (.conflictDup 1 3 6 8)
theorem t209416_ok : checkTreeNode 12 85 16 [1,5,15,4,10,3,8,12,0,7,2] [] [] t209416 = true := by
  decide +kernel
def t209415 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209415_ok : checkTreeNode 12 85 16 [1,5,0,4,10,3,8,12,0,7,2] [15] [] t209415 = true := by
  decide +kernel
def t209414 : CertTree := (.branch false t210608 [(2,t210609)])
theorem t209414_ok : checkTreeNode 12 85 16 [1,5,0,4,8,3,14,10,13,7,2] [] [] t209414 = true := by
  dsimp only [t209414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210608_ok,t210609_ok]
  decide +kernel
def t205494 : CertTree := (.branch false t209415 [(2,t209416),(8,t209417)])
theorem t205494_ok : checkTreeNode 12 85 15 [1,5,0,4,10,3,8,12,0,7,2] [] [] t205494 = true := by
  dsimp only [t205494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209415_ok,t209416_ok,t209417_ok]
  decide +kernel
def t205493 : CertTree := (.conflictDup 5 7 8 10)
theorem t205493_ok : checkTreeNode 12 85 15 [1,5,0,4,8,3,14,13,10,7,2] [] [] t205493 = true := by
  decide +kernel
def t205492 : CertTree := (.conflictDup 1 3 8 11)
theorem t205492_ok : checkTreeNode 12 85 15 [1,5,14,4,8,3,0,13,10,7,2] [] [] t205492 = true := by
  decide +kernel
def t205491 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205491_ok : checkTreeNode 12 85 15 [1,5,0,4,8,3,0,13,10,7,2] [14] [] t205491 = true := by
  decide +kernel
def t205490 : CertTree := (.advance 3 6 t209414)
theorem t205490_ok : checkTreeNode 12 85 15 [1,5,0,4,8,3,14,10,13,7,2] [] [] t205490 = true := by
  dsimp only [t205490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209414_ok]
  decide +kernel
def t205489 : CertTree := (.conflictDup 0 3 8 10)
theorem t205489_ok : checkTreeNode 12 85 15 [1,5,14,4,8,3,0,10,13,7,2] [] [] t205489 = true := by
  decide +kernel
def t205488 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205488_ok : checkTreeNode 12 85 15 [1,5,0,4,8,3,0,10,13,7,2] [14] [] t205488 = true := by
  decide +kernel
def t205487 : CertTree := (.conflictDup 5 7 8 11)
theorem t205487_ok : checkTreeNode 12 85 15 [1,5,0,4,9,3,14,11,7,8,2] [] [] t205487 = true := by
  decide +kernel
def t205486 : CertTree := (.conflictDup 2 4 7 9)
theorem t205486_ok : checkTreeNode 12 85 15 [1,5,14,4,9,3,0,11,7,8,2] [] [] t205486 = true := by
  decide +kernel
def t205485 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205485_ok : checkTreeNode 12 85 15 [1,5,0,4,9,3,0,11,7,8,2] [14] [] t205485 = true := by
  decide +kernel
def t205484 : CertTree := (.conflictDup 6 8 8 11)
theorem t205484_ok : checkTreeNode 12 85 15 [1,5,0,4,9,3,14,7,11,8,2] [] [] t205484 = true := by
  decide +kernel
def t205483 : CertTree := (.conflictDup 1 3 8 10)
theorem t205483_ok : checkTreeNode 12 85 15 [1,5,14,4,9,3,0,7,11,8,2] [] [] t205483 = true := by
  decide +kernel
def t205482 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205482_ok : checkTreeNode 12 85 15 [1,5,0,4,9,3,0,7,11,8,2] [14] [] t205482 = true := by
  decide +kernel
def t195161 : CertTree := (.conflictDup 3 5 8 10)
theorem t195161_ok : checkTreeNode 12 85 14 [1,5,0,4,13,3,8,12,10,7,2] [] [] t195161 = true := by
  decide +kernel
def t195160 : CertTree := (.conflictDup 0 3 8 11)
theorem t195160_ok : checkTreeNode 12 85 14 [1,5,13,4,0,3,8,12,10,7,2] [] [] t195160 = true := by
  decide +kernel
def t195159 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195159_ok : checkTreeNode 12 85 14 [1,5,0,4,0,3,8,12,10,7,2] [13] [] t195159 = true := by
  decide +kernel
def t195158 : CertTree := (.conflictDup 4 7 7 9)
theorem t195158_ok : checkTreeNode 12 85 14 [1,5,0,4,12,3,8,10,13,7,2] [] [] t195158 = true := by
  decide +kernel
def t195157 : CertTree := (.conflictDup 1 3 6 8)
theorem t195157_ok : checkTreeNode 12 85 14 [1,5,13,4,12,3,8,10,0,7,2] [] [] t195157 = true := by
  decide +kernel
def t195156 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195156_ok : checkTreeNode 12 85 14 [1,5,0,4,12,3,8,10,0,7,2] [13] [] t195156 = true := by
  decide +kernel
def t195155 : CertTree := (.advance 3 5 t205494)
theorem t195155_ok : checkTreeNode 12 85 14 [1,5,0,4,10,3,8,12,0,7,2] [] [] t195155 = true := by
  dsimp only [t195155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205494_ok]
  decide +kernel
def t195154 : CertTree := (.branch false t205491 [(2,t205492),(6,t205493)])
theorem t195154_ok : checkTreeNode 12 85 14 [1,5,0,4,8,3,0,13,10,7,2] [] [] t195154 = true := by
  dsimp only [t195154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205491_ok,t205492_ok,t205493_ok]
  decide +kernel
def t195153 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t195153_ok : checkTreeNode 12 85 14 [1,5,0,4,8,3,13,0,10,7,2] [] [] t195153 = true := by
  decide +kernel
def t195152 : CertTree := (.conflictDup 0 3 8 11)
theorem t195152_ok : checkTreeNode 12 85 14 [1,5,13,4,8,3,0,0,10,7,2] [] [] t195152 = true := by
  decide +kernel
def t195151 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t195151_ok : checkTreeNode 12 85 14 [1,5,0,4,8,3,0,0,10,7,2] [13] [] t195151 = true := by
  decide +kernel
def t195150 : CertTree := (.branch false t205488 [(2,t205489),(6,t205490)])
theorem t195150_ok : checkTreeNode 12 85 14 [1,5,0,4,8,3,0,10,13,7,2] [] [] t195150 = true := by
  dsimp only [t195150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205488_ok,t205489_ok,t205490_ok]
  decide +kernel
def t195149 : CertTree := (.dual 9998 [(833,p 0x5cb4a04a4e34618830c2),(4167,p 0x4a52)] [])
theorem t195149_ok : checkTreeNode 12 85 14 [1,5,0,4,8,3,13,10,0,7,2] [] [] t195149 = true := by
  decide +kernel
def t195148 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t195148_ok : checkTreeNode 12 85 14 [1,5,13,4,8,3,0,10,0,7,2] [] [] t195148 = true := by
  decide +kernel
def t195147 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t195147_ok : checkTreeNode 12 85 14 [1,5,0,4,8,3,0,10,0,7,2] [13] [] t195147 = true := by
  decide +kernel
def t195146 : CertTree := (.conflictDup 3 5 8 11)
theorem t195146_ok : checkTreeNode 12 85 14 [1,5,0,4,13,3,9,11,7,8,2] [] [] t195146 = true := by
  decide +kernel
def t195145 : CertTree := (.conflictDup 2 4 8 11)
theorem t195145_ok : checkTreeNode 12 85 14 [1,5,13,4,0,3,9,11,7,8,2] [] [] t195145 = true := by
  decide +kernel
def t195144 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195144_ok : checkTreeNode 12 85 14 [1,5,0,4,0,3,9,11,7,8,2] [13] [] t195144 = true := by
  decide +kernel
def t195143 : CertTree := (.branch false t205485 [(2,t205486),(6,t205487)])
theorem t195143_ok : checkTreeNode 12 85 14 [1,5,0,4,9,3,0,11,7,8,2] [] [] t195143 = true := by
  dsimp only [t195143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205485_ok,t205486_ok,t205487_ok]
  decide +kernel
def t195142 : CertTree := (.branch false t205482 [(2,t205483),(6,t205484)])
theorem t195142_ok : checkTreeNode 12 85 14 [1,5,0,4,9,3,0,7,11,8,2] [] [] t195142 = true := by
  dsimp only [t195142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205482_ok,t205483_ok,t205484_ok]
  decide +kernel
def t195141 : CertTree := (.conflictDup 4 7 8 11)
theorem t195141_ok : checkTreeNode 12 85 14 [1,5,0,4,13,3,7,8,12,9,2] [] [] t195141 = true := by
  decide +kernel
def t195140 : CertTree := (.conflictDup 0 4 8 11)
theorem t195140_ok : checkTreeNode 12 85 14 [1,5,13,4,0,3,7,8,12,9,2] [] [] t195140 = true := by
  decide +kernel
def t195139 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195139_ok : checkTreeNode 12 85 14 [1,5,0,4,0,3,7,8,12,9,2] [13] [] t195139 = true := by
  decide +kernel
def t174074 : CertTree := (.conflictDup 4 6 8 10)
theorem t174074_ok : checkTreeNode 12 85 13 [1,5,0,4,12,3,11,10,8,7,2] [] [] t174074 = true := by
  decide +kernel
def t174073 : CertTree := (.conflictDup 1 3 8 11)
theorem t174073_ok : checkTreeNode 12 85 13 [1,5,12,4,0,3,11,10,8,7,2] [] [] t174073 = true := by
  decide +kernel
def t174072 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t174072_ok : checkTreeNode 12 85 13 [1,5,0,4,0,3,11,10,8,7,2] [12] [] t174072 = true := by
  decide +kernel
def t174071 : CertTree := (.conflictDup 4 6 8 10)
theorem t174071_ok : checkTreeNode 12 85 13 [1,5,0,4,12,3,10,11,8,7,2] [] [] t174071 = true := by
  decide +kernel
def t174070 : CertTree := (.conflictDup 1 3 8 11)
theorem t174070_ok : checkTreeNode 12 85 13 [1,5,12,4,0,3,10,11,8,7,2] [] [] t174070 = true := by
  decide +kernel
def t174069 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t174069_ok : checkTreeNode 12 85 13 [1,5,0,4,0,3,10,11,8,7,2] [12] [] t174069 = true := by
  decide +kernel
def t174068 : CertTree := (.conflictDup 6 8 8 11)
theorem t174068_ok : checkTreeNode 12 85 13 [1,5,0,4,10,3,12,8,11,7,2] [] [] t174068 = true := by
  decide +kernel
def t174067 : CertTree := (.conflictDup 0 3 8 10)
theorem t174067_ok : checkTreeNode 12 85 13 [1,5,12,4,10,3,0,8,11,7,2] [] [] t174067 = true := by
  decide +kernel
def t174066 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t174066_ok : checkTreeNode 12 85 13 [1,5,0,4,10,3,0,8,11,7,2] [12] [] t174066 = true := by
  decide +kernel
def t174065 : CertTree := (.branch false t195159 [(2,t195160),(4,t195161)])
theorem t174065_ok : checkTreeNode 12 85 13 [1,5,0,4,0,3,8,12,10,7,2] [] [] t174065 = true := by
  dsimp only [t174065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195159_ok,t195160_ok,t195161_ok]
  decide +kernel
def t174064 : CertTree := (.conflictDup 3 6 8 11)
theorem t174064_ok : checkTreeNode 12 85 13 [1,5,0,4,12,3,8,0,10,7,2] [] [] t174064 = true := by
  decide +kernel
def t174063 : CertTree := (.conflictDup 1 3 8 10)
theorem t174063_ok : checkTreeNode 12 85 13 [1,5,12,4,0,3,8,0,10,7,2] [] [] t174063 = true := by
  decide +kernel
def t174062 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174062_ok : checkTreeNode 12 85 13 [1,5,0,4,0,3,8,0,10,7,2] [12] [] t174062 = true := by
  decide +kernel
def t174061 : CertTree := (.conflictDup 5 8 8 11)
theorem t174061_ok : checkTreeNode 12 85 13 [1,5,0,4,0,3,8,10,12,7,2] [] [] t174061 = true := by
  decide +kernel
def t174060 : CertTree := (.branch false t195156 [(2,t195157),(8,t195158)])
theorem t174060_ok : checkTreeNode 12 85 13 [1,5,0,4,12,3,8,10,0,7,2] [] [] t174060 = true := by
  dsimp only [t174060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195156_ok,t195157_ok,t195158_ok]
  decide +kernel
def t174059 : CertTree := (.conflictDup 0 3 6 8)
theorem t174059_ok : checkTreeNode 12 85 13 [1,5,12,4,0,3,8,10,0,7,2] [] [] t174059 = true := by
  decide +kernel
def t174058 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t174058_ok : checkTreeNode 12 85 13 [1,5,0,4,0,3,8,10,0,7,2] [12] [] t174058 = true := by
  decide +kernel
def t174057 : CertTree := (.conflictDup 4 7 8 11)
theorem t174057_ok : checkTreeNode 12 85 13 [1,5,0,4,10,3,8,0,12,7,2] [] [] t174057 = true := by
  decide +kernel
def t174056 : CertTree := (.advance 4 6 t195155)
theorem t174056_ok : checkTreeNode 12 85 13 [1,5,0,4,10,3,8,12,0,7,2] [] [] t174056 = true := by
  dsimp only [t174056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195155_ok]
  decide +kernel
def t174055 : CertTree := (.conflictDup 1 4 4 7)
theorem t174055_ok : checkTreeNode 12 85 13 [1,5,12,4,10,3,8,0,0,7,2] [] [] t174055 = true := by
  decide +kernel
def t174054 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t174054_ok : checkTreeNode 12 85 13 [1,5,0,4,10,3,8,0,0,7,2] [12] [] t174054 = true := by
  decide +kernel
def t174053 : CertTree := (.branch false t195151 [(2,t195152),(6,t195153),(7,t195154)])
theorem t174053_ok : checkTreeNode 12 85 13 [1,5,0,4,8,3,0,0,10,7,2] [] [] t174053 = true := by
  dsimp only [t174053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195151_ok,t195152_ok,t195153_ok,t195154_ok]
  decide +kernel
def t174052 : CertTree := (.branch false t195147 [(2,t195148),(6,t195149),(8,t195150)])
theorem t174052_ok : checkTreeNode 12 85 13 [1,5,0,4,8,3,0,10,0,7,2] [] [] t174052 = true := by
  dsimp only [t174052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195147_ok,t195148_ok,t195149_ok,t195150_ok]
  decide +kernel
def t174051 : CertTree := (.conflictDup 4 6 8 10)
theorem t174051_ok : checkTreeNode 12 85 13 [1,5,0,4,12,3,11,9,7,8,2] [] [] t174051 = true := by
  decide +kernel
def t174050 : CertTree := (.conflictDup 1 3 8 11)
theorem t174050_ok : checkTreeNode 12 85 13 [1,5,12,4,0,3,11,9,7,8,2] [] [] t174050 = true := by
  decide +kernel
def t174049 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t174049_ok : checkTreeNode 12 85 13 [1,5,0,4,0,3,11,9,7,8,2] [12] [] t174049 = true := by
  decide +kernel
def t174048 : CertTree := (.branch false t195144 [(2,t195145),(4,t195146)])
theorem t174048_ok : checkTreeNode 12 85 13 [1,5,0,4,0,3,9,11,7,8,2] [] [] t174048 = true := by
  dsimp only [t174048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195144_ok,t195145_ok,t195146_ok]
  decide +kernel
def t174047 : CertTree := (.advance 3 5 t195143)
theorem t174047_ok : checkTreeNode 12 85 13 [1,5,0,4,9,3,0,11,7,8,2] [] [] t174047 = true := by
  dsimp only [t174047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195143_ok]
  decide +kernel
def t174046 : CertTree := (.conflictDup 5 7 7 9)
theorem t174046_ok : checkTreeNode 12 85 13 [1,5,0,4,10,3,12,8,7,9,2] [] [] t174046 = true := by
  decide +kernel
def t174045 : CertTree := (.conflictDup 0 3 8 11)
theorem t174045_ok : checkTreeNode 12 85 13 [1,5,12,4,10,3,0,8,7,9,2] [] [] t174045 = true := by
  decide +kernel
def t174044 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t174044_ok : checkTreeNode 12 85 13 [1,5,0,4,10,3,0,8,7,9,2] [12] [] t174044 = true := by
  decide +kernel
def t174043 : CertTree := (.conflictDup 3 6 8 11)
theorem t174043_ok : checkTreeNode 12 85 13 [1,5,0,4,12,3,11,7,9,8,2] [] [] t174043 = true := by
  decide +kernel
def t174042 : CertTree := (.conflictDup 1 3 8 10)
theorem t174042_ok : checkTreeNode 12 85 13 [1,5,12,4,0,3,11,7,9,8,2] [] [] t174042 = true := by
  decide +kernel
def t174041 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t174041_ok : checkTreeNode 12 85 13 [1,5,0,4,0,3,11,7,9,8,2] [12] [] t174041 = true := by
  decide +kernel
def t174040 : CertTree := (.conflictDup 6 8 8 11)
theorem t174040_ok : checkTreeNode 12 85 13 [1,5,0,4,11,3,12,7,9,8,2] [] [] t174040 = true := by
  decide +kernel
def t174039 : CertTree := (.conflictDup 1 3 8 10)
theorem t174039_ok : checkTreeNode 12 85 13 [1,5,12,4,11,3,0,7,9,8,2] [] [] t174039 = true := by
  decide +kernel
def t174038 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t174038_ok : checkTreeNode 12 85 13 [1,5,0,4,11,3,0,7,9,8,2] [12] [] t174038 = true := by
  decide +kernel
def t174037 : CertTree := (.advance 3 5 t195142)
theorem t174037_ok : checkTreeNode 12 85 13 [1,5,0,4,9,3,0,7,11,8,2] [] [] t174037 = true := by
  dsimp only [t174037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195142_ok]
  decide +kernel
def t174036 : CertTree := (.conflictDup 6 8 8 11)
theorem t174036_ok : checkTreeNode 12 85 13 [1,5,0,4,0,3,7,12,8,9,2] [] [] t174036 = true := by
  decide +kernel
def t174035 : CertTree := (.conflictDup 3 6 8 11)
theorem t174035_ok : checkTreeNode 12 85 13 [1,5,0,4,12,3,7,0,8,9,2] [] [] t174035 = true := by
  decide +kernel
def t174034 : CertTree := (.conflictDup 1 3 8 10)
theorem t174034_ok : checkTreeNode 12 85 13 [1,5,12,4,0,3,7,0,8,9,2] [] [] t174034 = true := by
  decide +kernel
def t174033 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174033_ok : checkTreeNode 12 85 13 [1,5,0,4,0,3,7,0,8,9,2] [12] [] t174033 = true := by
  decide +kernel
def t174032 : CertTree := (.branch false t195139 [(2,t195140),(4,t195141)])
theorem t174032_ok : checkTreeNode 12 85 13 [1,5,0,4,0,3,7,8,12,9,2] [] [] t174032 = true := by
  dsimp only [t174032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195139_ok,t195140_ok,t195141_ok]
  decide +kernel
def t174031 : CertTree := (.conflictDup 4 6 6 8)
theorem t174031_ok : checkTreeNode 12 85 13 [1,5,0,4,12,3,7,8,0,9,2] [] [] t174031 = true := by
  decide +kernel
def t174030 : CertTree := (.conflictDup 0 3 5 8)
theorem t174030_ok : checkTreeNode 12 85 13 [1,5,12,4,0,3,7,8,0,9,2] [] [] t174030 = true := by
  decide +kernel
def t174029 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t174029_ok : checkTreeNode 12 85 13 [1,5,0,4,0,3,7,8,0,9,2] [12] [] t174029 = true := by
  decide +kernel
def t140061 : CertTree := (.branch false t174072 [(2,t174073),(4,t174074)])
theorem t140061_ok : checkTreeNode 12 85 12 [1,5,0,4,0,3,11,10,8,7,2] [] [] t140061 = true := by
  dsimp only [t140061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174072_ok,t174073_ok,t174074_ok]
  decide +kernel
def t140060 : CertTree := (.conflictDup 3 5 8 10)
theorem t140060_ok : checkTreeNode 12 85 12 [1,5,0,4,11,3,0,10,8,7,2] [] [] t140060 = true := by
  decide +kernel
def t140059 : CertTree := (.conflictDup 0 3 8 11)
theorem t140059_ok : checkTreeNode 12 85 12 [1,5,11,4,0,3,0,10,8,7,2] [] [] t140059 = true := by
  decide +kernel
def t140058 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t140058_ok : checkTreeNode 12 85 12 [1,5,0,4,0,3,0,10,8,7,2] [11] [] t140058 = true := by
  decide +kernel
def t140057 : CertTree := (.branch false t174069 [(2,t174070),(4,t174071)])
theorem t140057_ok : checkTreeNode 12 85 12 [1,5,0,4,0,3,10,11,8,7,2] [] [] t140057 = true := by
  dsimp only [t140057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174069_ok,t174070_ok,t174071_ok]
  decide +kernel
def t140056 : CertTree := (.conflictDup 3 5 8 10)
theorem t140056_ok : checkTreeNode 12 85 12 [1,5,0,4,11,3,10,0,8,7,2] [] [] t140056 = true := by
  decide +kernel
def t140055 : CertTree := (.conflictDup 0 3 8 11)
theorem t140055_ok : checkTreeNode 12 85 12 [1,5,11,4,0,3,10,0,8,7,2] [] [] t140055 = true := by
  decide +kernel
def t140054 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t140054_ok : checkTreeNode 12 85 12 [1,5,0,4,0,3,10,0,8,7,2] [11] [] t140054 = true := by
  decide +kernel
def t140053 : CertTree := (.conflictDup 6 8 8 11)
theorem t140053_ok : checkTreeNode 12 85 12 [1,5,0,4,0,3,11,8,10,7,2] [] [] t140053 = true := by
  decide +kernel
def t140052 : CertTree := (.conflictDup 3 6 7 9)
theorem t140052_ok : checkTreeNode 12 85 12 [1,5,0,4,11,3,0,8,10,7,2] [] [] t140052 = true := by
  decide +kernel
def t140051 : CertTree := (.conflictDup 0 3 8 10)
theorem t140051_ok : checkTreeNode 12 85 12 [1,5,11,4,0,3,0,8,10,7,2] [] [] t140051 = true := by
  decide +kernel
def t140050 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t140050_ok : checkTreeNode 12 85 12 [1,5,0,4,0,3,0,8,10,7,2] [11] [] t140050 = true := by
  decide +kernel
def t140049 : CertTree := (.conflictDup 6 8 8 10)
theorem t140049_ok : checkTreeNode 12 85 12 [1,5,0,4,0,3,10,8,11,7,2] [] [] t140049 = true := by
  decide +kernel
def t140048 : CertTree := (.conflictDup 3 6 6 8)
theorem t140048_ok : checkTreeNode 12 85 12 [1,5,0,4,11,3,10,8,0,7,2] [] [] t140048 = true := by
  decide +kernel
def t140047 : CertTree := (.conflictDup 0 4 5 8)
theorem t140047_ok : checkTreeNode 12 85 12 [1,5,11,4,0,3,10,8,0,7,2] [] [] t140047 = true := by
  decide +kernel
def t140046 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t140046_ok : checkTreeNode 12 85 12 [1,5,0,4,0,3,10,8,0,7,2] [11] [] t140046 = true := by
  decide +kernel
def t140045 : CertTree := (.branch false t174066 [(2,t174067),(6,t174068)])
theorem t140045_ok : checkTreeNode 12 85 12 [1,5,0,4,10,3,0,8,11,7,2] [] [] t140045 = true := by
  dsimp only [t140045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174066_ok,t174067_ok,t174068_ok]
  decide +kernel
def t140044 : CertTree := (.conflictDup 3 5 5 7)
theorem t140044_ok : checkTreeNode 12 85 12 [1,5,0,4,10,3,11,8,0,7,2] [] [] t140044 = true := by
  decide +kernel
def t140043 : CertTree := (.conflictDup 0 3 3 6)
theorem t140043_ok : checkTreeNode 12 85 12 [1,5,11,4,10,3,0,8,0,7,2] [] [] t140043 = true := by
  decide +kernel
def t140042 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t140042_ok : checkTreeNode 12 85 12 [1,5,0,4,10,3,0,8,0,7,2] [11] [] t140042 = true := by
  decide +kernel
def t140041 : CertTree := (.branch false t174062 [(2,t174063),(4,t174064),(7,t174065)])
theorem t140041_ok : checkTreeNode 12 85 12 [1,5,0,4,0,3,8,0,10,7,2] [] [] t140041 = true := by
  dsimp only [t140041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174062_ok,t174063_ok,t174064_ok,t174065_ok]
  decide +kernel
def t140040 : CertTree := (.branch false t174058 [(2,t174059),(4,t174060),(8,t174061)])
theorem t140040_ok : checkTreeNode 12 85 12 [1,5,0,4,0,3,8,10,0,7,2] [] [] t140040 = true := by
  dsimp only [t140040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174058_ok,t174059_ok,t174060_ok,t174061_ok]
  decide +kernel
def t140039 : CertTree := (.branch false t174054 [(2,t174055),(7,t174056),(8,t174057)])
theorem t140039_ok : checkTreeNode 12 85 12 [1,5,0,4,10,3,8,0,0,7,2] [] [] t140039 = true := by
  dsimp only [t140039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174054_ok,t174055_ok,t174056_ok,t174057_ok]
  decide +kernel
def t140038 : CertTree := (.advance 3 5 t174053)
theorem t140038_ok : checkTreeNode 12 85 12 [1,5,0,4,8,3,0,0,10,7,2] [] [] t140038 = true := by
  dsimp only [t140038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174053_ok]
  decide +kernel
def t140037 : CertTree := (.advance 3 5 t174052)
theorem t140037_ok : checkTreeNode 12 85 12 [1,5,0,4,8,3,0,10,0,7,2] [] [] t140037 = true := by
  dsimp only [t140037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174052_ok]
  decide +kernel
def t140036 : CertTree := (.branch false t174049 [(2,t174050),(4,t174051)])
theorem t140036_ok : checkTreeNode 12 85 12 [1,5,0,4,0,3,11,9,7,8,2] [] [] t140036 = true := by
  dsimp only [t140036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174049_ok,t174050_ok,t174051_ok]
  decide +kernel
def t140035 : CertTree := (.conflictDup 3 5 8 10)
theorem t140035_ok : checkTreeNode 12 85 12 [1,5,0,4,11,3,0,9,7,8,2] [] [] t140035 = true := by
  decide +kernel
def t140034 : CertTree := (.conflictDup 0 3 8 11)
theorem t140034_ok : checkTreeNode 12 85 12 [1,5,11,4,0,3,0,9,7,8,2] [] [] t140034 = true := by
  decide +kernel
def t140033 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t140033_ok : checkTreeNode 12 85 12 [1,5,0,4,0,3,0,9,7,8,2] [11] [] t140033 = true := by
  decide +kernel
def t140032 : CertTree := (.advance 5 7 t174048)
theorem t140032_ok : checkTreeNode 12 85 12 [1,5,0,4,0,3,9,11,7,8,2] [] [] t140032 = true := by
  dsimp only [t140032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174048_ok]
  decide +kernel
def t140031 : CertTree := (.conflictDup 3 5 8 10)
theorem t140031_ok : checkTreeNode 12 85 12 [1,5,0,4,11,3,9,0,7,8,2] [] [] t140031 = true := by
  decide +kernel
def t140030 : CertTree := (.conflictDup 0 3 8 11)
theorem t140030_ok : checkTreeNode 12 85 12 [1,5,11,4,0,3,9,0,7,8,2] [] [] t140030 = true := by
  decide +kernel
def t140029 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t140029_ok : checkTreeNode 12 85 12 [1,5,0,4,0,3,9,0,7,8,2] [11] [] t140029 = true := by
  decide +kernel
def t140028 : CertTree := (.advance 4 6 t174047)
theorem t140028_ok : checkTreeNode 12 85 12 [1,5,0,4,9,3,0,11,7,8,2] [] [] t140028 = true := by
  dsimp only [t140028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174047_ok]
  decide +kernel
def t140027 : CertTree := (.dual 10003 [(1429,p 0x26420e2c418820c2),(5714,p 0x4210)] [])
theorem t140027_ok : checkTreeNode 12 85 12 [1,5,0,4,9,3,11,0,7,8,2] [] [] t140027 = true := by
  decide +kernel
def t140026 : CertTree := (.conflictDup 0 3 8 11)
theorem t140026_ok : checkTreeNode 12 85 12 [1,5,11,4,9,3,0,0,7,8,2] [] [] t140026 = true := by
  decide +kernel
def t140025 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t140025_ok : checkTreeNode 12 85 12 [1,5,0,4,9,3,0,0,7,8,2] [11] [] t140025 = true := by
  decide +kernel
def t140024 : CertTree := (.branch false t174044 [(2,t174045),(6,t174046)])
theorem t140024_ok : checkTreeNode 12 85 12 [1,5,0,4,10,3,0,8,7,9,2] [] [] t140024 = true := by
  dsimp only [t140024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174044_ok,t174045_ok,t174046_ok]
  decide +kernel
def t140023 : CertTree := (.branch false t174041 [(2,t174042),(4,t174043)])
theorem t140023_ok : checkTreeNode 12 85 12 [1,5,0,4,0,3,11,7,9,8,2] [] [] t140023 = true := by
  dsimp only [t140023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174041_ok,t174042_ok,t174043_ok]
  decide +kernel
def t140022 : CertTree := (.branch false t174038 [(2,t174039),(6,t174040)])
theorem t140022_ok : checkTreeNode 12 85 12 [1,5,0,4,11,3,0,7,9,8,2] [] [] t140022 = true := by
  dsimp only [t140022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174038_ok,t174039_ok,t174040_ok]
  decide +kernel
def t140021 : CertTree := (.conflictDup 0 3 8 10)
theorem t140021_ok : checkTreeNode 12 85 12 [1,5,11,4,0,3,0,7,9,8,2] [] [] t140021 = true := by
  decide +kernel
def t140020 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t140020_ok : checkTreeNode 12 85 12 [1,5,0,4,0,3,0,7,9,8,2] [11] [] t140020 = true := by
  decide +kernel
def t140019 : CertTree := (.conflictDup 5 8 8 10)
theorem t140019_ok : checkTreeNode 12 85 12 [1,5,0,4,0,3,9,7,11,8,2] [] [] t140019 = true := by
  decide +kernel
def t140018 : CertTree := (.dual 13 [(1,p 0x172d2816938b4984a4a3c618830c2)] [])
theorem t140018_ok : checkTreeNode 12 85 12 [1,5,0,4,11,3,9,7,0,8,2] [] [] t140018 = true := by
  decide +kernel
def t140017 : CertTree := (.conflictDup 1 3 6 8)
theorem t140017_ok : checkTreeNode 12 85 12 [1,5,11,4,0,3,9,7,0,8,2] [] [] t140017 = true := by
  decide +kernel
def t140016 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t140016_ok : checkTreeNode 12 85 12 [1,5,0,4,0,3,9,7,0,8,2] [11] [] t140016 = true := by
  decide +kernel
def t140015 : CertTree := (.advance 4 6 t174037)
theorem t140015_ok : checkTreeNode 12 85 12 [1,5,0,4,9,3,0,7,11,8,2] [] [] t140015 = true := by
  dsimp only [t140015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174037_ok]
  decide +kernel
def t140014 : CertTree := (.dual 13 [(1,p 0x172d2816938b4984a4a3c618830c2)] [])
theorem t140014_ok : checkTreeNode 12 85 12 [1,5,0,4,9,3,11,7,0,8,2] [] [] t140014 = true := by
  decide +kernel
def t140013 : CertTree := (.conflictDup 1 3 3 6)
theorem t140013_ok : checkTreeNode 12 85 12 [1,5,11,4,9,3,0,7,0,8,2] [] [] t140013 = true := by
  decide +kernel
def t140012 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t140012_ok : checkTreeNode 12 85 12 [1,5,0,4,9,3,0,7,0,8,2] [11] [] t140012 = true := by
  decide +kernel
def t140011 : CertTree := (.branch false t174033 [(2,t174034),(4,t174035),(7,t174036)])
theorem t140011_ok : checkTreeNode 12 85 12 [1,5,0,4,0,3,7,0,8,9,2] [] [] t140011 = true := by
  dsimp only [t140011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174033_ok,t174034_ok,t174035_ok,t174036_ok]
  decide +kernel
def t140010 : CertTree := (.branch false t174029 [(2,t174030),(4,t174031),(8,t174032)])
theorem t140010_ok : checkTreeNode 12 85 12 [1,5,0,4,0,3,7,8,0,9,2] [] [] t140010 = true := by
  dsimp only [t140010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174029_ok,t174030_ok,t174031_ok,t174032_ok]
  decide +kernel
def t101217 : CertTree := (.branch false t140058 [(2,t140059),(4,t140060),(6,t140061)])
theorem t101217_ok : checkTreeNode 12 85 11 [1,5,0,4,0,3,0,10,8,7,2] [] [] t101217 = true := by
  dsimp only [t101217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140058_ok,t140059_ok,t140060_ok,t140061_ok]
  decide +kernel
def t101216 : CertTree := (.branch false t140054 [(2,t140055),(4,t140056),(7,t140057)])
theorem t101216_ok : checkTreeNode 12 85 11 [1,5,0,4,0,3,10,0,8,7,2] [] [] t101216 = true := by
  dsimp only [t101216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140054_ok,t140055_ok,t140056_ok,t140057_ok]
  decide +kernel
def t101215 : CertTree := (.conflictDup 3 6 8 11)
theorem t101215_ok : checkTreeNode 12 85 11 [1,5,0,4,10,3,0,0,8,7,2] [] [] t101215 = true := by
  decide +kernel
def t101214 : CertTree := (.conflictDup 1 3 8 10)
theorem t101214_ok : checkTreeNode 12 85 11 [1,5,10,4,0,3,0,0,8,7,2] [] [] t101214 = true := by
  decide +kernel
def t101213 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t101213_ok : checkTreeNode 12 85 11 [1,5,0,4,0,3,0,0,8,7,2] [10] [] t101213 = true := by
  decide +kernel
def t101212 : CertTree := (.branch false t140050 [(2,t140051),(4,t140052),(6,t140053)])
theorem t101212_ok : checkTreeNode 12 85 11 [1,5,0,4,0,3,0,8,10,7,2] [] [] t101212 = true := by
  dsimp only [t101212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140050_ok,t140051_ok,t140052_ok,t140053_ok]
  decide +kernel
def t101211 : CertTree := (.branch false t140046 [(2,t140047),(4,t140048),(8,t140049)])
theorem t101211_ok : checkTreeNode 12 85 11 [1,5,0,4,0,3,10,8,0,7,2] [] [] t101211 = true := by
  dsimp only [t101211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140046_ok,t140047_ok,t140048_ok,t140049_ok]
  decide +kernel
def t101210 : CertTree := (.branch false t140042 [(2,t140043),(6,t140044),(8,t140045)])
theorem t101210_ok : checkTreeNode 12 85 11 [1,5,0,4,10,3,0,8,0,7,2] [] [] t101210 = true := by
  dsimp only [t101210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140042_ok,t140043_ok,t140044_ok,t140045_ok]
  decide +kernel
def t101209 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t101209_ok : checkTreeNode 12 85 11 [1,5,10,4,0,3,0,8,0,7,2] [] [] t101209 = true := by
  decide +kernel
def t101208 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101208_ok : checkTreeNode 12 85 11 [1,5,0,4,0,3,0,8,0,7,2] [10] [] t101208 = true := by
  decide +kernel
def t101207 : CertTree := (.advance 5 7 t140041)
theorem t101207_ok : checkTreeNode 12 85 11 [1,5,0,4,0,3,8,0,10,7,2] [] [] t101207 = true := by
  dsimp only [t101207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140041_ok]
  decide +kernel
def t101206 : CertTree := (.advance 5 7 t140040)
theorem t101206_ok : checkTreeNode 12 85 11 [1,5,0,4,0,3,8,10,0,7,2] [] [] t101206 = true := by
  dsimp only [t101206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140040_ok]
  decide +kernel
def t101205 : CertTree := (.advance 5 7 t140039)
theorem t101205_ok : checkTreeNode 12 85 11 [1,5,0,4,10,3,8,0,0,7,2] [] [] t101205 = true := by
  dsimp only [t101205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140039_ok]
  decide +kernel
def t101204 : CertTree := (.dual 8 [(1,p 0xba6420e21061e3148),(1,p 0xba6420e21061a2948)] [])
theorem t101204_ok : checkTreeNode 12 85 11 [1,5,10,4,0,3,8,0,0,7,2] [] [] t101204 = true := by
  decide +kernel
def t101203 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t101203_ok : checkTreeNode 12 85 11 [1,5,0,4,0,3,8,0,0,7,2] [10] [] t101203 = true := by
  decide +kernel
def t101202 : CertTree := (.advance 4 6 t140038)
theorem t101202_ok : checkTreeNode 12 85 11 [1,5,0,4,8,3,0,0,10,7,2] [] [] t101202 = true := by
  dsimp only [t101202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140038_ok]
  decide +kernel
def t101201 : CertTree := (.advance 4 6 t140037)
theorem t101201_ok : checkTreeNode 12 85 11 [1,5,0,4,8,3,0,10,0,7,2] [] [] t101201 = true := by
  dsimp only [t101201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140037_ok]
  decide +kernel
def t101200 : CertTree := (.dual 10003 [(1429,p 0x174c841c420c2c418820c2),(4285,p 0x264210)] [])
theorem t101200_ok : checkTreeNode 12 85 11 [1,5,0,4,8,3,10,0,0,7,2] [] [] t101200 = true := by
  decide +kernel
def t101199 : CertTree := (.conflictDup 1 3 3 6)
theorem t101199_ok : checkTreeNode 12 85 11 [1,5,10,4,8,3,0,0,0,7,2] [] [] t101199 = true := by
  decide +kernel
def t101198 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t101198_ok : checkTreeNode 12 85 11 [1,5,0,4,8,3,0,0,0,7,2] [10] [] t101198 = true := by
  decide +kernel
def t101197 : CertTree := (.branch false t140033 [(2,t140034),(4,t140035),(6,t140036)])
theorem t101197_ok : checkTreeNode 12 85 11 [1,5,0,4,0,3,0,9,7,8,2] [] [] t101197 = true := by
  dsimp only [t101197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140033_ok,t140034_ok,t140035_ok,t140036_ok]
  decide +kernel
def t101196 : CertTree := (.branch false t140029 [(2,t140030),(4,t140031),(7,t140032)])
theorem t101196_ok : checkTreeNode 12 85 11 [1,5,0,4,0,3,9,0,7,8,2] [] [] t101196 = true := by
  dsimp only [t101196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140029_ok,t140030_ok,t140031_ok,t140032_ok]
  decide +kernel
def t101195 : CertTree := (.branch false t140025 [(2,t140026),(6,t140027),(7,t140028)])
theorem t101195_ok : checkTreeNode 12 85 11 [1,5,0,4,9,3,0,0,7,8,2] [] [] t101195 = true := by
  dsimp only [t101195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140025_ok,t140026_ok,t140027_ok,t140028_ok]
  decide +kernel
def t101194 : CertTree := (.conflictDup 6 8 8 11)
theorem t101194_ok : checkTreeNode 12 85 11 [1,5,0,4,0,3,10,8,7,9,2] [] [] t101194 = true := by
  decide +kernel
def t101193 : CertTree := (.advance 9 11 t140024)
theorem t101193_ok : checkTreeNode 12 85 11 [1,5,0,4,10,3,0,8,7,9,2] [] [] t101193 = true := by
  dsimp only [t101193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140024_ok]
  decide +kernel
def t101192 : CertTree := (.conflictDup 0 3 8 10)
theorem t101192_ok : checkTreeNode 12 85 11 [1,5,10,4,0,3,0,8,7,9,2] [] [] t101192 = true := by
  decide +kernel
def t101191 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101191_ok : checkTreeNode 12 85 11 [1,5,0,4,0,3,0,8,7,9,2] [10] [] t101191 = true := by
  decide +kernel
def t101190 : CertTree := (.conflictDup 4 6 9 11)
theorem t101190_ok : checkTreeNode 12 85 11 [1,5,0,4,9,3,0,8,7,10,2] [] [] t101190 = true := by
  decide +kernel
def t101189 : CertTree := (.conflictDup 3 5 5 7)
theorem t101189_ok : checkTreeNode 12 85 11 [1,5,0,4,9,3,10,8,7,0,2] [] [] t101189 = true := by
  decide +kernel
def t101188 : CertTree := (.conflictDup 1 3 7 9)
theorem t101188_ok : checkTreeNode 12 85 11 [1,5,10,4,9,3,0,8,7,0,2] [] [] t101188 = true := by
  decide +kernel
def t101187 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t101187_ok : checkTreeNode 12 85 11 [1,5,0,4,9,3,0,8,7,0,2] [10] [] t101187 = true := by
  decide +kernel
def t101186 : CertTree := (.conflictDup 3 5 9 11)
theorem t101186_ok : checkTreeNode 12 85 11 [1,5,0,4,8,3,0,9,7,10,2] [] [] t101186 = true := by
  decide +kernel
def t101185 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t101185_ok : checkTreeNode 12 85 11 [1,5,0,4,8,3,10,9,7,0,2] [] [] t101185 = true := by
  decide +kernel
def t101184 : CertTree := (.conflictDup 0 3 7 9)
theorem t101184_ok : checkTreeNode 12 85 11 [1,5,10,4,8,3,0,9,7,0,2] [] [] t101184 = true := by
  decide +kernel
def t101183 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t101183_ok : checkTreeNode 12 85 11 [1,5,0,4,8,3,0,9,7,0,2] [10] [] t101183 = true := by
  decide +kernel
def t101182 : CertTree := (.branch false t140020 [(2,t140021),(4,t140022),(6,t140023)])
theorem t101182_ok : checkTreeNode 12 85 11 [1,5,0,4,0,3,0,7,9,8,2] [] [] t101182 = true := by
  dsimp only [t101182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140020_ok,t140021_ok,t140022_ok,t140023_ok]
  decide +kernel
def t101181 : CertTree := (.branch false t140016 [(2,t140017),(4,t140018),(8,t140019)])
theorem t101181_ok : checkTreeNode 12 85 11 [1,5,0,4,0,3,9,7,0,8,2] [] [] t101181 = true := by
  dsimp only [t101181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140016_ok,t140017_ok,t140018_ok,t140019_ok]
  decide +kernel
def t101180 : CertTree := (.branch false t140012 [(2,t140013),(6,t140014),(8,t140015)])
theorem t101180_ok : checkTreeNode 12 85 11 [1,5,0,4,9,3,0,7,0,8,2] [] [] t101180 = true := by
  dsimp only [t101180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140012_ok,t140013_ok,t140014_ok,t140015_ok]
  decide +kernel
def t101179 : CertTree := (.conflictDup 6 8 8 10)
theorem t101179_ok : checkTreeNode 12 85 11 [1,5,0,4,0,3,10,7,8,9,2] [] [] t101179 = true := by
  decide +kernel
def t101178 : CertTree := (.conflictDup 3 6 8 10)
theorem t101178_ok : checkTreeNode 12 85 11 [1,5,0,4,10,3,0,7,8,9,2] [] [] t101178 = true := by
  decide +kernel
def t101177 : CertTree := (.conflictDup 1 4 8 11)
theorem t101177_ok : checkTreeNode 12 85 11 [1,5,10,4,0,3,0,7,8,9,2] [] [] t101177 = true := by
  decide +kernel
def t101176 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101176_ok : checkTreeNode 12 85 11 [1,5,0,4,0,3,0,7,8,9,2] [10] [] t101176 = true := by
  decide +kernel
def t101175 : CertTree := (.conflictDup 4 6 9 11)
theorem t101175_ok : checkTreeNode 12 85 11 [1,5,0,4,9,3,0,7,8,10,2] [] [] t101175 = true := by
  decide +kernel
def t101174 : CertTree := (.conflictDup 3 5 5 7)
theorem t101174_ok : checkTreeNode 12 85 11 [1,5,0,4,9,3,10,7,8,0,2] [] [] t101174 = true := by
  decide +kernel
def t101173 : CertTree := (.conflictDup 1 3 7 9)
theorem t101173_ok : checkTreeNode 12 85 11 [1,5,10,4,9,3,0,7,8,0,2] [] [] t101173 = true := by
  decide +kernel
def t101172 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t101172_ok : checkTreeNode 12 85 11 [1,5,0,4,9,3,0,7,8,0,2] [10] [] t101172 = true := by
  decide +kernel
def t101171 : CertTree := (.advance 9 11 t140011)
theorem t101171_ok : checkTreeNode 12 85 11 [1,5,0,4,0,3,7,0,8,9,2] [] [] t101171 = true := by
  dsimp only [t101171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140011_ok]
  decide +kernel
def t101170 : CertTree := (.advance 9 11 t140010)
theorem t101170_ok : checkTreeNode 12 85 11 [1,5,0,4,0,3,7,8,0,9,2] [] [] t101170 = true := by
  dsimp only [t101170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140010_ok]
  decide +kernel
def t63250 : CertTree := (.branch false t101213 [(2,t101214),(4,t101215),(6,t101216),(7,t101217)])
theorem t63250_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,0,0,8,7,2] [] [] t63250 = true := by
  dsimp only [t63250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101213_ok,t101214_ok,t101215_ok,t101216_ok,t101217_ok]
  decide +kernel
def t63249 : CertTree := (.branch false t101208 [(2,t101209),(4,t101210),(6,t101211),(8,t101212)])
theorem t63249_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,0,8,0,7,2] [] [] t63249 = true := by
  dsimp only [t63249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101208_ok,t101209_ok,t101210_ok,t101211_ok,t101212_ok]
  decide +kernel
def t63248 : CertTree := (.branch false t101203 [(2,t101204),(4,t101205),(7,t101206),(8,t101207)])
theorem t63248_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,8,0,0,7,2] [] [] t63248 = true := by
  dsimp only [t63248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101203_ok,t101204_ok,t101205_ok,t101206_ok,t101207_ok]
  decide +kernel
def t63247 : CertTree := (.branch false t101198 [(2,t101199),(6,t101200),(7,t101201),(8,t101202)])
theorem t63247_ok : checkTreeNode 12 85 10 [1,5,0,4,8,3,0,0,0,7,2] [] [] t63247 = true := by
  dsimp only [t63247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101198_ok,t101199_ok,t101200_ok,t101201_ok,t101202_ok]
  decide +kernel
def t63246 : CertTree := (.advance 9 11 t101197)
theorem t63246_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,0,9,7,8,2] [] [] t63246 = true := by
  dsimp only [t63246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101197_ok]
  decide +kernel
def t63245 : CertTree := (.advance 9 11 t101196)
theorem t63245_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,9,0,7,8,2] [] [] t63245 = true := by
  dsimp only [t63245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101196_ok]
  decide +kernel
def t63244 : CertTree := (.advance 9 11 t101195)
theorem t63244_ok : checkTreeNode 12 85 10 [1,5,0,4,9,3,0,0,7,8,2] [] [] t63244 = true := by
  dsimp only [t63244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101195_ok]
  decide +kernel
def t63243 : CertTree := (.conflictDup 0 3 8 10)
theorem t63243_ok : checkTreeNode 12 85 10 [1,5,9,4,0,3,0,0,7,8,2] [] [] t63243 = true := by
  decide +kernel
def t63242 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t63242_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,0,0,7,8,2] [9] [] t63242 = true := by
  decide +kernel
def t63241 : CertTree := (.branch false t101191 [(2,t101192),(4,t101193),(6,t101194)])
theorem t63241_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,0,8,7,9,2] [] [] t63241 = true := by
  dsimp only [t63241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101191_ok,t101192_ok,t101193_ok,t101194_ok]
  decide +kernel
def t63240 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t63240_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,9,8,7,0,2] [] [] t63240 = true := by
  decide +kernel
def t63239 : CertTree := (.branch false t101187 [(2,t101188),(6,t101189),(9,t101190)])
theorem t63239_ok : checkTreeNode 12 85 10 [1,5,0,4,9,3,0,8,7,0,2] [] [] t63239 = true := by
  dsimp only [t63239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101187_ok,t101188_ok,t101189_ok,t101190_ok]
  decide +kernel
def t63238 : CertTree := (.conflictDup 0 3 7 9)
theorem t63238_ok : checkTreeNode 12 85 10 [1,5,9,4,0,3,0,8,7,0,2] [] [] t63238 = true := by
  decide +kernel
def t63237 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t63237_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,0,8,7,0,2] [9] [] t63237 = true := by
  decide +kernel
def t63236 : CertTree := (.conflictDup 5 7 9 11)
theorem t63236_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,8,0,7,9,2] [] [] t63236 = true := by
  decide +kernel
def t63235 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t63235_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,8,9,7,0,2] [] [] t63235 = true := by
  decide +kernel
def t63234 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x2e5a924c841c420c2c418820c2),(1731,p 0x5a94)] [])
theorem t63234_ok : checkTreeNode 12 85 10 [1,5,0,4,9,3,8,0,7,0,2] [] [] t63234 = true := by
  decide +kernel
def t63233 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t63233_ok : checkTreeNode 12 85 10 [1,5,9,4,0,3,8,0,7,0,2] [] [] t63233 = true := by
  decide +kernel
def t63232 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t63232_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,8,0,7,0,2] [9] [] t63232 = true := by
  decide +kernel
def t63231 : CertTree := (.conflictDup 4 6 9 11)
theorem t63231_ok : checkTreeNode 12 85 10 [1,5,0,4,8,3,0,0,7,9,2] [] [] t63231 = true := by
  decide +kernel
def t63230 : CertTree := (.branch false t101183 [(2,t101184),(6,t101185),(9,t101186)])
theorem t63230_ok : checkTreeNode 12 85 10 [1,5,0,4,8,3,0,9,7,0,2] [] [] t63230 = true := by
  dsimp only [t63230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101183_ok,t101184_ok,t101185_ok,t101186_ok]
  decide +kernel
def t63229 : CertTree := (.conflictDup 3 5 5 7)
theorem t63229_ok : checkTreeNode 12 85 10 [1,5,0,4,8,3,9,0,7,0,2] [] [] t63229 = true := by
  decide +kernel
def t63228 : CertTree := (.conflictDup 0 3 3 6)
theorem t63228_ok : checkTreeNode 12 85 10 [1,5,9,4,8,3,0,0,7,0,2] [] [] t63228 = true := by
  decide +kernel
def t63227 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t63227_ok : checkTreeNode 12 85 10 [1,5,0,4,8,3,0,0,7,0,2] [9] [] t63227 = true := by
  decide +kernel
def t63226 : CertTree := (.advance 9 11 t101182)
theorem t63226_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,0,7,9,8,2] [] [] t63226 = true := by
  dsimp only [t63226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101182_ok]
  decide +kernel
def t63225 : CertTree := (.advance 9 11 t101181)
theorem t63225_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,9,7,0,8,2] [] [] t63225 = true := by
  dsimp only [t63225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101181_ok]
  decide +kernel
def t63224 : CertTree := (.advance 9 11 t101180)
theorem t63224_ok : checkTreeNode 12 85 10 [1,5,0,4,9,3,0,7,0,8,2] [] [] t63224 = true := by
  dsimp only [t63224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101180_ok]
  decide +kernel
def t63223 : CertTree := (.dual 10000 [(1429,p 0xb92941120e61a3148),(1428,p 0xa9294111ce61a2948)] [])
theorem t63223_ok : checkTreeNode 12 85 10 [1,5,9,4,0,3,0,7,0,8,2] [] [] t63223 = true := by
  decide +kernel
def t63222 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t63222_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,0,7,0,8,2] [9] [] t63222 = true := by
  decide +kernel
def t63221 : CertTree := (.branch false t101176 [(2,t101177),(4,t101178),(6,t101179)])
theorem t63221_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,0,7,8,9,2] [] [] t63221 = true := by
  dsimp only [t63221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101176_ok,t101177_ok,t101178_ok,t101179_ok]
  decide +kernel
def t63220 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t63220_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,9,7,8,0,2] [] [] t63220 = true := by
  decide +kernel
def t63219 : CertTree := (.branch false t101172 [(2,t101173),(6,t101174),(9,t101175)])
theorem t63219_ok : checkTreeNode 12 85 10 [1,5,0,4,9,3,0,7,8,0,2] [] [] t63219 = true := by
  dsimp only [t63219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101172_ok,t101173_ok,t101174_ok,t101175_ok]
  decide +kernel
def t63218 : CertTree := (.conflictDup 0 3 7 9)
theorem t63218_ok : checkTreeNode 12 85 10 [1,5,9,4,0,3,0,7,8,0,2] [] [] t63218 = true := by
  decide +kernel
def t63217 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t63217_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,0,7,8,0,2] [9] [] t63217 = true := by
  decide +kernel
def t63216 : CertTree := (.conflictDup 5 7 9 11)
theorem t63216_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,8,7,0,9,2] [] [] t63216 = true := by
  decide +kernel
def t63215 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t63215_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,8,7,9,0,2] [] [] t63215 = true := by
  decide +kernel
def t63214 : CertTree := (.dual 10001 [(667,p 0x2eb96940b49c4a4c34518828c2),(333,p 0x175cb4a04a4e34518828c2),(1000,p 0x2a4a52)] [])
theorem t63214_ok : checkTreeNode 12 85 10 [1,5,0,4,9,3,8,7,0,0,2] [] [] t63214 = true := by
  decide +kernel
def t63213 : CertTree := (.conflictDup 0 3 6 8)
theorem t63213_ok : checkTreeNode 12 85 10 [1,5,9,4,0,3,8,7,0,0,2] [] [] t63213 = true := by
  decide +kernel
def t63212 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t63212_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,8,7,0,0,2] [9] [] t63212 = true := by
  decide +kernel
def t63211 : CertTree := (.advance 5 7 t101171)
theorem t63211_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,7,0,8,9,2] [] [] t63211 = true := by
  dsimp only [t63211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101171_ok]
  decide +kernel
def t63210 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t63210_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,7,9,8,0,2] [] [] t63210 = true := by
  decide +kernel
def t63209 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x2e5a924c841c420c2c418820c2),(1731,p 0x5a94)] [])
theorem t63209_ok : checkTreeNode 12 85 10 [1,5,0,4,9,3,7,0,8,0,2] [] [] t63209 = true := by
  decide +kernel
def t63208 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t63208_ok : checkTreeNode 12 85 10 [1,5,9,4,0,3,7,0,8,0,2] [] [] t63208 = true := by
  decide +kernel
def t63207 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t63207_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,7,0,8,0,2] [9] [] t63207 = true := by
  decide +kernel
def t63206 : CertTree := (.advance 5 7 t101170)
theorem t63206_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,7,8,0,9,2] [] [] t63206 = true := by
  dsimp only [t63206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101170_ok]
  decide +kernel
def t63205 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t63205_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,7,8,9,0,2] [] [] t63205 = true := by
  decide +kernel
def t63204 : CertTree := (.dual 10001 [(667,p 0x2eb96940b49c4a4c34518828c2),(333,p 0x175cb4a04a4e34518828c2),(1000,p 0x2a4a52)] [])
theorem t63204_ok : checkTreeNode 12 85 10 [1,5,0,4,9,3,7,8,0,0,2] [] [] t63204 = true := by
  decide +kernel
def t63203 : CertTree := (.conflictDup 0 3 6 8)
theorem t63203_ok : checkTreeNode 12 85 10 [1,5,9,4,0,3,7,8,0,0,2] [] [] t63203 = true := by
  decide +kernel
def t63202 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t63202_ok : checkTreeNode 12 85 10 [1,5,0,4,0,3,7,8,0,0,2] [9] [] t63202 = true := by
  decide +kernel
def t33760 : CertTree := (.advance 9 11 t63250)
theorem t33760_ok : checkTreeNode 12 85 9 [1,5,0,4,0,3,0,0,8,7,2] [] [] t33760 = true := by
  dsimp only [t33760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63250_ok]
  decide +kernel
def t33759 : CertTree := (.advance 9 11 t63249)
theorem t33759_ok : checkTreeNode 12 85 9 [1,5,0,4,0,3,0,8,0,7,2] [] [] t33759 = true := by
  dsimp only [t33759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63249_ok]
  decide +kernel
def t33758 : CertTree := (.advance 9 11 t63248)
theorem t33758_ok : checkTreeNode 12 85 9 [1,5,0,4,0,3,8,0,0,7,2] [] [] t33758 = true := by
  dsimp only [t33758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63248_ok]
  decide +kernel
def t33757 : CertTree := (.advance 9 11 t63247)
theorem t33757_ok : checkTreeNode 12 85 9 [1,5,0,4,8,3,0,0,0,7,2] [] [] t33757 = true := by
  dsimp only [t33757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63247_ok]
  decide +kernel
def t33756 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t33756_ok : checkTreeNode 12 85 9 [1,5,8,4,0,3,0,0,0,7,2] [] [] t33756 = true := by
  decide +kernel
def t33755 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t33755_ok : checkTreeNode 12 85 9 [1,5,0,4,0,3,0,0,0,7,2] [8] [] t33755 = true := by
  decide +kernel
def t33754 : CertTree := (.branch false t63242 [(2,t63243),(4,t63244),(6,t63245),(7,t63246)])
theorem t33754_ok : checkTreeNode 12 85 9 [1,5,0,4,0,3,0,0,7,8,2] [] [] t33754 = true := by
  dsimp only [t33754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63242_ok,t63243_ok,t63244_ok,t63245_ok,t63246_ok]
  decide +kernel
def t33753 : CertTree := (.branch false t63237 [(2,t63238),(4,t63239),(6,t63240),(9,t63241)])
theorem t33753_ok : checkTreeNode 12 85 9 [1,5,0,4,0,3,0,8,7,0,2] [] [] t33753 = true := by
  dsimp only [t33753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63237_ok,t63238_ok,t63239_ok,t63240_ok,t63241_ok]
  decide +kernel
def t33752 : CertTree := (.branch false t63232 [(2,t63233),(4,t63234),(7,t63235),(9,t63236)])
theorem t33752_ok : checkTreeNode 12 85 9 [1,5,0,4,0,3,8,0,7,0,2] [] [] t33752 = true := by
  dsimp only [t33752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63232_ok,t63233_ok,t63234_ok,t63235_ok,t63236_ok]
  decide +kernel
def t33751 : CertTree := (.branch false t63227 [(2,t63228),(6,t63229),(7,t63230),(9,t63231)])
theorem t33751_ok : checkTreeNode 12 85 9 [1,5,0,4,8,3,0,0,7,0,2] [] [] t33751 = true := by
  dsimp only [t33751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63227_ok,t63228_ok,t63229_ok,t63230_ok,t63231_ok]
  decide +kernel
def t33750 : CertTree := (.dual 10000 [(476,p 0x172d492e992730f18a40c51852882942),(476,p 0x2e5a924d320e61e3148),(596,p 0x2e5a924d120e61a2948),(119,p 0x2e5a924cf1ce61a2948),(595,p 0xb96a4933c7398314a)] [])
theorem t33750_ok : checkTreeNode 12 85 9 [1,5,8,4,0,3,0,0,7,0,2] [] [] t33750 = true := by
  decide +kernel
def t33749 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t33749_ok : checkTreeNode 12 85 9 [1,5,0,4,0,3,0,0,7,0,2] [8] [] t33749 = true := by
  decide +kernel
def t33748 : CertTree := (.branch false t63222 [(2,t63223),(4,t63224),(6,t63225),(8,t63226)])
theorem t33748_ok : checkTreeNode 12 85 9 [1,5,0,4,0,3,0,7,0,8,2] [] [] t33748 = true := by
  dsimp only [t33748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63222_ok,t63223_ok,t63224_ok,t63225_ok,t63226_ok]
  decide +kernel
def t33747 : CertTree := (.branch false t63217 [(2,t63218),(4,t63219),(6,t63220),(9,t63221)])
theorem t33747_ok : checkTreeNode 12 85 9 [1,5,0,4,0,3,0,7,8,0,2] [] [] t33747 = true := by
  dsimp only [t33747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63217_ok,t63218_ok,t63219_ok,t63220_ok,t63221_ok]
  decide +kernel
def t33746 : CertTree := (.branch false t63212 [(2,t63213),(4,t63214),(8,t63215),(9,t63216)])
theorem t33746_ok : checkTreeNode 12 85 9 [1,5,0,4,0,3,8,7,0,0,2] [] [] t33746 = true := by
  dsimp only [t33746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63212_ok,t63213_ok,t63214_ok,t63215_ok,t63216_ok]
  decide +kernel
def t33745 : CertTree := (.dual 9998 [(714,p 0x175cb4a0a92730939441c834618830c2),(119,p 0x175cb4a0992730839441c834618830c2),(238,p 0x5c94a439ce),(1667,p 0x2e4a52),(238,p 0x5a94)] [])
theorem t33745_ok : checkTreeNode 12 85 9 [1,5,0,4,8,3,0,7,0,0,2] [] [] t33745 = true := by
  decide +kernel
def t33744 : CertTree := (.dual 10000 [(238,p 0x175cb4a0990730f18a40c51862883142),(952,p 0x2eb92941120e61a2948),(477,p 0x2ea92941120e61a2948),(952,p 0x2ea9294111ce61a2948),(238,p 0x5c94a4294a)] [])
theorem t33744_ok : checkTreeNode 12 85 9 [1,5,8,4,0,3,0,7,0,0,2] [] [] t33744 = true := by
  decide +kernel
def t33743 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t33743_ok : checkTreeNode 12 85 9 [1,5,0,4,0,3,0,7,0,0,2] [8] [] t33743 = true := by
  decide +kernel
def t33742 : CertTree := (.conflictDup 5 7 9 11)
theorem t33742_ok : checkTreeNode 12 85 9 [1,5,0,4,0,3,7,0,0,8,2] [] [] t33742 = true := by
  decide +kernel
def t33741 : CertTree := (.branch false t63207 [(2,t63208),(4,t63209),(7,t63210),(9,t63211)])
theorem t33741_ok : checkTreeNode 12 85 9 [1,5,0,4,0,3,7,0,8,0,2] [] [] t33741 = true := by
  dsimp only [t33741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63207_ok,t63208_ok,t63209_ok,t63210_ok,t63211_ok]
  decide +kernel
def t33740 : CertTree := (.branch false t63202 [(2,t63203),(4,t63204),(8,t63205),(9,t63206)])
theorem t33740_ok : checkTreeNode 12 85 9 [1,5,0,4,0,3,7,8,0,0,2] [] [] t33740 = true := by
  dsimp only [t33740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63202_ok,t63203_ok,t63204_ok,t63205_ok,t63206_ok]
  decide +kernel
def t33739 : CertTree := (.dual 10004 [(499,p 0x175d72907128309414420834618830c2),(277,p 0xbaeb908388418420a34618830c2),(692,p 0x1754842018c6),(1385,p 0xba64210)] [])
theorem t33739_ok : checkTreeNode 12 85 9 [1,5,0,4,8,3,7,0,0,0,2] [] [] t33739 = true := by
  decide +kernel
def t33738 : CertTree := (.dual 10001 [(1429,p 0x2eba64a0e21061e3148),(714,p 0x175d121071a2948),(714,p 0x5d344841c294a)] [])
theorem t33738_ok : checkTreeNode 12 85 9 [1,5,8,4,0,3,7,0,0,0,2] [] [] t33738 = true := by
  decide +kernel
def t33737 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t33737_ok : checkTreeNode 12 85 9 [1,5,0,4,0,3,7,0,0,0,2] [8] [] t33737 = true := by
  decide +kernel
def t16978 : CertTree := (.branch false t33755 [(2,t33756),(4,t33757),(6,t33758),(7,t33759),(8,t33760)])
theorem t16978_ok : checkTreeNode 12 85 8 [1,5,0,4,0,3,0,0,0,7,2] [] [] t16978 = true := by
  dsimp only [t16978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33755_ok,t33756_ok,t33757_ok,t33758_ok,t33759_ok,t33760_ok]
  decide +kernel
def t16977 : CertTree := (.branch false t33749 [(2,t33750),(4,t33751),(6,t33752),(7,t33753),(9,t33754)])
theorem t16977_ok : checkTreeNode 12 85 8 [1,5,0,4,0,3,0,0,7,0,2] [] [] t16977 = true := by
  dsimp only [t16977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33749_ok,t33750_ok,t33751_ok,t33752_ok,t33753_ok,t33754_ok]
  decide +kernel
def t16976 : CertTree := (.branch false t33743 [(2,t33744),(4,t33745),(6,t33746),(8,t33747),(9,t33748)])
theorem t16976_ok : checkTreeNode 12 85 8 [1,5,0,4,0,3,0,7,0,0,2] [] [] t16976 = true := by
  dsimp only [t16976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33743_ok,t33744_ok,t33745_ok,t33746_ok,t33747_ok,t33748_ok]
  decide +kernel
def t16975 : CertTree := (.branch false t33737 [(2,t33738),(4,t33739),(7,t33740),(8,t33741),(9,t33742)])
theorem t16975_ok : checkTreeNode 12 85 8 [1,5,0,4,0,3,7,0,0,0,2] [] [] t16975 = true := by
  dsimp only [t16975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33737_ok,t33738_ok,t33739_ok,t33740_ok,t33741_ok,t33742_ok]
  decide +kernel
def t16974 : CertTree := (.dual 10001 [(455,p 0x2ebae992730839441c834618830c2),(454,p 0x2ebae990730739439c834518828c2),(2273,p 0x2e9a239ce)] [])
theorem t16974_ok : checkTreeNode 12 85 8 [1,5,0,4,7,3,0,0,0,0,2] [] [] t16974 = true := by
  decide +kernel
def t16973 : CertTree := (.dual 10001 [(1667,p 0xbae9a241cc3462902946),(833,p 0x175d3448398314a)] [])
theorem t16973_ok : checkTreeNode 12 85 8 [1,5,7,4,0,3,0,0,0,0,2] [] [] t16973 = true := by
  decide +kernel
def t16972 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t16972_ok : checkTreeNode 12 85 8 [1,5,0,4,0,3,0,0,0,0,2] [7] [] t16972 = true := by
  decide +kernel
def t7870 : CertTree := (.branch false t16972 [(2,t16973),(4,t16974),(6,t16975),(7,t16976),(8,t16977),(9,t16978)])
theorem t7870_ok : checkTreeNode 12 85 7 [1,5,0,4,0,3,0,0,0,0,2] [] [] t7870 = true := by
  dsimp only [t7870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16972_ok,t16973_ok,t16974_ok,t16975_ok,t16976_ok,t16977_ok,t16978_ok]
  decide +kernel
def t3020 : CertTree := (.advance 0 2 t7870)
theorem t3020_ok : checkTreeNode 12 85 6 [1,5,0,4,0,3,0,0,0,0,2] [] [] t3020 = true := by
  dsimp only [t3020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7870_ok]
  decide +kernel
end Pure12L85
