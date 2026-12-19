import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210758 : CertTree := (.conflictDup 2 5 7 10)
theorem t210758_ok : checkTreeNode 12 85 17 [1,6,13,4,11,10,8,16,9,3,2] [] [] t210758 = true := by
  decide +kernel
def t210757 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t210757_ok : checkTreeNode 12 85 17 [1,6,13,4,11,10,8,0,9,3,2] [16] [] t210757 = true := by
  decide +kernel
def t210756 : CertTree := (.conflictDup 0 4 7 10)
theorem t210756_ok : checkTreeNode 12 85 17 [1,6,16,4,8,9,11,14,10,3,2] [] [] t210756 = true := by
  decide +kernel
def t210755 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210755_ok : checkTreeNode 12 85 17 [1,6,0,4,8,9,11,14,10,3,2] [16] [] t210755 = true := by
  decide +kernel
def t209823 : CertTree := (.branch false t210757 [(7,t210758)])
theorem t209823_ok : checkTreeNode 12 85 16 [1,6,13,4,11,10,8,0,9,3,2] [] [] t209823 = true := by
  dsimp only [t209823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210757_ok,t210758_ok]
  decide +kernel
def t209822 : CertTree := (.conflictDup 2 5 7 11)
theorem t209822_ok : checkTreeNode 12 85 16 [1,6,15,4,9,8,10,12,11,3,2] [] [] t209822 = true := by
  decide +kernel
def t209821 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209821_ok : checkTreeNode 12 85 16 [1,6,0,4,9,8,10,12,11,3,2] [15] [] t209821 = true := by
  decide +kernel
def t209820 : CertTree := (.branch false t210755 [(2,t210756)])
theorem t209820_ok : checkTreeNode 12 85 16 [1,6,0,4,8,9,11,14,10,3,2] [] [] t209820 = true := by
  dsimp only [t209820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210755_ok,t210756_ok]
  decide +kernel
def t206509 : CertTree := (.advance 3 5 t209823)
theorem t206509_ok : checkTreeNode 12 85 15 [1,6,13,4,11,10,8,0,9,3,2] [] [] t206509 = true := by
  dsimp only [t206509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209823_ok]
  decide +kernel
def t206508 : CertTree := (.conflictDup 2 5 7 11)
theorem t206508_ok : checkTreeNode 12 85 15 [1,6,14,4,9,11,8,10,12,3,2] [] [] t206508 = true := by
  decide +kernel
def t206507 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t206507_ok : checkTreeNode 12 85 15 [1,6,0,4,9,11,8,10,12,3,2] [14] [] t206507 = true := by
  decide +kernel
def t206506 : CertTree := (.conflictDup 3 6 7 11)
theorem t206506_ok : checkTreeNode 12 85 15 [1,6,12,4,14,8,9,11,10,3,2] [] [] t206506 = true := by
  decide +kernel
def t206505 : CertTree := (.dual 48 [(2,p 0x111ca40c51852882942),(1,p 0x3c62902946),(2,p 0x1e3148),(3,p 0x1a2948),(1,p 0x294a)] [])
theorem t206505_ok : checkTreeNode 12 85 15 [1,6,12,4,0,8,9,11,10,3,2] [14] [] t206505 = true := by
  decide +kernel
def t206504 : CertTree := (.branch false t209821 [(2,t209822)])
theorem t206504_ok : checkTreeNode 12 85 15 [1,6,0,4,9,8,10,12,11,3,2] [] [] t206504 = true := by
  dsimp only [t206504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209821_ok,t209822_ok]
  decide +kernel
def t206503 : CertTree := (.conflictDup 4 6 7 10)
theorem t206503_ok : checkTreeNode 12 85 15 [1,6,0,4,8,14,11,9,10,3,2] [] [] t206503 = true := by
  decide +kernel
def t206502 : CertTree := (.conflictDup 1 4 7 11)
theorem t206502_ok : checkTreeNode 12 85 15 [1,6,14,4,8,0,11,9,10,3,2] [] [] t206502 = true := by
  decide +kernel
def t206501 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206501_ok : checkTreeNode 12 85 15 [1,6,0,4,8,0,11,9,10,3,2] [14] [] t206501 = true := by
  decide +kernel
def t206500 : CertTree := (.conflictDup 3 6 7 11)
theorem t206500_ok : checkTreeNode 12 85 15 [1,6,0,4,8,14,9,11,10,3,2] [] [] t206500 = true := by
  decide +kernel
def t206499 : CertTree := (.conflictDup 2 5 7 11)
theorem t206499_ok : checkTreeNode 12 85 15 [1,6,14,4,8,0,9,11,10,3,2] [] [] t206499 = true := by
  decide +kernel
def t206498 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206498_ok : checkTreeNode 12 85 15 [1,6,0,4,8,0,9,11,10,3,2] [14] [] t206498 = true := by
  decide +kernel
def t206497 : CertTree := (.conflictDup 3 6 6 8)
theorem t206497_ok : checkTreeNode 12 85 15 [1,6,0,4,8,11,9,14,10,3,2] [] [] t206497 = true := by
  decide +kernel
def t206496 : CertTree := (.conflictDup 1 3 5 7)
theorem t206496_ok : checkTreeNode 12 85 15 [1,6,14,4,8,11,9,0,10,3,2] [] [] t206496 = true := by
  decide +kernel
def t206495 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206495_ok : checkTreeNode 12 85 15 [1,6,0,4,8,11,9,0,10,3,2] [14] [] t206495 = true := by
  decide +kernel
def t206494 : CertTree := (.advance 8 11 t209820)
theorem t206494_ok : checkTreeNode 12 85 15 [1,6,0,4,8,9,11,14,10,3,2] [] [] t206494 = true := by
  dsimp only [t206494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209820_ok]
  decide +kernel
def t206493 : CertTree := (.conflictDup 1 3 5 7)
theorem t206493_ok : checkTreeNode 12 85 15 [1,6,14,4,8,9,11,0,10,3,2] [] [] t206493 = true := by
  decide +kernel
def t206492 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206492_ok : checkTreeNode 12 85 15 [1,6,0,4,8,9,11,0,10,3,2] [14] [] t206492 = true := by
  decide +kernel
def t197123 : CertTree := (.conflictDup 4 6 7 11)
theorem t197123_ok : checkTreeNode 12 85 14 [1,6,0,4,11,13,8,10,9,3,2] [] [] t197123 = true := by
  decide +kernel
def t197122 : CertTree := (.conflictDup 0 4 7 11)
theorem t197122_ok : checkTreeNode 12 85 14 [1,6,13,4,11,0,8,10,9,3,2] [] [] t197122 = true := by
  decide +kernel
def t197121 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197121_ok : checkTreeNode 12 85 14 [1,6,0,4,11,0,8,10,9,3,2] [13] [] t197121 = true := by
  decide +kernel
def t197120 : CertTree := (.conflictDup 4 6 7 10)
theorem t197120_ok : checkTreeNode 12 85 14 [1,6,0,4,13,10,8,11,9,3,2] [] [] t197120 = true := by
  decide +kernel
def t197119 : CertTree := (.conflictDup 1 4 7 10)
theorem t197119_ok : checkTreeNode 12 85 14 [1,6,13,4,0,10,8,11,9,3,2] [] [] t197119 = true := by
  decide +kernel
def t197118 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t197118_ok : checkTreeNode 12 85 14 [1,6,0,4,0,10,8,11,9,3,2] [13] [] t197118 = true := by
  decide +kernel
def t197117 : CertTree := (.conflictDup 3 6 7 10)
theorem t197117_ok : checkTreeNode 12 85 14 [1,6,0,4,11,10,8,13,9,3,2] [] [] t197117 = true := by
  decide +kernel
def t197116 : CertTree := (.advance 8 11 t206509)
theorem t197116_ok : checkTreeNode 12 85 14 [1,6,13,4,11,10,8,0,9,3,2] [] [] t197116 = true := by
  dsimp only [t197116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206509_ok]
  decide +kernel
def t197115 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t197115_ok : checkTreeNode 12 85 14 [1,6,0,4,11,10,8,0,9,3,2] [13] [] t197115 = true := by
  decide +kernel
def t197114 : CertTree := (.branch false t206507 [(2,t206508)])
theorem t197114_ok : checkTreeNode 12 85 14 [1,6,0,4,9,11,8,10,12,3,2] [] [] t197114 = true := by
  dsimp only [t197114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206507_ok,t206508_ok]
  decide +kernel
def t197113 : CertTree := (.conflictDup 3 6 7 11)
theorem t197113_ok : checkTreeNode 12 85 14 [1,6,0,4,13,8,10,11,9,3,2] [] [] t197113 = true := by
  decide +kernel
def t197112 : CertTree := (.conflictDup 1 4 7 10)
theorem t197112_ok : checkTreeNode 12 85 14 [1,6,13,4,0,8,10,11,9,3,2] [] [] t197112 = true := by
  decide +kernel
def t197111 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t197111_ok : checkTreeNode 12 85 14 [1,6,0,4,0,8,10,11,9,3,2] [13] [] t197111 = true := by
  decide +kernel
def t197110 : CertTree := (.conflictDup 3 6 6 8)
theorem t197110_ok : checkTreeNode 12 85 14 [1,6,0,4,11,8,10,13,9,3,2] [] [] t197110 = true := by
  decide +kernel
def t197109 : CertTree := (.conflictDup 1 3 4 6)
theorem t197109_ok : checkTreeNode 12 85 14 [1,6,13,4,11,8,10,0,9,3,2] [] [] t197109 = true := by
  decide +kernel
def t197108 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t197108_ok : checkTreeNode 12 85 14 [1,6,0,4,11,8,10,0,9,3,2] [13] [] t197108 = true := by
  decide +kernel
def t197107 : CertTree := (.conflictDup 2 4 8 11)
theorem t197107_ok : checkTreeNode 12 85 14 [1,6,13,4,10,8,11,9,12,3,2] [] [] t197107 = true := by
  decide +kernel
def t197106 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t197106_ok : checkTreeNode 12 85 14 [1,6,0,4,10,8,11,9,12,3,2] [13] [] t197106 = true := by
  decide +kernel
def t197105 : CertTree := (.branch false t206505 [(4,t206506)])
theorem t197105_ok : checkTreeNode 12 85 14 [1,6,12,4,0,8,9,11,10,3,2] [] [] t197105 = true := by
  dsimp only [t197105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206505_ok,t206506_ok]
  decide +kernel
def t197104 : CertTree := (.advance 8 10 t206504)
theorem t197104_ok : checkTreeNode 12 85 14 [1,6,0,4,9,8,10,12,11,3,2] [] [] t197104 = true := by
  dsimp only [t197104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206504_ok]
  decide +kernel
def t197103 : CertTree := (.branch false t206501 [(2,t206502),(5,t206503)])
theorem t197103_ok : checkTreeNode 12 85 14 [1,6,0,4,8,0,11,9,10,3,2] [] [] t197103 = true := by
  dsimp only [t197103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206501_ok,t206502_ok,t206503_ok]
  decide +kernel
def t197102 : CertTree := (.conflictDup 3 6 7 11)
theorem t197102_ok : checkTreeNode 12 85 14 [1,6,0,4,8,13,10,9,11,3,2] [] [] t197102 = true := by
  decide +kernel
def t197101 : CertTree := (.conflictDup 2 5 7 11)
theorem t197101_ok : checkTreeNode 12 85 14 [1,6,13,4,8,0,10,9,11,3,2] [] [] t197101 = true := by
  decide +kernel
def t197100 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197100_ok : checkTreeNode 12 85 14 [1,6,0,4,8,0,10,9,11,3,2] [13] [] t197100 = true := by
  decide +kernel
def t197099 : CertTree := (.conflictDup 0 3 8 11)
theorem t197099_ok : checkTreeNode 12 85 14 [1,6,11,4,8,0,10,9,13,3,2] [] [] t197099 = true := by
  decide +kernel
def t197098 : CertTree := (.conflictDup 2 5 5 7)
theorem t197098_ok : checkTreeNode 12 85 14 [1,6,11,4,8,13,10,9,0,3,2] [] [] t197098 = true := by
  decide +kernel
def t197097 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t197097_ok : checkTreeNode 12 85 14 [1,6,11,4,8,0,10,9,0,3,2] [13] [] t197097 = true := by
  decide +kernel
def t197096 : CertTree := (.conflictDup 5 7 7 10)
theorem t197096_ok : checkTreeNode 12 85 14 [1,6,0,4,8,10,13,9,11,3,2] [] [] t197096 = true := by
  decide +kernel
def t197095 : CertTree := (.conflictDup 2 5 7 11)
theorem t197095_ok : checkTreeNode 12 85 14 [1,6,13,4,8,10,0,9,11,3,2] [] [] t197095 = true := by
  decide +kernel
def t197094 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t197094_ok : checkTreeNode 12 85 14 [1,6,0,4,8,10,0,9,11,3,2] [13] [] t197094 = true := by
  decide +kernel
def t197093 : CertTree := (.conflictDup 4 6 8 11)
theorem t197093_ok : checkTreeNode 12 85 14 [1,6,0,4,8,10,11,9,13,3,2] [] [] t197093 = true := by
  decide +kernel
def t197092 : CertTree := (.conflictDup 0 3 6 8)
theorem t197092_ok : checkTreeNode 12 85 14 [1,6,13,4,8,10,11,9,0,3,2] [] [] t197092 = true := by
  decide +kernel
def t197091 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197091_ok : checkTreeNode 12 85 14 [1,6,0,4,8,10,11,9,0,3,2] [13] [] t197091 = true := by
  decide +kernel
def t197090 : CertTree := (.branch false t206498 [(2,t206499),(5,t206500)])
theorem t197090_ok : checkTreeNode 12 85 14 [1,6,0,4,8,0,9,11,10,3,2] [] [] t197090 = true := by
  dsimp only [t197090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206498_ok,t206499_ok,t206500_ok]
  decide +kernel
def t197089 : CertTree := (.branch false t206495 [(2,t206496),(7,t206497)])
theorem t197089_ok : checkTreeNode 12 85 14 [1,6,0,4,8,11,9,0,10,3,2] [] [] t197089 = true := by
  dsimp only [t197089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206495_ok,t206496_ok,t206497_ok]
  decide +kernel
def t197088 : CertTree := (.conflictDup 4 6 7 9)
theorem t197088_ok : checkTreeNode 12 85 14 [1,6,0,4,8,13,9,10,11,3,2] [] [] t197088 = true := by
  decide +kernel
def t197087 : CertTree := (.conflictDup 0 4 7 10)
theorem t197087_ok : checkTreeNode 12 85 14 [1,6,13,4,8,0,9,10,11,3,2] [] [] t197087 = true := by
  decide +kernel
def t197086 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197086_ok : checkTreeNode 12 85 14 [1,6,0,4,8,0,9,10,11,3,2] [13] [] t197086 = true := by
  decide +kernel
def t197085 : CertTree := (.conflictDup 0 3 8 11)
theorem t197085_ok : checkTreeNode 12 85 14 [1,6,11,4,8,0,9,10,13,3,2] [] [] t197085 = true := by
  decide +kernel
def t197084 : CertTree := (.conflictDup 0 4 5 7)
theorem t197084_ok : checkTreeNode 12 85 14 [1,6,11,4,8,13,9,10,0,3,2] [] [] t197084 = true := by
  decide +kernel
def t197083 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t197083_ok : checkTreeNode 12 85 14 [1,6,11,4,8,0,9,10,0,3,2] [13] [] t197083 = true := by
  decide +kernel
def t197082 : CertTree := (.conflictDup 4 7 7 10)
theorem t197082_ok : checkTreeNode 12 85 14 [1,6,0,4,8,10,9,13,11,3,2] [] [] t197082 = true := by
  decide +kernel
def t197081 : CertTree := (.conflictDup 1 3 5 7)
theorem t197081_ok : checkTreeNode 12 85 14 [1,6,13,4,8,10,9,0,11,3,2] [] [] t197081 = true := by
  decide +kernel
def t197080 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t197080_ok : checkTreeNode 12 85 14 [1,6,0,4,8,10,9,0,11,3,2] [13] [] t197080 = true := by
  decide +kernel
def t197079 : CertTree := (.conflictDup 4 6 8 11)
theorem t197079_ok : checkTreeNode 12 85 14 [1,6,0,4,8,10,9,11,13,3,2] [] [] t197079 = true := by
  decide +kernel
def t197078 : CertTree := (.conflictDup 0 3 6 8)
theorem t197078_ok : checkTreeNode 12 85 14 [1,6,13,4,8,10,9,11,0,3,2] [] [] t197078 = true := by
  decide +kernel
def t197077 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197077_ok : checkTreeNode 12 85 14 [1,6,0,4,8,10,9,11,0,3,2] [13] [] t197077 = true := by
  decide +kernel
def t197076 : CertTree := (.branch false t206492 [(2,t206493),(7,t206494)])
theorem t197076_ok : checkTreeNode 12 85 14 [1,6,0,4,8,9,11,0,10,3,2] [] [] t197076 = true := by
  dsimp only [t197076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206492_ok,t206493_ok,t206494_ok]
  decide +kernel
def t197075 : CertTree := (.conflictDup 4 7 7 10)
theorem t197075_ok : checkTreeNode 12 85 14 [1,6,0,4,8,9,10,13,11,3,2] [] [] t197075 = true := by
  decide +kernel
def t197074 : CertTree := (.conflictDup 1 3 5 7)
theorem t197074_ok : checkTreeNode 12 85 14 [1,6,13,4,8,9,10,0,11,3,2] [] [] t197074 = true := by
  decide +kernel
def t197073 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t197073_ok : checkTreeNode 12 85 14 [1,6,0,4,8,9,10,0,11,3,2] [13] [] t197073 = true := by
  decide +kernel
def t177176 : CertTree := (.branch false t197121 [(2,t197122),(5,t197123)])
theorem t177176_ok : checkTreeNode 12 85 13 [1,6,0,4,11,0,8,10,9,3,2] [] [] t177176 = true := by
  dsimp only [t177176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197121_ok,t197122_ok,t197123_ok]
  decide +kernel
def t177175 : CertTree := (.branch false t197118 [(2,t197119),(4,t197120)])
theorem t177175_ok : checkTreeNode 12 85 13 [1,6,0,4,0,10,8,11,9,3,2] [] [] t177175 = true := by
  dsimp only [t177175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197118_ok,t197119_ok,t197120_ok]
  decide +kernel
def t177174 : CertTree := (.branch false t197115 [(2,t197116),(7,t197117)])
theorem t177174_ok : checkTreeNode 12 85 13 [1,6,0,4,11,10,8,0,9,3,2] [] [] t177174 = true := by
  dsimp only [t177174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197115_ok,t197116_ok,t197117_ok]
  decide +kernel
def t177173 : CertTree := (.conflictDup 3 5 8 11)
theorem t177173_ok : checkTreeNode 12 85 13 [1,6,0,4,12,10,8,9,11,3,2] [] [] t177173 = true := by
  decide +kernel
def t177172 : CertTree := (.conflictDup 2 4 8 11)
theorem t177172_ok : checkTreeNode 12 85 13 [1,6,12,4,0,10,8,9,11,3,2] [] [] t177172 = true := by
  decide +kernel
def t177171 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t177171_ok : checkTreeNode 12 85 13 [1,6,0,4,0,10,8,9,11,3,2] [12] [] t177171 = true := by
  decide +kernel
def t177170 : CertTree := (.conflictDup 6 8 8 11)
theorem t177170_ok : checkTreeNode 12 85 13 [1,6,0,4,11,10,8,9,12,3,2] [] [] t177170 = true := by
  decide +kernel
def t177169 : CertTree := (.conflictDup 2 5 5 8)
theorem t177169_ok : checkTreeNode 12 85 13 [1,6,12,4,11,10,8,9,0,3,2] [] [] t177169 = true := by
  decide +kernel
def t177168 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177168_ok : checkTreeNode 12 85 13 [1,6,0,4,11,10,8,9,0,3,2] [12] [] t177168 = true := by
  decide +kernel
def t177167 : CertTree := (.conflictDup 6 8 8 11)
theorem t177167_ok : checkTreeNode 12 85 13 [1,6,0,4,10,11,8,9,12,3,2] [] [] t177167 = true := by
  decide +kernel
def t177166 : CertTree := (.conflictDup 0 3 5 7)
theorem t177166_ok : checkTreeNode 12 85 13 [1,6,12,4,10,11,8,9,0,3,2] [] [] t177166 = true := by
  decide +kernel
def t177165 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177165_ok : checkTreeNode 12 85 13 [1,6,0,4,10,11,8,9,0,3,2] [12] [] t177165 = true := by
  decide +kernel
def t177164 : CertTree := (.conflictDup 4 6 7 9)
theorem t177164_ok : checkTreeNode 12 85 13 [1,6,0,4,12,9,8,11,10,3,2] [] [] t177164 = true := by
  decide +kernel
def t177163 : CertTree := (.conflictDup 0 3 6 8)
theorem t177163_ok : checkTreeNode 12 85 13 [1,6,12,4,0,9,8,11,10,3,2] [] [] t177163 = true := by
  decide +kernel
def t177162 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t177162_ok : checkTreeNode 12 85 13 [1,6,0,4,0,9,8,11,10,3,2] [12] [] t177162 = true := by
  decide +kernel
def t177161 : CertTree := (.conflictDup 3 5 8 11)
theorem t177161_ok : checkTreeNode 12 85 13 [1,6,0,4,12,9,8,10,11,3,2] [] [] t177161 = true := by
  decide +kernel
def t177160 : CertTree := (.conflictDup 2 4 8 11)
theorem t177160_ok : checkTreeNode 12 85 13 [1,6,12,4,0,9,8,10,11,3,2] [] [] t177160 = true := by
  decide +kernel
def t177159 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t177159_ok : checkTreeNode 12 85 13 [1,6,0,4,0,9,8,10,11,3,2] [12] [] t177159 = true := by
  decide +kernel
def t177158 : CertTree := (.conflictDup 5 7 8 11)
theorem t177158_ok : checkTreeNode 12 85 13 [1,6,0,4,11,9,8,10,12,3,2] [] [] t177158 = true := by
  decide +kernel
def t177157 : CertTree := (.conflictDup 1 3 6 8)
theorem t177157_ok : checkTreeNode 12 85 13 [1,6,12,4,11,9,8,10,0,3,2] [] [] t177157 = true := by
  decide +kernel
def t177156 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177156_ok : checkTreeNode 12 85 13 [1,6,0,4,11,9,8,10,0,3,2] [12] [] t177156 = true := by
  decide +kernel
def t177155 : CertTree := (.conflictDup 4 6 7 9)
theorem t177155_ok : checkTreeNode 12 85 13 [1,6,0,4,9,12,8,10,11,3,2] [] [] t177155 = true := by
  decide +kernel
def t177154 : CertTree := (.conflictDup 2 4 8 11)
theorem t177154_ok : checkTreeNode 12 85 13 [1,6,12,4,9,0,8,10,11,3,2] [] [] t177154 = true := by
  decide +kernel
def t177153 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t177153_ok : checkTreeNode 12 85 13 [1,6,0,4,9,0,8,10,11,3,2] [12] [] t177153 = true := by
  decide +kernel
def t177152 : CertTree := (.advance 3 5 t197114)
theorem t177152_ok : checkTreeNode 12 85 13 [1,6,0,4,9,11,8,10,12,3,2] [] [] t177152 = true := by
  dsimp only [t177152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197114_ok]
  decide +kernel
def t177151 : CertTree := (.conflictDup 1 3 6 8)
theorem t177151_ok : checkTreeNode 12 85 13 [1,6,12,4,9,11,8,10,0,3,2] [] [] t177151 = true := by
  decide +kernel
def t177150 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177150_ok : checkTreeNode 12 85 13 [1,6,0,4,9,11,8,10,0,3,2] [12] [] t177150 = true := by
  decide +kernel
def t177149 : CertTree := (.conflictDup 3 6 7 9)
theorem t177149_ok : checkTreeNode 12 85 13 [1,6,0,4,9,10,8,12,11,3,2] [] [] t177149 = true := by
  decide +kernel
def t177148 : CertTree := (.conflictDup 2 4 8 11)
theorem t177148_ok : checkTreeNode 12 85 13 [1,6,12,4,9,10,8,0,11,3,2] [] [] t177148 = true := by
  decide +kernel
def t177147 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t177147_ok : checkTreeNode 12 85 13 [1,6,0,4,9,10,8,0,11,3,2] [12] [] t177147 = true := by
  decide +kernel
def t177146 : CertTree := (.branch false t197111 [(2,t197112),(4,t197113)])
theorem t177146_ok : checkTreeNode 12 85 13 [1,6,0,4,0,8,10,11,9,3,2] [] [] t177146 = true := by
  dsimp only [t177146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197111_ok,t197112_ok,t197113_ok]
  decide +kernel
def t177145 : CertTree := (.branch false t197108 [(2,t197109),(7,t197110)])
theorem t177145_ok : checkTreeNode 12 85 13 [1,6,0,4,11,8,10,0,9,3,2] [] [] t177145 = true := by
  dsimp only [t177145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197108_ok,t197109_ok,t197110_ok]
  decide +kernel
def t177144 : CertTree := (.conflictDup 3 5 8 11)
theorem t177144_ok : checkTreeNode 12 85 13 [1,6,0,4,12,8,10,9,11,3,2] [] [] t177144 = true := by
  decide +kernel
def t177143 : CertTree := (.conflictDup 2 4 8 11)
theorem t177143_ok : checkTreeNode 12 85 13 [1,6,12,4,0,8,10,9,11,3,2] [] [] t177143 = true := by
  decide +kernel
def t177142 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t177142_ok : checkTreeNode 12 85 13 [1,6,0,4,0,8,10,9,11,3,2] [12] [] t177142 = true := by
  decide +kernel
def t177141 : CertTree := (.branch false t197106 [(2,t197107)])
theorem t177141_ok : checkTreeNode 12 85 13 [1,6,0,4,10,8,11,9,12,3,2] [] [] t177141 = true := by
  dsimp only [t177141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197106_ok,t197107_ok]
  decide +kernel
def t177140 : CertTree := (.conflictDup 0 3 5 7)
theorem t177140_ok : checkTreeNode 12 85 13 [1,6,12,4,10,8,11,9,0,3,2] [] [] t177140 = true := by
  decide +kernel
def t177139 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177139_ok : checkTreeNode 12 85 13 [1,6,0,4,10,8,11,9,0,3,2] [12] [] t177139 = true := by
  decide +kernel
def t177138 : CertTree := (.conflictDup 0 3 8 11)
theorem t177138_ok : checkTreeNode 12 85 13 [1,6,10,4,11,8,0,9,12,3,2] [] [] t177138 = true := by
  decide +kernel
def t177137 : CertTree := (.conflictDup 0 4 6 8)
theorem t177137_ok : checkTreeNode 12 85 13 [1,6,10,4,11,8,12,9,0,3,2] [] [] t177137 = true := by
  decide +kernel
def t177136 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t177136_ok : checkTreeNode 12 85 13 [1,6,10,4,11,8,0,9,0,3,2] [12] [] t177136 = true := by
  decide +kernel
def t177135 : CertTree := (.conflictDup 3 6 7 10)
theorem t177135_ok : checkTreeNode 12 85 13 [1,6,0,4,12,8,9,11,10,3,2] [] [] t177135 = true := by
  decide +kernel
def t177134 : CertTree := (.advance 8 10 t197105)
theorem t177134_ok : checkTreeNode 12 85 13 [1,6,12,4,0,8,9,11,10,3,2] [] [] t177134 = true := by
  dsimp only [t177134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197105_ok]
  decide +kernel
def t177133 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t177133_ok : checkTreeNode 12 85 13 [1,6,0,4,0,8,9,11,10,3,2] [12] [] t177133 = true := by
  decide +kernel
def t177132 : CertTree := (.conflictDup 3 5 8 11)
theorem t177132_ok : checkTreeNode 12 85 13 [1,6,0,4,12,8,9,10,11,3,2] [] [] t177132 = true := by
  decide +kernel
def t177131 : CertTree := (.conflictDup 2 4 8 11)
theorem t177131_ok : checkTreeNode 12 85 13 [1,6,12,4,0,8,9,10,11,3,2] [] [] t177131 = true := by
  decide +kernel
def t177130 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t177130_ok : checkTreeNode 12 85 13 [1,6,0,4,0,8,9,10,11,3,2] [12] [] t177130 = true := by
  decide +kernel
def t177129 : CertTree := (.conflictDup 5 7 8 11)
theorem t177129_ok : checkTreeNode 12 85 13 [1,6,0,4,10,8,9,11,12,3,2] [] [] t177129 = true := by
  decide +kernel
def t177128 : CertTree := (.conflictDup 1 3 4 6)
theorem t177128_ok : checkTreeNode 12 85 13 [1,6,12,4,10,8,9,11,0,3,2] [] [] t177128 = true := by
  decide +kernel
def t177127 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177127_ok : checkTreeNode 12 85 13 [1,6,0,4,10,8,9,11,0,3,2] [12] [] t177127 = true := by
  decide +kernel
def t177126 : CertTree := (.advance 3 5 t197104)
theorem t177126_ok : checkTreeNode 12 85 13 [1,6,0,4,9,8,10,12,11,3,2] [] [] t177126 = true := by
  dsimp only [t177126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197104_ok]
  decide +kernel
def t177125 : CertTree := (.conflictDup 2 4 8 11)
theorem t177125_ok : checkTreeNode 12 85 13 [1,6,12,4,9,8,10,0,11,3,2] [] [] t177125 = true := by
  decide +kernel
def t177124 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t177124_ok : checkTreeNode 12 85 13 [1,6,0,4,9,8,10,0,11,3,2] [12] [] t177124 = true := by
  decide +kernel
def t177123 : CertTree := (.advance 8 10 t197103)
theorem t177123_ok : checkTreeNode 12 85 13 [1,6,0,4,8,0,11,9,10,3,2] [] [] t177123 = true := by
  dsimp only [t177123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197103_ok]
  decide +kernel
def t177122 : CertTree := (.branch false t197100 [(2,t197101),(5,t197102)])
theorem t177122_ok : checkTreeNode 12 85 13 [1,6,0,4,8,0,10,9,11,3,2] [] [] t177122 = true := by
  dsimp only [t177122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197100_ok,t197101_ok,t197102_ok]
  decide +kernel
def t177121 : CertTree := (.branch false t197097 [(5,t197098),(8,t197099)])
theorem t177121_ok : checkTreeNode 12 85 13 [1,6,11,4,8,0,10,9,0,3,2] [] [] t177121 = true := by
  dsimp only [t177121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197097_ok,t197098_ok,t197099_ok]
  decide +kernel
def t177120 : CertTree := (.branch false t197094 [(2,t197095),(6,t197096)])
theorem t177120_ok : checkTreeNode 12 85 13 [1,6,0,4,8,10,0,9,11,3,2] [] [] t177120 = true := by
  dsimp only [t177120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197094_ok,t197095_ok,t197096_ok]
  decide +kernel
def t177119 : CertTree := (.branch false t197091 [(2,t197092),(8,t197093)])
theorem t177119_ok : checkTreeNode 12 85 13 [1,6,0,4,8,10,11,9,0,3,2] [] [] t177119 = true := by
  dsimp only [t177119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197091_ok,t197092_ok,t197093_ok]
  decide +kernel
def t177118 : CertTree := (.advance 8 10 t197090)
theorem t177118_ok : checkTreeNode 12 85 13 [1,6,0,4,8,0,9,11,10,3,2] [] [] t177118 = true := by
  dsimp only [t177118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197090_ok]
  decide +kernel
def t177117 : CertTree := (.advance 8 10 t197089)
theorem t177117_ok : checkTreeNode 12 85 13 [1,6,0,4,8,11,9,0,10,3,2] [] [] t177117 = true := by
  dsimp only [t177117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197089_ok]
  decide +kernel
def t177116 : CertTree := (.branch false t197086 [(2,t197087),(5,t197088)])
theorem t177116_ok : checkTreeNode 12 85 13 [1,6,0,4,8,0,9,10,11,3,2] [] [] t177116 = true := by
  dsimp only [t177116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197086_ok,t197087_ok,t197088_ok]
  decide +kernel
def t177115 : CertTree := (.branch false t197083 [(5,t197084),(8,t197085)])
theorem t177115_ok : checkTreeNode 12 85 13 [1,6,11,4,8,0,9,10,0,3,2] [] [] t177115 = true := by
  dsimp only [t177115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197083_ok,t197084_ok,t197085_ok]
  decide +kernel
def t177114 : CertTree := (.branch false t197080 [(2,t197081),(7,t197082)])
theorem t177114_ok : checkTreeNode 12 85 13 [1,6,0,4,8,10,9,0,11,3,2] [] [] t177114 = true := by
  dsimp only [t177114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197080_ok,t197081_ok,t197082_ok]
  decide +kernel
def t177113 : CertTree := (.branch false t197077 [(2,t197078),(8,t197079)])
theorem t177113_ok : checkTreeNode 12 85 13 [1,6,0,4,8,10,9,11,0,3,2] [] [] t177113 = true := by
  dsimp only [t177113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197077_ok,t197078_ok,t197079_ok]
  decide +kernel
def t177112 : CertTree := (.advance 8 10 t197076)
theorem t177112_ok : checkTreeNode 12 85 13 [1,6,0,4,8,9,11,0,10,3,2] [] [] t177112 = true := by
  dsimp only [t177112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197076_ok]
  decide +kernel
def t177111 : CertTree := (.branch false t197073 [(2,t197074),(7,t197075)])
theorem t177111_ok : checkTreeNode 12 85 13 [1,6,0,4,8,9,10,0,11,3,2] [] [] t177111 = true := by
  dsimp only [t177111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197073_ok,t197074_ok,t197075_ok]
  decide +kernel
def t144161 : CertTree := (.conflictDup 5 7 7 9)
theorem t144161_ok : checkTreeNode 12 85 12 [1,6,0,4,0,11,8,10,9,3,2] [] [] t144161 = true := by
  decide +kernel
def t144160 : CertTree := (.advance 8 10 t177176)
theorem t144160_ok : checkTreeNode 12 85 12 [1,6,0,4,11,0,8,10,9,3,2] [] [] t144160 = true := by
  dsimp only [t144160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177176_ok]
  decide +kernel
def t144159 : CertTree := (.conflictDup 0 4 7 10)
theorem t144159_ok : checkTreeNode 12 85 12 [1,6,11,4,0,0,8,10,9,3,2] [] [] t144159 = true := by
  decide +kernel
def t144158 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t144158_ok : checkTreeNode 12 85 12 [1,6,0,4,0,0,8,10,9,3,2] [11] [] t144158 = true := by
  decide +kernel
def t144157 : CertTree := (.advance 8 10 t177175)
theorem t144157_ok : checkTreeNode 12 85 12 [1,6,0,4,0,10,8,11,9,3,2] [] [] t144157 = true := by
  dsimp only [t144157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177175_ok]
  decide +kernel
def t144156 : CertTree := (.advance 8 10 t177174)
theorem t144156_ok : checkTreeNode 12 85 12 [1,6,0,4,11,10,8,0,9,3,2] [] [] t144156 = true := by
  dsimp only [t144156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177174_ok]
  decide +kernel
def t144155 : CertTree := (.conflictDup 0 3 5 7)
theorem t144155_ok : checkTreeNode 12 85 12 [1,6,11,4,0,10,8,0,9,3,2] [] [] t144155 = true := by
  decide +kernel
def t144154 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t144154_ok : checkTreeNode 12 85 12 [1,6,0,4,0,10,8,0,9,3,2] [11] [] t144154 = true := by
  decide +kernel
def t144153 : CertTree := (.conflictDup 5 7 7 9)
theorem t144153_ok : checkTreeNode 12 85 12 [1,6,0,4,0,11,8,9,10,3,2] [] [] t144153 = true := by
  decide +kernel
def t144152 : CertTree := (.conflictDup 3 5 8 11)
theorem t144152_ok : checkTreeNode 12 85 12 [1,6,0,4,11,0,8,9,10,3,2] [] [] t144152 = true := by
  decide +kernel
def t144151 : CertTree := (.conflictDup 2 4 8 11)
theorem t144151_ok : checkTreeNode 12 85 12 [1,6,11,4,0,0,8,9,10,3,2] [] [] t144151 = true := by
  decide +kernel
def t144150 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t144150_ok : checkTreeNode 12 85 12 [1,6,0,4,0,0,8,9,10,3,2] [11] [] t144150 = true := by
  decide +kernel
def t144149 : CertTree := (.branch false t177171 [(2,t177172),(4,t177173)])
theorem t144149_ok : checkTreeNode 12 85 12 [1,6,0,4,0,10,8,9,11,3,2] [] [] t144149 = true := by
  dsimp only [t144149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177171_ok,t177172_ok,t177173_ok]
  decide +kernel
def t144148 : CertTree := (.branch false t177168 [(2,t177169),(8,t177170)])
theorem t144148_ok : checkTreeNode 12 85 12 [1,6,0,4,11,10,8,9,0,3,2] [] [] t144148 = true := by
  dsimp only [t144148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177168_ok,t177169_ok,t177170_ok]
  decide +kernel
def t144147 : CertTree := (.conflictDup 1 3 6 8)
theorem t144147_ok : checkTreeNode 12 85 12 [1,6,11,4,0,10,8,9,0,3,2] [] [] t144147 = true := by
  decide +kernel
def t144146 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144146_ok : checkTreeNode 12 85 12 [1,6,0,4,0,10,8,9,0,3,2] [11] [] t144146 = true := by
  decide +kernel
def t144145 : CertTree := (.conflictDup 3 5 8 10)
theorem t144145_ok : checkTreeNode 12 85 12 [1,6,0,4,10,0,8,9,11,3,2] [] [] t144145 = true := by
  decide +kernel
def t144144 : CertTree := (.branch false t177165 [(2,t177166),(8,t177167)])
theorem t144144_ok : checkTreeNode 12 85 12 [1,6,0,4,10,11,8,9,0,3,2] [] [] t144144 = true := by
  dsimp only [t144144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177165_ok,t177166_ok,t177167_ok]
  decide +kernel
def t144143 : CertTree := (.conflictDup 1 3 6 8)
theorem t144143_ok : checkTreeNode 12 85 12 [1,6,11,4,10,0,8,9,0,3,2] [] [] t144143 = true := by
  decide +kernel
def t144142 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144142_ok : checkTreeNode 12 85 12 [1,6,0,4,10,0,8,9,0,3,2] [11] [] t144142 = true := by
  decide +kernel
def t144141 : CertTree := (.branch false t177162 [(2,t177163),(4,t177164)])
theorem t144141_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,8,11,10,3,2] [] [] t144141 = true := by
  dsimp only [t144141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177162_ok,t177163_ok,t177164_ok]
  decide +kernel
def t144140 : CertTree := (.conflictDup 3 5 8 11)
theorem t144140_ok : checkTreeNode 12 85 12 [1,6,0,4,11,9,8,0,10,3,2] [] [] t144140 = true := by
  decide +kernel
def t144139 : CertTree := (.conflictDup 2 4 8 11)
theorem t144139_ok : checkTreeNode 12 85 12 [1,6,11,4,0,9,8,0,10,3,2] [] [] t144139 = true := by
  decide +kernel
def t144138 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t144138_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,8,0,10,3,2] [11] [] t144138 = true := by
  decide +kernel
def t144137 : CertTree := (.branch false t177159 [(2,t177160),(4,t177161)])
theorem t144137_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,8,10,11,3,2] [] [] t144137 = true := by
  dsimp only [t144137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177159_ok,t177160_ok,t177161_ok]
  decide +kernel
def t144136 : CertTree := (.branch false t177156 [(2,t177157),(8,t177158)])
theorem t144136_ok : checkTreeNode 12 85 12 [1,6,0,4,11,9,8,10,0,3,2] [] [] t144136 = true := by
  dsimp only [t144136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177156_ok,t177157_ok,t177158_ok]
  decide +kernel
def t144135 : CertTree := (.conflictDup 0 3 6 8)
theorem t144135_ok : checkTreeNode 12 85 12 [1,6,11,4,0,9,8,10,0,3,2] [] [] t144135 = true := by
  decide +kernel
def t144134 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144134_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,8,10,0,3,2] [11] [] t144134 = true := by
  decide +kernel
def t144133 : CertTree := (.conflictDup 3 5 8 10)
theorem t144133_ok : checkTreeNode 12 85 12 [1,6,0,4,10,9,8,0,11,3,2] [] [] t144133 = true := by
  decide +kernel
def t144132 : CertTree := (.conflictDup 4 6 6 8)
theorem t144132_ok : checkTreeNode 12 85 12 [1,6,0,4,10,9,8,11,0,3,2] [] [] t144132 = true := by
  decide +kernel
def t144131 : CertTree := (.conflictDup 1 3 5 7)
theorem t144131_ok : checkTreeNode 12 85 12 [1,6,11,4,10,9,8,0,0,3,2] [] [] t144131 = true := by
  decide +kernel
def t144130 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144130_ok : checkTreeNode 12 85 12 [1,6,0,4,10,9,8,0,0,3,2] [11] [] t144130 = true := by
  decide +kernel
def t144129 : CertTree := (.branch false t177153 [(2,t177154),(5,t177155)])
theorem t144129_ok : checkTreeNode 12 85 12 [1,6,0,4,9,0,8,10,11,3,2] [] [] t144129 = true := by
  dsimp only [t144129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177153_ok,t177154_ok,t177155_ok]
  decide +kernel
def t144128 : CertTree := (.branch false t177150 [(2,t177151),(8,t177152)])
theorem t144128_ok : checkTreeNode 12 85 12 [1,6,0,4,9,11,8,10,0,3,2] [] [] t144128 = true := by
  dsimp only [t144128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177150_ok,t177151_ok,t177152_ok]
  decide +kernel
def t144127 : CertTree := (.conflictDup 0 3 6 8)
theorem t144127_ok : checkTreeNode 12 85 12 [1,6,11,4,9,0,8,10,0,3,2] [] [] t144127 = true := by
  decide +kernel
def t144126 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144126_ok : checkTreeNode 12 85 12 [1,6,0,4,9,0,8,10,0,3,2] [11] [] t144126 = true := by
  decide +kernel
def t144125 : CertTree := (.branch false t177147 [(2,t177148),(7,t177149)])
theorem t144125_ok : checkTreeNode 12 85 12 [1,6,0,4,9,10,8,0,11,3,2] [] [] t144125 = true := by
  dsimp only [t144125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177147_ok,t177148_ok,t177149_ok]
  decide +kernel
def t144124 : CertTree := (.conflictDup 4 6 6 8)
theorem t144124_ok : checkTreeNode 12 85 12 [1,6,0,4,9,10,8,11,0,3,2] [] [] t144124 = true := by
  decide +kernel
def t144123 : CertTree := (.conflictDup 0 3 5 7)
theorem t144123_ok : checkTreeNode 12 85 12 [1,6,11,4,9,10,8,0,0,3,2] [] [] t144123 = true := by
  decide +kernel
def t144122 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144122_ok : checkTreeNode 12 85 12 [1,6,0,4,9,10,8,0,0,3,2] [11] [] t144122 = true := by
  decide +kernel
def t144121 : CertTree := (.conflictDup 5 7 7 9)
theorem t144121_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,11,10,9,3,2] [] [] t144121 = true := by
  decide +kernel
def t144120 : CertTree := (.conflictDup 4 6 7 9)
theorem t144120_ok : checkTreeNode 12 85 12 [1,6,0,4,11,8,0,10,9,3,2] [] [] t144120 = true := by
  decide +kernel
def t144119 : CertTree := (.conflictDup 0 4 7 10)
theorem t144119_ok : checkTreeNode 12 85 12 [1,6,11,4,0,8,0,10,9,3,2] [] [] t144119 = true := by
  decide +kernel
def t144118 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t144118_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,0,10,9,3,2] [11] [] t144118 = true := by
  decide +kernel
def t144117 : CertTree := (.advance 8 10 t177146)
theorem t144117_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,10,11,9,3,2] [] [] t144117 = true := by
  dsimp only [t144117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177146_ok]
  decide +kernel
def t144116 : CertTree := (.advance 8 10 t177145)
theorem t144116_ok : checkTreeNode 12 85 12 [1,6,0,4,11,8,10,0,9,3,2] [] [] t144116 = true := by
  dsimp only [t144116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177145_ok]
  decide +kernel
def t144115 : CertTree := (.conflictDup 0 3 5 7)
theorem t144115_ok : checkTreeNode 12 85 12 [1,6,11,4,0,8,10,0,9,3,2] [] [] t144115 = true := by
  decide +kernel
def t144114 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t144114_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,10,0,9,3,2] [11] [] t144114 = true := by
  decide +kernel
def t144113 : CertTree := (.conflictDup 5 7 7 9)
theorem t144113_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,11,9,10,3,2] [] [] t144113 = true := by
  decide +kernel
def t144112 : CertTree := (.conflictDup 3 5 8 11)
theorem t144112_ok : checkTreeNode 12 85 12 [1,6,0,4,11,8,0,9,10,3,2] [] [] t144112 = true := by
  decide +kernel
def t144111 : CertTree := (.conflictDup 2 4 8 11)
theorem t144111_ok : checkTreeNode 12 85 12 [1,6,11,4,0,8,0,9,10,3,2] [] [] t144111 = true := by
  decide +kernel
def t144110 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t144110_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,0,9,10,3,2] [11] [] t144110 = true := by
  decide +kernel
def t144109 : CertTree := (.branch false t177142 [(2,t177143),(4,t177144)])
theorem t144109_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,10,9,11,3,2] [] [] t144109 = true := by
  dsimp only [t144109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177142_ok,t177143_ok,t177144_ok]
  decide +kernel
def t144108 : CertTree := (.conflictDup 4 6 6 8)
theorem t144108_ok : checkTreeNode 12 85 12 [1,6,0,4,11,8,10,9,0,3,2] [] [] t144108 = true := by
  decide +kernel
def t144107 : CertTree := (.conflictDup 0 3 5 7)
theorem t144107_ok : checkTreeNode 12 85 12 [1,6,11,4,0,8,10,9,0,3,2] [] [] t144107 = true := by
  decide +kernel
def t144106 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144106_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,10,9,0,3,2] [11] [] t144106 = true := by
  decide +kernel
def t144105 : CertTree := (.conflictDup 3 5 8 10)
theorem t144105_ok : checkTreeNode 12 85 12 [1,6,0,4,10,8,0,9,11,3,2] [] [] t144105 = true := by
  decide +kernel
def t144104 : CertTree := (.branch false t177139 [(2,t177140),(8,t177141)])
theorem t144104_ok : checkTreeNode 12 85 12 [1,6,0,4,10,8,11,9,0,3,2] [] [] t144104 = true := by
  dsimp only [t144104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177139_ok,t177140_ok,t177141_ok]
  decide +kernel
def t144103 : CertTree := (.conflictDup 0 3 4 6)
theorem t144103_ok : checkTreeNode 12 85 12 [1,6,11,4,10,8,0,9,0,3,2] [] [] t144103 = true := by
  decide +kernel
def t144102 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t144102_ok : checkTreeNode 12 85 12 [1,6,0,4,10,8,0,9,0,3,2] [11] [] t144102 = true := by
  decide +kernel
def t144101 : CertTree := (.conflictDup 1 3 8 11)
theorem t144101_ok : checkTreeNode 12 85 12 [1,6,10,4,0,8,0,9,11,3,2] [] [] t144101 = true := by
  decide +kernel
def t144100 : CertTree := (.conflictDup 1 4 6 8)
theorem t144100_ok : checkTreeNode 12 85 12 [1,6,10,4,0,8,11,9,0,3,2] [] [] t144100 = true := by
  decide +kernel
def t144099 : CertTree := (.branch false t177136 [(6,t177137),(8,t177138)])
theorem t144099_ok : checkTreeNode 12 85 12 [1,6,10,4,11,8,0,9,0,3,2] [] [] t144099 = true := by
  dsimp only [t144099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177136_ok,t177137_ok,t177138_ok]
  decide +kernel
def t144098 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t144098_ok : checkTreeNode 12 85 12 [1,6,10,4,0,8,0,9,0,3,2] [11] [] t144098 = true := by
  decide +kernel
def t144097 : CertTree := (.branch false t177133 [(2,t177134),(4,t177135)])
theorem t144097_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,9,11,10,3,2] [] [] t144097 = true := by
  dsimp only [t144097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177133_ok,t177134_ok,t177135_ok]
  decide +kernel
def t144096 : CertTree := (.conflictDup 3 5 8 11)
theorem t144096_ok : checkTreeNode 12 85 12 [1,6,0,4,11,8,9,0,10,3,2] [] [] t144096 = true := by
  decide +kernel
def t144095 : CertTree := (.conflictDup 2 4 8 11)
theorem t144095_ok : checkTreeNode 12 85 12 [1,6,11,4,0,8,9,0,10,3,2] [] [] t144095 = true := by
  decide +kernel
def t144094 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t144094_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,9,0,10,3,2] [11] [] t144094 = true := by
  decide +kernel
def t144093 : CertTree := (.branch false t177130 [(2,t177131),(4,t177132)])
theorem t144093_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,9,10,11,3,2] [] [] t144093 = true := by
  dsimp only [t144093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177130_ok,t177131_ok,t177132_ok]
  decide +kernel
def t144092 : CertTree := (.conflictDup 4 6 6 8)
theorem t144092_ok : checkTreeNode 12 85 12 [1,6,0,4,11,8,9,10,0,3,2] [] [] t144092 = true := by
  decide +kernel
def t144091 : CertTree := (.conflictDup 1 3 5 7)
theorem t144091_ok : checkTreeNode 12 85 12 [1,6,11,4,0,8,9,10,0,3,2] [] [] t144091 = true := by
  decide +kernel
def t144090 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144090_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,9,10,0,3,2] [11] [] t144090 = true := by
  decide +kernel
def t144089 : CertTree := (.conflictDup 3 5 8 10)
theorem t144089_ok : checkTreeNode 12 85 12 [1,6,0,4,10,8,9,0,11,3,2] [] [] t144089 = true := by
  decide +kernel
def t144088 : CertTree := (.branch false t177127 [(2,t177128),(8,t177129)])
theorem t144088_ok : checkTreeNode 12 85 12 [1,6,0,4,10,8,9,11,0,3,2] [] [] t144088 = true := by
  dsimp only [t144088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177127_ok,t177128_ok,t177129_ok]
  decide +kernel
def t144087 : CertTree := (.conflictDup 1 3 5 7)
theorem t144087_ok : checkTreeNode 12 85 12 [1,6,11,4,10,8,9,0,0,3,2] [] [] t144087 = true := by
  decide +kernel
def t144086 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144086_ok : checkTreeNode 12 85 12 [1,6,0,4,10,8,9,0,0,3,2] [11] [] t144086 = true := by
  decide +kernel
def t144085 : CertTree := (.conflictDup 3 6 7 9)
theorem t144085_ok : checkTreeNode 12 85 12 [1,6,0,4,9,8,0,10,11,3,2] [] [] t144085 = true := by
  decide +kernel
def t144084 : CertTree := (.conflictDup 3 6 6 8)
theorem t144084_ok : checkTreeNode 12 85 12 [1,6,0,4,9,8,11,10,0,3,2] [] [] t144084 = true := by
  decide +kernel
def t144083 : CertTree := (.conflictDup 1 3 4 6)
theorem t144083_ok : checkTreeNode 12 85 12 [1,6,11,4,9,8,0,10,0,3,2] [] [] t144083 = true := by
  decide +kernel
def t144082 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t144082_ok : checkTreeNode 12 85 12 [1,6,0,4,9,8,0,10,0,3,2] [11] [] t144082 = true := by
  decide +kernel
def t144081 : CertTree := (.branch false t177124 [(2,t177125),(7,t177126)])
theorem t144081_ok : checkTreeNode 12 85 12 [1,6,0,4,9,8,10,0,11,3,2] [] [] t144081 = true := by
  dsimp only [t144081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177124_ok,t177125_ok,t177126_ok]
  decide +kernel
def t144080 : CertTree := (.conflictDup 3 6 6 8)
theorem t144080_ok : checkTreeNode 12 85 12 [1,6,0,4,9,8,10,11,0,3,2] [] [] t144080 = true := by
  decide +kernel
def t144079 : CertTree := (.conflictDup 0 3 5 7)
theorem t144079_ok : checkTreeNode 12 85 12 [1,6,11,4,9,8,10,0,0,3,2] [] [] t144079 = true := by
  decide +kernel
def t144078 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144078_ok : checkTreeNode 12 85 12 [1,6,0,4,9,8,10,0,0,3,2] [11] [] t144078 = true := by
  decide +kernel
def t144077 : CertTree := (.advance 3 5 t177123)
theorem t144077_ok : checkTreeNode 12 85 12 [1,6,0,4,8,0,11,9,10,3,2] [] [] t144077 = true := by
  dsimp only [t144077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177123_ok]
  decide +kernel
def t144076 : CertTree := (.conflictDup 4 6 7 9)
theorem t144076_ok : checkTreeNode 12 85 12 [1,6,0,4,8,11,0,9,10,3,2] [] [] t144076 = true := by
  decide +kernel
def t144075 : CertTree := (.conflictDup 2 4 8 11)
theorem t144075_ok : checkTreeNode 12 85 12 [1,6,11,4,8,0,0,9,10,3,2] [] [] t144075 = true := by
  decide +kernel
def t144074 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t144074_ok : checkTreeNode 12 85 12 [1,6,0,4,8,0,0,9,10,3,2] [11] [] t144074 = true := by
  decide +kernel
def t144073 : CertTree := (.advance 3 5 t177122)
theorem t144073_ok : checkTreeNode 12 85 12 [1,6,0,4,8,0,10,9,11,3,2] [] [] t144073 = true := by
  dsimp only [t144073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177122_ok]
  decide +kernel
def t144072 : CertTree := (.conflictDup 4 6 6 8)
theorem t144072_ok : checkTreeNode 12 85 12 [1,6,0,4,8,11,10,9,0,3,2] [] [] t144072 = true := by
  decide +kernel
def t144071 : CertTree := (.advance 3 5 t177121)
theorem t144071_ok : checkTreeNode 12 85 12 [1,6,11,4,8,0,10,9,0,3,2] [] [] t144071 = true := by
  dsimp only [t144071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177121_ok]
  decide +kernel
def t144070 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144070_ok : checkTreeNode 12 85 12 [1,6,0,4,8,0,10,9,0,3,2] [11] [] t144070 = true := by
  decide +kernel
def t144069 : CertTree := (.advance 3 5 t177120)
theorem t144069_ok : checkTreeNode 12 85 12 [1,6,0,4,8,10,0,9,11,3,2] [] [] t144069 = true := by
  dsimp only [t144069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177120_ok]
  decide +kernel
def t144068 : CertTree := (.advance 3 5 t177119)
theorem t144068_ok : checkTreeNode 12 85 12 [1,6,0,4,8,10,11,9,0,3,2] [] [] t144068 = true := by
  dsimp only [t144068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177119_ok]
  decide +kernel
def t144067 : CertTree := (.conflictDup 0 3 4 6)
theorem t144067_ok : checkTreeNode 12 85 12 [1,6,11,4,8,10,0,9,0,3,2] [] [] t144067 = true := by
  decide +kernel
def t144066 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t144066_ok : checkTreeNode 12 85 12 [1,6,0,4,8,10,0,9,0,3,2] [11] [] t144066 = true := by
  decide +kernel
def t144065 : CertTree := (.advance 3 5 t177118)
theorem t144065_ok : checkTreeNode 12 85 12 [1,6,0,4,8,0,9,11,10,3,2] [] [] t144065 = true := by
  dsimp only [t144065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177118_ok]
  decide +kernel
def t144064 : CertTree := (.advance 3 5 t177117)
theorem t144064_ok : checkTreeNode 12 85 12 [1,6,0,4,8,11,9,0,10,3,2] [] [] t144064 = true := by
  dsimp only [t144064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177117_ok]
  decide +kernel
def t144063 : CertTree := (.conflictDup 2 4 8 11)
theorem t144063_ok : checkTreeNode 12 85 12 [1,6,11,4,8,0,9,0,10,3,2] [] [] t144063 = true := by
  decide +kernel
def t144062 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t144062_ok : checkTreeNode 12 85 12 [1,6,0,4,8,0,9,0,10,3,2] [11] [] t144062 = true := by
  decide +kernel
def t144061 : CertTree := (.advance 3 5 t177116)
theorem t144061_ok : checkTreeNode 12 85 12 [1,6,0,4,8,0,9,10,11,3,2] [] [] t144061 = true := by
  dsimp only [t144061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177116_ok]
  decide +kernel
def t144060 : CertTree := (.conflictDup 4 6 6 8)
theorem t144060_ok : checkTreeNode 12 85 12 [1,6,0,4,8,11,9,10,0,3,2] [] [] t144060 = true := by
  decide +kernel
def t144059 : CertTree := (.advance 3 5 t177115)
theorem t144059_ok : checkTreeNode 12 85 12 [1,6,11,4,8,0,9,10,0,3,2] [] [] t144059 = true := by
  dsimp only [t144059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177115_ok]
  decide +kernel
def t144058 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144058_ok : checkTreeNode 12 85 12 [1,6,0,4,8,0,9,10,0,3,2] [11] [] t144058 = true := by
  decide +kernel
def t144057 : CertTree := (.advance 3 5 t177114)
theorem t144057_ok : checkTreeNode 12 85 12 [1,6,0,4,8,10,9,0,11,3,2] [] [] t144057 = true := by
  dsimp only [t144057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177114_ok]
  decide +kernel
def t144056 : CertTree := (.advance 3 5 t177113)
theorem t144056_ok : checkTreeNode 12 85 12 [1,6,0,4,8,10,9,11,0,3,2] [] [] t144056 = true := by
  dsimp only [t144056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177113_ok]
  decide +kernel
def t144055 : CertTree := (.conflictDup 0 3 4 6)
theorem t144055_ok : checkTreeNode 12 85 12 [1,6,11,4,8,10,9,0,0,3,2] [] [] t144055 = true := by
  decide +kernel
def t144054 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144054_ok : checkTreeNode 12 85 12 [1,6,0,4,8,10,9,0,0,3,2] [11] [] t144054 = true := by
  decide +kernel
def t144053 : CertTree := (.conflictDup 3 6 7 9)
theorem t144053_ok : checkTreeNode 12 85 12 [1,6,0,4,8,9,0,11,10,3,2] [] [] t144053 = true := by
  decide +kernel
def t144052 : CertTree := (.advance 3 5 t177112)
theorem t144052_ok : checkTreeNode 12 85 12 [1,6,0,4,8,9,11,0,10,3,2] [] [] t144052 = true := by
  dsimp only [t144052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177112_ok]
  decide +kernel
def t144051 : CertTree := (.conflictDup 2 4 8 11)
theorem t144051_ok : checkTreeNode 12 85 12 [1,6,11,4,8,9,0,0,10,3,2] [] [] t144051 = true := by
  decide +kernel
def t144050 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t144050_ok : checkTreeNode 12 85 12 [1,6,0,4,8,9,0,0,10,3,2] [11] [] t144050 = true := by
  decide +kernel
def t144049 : CertTree := (.conflictDup 3 6 7 9)
theorem t144049_ok : checkTreeNode 12 85 12 [1,6,0,4,8,9,0,10,11,3,2] [] [] t144049 = true := by
  decide +kernel
def t144048 : CertTree := (.conflictDup 3 6 6 8)
theorem t144048_ok : checkTreeNode 12 85 12 [1,6,0,4,8,9,11,10,0,3,2] [] [] t144048 = true := by
  decide +kernel
def t144047 : CertTree := (.conflictDup 1 3 4 6)
theorem t144047_ok : checkTreeNode 12 85 12 [1,6,11,4,8,9,0,10,0,3,2] [] [] t144047 = true := by
  decide +kernel
def t144046 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t144046_ok : checkTreeNode 12 85 12 [1,6,0,4,8,9,0,10,0,3,2] [11] [] t144046 = true := by
  decide +kernel
def t144045 : CertTree := (.advance 3 5 t177111)
theorem t144045_ok : checkTreeNode 12 85 12 [1,6,0,4,8,9,10,0,11,3,2] [] [] t144045 = true := by
  dsimp only [t144045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177111_ok]
  decide +kernel
def t144044 : CertTree := (.conflictDup 3 6 6 8)
theorem t144044_ok : checkTreeNode 12 85 12 [1,6,0,4,8,9,10,11,0,3,2] [] [] t144044 = true := by
  decide +kernel
def t144043 : CertTree := (.conflictDup 1 3 4 6)
theorem t144043_ok : checkTreeNode 12 85 12 [1,6,11,4,8,9,10,0,0,3,2] [] [] t144043 = true := by
  decide +kernel
def t144042 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144042_ok : checkTreeNode 12 85 12 [1,6,0,4,8,9,10,0,0,3,2] [11] [] t144042 = true := by
  decide +kernel
def t105198 : CertTree := (.branch false t144158 [(2,t144159),(4,t144160),(5,t144161)])
theorem t105198_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,8,10,9,3,2] [] [] t105198 = true := by
  dsimp only [t105198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144158_ok,t144159_ok,t144160_ok,t144161_ok]
  decide +kernel
def t105197 : CertTree := (.branch false t144154 [(2,t144155),(4,t144156),(7,t144157)])
theorem t105197_ok : checkTreeNode 12 85 11 [1,6,0,4,0,10,8,0,9,3,2] [] [] t105197 = true := by
  dsimp only [t105197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144154_ok,t144155_ok,t144156_ok,t144157_ok]
  decide +kernel
def t105196 : CertTree := (.conflictDup 3 5 8 11)
theorem t105196_ok : checkTreeNode 12 85 11 [1,6,0,4,10,0,8,0,9,3,2] [] [] t105196 = true := by
  decide +kernel
def t105195 : CertTree := (.conflictDup 2 4 8 11)
theorem t105195_ok : checkTreeNode 12 85 11 [1,6,10,4,0,0,8,0,9,3,2] [] [] t105195 = true := by
  decide +kernel
def t105194 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t105194_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,8,0,9,3,2] [10] [] t105194 = true := by
  decide +kernel
def t105193 : CertTree := (.branch false t144150 [(2,t144151),(4,t144152),(5,t144153)])
theorem t105193_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,8,9,10,3,2] [] [] t105193 = true := by
  dsimp only [t105193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144150_ok,t144151_ok,t144152_ok,t144153_ok]
  decide +kernel
def t105192 : CertTree := (.branch false t144146 [(2,t144147),(4,t144148),(8,t144149)])
theorem t105192_ok : checkTreeNode 12 85 11 [1,6,0,4,0,10,8,9,0,3,2] [] [] t105192 = true := by
  dsimp only [t105192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144146_ok,t144147_ok,t144148_ok,t144149_ok]
  decide +kernel
def t105191 : CertTree := (.branch false t144142 [(2,t144143),(5,t144144),(8,t144145)])
theorem t105191_ok : checkTreeNode 12 85 11 [1,6,0,4,10,0,8,9,0,3,2] [] [] t105191 = true := by
  dsimp only [t105191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144142_ok,t144143_ok,t144144_ok,t144145_ok]
  decide +kernel
def t105190 : CertTree := (.conflictDup 0 3 6 8)
theorem t105190_ok : checkTreeNode 12 85 11 [1,6,10,4,0,0,8,9,0,3,2] [] [] t105190 = true := by
  decide +kernel
def t105189 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105189_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,8,9,0,3,2] [10] [] t105189 = true := by
  decide +kernel
def t105188 : CertTree := (.branch false t144138 [(2,t144139),(4,t144140),(7,t144141)])
theorem t105188_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,8,0,10,3,2] [] [] t105188 = true := by
  dsimp only [t105188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144138_ok,t144139_ok,t144140_ok,t144141_ok]
  decide +kernel
def t105187 : CertTree := (.branch false t144134 [(2,t144135),(4,t144136),(8,t144137)])
theorem t105187_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,8,10,0,3,2] [] [] t105187 = true := by
  dsimp only [t105187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144134_ok,t144135_ok,t144136_ok,t144137_ok]
  decide +kernel
def t105186 : CertTree := (.branch false t144130 [(2,t144131),(7,t144132),(8,t144133)])
theorem t105186_ok : checkTreeNode 12 85 11 [1,6,0,4,10,9,8,0,0,3,2] [] [] t105186 = true := by
  dsimp only [t105186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144130_ok,t144131_ok,t144132_ok,t144133_ok]
  decide +kernel
def t105185 : CertTree := (.conflictDup 0 3 5 7)
theorem t105185_ok : checkTreeNode 12 85 11 [1,6,10,4,0,9,8,0,0,3,2] [] [] t105185 = true := by
  decide +kernel
def t105184 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t105184_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,8,0,0,3,2] [10] [] t105184 = true := by
  decide +kernel
def t105183 : CertTree := (.conflictDup 3 5 8 10)
theorem t105183_ok : checkTreeNode 12 85 11 [1,6,0,4,9,0,8,0,10,3,2] [] [] t105183 = true := by
  decide +kernel
def t105182 : CertTree := (.branch false t144126 [(2,t144127),(5,t144128),(8,t144129)])
theorem t105182_ok : checkTreeNode 12 85 11 [1,6,0,4,9,0,8,10,0,3,2] [] [] t105182 = true := by
  dsimp only [t105182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144126_ok,t144127_ok,t144128_ok,t144129_ok]
  decide +kernel
def t105181 : CertTree := (.branch false t144122 [(2,t144123),(7,t144124),(8,t144125)])
theorem t105181_ok : checkTreeNode 12 85 11 [1,6,0,4,9,10,8,0,0,3,2] [] [] t105181 = true := by
  dsimp only [t105181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144122_ok,t144123_ok,t144124_ok,t144125_ok]
  decide +kernel
def t105180 : CertTree := (.dual 10000 [(3333,p 0x5d121071e318a),(3334,p 0x4210)] [])
theorem t105180_ok : checkTreeNode 12 85 11 [1,6,10,4,9,0,8,0,0,3,2] [] [] t105180 = true := by
  decide +kernel
def t105179 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t105179_ok : checkTreeNode 12 85 11 [1,6,0,4,9,0,8,0,0,3,2] [10] [] t105179 = true := by
  decide +kernel
def t105178 : CertTree := (.branch false t144118 [(2,t144119),(4,t144120),(6,t144121)])
theorem t105178_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,0,10,9,3,2] [] [] t105178 = true := by
  dsimp only [t105178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144118_ok,t144119_ok,t144120_ok,t144121_ok]
  decide +kernel
def t105177 : CertTree := (.branch false t144114 [(2,t144115),(4,t144116),(7,t144117)])
theorem t105177_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,10,0,9,3,2] [] [] t105177 = true := by
  dsimp only [t105177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144114_ok,t144115_ok,t144116_ok,t144117_ok]
  decide +kernel
def t105176 : CertTree := (.conflictDup 3 5 8 11)
theorem t105176_ok : checkTreeNode 12 85 11 [1,6,0,4,10,8,0,0,9,3,2] [] [] t105176 = true := by
  decide +kernel
def t105175 : CertTree := (.conflictDup 2 4 8 11)
theorem t105175_ok : checkTreeNode 12 85 11 [1,6,10,4,0,8,0,0,9,3,2] [] [] t105175 = true := by
  decide +kernel
def t105174 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t105174_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,0,0,9,3,2] [10] [] t105174 = true := by
  decide +kernel
def t105173 : CertTree := (.branch false t144110 [(2,t144111),(4,t144112),(6,t144113)])
theorem t105173_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,0,9,10,3,2] [] [] t105173 = true := by
  dsimp only [t105173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144110_ok,t144111_ok,t144112_ok,t144113_ok]
  decide +kernel
def t105172 : CertTree := (.branch false t144106 [(2,t144107),(4,t144108),(8,t144109)])
theorem t105172_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,10,9,0,3,2] [] [] t105172 = true := by
  dsimp only [t105172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144106_ok,t144107_ok,t144108_ok,t144109_ok]
  decide +kernel
def t105171 : CertTree := (.branch false t144102 [(2,t144103),(6,t144104),(8,t144105)])
theorem t105171_ok : checkTreeNode 12 85 11 [1,6,0,4,10,8,0,9,0,3,2] [] [] t105171 = true := by
  dsimp only [t105171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144102_ok,t144103_ok,t144104_ok,t144105_ok]
  decide +kernel
def t105170 : CertTree := (.branch false t144098 [(4,t144099),(6,t144100),(8,t144101)])
theorem t105170_ok : checkTreeNode 12 85 11 [1,6,10,4,0,8,0,9,0,3,2] [] [] t105170 = true := by
  dsimp only [t105170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144098_ok,t144099_ok,t144100_ok,t144101_ok]
  decide +kernel
def t105169 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105169_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,0,9,0,3,2] [10] [] t105169 = true := by
  decide +kernel
def t105168 : CertTree := (.branch false t144094 [(2,t144095),(4,t144096),(7,t144097)])
theorem t105168_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,9,0,10,3,2] [] [] t105168 = true := by
  dsimp only [t105168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144094_ok,t144095_ok,t144096_ok,t144097_ok]
  decide +kernel
def t105167 : CertTree := (.branch false t144090 [(2,t144091),(4,t144092),(8,t144093)])
theorem t105167_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,9,10,0,3,2] [] [] t105167 = true := by
  dsimp only [t105167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144090_ok,t144091_ok,t144092_ok,t144093_ok]
  decide +kernel
def t105166 : CertTree := (.branch false t144086 [(2,t144087),(7,t144088),(8,t144089)])
theorem t105166_ok : checkTreeNode 12 85 11 [1,6,0,4,10,8,9,0,0,3,2] [] [] t105166 = true := by
  dsimp only [t105166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144086_ok,t144087_ok,t144088_ok,t144089_ok]
  decide +kernel
def t105165 : CertTree := (.conflictDup 0 3 5 7)
theorem t105165_ok : checkTreeNode 12 85 11 [1,6,10,4,0,8,9,0,0,3,2] [] [] t105165 = true := by
  decide +kernel
def t105164 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t105164_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,9,0,0,3,2] [10] [] t105164 = true := by
  decide +kernel
def t105163 : CertTree := (.conflictDup 3 5 8 10)
theorem t105163_ok : checkTreeNode 12 85 11 [1,6,0,4,9,8,0,0,10,3,2] [] [] t105163 = true := by
  decide +kernel
def t105162 : CertTree := (.branch false t144082 [(2,t144083),(6,t144084),(8,t144085)])
theorem t105162_ok : checkTreeNode 12 85 11 [1,6,0,4,9,8,0,10,0,3,2] [] [] t105162 = true := by
  dsimp only [t105162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144082_ok,t144083_ok,t144084_ok,t144085_ok]
  decide +kernel
def t105161 : CertTree := (.branch false t144078 [(2,t144079),(7,t144080),(8,t144081)])
theorem t105161_ok : checkTreeNode 12 85 11 [1,6,0,4,9,8,10,0,0,3,2] [] [] t105161 = true := by
  dsimp only [t105161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144078_ok,t144079_ok,t144080_ok,t144081_ok]
  decide +kernel
def t105160 : CertTree := (.conflictDup 0 3 4 6)
theorem t105160_ok : checkTreeNode 12 85 11 [1,6,10,4,9,8,0,0,0,3,2] [] [] t105160 = true := by
  decide +kernel
def t105159 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t105159_ok : checkTreeNode 12 85 11 [1,6,0,4,9,8,0,0,0,3,2] [10] [] t105159 = true := by
  decide +kernel
def t105158 : CertTree := (.branch false t144074 [(2,t144075),(5,t144076),(6,t144077)])
theorem t105158_ok : checkTreeNode 12 85 11 [1,6,0,4,8,0,0,9,10,3,2] [] [] t105158 = true := by
  dsimp only [t105158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144074_ok,t144075_ok,t144076_ok,t144077_ok]
  decide +kernel
def t105157 : CertTree := (.branch false t144070 [(2,t144071),(5,t144072),(8,t144073)])
theorem t105157_ok : checkTreeNode 12 85 11 [1,6,0,4,8,0,10,9,0,3,2] [] [] t105157 = true := by
  dsimp only [t105157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144070_ok,t144071_ok,t144072_ok,t144073_ok]
  decide +kernel
def t105156 : CertTree := (.branch false t144066 [(2,t144067),(6,t144068),(8,t144069)])
theorem t105156_ok : checkTreeNode 12 85 11 [1,6,0,4,8,10,0,9,0,3,2] [] [] t105156 = true := by
  dsimp only [t105156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144066_ok,t144067_ok,t144068_ok,t144069_ok]
  decide +kernel
def t105155 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t105155_ok : checkTreeNode 12 85 11 [1,6,10,4,8,0,0,9,0,3,2] [] [] t105155 = true := by
  decide +kernel
def t105154 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t105154_ok : checkTreeNode 12 85 11 [1,6,0,4,8,0,0,9,0,3,2] [10] [] t105154 = true := by
  decide +kernel
def t105153 : CertTree := (.branch false t144062 [(2,t144063),(5,t144064),(7,t144065)])
theorem t105153_ok : checkTreeNode 12 85 11 [1,6,0,4,8,0,9,0,10,3,2] [] [] t105153 = true := by
  dsimp only [t105153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144062_ok,t144063_ok,t144064_ok,t144065_ok]
  decide +kernel
def t105152 : CertTree := (.branch false t144058 [(2,t144059),(5,t144060),(8,t144061)])
theorem t105152_ok : checkTreeNode 12 85 11 [1,6,0,4,8,0,9,10,0,3,2] [] [] t105152 = true := by
  dsimp only [t105152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144058_ok,t144059_ok,t144060_ok,t144061_ok]
  decide +kernel
def t105151 : CertTree := (.branch false t144054 [(2,t144055),(7,t144056),(8,t144057)])
theorem t105151_ok : checkTreeNode 12 85 11 [1,6,0,4,8,10,9,0,0,3,2] [] [] t105151 = true := by
  dsimp only [t105151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144054_ok,t144055_ok,t144056_ok,t144057_ok]
  decide +kernel
def t105150 : CertTree := (.dual 10000 [(3333,p 0x5d121071e318a),(3334,p 0x4210)] [])
theorem t105150_ok : checkTreeNode 12 85 11 [1,6,10,4,8,0,9,0,0,3,2] [] [] t105150 = true := by
  decide +kernel
def t105149 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t105149_ok : checkTreeNode 12 85 11 [1,6,0,4,8,0,9,0,0,3,2] [10] [] t105149 = true := by
  decide +kernel
def t105148 : CertTree := (.branch false t144050 [(2,t144051),(6,t144052),(7,t144053)])
theorem t105148_ok : checkTreeNode 12 85 11 [1,6,0,4,8,9,0,0,10,3,2] [] [] t105148 = true := by
  dsimp only [t105148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144050_ok,t144051_ok,t144052_ok,t144053_ok]
  decide +kernel
def t105147 : CertTree := (.branch false t144046 [(2,t144047),(6,t144048),(8,t144049)])
theorem t105147_ok : checkTreeNode 12 85 11 [1,6,0,4,8,9,0,10,0,3,2] [] [] t105147 = true := by
  dsimp only [t105147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144046_ok,t144047_ok,t144048_ok,t144049_ok]
  decide +kernel
def t105146 : CertTree := (.branch false t144042 [(2,t144043),(7,t144044),(8,t144045)])
theorem t105146_ok : checkTreeNode 12 85 11 [1,6,0,4,8,9,10,0,0,3,2] [] [] t105146 = true := by
  dsimp only [t105146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144042_ok,t144043_ok,t144044_ok,t144045_ok]
  decide +kernel
def t105145 : CertTree := (.conflictDup 0 3 4 6)
theorem t105145_ok : checkTreeNode 12 85 11 [1,6,10,4,8,9,0,0,0,3,2] [] [] t105145 = true := by
  decide +kernel
def t105144 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t105144_ok : checkTreeNode 12 85 11 [1,6,0,4,8,9,0,0,0,3,2] [10] [] t105144 = true := by
  decide +kernel
def t67363 : CertTree := (.branch false t105194 [(2,t105195),(4,t105196),(5,t105197),(7,t105198)])
theorem t67363_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,8,0,9,3,2] [] [] t67363 = true := by
  dsimp only [t67363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105194_ok,t105195_ok,t105196_ok,t105197_ok,t105198_ok]
  decide +kernel
def t67362 : CertTree := (.branch false t105189 [(2,t105190),(4,t105191),(5,t105192),(8,t105193)])
theorem t67362_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,8,9,0,3,2] [] [] t67362 = true := by
  dsimp only [t67362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105189_ok,t105190_ok,t105191_ok,t105192_ok,t105193_ok]
  decide +kernel
def t67361 : CertTree := (.branch false t105184 [(2,t105185),(4,t105186),(7,t105187),(8,t105188)])
theorem t67361_ok : checkTreeNode 12 85 10 [1,6,0,4,0,9,8,0,0,3,2] [] [] t67361 = true := by
  dsimp only [t67361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105184_ok,t105185_ok,t105186_ok,t105187_ok,t105188_ok]
  decide +kernel
def t67360 : CertTree := (.branch false t105179 [(2,t105180),(5,t105181),(7,t105182),(8,t105183)])
theorem t67360_ok : checkTreeNode 12 85 10 [1,6,0,4,9,0,8,0,0,3,2] [] [] t67360 = true := by
  dsimp only [t67360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105179_ok,t105180_ok,t105181_ok,t105182_ok,t105183_ok]
  decide +kernel
def t67359 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t67359_ok : checkTreeNode 12 85 10 [1,6,9,4,0,0,8,0,0,3,2] [] [] t67359 = true := by
  decide +kernel
def t67358 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t67358_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,8,0,0,3,2] [9] [] t67358 = true := by
  decide +kernel
def t67357 : CertTree := (.branch false t105174 [(2,t105175),(4,t105176),(6,t105177),(7,t105178)])
theorem t67357_ok : checkTreeNode 12 85 10 [1,6,0,4,0,8,0,0,9,3,2] [] [] t67357 = true := by
  dsimp only [t67357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105174_ok,t105175_ok,t105176_ok,t105177_ok,t105178_ok]
  decide +kernel
def t67356 : CertTree := (.branch false t105169 [(2,t105170),(4,t105171),(6,t105172),(8,t105173)])
theorem t67356_ok : checkTreeNode 12 85 10 [1,6,0,4,0,8,0,9,0,3,2] [] [] t67356 = true := by
  dsimp only [t67356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105169_ok,t105170_ok,t105171_ok,t105172_ok,t105173_ok]
  decide +kernel
def t67355 : CertTree := (.branch false t105164 [(2,t105165),(4,t105166),(7,t105167),(8,t105168)])
theorem t67355_ok : checkTreeNode 12 85 10 [1,6,0,4,0,8,9,0,0,3,2] [] [] t67355 = true := by
  dsimp only [t67355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105164_ok,t105165_ok,t105166_ok,t105167_ok,t105168_ok]
  decide +kernel
def t67354 : CertTree := (.branch false t105159 [(2,t105160),(6,t105161),(7,t105162),(8,t105163)])
theorem t67354_ok : checkTreeNode 12 85 10 [1,6,0,4,9,8,0,0,0,3,2] [] [] t67354 = true := by
  dsimp only [t67354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105159_ok,t105160_ok,t105161_ok,t105162_ok,t105163_ok]
  decide +kernel
def t67353 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t67353_ok : checkTreeNode 12 85 10 [1,6,9,4,0,8,0,0,0,3,2] [] [] t67353 = true := by
  decide +kernel
def t67352 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t67352_ok : checkTreeNode 12 85 10 [1,6,0,4,0,8,0,0,0,3,2] [9] [] t67352 = true := by
  decide +kernel
def t67351 : CertTree := (.conflictDup 3 5 8 10)
theorem t67351_ok : checkTreeNode 12 85 10 [1,6,0,4,8,0,0,0,9,3,2] [] [] t67351 = true := by
  decide +kernel
def t67350 : CertTree := (.branch false t105154 [(2,t105155),(5,t105156),(6,t105157),(8,t105158)])
theorem t67350_ok : checkTreeNode 12 85 10 [1,6,0,4,8,0,0,9,0,3,2] [] [] t67350 = true := by
  dsimp only [t67350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105154_ok,t105155_ok,t105156_ok,t105157_ok,t105158_ok]
  decide +kernel
def t67349 : CertTree := (.branch false t105149 [(2,t105150),(5,t105151),(7,t105152),(8,t105153)])
theorem t67349_ok : checkTreeNode 12 85 10 [1,6,0,4,8,0,9,0,0,3,2] [] [] t67349 = true := by
  dsimp only [t67349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105149_ok,t105150_ok,t105151_ok,t105152_ok,t105153_ok]
  decide +kernel
def t67348 : CertTree := (.branch false t105144 [(2,t105145),(6,t105146),(7,t105147),(8,t105148)])
theorem t67348_ok : checkTreeNode 12 85 10 [1,6,0,4,8,9,0,0,0,3,2] [] [] t67348 = true := by
  dsimp only [t67348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105144_ok,t105145_ok,t105146_ok,t105147_ok,t105148_ok]
  decide +kernel
def t67347 : CertTree := (.dual 10001 [(241,p 0x2eba688e62873103986),(964,p 0x175d34473143188),(60,p 0x175534473143188),(181,p 0x174d14473143188),(120,p 0xba289e318a),(121,p 0x268a2398c)] [])
theorem t67347_ok : checkTreeNode 12 85 10 [1,6,9,4,8,0,0,0,0,3,2] [] [] t67347 = true := by
  decide +kernel
def t67346 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t67346_ok : checkTreeNode 12 85 10 [1,6,0,4,8,0,0,0,0,3,2] [9] [] t67346 = true := by
  decide +kernel
def t36249 : CertTree := (.branch false t67358 [(2,t67359),(4,t67360),(5,t67361),(7,t67362),(8,t67363)])
theorem t36249_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,8,0,0,3,2] [] [] t36249 = true := by
  dsimp only [t36249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67358_ok,t67359_ok,t67360_ok,t67361_ok,t67362_ok,t67363_ok]
  decide +kernel
def t36248 : CertTree := (.branch false t67352 [(2,t67353),(4,t67354),(6,t67355),(7,t67356),(8,t67357)])
theorem t36248_ok : checkTreeNode 12 85 9 [1,6,0,4,0,8,0,0,0,3,2] [] [] t36248 = true := by
  dsimp only [t36248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67352_ok,t67353_ok,t67354_ok,t67355_ok,t67356_ok,t67357_ok]
  decide +kernel
def t36247 : CertTree := (.branch false t67346 [(2,t67347),(5,t67348),(6,t67349),(7,t67350),(8,t67351)])
theorem t36247_ok : checkTreeNode 12 85 9 [1,6,0,4,8,0,0,0,0,3,2] [] [] t36247 = true := by
  dsimp only [t36247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67346_ok,t67347_ok,t67348_ok,t67349_ok,t67350_ok,t67351_ok]
  decide +kernel
end Pure12L85
