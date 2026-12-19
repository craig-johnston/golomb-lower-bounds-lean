import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228848 : CertTree := (.conflictDup 2 5 6 10)
theorem t228848_ok : checkTreeNode 11 72 17 [1,13,12,8,7,3,16,2,4,5] [] [] t228848 = true := by
  decide +kernel
def t228847 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t228847_ok : checkTreeNode 11 72 17 [1,13,12,8,7,3,0,2,4,5] [16] [] t228847 = true := by
  decide +kernel
def t226445 : CertTree := (.branch false t228847 [(6,t228848)])
theorem t226445_ok : checkTreeNode 11 72 16 [1,13,12,8,7,3,0,2,4,5] [] [] t226445 = true := by
  dsimp only [t226445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228847_ok,t228848_ok]
  decide +kernel
def t226444 : CertTree := (.conflictDup 1 3 6 9)
theorem t226444_ok : checkTreeNode 11 72 16 [1,9,14,12,4,3,15,2,6,5] [] [] t226444 = true := by
  decide +kernel
def t226443 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t226443_ok : checkTreeNode 11 72 16 [1,9,14,12,4,3,0,2,6,5] [15] [] t226443 = true := by
  decide +kernel
def t221670 : CertTree := (.advance 3 5 t226445)
theorem t221670_ok : checkTreeNode 11 72 15 [1,13,12,8,7,3,0,2,4,5] [] [] t221670 = true := by
  dsimp only [t221670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226445_ok]
  decide +kernel
def t221669 : CertTree := (.conflictDup 3 6 6 10)
theorem t221669_ok : checkTreeNode 11 72 15 [1,7,13,10,12,3,14,2,4,5] [] [] t221669 = true := by
  decide +kernel
def t221668 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t221668_ok : checkTreeNode 11 72 15 [1,7,13,10,12,3,0,2,4,5] [14] [] t221668 = true := by
  decide +kernel
def t221667 : CertTree := (.conflictDup 0 3 6 9)
theorem t221667_ok : checkTreeNode 11 72 15 [1,7,12,10,13,3,14,2,4,5] [] [] t221667 = true := by
  decide +kernel
def t221666 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t221666_ok : checkTreeNode 11 72 15 [1,7,12,10,13,3,0,2,4,5] [14] [] t221666 = true := by
  decide +kernel
def t221665 : CertTree := (.conflictDup 3 5 6 8)
theorem t221665_ok : checkTreeNode 11 72 15 [1,9,0,12,4,3,14,2,6,5] [] [] t221665 = true := by
  decide +kernel
def t221664 : CertTree := (.branch false t226443 [(6,t226444)])
theorem t221664_ok : checkTreeNode 11 72 15 [1,9,14,12,4,3,0,2,6,5] [] [] t221664 = true := by
  dsimp only [t221664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226443_ok,t226444_ok]
  decide +kernel
def t221663 : CertTree := (.dual 1 [] [])
theorem t221663_ok : checkTreeNode 11 72 15 [1,9,0,12,4,3,0,2,6,5] [14] [] t221663 = true := by
  decide +kernel
def t221662 : CertTree := (.conflictDup 0 3 6 9)
theorem t221662_ok : checkTreeNode 11 72 15 [1,9,12,0,4,3,14,2,6,5] [] [] t221662 = true := by
  decide +kernel
def t221661 : CertTree := (.conflictDup 1 3 3 6)
theorem t221661_ok : checkTreeNode 11 72 15 [1,9,12,14,4,3,0,2,6,5] [] [] t221661 = true := by
  decide +kernel
def t221660 : CertTree := (.dual 7 [(1,p 0x2641cc20e51a2906)] [])
theorem t221660_ok : checkTreeNode 11 72 15 [1,9,12,0,4,3,0,2,6,5] [14] [] t221660 = true := by
  decide +kernel
def t210645 : CertTree := (.conflictDup 3 5 6 8)
theorem t210645_ok : checkTreeNode 11 72 14 [1,0,12,8,7,3,13,2,4,5] [] [] t210645 = true := by
  decide +kernel
def t210644 : CertTree := (.advance 0 2 t221670)
theorem t210644_ok : checkTreeNode 11 72 14 [1,13,12,8,7,3,0,2,4,5] [] [] t210644 = true := by
  dsimp only [t210644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221670_ok]
  decide +kernel
def t210643 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t210643_ok : checkTreeNode 11 72 14 [1,0,12,8,7,3,0,2,4,5] [13] [] t210643 = true := by
  decide +kernel
def t210642 : CertTree := (.conflictDup 3 5 6 9)
theorem t210642_ok : checkTreeNode 11 72 14 [1,0,8,12,7,3,13,2,4,5] [] [] t210642 = true := by
  decide +kernel
def t210641 : CertTree := (.conflictDup 0 3 3 6)
theorem t210641_ok : checkTreeNode 11 72 14 [1,13,8,12,7,3,0,2,4,5] [] [] t210641 = true := by
  decide +kernel
def t210640 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t210640_ok : checkTreeNode 11 72 14 [1,0,8,12,7,3,0,2,4,5] [13] [] t210640 = true := by
  decide +kernel
def t210639 : CertTree := (.conflictDup 4 6 6 8)
theorem t210639_ok : checkTreeNode 11 72 14 [1,7,0,10,12,3,13,2,4,5] [] [] t210639 = true := by
  decide +kernel
def t210638 : CertTree := (.branch false t221668 [(6,t221669)])
theorem t210638_ok : checkTreeNode 11 72 14 [1,7,13,10,12,3,0,2,4,5] [] [] t210638 = true := by
  dsimp only [t210638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221668_ok,t221669_ok]
  decide +kernel
def t210637 : CertTree := (.dual 4 [(1,p 0x2241cc1c318818c2)] [])
theorem t210637_ok : checkTreeNode 11 72 14 [1,7,0,10,12,3,0,2,4,5] [13] [] t210637 = true := by
  decide +kernel
def t210636 : CertTree := (.conflictDup 1 3 6 9)
theorem t210636_ok : checkTreeNode 11 72 14 [1,7,12,10,0,3,13,2,4,5] [] [] t210636 = true := by
  decide +kernel
def t210635 : CertTree := (.branch false t221666 [(6,t221667)])
theorem t210635_ok : checkTreeNode 11 72 14 [1,7,12,10,13,3,0,2,4,5] [] [] t210635 = true := by
  dsimp only [t210635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221666_ok,t221667_ok]
  decide +kernel
def t210634 : CertTree := (.dual 1 [] [])
theorem t210634_ok : checkTreeNode 11 72 14 [1,7,12,10,0,3,0,2,4,5] [13] [] t210634 = true := by
  decide +kernel
def t210633 : CertTree := (.branch false t221663 [(2,t221664),(6,t221665)])
theorem t210633_ok : checkTreeNode 11 72 14 [1,9,0,12,4,3,0,2,6,5] [] [] t210633 = true := by
  dsimp only [t210633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221663_ok,t221664_ok,t221665_ok]
  decide +kernel
def t210632 : CertTree := (.branch false t221660 [(3,t221661),(6,t221662)])
theorem t210632_ok : checkTreeNode 11 72 14 [1,9,12,0,4,3,0,2,6,5] [] [] t210632 = true := by
  dsimp only [t210632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221660_ok,t221661_ok,t221662_ok]
  decide +kernel
def t189282 : CertTree := (.conflictDup 3 6 6 9)
theorem t189282_ok : checkTreeNode 11 72 13 [1,0,0,8,7,3,12,2,4,5] [] [] t189282 = true := by
  decide +kernel
def t189281 : CertTree := (.branch false t210643 [(1,t210644),(6,t210645)])
theorem t189281_ok : checkTreeNode 11 72 13 [1,0,12,8,7,3,0,2,4,5] [] [] t189281 = true := by
  dsimp only [t189281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210643_ok,t210644_ok,t210645_ok]
  decide +kernel
def t189280 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t189280_ok : checkTreeNode 11 72 13 [1,12,0,8,7,3,0,2,4,5] [] [] t189280 = true := by
  decide +kernel
def t189279 : CertTree := (.dual 30 [(1,p 0x1528e61072873906962882),(2,p 0xa9073073945922082),(2,p 0x3c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t189279_ok : checkTreeNode 11 72 13 [1,0,0,8,7,3,0,2,4,5] [12] [] t189279 = true := by
  decide +kernel
def t189278 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t189278_ok : checkTreeNode 11 72 13 [1,0,8,0,7,3,12,2,4,5] [] [] t189278 = true := by
  decide +kernel
def t189277 : CertTree := (.branch false t210640 [(1,t210641),(6,t210642)])
theorem t189277_ok : checkTreeNode 11 72 13 [1,0,8,12,7,3,0,2,4,5] [] [] t189277 = true := by
  dsimp only [t189277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210640_ok,t210641_ok,t210642_ok]
  decide +kernel
def t189276 : CertTree := (.dual 10 [(1,p 0x2a51cc20e51a2906),(5,p 0x2108)] [])
theorem t189276_ok : checkTreeNode 11 72 13 [1,12,8,0,7,3,0,2,4,5] [] [] t189276 = true := by
  decide +kernel
def t189275 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t189275_ok : checkTreeNode 11 72 13 [1,0,8,0,7,3,0,2,4,5] [12] [] t189275 = true := by
  decide +kernel
def t189274 : CertTree := (.conflictDup 3 5 5 8)
theorem t189274_ok : checkTreeNode 11 72 13 [1,0,8,7,10,3,12,2,4,5] [] [] t189274 = true := by
  decide +kernel
def t189273 : CertTree := (.conflictDup 0 2 4 6)
theorem t189273_ok : checkTreeNode 11 72 13 [1,12,8,7,10,3,0,2,4,5] [] [] t189273 = true := by
  decide +kernel
def t189272 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189272_ok : checkTreeNode 11 72 13 [1,0,8,7,10,3,0,2,4,5] [12] [] t189272 = true := by
  decide +kernel
def t189271 : CertTree := (.conflictDup 3 5 6 9)
theorem t189271_ok : checkTreeNode 11 72 13 [1,0,7,8,10,3,12,2,4,5] [] [] t189271 = true := by
  decide +kernel
def t189270 : CertTree := (.conflictDup 0 2 4 6)
theorem t189270_ok : checkTreeNode 11 72 13 [1,12,7,8,10,3,0,2,4,5] [] [] t189270 = true := by
  decide +kernel
def t189269 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189269_ok : checkTreeNode 11 72 13 [1,0,7,8,10,3,0,2,4,5] [12] [] t189269 = true := by
  decide +kernel
def t189268 : CertTree := (.dual 10 [(1,p 0x1e394824418820c2),(2,p 0x18a50e18c4)] [])
theorem t189268_ok : checkTreeNode 11 72 13 [1,7,0,10,0,3,12,2,4,5] [] [] t189268 = true := by
  decide +kernel
def t189267 : CertTree := (.branch false t210637 [(2,t210638),(6,t210639)])
theorem t189267_ok : checkTreeNode 11 72 13 [1,7,0,10,12,3,0,2,4,5] [] [] t189267 = true := by
  dsimp only [t189267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210637_ok,t210638_ok,t210639_ok]
  decide +kernel
def t189266 : CertTree := (.branch false t210634 [(4,t210635),(6,t210636)])
theorem t189266_ok : checkTreeNode 11 72 13 [1,7,12,10,0,3,0,2,4,5] [] [] t189266 = true := by
  dsimp only [t189266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210634_ok,t210635_ok,t210636_ok]
  decide +kernel
def t189265 : CertTree := (.dual 10000 [(455,p 0x1524e61a314824418820c2),(227,p 0x1320e61a314824418820c2),(454,p 0x1320e61a314824418818c2),(1591,p 0x10738d14a40e18c4),(228,p 0x39ce18a50e18c4),(227,p 0x294a)] [])
theorem t189265_ok : checkTreeNode 11 72 13 [1,7,0,10,0,3,0,2,4,5] [12] [] t189265 = true := by
  decide +kernel
def t189264 : CertTree := (.conflictDup 1 3 6 9)
theorem t189264_ok : checkTreeNode 11 72 13 [1,8,10,5,0,3,12,2,4,7] [] [] t189264 = true := by
  decide +kernel
def t189263 : CertTree := (.conflictDup 2 4 4 6)
theorem t189263_ok : checkTreeNode 11 72 13 [1,8,10,5,12,3,0,2,4,7] [] [] t189263 = true := by
  decide +kernel
def t189262 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t189262_ok : checkTreeNode 11 72 13 [1,8,10,5,0,3,0,2,4,7] [12] [] t189262 = true := by
  decide +kernel
def t189261 : CertTree := (.conflictDup 3 5 6 8)
theorem t189261_ok : checkTreeNode 11 72 13 [1,0,9,10,4,3,12,2,6,5] [] [] t189261 = true := by
  decide +kernel
def t189260 : CertTree := (.conflictDup 0 2 7 10)
theorem t189260_ok : checkTreeNode 11 72 13 [1,12,9,10,4,3,0,2,6,5] [] [] t189260 = true := by
  decide +kernel
def t189259 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189259_ok : checkTreeNode 11 72 13 [1,0,9,10,4,3,0,2,6,5] [12] [] t189259 = true := by
  decide +kernel
def t189258 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t189258_ok : checkTreeNode 11 72 13 [1,9,0,0,4,3,12,2,6,5] [] [] t189258 = true := by
  decide +kernel
def t189257 : CertTree := (.advance 7 10 t210633)
theorem t189257_ok : checkTreeNode 11 72 13 [1,9,0,12,4,3,0,2,6,5] [] [] t189257 = true := by
  dsimp only [t189257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210633_ok]
  decide +kernel
def t189256 : CertTree := (.advance 7 10 t210632)
theorem t189256_ok : checkTreeNode 11 72 13 [1,9,12,0,4,3,0,2,6,5] [] [] t189256 = true := by
  dsimp only [t189256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210632_ok]
  decide +kernel
def t189255 : CertTree := (.dual 16 [(1,p 0x1524e612728d34518828c2),(2,p 0x939c58e18c4),(1,p 0x1618c6),(1,p 0x18c6)] [])
theorem t189255_ok : checkTreeNode 11 72 13 [1,9,0,0,4,3,0,2,6,5] [12] [] t189255 = true := by
  decide +kernel
def t159067 : CertTree := (.branch false t189279 [(1,t189280),(2,t189281),(6,t189282)])
theorem t159067_ok : checkTreeNode 11 72 12 [1,0,0,8,7,3,0,2,4,5] [] [] t159067 = true := by
  dsimp only [t159067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189279_ok,t189280_ok,t189281_ok,t189282_ok]
  decide +kernel
def t159066 : CertTree := (.branch false t189275 [(1,t189276),(3,t189277),(6,t189278)])
theorem t159066_ok : checkTreeNode 11 72 12 [1,0,8,0,7,3,0,2,4,5] [] [] t159066 = true := by
  dsimp only [t159066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189275_ok,t189276_ok,t189277_ok,t189278_ok]
  decide +kernel
def t159065 : CertTree := (.branch false t189272 [(1,t189273),(6,t189274)])
theorem t159065_ok : checkTreeNode 11 72 12 [1,0,8,7,10,3,0,2,4,5] [] [] t159065 = true := by
  dsimp only [t159065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189272_ok,t189273_ok,t189274_ok]
  decide +kernel
def t159064 : CertTree := (.branch false t189269 [(1,t189270),(6,t189271)])
theorem t159064_ok : checkTreeNode 11 72 12 [1,0,7,8,10,3,0,2,4,5] [] [] t159064 = true := by
  dsimp only [t159064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189269_ok,t189270_ok,t189271_ok]
  decide +kernel
def t159063 : CertTree := (.branch false t189265 [(2,t189266),(4,t189267),(6,t189268)])
theorem t159063_ok : checkTreeNode 11 72 12 [1,7,0,10,0,3,0,2,4,5] [] [] t159063 = true := by
  dsimp only [t159063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189265_ok,t189266_ok,t189267_ok,t189268_ok]
  decide +kernel
def t159062 : CertTree := (.branch false t189262 [(4,t189263),(6,t189264)])
theorem t159062_ok : checkTreeNode 11 72 12 [1,8,10,5,0,3,0,2,4,7] [] [] t159062 = true := by
  dsimp only [t159062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189262_ok,t189263_ok,t189264_ok]
  decide +kernel
def t159061 : CertTree := (.branch false t189259 [(1,t189260),(6,t189261)])
theorem t159061_ok : checkTreeNode 11 72 12 [1,0,9,10,4,3,0,2,6,5] [] [] t159061 = true := by
  dsimp only [t159061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189259_ok,t189260_ok,t189261_ok]
  decide +kernel
def t159060 : CertTree := (.branch false t189255 [(2,t189256),(3,t189257),(6,t189258)])
theorem t159060_ok : checkTreeNode 11 72 12 [1,9,0,0,4,3,0,2,6,5] [] [] t159060 = true := by
  dsimp only [t159060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189255_ok,t189256_ok,t189257_ok,t189258_ok]
  decide +kernel
def t159059 : CertTree := (.conflictDup 5 8 8 10)
theorem t159059_ok : checkTreeNode 11 72 12 [1,8,5,0,4,3,11,2,10,6] [] [] t159059 = true := by
  decide +kernel
def t159058 : CertTree := (.conflictDup 2 4 8 10)
theorem t159058_ok : checkTreeNode 11 72 12 [1,8,5,11,4,3,0,2,10,6] [] [] t159058 = true := by
  decide +kernel
def t159057 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t159057_ok : checkTreeNode 11 72 12 [1,8,5,0,4,3,0,2,10,6] [11] [] t159057 = true := by
  decide +kernel
def t122529 : CertTree := (.advance 7 10 t159067)
theorem t122529_ok : checkTreeNode 11 72 11 [1,0,0,8,7,3,0,2,4,5] [] [] t122529 = true := by
  dsimp only [t122529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159067_ok]
  decide +kernel
def t122528 : CertTree := (.advance 7 10 t159066)
theorem t122528_ok : checkTreeNode 11 72 11 [1,0,8,0,7,3,0,2,4,5] [] [] t122528 = true := by
  dsimp only [t122528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159066_ok]
  decide +kernel
def t122527 : CertTree := (.conflictDup 2 4 5 8)
theorem t122527_ok : checkTreeNode 11 72 11 [1,0,8,7,0,3,10,2,4,5] [] [] t122527 = true := by
  decide +kernel
def t122526 : CertTree := (.advance 7 10 t159065)
theorem t122526_ok : checkTreeNode 11 72 11 [1,0,8,7,10,3,0,2,4,5] [] [] t122526 = true := by
  dsimp only [t122526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159065_ok]
  decide +kernel
def t122525 : CertTree := (.conflictDup 0 2 7 10)
theorem t122525_ok : checkTreeNode 11 72 11 [1,10,8,7,0,3,0,2,4,5] [] [] t122525 = true := by
  decide +kernel
def t122524 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t122524_ok : checkTreeNode 11 72 11 [1,0,8,7,0,3,0,2,4,5] [10] [] t122524 = true := by
  decide +kernel
def t122523 : CertTree := (.conflictDup 2 4 5 8)
theorem t122523_ok : checkTreeNode 11 72 11 [1,0,7,8,0,3,10,2,4,5] [] [] t122523 = true := by
  decide +kernel
def t122522 : CertTree := (.advance 7 10 t159064)
theorem t122522_ok : checkTreeNode 11 72 11 [1,0,7,8,10,3,0,2,4,5] [] [] t122522 = true := by
  dsimp only [t122522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159064_ok]
  decide +kernel
def t122521 : CertTree := (.conflictDup 0 2 7 10)
theorem t122521_ok : checkTreeNode 11 72 11 [1,10,7,8,0,3,0,2,4,5] [] [] t122521 = true := by
  decide +kernel
def t122520 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t122520_ok : checkTreeNode 11 72 11 [1,0,7,8,0,3,0,2,4,5] [10] [] t122520 = true := by
  decide +kernel
def t122519 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t122519_ok : checkTreeNode 11 72 11 [1,7,0,0,0,3,10,2,4,5] [] [] t122519 = true := by
  decide +kernel
def t122518 : CertTree := (.dual 10000 [(3333,p 0x111ce61218c6),(6667,p 0x1218c6)] [])
theorem t122518_ok : checkTreeNode 11 72 11 [1,7,0,0,10,3,0,2,4,5] [] [] t122518 = true := by
  decide +kernel
def t122517 : CertTree := (.advance 7 10 t159063)
theorem t122517_ok : checkTreeNode 11 72 11 [1,7,0,10,0,3,0,2,4,5] [] [] t122517 = true := by
  dsimp only [t122517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159063_ok]
  decide +kernel
def t122516 : CertTree := (.dual 5 [(1,p 0x4c83986922106),(3,p 0x162108)] [])
theorem t122516_ok : checkTreeNode 11 72 11 [1,7,10,0,0,3,0,2,4,5] [] [] t122516 = true := by
  decide +kernel
def t122515 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t122515_ok : checkTreeNode 11 72 11 [1,7,0,0,0,3,0,2,4,5] [10] [] t122515 = true := by
  decide +kernel
def t122514 : CertTree := (.conflictDup 5 7 7 10)
theorem t122514_ok : checkTreeNode 11 72 11 [1,8,0,5,0,3,10,2,4,7] [] [] t122514 = true := by
  decide +kernel
def t122513 : CertTree := (.conflictDup 4 6 7 10)
theorem t122513_ok : checkTreeNode 11 72 11 [1,8,0,5,10,3,0,2,4,7] [] [] t122513 = true := by
  decide +kernel
def t122512 : CertTree := (.advance 8 10 t159062)
theorem t122512_ok : checkTreeNode 11 72 11 [1,8,10,5,0,3,0,2,4,7] [] [] t122512 = true := by
  dsimp only [t122512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159062_ok]
  decide +kernel
def t122511 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122511_ok : checkTreeNode 11 72 11 [1,8,0,5,0,3,0,2,4,7] [10] [] t122511 = true := by
  decide +kernel
def t122510 : CertTree := (.conflictDup 5 7 8 10)
theorem t122510_ok : checkTreeNode 11 72 11 [1,7,0,5,0,3,10,2,4,9] [] [] t122510 = true := by
  decide +kernel
def t122509 : CertTree := (.conflictDup 4 6 8 10)
theorem t122509_ok : checkTreeNode 11 72 11 [1,7,0,5,10,3,0,2,4,9] [] [] t122509 = true := by
  decide +kernel
def t122508 : CertTree := (.conflictDup 2 4 7 10)
theorem t122508_ok : checkTreeNode 11 72 11 [1,7,10,5,0,3,0,2,4,9] [] [] t122508 = true := by
  decide +kernel
def t122507 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122507_ok : checkTreeNode 11 72 11 [1,7,0,5,0,3,0,2,4,9] [10] [] t122507 = true := by
  decide +kernel
def t122506 : CertTree := (.conflictDup 5 7 7 10)
theorem t122506_ok : checkTreeNode 11 72 11 [1,0,9,0,4,3,10,2,6,5] [] [] t122506 = true := by
  decide +kernel
def t122505 : CertTree := (.advance 8 10 t159061)
theorem t122505_ok : checkTreeNode 11 72 11 [1,0,9,10,4,3,0,2,6,5] [] [] t122505 = true := by
  dsimp only [t122505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159061_ok]
  decide +kernel
def t122504 : CertTree := (.conflictDup 0 2 8 10)
theorem t122504_ok : checkTreeNode 11 72 11 [1,10,9,0,4,3,0,2,6,5] [] [] t122504 = true := by
  decide +kernel
def t122503 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t122503_ok : checkTreeNode 11 72 11 [1,0,9,0,4,3,0,2,6,5] [10] [] t122503 = true := by
  decide +kernel
def t122502 : CertTree := (.advance 8 10 t159060)
theorem t122502_ok : checkTreeNode 11 72 11 [1,9,0,0,4,3,0,2,6,5] [] [] t122502 = true := by
  dsimp only [t122502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159060_ok]
  decide +kernel
def t122501 : CertTree := (.conflictDup 0 3 8 10)
theorem t122501_ok : checkTreeNode 11 72 11 [1,8,6,0,4,3,0,2,10,5] [] [] t122501 = true := by
  decide +kernel
def t122500 : CertTree := (.conflictDup 0 3 5 8)
theorem t122500_ok : checkTreeNode 11 72 11 [1,8,6,0,4,3,10,2,0,5] [] [] t122500 = true := by
  decide +kernel
def t122499 : CertTree := (.conflictDup 1 3 3 5)
theorem t122499_ok : checkTreeNode 11 72 11 [1,8,6,10,4,3,0,2,0,5] [] [] t122499 = true := by
  decide +kernel
def t122498 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t122498_ok : checkTreeNode 11 72 11 [1,8,6,0,4,3,0,2,0,5] [10] [] t122498 = true := by
  decide +kernel
def t122497 : CertTree := (.branch false t159057 [(3,t159058),(6,t159059)])
theorem t122497_ok : checkTreeNode 11 72 11 [1,8,5,0,4,3,0,2,10,6] [] [] t122497 = true := by
  dsimp only [t122497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159057_ok,t159058_ok,t159059_ok]
  decide +kernel
def t122496 : CertTree := (.conflictDup 1 3 5 7)
theorem t122496_ok : checkTreeNode 11 72 11 [1,8,5,0,4,3,10,2,0,6] [] [] t122496 = true := by
  decide +kernel
def t122495 : CertTree := (.conflictDup 0 3 3 5)
theorem t122495_ok : checkTreeNode 11 72 11 [1,8,5,10,4,3,0,2,0,6] [] [] t122495 = true := by
  decide +kernel
def t122494 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t122494_ok : checkTreeNode 11 72 11 [1,8,5,0,4,3,0,2,0,6] [10] [] t122494 = true := by
  decide +kernel
def t83860 : CertTree := (.advance 4 6 t122529)
theorem t83860_ok : checkTreeNode 11 72 10 [1,0,0,8,7,3,0,2,4,5] [] [] t83860 = true := by
  dsimp only [t83860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122529_ok]
  decide +kernel
def t83859 : CertTree := (.advance 4 6 t122528)
theorem t83859_ok : checkTreeNode 11 72 10 [1,0,8,0,7,3,0,2,4,5] [] [] t83859 = true := by
  dsimp only [t83859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122528_ok]
  decide +kernel
def t83858 : CertTree := (.branch false t122524 [(1,t122525),(4,t122526),(6,t122527)])
theorem t83858_ok : checkTreeNode 11 72 10 [1,0,8,7,0,3,0,2,4,5] [] [] t83858 = true := by
  dsimp only [t83858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122524_ok,t122525_ok,t122526_ok,t122527_ok]
  decide +kernel
def t83857 : CertTree := (.branch false t122520 [(1,t122521),(4,t122522),(6,t122523)])
theorem t83857_ok : checkTreeNode 11 72 10 [1,0,7,8,0,3,0,2,4,5] [] [] t83857 = true := by
  dsimp only [t83857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122520_ok,t122521_ok,t122522_ok,t122523_ok]
  decide +kernel
def t83856 : CertTree := (.branch false t122515 [(2,t122516),(3,t122517),(4,t122518),(6,t122519)])
theorem t83856_ok : checkTreeNode 11 72 10 [1,7,0,0,0,3,0,2,4,5] [] [] t83856 = true := by
  dsimp only [t83856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122515_ok,t122516_ok,t122517_ok,t122518_ok,t122519_ok]
  decide +kernel
def t83855 : CertTree := (.branch false t122511 [(2,t122512),(4,t122513),(6,t122514)])
theorem t83855_ok : checkTreeNode 11 72 10 [1,8,0,5,0,3,0,2,4,7] [] [] t83855 = true := by
  dsimp only [t83855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122511_ok,t122512_ok,t122513_ok,t122514_ok]
  decide +kernel
def t83854 : CertTree := (.branch false t122507 [(2,t122508),(4,t122509),(6,t122510)])
theorem t83854_ok : checkTreeNode 11 72 10 [1,7,0,5,0,3,0,2,4,9] [] [] t83854 = true := by
  dsimp only [t83854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122507_ok,t122508_ok,t122509_ok,t122510_ok]
  decide +kernel
def t83853 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t83853_ok : checkTreeNode 11 72 10 [1,7,0,5,0,3,9,2,4,0] [] [] t83853 = true := by
  decide +kernel
def t83852 : CertTree := (.dual 9999 [(769,p 0xa94a48a520a94730939441c834618830c2),(769,p 0xa52818c6),(5385,p 0x5294)] [])
theorem t83852_ok : checkTreeNode 11 72 10 [1,7,0,5,9,3,0,2,4,0] [] [] t83852 = true := by
  decide +kernel
def t83851 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t83851_ok : checkTreeNode 11 72 10 [1,7,9,5,0,3,0,2,4,0] [] [] t83851 = true := by
  decide +kernel
def t83850 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t83850_ok : checkTreeNode 11 72 10 [1,7,0,5,0,3,0,2,4,0] [9] [] t83850 = true := by
  decide +kernel
def t83849 : CertTree := (.conflictDup 5 7 8 10)
theorem t83849_ok : checkTreeNode 11 72 10 [1,0,5,0,7,3,9,2,4,8] [] [] t83849 = true := by
  decide +kernel
def t83848 : CertTree := (.conflictDup 2 4 7 10)
theorem t83848_ok : checkTreeNode 11 72 10 [1,0,5,9,7,3,0,2,4,8] [] [] t83848 = true := by
  decide +kernel
def t83847 : CertTree := (.conflictDup 1 3 7 10)
theorem t83847_ok : checkTreeNode 11 72 10 [1,9,5,0,7,3,0,2,4,8] [] [] t83847 = true := by
  decide +kernel
def t83846 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t83846_ok : checkTreeNode 11 72 10 [1,0,5,0,7,3,0,2,4,8] [9] [] t83846 = true := by
  decide +kernel
def t83845 : CertTree := (.conflictDup 6 8 8 10)
theorem t83845_ok : checkTreeNode 11 72 10 [1,0,0,0,4,3,9,2,6,5] [] [] t83845 = true := by
  decide +kernel
def t83844 : CertTree := (.conflictDup 3 5 7 10)
theorem t83844_ok : checkTreeNode 11 72 10 [1,0,0,9,4,3,0,2,6,5] [] [] t83844 = true := by
  decide +kernel
def t83843 : CertTree := (.branch false t122503 [(1,t122504),(3,t122505),(6,t122506)])
theorem t83843_ok : checkTreeNode 11 72 10 [1,0,9,0,4,3,0,2,6,5] [] [] t83843 = true := by
  dsimp only [t83843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122503_ok,t122504_ok,t122505_ok,t122506_ok]
  decide +kernel
def t83842 : CertTree := (.advance 0 2 t122502)
theorem t83842_ok : checkTreeNode 11 72 10 [1,9,0,0,4,3,0,2,6,5] [] [] t83842 = true := by
  dsimp only [t83842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122502_ok]
  decide +kernel
def t83841 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t83841_ok : checkTreeNode 11 72 10 [1,0,0,0,4,3,0,2,6,5] [9] [] t83841 = true := by
  decide +kernel
def t83840 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t83840_ok : checkTreeNode 11 72 10 [1,0,6,0,4,3,9,2,8,5] [] [] t83840 = true := by
  decide +kernel
def t83839 : CertTree := (.conflictDup 3 5 8 10)
theorem t83839_ok : checkTreeNode 11 72 10 [1,0,6,9,4,3,0,2,8,5] [] [] t83839 = true := by
  decide +kernel
def t83838 : CertTree := (.conflictDup 1 3 7 10)
theorem t83838_ok : checkTreeNode 11 72 10 [1,9,6,0,4,3,0,2,8,5] [] [] t83838 = true := by
  decide +kernel
def t83837 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t83837_ok : checkTreeNode 11 72 10 [1,0,6,0,4,3,0,2,8,5] [9] [] t83837 = true := by
  decide +kernel
def t83836 : CertTree := (.branch false t122498 [(3,t122499),(6,t122500),(8,t122501)])
theorem t83836_ok : checkTreeNode 11 72 10 [1,8,6,0,4,3,0,2,0,5] [] [] t83836 = true := by
  dsimp only [t83836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122498_ok,t122499_ok,t122500_ok,t122501_ok]
  decide +kernel
def t83835 : CertTree := (.conflictDup 5 8 8 10)
theorem t83835_ok : checkTreeNode 11 72 10 [1,0,5,0,4,3,9,2,8,6] [] [] t83835 = true := by
  decide +kernel
def t83834 : CertTree := (.conflictDup 2 4 8 10)
theorem t83834_ok : checkTreeNode 11 72 10 [1,0,5,9,4,3,0,2,8,6] [] [] t83834 = true := by
  decide +kernel
def t83833 : CertTree := (.conflictDup 1 3 8 10)
theorem t83833_ok : checkTreeNode 11 72 10 [1,9,5,0,4,3,0,2,8,6] [] [] t83833 = true := by
  decide +kernel
def t83832 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t83832_ok : checkTreeNode 11 72 10 [1,0,5,0,4,3,0,2,8,6] [9] [] t83832 = true := by
  decide +kernel
def t83831 : CertTree := (.branch false t122494 [(3,t122495),(6,t122496),(8,t122497)])
theorem t83831_ok : checkTreeNode 11 72 10 [1,8,5,0,4,3,0,2,0,6] [] [] t83831 = true := by
  dsimp only [t83831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122494_ok,t122495_ok,t122496_ok,t122497_ok]
  decide +kernel
def t49828 : CertTree := (.conflictDup 5 7 7 10)
theorem t49828_ok : checkTreeNode 11 72 9 [1,0,0,0,7,3,8,2,4,5] [] [] t49828 = true := by
  decide +kernel
def t49827 : CertTree := (.advance 8 10 t83860)
theorem t49827_ok : checkTreeNode 11 72 9 [1,0,0,8,7,3,0,2,4,5] [] [] t49827 = true := by
  dsimp only [t49827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83860_ok]
  decide +kernel
def t49826 : CertTree := (.advance 8 10 t83859)
theorem t49826_ok : checkTreeNode 11 72 9 [1,0,8,0,7,3,0,2,4,5] [] [] t49826 = true := by
  dsimp only [t49826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83859_ok]
  decide +kernel
def t49825 : CertTree := (.conflictDup 0 2 8 10)
theorem t49825_ok : checkTreeNode 11 72 9 [1,8,0,0,7,3,0,2,4,5] [] [] t49825 = true := by
  decide +kernel
def t49824 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t49824_ok : checkTreeNode 11 72 9 [1,0,0,0,7,3,0,2,4,5] [8] [] t49824 = true := by
  decide +kernel
def t49823 : CertTree := (.conflictDup 5 7 7 10)
theorem t49823_ok : checkTreeNode 11 72 9 [1,0,0,7,0,3,8,2,4,5] [] [] t49823 = true := by
  decide +kernel
def t49822 : CertTree := (.conflictDup 4 6 7 10)
theorem t49822_ok : checkTreeNode 11 72 9 [1,0,0,7,8,3,0,2,4,5] [] [] t49822 = true := by
  decide +kernel
def t49821 : CertTree := (.advance 8 10 t83858)
theorem t49821_ok : checkTreeNode 11 72 9 [1,0,8,7,0,3,0,2,4,5] [] [] t49821 = true := by
  dsimp only [t49821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83858_ok]
  decide +kernel
def t49820 : CertTree := (.conflictDup 0 2 8 10)
theorem t49820_ok : checkTreeNode 11 72 9 [1,8,0,7,0,3,0,2,4,5] [] [] t49820 = true := by
  decide +kernel
def t49819 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t49819_ok : checkTreeNode 11 72 9 [1,0,0,7,0,3,0,2,4,5] [8] [] t49819 = true := by
  decide +kernel
def t49818 : CertTree := (.conflictDup 5 7 7 10)
theorem t49818_ok : checkTreeNode 11 72 9 [1,0,7,0,0,3,8,2,4,5] [] [] t49818 = true := by
  decide +kernel
def t49817 : CertTree := (.conflictDup 4 6 7 10)
theorem t49817_ok : checkTreeNode 11 72 9 [1,0,7,0,8,3,0,2,4,5] [] [] t49817 = true := by
  decide +kernel
def t49816 : CertTree := (.advance 8 10 t83857)
theorem t49816_ok : checkTreeNode 11 72 9 [1,0,7,8,0,3,0,2,4,5] [] [] t49816 = true := by
  dsimp only [t49816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83857_ok]
  decide +kernel
def t49815 : CertTree := (.conflictDup 0 2 8 10)
theorem t49815_ok : checkTreeNode 11 72 9 [1,8,7,0,0,3,0,2,4,5] [] [] t49815 = true := by
  decide +kernel
def t49814 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t49814_ok : checkTreeNode 11 72 9 [1,0,7,0,0,3,0,2,4,5] [8] [] t49814 = true := by
  decide +kernel
def t49813 : CertTree := (.advance 8 10 t83856)
theorem t49813_ok : checkTreeNode 11 72 9 [1,7,0,0,0,3,0,2,4,5] [] [] t49813 = true := by
  dsimp only [t49813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83856_ok]
  decide +kernel
def t49812 : CertTree := (.conflictDup 5 7 8 10)
theorem t49812_ok : checkTreeNode 11 72 9 [1,0,0,5,0,3,8,2,4,7] [] [] t49812 = true := by
  decide +kernel
def t49811 : CertTree := (.conflictDup 4 6 8 10)
theorem t49811_ok : checkTreeNode 11 72 9 [1,0,0,5,8,3,0,2,4,7] [] [] t49811 = true := by
  decide +kernel
def t49810 : CertTree := (.conflictDup 2 4 7 10)
theorem t49810_ok : checkTreeNode 11 72 9 [1,0,8,5,0,3,0,2,4,7] [] [] t49810 = true := by
  decide +kernel
def t49809 : CertTree := (.advance 0 2 t83855)
theorem t49809_ok : checkTreeNode 11 72 9 [1,8,0,5,0,3,0,2,4,7] [] [] t49809 = true := by
  dsimp only [t49809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83855_ok]
  decide +kernel
def t49808 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t49808_ok : checkTreeNode 11 72 9 [1,0,0,5,0,3,0,2,4,7] [8] [] t49808 = true := by
  decide +kernel
def t49807 : CertTree := (.branch false t83850 [(2,t83851),(4,t83852),(6,t83853),(9,t83854)])
theorem t49807_ok : checkTreeNode 11 72 9 [1,7,0,5,0,3,0,2,4,0] [] [] t49807 = true := by
  dsimp only [t49807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83850_ok,t83851_ok,t83852_ok,t83853_ok,t83854_ok]
  decide +kernel
def t49806 : CertTree := (.conflictDup 5 7 8 10)
theorem t49806_ok : checkTreeNode 11 72 9 [1,0,5,0,0,3,8,2,4,7] [] [] t49806 = true := by
  decide +kernel
def t49805 : CertTree := (.conflictDup 4 6 8 10)
theorem t49805_ok : checkTreeNode 11 72 9 [1,0,5,0,8,3,0,2,4,7] [] [] t49805 = true := by
  decide +kernel
def t49804 : CertTree := (.conflictDup 2 4 7 10)
theorem t49804_ok : checkTreeNode 11 72 9 [1,0,5,8,0,3,0,2,4,7] [] [] t49804 = true := by
  decide +kernel
def t49803 : CertTree := (.conflictDup 1 3 7 10)
theorem t49803_ok : checkTreeNode 11 72 9 [1,8,5,0,0,3,0,2,4,7] [] [] t49803 = true := by
  decide +kernel
def t49802 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t49802_ok : checkTreeNode 11 72 9 [1,0,5,0,0,3,0,2,4,7] [8] [] t49802 = true := by
  decide +kernel
def t49801 : CertTree := (.branch false t83846 [(1,t83847),(3,t83848),(6,t83849)])
theorem t49801_ok : checkTreeNode 11 72 9 [1,0,5,0,7,3,0,2,4,8] [] [] t49801 = true := by
  dsimp only [t49801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83846_ok,t83847_ok,t83848_ok,t83849_ok]
  decide +kernel
def t49800 : CertTree := (.conflictDup 4 6 6 8)
theorem t49800_ok : checkTreeNode 11 72 9 [1,0,5,0,7,3,8,2,4,0] [] [] t49800 = true := by
  decide +kernel
def t49799 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e6122082),(834,p 0x15294914a41320e6122082)] [])
theorem t49799_ok : checkTreeNode 11 72 9 [1,0,5,8,7,3,0,2,4,0] [] [] t49799 = true := by
  decide +kernel
def t49798 : CertTree := (.dual 8 [(1,p 0xa94a48a520992730839468c41842082102),(5,p 0x5294)] [])
theorem t49798_ok : checkTreeNode 11 72 9 [1,8,5,0,7,3,0,2,4,0] [] [] t49798 = true := by
  decide +kernel
def t49797 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t49797_ok : checkTreeNode 11 72 9 [1,0,5,0,7,3,0,2,4,0] [8] [] t49797 = true := by
  decide +kernel
def t49796 : CertTree := (.branch false t83841 [(1,t83842),(2,t83843),(3,t83844),(6,t83845)])
theorem t49796_ok : checkTreeNode 11 72 9 [1,0,0,0,4,3,0,2,6,5] [] [] t49796 = true := by
  dsimp only [t49796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83841_ok,t83842_ok,t83843_ok,t83844_ok,t83845_ok]
  decide +kernel
def t49795 : CertTree := (.branch false t83837 [(1,t83838),(3,t83839),(6,t83840)])
theorem t49795_ok : checkTreeNode 11 72 9 [1,0,6,0,4,3,0,2,8,5] [] [] t49795 = true := by
  dsimp only [t49795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83837_ok,t83838_ok,t83839_ok,t83840_ok]
  decide +kernel
def t49794 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t49794_ok : checkTreeNode 11 72 9 [1,0,6,0,4,3,8,2,0,5] [] [] t49794 = true := by
  decide +kernel
def t49793 : CertTree := (.dual 16 [(1,p 0x1529282241cc20e5122082),(2,p 0x1529282241cc1ce50e1882),(1,p 0x1529280a1082)] [])
theorem t49793_ok : checkTreeNode 11 72 9 [1,0,6,8,4,3,0,2,0,5] [] [] t49793 = true := by
  decide +kernel
def t49792 : CertTree := (.advance 0 2 t83836)
theorem t49792_ok : checkTreeNode 11 72 9 [1,8,6,0,4,3,0,2,0,5] [] [] t49792 = true := by
  dsimp only [t49792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83836_ok]
  decide +kernel
def t49791 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t49791_ok : checkTreeNode 11 72 9 [1,0,6,0,4,3,0,2,0,5] [8] [] t49791 = true := by
  decide +kernel
def t49790 : CertTree := (.branch false t83832 [(1,t83833),(3,t83834),(6,t83835)])
theorem t49790_ok : checkTreeNode 11 72 9 [1,0,5,0,4,3,0,2,8,6] [] [] t49790 = true := by
  dsimp only [t49790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83832_ok,t83833_ok,t83834_ok,t83835_ok]
  decide +kernel
def t49789 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t49789_ok : checkTreeNode 11 72 9 [1,0,5,0,4,3,8,2,0,6] [] [] t49789 = true := by
  decide +kernel
def t49788 : CertTree := (.dual 16 [(1,p 0x1529282241cc20e5122082),(2,p 0x1529282241cc1ce50e1882),(1,p 0x1529280a1082)] [])
theorem t49788_ok : checkTreeNode 11 72 9 [1,0,5,8,4,3,0,2,0,6] [] [] t49788 = true := by
  decide +kernel
def t49787 : CertTree := (.advance 0 2 t83831)
theorem t49787_ok : checkTreeNode 11 72 9 [1,8,5,0,4,3,0,2,0,6] [] [] t49787 = true := by
  dsimp only [t49787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83831_ok]
  decide +kernel
def t49786 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t49786_ok : checkTreeNode 11 72 9 [1,0,5,0,4,3,0,2,0,6] [8] [] t49786 = true := by
  decide +kernel
def t25419 : CertTree := (.conflictDup 6 8 8 10)
theorem t25419_ok : checkTreeNode 11 72 8 [1,0,0,0,0,3,7,2,4,5] [] [] t25419 = true := by
  decide +kernel
def t25418 : CertTree := (.branch false t49824 [(1,t49825),(2,t49826),(3,t49827),(6,t49828)])
theorem t25418_ok : checkTreeNode 11 72 8 [1,0,0,0,7,3,0,2,4,5] [] [] t25418 = true := by
  dsimp only [t25418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49824_ok,t49825_ok,t49826_ok,t49827_ok,t49828_ok]
  decide +kernel
def t25417 : CertTree := (.branch false t49819 [(1,t49820),(2,t49821),(4,t49822),(6,t49823)])
theorem t25417_ok : checkTreeNode 11 72 8 [1,0,0,7,0,3,0,2,4,5] [] [] t25417 = true := by
  dsimp only [t25417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49819_ok,t49820_ok,t49821_ok,t49822_ok,t49823_ok]
  decide +kernel
def t25416 : CertTree := (.branch false t49814 [(1,t49815),(3,t49816),(4,t49817),(6,t49818)])
theorem t25416_ok : checkTreeNode 11 72 8 [1,0,7,0,0,3,0,2,4,5] [] [] t25416 = true := by
  dsimp only [t25416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49814_ok,t49815_ok,t49816_ok,t49817_ok,t49818_ok]
  decide +kernel
def t25415 : CertTree := (.advance 0 2 t49813)
theorem t25415_ok : checkTreeNode 11 72 8 [1,7,0,0,0,3,0,2,4,5] [] [] t25415 = true := by
  dsimp only [t25415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49813_ok]
  decide +kernel
def t25414 : CertTree := (.dual 30 [(1,p 0x54a39889e6962882),(2,p 0x54839879a5922082),(2,p 0x3c739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t25414_ok : checkTreeNode 11 72 8 [1,0,0,0,0,3,0,2,4,5] [7] [] t25414 = true := by
  decide +kernel
def t25413 : CertTree := (.dual 9998 [(172,p 0x2a51cc28e52269a3082),(690,p 0x2a51cc24e51a6922082),(2069,p 0x1238a1082),(345,p 0x18c6)] [])
theorem t25413_ok : checkTreeNode 11 72 8 [1,0,0,0,5,3,0,2,4,7] [] [] t25413 = true := by
  decide +kernel
def t25412 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e29461e6962882),(2,p 0x54a524529029471a5922082),(2,p 0x2a529229481638e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t25412_ok : checkTreeNode 11 72 8 [1,0,0,0,5,3,7,2,4,0] [] [] t25412 = true := by
  decide +kernel
def t25411 : CertTree := (.dual 10004 [(667,p 0x15294914a41528e612728939069a3082),(666,p 0x15294914a40739c48a1082),(334,p 0xa94a48a52048a1082),(666,p 0x1529490a1082)] [])
theorem t25411_ok : checkTreeNode 11 72 8 [1,0,0,7,5,3,0,2,4,0] [] [] t25411 = true := by
  decide +kernel
def t25410 : CertTree := (.dual 10 [(1,p 0x15294914a41524e612728d1883162882),(1,p 0x294a0a1082),(5,p 0x5294)] [])
theorem t25410_ok : checkTreeNode 11 72 8 [1,0,7,0,5,3,0,2,4,0] [] [] t25410 = true := by
  decide +kernel
def t25409 : CertTree := (.conflictDup 0 2 4 6)
theorem t25409_ok : checkTreeNode 11 72 8 [1,7,0,0,5,3,0,2,4,0] [] [] t25409 = true := by
  decide +kernel
def t25408 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc20e51e6962882),(2,p 0x2a529229482a41cc1ce51a5922082),(2,p 0x15294914a40f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t25408_ok : checkTreeNode 11 72 8 [1,0,0,0,5,3,0,2,4,0] [7] [] t25408 = true := by
  decide +kernel
def t25407 : CertTree := (.branch false t49808 [(1,t49809),(2,t49810),(4,t49811),(6,t49812)])
theorem t25407_ok : checkTreeNode 11 72 8 [1,0,0,5,0,3,0,2,4,7] [] [] t25407 = true := by
  dsimp only [t25407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49808_ok,t49809_ok,t49810_ok,t49811_ok,t49812_ok]
  decide +kernel
def t25406 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t25406_ok : checkTreeNode 11 72 8 [1,0,0,5,0,3,7,2,4,0] [] [] t25406 = true := by
  decide +kernel
def t25405 : CertTree := (.dual 10004 [(667,p 0x15294914a41528e612728939069a3082),(666,p 0x15294914a40739c48a1082),(334,p 0xa94a48a52048a1082),(666,p 0x1529490a1082)] [])
theorem t25405_ok : checkTreeNode 11 72 8 [1,0,0,5,7,3,0,2,4,0] [] [] t25405 = true := by
  decide +kernel
def t25404 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t25404_ok : checkTreeNode 11 72 8 [1,0,7,5,0,3,0,2,4,0] [] [] t25404 = true := by
  decide +kernel
def t25403 : CertTree := (.advance 0 2 t49807)
theorem t25403_ok : checkTreeNode 11 72 8 [1,7,0,5,0,3,0,2,4,0] [] [] t25403 = true := by
  dsimp only [t25403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49807_ok]
  decide +kernel
def t25402 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t25402_ok : checkTreeNode 11 72 8 [1,0,0,5,0,3,0,2,4,0] [7] [] t25402 = true := by
  decide +kernel
def t25401 : CertTree := (.branch false t49802 [(1,t49803),(3,t49804),(4,t49805),(6,t49806)])
theorem t25401_ok : checkTreeNode 11 72 8 [1,0,5,0,0,3,0,2,4,7] [] [] t25401 = true := by
  dsimp only [t25401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49802_ok,t49803_ok,t49804_ok,t49805_ok,t49806_ok]
  decide +kernel
def t25400 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t25400_ok : checkTreeNode 11 72 8 [1,0,5,0,0,3,7,2,4,0] [] [] t25400 = true := by
  decide +kernel
def t25399 : CertTree := (.branch false t49797 [(1,t49798),(3,t49799),(6,t49800),(9,t49801)])
theorem t25399_ok : checkTreeNode 11 72 8 [1,0,5,0,7,3,0,2,4,0] [] [] t25399 = true := by
  dsimp only [t25399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49797_ok,t49798_ok,t49799_ok,t49800_ok,t49801_ok]
  decide +kernel
def t25398 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t25398_ok : checkTreeNode 11 72 8 [1,0,5,7,0,3,0,2,4,0] [] [] t25398 = true := by
  decide +kernel
def t25397 : CertTree := (.dual 10002 [(556,p 0x15294914a41324e62268c41842082102),(1388,p 0x54a52452904473986922106),(1389,p 0x15294914a40739c6922106)] [])
theorem t25397_ok : checkTreeNode 11 72 8 [1,7,5,0,0,3,0,2,4,0] [] [] t25397 = true := by
  decide +kernel
def t25396 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t25396_ok : checkTreeNode 11 72 8 [1,0,5,0,0,3,0,2,4,0] [7] [] t25396 = true := by
  decide +kernel
def t25395 : CertTree := (.advance 7 9 t49796)
theorem t25395_ok : checkTreeNode 11 72 8 [1,0,0,0,4,3,0,2,6,5] [] [] t25395 = true := by
  dsimp only [t25395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49796_ok]
  decide +kernel
def t25394 : CertTree := (.branch false t49791 [(1,t49792),(3,t49793),(6,t49794),(8,t49795)])
theorem t25394_ok : checkTreeNode 11 72 8 [1,0,6,0,4,3,0,2,0,5] [] [] t25394 = true := by
  dsimp only [t25394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49791_ok,t49792_ok,t49793_ok,t49794_ok,t49795_ok]
  decide +kernel
def t25393 : CertTree := (.branch false t49786 [(1,t49787),(3,t49788),(6,t49789),(8,t49790)])
theorem t25393_ok : checkTreeNode 11 72 8 [1,0,5,0,4,3,0,2,0,6] [] [] t25393 = true := by
  dsimp only [t25393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49786_ok,t49787_ok,t49788_ok,t49789_ok,t49790_ok]
  decide +kernel
def t10305 : CertTree := (.branch false t25414 [(1,t25415),(2,t25416),(3,t25417),(4,t25418),(6,t25419)])
theorem t10305_ok : checkTreeNode 11 72 7 [1,0,0,0,0,3,0,2,4,5] [] [] t10305 = true := by
  dsimp only [t10305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25414_ok,t25415_ok,t25416_ok,t25417_ok,t25418_ok,t25419_ok]
  decide +kernel
def t10304 : CertTree := (.branch false t25408 [(1,t25409),(2,t25410),(3,t25411),(6,t25412),(9,t25413)])
theorem t10304_ok : checkTreeNode 11 72 7 [1,0,0,0,5,3,0,2,4,0] [] [] t10304 = true := by
  dsimp only [t10304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25408_ok,t25409_ok,t25410_ok,t25411_ok,t25412_ok,t25413_ok]
  decide +kernel
def t10303 : CertTree := (.branch false t25402 [(1,t25403),(2,t25404),(4,t25405),(6,t25406),(9,t25407)])
theorem t10303_ok : checkTreeNode 11 72 7 [1,0,0,5,0,3,0,2,4,0] [] [] t10303 = true := by
  dsimp only [t10303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25402_ok,t25403_ok,t25404_ok,t25405_ok,t25406_ok,t25407_ok]
  decide +kernel
def t10302 : CertTree := (.branch false t25396 [(1,t25397),(3,t25398),(4,t25399),(6,t25400),(9,t25401)])
theorem t10302_ok : checkTreeNode 11 72 7 [1,0,5,0,0,3,0,2,4,0] [] [] t10302 = true := by
  dsimp only [t10302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25396_ok,t25397_ok,t25398_ok,t25399_ok,t25400_ok,t25401_ok]
  decide +kernel
def t10301 : CertTree := (.advance 4 6 t25395)
theorem t10301_ok : checkTreeNode 11 72 7 [1,0,0,0,4,3,0,2,6,5] [] [] t10301 = true := by
  dsimp only [t10301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25395_ok]
  decide +kernel
def t10300 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t10300_ok : checkTreeNode 11 72 7 [1,0,0,0,4,3,6,2,0,5] [] [] t10300 = true := by
  decide +kernel
def t10299 : CertTree := (.dual 9999 [(769,p 0xa94941528e612728839069a3082),(769,p 0x5494a038a1082),(193,p 0x1525280a1082),(192,p 0x25290a1082)] [])
theorem t10299_ok : checkTreeNode 11 72 7 [1,0,0,6,4,3,0,2,0,5] [] [] t10299 = true := by
  decide +kernel
def t10298 : CertTree := (.advance 4 6 t25394)
theorem t10298_ok : checkTreeNode 11 72 7 [1,0,6,0,4,3,0,2,0,5] [] [] t10298 = true := by
  dsimp only [t10298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25394_ok]
  decide +kernel
def t10297 : CertTree := (.conflictDup 0 2 4 6)
theorem t10297_ok : checkTreeNode 11 72 7 [1,6,0,0,4,3,0,2,0,5] [] [] t10297 = true := by
  decide +kernel
def t10296 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t10296_ok : checkTreeNode 11 72 7 [1,0,0,0,4,3,0,2,0,5] [6] [] t10296 = true := by
  decide +kernel
def t10295 : CertTree := (.advance 4 6 t25393)
theorem t10295_ok : checkTreeNode 11 72 7 [1,0,5,0,4,3,0,2,0,6] [] [] t10295 = true := by
  dsimp only [t10295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25393_ok]
  decide +kernel
def t10294 : CertTree := (.dual 8 [(1,p 0x15294914a41324e610728d1883122082),(1,p 0x294a0a1082),(4,p 0x5294)] [])
theorem t10294_ok : checkTreeNode 11 72 7 [1,0,5,0,4,3,0,2,6,0] [] [] t10294 = true := by
  decide +kernel
def t10293 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t10293_ok : checkTreeNode 11 72 7 [1,0,5,0,4,3,6,2,0,0] [] [] t10293 = true := by
  decide +kernel
def t10292 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t10292_ok : checkTreeNode 11 72 7 [1,0,5,6,4,3,0,2,0,0] [] [] t10292 = true := by
  decide +kernel
def t10291 : CertTree := (.conflictDup 0 2 4 6)
theorem t10291_ok : checkTreeNode 11 72 7 [1,6,5,0,4,3,0,2,0,0] [] [] t10291 = true := by
  decide +kernel
def t10290 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t10290_ok : checkTreeNode 11 72 7 [1,0,5,0,4,3,0,2,0,0] [6] [] t10290 = true := by
  decide +kernel
def t3247 : CertTree := (.advance 7 9 t10305)
theorem t3247_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,0,2,4,5] [] [] t3247 = true := by
  dsimp only [t3247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10305_ok]
  decide +kernel
def t3246 : CertTree := (.dual 30 [(1,p 0x2a5292294814a38a51889e6962882),(2,p 0x15294914a40a51c79a5922082),(2,p 0xa94a48a52069638e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t3246_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,5,2,4,0] [] [] t3246 = true := by
  decide +kernel
def t3245 : CertTree := (.advance 7 9 t10304)
theorem t3245_ok : checkTreeNode 11 72 6 [1,0,0,0,5,3,0,2,4,0] [] [] t3245 = true := by
  dsimp only [t3245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10304_ok]
  decide +kernel
def t3244 : CertTree := (.advance 7 9 t10303)
theorem t3244_ok : checkTreeNode 11 72 6 [1,0,0,5,0,3,0,2,4,0] [] [] t3244 = true := by
  dsimp only [t3244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10303_ok]
  decide +kernel
def t3243 : CertTree := (.advance 7 9 t10302)
theorem t3243_ok : checkTreeNode 11 72 6 [1,0,5,0,0,3,0,2,4,0] [] [] t3243 = true := by
  dsimp only [t3243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10302_ok]
  decide +kernel
def t3242 : CertTree := (.conflictDup 0 2 7 9)
theorem t3242_ok : checkTreeNode 11 72 6 [1,5,0,0,0,3,0,2,4,0] [] [] t3242 = true := by
  decide +kernel
def t3241 : CertTree := (.dual 30 [(1,p 0x54a524529054a39889e6962882),(2,p 0x54a524529054839879a5922082),(2,p 0x54a52452903c739869638e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t3241_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,0,2,4,0] [5] [] t3241 = true := by
  decide +kernel
def t3240 : CertTree := (.branch false t10296 [(1,t10297),(2,t10298),(3,t10299),(6,t10300),(8,t10301)])
theorem t3240_ok : checkTreeNode 11 72 6 [1,0,0,0,4,3,0,2,0,5] [] [] t3240 = true := by
  dsimp only [t3240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10296_ok,t10297_ok,t10298_ok,t10299_ok,t10300_ok,t10301_ok]
  decide +kernel
def t3239 : CertTree := (.conflictDup 4 6 7 9)
theorem t3239_ok : checkTreeNode 11 72 6 [1,0,0,0,4,3,0,2,5,0] [] [] t3239 = true := by
  decide +kernel
def t3238 : CertTree := (.conflictDup 4 6 6 8)
theorem t3238_ok : checkTreeNode 11 72 6 [1,0,0,0,4,3,5,2,0,0] [] [] t3238 = true := by
  decide +kernel
def t3237 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614728839069a3082),(1429,p 0x154c94a038a1082),(4286,p 0x5294)] [])
theorem t3237_ok : checkTreeNode 11 72 6 [1,0,0,5,4,3,0,2,0,0] [] [] t3237 = true := by
  decide +kernel
def t3236 : CertTree := (.branch false t10290 [(1,t10291),(3,t10292),(6,t10293),(8,t10294),(9,t10295)])
theorem t3236_ok : checkTreeNode 11 72 6 [1,0,5,0,4,3,0,2,0,0] [] [] t3236 = true := by
  dsimp only [t3236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10290_ok,t10291_ok,t10292_ok,t10293_ok,t10294_ok,t10295_ok]
  decide +kernel
def t3235 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614729134618830c2),(1429,p 0x154c94a018c6),(4286,p 0x5294)] [])
theorem t3235_ok : checkTreeNode 11 72 6 [1,5,0,0,4,3,0,2,0,0] [] [] t3235 = true := by
  decide +kernel
def t3234 : CertTree := (.dual 30 [(1,p 0x55529282a51cc20e51e6962882),(2,p 0x55529282a41cc1ce51a5922082),(2,p 0x2aa94940f1ce61638e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t3234_ok : checkTreeNode 11 72 6 [1,0,0,0,4,3,0,2,0,0] [5] [] t3234 = true := by
  decide +kernel
def t707 : CertTree := (.branch false t3241 [(1,t3242),(2,t3243),(3,t3244),(4,t3245),(6,t3246),(9,t3247)])
theorem t707_ok : checkTreeNode 11 72 5 [1,0,0,0,0,3,0,2,4,0] [] [] t707 = true := by
  dsimp only [t707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3241_ok,t3242_ok,t3243_ok,t3244_ok,t3245_ok,t3246_ok,t3247_ok]
  decide +kernel
def t706 : CertTree := (.dual 10000 [(227,p 0x555292814938a4988a26962882),(455,p 0x555292814938a4988a24922082),(227,p 0x555292814938a49889e4922082),(341,p 0x555292814938a49889a48e1882),(682,p 0x294a1238e1882)] [])
theorem t706_ok : checkTreeNode 11 72 5 [1,0,0,0,0,3,4,2,0,0] [] [] t706 = true := by
  decide +kernel
def t705 : CertTree := (.branch false t3234 [(1,t3235),(2,t3236),(3,t3237),(6,t3238),(8,t3239),(9,t3240)])
theorem t705_ok : checkTreeNode 11 72 5 [1,0,0,0,4,3,0,2,0,0] [] [] t705 = true := by
  dsimp only [t705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3234_ok,t3235_ok,t3236_ok,t3237_ok,t3238_ok,t3239_ok,t3240_ok]
  decide +kernel
end Pure11L72
