import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210496 : CertTree := (.conflictDup 2 4 8 10)
theorem t210496_ok : checkTreeNode 12 85 17 [1,3,10,11,8,12,6,9,16,5,2] [] [] t210496 = true := by
  decide +kernel
def t210495 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210495_ok : checkTreeNode 12 85 17 [1,3,10,11,8,12,6,9,0,5,2] [16] [] t210495 = true := by
  decide +kernel
def t210494 : CertTree := (.conflictDup 4 7 8 11)
theorem t210494_ok : checkTreeNode 12 85 17 [1,3,10,11,8,9,6,12,16,5,2] [] [] t210494 = true := by
  decide +kernel
def t210493 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210493_ok : checkTreeNode 12 85 17 [1,3,10,11,8,9,6,12,0,5,2] [16] [] t210493 = true := by
  decide +kernel
def t209069 : CertTree := (.branch false t210495 [(8,t210496)])
theorem t209069_ok : checkTreeNode 12 85 16 [1,3,10,11,8,12,6,9,0,5,2] [] [] t209069 = true := by
  dsimp only [t209069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210495_ok,t210496_ok]
  decide +kernel
def t209068 : CertTree := (.branch false t210493 [(8,t210494)])
theorem t209068_ok : checkTreeNode 12 85 16 [1,3,10,11,8,9,6,12,0,5,2] [] [] t209068 = true := by
  dsimp only [t209068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210493_ok,t210494_ok]
  decide +kernel
def t209067 : CertTree := (.conflictDup 2 5 7 11)
theorem t209067_ok : checkTreeNode 12 85 16 [1,3,9,15,8,10,6,11,14,5,2] [] [] t209067 = true := by
  decide +kernel
def t209066 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t209066_ok : checkTreeNode 12 85 16 [1,3,9,0,8,10,6,11,14,5,2] [15] [] t209066 = true := by
  decide +kernel
def t204647 : CertTree := (.advance 6 8 t209069)
theorem t204647_ok : checkTreeNode 12 85 15 [1,3,10,11,8,12,6,9,0,5,2] [] [] t204647 = true := by
  dsimp only [t204647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209069_ok]
  decide +kernel
def t204646 : CertTree := (.advance 5 7 t209068)
theorem t204646_ok : checkTreeNode 12 85 15 [1,3,10,11,8,9,6,12,0,5,2] [] [] t204646 = true := by
  dsimp only [t204646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209068_ok]
  decide +kernel
def t204645 : CertTree := (.conflictDup 4 6 8 10)
theorem t204645_ok : checkTreeNode 12 85 15 [1,3,9,0,8,11,6,10,14,5,2] [] [] t204645 = true := by
  decide +kernel
def t204644 : CertTree := (.conflictDup 0 4 5 8)
theorem t204644_ok : checkTreeNode 12 85 15 [1,3,9,14,8,11,6,10,0,5,2] [] [] t204644 = true := by
  decide +kernel
def t204643 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204643_ok : checkTreeNode 12 85 15 [1,3,9,0,8,11,6,10,0,5,2] [14] [] t204643 = true := by
  decide +kernel
def t204642 : CertTree := (.conflictDup 3 5 8 10)
theorem t204642_ok : checkTreeNode 12 85 15 [1,3,9,11,8,0,6,10,14,5,2] [] [] t204642 = true := by
  decide +kernel
def t204641 : CertTree := (.conflictDup 2 4 5 7)
theorem t204641_ok : checkTreeNode 12 85 15 [1,3,9,11,8,14,6,10,0,5,2] [] [] t204641 = true := by
  decide +kernel
def t204640 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t204640_ok : checkTreeNode 12 85 15 [1,3,9,11,8,0,6,10,0,5,2] [14] [] t204640 = true := by
  decide +kernel
def t204639 : CertTree := (.branch false t209066 [(3,t209067)])
theorem t204639_ok : checkTreeNode 12 85 15 [1,3,9,0,8,10,6,11,14,5,2] [] [] t204639 = true := by
  dsimp only [t204639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209066_ok,t209067_ok]
  decide +kernel
def t204638 : CertTree := (.conflictDup 0 4 5 8)
theorem t204638_ok : checkTreeNode 12 85 15 [1,3,9,14,8,10,6,11,0,5,2] [] [] t204638 = true := by
  decide +kernel
def t204637 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204637_ok : checkTreeNode 12 85 15 [1,3,9,0,8,10,6,11,0,5,2] [14] [] t204637 = true := by
  decide +kernel
def t204636 : CertTree := (.conflictDup 2 4 8 10)
theorem t204636_ok : checkTreeNode 12 85 15 [1,3,9,10,8,0,6,11,14,5,2] [] [] t204636 = true := by
  decide +kernel
def t204635 : CertTree := (.conflictDup 0 5 5 8)
theorem t204635_ok : checkTreeNode 12 85 15 [1,3,9,10,8,14,6,11,0,5,2] [] [] t204635 = true := by
  decide +kernel
def t204634 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t204634_ok : checkTreeNode 12 85 15 [1,3,9,10,8,0,6,11,0,5,2] [14] [] t204634 = true := by
  decide +kernel
def t193569 : CertTree := (.conflictDup 1 3 8 10)
theorem t193569_ok : checkTreeNode 12 85 14 [1,3,13,10,12,9,6,8,11,5,2] [] [] t193569 = true := by
  decide +kernel
def t193568 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t193568_ok : checkTreeNode 12 85 14 [1,3,0,10,12,9,6,8,11,5,2] [13] [] t193568 = true := by
  decide +kernel
def t193567 : CertTree := (.advance 0 3 t204647)
theorem t193567_ok : checkTreeNode 12 85 14 [1,3,10,11,8,12,6,9,0,5,2] [] [] t193567 = true := by
  dsimp only [t193567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204647_ok]
  decide +kernel
def t193566 : CertTree := (.advance 0 3 t204646)
theorem t193566_ok : checkTreeNode 12 85 14 [1,3,10,11,8,9,6,12,0,5,2] [] [] t193566 = true := by
  dsimp only [t193566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204646_ok]
  decide +kernel
def t193565 : CertTree := (.branch false t204643 [(3,t204644),(8,t204645)])
theorem t193565_ok : checkTreeNode 12 85 14 [1,3,9,0,8,11,6,10,0,5,2] [] [] t193565 = true := by
  dsimp only [t193565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204643_ok,t204644_ok,t204645_ok]
  decide +kernel
def t193564 : CertTree := (.branch false t204640 [(5,t204641),(8,t204642)])
theorem t193564_ok : checkTreeNode 12 85 14 [1,3,9,11,8,0,6,10,0,5,2] [] [] t193564 = true := by
  dsimp only [t193564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204640_ok,t204641_ok,t204642_ok]
  decide +kernel
def t193563 : CertTree := (.branch false t204637 [(3,t204638),(8,t204639)])
theorem t193563_ok : checkTreeNode 12 85 14 [1,3,9,0,8,10,6,11,0,5,2] [] [] t193563 = true := by
  dsimp only [t193563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204637_ok,t204638_ok,t204639_ok]
  decide +kernel
def t193562 : CertTree := (.branch false t204634 [(5,t204635),(8,t204636)])
theorem t193562_ok : checkTreeNode 12 85 14 [1,3,9,10,8,0,6,11,0,5,2] [] [] t193562 = true := by
  dsimp only [t193562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204634_ok,t204635_ok,t204636_ok]
  decide +kernel
def t171218 : CertTree := (.conflictDup 4 6 8 11)
theorem t171218_ok : checkTreeNode 12 85 13 [1,3,0,11,10,9,6,8,12,5,2] [] [] t171218 = true := by
  decide +kernel
def t171217 : CertTree := (.conflictDup 2 4 5 8)
theorem t171217_ok : checkTreeNode 12 85 13 [1,3,12,11,10,9,6,8,0,5,2] [] [] t171217 = true := by
  decide +kernel
def t171216 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171216_ok : checkTreeNode 12 85 13 [1,3,0,11,10,9,6,8,0,5,2] [12] [] t171216 = true := by
  decide +kernel
def t171215 : CertTree := (.branch false t193568 [(2,t193569)])
theorem t171215_ok : checkTreeNode 12 85 13 [1,3,0,10,12,9,6,8,11,5,2] [] [] t171215 = true := by
  dsimp only [t171215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193568_ok,t193569_ok]
  decide +kernel
def t171214 : CertTree := (.conflictDup 0 3 8 10)
theorem t171214_ok : checkTreeNode 12 85 13 [1,3,12,10,0,9,6,8,11,5,2] [] [] t171214 = true := by
  decide +kernel
def t171213 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171213_ok : checkTreeNode 12 85 13 [1,3,0,10,0,9,6,8,11,5,2] [12] [] t171213 = true := by
  decide +kernel
def t171212 : CertTree := (.conflictDup 4 6 7 9)
theorem t171212_ok : checkTreeNode 12 85 13 [1,3,0,10,11,9,6,8,12,5,2] [] [] t171212 = true := by
  decide +kernel
def t171211 : CertTree := (.conflictDup 1 3 5 7)
theorem t171211_ok : checkTreeNode 12 85 13 [1,3,12,10,11,9,6,8,0,5,2] [] [] t171211 = true := by
  decide +kernel
def t171210 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171210_ok : checkTreeNode 12 85 13 [1,3,0,10,11,9,6,8,0,5,2] [12] [] t171210 = true := by
  decide +kernel
def t171209 : CertTree := (.conflictDup 5 7 7 9)
theorem t171209_ok : checkTreeNode 12 85 13 [1,3,0,11,9,12,6,8,10,5,2] [] [] t171209 = true := by
  decide +kernel
def t171208 : CertTree := (.conflictDup 1 3 8 10)
theorem t171208_ok : checkTreeNode 12 85 13 [1,3,12,11,9,0,6,8,10,5,2] [] [] t171208 = true := by
  decide +kernel
def t171207 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171207_ok : checkTreeNode 12 85 13 [1,3,0,11,9,0,6,8,10,5,2] [12] [] t171207 = true := by
  decide +kernel
def t171206 : CertTree := (.conflictDup 4 6 8 11)
theorem t171206_ok : checkTreeNode 12 85 13 [1,3,0,11,9,10,6,8,12,5,2] [] [] t171206 = true := by
  decide +kernel
def t171205 : CertTree := (.conflictDup 0 3 5 7)
theorem t171205_ok : checkTreeNode 12 85 13 [1,3,12,11,9,10,6,8,0,5,2] [] [] t171205 = true := by
  decide +kernel
def t171204 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171204_ok : checkTreeNode 12 85 13 [1,3,0,11,9,10,6,8,0,5,2] [12] [] t171204 = true := by
  decide +kernel
def t171203 : CertTree := (.conflictDup 3 5 8 11)
theorem t171203_ok : checkTreeNode 12 85 13 [1,3,0,10,9,11,6,8,12,5,2] [] [] t171203 = true := by
  decide +kernel
def t171202 : CertTree := (.conflictDup 1 4 5 8)
theorem t171202_ok : checkTreeNode 12 85 13 [1,3,12,10,9,11,6,8,0,5,2] [] [] t171202 = true := by
  decide +kernel
def t171201 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171201_ok : checkTreeNode 12 85 13 [1,3,0,10,9,11,6,8,0,5,2] [12] [] t171201 = true := by
  decide +kernel
def t171200 : CertTree := (.conflictDup 4 6 7 10)
theorem t171200_ok : checkTreeNode 12 85 13 [1,3,0,9,11,12,6,8,10,5,2] [] [] t171200 = true := by
  decide +kernel
def t171199 : CertTree := (.conflictDup 1 3 8 10)
theorem t171199_ok : checkTreeNode 12 85 13 [1,3,12,9,11,0,6,8,10,5,2] [] [] t171199 = true := by
  decide +kernel
def t171198 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171198_ok : checkTreeNode 12 85 13 [1,3,0,9,11,0,6,8,10,5,2] [12] [] t171198 = true := by
  decide +kernel
def t171197 : CertTree := (.conflictDup 4 7 7 11)
theorem t171197_ok : checkTreeNode 12 85 13 [1,3,0,9,11,10,6,8,12,5,2] [] [] t171197 = true := by
  decide +kernel
def t171196 : CertTree := (.conflictDup 1 4 5 8)
theorem t171196_ok : checkTreeNode 12 85 13 [1,3,12,9,11,10,6,8,0,5,2] [] [] t171196 = true := by
  decide +kernel
def t171195 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171195_ok : checkTreeNode 12 85 13 [1,3,0,9,11,10,6,8,0,5,2] [12] [] t171195 = true := by
  decide +kernel
def t171194 : CertTree := (.conflictDup 3 5 8 11)
theorem t171194_ok : checkTreeNode 12 85 13 [1,3,0,9,10,11,6,8,12,5,2] [] [] t171194 = true := by
  decide +kernel
def t171193 : CertTree := (.conflictDup 0 4 5 8)
theorem t171193_ok : checkTreeNode 12 85 13 [1,3,12,9,10,11,6,8,0,5,2] [] [] t171193 = true := by
  decide +kernel
def t171192 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171192_ok : checkTreeNode 12 85 13 [1,3,0,9,10,11,6,8,0,5,2] [12] [] t171192 = true := by
  decide +kernel
def t171191 : CertTree := (.conflictDup 3 5 7 9)
theorem t171191_ok : checkTreeNode 12 85 13 [1,3,0,11,10,8,6,9,12,5,2] [] [] t171191 = true := by
  decide +kernel
def t171190 : CertTree := (.conflictDup 1 3 6 8)
theorem t171190_ok : checkTreeNode 12 85 13 [1,3,12,11,10,8,6,9,0,5,2] [] [] t171190 = true := by
  decide +kernel
def t171189 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171189_ok : checkTreeNode 12 85 13 [1,3,0,11,10,8,6,9,0,5,2] [12] [] t171189 = true := by
  decide +kernel
def t171188 : CertTree := (.conflictDup 4 6 7 9)
theorem t171188_ok : checkTreeNode 12 85 13 [1,3,0,10,12,8,6,9,11,5,2] [] [] t171188 = true := by
  decide +kernel
def t171187 : CertTree := (.conflictDup 0 3 8 10)
theorem t171187_ok : checkTreeNode 12 85 13 [1,3,12,10,0,8,6,9,11,5,2] [] [] t171187 = true := by
  decide +kernel
def t171186 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171186_ok : checkTreeNode 12 85 13 [1,3,0,10,0,8,6,9,11,5,2] [12] [] t171186 = true := by
  decide +kernel
def t171185 : CertTree := (.conflictDup 4 6 8 11)
theorem t171185_ok : checkTreeNode 12 85 13 [1,3,0,10,11,8,6,9,12,5,2] [] [] t171185 = true := by
  decide +kernel
def t171184 : CertTree := (.conflictDup 1 3 6 8)
theorem t171184_ok : checkTreeNode 12 85 13 [1,3,12,10,11,8,6,9,0,5,2] [] [] t171184 = true := by
  decide +kernel
def t171183 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171183_ok : checkTreeNode 12 85 13 [1,3,0,10,11,8,6,9,0,5,2] [12] [] t171183 = true := by
  decide +kernel
def t171182 : CertTree := (.conflictDup 4 6 8 10)
theorem t171182_ok : checkTreeNode 12 85 13 [1,3,0,11,9,8,6,10,12,5,2] [] [] t171182 = true := by
  decide +kernel
def t171181 : CertTree := (.conflictDup 0 3 6 8)
theorem t171181_ok : checkTreeNode 12 85 13 [1,3,12,11,9,8,6,10,0,5,2] [] [] t171181 = true := by
  decide +kernel
def t171180 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171180_ok : checkTreeNode 12 85 13 [1,3,0,11,9,8,6,10,0,5,2] [12] [] t171180 = true := by
  decide +kernel
def t171179 : CertTree := (.conflictDup 6 8 8 11)
theorem t171179_ok : checkTreeNode 12 85 13 [1,3,0,10,9,8,6,12,11,5,2] [] [] t171179 = true := by
  decide +kernel
def t171178 : CertTree := (.conflictDup 0 3 8 10)
theorem t171178_ok : checkTreeNode 12 85 13 [1,3,12,10,9,8,6,0,11,5,2] [] [] t171178 = true := by
  decide +kernel
def t171177 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t171177_ok : checkTreeNode 12 85 13 [1,3,0,10,9,8,6,0,11,5,2] [12] [] t171177 = true := by
  decide +kernel
def t171176 : CertTree := (.conflictDup 3 6 6 9)
theorem t171176_ok : checkTreeNode 12 85 13 [1,3,0,9,11,8,6,12,10,5,2] [] [] t171176 = true := by
  decide +kernel
def t171175 : CertTree := (.conflictDup 1 3 8 10)
theorem t171175_ok : checkTreeNode 12 85 13 [1,3,12,9,11,8,6,0,10,5,2] [] [] t171175 = true := by
  decide +kernel
def t171174 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t171174_ok : checkTreeNode 12 85 13 [1,3,0,9,11,8,6,0,10,5,2] [12] [] t171174 = true := by
  decide +kernel
def t171173 : CertTree := (.conflictDup 4 6 8 11)
theorem t171173_ok : checkTreeNode 12 85 13 [1,3,0,9,11,8,6,10,12,5,2] [] [] t171173 = true := by
  decide +kernel
def t171172 : CertTree := (.conflictDup 0 3 6 8)
theorem t171172_ok : checkTreeNode 12 85 13 [1,3,12,9,11,8,6,10,0,5,2] [] [] t171172 = true := by
  decide +kernel
def t171171 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171171_ok : checkTreeNode 12 85 13 [1,3,0,9,11,8,6,10,0,5,2] [12] [] t171171 = true := by
  decide +kernel
def t171170 : CertTree := (.conflictDup 3 5 8 11)
theorem t171170_ok : checkTreeNode 12 85 13 [1,3,0,9,10,8,6,11,12,5,2] [] [] t171170 = true := by
  decide +kernel
def t171169 : CertTree := (.conflictDup 0 4 5 8)
theorem t171169_ok : checkTreeNode 12 85 13 [1,3,12,9,10,8,6,11,0,5,2] [] [] t171169 = true := by
  decide +kernel
def t171168 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171168_ok : checkTreeNode 12 85 13 [1,3,0,9,10,8,6,11,0,5,2] [12] [] t171168 = true := by
  decide +kernel
def t171167 : CertTree := (.conflictDup 4 6 7 9)
theorem t171167_ok : checkTreeNode 12 85 13 [1,3,0,10,8,12,6,11,9,5,2] [] [] t171167 = true := by
  decide +kernel
def t171166 : CertTree := (.conflictDup 0 3 8 11)
theorem t171166_ok : checkTreeNode 12 85 13 [1,3,12,10,8,0,6,11,9,5,2] [] [] t171166 = true := by
  decide +kernel
def t171165 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171165_ok : checkTreeNode 12 85 13 [1,3,0,10,8,0,6,11,9,5,2] [12] [] t171165 = true := by
  decide +kernel
def t171164 : CertTree := (.conflictDup 3 5 6 8)
theorem t171164_ok : checkTreeNode 12 85 13 [1,3,0,10,8,11,6,12,9,5,2] [] [] t171164 = true := by
  decide +kernel
def t171163 : CertTree := (.conflictDup 0 3 8 11)
theorem t171163_ok : checkTreeNode 12 85 13 [1,3,12,10,8,11,6,0,9,5,2] [] [] t171163 = true := by
  decide +kernel
def t171162 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t171162_ok : checkTreeNode 12 85 13 [1,3,0,10,8,11,6,0,9,5,2] [12] [] t171162 = true := by
  decide +kernel
def t171161 : CertTree := (.conflictDup 3 5 8 11)
theorem t171161_ok : checkTreeNode 12 85 13 [1,3,0,11,8,10,6,9,12,5,2] [] [] t171161 = true := by
  decide +kernel
def t171160 : CertTree := (.conflictDup 1 3 6 8)
theorem t171160_ok : checkTreeNode 12 85 13 [1,3,12,11,8,10,6,9,0,5,2] [] [] t171160 = true := by
  decide +kernel
def t171159 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171159_ok : checkTreeNode 12 85 13 [1,3,0,11,8,10,6,9,0,5,2] [12] [] t171159 = true := by
  decide +kernel
def t171158 : CertTree := (.conflictDup 4 6 8 11)
theorem t171158_ok : checkTreeNode 12 85 13 [1,3,0,10,8,11,6,9,12,5,2] [] [] t171158 = true := by
  decide +kernel
def t171157 : CertTree := (.conflictDup 1 3 6 8)
theorem t171157_ok : checkTreeNode 12 85 13 [1,3,12,10,8,11,6,9,0,5,2] [] [] t171157 = true := by
  decide +kernel
def t171156 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171156_ok : checkTreeNode 12 85 13 [1,3,0,10,8,11,6,9,0,5,2] [12] [] t171156 = true := by
  decide +kernel
def t171155 : CertTree := (.conflictDup 5 7 8 11)
theorem t171155_ok : checkTreeNode 12 85 13 [1,3,10,0,8,12,6,9,11,5,2] [] [] t171155 = true := by
  decide +kernel
def t171154 : CertTree := (.conflictDup 1 4 7 10)
theorem t171154_ok : checkTreeNode 12 85 13 [1,3,10,12,8,0,6,9,11,5,2] [] [] t171154 = true := by
  decide +kernel
def t171153 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t171153_ok : checkTreeNode 12 85 13 [1,3,10,0,8,0,6,9,11,5,2] [12] [] t171153 = true := by
  decide +kernel
def t171152 : CertTree := (.conflictDup 4 6 8 11)
theorem t171152_ok : checkTreeNode 12 85 13 [1,3,10,0,8,11,6,9,12,5,2] [] [] t171152 = true := by
  decide +kernel
def t171151 : CertTree := (.conflictDup 0 4 5 8)
theorem t171151_ok : checkTreeNode 12 85 13 [1,3,10,12,8,11,6,9,0,5,2] [] [] t171151 = true := by
  decide +kernel
def t171150 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t171150_ok : checkTreeNode 12 85 13 [1,3,10,0,8,11,6,9,0,5,2] [12] [] t171150 = true := by
  decide +kernel
def t171149 : CertTree := (.conflictDup 3 5 8 11)
theorem t171149_ok : checkTreeNode 12 85 13 [1,3,10,11,8,0,6,9,12,5,2] [] [] t171149 = true := by
  decide +kernel
def t171148 : CertTree := (.advance 1 3 t193567)
theorem t171148_ok : checkTreeNode 12 85 13 [1,3,10,11,8,12,6,9,0,5,2] [] [] t171148 = true := by
  dsimp only [t171148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193567_ok]
  decide +kernel
def t171147 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t171147_ok : checkTreeNode 12 85 13 [1,3,10,11,8,0,6,9,0,5,2] [12] [] t171147 = true := by
  decide +kernel
def t171146 : CertTree := (.conflictDup 3 5 8 11)
theorem t171146_ok : checkTreeNode 12 85 13 [1,3,0,11,8,9,6,10,12,5,2] [] [] t171146 = true := by
  decide +kernel
def t171145 : CertTree := (.conflictDup 0 3 6 8)
theorem t171145_ok : checkTreeNode 12 85 13 [1,3,12,11,8,9,6,10,0,5,2] [] [] t171145 = true := by
  decide +kernel
def t171144 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171144_ok : checkTreeNode 12 85 13 [1,3,0,11,8,9,6,10,0,5,2] [12] [] t171144 = true := by
  decide +kernel
def t171143 : CertTree := (.conflictDup 3 5 8 11)
theorem t171143_ok : checkTreeNode 12 85 13 [1,3,10,11,8,9,6,0,12,5,2] [] [] t171143 = true := by
  decide +kernel
def t171142 : CertTree := (.advance 1 3 t193566)
theorem t171142_ok : checkTreeNode 12 85 13 [1,3,10,11,8,9,6,12,0,5,2] [] [] t171142 = true := by
  dsimp only [t171142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193566_ok]
  decide +kernel
def t171141 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t171141_ok : checkTreeNode 12 85 13 [1,3,10,11,8,9,6,0,0,5,2] [12] [] t171141 = true := by
  decide +kernel
def t171140 : CertTree := (.conflictDup 3 5 8 10)
theorem t171140_ok : checkTreeNode 12 85 13 [1,3,11,9,8,0,6,10,12,5,2] [] [] t171140 = true := by
  decide +kernel
def t171139 : CertTree := (.conflictDup 2 5 5 8)
theorem t171139_ok : checkTreeNode 12 85 13 [1,3,11,9,8,12,6,10,0,5,2] [] [] t171139 = true := by
  decide +kernel
def t171138 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t171138_ok : checkTreeNode 12 85 13 [1,3,11,9,8,0,6,10,0,5,2] [12] [] t171138 = true := by
  decide +kernel
def t171137 : CertTree := (.conflictDup 6 8 8 11)
theorem t171137_ok : checkTreeNode 12 85 13 [1,3,10,9,8,0,6,12,11,5,2] [] [] t171137 = true := by
  decide +kernel
def t171136 : CertTree := (.conflictDup 5 7 8 11)
theorem t171136_ok : checkTreeNode 12 85 13 [1,3,10,9,8,12,6,0,11,5,2] [] [] t171136 = true := by
  decide +kernel
def t171135 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t171135_ok : checkTreeNode 12 85 13 [1,3,10,9,8,0,6,0,11,5,2] [12] [] t171135 = true := by
  decide +kernel
def t171134 : CertTree := (.advance 0 3 t193565)
theorem t171134_ok : checkTreeNode 12 85 13 [1,3,9,0,8,11,6,10,0,5,2] [] [] t171134 = true := by
  dsimp only [t171134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193565_ok]
  decide +kernel
def t171133 : CertTree := (.advance 0 3 t193564)
theorem t171133_ok : checkTreeNode 12 85 13 [1,3,9,11,8,0,6,10,0,5,2] [] [] t171133 = true := by
  dsimp only [t171133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193564_ok]
  decide +kernel
def t171132 : CertTree := (.advance 0 3 t193563)
theorem t171132_ok : checkTreeNode 12 85 13 [1,3,9,0,8,10,6,11,0,5,2] [] [] t171132 = true := by
  dsimp only [t171132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193563_ok]
  decide +kernel
def t171131 : CertTree := (.advance 0 3 t193562)
theorem t171131_ok : checkTreeNode 12 85 13 [1,3,9,10,8,0,6,11,0,5,2] [] [] t171131 = true := by
  dsimp only [t171131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193562_ok]
  decide +kernel
def t136312 : CertTree := (.conflictDup 4 6 7 9)
theorem t136312_ok : checkTreeNode 12 85 12 [1,3,0,0,10,9,6,8,11,5,2] [] [] t136312 = true := by
  decide +kernel
def t136311 : CertTree := (.branch false t171216 [(2,t171217),(8,t171218)])
theorem t136311_ok : checkTreeNode 12 85 12 [1,3,0,11,10,9,6,8,0,5,2] [] [] t136311 = true := by
  dsimp only [t136311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171216_ok,t171217_ok,t171218_ok]
  decide +kernel
def t136310 : CertTree := (.conflictDup 1 3 6 8)
theorem t136310_ok : checkTreeNode 12 85 12 [1,3,11,0,10,9,6,8,0,5,2] [] [] t136310 = true := by
  decide +kernel
def t136309 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t136309_ok : checkTreeNode 12 85 12 [1,3,0,0,10,9,6,8,0,5,2] [11] [] t136309 = true := by
  decide +kernel
def t136308 : CertTree := (.branch false t171213 [(2,t171214),(4,t171215)])
theorem t136308_ok : checkTreeNode 12 85 12 [1,3,0,10,0,9,6,8,11,5,2] [] [] t136308 = true := by
  dsimp only [t136308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171213_ok,t171214_ok,t171215_ok]
  decide +kernel
def t136307 : CertTree := (.branch false t171210 [(2,t171211),(8,t171212)])
theorem t136307_ok : checkTreeNode 12 85 12 [1,3,0,10,11,9,6,8,0,5,2] [] [] t136307 = true := by
  dsimp only [t136307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171210_ok,t171211_ok,t171212_ok]
  decide +kernel
def t136306 : CertTree := (.conflictDup 1 3 6 8)
theorem t136306_ok : checkTreeNode 12 85 12 [1,3,11,10,0,9,6,8,0,5,2] [] [] t136306 = true := by
  decide +kernel
def t136305 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t136305_ok : checkTreeNode 12 85 12 [1,3,0,10,0,9,6,8,0,5,2] [11] [] t136305 = true := by
  decide +kernel
def t136304 : CertTree := (.conflictDup 5 7 8 11)
theorem t136304_ok : checkTreeNode 12 85 12 [1,3,0,0,9,11,6,8,10,5,2] [] [] t136304 = true := by
  decide +kernel
def t136303 : CertTree := (.branch false t171207 [(2,t171208),(5,t171209)])
theorem t136303_ok : checkTreeNode 12 85 12 [1,3,0,11,9,0,6,8,10,5,2] [] [] t136303 = true := by
  dsimp only [t136303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171207_ok,t171208_ok,t171209_ok]
  decide +kernel
def t136302 : CertTree := (.conflictDup 0 3 8 10)
theorem t136302_ok : checkTreeNode 12 85 12 [1,3,11,0,9,0,6,8,10,5,2] [] [] t136302 = true := by
  decide +kernel
def t136301 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t136301_ok : checkTreeNode 12 85 12 [1,3,0,0,9,0,6,8,10,5,2] [11] [] t136301 = true := by
  decide +kernel
def t136300 : CertTree := (.conflictDup 5 7 8 10)
theorem t136300_ok : checkTreeNode 12 85 12 [1,3,0,0,9,10,6,8,11,5,2] [] [] t136300 = true := by
  decide +kernel
def t136299 : CertTree := (.branch false t171204 [(2,t171205),(8,t171206)])
theorem t136299_ok : checkTreeNode 12 85 12 [1,3,0,11,9,10,6,8,0,5,2] [] [] t136299 = true := by
  dsimp only [t136299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171204_ok,t171205_ok,t171206_ok]
  decide +kernel
def t136298 : CertTree := (.conflictDup 1 3 6 8)
theorem t136298_ok : checkTreeNode 12 85 12 [1,3,11,0,9,10,6,8,0,5,2] [] [] t136298 = true := by
  decide +kernel
def t136297 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t136297_ok : checkTreeNode 12 85 12 [1,3,0,0,9,10,6,8,0,5,2] [11] [] t136297 = true := by
  decide +kernel
def t136296 : CertTree := (.conflictDup 3 5 7 9)
theorem t136296_ok : checkTreeNode 12 85 12 [1,3,0,10,9,0,6,8,11,5,2] [] [] t136296 = true := by
  decide +kernel
def t136295 : CertTree := (.branch false t171201 [(2,t171202),(8,t171203)])
theorem t136295_ok : checkTreeNode 12 85 12 [1,3,0,10,9,11,6,8,0,5,2] [] [] t136295 = true := by
  dsimp only [t136295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171201_ok,t171202_ok,t171203_ok]
  decide +kernel
def t136294 : CertTree := (.conflictDup 1 3 6 8)
theorem t136294_ok : checkTreeNode 12 85 12 [1,3,11,10,9,0,6,8,0,5,2] [] [] t136294 = true := by
  decide +kernel
def t136293 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t136293_ok : checkTreeNode 12 85 12 [1,3,0,10,9,0,6,8,0,5,2] [11] [] t136293 = true := by
  decide +kernel
def t136292 : CertTree := (.conflictDup 5 7 8 11)
theorem t136292_ok : checkTreeNode 12 85 12 [1,3,0,9,0,11,6,8,10,5,2] [] [] t136292 = true := by
  decide +kernel
def t136291 : CertTree := (.branch false t171198 [(2,t171199),(5,t171200)])
theorem t136291_ok : checkTreeNode 12 85 12 [1,3,0,9,11,0,6,8,10,5,2] [] [] t136291 = true := by
  dsimp only [t136291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171198_ok,t171199_ok,t171200_ok]
  decide +kernel
def t136290 : CertTree := (.conflictDup 0 3 8 10)
theorem t136290_ok : checkTreeNode 12 85 12 [1,3,11,9,0,0,6,8,10,5,2] [] [] t136290 = true := by
  decide +kernel
def t136289 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t136289_ok : checkTreeNode 12 85 12 [1,3,0,9,0,0,6,8,10,5,2] [11] [] t136289 = true := by
  decide +kernel
def t136288 : CertTree := (.conflictDup 5 7 8 10)
theorem t136288_ok : checkTreeNode 12 85 12 [1,3,0,9,0,10,6,8,11,5,2] [] [] t136288 = true := by
  decide +kernel
def t136287 : CertTree := (.branch false t171195 [(2,t171196),(8,t171197)])
theorem t136287_ok : checkTreeNode 12 85 12 [1,3,0,9,11,10,6,8,0,5,2] [] [] t136287 = true := by
  dsimp only [t136287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171195_ok,t171196_ok,t171197_ok]
  decide +kernel
def t136286 : CertTree := (.conflictDup 1 3 6 8)
theorem t136286_ok : checkTreeNode 12 85 12 [1,3,11,9,0,10,6,8,0,5,2] [] [] t136286 = true := by
  decide +kernel
def t136285 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t136285_ok : checkTreeNode 12 85 12 [1,3,0,9,0,10,6,8,0,5,2] [11] [] t136285 = true := by
  decide +kernel
def t136284 : CertTree := (.conflictDup 3 5 7 9)
theorem t136284_ok : checkTreeNode 12 85 12 [1,3,0,9,10,0,6,8,11,5,2] [] [] t136284 = true := by
  decide +kernel
def t136283 : CertTree := (.branch false t171192 [(2,t171193),(8,t171194)])
theorem t136283_ok : checkTreeNode 12 85 12 [1,3,0,9,10,11,6,8,0,5,2] [] [] t136283 = true := by
  dsimp only [t136283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171192_ok,t171193_ok,t171194_ok]
  decide +kernel
def t136282 : CertTree := (.conflictDup 1 3 6 8)
theorem t136282_ok : checkTreeNode 12 85 12 [1,3,11,9,10,0,6,8,0,5,2] [] [] t136282 = true := by
  decide +kernel
def t136281 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t136281_ok : checkTreeNode 12 85 12 [1,3,0,9,10,0,6,8,0,5,2] [11] [] t136281 = true := by
  decide +kernel
def t136280 : CertTree := (.conflictDup 4 6 8 11)
theorem t136280_ok : checkTreeNode 12 85 12 [1,3,0,0,10,8,6,9,11,5,2] [] [] t136280 = true := by
  decide +kernel
def t136279 : CertTree := (.branch false t171189 [(2,t171190),(8,t171191)])
theorem t136279_ok : checkTreeNode 12 85 12 [1,3,0,11,10,8,6,9,0,5,2] [] [] t136279 = true := by
  dsimp only [t136279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171189_ok,t171190_ok,t171191_ok]
  decide +kernel
def t136278 : CertTree := (.conflictDup 0 3 6 8)
theorem t136278_ok : checkTreeNode 12 85 12 [1,3,11,0,10,8,6,9,0,5,2] [] [] t136278 = true := by
  decide +kernel
def t136277 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t136277_ok : checkTreeNode 12 85 12 [1,3,0,0,10,8,6,9,0,5,2] [11] [] t136277 = true := by
  decide +kernel
def t136276 : CertTree := (.branch false t171186 [(2,t171187),(4,t171188)])
theorem t136276_ok : checkTreeNode 12 85 12 [1,3,0,10,0,8,6,9,11,5,2] [] [] t136276 = true := by
  dsimp only [t136276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171186_ok,t171187_ok,t171188_ok]
  decide +kernel
def t136275 : CertTree := (.branch false t171183 [(2,t171184),(8,t171185)])
theorem t136275_ok : checkTreeNode 12 85 12 [1,3,0,10,11,8,6,9,0,5,2] [] [] t136275 = true := by
  dsimp only [t136275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171183_ok,t171184_ok,t171185_ok]
  decide +kernel
def t136274 : CertTree := (.conflictDup 0 3 6 8)
theorem t136274_ok : checkTreeNode 12 85 12 [1,3,11,10,0,8,6,9,0,5,2] [] [] t136274 = true := by
  decide +kernel
def t136273 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t136273_ok : checkTreeNode 12 85 12 [1,3,0,10,0,8,6,9,0,5,2] [11] [] t136273 = true := by
  decide +kernel
def t136272 : CertTree := (.conflictDup 6 8 8 10)
theorem t136272_ok : checkTreeNode 12 85 12 [1,3,0,0,9,8,6,10,11,5,2] [] [] t136272 = true := by
  decide +kernel
def t136271 : CertTree := (.branch false t171180 [(2,t171181),(8,t171182)])
theorem t136271_ok : checkTreeNode 12 85 12 [1,3,0,11,9,8,6,10,0,5,2] [] [] t136271 = true := by
  dsimp only [t136271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171180_ok,t171181_ok,t171182_ok]
  decide +kernel
def t136270 : CertTree := (.conflictDup 1 3 5 7)
theorem t136270_ok : checkTreeNode 12 85 12 [1,3,11,0,9,8,6,10,0,5,2] [] [] t136270 = true := by
  decide +kernel
def t136269 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t136269_ok : checkTreeNode 12 85 12 [1,3,0,0,9,8,6,10,0,5,2] [11] [] t136269 = true := by
  decide +kernel
def t136268 : CertTree := (.branch false t171177 [(2,t171178),(7,t171179)])
theorem t136268_ok : checkTreeNode 12 85 12 [1,3,0,10,9,8,6,0,11,5,2] [] [] t136268 = true := by
  dsimp only [t136268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171177_ok,t171178_ok,t171179_ok]
  decide +kernel
def t136267 : CertTree := (.conflictDup 4 6 6 8)
theorem t136267_ok : checkTreeNode 12 85 12 [1,3,0,10,9,8,6,11,0,5,2] [] [] t136267 = true := by
  decide +kernel
def t136266 : CertTree := (.conflictDup 1 3 5 7)
theorem t136266_ok : checkTreeNode 12 85 12 [1,3,11,10,9,8,6,0,0,5,2] [] [] t136266 = true := by
  decide +kernel
def t136265 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t136265_ok : checkTreeNode 12 85 12 [1,3,0,10,9,8,6,0,0,5,2] [11] [] t136265 = true := by
  decide +kernel
def t136264 : CertTree := (.conflictDup 6 8 8 11)
theorem t136264_ok : checkTreeNode 12 85 12 [1,3,0,9,0,8,6,11,10,5,2] [] [] t136264 = true := by
  decide +kernel
def t136263 : CertTree := (.branch false t171174 [(2,t171175),(7,t171176)])
theorem t136263_ok : checkTreeNode 12 85 12 [1,3,0,9,11,8,6,0,10,5,2] [] [] t136263 = true := by
  dsimp only [t136263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171174_ok,t171175_ok,t171176_ok]
  decide +kernel
def t136262 : CertTree := (.conflictDup 0 3 8 10)
theorem t136262_ok : checkTreeNode 12 85 12 [1,3,11,9,0,8,6,0,10,5,2] [] [] t136262 = true := by
  decide +kernel
def t136261 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t136261_ok : checkTreeNode 12 85 12 [1,3,0,9,0,8,6,0,10,5,2] [11] [] t136261 = true := by
  decide +kernel
def t136260 : CertTree := (.conflictDup 6 8 8 10)
theorem t136260_ok : checkTreeNode 12 85 12 [1,3,0,9,0,8,6,10,11,5,2] [] [] t136260 = true := by
  decide +kernel
def t136259 : CertTree := (.branch false t171171 [(2,t171172),(8,t171173)])
theorem t136259_ok : checkTreeNode 12 85 12 [1,3,0,9,11,8,6,10,0,5,2] [] [] t136259 = true := by
  dsimp only [t136259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171171_ok,t171172_ok,t171173_ok]
  decide +kernel
def t136258 : CertTree := (.conflictDup 0 4 5 8)
theorem t136258_ok : checkTreeNode 12 85 12 [1,3,11,9,0,8,6,10,0,5,2] [] [] t136258 = true := by
  decide +kernel
def t136257 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t136257_ok : checkTreeNode 12 85 12 [1,3,0,9,0,8,6,10,0,5,2] [11] [] t136257 = true := by
  decide +kernel
def t136256 : CertTree := (.conflictDup 4 6 8 11)
theorem t136256_ok : checkTreeNode 12 85 12 [1,3,0,9,10,8,6,0,11,5,2] [] [] t136256 = true := by
  decide +kernel
def t136255 : CertTree := (.branch false t171168 [(2,t171169),(8,t171170)])
theorem t136255_ok : checkTreeNode 12 85 12 [1,3,0,9,10,8,6,11,0,5,2] [] [] t136255 = true := by
  dsimp only [t136255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171168_ok,t171169_ok,t171170_ok]
  decide +kernel
def t136254 : CertTree := (.conflictDup 1 3 5 7)
theorem t136254_ok : checkTreeNode 12 85 12 [1,3,11,9,10,8,6,0,0,5,2] [] [] t136254 = true := by
  decide +kernel
def t136253 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t136253_ok : checkTreeNode 12 85 12 [1,3,0,9,10,8,6,0,0,5,2] [11] [] t136253 = true := by
  decide +kernel
def t136252 : CertTree := (.branch false t171165 [(2,t171166),(5,t171167)])
theorem t136252_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,6,11,9,5,2] [] [] t136252 = true := by
  dsimp only [t136252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171165_ok,t171166_ok,t171167_ok]
  decide +kernel
def t136251 : CertTree := (.branch false t171162 [(2,t171163),(7,t171164)])
theorem t136251_ok : checkTreeNode 12 85 12 [1,3,0,10,8,11,6,0,9,5,2] [] [] t136251 = true := by
  dsimp only [t136251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171162_ok,t171163_ok,t171164_ok]
  decide +kernel
def t136250 : CertTree := (.conflictDup 1 3 8 10)
theorem t136250_ok : checkTreeNode 12 85 12 [1,3,11,10,8,0,6,0,9,5,2] [] [] t136250 = true := by
  decide +kernel
def t136249 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t136249_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,6,0,9,5,2] [11] [] t136249 = true := by
  decide +kernel
def t136248 : CertTree := (.conflictDup 4 6 8 11)
theorem t136248_ok : checkTreeNode 12 85 12 [1,3,0,0,8,10,6,9,11,5,2] [] [] t136248 = true := by
  decide +kernel
def t136247 : CertTree := (.branch false t171159 [(2,t171160),(8,t171161)])
theorem t136247_ok : checkTreeNode 12 85 12 [1,3,0,11,8,10,6,9,0,5,2] [] [] t136247 = true := by
  dsimp only [t136247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171159_ok,t171160_ok,t171161_ok]
  decide +kernel
def t136246 : CertTree := (.conflictDup 0 3 6 8)
theorem t136246_ok : checkTreeNode 12 85 12 [1,3,11,0,8,10,6,9,0,5,2] [] [] t136246 = true := by
  decide +kernel
def t136245 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t136245_ok : checkTreeNode 12 85 12 [1,3,0,0,8,10,6,9,0,5,2] [11] [] t136245 = true := by
  decide +kernel
def t136244 : CertTree := (.conflictDup 3 5 8 11)
theorem t136244_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,6,9,11,5,2] [] [] t136244 = true := by
  decide +kernel
def t136243 : CertTree := (.branch false t171156 [(2,t171157),(8,t171158)])
theorem t136243_ok : checkTreeNode 12 85 12 [1,3,0,10,8,11,6,9,0,5,2] [] [] t136243 = true := by
  dsimp only [t136243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171156_ok,t171157_ok,t171158_ok]
  decide +kernel
def t136242 : CertTree := (.conflictDup 0 3 6 8)
theorem t136242_ok : checkTreeNode 12 85 12 [1,3,11,10,8,0,6,9,0,5,2] [] [] t136242 = true := by
  decide +kernel
def t136241 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t136241_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,6,9,0,5,2] [11] [] t136241 = true := by
  decide +kernel
def t136240 : CertTree := (.branch false t171153 [(3,t171154),(5,t171155)])
theorem t136240_ok : checkTreeNode 12 85 12 [1,3,10,0,8,0,6,9,11,5,2] [] [] t136240 = true := by
  dsimp only [t136240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171153_ok,t171154_ok,t171155_ok]
  decide +kernel
def t136239 : CertTree := (.branch false t171150 [(3,t171151),(8,t171152)])
theorem t136239_ok : checkTreeNode 12 85 12 [1,3,10,0,8,11,6,9,0,5,2] [] [] t136239 = true := by
  dsimp only [t136239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171150_ok,t171151_ok,t171152_ok]
  decide +kernel
def t136238 : CertTree := (.branch false t171147 [(5,t171148),(8,t171149)])
theorem t136238_ok : checkTreeNode 12 85 12 [1,3,10,11,8,0,6,9,0,5,2] [] [] t136238 = true := by
  dsimp only [t136238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171147_ok,t171148_ok,t171149_ok]
  decide +kernel
def t136237 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t136237_ok : checkTreeNode 12 85 12 [1,3,10,0,8,0,6,9,0,5,2] [11] [] t136237 = true := by
  decide +kernel
def t136236 : CertTree := (.conflictDup 6 8 8 10)
theorem t136236_ok : checkTreeNode 12 85 12 [1,3,0,0,8,9,6,10,11,5,2] [] [] t136236 = true := by
  decide +kernel
def t136235 : CertTree := (.branch false t171144 [(2,t171145),(8,t171146)])
theorem t136235_ok : checkTreeNode 12 85 12 [1,3,0,11,8,9,6,10,0,5,2] [] [] t136235 = true := by
  dsimp only [t136235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171144_ok,t171145_ok,t171146_ok]
  decide +kernel
def t136234 : CertTree := (.conflictDup 0 3 5 7)
theorem t136234_ok : checkTreeNode 12 85 12 [1,3,11,0,8,9,6,10,0,5,2] [] [] t136234 = true := by
  decide +kernel
def t136233 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t136233_ok : checkTreeNode 12 85 12 [1,3,0,0,8,9,6,10,0,5,2] [11] [] t136233 = true := by
  decide +kernel
def t136232 : CertTree := (.conflictDup 3 5 8 11)
theorem t136232_ok : checkTreeNode 12 85 12 [1,3,0,10,8,9,6,0,11,5,2] [] [] t136232 = true := by
  decide +kernel
def t136231 : CertTree := (.conflictDup 4 6 6 8)
theorem t136231_ok : checkTreeNode 12 85 12 [1,3,0,10,8,9,6,11,0,5,2] [] [] t136231 = true := by
  decide +kernel
def t136230 : CertTree := (.conflictDup 0 3 5 7)
theorem t136230_ok : checkTreeNode 12 85 12 [1,3,11,10,8,9,6,0,0,5,2] [] [] t136230 = true := by
  decide +kernel
def t136229 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t136229_ok : checkTreeNode 12 85 12 [1,3,0,10,8,9,6,0,0,5,2] [11] [] t136229 = true := by
  decide +kernel
def t136228 : CertTree := (.dual 2 [(2,p 0x84202108)] [])
theorem t136228_ok : checkTreeNode 12 85 12 [1,3,10,0,8,9,6,0,11,5,2] [] [] t136228 = true := by
  decide +kernel
def t136227 : CertTree := (.conflictDup 4 6 6 8)
theorem t136227_ok : checkTreeNode 12 85 12 [1,3,10,0,8,9,6,11,0,5,2] [] [] t136227 = true := by
  decide +kernel
def t136226 : CertTree := (.branch false t171141 [(7,t171142),(8,t171143)])
theorem t136226_ok : checkTreeNode 12 85 12 [1,3,10,11,8,9,6,0,0,5,2] [] [] t136226 = true := by
  dsimp only [t136226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171141_ok,t171142_ok,t171143_ok]
  decide +kernel
def t136225 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t136225_ok : checkTreeNode 12 85 12 [1,3,10,0,8,9,6,0,0,5,2] [11] [] t136225 = true := by
  decide +kernel
def t136224 : CertTree := (.conflictDup 6 8 8 10)
theorem t136224_ok : checkTreeNode 12 85 12 [1,3,0,9,8,0,6,10,11,5,2] [] [] t136224 = true := by
  decide +kernel
def t136223 : CertTree := (.conflictDup 3 5 5 7)
theorem t136223_ok : checkTreeNode 12 85 12 [1,3,0,9,8,11,6,10,0,5,2] [] [] t136223 = true := by
  decide +kernel
def t136222 : CertTree := (.branch false t171138 [(5,t171139),(8,t171140)])
theorem t136222_ok : checkTreeNode 12 85 12 [1,3,11,9,8,0,6,10,0,5,2] [] [] t136222 = true := by
  dsimp only [t136222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171138_ok,t171139_ok,t171140_ok]
  decide +kernel
def t136221 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t136221_ok : checkTreeNode 12 85 12 [1,3,0,9,8,0,6,10,0,5,2] [11] [] t136221 = true := by
  decide +kernel
def t136220 : CertTree := (.conflictDup 4 6 8 11)
theorem t136220_ok : checkTreeNode 12 85 12 [1,3,0,9,8,10,6,0,11,5,2] [] [] t136220 = true := by
  decide +kernel
def t136219 : CertTree := (.conflictDup 3 5 6 8)
theorem t136219_ok : checkTreeNode 12 85 12 [1,3,0,9,8,10,6,11,0,5,2] [] [] t136219 = true := by
  decide +kernel
def t136218 : CertTree := (.conflictDup 0 4 4 7)
theorem t136218_ok : checkTreeNode 12 85 12 [1,3,11,9,8,10,6,0,0,5,2] [] [] t136218 = true := by
  decide +kernel
def t136217 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t136217_ok : checkTreeNode 12 85 12 [1,3,0,9,8,10,6,0,0,5,2] [11] [] t136217 = true := by
  decide +kernel
def t136216 : CertTree := (.branch false t171135 [(5,t171136),(7,t171137)])
theorem t136216_ok : checkTreeNode 12 85 12 [1,3,10,9,8,0,6,0,11,5,2] [] [] t136216 = true := by
  dsimp only [t136216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171135_ok,t171136_ok,t171137_ok]
  decide +kernel
def t136215 : CertTree := (.conflictDup 3 5 6 8)
theorem t136215_ok : checkTreeNode 12 85 12 [1,3,10,9,8,0,6,11,0,5,2] [] [] t136215 = true := by
  decide +kernel
def t136214 : CertTree := (.conflictDup 3 5 5 7)
theorem t136214_ok : checkTreeNode 12 85 12 [1,3,10,9,8,11,6,0,0,5,2] [] [] t136214 = true := by
  decide +kernel
def t136213 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t136213_ok : checkTreeNode 12 85 12 [1,3,10,9,8,0,6,0,0,5,2] [11] [] t136213 = true := by
  decide +kernel
def t136212 : CertTree := (.conflictDup 6 8 8 10)
theorem t136212_ok : checkTreeNode 12 85 12 [1,3,9,0,8,0,6,10,11,5,2] [] [] t136212 = true := by
  decide +kernel
def t136211 : CertTree := (.advance 1 3 t171134)
theorem t136211_ok : checkTreeNode 12 85 12 [1,3,9,0,8,11,6,10,0,5,2] [] [] t136211 = true := by
  dsimp only [t136211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171134_ok]
  decide +kernel
def t136210 : CertTree := (.advance 1 3 t171133)
theorem t136210_ok : checkTreeNode 12 85 12 [1,3,9,11,8,0,6,10,0,5,2] [] [] t136210 = true := by
  dsimp only [t136210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171133_ok]
  decide +kernel
def t136209 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t136209_ok : checkTreeNode 12 85 12 [1,3,9,0,8,0,6,10,0,5,2] [11] [] t136209 = true := by
  decide +kernel
def t136208 : CertTree := (.conflictDup 4 6 8 11)
theorem t136208_ok : checkTreeNode 12 85 12 [1,3,9,0,8,10,6,0,11,5,2] [] [] t136208 = true := by
  decide +kernel
def t136207 : CertTree := (.advance 1 3 t171132)
theorem t136207_ok : checkTreeNode 12 85 12 [1,3,9,0,8,10,6,11,0,5,2] [] [] t136207 = true := by
  dsimp only [t136207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171132_ok]
  decide +kernel
def t136206 : CertTree := (.conflictDup 0 4 4 7)
theorem t136206_ok : checkTreeNode 12 85 12 [1,3,9,11,8,10,6,0,0,5,2] [] [] t136206 = true := by
  decide +kernel
def t136205 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t136205_ok : checkTreeNode 12 85 12 [1,3,9,0,8,10,6,0,0,5,2] [11] [] t136205 = true := by
  decide +kernel
def t136204 : CertTree := (.conflictDup 3 5 8 11)
theorem t136204_ok : checkTreeNode 12 85 12 [1,3,9,10,8,0,6,0,11,5,2] [] [] t136204 = true := by
  decide +kernel
def t136203 : CertTree := (.advance 1 3 t171131)
theorem t136203_ok : checkTreeNode 12 85 12 [1,3,9,10,8,0,6,11,0,5,2] [] [] t136203 = true := by
  dsimp only [t136203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171131_ok]
  decide +kernel
def t136202 : CertTree := (.conflictDup 2 4 4 6)
theorem t136202_ok : checkTreeNode 12 85 12 [1,3,9,10,8,11,6,0,0,5,2] [] [] t136202 = true := by
  decide +kernel
def t136201 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t136201_ok : checkTreeNode 12 85 12 [1,3,9,10,8,0,6,0,0,5,2] [11] [] t136201 = true := by
  decide +kernel
def t97858 : CertTree := (.conflictDup 5 7 8 10)
theorem t97858_ok : checkTreeNode 12 85 11 [1,3,0,0,0,9,6,8,10,5,2] [] [] t97858 = true := by
  decide +kernel
def t97857 : CertTree := (.branch false t136309 [(2,t136310),(3,t136311),(8,t136312)])
theorem t97857_ok : checkTreeNode 12 85 11 [1,3,0,0,10,9,6,8,0,5,2] [] [] t97857 = true := by
  dsimp only [t97857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136309_ok,t136310_ok,t136311_ok,t136312_ok]
  decide +kernel
def t97856 : CertTree := (.branch false t136305 [(2,t136306),(4,t136307),(8,t136308)])
theorem t97856_ok : checkTreeNode 12 85 11 [1,3,0,10,0,9,6,8,0,5,2] [] [] t97856 = true := by
  dsimp only [t97856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136305_ok,t136306_ok,t136307_ok,t136308_ok]
  decide +kernel
def t97855 : CertTree := (.conflictDup 0 3 6 8)
theorem t97855_ok : checkTreeNode 12 85 11 [1,3,10,0,0,9,6,8,0,5,2] [] [] t97855 = true := by
  decide +kernel
def t97854 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t97854_ok : checkTreeNode 12 85 11 [1,3,0,0,0,9,6,8,0,5,2] [10] [] t97854 = true := by
  decide +kernel
def t97853 : CertTree := (.branch false t136301 [(2,t136302),(3,t136303),(5,t136304)])
theorem t97853_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,6,8,10,5,2] [] [] t97853 = true := by
  dsimp only [t97853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136301_ok,t136302_ok,t136303_ok,t136304_ok]
  decide +kernel
def t97852 : CertTree := (.branch false t136297 [(2,t136298),(3,t136299),(8,t136300)])
theorem t97852_ok : checkTreeNode 12 85 11 [1,3,0,0,9,10,6,8,0,5,2] [] [] t97852 = true := by
  dsimp only [t97852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136297_ok,t136298_ok,t136299_ok,t136300_ok]
  decide +kernel
def t97851 : CertTree := (.branch false t136293 [(2,t136294),(5,t136295),(8,t136296)])
theorem t97851_ok : checkTreeNode 12 85 11 [1,3,0,10,9,0,6,8,0,5,2] [] [] t97851 = true := by
  dsimp only [t97851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136293_ok,t136294_ok,t136295_ok,t136296_ok]
  decide +kernel
def t97850 : CertTree := (.conflictDup 0 3 6 8)
theorem t97850_ok : checkTreeNode 12 85 11 [1,3,10,0,9,0,6,8,0,5,2] [] [] t97850 = true := by
  decide +kernel
def t97849 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97849_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,6,8,0,5,2] [10] [] t97849 = true := by
  decide +kernel
def t97848 : CertTree := (.branch false t136289 [(2,t136290),(4,t136291),(5,t136292)])
theorem t97848_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,6,8,10,5,2] [] [] t97848 = true := by
  dsimp only [t97848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136289_ok,t136290_ok,t136291_ok,t136292_ok]
  decide +kernel
def t97847 : CertTree := (.branch false t136285 [(2,t136286),(4,t136287),(8,t136288)])
theorem t97847_ok : checkTreeNode 12 85 11 [1,3,0,9,0,10,6,8,0,5,2] [] [] t97847 = true := by
  dsimp only [t97847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136285_ok,t136286_ok,t136287_ok,t136288_ok]
  decide +kernel
def t97846 : CertTree := (.branch false t136281 [(2,t136282),(5,t136283),(8,t136284)])
theorem t97846_ok : checkTreeNode 12 85 11 [1,3,0,9,10,0,6,8,0,5,2] [] [] t97846 = true := by
  dsimp only [t97846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136281_ok,t136282_ok,t136283_ok,t136284_ok]
  decide +kernel
def t97845 : CertTree := (.conflictDup 0 3 6 8)
theorem t97845_ok : checkTreeNode 12 85 11 [1,3,10,9,0,0,6,8,0,5,2] [] [] t97845 = true := by
  decide +kernel
def t97844 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97844_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,6,8,0,5,2] [10] [] t97844 = true := by
  decide +kernel
def t97843 : CertTree := (.conflictDup 6 8 8 10)
theorem t97843_ok : checkTreeNode 12 85 11 [1,3,0,0,0,8,6,9,10,5,2] [] [] t97843 = true := by
  decide +kernel
def t97842 : CertTree := (.branch false t136277 [(2,t136278),(3,t136279),(8,t136280)])
theorem t97842_ok : checkTreeNode 12 85 11 [1,3,0,0,10,8,6,9,0,5,2] [] [] t97842 = true := by
  dsimp only [t97842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136277_ok,t136278_ok,t136279_ok,t136280_ok]
  decide +kernel
def t97841 : CertTree := (.branch false t136273 [(2,t136274),(4,t136275),(8,t136276)])
theorem t97841_ok : checkTreeNode 12 85 11 [1,3,0,10,0,8,6,9,0,5,2] [] [] t97841 = true := by
  dsimp only [t97841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136273_ok,t136274_ok,t136275_ok,t136276_ok]
  decide +kernel
def t97840 : CertTree := (.conflictDup 0 3 5 7)
theorem t97840_ok : checkTreeNode 12 85 11 [1,3,10,0,0,8,6,9,0,5,2] [] [] t97840 = true := by
  decide +kernel
def t97839 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t97839_ok : checkTreeNode 12 85 11 [1,3,0,0,0,8,6,9,0,5,2] [10] [] t97839 = true := by
  decide +kernel
def t97838 : CertTree := (.conflictDup 4 6 8 11)
theorem t97838_ok : checkTreeNode 12 85 11 [1,3,0,0,9,8,6,0,10,5,2] [] [] t97838 = true := by
  decide +kernel
def t97837 : CertTree := (.branch false t136269 [(2,t136270),(3,t136271),(8,t136272)])
theorem t97837_ok : checkTreeNode 12 85 11 [1,3,0,0,9,8,6,10,0,5,2] [] [] t97837 = true := by
  dsimp only [t97837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136269_ok,t136270_ok,t136271_ok,t136272_ok]
  decide +kernel
def t97836 : CertTree := (.branch false t136265 [(2,t136266),(7,t136267),(8,t136268)])
theorem t97836_ok : checkTreeNode 12 85 11 [1,3,0,10,9,8,6,0,0,5,2] [] [] t97836 = true := by
  dsimp only [t97836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136265_ok,t136266_ok,t136267_ok,t136268_ok]
  decide +kernel
def t97835 : CertTree := (.conflictDup 0 3 5 7)
theorem t97835_ok : checkTreeNode 12 85 11 [1,3,10,0,9,8,6,0,0,5,2] [] [] t97835 = true := by
  decide +kernel
def t97834 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t97834_ok : checkTreeNode 12 85 11 [1,3,0,0,9,8,6,0,0,5,2] [10] [] t97834 = true := by
  decide +kernel
def t97833 : CertTree := (.branch false t136261 [(2,t136262),(4,t136263),(7,t136264)])
theorem t97833_ok : checkTreeNode 12 85 11 [1,3,0,9,0,8,6,0,10,5,2] [] [] t97833 = true := by
  dsimp only [t97833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136261_ok,t136262_ok,t136263_ok,t136264_ok]
  decide +kernel
def t97832 : CertTree := (.branch false t136257 [(2,t136258),(4,t136259),(8,t136260)])
theorem t97832_ok : checkTreeNode 12 85 11 [1,3,0,9,0,8,6,10,0,5,2] [] [] t97832 = true := by
  dsimp only [t97832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136257_ok,t136258_ok,t136259_ok,t136260_ok]
  decide +kernel
def t97831 : CertTree := (.branch false t136253 [(2,t136254),(7,t136255),(8,t136256)])
theorem t97831_ok : checkTreeNode 12 85 11 [1,3,0,9,10,8,6,0,0,5,2] [] [] t97831 = true := by
  dsimp only [t97831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136253_ok,t136254_ok,t136255_ok,t136256_ok]
  decide +kernel
def t97830 : CertTree := (.conflictDup 0 3 5 7)
theorem t97830_ok : checkTreeNode 12 85 11 [1,3,10,9,0,8,6,0,0,5,2] [] [] t97830 = true := by
  decide +kernel
def t97829 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t97829_ok : checkTreeNode 12 85 11 [1,3,0,9,0,8,6,0,0,5,2] [10] [] t97829 = true := by
  decide +kernel
def t97828 : CertTree := (.conflictDup 6 8 8 11)
theorem t97828_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,6,10,9,5,2] [] [] t97828 = true := by
  decide +kernel
def t97827 : CertTree := (.conflictDup 5 7 8 11)
theorem t97827_ok : checkTreeNode 12 85 11 [1,3,0,0,8,10,6,0,9,5,2] [] [] t97827 = true := by
  decide +kernel
def t97826 : CertTree := (.branch false t136249 [(2,t136250),(5,t136251),(7,t136252)])
theorem t97826_ok : checkTreeNode 12 85 11 [1,3,0,10,8,0,6,0,9,5,2] [] [] t97826 = true := by
  dsimp only [t97826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136249_ok,t136250_ok,t136251_ok,t136252_ok]
  decide +kernel
def t97825 : CertTree := (.conflictDup 0 3 8 10)
theorem t97825_ok : checkTreeNode 12 85 11 [1,3,10,0,8,0,6,0,9,5,2] [] [] t97825 = true := by
  decide +kernel
def t97824 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t97824_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,6,0,9,5,2] [10] [] t97824 = true := by
  decide +kernel
def t97823 : CertTree := (.conflictDup 6 8 8 10)
theorem t97823_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,6,9,10,5,2] [] [] t97823 = true := by
  decide +kernel
def t97822 : CertTree := (.branch false t136245 [(2,t136246),(3,t136247),(8,t136248)])
theorem t97822_ok : checkTreeNode 12 85 11 [1,3,0,0,8,10,6,9,0,5,2] [] [] t97822 = true := by
  dsimp only [t97822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136245_ok,t136246_ok,t136247_ok,t136248_ok]
  decide +kernel
def t97821 : CertTree := (.branch false t136241 [(2,t136242),(5,t136243),(8,t136244)])
theorem t97821_ok : checkTreeNode 12 85 11 [1,3,0,10,8,0,6,9,0,5,2] [] [] t97821 = true := by
  dsimp only [t97821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136241_ok,t136242_ok,t136243_ok,t136244_ok]
  decide +kernel
def t97820 : CertTree := (.branch false t136237 [(3,t136238),(5,t136239),(8,t136240)])
theorem t97820_ok : checkTreeNode 12 85 11 [1,3,10,0,8,0,6,9,0,5,2] [] [] t97820 = true := by
  dsimp only [t97820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136237_ok,t136238_ok,t136239_ok,t136240_ok]
  decide +kernel
def t97819 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97819_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,6,9,0,5,2] [10] [] t97819 = true := by
  decide +kernel
def t97818 : CertTree := (.conflictDup 4 6 8 11)
theorem t97818_ok : checkTreeNode 12 85 11 [1,3,0,0,8,9,6,0,10,5,2] [] [] t97818 = true := by
  decide +kernel
def t97817 : CertTree := (.branch false t136233 [(2,t136234),(3,t136235),(8,t136236)])
theorem t97817_ok : checkTreeNode 12 85 11 [1,3,0,0,8,9,6,10,0,5,2] [] [] t97817 = true := by
  dsimp only [t97817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136233_ok,t136234_ok,t136235_ok,t136236_ok]
  decide +kernel
def t97816 : CertTree := (.branch false t136229 [(2,t136230),(7,t136231),(8,t136232)])
theorem t97816_ok : checkTreeNode 12 85 11 [1,3,0,10,8,9,6,0,0,5,2] [] [] t97816 = true := by
  dsimp only [t97816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136229_ok,t136230_ok,t136231_ok,t136232_ok]
  decide +kernel
def t97815 : CertTree := (.branch false t136225 [(3,t136226),(7,t136227),(8,t136228)])
theorem t97815_ok : checkTreeNode 12 85 11 [1,3,10,0,8,9,6,0,0,5,2] [] [] t97815 = true := by
  dsimp only [t97815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136225_ok,t136226_ok,t136227_ok,t136228_ok]
  decide +kernel
def t97814 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t97814_ok : checkTreeNode 12 85 11 [1,3,0,0,8,9,6,0,0,5,2] [10] [] t97814 = true := by
  decide +kernel
def t97813 : CertTree := (.conflictDup 3 5 8 11)
theorem t97813_ok : checkTreeNode 12 85 11 [1,3,0,9,8,0,6,0,10,5,2] [] [] t97813 = true := by
  decide +kernel
def t97812 : CertTree := (.branch false t136221 [(2,t136222),(5,t136223),(8,t136224)])
theorem t97812_ok : checkTreeNode 12 85 11 [1,3,0,9,8,0,6,10,0,5,2] [] [] t97812 = true := by
  dsimp only [t97812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136221_ok,t136222_ok,t136223_ok,t136224_ok]
  decide +kernel
def t97811 : CertTree := (.branch false t136217 [(2,t136218),(7,t136219),(8,t136220)])
theorem t97811_ok : checkTreeNode 12 85 11 [1,3,0,9,8,10,6,0,0,5,2] [] [] t97811 = true := by
  dsimp only [t97811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136217_ok,t136218_ok,t136219_ok,t136220_ok]
  decide +kernel
def t97810 : CertTree := (.branch false t136213 [(5,t136214),(7,t136215),(8,t136216)])
theorem t97810_ok : checkTreeNode 12 85 11 [1,3,10,9,8,0,6,0,0,5,2] [] [] t97810 = true := by
  dsimp only [t97810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136213_ok,t136214_ok,t136215_ok,t136216_ok]
  decide +kernel
def t97809 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t97809_ok : checkTreeNode 12 85 11 [1,3,0,9,8,0,6,0,0,5,2] [10] [] t97809 = true := by
  decide +kernel
def t97808 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t97808_ok : checkTreeNode 12 85 11 [1,3,9,0,8,0,6,0,10,5,2] [] [] t97808 = true := by
  decide +kernel
def t97807 : CertTree := (.branch false t136209 [(3,t136210),(5,t136211),(8,t136212)])
theorem t97807_ok : checkTreeNode 12 85 11 [1,3,9,0,8,0,6,10,0,5,2] [] [] t97807 = true := by
  dsimp only [t97807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136209_ok,t136210_ok,t136211_ok,t136212_ok]
  decide +kernel
def t97806 : CertTree := (.branch false t136205 [(3,t136206),(7,t136207),(8,t136208)])
theorem t97806_ok : checkTreeNode 12 85 11 [1,3,9,0,8,10,6,0,0,5,2] [] [] t97806 = true := by
  dsimp only [t97806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136205_ok,t136206_ok,t136207_ok,t136208_ok]
  decide +kernel
def t97805 : CertTree := (.branch false t136201 [(5,t136202),(7,t136203),(8,t136204)])
theorem t97805_ok : checkTreeNode 12 85 11 [1,3,9,10,8,0,6,0,0,5,2] [] [] t97805 = true := by
  dsimp only [t97805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136201_ok,t136202_ok,t136203_ok,t136204_ok]
  decide +kernel
def t97804 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t97804_ok : checkTreeNode 12 85 11 [1,3,9,0,8,0,6,0,0,5,2] [10] [] t97804 = true := by
  decide +kernel
def t60001 : CertTree := (.conflictDup 6 8 8 10)
theorem t60001_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,6,8,9,5,2] [] [] t60001 = true := by
  decide +kernel
def t60000 : CertTree := (.branch false t97854 [(2,t97855),(3,t97856),(4,t97857),(8,t97858)])
theorem t60000_ok : checkTreeNode 12 85 10 [1,3,0,0,0,9,6,8,0,5,2] [] [] t60000 = true := by
  dsimp only [t60000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97854_ok,t97855_ok,t97856_ok,t97857_ok,t97858_ok]
  decide +kernel
def t59999 : CertTree := (.branch false t97849 [(2,t97850),(3,t97851),(5,t97852),(8,t97853)])
theorem t59999_ok : checkTreeNode 12 85 10 [1,3,0,0,9,0,6,8,0,5,2] [] [] t59999 = true := by
  dsimp only [t59999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97849_ok,t97850_ok,t97851_ok,t97852_ok,t97853_ok]
  decide +kernel
def t59998 : CertTree := (.branch false t97844 [(2,t97845),(4,t97846),(5,t97847),(8,t97848)])
theorem t59998_ok : checkTreeNode 12 85 10 [1,3,0,9,0,0,6,8,0,5,2] [] [] t59998 = true := by
  dsimp only [t59998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97844_ok,t97845_ok,t97846_ok,t97847_ok,t97848_ok]
  decide +kernel
def t59997 : CertTree := (.dual 1 [(1,p 0x94a46962108)] [])
theorem t59997_ok : checkTreeNode 12 85 10 [1,3,9,0,0,0,6,8,0,5,2] [] [] t59997 = true := by
  decide +kernel
def t59996 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t59996_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,6,8,0,5,2] [9] [] t59996 = true := by
  decide +kernel
def t59995 : CertTree := (.conflictDup 5 7 8 10)
theorem t59995_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,6,0,9,5,2] [] [] t59995 = true := by
  decide +kernel
def t59994 : CertTree := (.branch false t97839 [(2,t97840),(3,t97841),(4,t97842),(8,t97843)])
theorem t59994_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,6,9,0,5,2] [] [] t59994 = true := by
  dsimp only [t59994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97839_ok,t97840_ok,t97841_ok,t97842_ok,t97843_ok]
  decide +kernel
def t59993 : CertTree := (.branch false t97834 [(2,t97835),(3,t97836),(7,t97837),(8,t97838)])
theorem t59993_ok : checkTreeNode 12 85 10 [1,3,0,0,9,8,6,0,0,5,2] [] [] t59993 = true := by
  dsimp only [t59993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97834_ok,t97835_ok,t97836_ok,t97837_ok,t97838_ok]
  decide +kernel
def t59992 : CertTree := (.branch false t97829 [(2,t97830),(4,t97831),(7,t97832),(8,t97833)])
theorem t59992_ok : checkTreeNode 12 85 10 [1,3,0,9,0,8,6,0,0,5,2] [] [] t59992 = true := by
  dsimp only [t59992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97829_ok,t97830_ok,t97831_ok,t97832_ok,t97833_ok]
  decide +kernel
def t59991 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t59991_ok : checkTreeNode 12 85 10 [1,3,9,0,0,8,6,0,0,5,2] [] [] t59991 = true := by
  decide +kernel
def t59990 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t59990_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,6,0,0,5,2] [9] [] t59990 = true := by
  decide +kernel
def t59989 : CertTree := (.branch false t97824 [(2,t97825),(3,t97826),(5,t97827),(7,t97828)])
theorem t59989_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,6,0,9,5,2] [] [] t59989 = true := by
  dsimp only [t59989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97824_ok,t97825_ok,t97826_ok,t97827_ok,t97828_ok]
  decide +kernel
def t59988 : CertTree := (.branch false t97819 [(2,t97820),(3,t97821),(5,t97822),(8,t97823)])
theorem t59988_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,6,9,0,5,2] [] [] t59988 = true := by
  dsimp only [t59988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97819_ok,t97820_ok,t97821_ok,t97822_ok,t97823_ok]
  decide +kernel
def t59987 : CertTree := (.branch false t97814 [(2,t97815),(3,t97816),(7,t97817),(8,t97818)])
theorem t59987_ok : checkTreeNode 12 85 10 [1,3,0,0,8,9,6,0,0,5,2] [] [] t59987 = true := by
  dsimp only [t59987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97814_ok,t97815_ok,t97816_ok,t97817_ok,t97818_ok]
  decide +kernel
def t59986 : CertTree := (.branch false t97809 [(2,t97810),(5,t97811),(7,t97812),(8,t97813)])
theorem t59986_ok : checkTreeNode 12 85 10 [1,3,0,9,8,0,6,0,0,5,2] [] [] t59986 = true := by
  dsimp only [t59986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97809_ok,t97810_ok,t97811_ok,t97812_ok,t97813_ok]
  decide +kernel
def t59985 : CertTree := (.branch false t97804 [(3,t97805),(5,t97806),(7,t97807),(8,t97808)])
theorem t59985_ok : checkTreeNode 12 85 10 [1,3,9,0,8,0,6,0,0,5,2] [] [] t59985 = true := by
  dsimp only [t59985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97804_ok,t97805_ok,t97806_ok,t97807_ok,t97808_ok]
  decide +kernel
def t59984 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t59984_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,6,0,0,5,2] [9] [] t59984 = true := by
  decide +kernel
def t31697 : CertTree := (.branch false t59996 [(2,t59997),(3,t59998),(4,t59999),(5,t60000),(8,t60001)])
theorem t31697_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,6,8,0,5,2] [] [] t31697 = true := by
  dsimp only [t31697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59996_ok,t59997_ok,t59998_ok,t59999_ok,t60000_ok,t60001_ok]
  decide +kernel
def t31696 : CertTree := (.branch false t59990 [(2,t59991),(3,t59992),(4,t59993),(7,t59994),(8,t59995)])
theorem t31696_ok : checkTreeNode 12 85 9 [1,3,0,0,0,8,6,0,0,5,2] [] [] t31696 = true := by
  dsimp only [t31696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59990_ok,t59991_ok,t59992_ok,t59993_ok,t59994_ok,t59995_ok]
  decide +kernel
def t31695 : CertTree := (.branch false t59984 [(2,t59985),(3,t59986),(5,t59987),(7,t59988),(8,t59989)])
theorem t31695_ok : checkTreeNode 12 85 9 [1,3,0,0,8,0,6,0,0,5,2] [] [] t31695 = true := by
  dsimp only [t31695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59984_ok,t59985_ok,t59986_ok,t59987_ok,t59988_ok,t59989_ok]
  decide +kernel
end Pure12L85
