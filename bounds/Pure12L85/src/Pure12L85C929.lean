import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208724 : CertTree := (.conflictDup 3 5 8 11)
theorem t208724_ok : checkTreeNode 12 85 16 [1,3,9,15,6,11,8,10,14,2,5] [] [] t208724 = true := by
  decide +kernel
def t208723 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t208723_ok : checkTreeNode 12 85 16 [1,3,9,0,6,11,8,10,14,2,5] [15] [] t208723 = true := by
  decide +kernel
def t203183 : CertTree := (.conflictDup 2 5 6 10)
theorem t203183_ok : checkTreeNode 12 85 15 [1,3,14,12,6,11,9,13,8,2,5] [] [] t203183 = true := by
  decide +kernel
def t203182 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t203182_ok : checkTreeNode 12 85 15 [1,3,0,12,6,11,9,13,8,2,5] [14] [] t203182 = true := by
  decide +kernel
def t203181 : CertTree := (.conflictDup 0 3 8 11)
theorem t203181_ok : checkTreeNode 12 85 15 [1,3,14,9,6,10,12,8,11,2,5] [] [] t203181 = true := by
  decide +kernel
def t203180 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t203180_ok : checkTreeNode 12 85 15 [1,3,0,9,6,10,12,8,11,2,5] [14] [] t203180 = true := by
  decide +kernel
def t203179 : CertTree := (.conflictDup 5 7 8 11)
theorem t203179_ok : checkTreeNode 12 85 15 [1,3,9,0,6,11,10,8,14,2,5] [] [] t203179 = true := by
  decide +kernel
def t203178 : CertTree := (.conflictDup 2 5 5 8)
theorem t203178_ok : checkTreeNode 12 85 15 [1,3,9,14,6,11,10,8,0,2,5] [] [] t203178 = true := by
  decide +kernel
def t203177 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203177_ok : checkTreeNode 12 85 15 [1,3,9,0,6,11,10,8,0,2,5] [14] [] t203177 = true := by
  decide +kernel
def t203176 : CertTree := (.conflictDup 5 7 8 11)
theorem t203176_ok : checkTreeNode 12 85 15 [1,3,9,0,6,10,11,8,14,2,5] [] [] t203176 = true := by
  decide +kernel
def t203175 : CertTree := (.conflictDup 2 5 5 8)
theorem t203175_ok : checkTreeNode 12 85 15 [1,3,9,14,6,10,11,8,0,2,5] [] [] t203175 = true := by
  decide +kernel
def t203174 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203174_ok : checkTreeNode 12 85 15 [1,3,9,0,6,10,11,8,0,2,5] [14] [] t203174 = true := by
  decide +kernel
def t203173 : CertTree := (.branch false t208723 [(3,t208724)])
theorem t203173_ok : checkTreeNode 12 85 15 [1,3,9,0,6,11,8,10,14,2,5] [] [] t203173 = true := by
  dsimp only [t203173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208723_ok,t208724_ok]
  decide +kernel
def t203172 : CertTree := (.conflictDup 2 5 5 8)
theorem t203172_ok : checkTreeNode 12 85 15 [1,3,9,14,6,11,8,10,0,2,5] [] [] t203172 = true := by
  decide +kernel
def t203171 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203171_ok : checkTreeNode 12 85 15 [1,3,9,0,6,11,8,10,0,2,5] [14] [] t203171 = true := by
  decide +kernel
def t203170 : CertTree := (.conflictDup 2 5 7 10)
theorem t203170_ok : checkTreeNode 12 85 15 [1,3,9,11,6,0,8,10,14,2,5] [] [] t203170 = true := by
  decide +kernel
def t203169 : CertTree := (.conflictDup 2 4 4 6)
theorem t203169_ok : checkTreeNode 12 85 15 [1,3,9,11,6,14,8,10,0,2,5] [] [] t203169 = true := by
  decide +kernel
def t203168 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t203168_ok : checkTreeNode 12 85 15 [1,3,9,11,6,0,8,10,0,2,5] [14] [] t203168 = true := by
  decide +kernel
def t203167 : CertTree := (.conflictDup 4 6 8 10)
theorem t203167_ok : checkTreeNode 12 85 15 [1,3,9,0,6,10,8,11,14,2,5] [] [] t203167 = true := by
  decide +kernel
def t203166 : CertTree := (.conflictDup 2 5 5 8)
theorem t203166_ok : checkTreeNode 12 85 15 [1,3,9,14,6,10,8,11,0,2,5] [] [] t203166 = true := by
  decide +kernel
def t203165 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203165_ok : checkTreeNode 12 85 15 [1,3,9,0,6,10,8,11,0,2,5] [14] [] t203165 = true := by
  decide +kernel
def t190367 : CertTree := (.branch false t203182 [(2,t203183)])
theorem t190367_ok : checkTreeNode 12 85 14 [1,3,0,12,6,11,9,13,8,2,5] [] [] t190367 = true := by
  dsimp only [t190367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203182_ok,t203183_ok]
  decide +kernel
def t190366 : CertTree := (.conflictDup 0 3 4 6)
theorem t190366_ok : checkTreeNode 12 85 14 [1,3,13,12,6,11,9,0,8,2,5] [] [] t190366 = true := by
  decide +kernel
def t190365 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190365_ok : checkTreeNode 12 85 14 [1,3,0,12,6,11,9,0,8,2,5] [13] [] t190365 = true := by
  decide +kernel
def t190364 : CertTree := (.conflictDup 5 7 7 10)
theorem t190364_ok : checkTreeNode 12 85 14 [1,3,0,11,6,13,9,12,8,2,5] [] [] t190364 = true := by
  decide +kernel
def t190363 : CertTree := (.conflictDup 1 4 7 11)
theorem t190363_ok : checkTreeNode 12 85 14 [1,3,13,11,6,0,9,12,8,2,5] [] [] t190363 = true := by
  decide +kernel
def t190362 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190362_ok : checkTreeNode 12 85 14 [1,3,0,11,6,0,9,12,8,2,5] [13] [] t190362 = true := by
  decide +kernel
def t190361 : CertTree := (.conflictDup 5 7 7 9)
theorem t190361_ok : checkTreeNode 12 85 14 [1,3,0,11,6,12,9,13,8,2,5] [] [] t190361 = true := by
  decide +kernel
def t190360 : CertTree := (.conflictDup 1 4 4 7)
theorem t190360_ok : checkTreeNode 12 85 14 [1,3,13,11,6,12,9,0,8,2,5] [] [] t190360 = true := by
  decide +kernel
def t190359 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190359_ok : checkTreeNode 12 85 14 [1,3,0,11,6,12,9,0,8,2,5] [13] [] t190359 = true := by
  decide +kernel
def t190358 : CertTree := (.conflictDup 4 6 6 8)
theorem t190358_ok : checkTreeNode 12 85 14 [1,3,0,9,6,13,11,8,10,2,5] [] [] t190358 = true := by
  decide +kernel
def t190357 : CertTree := (.conflictDup 0 3 8 11)
theorem t190357_ok : checkTreeNode 12 85 14 [1,3,13,9,6,0,11,8,10,2,5] [] [] t190357 = true := by
  decide +kernel
def t190356 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190356_ok : checkTreeNode 12 85 14 [1,3,0,9,6,0,11,8,10,2,5] [13] [] t190356 = true := by
  decide +kernel
def t190355 : CertTree := (.branch false t203180 [(2,t203181)])
theorem t190355_ok : checkTreeNode 12 85 14 [1,3,0,9,6,10,12,8,11,2,5] [] [] t190355 = true := by
  dsimp only [t190355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203180_ok,t203181_ok]
  decide +kernel
def t190354 : CertTree := (.branch false t203177 [(3,t203178),(8,t203179)])
theorem t190354_ok : checkTreeNode 12 85 14 [1,3,9,0,6,11,10,8,0,2,5] [] [] t190354 = true := by
  dsimp only [t190354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203177_ok,t203178_ok,t203179_ok]
  decide +kernel
def t190353 : CertTree := (.branch false t203174 [(3,t203175),(8,t203176)])
theorem t190353_ok : checkTreeNode 12 85 14 [1,3,9,0,6,10,11,8,0,2,5] [] [] t190353 = true := by
  dsimp only [t190353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203174_ok,t203175_ok,t203176_ok]
  decide +kernel
def t190352 : CertTree := (.conflictDup 5 7 8 11)
theorem t190352_ok : checkTreeNode 12 85 14 [1,3,11,10,6,12,8,9,13,2,5] [] [] t190352 = true := by
  decide +kernel
def t190351 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t190351_ok : checkTreeNode 12 85 14 [1,3,11,10,6,12,8,9,0,2,5] [13] [] t190351 = true := by
  decide +kernel
def t190350 : CertTree := (.conflictDup 3 6 7 11)
theorem t190350_ok : checkTreeNode 12 85 14 [1,3,0,9,6,13,8,11,10,2,5] [] [] t190350 = true := by
  decide +kernel
def t190349 : CertTree := (.conflictDup 0 3 8 11)
theorem t190349_ok : checkTreeNode 12 85 14 [1,3,13,9,6,0,8,11,10,2,5] [] [] t190349 = true := by
  decide +kernel
def t190348 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190348_ok : checkTreeNode 12 85 14 [1,3,0,9,6,0,8,11,10,2,5] [13] [] t190348 = true := by
  decide +kernel
def t190347 : CertTree := (.branch false t203171 [(3,t203172),(8,t203173)])
theorem t190347_ok : checkTreeNode 12 85 14 [1,3,9,0,6,11,8,10,0,2,5] [] [] t190347 = true := by
  dsimp only [t190347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203171_ok,t203172_ok,t203173_ok]
  decide +kernel
def t190346 : CertTree := (.branch false t203168 [(5,t203169),(8,t203170)])
theorem t190346_ok : checkTreeNode 12 85 14 [1,3,9,11,6,0,8,10,0,2,5] [] [] t190346 = true := by
  dsimp only [t190346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203168_ok,t203169_ok,t203170_ok]
  decide +kernel
def t190345 : CertTree := (.branch false t203165 [(3,t203166),(8,t203167)])
theorem t190345_ok : checkTreeNode 12 85 14 [1,3,9,0,6,10,8,11,0,2,5] [] [] t190345 = true := by
  dsimp only [t190345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203165_ok,t203166_ok,t203167_ok]
  decide +kernel
def t164795 : CertTree := (.conflictDup 5 7 7 9)
theorem t164795_ok : checkTreeNode 12 85 13 [1,3,0,0,6,11,9,12,8,2,5] [] [] t164795 = true := by
  decide +kernel
def t164794 : CertTree := (.branch false t190365 [(2,t190366),(7,t190367)])
theorem t164794_ok : checkTreeNode 12 85 13 [1,3,0,12,6,11,9,0,8,2,5] [] [] t164794 = true := by
  dsimp only [t164794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190365_ok,t190366_ok,t190367_ok]
  decide +kernel
def t164793 : CertTree := (.conflictDup 1 3 8 11)
theorem t164793_ok : checkTreeNode 12 85 13 [1,3,12,0,6,11,9,0,8,2,5] [] [] t164793 = true := by
  decide +kernel
def t164792 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t164792_ok : checkTreeNode 12 85 13 [1,3,0,0,6,11,9,0,8,2,5] [12] [] t164792 = true := by
  decide +kernel
def t164791 : CertTree := (.branch false t190362 [(2,t190363),(5,t190364)])
theorem t164791_ok : checkTreeNode 12 85 13 [1,3,0,11,6,0,9,12,8,2,5] [] [] t164791 = true := by
  dsimp only [t164791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190362_ok,t190363_ok,t190364_ok]
  decide +kernel
def t164790 : CertTree := (.branch false t190359 [(2,t190360),(7,t190361)])
theorem t164790_ok : checkTreeNode 12 85 13 [1,3,0,11,6,12,9,0,8,2,5] [] [] t164790 = true := by
  dsimp only [t164790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190359_ok,t190360_ok,t190361_ok]
  decide +kernel
def t164789 : CertTree := (.conflictDup 1 3 8 11)
theorem t164789_ok : checkTreeNode 12 85 13 [1,3,12,11,6,0,9,0,8,2,5] [] [] t164789 = true := by
  decide +kernel
def t164788 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t164788_ok : checkTreeNode 12 85 13 [1,3,0,11,6,0,9,0,8,2,5] [12] [] t164788 = true := by
  decide +kernel
def t164787 : CertTree := (.conflictDup 5 7 8 11)
theorem t164787_ok : checkTreeNode 12 85 13 [1,3,11,0,6,10,9,8,12,2,5] [] [] t164787 = true := by
  decide +kernel
def t164786 : CertTree := (.conflictDup 0 4 5 8)
theorem t164786_ok : checkTreeNode 12 85 13 [1,3,11,12,6,10,9,8,0,2,5] [] [] t164786 = true := by
  decide +kernel
def t164785 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t164785_ok : checkTreeNode 12 85 13 [1,3,11,0,6,10,9,8,0,2,5] [12] [] t164785 = true := by
  decide +kernel
def t164784 : CertTree := (.conflictDup 4 6 8 11)
theorem t164784_ok : checkTreeNode 12 85 13 [1,3,0,10,6,12,9,8,11,2,5] [] [] t164784 = true := by
  decide +kernel
def t164783 : CertTree := (.conflictDup 0 4 7 11)
theorem t164783_ok : checkTreeNode 12 85 13 [1,3,12,10,6,0,9,8,11,2,5] [] [] t164783 = true := by
  decide +kernel
def t164782 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t164782_ok : checkTreeNode 12 85 13 [1,3,0,10,6,0,9,8,11,2,5] [12] [] t164782 = true := by
  decide +kernel
def t164781 : CertTree := (.conflictDup 1 3 8 10)
theorem t164781_ok : checkTreeNode 12 85 13 [1,3,11,10,6,0,9,8,12,2,5] [] [] t164781 = true := by
  decide +kernel
def t164780 : CertTree := (.conflictDup 2 4 5 7)
theorem t164780_ok : checkTreeNode 12 85 13 [1,3,11,10,6,12,9,8,0,2,5] [] [] t164780 = true := by
  decide +kernel
def t164779 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t164779_ok : checkTreeNode 12 85 13 [1,3,11,10,6,0,9,8,0,2,5] [12] [] t164779 = true := by
  decide +kernel
def t164778 : CertTree := (.conflictDup 5 7 8 11)
theorem t164778_ok : checkTreeNode 12 85 13 [1,3,0,11,6,9,10,8,12,2,5] [] [] t164778 = true := by
  decide +kernel
def t164777 : CertTree := (.conflictDup 0 4 5 8)
theorem t164777_ok : checkTreeNode 12 85 13 [1,3,12,11,6,9,10,8,0,2,5] [] [] t164777 = true := by
  decide +kernel
def t164776 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164776_ok : checkTreeNode 12 85 13 [1,3,0,11,6,9,10,8,0,2,5] [12] [] t164776 = true := by
  decide +kernel
def t164775 : CertTree := (.conflictDup 5 7 7 10)
theorem t164775_ok : checkTreeNode 12 85 13 [1,3,0,10,6,9,12,8,11,2,5] [] [] t164775 = true := by
  decide +kernel
def t164774 : CertTree := (.conflictDup 0 4 7 11)
theorem t164774_ok : checkTreeNode 12 85 13 [1,3,12,10,6,9,0,8,11,2,5] [] [] t164774 = true := by
  decide +kernel
def t164773 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t164773_ok : checkTreeNode 12 85 13 [1,3,0,10,6,9,0,8,11,2,5] [12] [] t164773 = true := by
  decide +kernel
def t164772 : CertTree := (.conflictDup 6 8 8 11)
theorem t164772_ok : checkTreeNode 12 85 13 [1,3,0,10,6,9,11,8,12,2,5] [] [] t164772 = true := by
  decide +kernel
def t164771 : CertTree := (.conflictDup 2 5 5 8)
theorem t164771_ok : checkTreeNode 12 85 13 [1,3,12,10,6,9,11,8,0,2,5] [] [] t164771 = true := by
  decide +kernel
def t164770 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164770_ok : checkTreeNode 12 85 13 [1,3,0,10,6,9,11,8,0,2,5] [12] [] t164770 = true := by
  decide +kernel
def t164769 : CertTree := (.conflictDup 6 8 8 11)
theorem t164769_ok : checkTreeNode 12 85 13 [1,3,10,0,6,9,11,8,12,2,5] [] [] t164769 = true := by
  decide +kernel
def t164768 : CertTree := (.conflictDup 2 5 5 8)
theorem t164768_ok : checkTreeNode 12 85 13 [1,3,10,12,6,9,11,8,0,2,5] [] [] t164768 = true := by
  decide +kernel
def t164767 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t164767_ok : checkTreeNode 12 85 13 [1,3,10,0,6,9,11,8,0,2,5] [12] [] t164767 = true := by
  decide +kernel
def t164766 : CertTree := (.conflictDup 0 3 8 10)
theorem t164766_ok : checkTreeNode 12 85 13 [1,3,10,11,6,9,0,8,12,2,5] [] [] t164766 = true := by
  decide +kernel
def t164765 : CertTree := (.conflictDup 2 4 5 7)
theorem t164765_ok : checkTreeNode 12 85 13 [1,3,10,11,6,9,12,8,0,2,5] [] [] t164765 = true := by
  decide +kernel
def t164764 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t164764_ok : checkTreeNode 12 85 13 [1,3,10,11,6,9,0,8,0,2,5] [12] [] t164764 = true := by
  decide +kernel
def t164763 : CertTree := (.branch false t190356 [(2,t190357),(5,t190358)])
theorem t164763_ok : checkTreeNode 12 85 13 [1,3,0,9,6,0,11,8,10,2,5] [] [] t164763 = true := by
  dsimp only [t164763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190356_ok,t190357_ok,t190358_ok]
  decide +kernel
def t164762 : CertTree := (.conflictDup 4 7 7 11)
theorem t164762_ok : checkTreeNode 12 85 13 [1,3,0,9,6,11,10,8,12,2,5] [] [] t164762 = true := by
  decide +kernel
def t164761 : CertTree := (.conflictDup 2 4 5 7)
theorem t164761_ok : checkTreeNode 12 85 13 [1,3,12,9,6,11,10,8,0,2,5] [] [] t164761 = true := by
  decide +kernel
def t164760 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164760_ok : checkTreeNode 12 85 13 [1,3,0,9,6,11,10,8,0,2,5] [12] [] t164760 = true := by
  decide +kernel
def t164759 : CertTree := (.advance 8 10 t190355)
theorem t164759_ok : checkTreeNode 12 85 13 [1,3,0,9,6,10,12,8,11,2,5] [] [] t164759 = true := by
  dsimp only [t164759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190355_ok]
  decide +kernel
def t164758 : CertTree := (.conflictDup 2 4 7 10)
theorem t164758_ok : checkTreeNode 12 85 13 [1,3,12,9,6,10,0,8,11,2,5] [] [] t164758 = true := by
  decide +kernel
def t164757 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t164757_ok : checkTreeNode 12 85 13 [1,3,0,9,6,10,0,8,11,2,5] [12] [] t164757 = true := by
  decide +kernel
def t164756 : CertTree := (.conflictDup 6 8 8 11)
theorem t164756_ok : checkTreeNode 12 85 13 [1,3,0,9,6,10,11,8,12,2,5] [] [] t164756 = true := by
  decide +kernel
def t164755 : CertTree := (.conflictDup 2 4 5 7)
theorem t164755_ok : checkTreeNode 12 85 13 [1,3,12,9,6,10,11,8,0,2,5] [] [] t164755 = true := by
  decide +kernel
def t164754 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164754_ok : checkTreeNode 12 85 13 [1,3,0,9,6,10,11,8,0,2,5] [12] [] t164754 = true := by
  decide +kernel
def t164753 : CertTree := (.advance 0 3 t190354)
theorem t164753_ok : checkTreeNode 12 85 13 [1,3,9,0,6,11,10,8,0,2,5] [] [] t164753 = true := by
  dsimp only [t164753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190354_ok]
  decide +kernel
def t164752 : CertTree := (.advance 0 3 t190353)
theorem t164752_ok : checkTreeNode 12 85 13 [1,3,9,0,6,10,11,8,0,2,5] [] [] t164752 = true := by
  dsimp only [t164752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190353_ok]
  decide +kernel
def t164751 : CertTree := (.conflictDup 1 3 8 10)
theorem t164751_ok : checkTreeNode 12 85 13 [1,3,11,0,6,10,8,9,12,2,5] [] [] t164751 = true := by
  decide +kernel
def t164750 : CertTree := (.conflictDup 0 4 5 8)
theorem t164750_ok : checkTreeNode 12 85 13 [1,3,11,12,6,10,8,9,0,2,5] [] [] t164750 = true := by
  decide +kernel
def t164749 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t164749_ok : checkTreeNode 12 85 13 [1,3,11,0,6,10,8,9,0,2,5] [12] [] t164749 = true := by
  decide +kernel
def t164748 : CertTree := (.conflictDup 4 6 8 11)
theorem t164748_ok : checkTreeNode 12 85 13 [1,3,0,10,6,12,8,9,11,2,5] [] [] t164748 = true := by
  decide +kernel
def t164747 : CertTree := (.conflictDup 2 4 7 10)
theorem t164747_ok : checkTreeNode 12 85 13 [1,3,12,10,6,0,8,9,11,2,5] [] [] t164747 = true := by
  decide +kernel
def t164746 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t164746_ok : checkTreeNode 12 85 13 [1,3,0,10,6,0,8,9,11,2,5] [12] [] t164746 = true := by
  decide +kernel
def t164745 : CertTree := (.conflictDup 1 3 8 10)
theorem t164745_ok : checkTreeNode 12 85 13 [1,3,11,10,6,0,8,9,12,2,5] [] [] t164745 = true := by
  decide +kernel
def t164744 : CertTree := (.branch false t190351 [(8,t190352)])
theorem t164744_ok : checkTreeNode 12 85 13 [1,3,11,10,6,12,8,9,0,2,5] [] [] t164744 = true := by
  dsimp only [t164744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190351_ok,t190352_ok]
  decide +kernel
def t164743 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t164743_ok : checkTreeNode 12 85 13 [1,3,11,10,6,0,8,9,0,2,5] [12] [] t164743 = true := by
  decide +kernel
def t164742 : CertTree := (.conflictDup 3 6 7 10)
theorem t164742_ok : checkTreeNode 12 85 13 [1,3,0,10,6,9,8,12,11,2,5] [] [] t164742 = true := by
  decide +kernel
def t164741 : CertTree := (.conflictDup 1 3 4 6)
theorem t164741_ok : checkTreeNode 12 85 13 [1,3,12,10,6,9,8,0,11,2,5] [] [] t164741 = true := by
  decide +kernel
def t164740 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164740_ok : checkTreeNode 12 85 13 [1,3,0,10,6,9,8,0,11,2,5] [12] [] t164740 = true := by
  decide +kernel
def t164739 : CertTree := (.conflictDup 6 8 8 11)
theorem t164739_ok : checkTreeNode 12 85 13 [1,3,0,10,6,9,8,11,12,2,5] [] [] t164739 = true := by
  decide +kernel
def t164738 : CertTree := (.conflictDup 2 5 5 8)
theorem t164738_ok : checkTreeNode 12 85 13 [1,3,12,10,6,9,8,11,0,2,5] [] [] t164738 = true := by
  decide +kernel
def t164737 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164737_ok : checkTreeNode 12 85 13 [1,3,0,10,6,9,8,11,0,2,5] [12] [] t164737 = true := by
  decide +kernel
def t164736 : CertTree := (.conflictDup 6 8 8 11)
theorem t164736_ok : checkTreeNode 12 85 13 [1,3,10,0,6,9,8,11,12,2,5] [] [] t164736 = true := by
  decide +kernel
def t164735 : CertTree := (.conflictDup 2 5 5 8)
theorem t164735_ok : checkTreeNode 12 85 13 [1,3,10,12,6,9,8,11,0,2,5] [] [] t164735 = true := by
  decide +kernel
def t164734 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t164734_ok : checkTreeNode 12 85 13 [1,3,10,0,6,9,8,11,0,2,5] [12] [] t164734 = true := by
  decide +kernel
def t164733 : CertTree := (.branch false t190348 [(2,t190349),(5,t190350)])
theorem t164733_ok : checkTreeNode 12 85 13 [1,3,0,9,6,0,8,11,10,2,5] [] [] t164733 = true := by
  dsimp only [t164733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190348_ok,t190349_ok,t190350_ok]
  decide +kernel
def t164732 : CertTree := (.conflictDup 5 7 8 11)
theorem t164732_ok : checkTreeNode 12 85 13 [1,3,0,9,6,11,8,10,12,2,5] [] [] t164732 = true := by
  decide +kernel
def t164731 : CertTree := (.conflictDup 0 4 4 7)
theorem t164731_ok : checkTreeNode 12 85 13 [1,3,12,9,6,11,8,10,0,2,5] [] [] t164731 = true := by
  decide +kernel
def t164730 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164730_ok : checkTreeNode 12 85 13 [1,3,0,9,6,11,8,10,0,2,5] [12] [] t164730 = true := by
  decide +kernel
def t164729 : CertTree := (.conflictDup 6 8 8 11)
theorem t164729_ok : checkTreeNode 12 85 13 [1,3,0,9,6,10,8,11,12,2,5] [] [] t164729 = true := by
  decide +kernel
def t164728 : CertTree := (.conflictDup 1 4 4 7)
theorem t164728_ok : checkTreeNode 12 85 13 [1,3,12,9,6,10,8,11,0,2,5] [] [] t164728 = true := by
  decide +kernel
def t164727 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164727_ok : checkTreeNode 12 85 13 [1,3,0,9,6,10,8,11,0,2,5] [12] [] t164727 = true := by
  decide +kernel
def t164726 : CertTree := (.advance 0 3 t190347)
theorem t164726_ok : checkTreeNode 12 85 13 [1,3,9,0,6,11,8,10,0,2,5] [] [] t164726 = true := by
  dsimp only [t164726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190347_ok]
  decide +kernel
def t164725 : CertTree := (.advance 0 3 t190346)
theorem t164725_ok : checkTreeNode 12 85 13 [1,3,9,11,6,0,8,10,0,2,5] [] [] t164725 = true := by
  dsimp only [t164725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190346_ok]
  decide +kernel
def t164724 : CertTree := (.advance 0 3 t190345)
theorem t164724_ok : checkTreeNode 12 85 13 [1,3,9,0,6,10,8,11,0,2,5] [] [] t164724 = true := by
  dsimp only [t164724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190345_ok]
  decide +kernel
def t127870 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t127870_ok : checkTreeNode 12 85 12 [1,3,0,0,6,0,9,11,8,2,5] [] [] t127870 = true := by
  decide +kernel
def t127869 : CertTree := (.branch false t164792 [(2,t164793),(3,t164794),(7,t164795)])
theorem t127869_ok : checkTreeNode 12 85 12 [1,3,0,0,6,11,9,0,8,2,5] [] [] t127869 = true := by
  dsimp only [t127869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164792_ok,t164793_ok,t164794_ok,t164795_ok]
  decide +kernel
def t127868 : CertTree := (.branch false t164788 [(2,t164789),(5,t164790),(7,t164791)])
theorem t127868_ok : checkTreeNode 12 85 12 [1,3,0,11,6,0,9,0,8,2,5] [] [] t127868 = true := by
  dsimp only [t127868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164788_ok,t164789_ok,t164790_ok,t164791_ok]
  decide +kernel
def t127867 : CertTree := (.conflictDup 0 3 8 11)
theorem t127867_ok : checkTreeNode 12 85 12 [1,3,11,0,6,0,9,0,8,2,5] [] [] t127867 = true := by
  decide +kernel
def t127866 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t127866_ok : checkTreeNode 12 85 12 [1,3,0,0,6,0,9,0,8,2,5] [11] [] t127866 = true := by
  decide +kernel
def t127865 : CertTree := (.conflictDup 5 7 7 9)
theorem t127865_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,9,8,11,2,5] [] [] t127865 = true := by
  decide +kernel
def t127864 : CertTree := (.conflictDup 3 5 6 8)
theorem t127864_ok : checkTreeNode 12 85 12 [1,3,0,11,6,10,9,8,0,2,5] [] [] t127864 = true := by
  decide +kernel
def t127863 : CertTree := (.branch false t164785 [(3,t164786),(8,t164787)])
theorem t127863_ok : checkTreeNode 12 85 12 [1,3,11,0,6,10,9,8,0,2,5] [] [] t127863 = true := by
  dsimp only [t127863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164785_ok,t164786_ok,t164787_ok]
  decide +kernel
def t127862 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127862_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,9,8,0,2,5] [11] [] t127862 = true := by
  decide +kernel
def t127861 : CertTree := (.branch false t164782 [(2,t164783),(5,t164784)])
theorem t127861_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,9,8,11,2,5] [] [] t127861 = true := by
  dsimp only [t127861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164782_ok,t164783_ok,t164784_ok]
  decide +kernel
def t127860 : CertTree := (.conflictDup 4 6 6 8)
theorem t127860_ok : checkTreeNode 12 85 12 [1,3,0,10,6,11,9,8,0,2,5] [] [] t127860 = true := by
  decide +kernel
def t127859 : CertTree := (.branch false t164779 [(5,t164780),(8,t164781)])
theorem t127859_ok : checkTreeNode 12 85 12 [1,3,11,10,6,0,9,8,0,2,5] [] [] t127859 = true := by
  dsimp only [t127859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164779_ok,t164780_ok,t164781_ok]
  decide +kernel
def t127858 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127858_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,9,8,0,2,5] [11] [] t127858 = true := by
  decide +kernel
def t127857 : CertTree := (.conflictDup 1 3 8 10)
theorem t127857_ok : checkTreeNode 12 85 12 [1,3,10,0,6,0,9,8,11,2,5] [] [] t127857 = true := by
  decide +kernel
def t127856 : CertTree := (.conflictDup 4 6 6 8)
theorem t127856_ok : checkTreeNode 12 85 12 [1,3,10,0,6,11,9,8,0,2,5] [] [] t127856 = true := by
  decide +kernel
def t127855 : CertTree := (.conflictDup 3 5 6 8)
theorem t127855_ok : checkTreeNode 12 85 12 [1,3,10,11,6,0,9,8,0,2,5] [] [] t127855 = true := by
  decide +kernel
def t127854 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t127854_ok : checkTreeNode 12 85 12 [1,3,10,0,6,0,9,8,0,2,5] [11] [] t127854 = true := by
  decide +kernel
def t127853 : CertTree := (.conflictDup 5 7 7 10)
theorem t127853_ok : checkTreeNode 12 85 12 [1,3,0,0,6,9,11,8,10,2,5] [] [] t127853 = true := by
  decide +kernel
def t127852 : CertTree := (.conflictDup 3 5 8 11)
theorem t127852_ok : checkTreeNode 12 85 12 [1,3,0,11,6,9,0,8,10,2,5] [] [] t127852 = true := by
  decide +kernel
def t127851 : CertTree := (.conflictDup 0 3 4 6)
theorem t127851_ok : checkTreeNode 12 85 12 [1,3,11,0,6,9,0,8,10,2,5] [] [] t127851 = true := by
  decide +kernel
def t127850 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t127850_ok : checkTreeNode 12 85 12 [1,3,0,0,6,9,0,8,10,2,5] [11] [] t127850 = true := by
  decide +kernel
def t127849 : CertTree := (.conflictDup 6 8 8 11)
theorem t127849_ok : checkTreeNode 12 85 12 [1,3,0,0,6,9,10,8,11,2,5] [] [] t127849 = true := by
  decide +kernel
def t127848 : CertTree := (.branch false t164776 [(2,t164777),(8,t164778)])
theorem t127848_ok : checkTreeNode 12 85 12 [1,3,0,11,6,9,10,8,0,2,5] [] [] t127848 = true := by
  dsimp only [t127848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164776_ok,t164777_ok,t164778_ok]
  decide +kernel
def t127847 : CertTree := (.conflictDup 0 3 4 6)
theorem t127847_ok : checkTreeNode 12 85 12 [1,3,11,0,6,9,10,8,0,2,5] [] [] t127847 = true := by
  decide +kernel
def t127846 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127846_ok : checkTreeNode 12 85 12 [1,3,0,0,6,9,10,8,0,2,5] [11] [] t127846 = true := by
  decide +kernel
def t127845 : CertTree := (.branch false t164773 [(2,t164774),(6,t164775)])
theorem t127845_ok : checkTreeNode 12 85 12 [1,3,0,10,6,9,0,8,11,2,5] [] [] t127845 = true := by
  dsimp only [t127845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164773_ok,t164774_ok,t164775_ok]
  decide +kernel
def t127844 : CertTree := (.branch false t164770 [(2,t164771),(8,t164772)])
theorem t127844_ok : checkTreeNode 12 85 12 [1,3,0,10,6,9,11,8,0,2,5] [] [] t127844 = true := by
  dsimp only [t127844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164770_ok,t164771_ok,t164772_ok]
  decide +kernel
def t127843 : CertTree := (.conflictDup 0 3 4 6)
theorem t127843_ok : checkTreeNode 12 85 12 [1,3,11,10,6,9,0,8,0,2,5] [] [] t127843 = true := by
  decide +kernel
def t127842 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127842_ok : checkTreeNode 12 85 12 [1,3,0,10,6,9,0,8,0,2,5] [11] [] t127842 = true := by
  decide +kernel
def t127841 : CertTree := (.conflictDup 1 3 8 10)
theorem t127841_ok : checkTreeNode 12 85 12 [1,3,10,0,6,9,0,8,11,2,5] [] [] t127841 = true := by
  decide +kernel
def t127840 : CertTree := (.branch false t164767 [(3,t164768),(8,t164769)])
theorem t127840_ok : checkTreeNode 12 85 12 [1,3,10,0,6,9,11,8,0,2,5] [] [] t127840 = true := by
  dsimp only [t127840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164767_ok,t164768_ok,t164769_ok]
  decide +kernel
def t127839 : CertTree := (.branch false t164764 [(6,t164765),(8,t164766)])
theorem t127839_ok : checkTreeNode 12 85 12 [1,3,10,11,6,9,0,8,0,2,5] [] [] t127839 = true := by
  dsimp only [t127839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164764_ok,t164765_ok,t164766_ok]
  decide +kernel
def t127838 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t127838_ok : checkTreeNode 12 85 12 [1,3,10,0,6,9,0,8,0,2,5] [11] [] t127838 = true := by
  decide +kernel
def t127837 : CertTree := (.advance 8 10 t164763)
theorem t127837_ok : checkTreeNode 12 85 12 [1,3,0,9,6,0,11,8,10,2,5] [] [] t127837 = true := by
  dsimp only [t127837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164763_ok]
  decide +kernel
def t127836 : CertTree := (.conflictDup 4 6 8 11)
theorem t127836_ok : checkTreeNode 12 85 12 [1,3,0,9,6,11,0,8,10,2,5] [] [] t127836 = true := by
  decide +kernel
def t127835 : CertTree := (.conflictDup 2 4 7 10)
theorem t127835_ok : checkTreeNode 12 85 12 [1,3,11,9,6,0,0,8,10,2,5] [] [] t127835 = true := by
  decide +kernel
def t127834 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t127834_ok : checkTreeNode 12 85 12 [1,3,0,9,6,0,0,8,10,2,5] [11] [] t127834 = true := by
  decide +kernel
def t127833 : CertTree := (.conflictDup 6 8 8 11)
theorem t127833_ok : checkTreeNode 12 85 12 [1,3,0,9,6,0,10,8,11,2,5] [] [] t127833 = true := by
  decide +kernel
def t127832 : CertTree := (.branch false t164760 [(2,t164761),(8,t164762)])
theorem t127832_ok : checkTreeNode 12 85 12 [1,3,0,9,6,11,10,8,0,2,5] [] [] t127832 = true := by
  dsimp only [t127832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164760_ok,t164761_ok,t164762_ok]
  decide +kernel
def t127831 : CertTree := (.conflictDup 0 3 3 5)
theorem t127831_ok : checkTreeNode 12 85 12 [1,3,11,9,6,0,10,8,0,2,5] [] [] t127831 = true := by
  decide +kernel
def t127830 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127830_ok : checkTreeNode 12 85 12 [1,3,0,9,6,0,10,8,0,2,5] [11] [] t127830 = true := by
  decide +kernel
def t127829 : CertTree := (.branch false t164757 [(2,t164758),(6,t164759)])
theorem t127829_ok : checkTreeNode 12 85 12 [1,3,0,9,6,10,0,8,11,2,5] [] [] t127829 = true := by
  dsimp only [t127829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164757_ok,t164758_ok,t164759_ok]
  decide +kernel
def t127828 : CertTree := (.branch false t164754 [(2,t164755),(8,t164756)])
theorem t127828_ok : checkTreeNode 12 85 12 [1,3,0,9,6,10,11,8,0,2,5] [] [] t127828 = true := by
  dsimp only [t127828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164754_ok,t164755_ok,t164756_ok]
  decide +kernel
def t127827 : CertTree := (.conflictDup 0 3 3 5)
theorem t127827_ok : checkTreeNode 12 85 12 [1,3,11,9,6,10,0,8,0,2,5] [] [] t127827 = true := by
  decide +kernel
def t127826 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127826_ok : checkTreeNode 12 85 12 [1,3,0,9,6,10,0,8,0,2,5] [11] [] t127826 = true := by
  decide +kernel
def t127825 : CertTree := (.conflictDup 6 8 8 11)
theorem t127825_ok : checkTreeNode 12 85 12 [1,3,9,0,6,0,10,8,11,2,5] [] [] t127825 = true := by
  decide +kernel
def t127824 : CertTree := (.advance 1 3 t164753)
theorem t127824_ok : checkTreeNode 12 85 12 [1,3,9,0,6,11,10,8,0,2,5] [] [] t127824 = true := by
  dsimp only [t127824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164753_ok]
  decide +kernel
def t127823 : CertTree := (.dual 10003 [(1429,p 0x5cb4a04a4e4473143188),(1428,p 0x318c)] [])
theorem t127823_ok : checkTreeNode 12 85 12 [1,3,9,11,6,0,10,8,0,2,5] [] [] t127823 = true := by
  decide +kernel
def t127822 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t127822_ok : checkTreeNode 12 85 12 [1,3,9,0,6,0,10,8,0,2,5] [11] [] t127822 = true := by
  decide +kernel
def t127821 : CertTree := (.conflictDup 0 3 8 10)
theorem t127821_ok : checkTreeNode 12 85 12 [1,3,9,0,6,10,0,8,11,2,5] [] [] t127821 = true := by
  decide +kernel
def t127820 : CertTree := (.advance 1 3 t164752)
theorem t127820_ok : checkTreeNode 12 85 12 [1,3,9,0,6,10,11,8,0,2,5] [] [] t127820 = true := by
  dsimp only [t127820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164752_ok]
  decide +kernel
def t127819 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t127819_ok : checkTreeNode 12 85 12 [1,3,9,11,6,10,0,8,0,2,5] [] [] t127819 = true := by
  decide +kernel
def t127818 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t127818_ok : checkTreeNode 12 85 12 [1,3,9,0,6,10,0,8,0,2,5] [11] [] t127818 = true := by
  decide +kernel
def t127817 : CertTree := (.conflictDup 5 7 8 11)
theorem t127817_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,8,9,11,2,5] [] [] t127817 = true := by
  decide +kernel
def t127816 : CertTree := (.conflictDup 3 5 6 8)
theorem t127816_ok : checkTreeNode 12 85 12 [1,3,0,11,6,10,8,9,0,2,5] [] [] t127816 = true := by
  decide +kernel
def t127815 : CertTree := (.branch false t164749 [(3,t164750),(8,t164751)])
theorem t127815_ok : checkTreeNode 12 85 12 [1,3,11,0,6,10,8,9,0,2,5] [] [] t127815 = true := by
  dsimp only [t127815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164749_ok,t164750_ok,t164751_ok]
  decide +kernel
def t127814 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127814_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,8,9,0,2,5] [11] [] t127814 = true := by
  decide +kernel
def t127813 : CertTree := (.branch false t164746 [(2,t164747),(5,t164748)])
theorem t127813_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,8,9,11,2,5] [] [] t127813 = true := by
  dsimp only [t127813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164746_ok,t164747_ok,t164748_ok]
  decide +kernel
def t127812 : CertTree := (.conflictDup 4 6 6 8)
theorem t127812_ok : checkTreeNode 12 85 12 [1,3,0,10,6,11,8,9,0,2,5] [] [] t127812 = true := by
  decide +kernel
def t127811 : CertTree := (.branch false t164743 [(5,t164744),(8,t164745)])
theorem t127811_ok : checkTreeNode 12 85 12 [1,3,11,10,6,0,8,9,0,2,5] [] [] t127811 = true := by
  dsimp only [t127811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164743_ok,t164744_ok,t164745_ok]
  decide +kernel
def t127810 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127810_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,8,9,0,2,5] [11] [] t127810 = true := by
  decide +kernel
def t127809 : CertTree := (.conflictDup 1 3 8 10)
theorem t127809_ok : checkTreeNode 12 85 12 [1,3,10,0,6,0,8,9,11,2,5] [] [] t127809 = true := by
  decide +kernel
def t127808 : CertTree := (.conflictDup 4 6 6 8)
theorem t127808_ok : checkTreeNode 12 85 12 [1,3,10,0,6,11,8,9,0,2,5] [] [] t127808 = true := by
  decide +kernel
def t127807 : CertTree := (.conflictDup 3 5 6 8)
theorem t127807_ok : checkTreeNode 12 85 12 [1,3,10,11,6,0,8,9,0,2,5] [] [] t127807 = true := by
  decide +kernel
def t127806 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t127806_ok : checkTreeNode 12 85 12 [1,3,10,0,6,0,8,9,0,2,5] [11] [] t127806 = true := by
  decide +kernel
def t127805 : CertTree := (.conflictDup 6 8 8 11)
theorem t127805_ok : checkTreeNode 12 85 12 [1,3,0,0,6,9,8,10,11,2,5] [] [] t127805 = true := by
  decide +kernel
def t127804 : CertTree := (.conflictDup 3 5 5 7)
theorem t127804_ok : checkTreeNode 12 85 12 [1,3,0,11,6,9,8,10,0,2,5] [] [] t127804 = true := by
  decide +kernel
def t127803 : CertTree := (.conflictDup 0 3 4 6)
theorem t127803_ok : checkTreeNode 12 85 12 [1,3,11,0,6,9,8,10,0,2,5] [] [] t127803 = true := by
  decide +kernel
def t127802 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127802_ok : checkTreeNode 12 85 12 [1,3,0,0,6,9,8,10,0,2,5] [11] [] t127802 = true := by
  decide +kernel
def t127801 : CertTree := (.branch false t164740 [(2,t164741),(7,t164742)])
theorem t127801_ok : checkTreeNode 12 85 12 [1,3,0,10,6,9,8,0,11,2,5] [] [] t127801 = true := by
  dsimp only [t127801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164740_ok,t164741_ok,t164742_ok]
  decide +kernel
def t127800 : CertTree := (.branch false t164737 [(2,t164738),(8,t164739)])
theorem t127800_ok : checkTreeNode 12 85 12 [1,3,0,10,6,9,8,11,0,2,5] [] [] t127800 = true := by
  dsimp only [t127800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164737_ok,t164738_ok,t164739_ok]
  decide +kernel
def t127799 : CertTree := (.conflictDup 0 3 4 6)
theorem t127799_ok : checkTreeNode 12 85 12 [1,3,11,10,6,9,8,0,0,2,5] [] [] t127799 = true := by
  decide +kernel
def t127798 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127798_ok : checkTreeNode 12 85 12 [1,3,0,10,6,9,8,0,0,2,5] [11] [] t127798 = true := by
  decide +kernel
def t127797 : CertTree := (.conflictDup 1 3 8 10)
theorem t127797_ok : checkTreeNode 12 85 12 [1,3,10,0,6,9,8,0,11,2,5] [] [] t127797 = true := by
  decide +kernel
def t127796 : CertTree := (.branch false t164734 [(3,t164735),(8,t164736)])
theorem t127796_ok : checkTreeNode 12 85 12 [1,3,10,0,6,9,8,11,0,2,5] [] [] t127796 = true := by
  dsimp only [t127796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164734_ok,t164735_ok,t164736_ok]
  decide +kernel
def t127795 : CertTree := (.conflictDup 3 5 5 7)
theorem t127795_ok : checkTreeNode 12 85 12 [1,3,10,11,6,9,8,0,0,2,5] [] [] t127795 = true := by
  decide +kernel
def t127794 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t127794_ok : checkTreeNode 12 85 12 [1,3,10,0,6,9,8,0,0,2,5] [11] [] t127794 = true := by
  decide +kernel
def t127793 : CertTree := (.advance 8 10 t164733)
theorem t127793_ok : checkTreeNode 12 85 12 [1,3,0,9,6,0,8,11,10,2,5] [] [] t127793 = true := by
  dsimp only [t127793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164733_ok]
  decide +kernel
def t127792 : CertTree := (.conflictDup 4 6 8 11)
theorem t127792_ok : checkTreeNode 12 85 12 [1,3,0,9,6,11,8,0,10,2,5] [] [] t127792 = true := by
  decide +kernel
def t127791 : CertTree := (.conflictDup 0 3 3 5)
theorem t127791_ok : checkTreeNode 12 85 12 [1,3,11,9,6,0,8,0,10,2,5] [] [] t127791 = true := by
  decide +kernel
def t127790 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t127790_ok : checkTreeNode 12 85 12 [1,3,0,9,6,0,8,0,10,2,5] [11] [] t127790 = true := by
  decide +kernel
def t127789 : CertTree := (.conflictDup 6 8 8 11)
theorem t127789_ok : checkTreeNode 12 85 12 [1,3,0,9,6,0,8,10,11,2,5] [] [] t127789 = true := by
  decide +kernel
def t127788 : CertTree := (.branch false t164730 [(2,t164731),(8,t164732)])
theorem t127788_ok : checkTreeNode 12 85 12 [1,3,0,9,6,11,8,10,0,2,5] [] [] t127788 = true := by
  dsimp only [t127788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164730_ok,t164731_ok,t164732_ok]
  decide +kernel
def t127787 : CertTree := (.conflictDup 0 3 3 5)
theorem t127787_ok : checkTreeNode 12 85 12 [1,3,11,9,6,0,8,10,0,2,5] [] [] t127787 = true := by
  decide +kernel
def t127786 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127786_ok : checkTreeNode 12 85 12 [1,3,0,9,6,0,8,10,0,2,5] [11] [] t127786 = true := by
  decide +kernel
def t127785 : CertTree := (.conflictDup 5 7 8 11)
theorem t127785_ok : checkTreeNode 12 85 12 [1,3,0,9,6,10,8,0,11,2,5] [] [] t127785 = true := by
  decide +kernel
def t127784 : CertTree := (.branch false t164727 [(2,t164728),(8,t164729)])
theorem t127784_ok : checkTreeNode 12 85 12 [1,3,0,9,6,10,8,11,0,2,5] [] [] t127784 = true := by
  dsimp only [t127784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164727_ok,t164728_ok,t164729_ok]
  decide +kernel
def t127783 : CertTree := (.conflictDup 0 4 4 7)
theorem t127783_ok : checkTreeNode 12 85 12 [1,3,11,9,6,10,8,0,0,2,5] [] [] t127783 = true := by
  decide +kernel
def t127782 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127782_ok : checkTreeNode 12 85 12 [1,3,0,9,6,10,8,0,0,2,5] [11] [] t127782 = true := by
  decide +kernel
def t127781 : CertTree := (.conflictDup 6 8 8 11)
theorem t127781_ok : checkTreeNode 12 85 12 [1,3,9,0,6,0,8,10,11,2,5] [] [] t127781 = true := by
  decide +kernel
def t127780 : CertTree := (.advance 1 3 t164726)
theorem t127780_ok : checkTreeNode 12 85 12 [1,3,9,0,6,11,8,10,0,2,5] [] [] t127780 = true := by
  dsimp only [t127780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164726_ok]
  decide +kernel
def t127779 : CertTree := (.advance 1 3 t164725)
theorem t127779_ok : checkTreeNode 12 85 12 [1,3,9,11,6,0,8,10,0,2,5] [] [] t127779 = true := by
  dsimp only [t127779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164725_ok]
  decide +kernel
def t127778 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t127778_ok : checkTreeNode 12 85 12 [1,3,9,0,6,0,8,10,0,2,5] [11] [] t127778 = true := by
  decide +kernel
def t127777 : CertTree := (.conflictDup 5 7 8 11)
theorem t127777_ok : checkTreeNode 12 85 12 [1,3,9,0,6,10,8,0,11,2,5] [] [] t127777 = true := by
  decide +kernel
def t127776 : CertTree := (.advance 1 3 t164724)
theorem t127776_ok : checkTreeNode 12 85 12 [1,3,9,0,6,10,8,11,0,2,5] [] [] t127776 = true := by
  dsimp only [t127776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164724_ok]
  decide +kernel
def t127775 : CertTree := (.conflictDup 0 4 4 7)
theorem t127775_ok : checkTreeNode 12 85 12 [1,3,9,11,6,10,8,0,0,2,5] [] [] t127775 = true := by
  decide +kernel
def t127774 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t127774_ok : checkTreeNode 12 85 12 [1,3,9,0,6,10,8,0,0,2,5] [11] [] t127774 = true := by
  decide +kernel
def t90646 : CertTree := (.branch false t127866 [(2,t127867),(3,t127868),(5,t127869),(7,t127870)])
theorem t90646_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,9,0,8,2,5] [] [] t90646 = true := by
  dsimp only [t90646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127866_ok,t127867_ok,t127868_ok,t127869_ok,t127870_ok]
  decide +kernel
def t90645 : CertTree := (.conflictDup 6 8 8 11)
theorem t90645_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,9,8,10,2,5] [] [] t90645 = true := by
  decide +kernel
def t90644 : CertTree := (.branch false t127862 [(2,t127863),(3,t127864),(8,t127865)])
theorem t90644_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,9,8,0,2,5] [] [] t90644 = true := by
  dsimp only [t90644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127862_ok,t127863_ok,t127864_ok,t127865_ok]
  decide +kernel
def t90643 : CertTree := (.branch false t127858 [(2,t127859),(5,t127860),(8,t127861)])
theorem t90643_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,9,8,0,2,5] [] [] t90643 = true := by
  dsimp only [t90643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127858_ok,t127859_ok,t127860_ok,t127861_ok]
  decide +kernel
def t90642 : CertTree := (.branch false t127854 [(3,t127855),(5,t127856),(8,t127857)])
theorem t90642_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,9,8,0,2,5] [] [] t90642 = true := by
  dsimp only [t90642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127854_ok,t127855_ok,t127856_ok,t127857_ok]
  decide +kernel
def t90641 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90641_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,9,8,0,2,5] [10] [] t90641 = true := by
  decide +kernel
def t90640 : CertTree := (.branch false t127850 [(2,t127851),(3,t127852),(6,t127853)])
theorem t90640_ok : checkTreeNode 12 85 11 [1,3,0,0,6,9,0,8,10,2,5] [] [] t90640 = true := by
  dsimp only [t90640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127850_ok,t127851_ok,t127852_ok,t127853_ok]
  decide +kernel
def t90639 : CertTree := (.branch false t127846 [(2,t127847),(3,t127848),(8,t127849)])
theorem t90639_ok : checkTreeNode 12 85 11 [1,3,0,0,6,9,10,8,0,2,5] [] [] t90639 = true := by
  dsimp only [t90639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127846_ok,t127847_ok,t127848_ok,t127849_ok]
  decide +kernel
def t90638 : CertTree := (.branch false t127842 [(2,t127843),(6,t127844),(8,t127845)])
theorem t90638_ok : checkTreeNode 12 85 11 [1,3,0,10,6,9,0,8,0,2,5] [] [] t90638 = true := by
  dsimp only [t90638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127842_ok,t127843_ok,t127844_ok,t127845_ok]
  decide +kernel
def t90637 : CertTree := (.branch false t127838 [(3,t127839),(6,t127840),(8,t127841)])
theorem t90637_ok : checkTreeNode 12 85 11 [1,3,10,0,6,9,0,8,0,2,5] [] [] t90637 = true := by
  dsimp only [t90637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127838_ok,t127839_ok,t127840_ok,t127841_ok]
  decide +kernel
def t90636 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t90636_ok : checkTreeNode 12 85 11 [1,3,0,0,6,9,0,8,0,2,5] [10] [] t90636 = true := by
  decide +kernel
def t90635 : CertTree := (.branch false t127834 [(2,t127835),(5,t127836),(6,t127837)])
theorem t90635_ok : checkTreeNode 12 85 11 [1,3,0,9,6,0,0,8,10,2,5] [] [] t90635 = true := by
  dsimp only [t90635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127834_ok,t127835_ok,t127836_ok,t127837_ok]
  decide +kernel
def t90634 : CertTree := (.branch false t127830 [(2,t127831),(5,t127832),(8,t127833)])
theorem t90634_ok : checkTreeNode 12 85 11 [1,3,0,9,6,0,10,8,0,2,5] [] [] t90634 = true := by
  dsimp only [t90634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127830_ok,t127831_ok,t127832_ok,t127833_ok]
  decide +kernel
def t90633 : CertTree := (.branch false t127826 [(2,t127827),(6,t127828),(8,t127829)])
theorem t90633_ok : checkTreeNode 12 85 11 [1,3,0,9,6,10,0,8,0,2,5] [] [] t90633 = true := by
  dsimp only [t90633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127826_ok,t127827_ok,t127828_ok,t127829_ok]
  decide +kernel
def t90632 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t90632_ok : checkTreeNode 12 85 11 [1,3,10,9,6,0,0,8,0,2,5] [] [] t90632 = true := by
  decide +kernel
def t90631 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t90631_ok : checkTreeNode 12 85 11 [1,3,0,9,6,0,0,8,0,2,5] [10] [] t90631 = true := by
  decide +kernel
def t90630 : CertTree := (.conflictDup 1 3 8 10)
theorem t90630_ok : checkTreeNode 12 85 11 [1,3,9,0,6,0,0,8,10,2,5] [] [] t90630 = true := by
  decide +kernel
def t90629 : CertTree := (.branch false t127822 [(3,t127823),(5,t127824),(8,t127825)])
theorem t90629_ok : checkTreeNode 12 85 11 [1,3,9,0,6,0,10,8,0,2,5] [] [] t90629 = true := by
  dsimp only [t90629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127822_ok,t127823_ok,t127824_ok,t127825_ok]
  decide +kernel
def t90628 : CertTree := (.branch false t127818 [(3,t127819),(6,t127820),(8,t127821)])
theorem t90628_ok : checkTreeNode 12 85 11 [1,3,9,0,6,10,0,8,0,2,5] [] [] t90628 = true := by
  dsimp only [t90628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127818_ok,t127819_ok,t127820_ok,t127821_ok]
  decide +kernel
def t90627 : CertTree := (.dual 10000 [(64,p 0x172d282688e62863103186),(1019,p 0xb9694134473143188),(63,p 0xb9294134473143188),(128,p 0x5c94a08a2398a),(382,p 0xb4a489e318a),(446,p 0x94a479a318a),(382,p 0x1e318c)] [])
theorem t90627_ok : checkTreeNode 12 85 11 [1,3,9,10,6,0,0,8,0,2,5] [] [] t90627 = true := by
  decide +kernel
def t90626 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t90626_ok : checkTreeNode 12 85 11 [1,3,9,0,6,0,0,8,0,2,5] [10] [] t90626 = true := by
  decide +kernel
def t90625 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t90625_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,8,10,9,2,5] [] [] t90625 = true := by
  decide +kernel
def t90624 : CertTree := (.conflictDup 4 6 8 11)
theorem t90624_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,8,0,9,2,5] [] [] t90624 = true := by
  decide +kernel
def t90623 : CertTree := (.conflictDup 3 5 8 11)
theorem t90623_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,8,0,9,2,5] [] [] t90623 = true := by
  decide +kernel
def t90622 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t90622_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,8,0,9,2,5] [] [] t90622 = true := by
  decide +kernel
def t90621 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t90621_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,8,0,9,2,5] [10] [] t90621 = true := by
  decide +kernel
def t90620 : CertTree := (.conflictDup 6 8 8 11)
theorem t90620_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,8,9,10,2,5] [] [] t90620 = true := by
  decide +kernel
def t90619 : CertTree := (.branch false t127814 [(2,t127815),(3,t127816),(8,t127817)])
theorem t90619_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,8,9,0,2,5] [] [] t90619 = true := by
  dsimp only [t90619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127814_ok,t127815_ok,t127816_ok,t127817_ok]
  decide +kernel
def t90618 : CertTree := (.branch false t127810 [(2,t127811),(5,t127812),(8,t127813)])
theorem t90618_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,8,9,0,2,5] [] [] t90618 = true := by
  dsimp only [t90618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127810_ok,t127811_ok,t127812_ok,t127813_ok]
  decide +kernel
def t90617 : CertTree := (.branch false t127806 [(3,t127807),(5,t127808),(8,t127809)])
theorem t90617_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,8,9,0,2,5] [] [] t90617 = true := by
  dsimp only [t90617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127806_ok,t127807_ok,t127808_ok,t127809_ok]
  decide +kernel
def t90616 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90616_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,8,9,0,2,5] [10] [] t90616 = true := by
  decide +kernel
def t90615 : CertTree := (.conflictDup 5 7 8 11)
theorem t90615_ok : checkTreeNode 12 85 11 [1,3,0,0,6,9,8,0,10,2,5] [] [] t90615 = true := by
  decide +kernel
def t90614 : CertTree := (.branch false t127802 [(2,t127803),(3,t127804),(8,t127805)])
theorem t90614_ok : checkTreeNode 12 85 11 [1,3,0,0,6,9,8,10,0,2,5] [] [] t90614 = true := by
  dsimp only [t90614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127802_ok,t127803_ok,t127804_ok,t127805_ok]
  decide +kernel
def t90613 : CertTree := (.branch false t127798 [(2,t127799),(7,t127800),(8,t127801)])
theorem t90613_ok : checkTreeNode 12 85 11 [1,3,0,10,6,9,8,0,0,2,5] [] [] t90613 = true := by
  dsimp only [t90613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127798_ok,t127799_ok,t127800_ok,t127801_ok]
  decide +kernel
def t90612 : CertTree := (.branch false t127794 [(3,t127795),(7,t127796),(8,t127797)])
theorem t90612_ok : checkTreeNode 12 85 11 [1,3,10,0,6,9,8,0,0,2,5] [] [] t90612 = true := by
  dsimp only [t90612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127794_ok,t127795_ok,t127796_ok,t127797_ok]
  decide +kernel
def t90611 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t90611_ok : checkTreeNode 12 85 11 [1,3,0,0,6,9,8,0,0,2,5] [10] [] t90611 = true := by
  decide +kernel
def t90610 : CertTree := (.branch false t127790 [(2,t127791),(5,t127792),(7,t127793)])
theorem t90610_ok : checkTreeNode 12 85 11 [1,3,0,9,6,0,8,0,10,2,5] [] [] t90610 = true := by
  dsimp only [t90610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127790_ok,t127791_ok,t127792_ok,t127793_ok]
  decide +kernel
def t90609 : CertTree := (.branch false t127786 [(2,t127787),(5,t127788),(8,t127789)])
theorem t90609_ok : checkTreeNode 12 85 11 [1,3,0,9,6,0,8,10,0,2,5] [] [] t90609 = true := by
  dsimp only [t90609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127786_ok,t127787_ok,t127788_ok,t127789_ok]
  decide +kernel
def t90608 : CertTree := (.branch false t127782 [(2,t127783),(7,t127784),(8,t127785)])
theorem t90608_ok : checkTreeNode 12 85 11 [1,3,0,9,6,10,8,0,0,2,5] [] [] t90608 = true := by
  dsimp only [t90608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127782_ok,t127783_ok,t127784_ok,t127785_ok]
  decide +kernel
def t90607 : CertTree := (.dual 6 [(1,p 0xbae420e4473143188)] [])
theorem t90607_ok : checkTreeNode 12 85 11 [1,3,10,9,6,0,8,0,0,2,5] [] [] t90607 = true := by
  decide +kernel
def t90606 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t90606_ok : checkTreeNode 12 85 11 [1,3,0,9,6,0,8,0,0,2,5] [10] [] t90606 = true := by
  decide +kernel
def t90605 : CertTree := (.conflictDup 1 3 8 10)
theorem t90605_ok : checkTreeNode 12 85 11 [1,3,9,0,6,0,8,0,10,2,5] [] [] t90605 = true := by
  decide +kernel
def t90604 : CertTree := (.branch false t127778 [(3,t127779),(5,t127780),(8,t127781)])
theorem t90604_ok : checkTreeNode 12 85 11 [1,3,9,0,6,0,8,10,0,2,5] [] [] t90604 = true := by
  dsimp only [t90604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127778_ok,t127779_ok,t127780_ok,t127781_ok]
  decide +kernel
def t90603 : CertTree := (.branch false t127774 [(3,t127775),(7,t127776),(8,t127777)])
theorem t90603_ok : checkTreeNode 12 85 11 [1,3,9,0,6,10,8,0,0,2,5] [] [] t90603 = true := by
  dsimp only [t90603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127774_ok,t127775_ok,t127776_ok,t127777_ok]
  decide +kernel
def t90602 : CertTree := (.dual 6 [(1,p 0xbae420e4473143188)] [])
theorem t90602_ok : checkTreeNode 12 85 11 [1,3,9,10,6,0,8,0,0,2,5] [] [] t90602 = true := by
  decide +kernel
def t90601 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t90601_ok : checkTreeNode 12 85 11 [1,3,9,0,6,0,8,0,0,2,5] [10] [] t90601 = true := by
  decide +kernel
def t54485 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t54485_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,0,9,8,2,5] [] [] t54485 = true := by
  decide +kernel
def t54484 : CertTree := (.advance 8 10 t90646)
theorem t54484_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,9,0,8,2,5] [] [] t54484 = true := by
  dsimp only [t54484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90646_ok]
  decide +kernel
def t54483 : CertTree := (.conflictDup 4 6 8 11)
theorem t54483_ok : checkTreeNode 12 85 10 [1,3,0,0,6,9,0,0,8,2,5] [] [] t54483 = true := by
  decide +kernel
def t54482 : CertTree := (.conflictDup 3 5 8 11)
theorem t54482_ok : checkTreeNode 12 85 10 [1,3,0,9,6,0,0,0,8,2,5] [] [] t54482 = true := by
  decide +kernel
def t54481 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t54481_ok : checkTreeNode 12 85 10 [1,3,9,0,6,0,0,0,8,2,5] [] [] t54481 = true := by
  decide +kernel
def t54480 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t54480_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,0,0,8,2,5] [9] [] t54480 = true := by
  decide +kernel
def t54479 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t54479_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,0,8,9,2,5] [] [] t54479 = true := by
  decide +kernel
def t54478 : CertTree := (.branch false t90641 [(2,t90642),(3,t90643),(5,t90644),(8,t90645)])
theorem t54478_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,9,8,0,2,5] [] [] t54478 = true := by
  dsimp only [t54478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90641_ok,t90642_ok,t90643_ok,t90644_ok,t90645_ok]
  decide +kernel
def t54477 : CertTree := (.branch false t90636 [(2,t90637),(3,t90638),(6,t90639),(8,t90640)])
theorem t54477_ok : checkTreeNode 12 85 10 [1,3,0,0,6,9,0,8,0,2,5] [] [] t54477 = true := by
  dsimp only [t54477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90636_ok,t90637_ok,t90638_ok,t90639_ok,t90640_ok]
  decide +kernel
def t54476 : CertTree := (.branch false t90631 [(2,t90632),(5,t90633),(6,t90634),(8,t90635)])
theorem t54476_ok : checkTreeNode 12 85 10 [1,3,0,9,6,0,0,8,0,2,5] [] [] t54476 = true := by
  dsimp only [t54476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90631_ok,t90632_ok,t90633_ok,t90634_ok,t90635_ok]
  decide +kernel
def t54475 : CertTree := (.branch false t90626 [(3,t90627),(5,t90628),(6,t90629),(8,t90630)])
theorem t54475_ok : checkTreeNode 12 85 10 [1,3,9,0,6,0,0,8,0,2,5] [] [] t54475 = true := by
  dsimp only [t54475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90626_ok,t90627_ok,t90628_ok,t90629_ok,t90630_ok]
  decide +kernel
def t54474 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t54474_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,0,8,0,2,5] [9] [] t54474 = true := by
  decide +kernel
def t54473 : CertTree := (.branch false t90621 [(2,t90622),(3,t90623),(5,t90624),(7,t90625)])
theorem t54473_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,8,0,9,2,5] [] [] t54473 = true := by
  dsimp only [t54473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90621_ok,t90622_ok,t90623_ok,t90624_ok,t90625_ok]
  decide +kernel
def t54472 : CertTree := (.branch false t90616 [(2,t90617),(3,t90618),(5,t90619),(8,t90620)])
theorem t54472_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,8,9,0,2,5] [] [] t54472 = true := by
  dsimp only [t54472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90616_ok,t90617_ok,t90618_ok,t90619_ok,t90620_ok]
  decide +kernel
def t54471 : CertTree := (.branch false t90611 [(2,t90612),(3,t90613),(7,t90614),(8,t90615)])
theorem t54471_ok : checkTreeNode 12 85 10 [1,3,0,0,6,9,8,0,0,2,5] [] [] t54471 = true := by
  dsimp only [t54471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90611_ok,t90612_ok,t90613_ok,t90614_ok,t90615_ok]
  decide +kernel
def t54470 : CertTree := (.branch false t90606 [(2,t90607),(5,t90608),(7,t90609),(8,t90610)])
theorem t54470_ok : checkTreeNode 12 85 10 [1,3,0,9,6,0,8,0,0,2,5] [] [] t54470 = true := by
  dsimp only [t54470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90606_ok,t90607_ok,t90608_ok,t90609_ok,t90610_ok]
  decide +kernel
def t54469 : CertTree := (.branch false t90601 [(3,t90602),(5,t90603),(7,t90604),(8,t90605)])
theorem t54469_ok : checkTreeNode 12 85 10 [1,3,9,0,6,0,8,0,0,2,5] [] [] t54469 = true := by
  dsimp only [t54469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90601_ok,t90602_ok,t90603_ok,t90604_ok,t90605_ok]
  decide +kernel
def t54468 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t54468_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,8,0,0,2,5] [9] [] t54468 = true := by
  decide +kernel
def t29062 : CertTree := (.dual 10000 [(769,p 0x175511ce61a58841842082102),(1539,p 0x1544f1ce61a2108),(1538,p 0x5511ce7162108),(3077,p 0x111ce7162108)] [])
theorem t29062_ok : checkTreeNode 12 85 9 [1,3,8,0,0,6,0,0,0,2,5] [] [] t29062 = true := by
  decide +kernel
def t29061 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t29061_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,0,0,0,2,5] [8] [] t29061 = true := by
  decide +kernel
def t29060 : CertTree := (.branch false t54480 [(2,t54481),(3,t54482),(5,t54483),(6,t54484),(7,t54485)])
theorem t29060_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,0,0,8,2,5] [] [] t29060 = true := by
  dsimp only [t29060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54480_ok,t54481_ok,t54482_ok,t54483_ok,t54484_ok,t54485_ok]
  decide +kernel
def t29059 : CertTree := (.branch false t54474 [(2,t54475),(3,t54476),(5,t54477),(6,t54478),(8,t54479)])
theorem t29059_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,0,8,0,2,5] [] [] t29059 = true := by
  dsimp only [t29059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54474_ok,t54475_ok,t54476_ok,t54477_ok,t54478_ok,t54479_ok]
  decide +kernel
def t29058 : CertTree := (.branch false t54468 [(2,t54469),(3,t54470),(5,t54471),(7,t54472),(8,t54473)])
theorem t29058_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,8,0,0,2,5] [] [] t29058 = true := by
  dsimp only [t29058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54468_ok,t54469_ok,t54470_ok,t54471_ok,t54472_ok,t54473_ok]
  decide +kernel
end Pure12L85
