import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208596 : CertTree := (.conflictDup 2 4 8 10)
theorem t208596_ok : checkTreeNode 12 85 16 [1,5,8,11,9,0,2,10,15,4,3] [] [] t208596 = true := by
  decide +kernel
def t208595 : CertTree := (.conflictDup 1 4 4 6)
theorem t208595_ok : checkTreeNode 12 85 16 [1,5,8,11,9,15,2,10,0,4,3] [] [] t208595 = true := by
  decide +kernel
def t208594 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t208594_ok : checkTreeNode 12 85 16 [1,5,8,11,9,0,2,10,0,4,3] [15] [] t208594 = true := by
  decide +kernel
def t208593 : CertTree := (.conflictDup 1 4 8 11)
theorem t208593_ok : checkTreeNode 12 85 16 [1,5,8,9,11,0,2,10,15,4,3] [] [] t208593 = true := by
  decide +kernel
def t208592 : CertTree := (.conflictDup 2 4 5 7)
theorem t208592_ok : checkTreeNode 12 85 16 [1,5,8,9,11,15,2,10,0,4,3] [] [] t208592 = true := by
  decide +kernel
def t208591 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t208591_ok : checkTreeNode 12 85 16 [1,5,8,9,11,0,2,10,0,4,3] [15] [] t208591 = true := by
  decide +kernel
def t208561 : CertTree := (.conflictDup 4 7 8 11)
theorem t208561_ok : checkTreeNode 12 85 16 [1,5,12,14,9,11,2,8,15,3,4] [] [] t208561 = true := by
  decide +kernel
def t208560 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208560_ok : checkTreeNode 12 85 16 [1,5,12,14,9,11,2,8,0,3,4] [15] [] t208560 = true := by
  decide +kernel
def t208559 : CertTree := (.conflictDup 5 8 8 11)
theorem t208559_ok : checkTreeNode 12 85 16 [1,5,13,11,9,12,2,8,15,3,4] [] [] t208559 = true := by
  decide +kernel
def t208558 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208558_ok : checkTreeNode 12 85 16 [1,5,13,11,9,12,2,8,0,3,4] [15] [] t208558 = true := by
  decide +kernel
def t202770 : CertTree := (.branch false t208594 [(5,t208595),(8,t208596)])
theorem t202770_ok : checkTreeNode 12 85 15 [1,5,8,11,9,0,2,10,0,4,3] [] [] t202770 = true := by
  dsimp only [t202770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208594_ok,t208595_ok,t208596_ok]
  decide +kernel
def t202769 : CertTree := (.branch false t208591 [(5,t208592),(8,t208593)])
theorem t202769_ok : checkTreeNode 12 85 15 [1,5,8,9,11,0,2,10,0,4,3] [] [] t202769 = true := by
  dsimp only [t202769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208591_ok,t208592_ok,t208593_ok]
  decide +kernel
def t202621 : CertTree := (.conflictDup 5 8 8 11)
theorem t202621_ok : checkTreeNode 12 85 15 [1,5,12,0,9,11,2,8,14,3,4] [] [] t202621 = true := by
  decide +kernel
def t202620 : CertTree := (.branch false t208560 [(8,t208561)])
theorem t202620_ok : checkTreeNode 12 85 15 [1,5,12,14,9,11,2,8,0,3,4] [] [] t202620 = true := by
  dsimp only [t202620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208560_ok,t208561_ok]
  decide +kernel
def t202619 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t202619_ok : checkTreeNode 12 85 15 [1,5,12,0,9,11,2,8,0,3,4] [14] [] t202619 = true := by
  decide +kernel
def t202618 : CertTree := (.branch false t208558 [(8,t208559)])
theorem t202618_ok : checkTreeNode 12 85 15 [1,5,13,11,9,12,2,8,0,3,4] [] [] t202618 = true := by
  dsimp only [t202618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208558_ok,t208559_ok]
  decide +kernel
def t202617 : CertTree := (.conflictDup 2 5 7 11)
theorem t202617_ok : checkTreeNode 12 85 15 [1,5,11,9,13,8,2,14,12,3,4] [] [] t202617 = true := by
  decide +kernel
def t202616 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t202616_ok : checkTreeNode 12 85 15 [1,5,11,9,13,8,2,0,12,3,4] [14] [] t202616 = true := by
  decide +kernel
def t189389 : CertTree := (.advance 0 3 t202770)
theorem t189389_ok : checkTreeNode 12 85 14 [1,5,8,11,9,0,2,10,0,4,3] [] [] t189389 = true := by
  dsimp only [t189389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202770_ok]
  decide +kernel
def t189388 : CertTree := (.advance 0 3 t202769)
theorem t189388_ok : checkTreeNode 12 85 14 [1,5,8,9,11,0,2,10,0,4,3] [] [] t189388 = true := by
  dsimp only [t189388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202769_ok]
  decide +kernel
def t189168 : CertTree := (.conflictDup 6 8 8 11)
theorem t189168_ok : checkTreeNode 12 85 14 [1,5,0,10,9,12,2,13,8,3,4] [] [] t189168 = true := by
  decide +kernel
def t189167 : CertTree := (.conflictDup 2 4 4 7)
theorem t189167_ok : checkTreeNode 12 85 14 [1,5,13,10,9,12,2,0,8,3,4] [] [] t189167 = true := by
  decide +kernel
def t189166 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189166_ok : checkTreeNode 12 85 14 [1,5,0,10,9,12,2,0,8,3,4] [13] [] t189166 = true := by
  decide +kernel
def t189165 : CertTree := (.conflictDup 6 8 8 11)
theorem t189165_ok : checkTreeNode 12 85 14 [1,5,12,10,9,0,2,13,8,3,4] [] [] t189165 = true := by
  decide +kernel
def t189164 : CertTree := (.conflictDup 5 7 8 11)
theorem t189164_ok : checkTreeNode 12 85 14 [1,5,12,10,9,13,2,0,8,3,4] [] [] t189164 = true := by
  decide +kernel
def t189163 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t189163_ok : checkTreeNode 12 85 14 [1,5,12,10,9,0,2,0,8,3,4] [13] [] t189163 = true := by
  decide +kernel
def t189162 : CertTree := (.conflictDup 6 8 8 11)
theorem t189162_ok : checkTreeNode 12 85 14 [1,5,0,9,10,12,2,13,8,3,4] [] [] t189162 = true := by
  decide +kernel
def t189161 : CertTree := (.conflictDup 2 4 4 6)
theorem t189161_ok : checkTreeNode 12 85 14 [1,5,13,9,10,12,2,0,8,3,4] [] [] t189161 = true := by
  decide +kernel
def t189160 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189160_ok : checkTreeNode 12 85 14 [1,5,0,9,10,12,2,0,8,3,4] [13] [] t189160 = true := by
  decide +kernel
def t189159 : CertTree := (.conflictDup 6 8 8 11)
theorem t189159_ok : checkTreeNode 12 85 14 [1,5,12,9,10,0,2,13,8,3,4] [] [] t189159 = true := by
  decide +kernel
def t189158 : CertTree := (.conflictDup 5 7 8 11)
theorem t189158_ok : checkTreeNode 12 85 14 [1,5,12,9,10,13,2,0,8,3,4] [] [] t189158 = true := by
  decide +kernel
def t189157 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t189157_ok : checkTreeNode 12 85 14 [1,5,12,9,10,0,2,0,8,3,4] [13] [] t189157 = true := by
  decide +kernel
def t189156 : CertTree := (.branch false t202619 [(3,t202620),(8,t202621)])
theorem t189156_ok : checkTreeNode 12 85 14 [1,5,12,0,9,11,2,8,0,3,4] [] [] t189156 = true := by
  dsimp only [t189156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202619_ok,t202620_ok,t202621_ok]
  decide +kernel
def t189155 : CertTree := (.conflictDup 3 5 8 11)
theorem t189155_ok : checkTreeNode 12 85 14 [1,5,0,11,9,12,2,8,13,3,4] [] [] t189155 = true := by
  decide +kernel
def t189154 : CertTree := (.advance 5 7 t202618)
theorem t189154_ok : checkTreeNode 12 85 14 [1,5,13,11,9,12,2,8,0,3,4] [] [] t189154 = true := by
  dsimp only [t189154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202618_ok]
  decide +kernel
def t189153 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189153_ok : checkTreeNode 12 85 14 [1,5,0,11,9,12,2,8,0,3,4] [13] [] t189153 = true := by
  decide +kernel
def t189152 : CertTree := (.conflictDup 3 5 8 11)
theorem t189152_ok : checkTreeNode 12 85 14 [1,5,12,11,9,0,2,8,13,3,4] [] [] t189152 = true := by
  decide +kernel
def t189151 : CertTree := (.conflictDup 2 4 5 8)
theorem t189151_ok : checkTreeNode 12 85 14 [1,5,12,11,9,13,2,8,0,3,4] [] [] t189151 = true := by
  decide +kernel
def t189150 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189150_ok : checkTreeNode 12 85 14 [1,5,12,11,9,0,2,8,0,3,4] [13] [] t189150 = true := by
  decide +kernel
def t189149 : CertTree := (.conflictDup 1 3 8 10)
theorem t189149_ok : checkTreeNode 12 85 14 [1,5,11,0,9,12,2,8,13,3,4] [] [] t189149 = true := by
  decide +kernel
def t189148 : CertTree := (.conflictDup 3 5 5 8)
theorem t189148_ok : checkTreeNode 12 85 14 [1,5,11,13,9,12,2,8,0,3,4] [] [] t189148 = true := by
  decide +kernel
def t189147 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189147_ok : checkTreeNode 12 85 14 [1,5,11,0,9,12,2,8,0,3,4] [13] [] t189147 = true := by
  decide +kernel
def t189146 : CertTree := (.conflictDup 1 3 8 10)
theorem t189146_ok : checkTreeNode 12 85 14 [1,5,11,12,9,0,2,8,13,3,4] [] [] t189146 = true := by
  decide +kernel
def t189145 : CertTree := (.conflictDup 2 4 5 8)
theorem t189145_ok : checkTreeNode 12 85 14 [1,5,11,12,9,13,2,8,0,3,4] [] [] t189145 = true := by
  decide +kernel
def t189144 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189144_ok : checkTreeNode 12 85 14 [1,5,11,12,9,0,2,8,0,3,4] [13] [] t189144 = true := by
  decide +kernel
def t189143 : CertTree := (.conflictDup 3 5 8 11)
theorem t189143_ok : checkTreeNode 12 85 14 [1,5,0,9,11,12,2,8,13,3,4] [] [] t189143 = true := by
  decide +kernel
def t189142 : CertTree := (.conflictDup 2 4 5 8)
theorem t189142_ok : checkTreeNode 12 85 14 [1,5,13,9,11,12,2,8,0,3,4] [] [] t189142 = true := by
  decide +kernel
def t189141 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189141_ok : checkTreeNode 12 85 14 [1,5,0,9,11,12,2,8,0,3,4] [13] [] t189141 = true := by
  decide +kernel
def t189140 : CertTree := (.conflictDup 3 5 8 11)
theorem t189140_ok : checkTreeNode 12 85 14 [1,5,12,9,11,0,2,8,13,3,4] [] [] t189140 = true := by
  decide +kernel
def t189139 : CertTree := (.conflictDup 1 4 4 7)
theorem t189139_ok : checkTreeNode 12 85 14 [1,5,12,9,11,13,2,8,0,3,4] [] [] t189139 = true := by
  decide +kernel
def t189138 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189138_ok : checkTreeNode 12 85 14 [1,5,12,9,11,0,2,8,0,3,4] [13] [] t189138 = true := by
  decide +kernel
def t189137 : CertTree := (.conflictDup 2 4 8 11)
theorem t189137_ok : checkTreeNode 12 85 14 [1,5,11,9,0,12,2,8,13,3,4] [] [] t189137 = true := by
  decide +kernel
def t189136 : CertTree := (.conflictDup 3 5 5 8)
theorem t189136_ok : checkTreeNode 12 85 14 [1,5,11,9,13,12,2,8,0,3,4] [] [] t189136 = true := by
  decide +kernel
def t189135 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t189135_ok : checkTreeNode 12 85 14 [1,5,11,9,0,12,2,8,0,3,4] [13] [] t189135 = true := by
  decide +kernel
def t189134 : CertTree := (.conflictDup 2 4 8 11)
theorem t189134_ok : checkTreeNode 12 85 14 [1,5,11,9,12,0,2,8,13,3,4] [] [] t189134 = true := by
  decide +kernel
def t189133 : CertTree := (.conflictDup 1 4 4 6)
theorem t189133_ok : checkTreeNode 12 85 14 [1,5,11,9,12,13,2,8,0,3,4] [] [] t189133 = true := by
  decide +kernel
def t189132 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189132_ok : checkTreeNode 12 85 14 [1,5,11,9,12,0,2,8,0,3,4] [13] [] t189132 = true := by
  decide +kernel
def t189131 : CertTree := (.conflictDup 3 7 7 11)
theorem t189131_ok : checkTreeNode 12 85 14 [1,5,0,12,9,8,2,13,11,3,4] [] [] t189131 = true := by
  decide +kernel
def t189130 : CertTree := (.conflictDup 1 3 8 11)
theorem t189130_ok : checkTreeNode 12 85 14 [1,5,13,12,9,8,2,0,11,3,4] [] [] t189130 = true := by
  decide +kernel
def t189129 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189129_ok : checkTreeNode 12 85 14 [1,5,0,12,9,8,2,0,11,3,4] [13] [] t189129 = true := by
  decide +kernel
def t189128 : CertTree := (.conflictDup 3 5 8 11)
theorem t189128_ok : checkTreeNode 12 85 14 [1,5,0,11,9,8,2,12,13,3,4] [] [] t189128 = true := by
  decide +kernel
def t189127 : CertTree := (.conflictDup 0 3 4 7)
theorem t189127_ok : checkTreeNode 12 85 14 [1,5,13,11,9,8,2,12,0,3,4] [] [] t189127 = true := by
  decide +kernel
def t189126 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189126_ok : checkTreeNode 12 85 14 [1,5,0,11,9,8,2,12,0,3,4] [13] [] t189126 = true := by
  decide +kernel
def t189125 : CertTree := (.conflictDup 3 7 7 11)
theorem t189125_ok : checkTreeNode 12 85 14 [1,5,0,9,12,8,2,13,11,3,4] [] [] t189125 = true := by
  decide +kernel
def t189124 : CertTree := (.conflictDup 1 3 8 11)
theorem t189124_ok : checkTreeNode 12 85 14 [1,5,13,9,12,8,2,0,11,3,4] [] [] t189124 = true := by
  decide +kernel
def t189123 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189123_ok : checkTreeNode 12 85 14 [1,5,0,9,12,8,2,0,11,3,4] [13] [] t189123 = true := by
  decide +kernel
def t189122 : CertTree := (.conflictDup 3 5 8 11)
theorem t189122_ok : checkTreeNode 12 85 14 [1,5,0,9,11,8,2,12,13,3,4] [] [] t189122 = true := by
  decide +kernel
def t189121 : CertTree := (.conflictDup 2 4 5 8)
theorem t189121_ok : checkTreeNode 12 85 14 [1,5,13,9,11,8,2,12,0,3,4] [] [] t189121 = true := by
  decide +kernel
def t189120 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189120_ok : checkTreeNode 12 85 14 [1,5,0,9,11,8,2,12,0,3,4] [13] [] t189120 = true := by
  decide +kernel
def t189119 : CertTree := (.conflictDup 6 8 8 10)
theorem t189119_ok : checkTreeNode 12 85 14 [1,5,11,9,0,8,2,13,12,3,4] [] [] t189119 = true := by
  decide +kernel
def t189118 : CertTree := (.branch false t202616 [(7,t202617)])
theorem t189118_ok : checkTreeNode 12 85 14 [1,5,11,9,13,8,2,0,12,3,4] [] [] t189118 = true := by
  dsimp only [t189118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202616_ok,t202617_ok]
  decide +kernel
def t189117 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t189117_ok : checkTreeNode 12 85 14 [1,5,11,9,0,8,2,0,12,3,4] [13] [] t189117 = true := by
  decide +kernel
def t189116 : CertTree := (.conflictDup 2 4 8 11)
theorem t189116_ok : checkTreeNode 12 85 14 [1,5,11,9,0,8,2,12,13,3,4] [] [] t189116 = true := by
  decide +kernel
def t189115 : CertTree := (.conflictDup 3 5 5 8)
theorem t189115_ok : checkTreeNode 12 85 14 [1,5,11,9,13,8,2,12,0,3,4] [] [] t189115 = true := by
  decide +kernel
def t189114 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t189114_ok : checkTreeNode 12 85 14 [1,5,11,9,0,8,2,12,0,3,4] [13] [] t189114 = true := by
  decide +kernel
def t162966 : CertTree := (.advance 1 3 t189389)
theorem t162966_ok : checkTreeNode 12 85 13 [1,5,8,11,9,0,2,10,0,4,3] [] [] t162966 = true := by
  dsimp only [t162966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189389_ok]
  decide +kernel
def t162965 : CertTree := (.advance 1 3 t189388)
theorem t162965_ok : checkTreeNode 12 85 13 [1,5,8,9,11,0,2,10,0,4,3] [] [] t162965 = true := by
  dsimp only [t162965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189388_ok]
  decide +kernel
def t162613 : CertTree := (.dual 10003 [(476,p 0x4c831439882c418820c2),(953,p 0x44731431882c418820c2)] [])
theorem t162613_ok : checkTreeNode 12 85 13 [1,5,0,10,9,0,2,12,8,3,4] [] [] t162613 = true := by
  decide +kernel
def t162612 : CertTree := (.branch false t189166 [(2,t189167),(7,t189168)])
theorem t162612_ok : checkTreeNode 12 85 13 [1,5,0,10,9,12,2,0,8,3,4] [] [] t162612 = true := by
  dsimp only [t162612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189166_ok,t189167_ok,t189168_ok]
  decide +kernel
def t162611 : CertTree := (.branch false t189163 [(5,t189164),(7,t189165)])
theorem t162611_ok : checkTreeNode 12 85 13 [1,5,12,10,9,0,2,0,8,3,4] [] [] t162611 = true := by
  dsimp only [t162611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189163_ok,t189164_ok,t189165_ok]
  decide +kernel
def t162610 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t162610_ok : checkTreeNode 12 85 13 [1,5,0,10,9,0,2,0,8,3,4] [12] [] t162610 = true := by
  decide +kernel
def t162609 : CertTree := (.dual 10003 [(476,p 0x4c831439882c418820c2),(953,p 0x44731431882c418820c2)] [])
theorem t162609_ok : checkTreeNode 12 85 13 [1,5,0,9,10,0,2,12,8,3,4] [] [] t162609 = true := by
  decide +kernel
def t162608 : CertTree := (.branch false t189160 [(2,t189161),(7,t189162)])
theorem t162608_ok : checkTreeNode 12 85 13 [1,5,0,9,10,12,2,0,8,3,4] [] [] t162608 = true := by
  dsimp only [t162608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189160_ok,t189161_ok,t189162_ok]
  decide +kernel
def t162607 : CertTree := (.branch false t189157 [(5,t189158),(7,t189159)])
theorem t162607_ok : checkTreeNode 12 85 13 [1,5,12,9,10,0,2,0,8,3,4] [] [] t162607 = true := by
  dsimp only [t162607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189157_ok,t189158_ok,t189159_ok]
  decide +kernel
def t162606 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t162606_ok : checkTreeNode 12 85 13 [1,5,0,9,10,0,2,0,8,3,4] [12] [] t162606 = true := by
  decide +kernel
def t162605 : CertTree := (.conflictDup 4 6 7 9)
theorem t162605_ok : checkTreeNode 12 85 13 [1,5,0,0,9,11,2,8,12,3,4] [] [] t162605 = true := by
  decide +kernel
def t162604 : CertTree := (.conflictDup 3 5 5 8)
theorem t162604_ok : checkTreeNode 12 85 13 [1,5,0,12,9,11,2,8,0,3,4] [] [] t162604 = true := by
  decide +kernel
def t162603 : CertTree := (.advance 5 7 t189156)
theorem t162603_ok : checkTreeNode 12 85 13 [1,5,12,0,9,11,2,8,0,3,4] [] [] t162603 = true := by
  dsimp only [t162603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189156_ok]
  decide +kernel
def t162602 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t162602_ok : checkTreeNode 12 85 13 [1,5,0,0,9,11,2,8,0,3,4] [12] [] t162602 = true := by
  decide +kernel
def t162601 : CertTree := (.conflictDup 3 5 7 9)
theorem t162601_ok : checkTreeNode 12 85 13 [1,5,0,11,9,0,2,8,12,3,4] [] [] t162601 = true := by
  decide +kernel
def t162600 : CertTree := (.branch false t189153 [(2,t189154),(8,t189155)])
theorem t162600_ok : checkTreeNode 12 85 13 [1,5,0,11,9,12,2,8,0,3,4] [] [] t162600 = true := by
  dsimp only [t162600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189153_ok,t189154_ok,t189155_ok]
  decide +kernel
def t162599 : CertTree := (.branch false t189150 [(5,t189151),(8,t189152)])
theorem t162599_ok : checkTreeNode 12 85 13 [1,5,12,11,9,0,2,8,0,3,4] [] [] t162599 = true := by
  dsimp only [t162599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189150_ok,t189151_ok,t189152_ok]
  decide +kernel
def t162598 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t162598_ok : checkTreeNode 12 85 13 [1,5,0,11,9,0,2,8,0,3,4] [12] [] t162598 = true := by
  decide +kernel
def t162597 : CertTree := (.dual 10001 [(833,p 0x44831468a41842082102),(834,p 0x22398a2c520c2104)] [])
theorem t162597_ok : checkTreeNode 12 85 13 [1,5,11,0,9,0,2,8,12,3,4] [] [] t162597 = true := by
  decide +kernel
def t162596 : CertTree := (.branch false t189147 [(3,t189148),(8,t189149)])
theorem t162596_ok : checkTreeNode 12 85 13 [1,5,11,0,9,12,2,8,0,3,4] [] [] t162596 = true := by
  dsimp only [t162596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189147_ok,t189148_ok,t189149_ok]
  decide +kernel
def t162595 : CertTree := (.branch false t189144 [(5,t189145),(8,t189146)])
theorem t162595_ok : checkTreeNode 12 85 13 [1,5,11,12,9,0,2,8,0,3,4] [] [] t162595 = true := by
  dsimp only [t162595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189144_ok,t189145_ok,t189146_ok]
  decide +kernel
def t162594 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t162594_ok : checkTreeNode 12 85 13 [1,5,11,0,9,0,2,8,0,3,4] [12] [] t162594 = true := by
  decide +kernel
def t162593 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t162593_ok : checkTreeNode 12 85 13 [1,5,0,9,0,11,2,8,12,3,4] [] [] t162593 = true := by
  decide +kernel
def t162592 : CertTree := (.conflictDup 3 5 5 8)
theorem t162592_ok : checkTreeNode 12 85 13 [1,5,0,9,12,11,2,8,0,3,4] [] [] t162592 = true := by
  decide +kernel
def t162591 : CertTree := (.conflictDup 2 4 5 8)
theorem t162591_ok : checkTreeNode 12 85 13 [1,5,12,9,0,11,2,8,0,3,4] [] [] t162591 = true := by
  decide +kernel
def t162590 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t162590_ok : checkTreeNode 12 85 13 [1,5,0,9,0,11,2,8,0,3,4] [12] [] t162590 = true := by
  decide +kernel
def t162589 : CertTree := (.conflictDup 3 5 7 9)
theorem t162589_ok : checkTreeNode 12 85 13 [1,5,0,9,11,0,2,8,12,3,4] [] [] t162589 = true := by
  decide +kernel
def t162588 : CertTree := (.branch false t189141 [(2,t189142),(8,t189143)])
theorem t162588_ok : checkTreeNode 12 85 13 [1,5,0,9,11,12,2,8,0,3,4] [] [] t162588 = true := by
  dsimp only [t162588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189141_ok,t189142_ok,t189143_ok]
  decide +kernel
def t162587 : CertTree := (.branch false t189138 [(5,t189139),(8,t189140)])
theorem t162587_ok : checkTreeNode 12 85 13 [1,5,12,9,11,0,2,8,0,3,4] [] [] t162587 = true := by
  dsimp only [t162587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189138_ok,t189139_ok,t189140_ok]
  decide +kernel
def t162586 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t162586_ok : checkTreeNode 12 85 13 [1,5,0,9,11,0,2,8,0,3,4] [12] [] t162586 = true := by
  decide +kernel
def t162585 : CertTree := (.conflictDup 2 4 7 9)
theorem t162585_ok : checkTreeNode 12 85 13 [1,5,11,9,0,0,2,8,12,3,4] [] [] t162585 = true := by
  decide +kernel
def t162584 : CertTree := (.branch false t189135 [(4,t189136),(8,t189137)])
theorem t162584_ok : checkTreeNode 12 85 13 [1,5,11,9,0,12,2,8,0,3,4] [] [] t162584 = true := by
  dsimp only [t162584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189135_ok,t189136_ok,t189137_ok]
  decide +kernel
def t162583 : CertTree := (.branch false t189132 [(5,t189133),(8,t189134)])
theorem t162583_ok : checkTreeNode 12 85 13 [1,5,11,9,12,0,2,8,0,3,4] [] [] t162583 = true := by
  dsimp only [t162583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189132_ok,t189133_ok,t189134_ok]
  decide +kernel
def t162582 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t162582_ok : checkTreeNode 12 85 13 [1,5,11,9,0,0,2,8,0,3,4] [12] [] t162582 = true := by
  decide +kernel
def t162581 : CertTree := (.conflictDup 6 8 8 10)
theorem t162581_ok : checkTreeNode 12 85 13 [1,5,0,0,9,8,2,12,11,3,4] [] [] t162581 = true := by
  decide +kernel
def t162580 : CertTree := (.branch false t189129 [(2,t189130),(7,t189131)])
theorem t162580_ok : checkTreeNode 12 85 13 [1,5,0,12,9,8,2,0,11,3,4] [] [] t162580 = true := by
  dsimp only [t162580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189129_ok,t189130_ok,t189131_ok]
  decide +kernel
def t162579 : CertTree := (.conflictDup 0 3 8 11)
theorem t162579_ok : checkTreeNode 12 85 13 [1,5,12,0,9,8,2,0,11,3,4] [] [] t162579 = true := by
  decide +kernel
def t162578 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t162578_ok : checkTreeNode 12 85 13 [1,5,0,0,9,8,2,0,11,3,4] [12] [] t162578 = true := by
  decide +kernel
def t162577 : CertTree := (.conflictDup 4 7 8 11)
theorem t162577_ok : checkTreeNode 12 85 13 [1,5,0,0,9,8,2,11,12,3,4] [] [] t162577 = true := by
  decide +kernel
def t162576 : CertTree := (.conflictDup 3 5 5 8)
theorem t162576_ok : checkTreeNode 12 85 13 [1,5,0,12,9,8,2,11,0,3,4] [] [] t162576 = true := by
  decide +kernel
def t162575 : CertTree := (.conflictDup 1 3 4 6)
theorem t162575_ok : checkTreeNode 12 85 13 [1,5,12,0,9,8,2,11,0,3,4] [] [] t162575 = true := by
  decide +kernel
def t162574 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t162574_ok : checkTreeNode 12 85 13 [1,5,0,0,9,8,2,11,0,3,4] [12] [] t162574 = true := by
  decide +kernel
def t162573 : CertTree := (.conflictDup 4 7 8 11)
theorem t162573_ok : checkTreeNode 12 85 13 [1,5,0,11,9,8,2,0,12,3,4] [] [] t162573 = true := by
  decide +kernel
def t162572 : CertTree := (.branch false t189126 [(2,t189127),(8,t189128)])
theorem t162572_ok : checkTreeNode 12 85 13 [1,5,0,11,9,8,2,12,0,3,4] [] [] t162572 = true := by
  dsimp only [t162572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189126_ok,t189127_ok,t189128_ok]
  decide +kernel
def t162571 : CertTree := (.conflictDup 1 3 4 6)
theorem t162571_ok : checkTreeNode 12 85 13 [1,5,12,11,9,8,2,0,0,3,4] [] [] t162571 = true := by
  decide +kernel
def t162570 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t162570_ok : checkTreeNode 12 85 13 [1,5,0,11,9,8,2,0,0,3,4] [12] [] t162570 = true := by
  decide +kernel
def t162569 : CertTree := (.conflictDup 6 8 8 10)
theorem t162569_ok : checkTreeNode 12 85 13 [1,5,0,9,0,8,2,12,11,3,4] [] [] t162569 = true := by
  decide +kernel
def t162568 : CertTree := (.branch false t189123 [(2,t189124),(7,t189125)])
theorem t162568_ok : checkTreeNode 12 85 13 [1,5,0,9,12,8,2,0,11,3,4] [] [] t162568 = true := by
  dsimp only [t162568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189123_ok,t189124_ok,t189125_ok]
  decide +kernel
def t162567 : CertTree := (.conflictDup 0 3 8 11)
theorem t162567_ok : checkTreeNode 12 85 13 [1,5,12,9,0,8,2,0,11,3,4] [] [] t162567 = true := by
  decide +kernel
def t162566 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162566_ok : checkTreeNode 12 85 13 [1,5,0,9,0,8,2,0,11,3,4] [12] [] t162566 = true := by
  decide +kernel
def t162565 : CertTree := (.dual 1 [(1,p 0x529418c6)] [])
theorem t162565_ok : checkTreeNode 12 85 13 [1,5,0,9,0,8,2,11,12,3,4] [] [] t162565 = true := by
  decide +kernel
def t162564 : CertTree := (.conflictDup 3 5 5 8)
theorem t162564_ok : checkTreeNode 12 85 13 [1,5,0,9,12,8,2,11,0,3,4] [] [] t162564 = true := by
  decide +kernel
def t162563 : CertTree := (.conflictDup 2 4 5 8)
theorem t162563_ok : checkTreeNode 12 85 13 [1,5,12,9,0,8,2,11,0,3,4] [] [] t162563 = true := by
  decide +kernel
def t162562 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t162562_ok : checkTreeNode 12 85 13 [1,5,0,9,0,8,2,11,0,3,4] [12] [] t162562 = true := by
  decide +kernel
def t162561 : CertTree := (.conflictDup 4 6 8 11)
theorem t162561_ok : checkTreeNode 12 85 13 [1,5,0,9,11,8,2,0,12,3,4] [] [] t162561 = true := by
  decide +kernel
def t162560 : CertTree := (.branch false t189120 [(2,t189121),(8,t189122)])
theorem t162560_ok : checkTreeNode 12 85 13 [1,5,0,9,11,8,2,12,0,3,4] [] [] t162560 = true := by
  dsimp only [t162560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189120_ok,t189121_ok,t189122_ok]
  decide +kernel
def t162559 : CertTree := (.conflictDup 2 4 4 7)
theorem t162559_ok : checkTreeNode 12 85 13 [1,5,12,9,11,8,2,0,0,3,4] [] [] t162559 = true := by
  decide +kernel
def t162558 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t162558_ok : checkTreeNode 12 85 13 [1,5,0,9,11,8,2,0,0,3,4] [12] [] t162558 = true := by
  decide +kernel
def t162557 : CertTree := (.branch false t189117 [(4,t189118),(7,t189119)])
theorem t162557_ok : checkTreeNode 12 85 13 [1,5,11,9,0,8,2,0,12,3,4] [] [] t162557 = true := by
  dsimp only [t162557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189117_ok,t189118_ok,t189119_ok]
  decide +kernel
def t162556 : CertTree := (.branch false t189114 [(4,t189115),(8,t189116)])
theorem t162556_ok : checkTreeNode 12 85 13 [1,5,11,9,0,8,2,12,0,3,4] [] [] t162556 = true := by
  dsimp only [t162556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189114_ok,t189115_ok,t189116_ok]
  decide +kernel
def t162555 : CertTree := (.conflictDup 2 4 4 6)
theorem t162555_ok : checkTreeNode 12 85 13 [1,5,11,9,12,8,2,0,0,3,4] [] [] t162555 = true := by
  decide +kernel
def t162554 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t162554_ok : checkTreeNode 12 85 13 [1,5,11,9,0,8,2,0,0,3,4] [12] [] t162554 = true := by
  decide +kernel
def t125078 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t125078_ok : checkTreeNode 12 85 12 [1,5,8,0,9,0,2,10,11,4,3] [] [] t125078 = true := by
  decide +kernel
def t125077 : CertTree := (.conflictDup 1 3 5 7)
theorem t125077_ok : checkTreeNode 12 85 12 [1,5,8,0,9,11,2,10,0,4,3] [] [] t125077 = true := by
  decide +kernel
def t125076 : CertTree := (.advance 6 8 t162966)
theorem t125076_ok : checkTreeNode 12 85 12 [1,5,8,11,9,0,2,10,0,4,3] [] [] t125076 = true := by
  dsimp only [t125076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162966_ok]
  decide +kernel
def t125075 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t125075_ok : checkTreeNode 12 85 12 [1,5,8,0,9,0,2,10,0,4,3] [11] [] t125075 = true := by
  decide +kernel
def t125074 : CertTree := (.conflictDup 2 4 8 11)
theorem t125074_ok : checkTreeNode 12 85 12 [1,5,8,10,9,0,2,0,11,4,3] [] [] t125074 = true := by
  decide +kernel
def t125073 : CertTree := (.conflictDup 1 3 6 8)
theorem t125073_ok : checkTreeNode 12 85 12 [1,5,8,10,9,0,2,11,0,4,3] [] [] t125073 = true := by
  decide +kernel
def t125072 : CertTree := (.conflictDup 1 3 5 7)
theorem t125072_ok : checkTreeNode 12 85 12 [1,5,8,10,9,11,2,0,0,4,3] [] [] t125072 = true := by
  decide +kernel
def t125071 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t125071_ok : checkTreeNode 12 85 12 [1,5,8,10,9,0,2,0,0,4,3] [11] [] t125071 = true := by
  decide +kernel
def t125070 : CertTree := (.conflictDup 0 4 6 9)
theorem t125070_ok : checkTreeNode 12 85 12 [1,5,8,9,0,0,2,10,11,4,3] [] [] t125070 = true := by
  decide +kernel
def t125069 : CertTree := (.conflictDup 0 4 5 8)
theorem t125069_ok : checkTreeNode 12 85 12 [1,5,8,9,0,11,2,10,0,4,3] [] [] t125069 = true := by
  decide +kernel
def t125068 : CertTree := (.advance 6 8 t162965)
theorem t125068_ok : checkTreeNode 12 85 12 [1,5,8,9,11,0,2,10,0,4,3] [] [] t125068 = true := by
  dsimp only [t125068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162965_ok]
  decide +kernel
def t125067 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t125067_ok : checkTreeNode 12 85 12 [1,5,8,9,0,0,2,10,0,4,3] [11] [] t125067 = true := by
  decide +kernel
def t125066 : CertTree := (.dual 2 [(1,p 0x44841c398c)] [])
theorem t125066_ok : checkTreeNode 12 85 12 [1,5,8,9,10,0,2,0,11,4,3] [] [] t125066 = true := by
  decide +kernel
def t125065 : CertTree := (.conflictDup 1 3 6 8)
theorem t125065_ok : checkTreeNode 12 85 12 [1,5,8,9,10,0,2,11,0,4,3] [] [] t125065 = true := by
  decide +kernel
def t125064 : CertTree := (.conflictDup 1 3 5 7)
theorem t125064_ok : checkTreeNode 12 85 12 [1,5,8,9,10,11,2,0,0,4,3] [] [] t125064 = true := by
  decide +kernel
def t125063 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t125063_ok : checkTreeNode 12 85 12 [1,5,8,9,10,0,2,0,0,4,3] [11] [] t125063 = true := by
  decide +kernel
def t124635 : CertTree := (.branch false t162610 [(2,t162611),(5,t162612),(7,t162613)])
theorem t124635_ok : checkTreeNode 12 85 12 [1,5,0,10,9,0,2,0,8,3,4] [] [] t124635 = true := by
  dsimp only [t124635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162610_ok,t162611_ok,t162612_ok,t162613_ok]
  decide +kernel
def t124634 : CertTree := (.branch false t162606 [(2,t162607),(5,t162608),(7,t162609)])
theorem t124634_ok : checkTreeNode 12 85 12 [1,5,0,9,10,0,2,0,8,3,4] [] [] t124634 = true := by
  dsimp only [t124634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162606_ok,t162607_ok,t162608_ok,t162609_ok]
  decide +kernel
def t124633 : CertTree := (.dual 10 [(1,p 0x88e628d2c418820c2),(1,p 0x78e628b1c318818c2)] [])
theorem t124633_ok : checkTreeNode 12 85 12 [1,5,0,0,9,0,2,8,11,3,4] [] [] t124633 = true := by
  decide +kernel
def t124632 : CertTree := (.branch false t162602 [(2,t162603),(3,t162604),(8,t162605)])
theorem t124632_ok : checkTreeNode 12 85 12 [1,5,0,0,9,11,2,8,0,3,4] [] [] t124632 = true := by
  dsimp only [t124632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162602_ok,t162603_ok,t162604_ok,t162605_ok]
  decide +kernel
def t124631 : CertTree := (.branch false t162598 [(2,t162599),(5,t162600),(8,t162601)])
theorem t124631_ok : checkTreeNode 12 85 12 [1,5,0,11,9,0,2,8,0,3,4] [] [] t124631 = true := by
  dsimp only [t124631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162598_ok,t162599_ok,t162600_ok,t162601_ok]
  decide +kernel
def t124630 : CertTree := (.branch false t162594 [(3,t162595),(5,t162596),(8,t162597)])
theorem t124630_ok : checkTreeNode 12 85 12 [1,5,11,0,9,0,2,8,0,3,4] [] [] t124630 = true := by
  dsimp only [t124630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162594_ok,t162595_ok,t162596_ok,t162597_ok]
  decide +kernel
def t124629 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t124629_ok : checkTreeNode 12 85 12 [1,5,0,0,9,0,2,8,0,3,4] [11] [] t124629 = true := by
  decide +kernel
def t124628 : CertTree := (.dual 10002 [(909,p 0x8a231482c518820c2),(455,p 0x8a2314824418820c2),(454,p 0x318c)] [])
theorem t124628_ok : checkTreeNode 12 85 12 [1,5,0,9,0,0,2,8,11,3,4] [] [] t124628 = true := by
  decide +kernel
def t124627 : CertTree := (.branch false t162590 [(2,t162591),(4,t162592),(8,t162593)])
theorem t124627_ok : checkTreeNode 12 85 12 [1,5,0,9,0,11,2,8,0,3,4] [] [] t124627 = true := by
  dsimp only [t124627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162590_ok,t162591_ok,t162592_ok,t162593_ok]
  decide +kernel
def t124626 : CertTree := (.branch false t162586 [(2,t162587),(5,t162588),(8,t162589)])
theorem t124626_ok : checkTreeNode 12 85 12 [1,5,0,9,11,0,2,8,0,3,4] [] [] t124626 = true := by
  dsimp only [t124626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162586_ok,t162587_ok,t162588_ok,t162589_ok]
  decide +kernel
def t124625 : CertTree := (.branch false t162582 [(4,t162583),(5,t162584),(8,t162585)])
theorem t124625_ok : checkTreeNode 12 85 12 [1,5,11,9,0,0,2,8,0,3,4] [] [] t124625 = true := by
  dsimp only [t124625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162582_ok,t162583_ok,t162584_ok,t162585_ok]
  decide +kernel
def t124624 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t124624_ok : checkTreeNode 12 85 12 [1,5,0,9,0,0,2,8,0,3,4] [11] [] t124624 = true := by
  decide +kernel
def t124623 : CertTree := (.branch false t162578 [(2,t162579),(3,t162580),(7,t162581)])
theorem t124623_ok : checkTreeNode 12 85 12 [1,5,0,0,9,8,2,0,11,3,4] [] [] t124623 = true := by
  dsimp only [t124623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162578_ok,t162579_ok,t162580_ok,t162581_ok]
  decide +kernel
def t124622 : CertTree := (.branch false t162574 [(2,t162575),(3,t162576),(8,t162577)])
theorem t124622_ok : checkTreeNode 12 85 12 [1,5,0,0,9,8,2,11,0,3,4] [] [] t124622 = true := by
  dsimp only [t124622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162574_ok,t162575_ok,t162576_ok,t162577_ok]
  decide +kernel
def t124621 : CertTree := (.branch false t162570 [(2,t162571),(7,t162572),(8,t162573)])
theorem t124621_ok : checkTreeNode 12 85 12 [1,5,0,11,9,8,2,0,0,3,4] [] [] t124621 = true := by
  dsimp only [t124621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162570_ok,t162571_ok,t162572_ok,t162573_ok]
  decide +kernel
def t124620 : CertTree := (.conflictDup 0 3 4 6)
theorem t124620_ok : checkTreeNode 12 85 12 [1,5,11,0,9,8,2,0,0,3,4] [] [] t124620 = true := by
  decide +kernel
def t124619 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t124619_ok : checkTreeNode 12 85 12 [1,5,0,0,9,8,2,0,0,3,4] [11] [] t124619 = true := by
  decide +kernel
def t124618 : CertTree := (.branch false t162566 [(2,t162567),(4,t162568),(7,t162569)])
theorem t124618_ok : checkTreeNode 12 85 12 [1,5,0,9,0,8,2,0,11,3,4] [] [] t124618 = true := by
  dsimp only [t124618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162566_ok,t162567_ok,t162568_ok,t162569_ok]
  decide +kernel
def t124617 : CertTree := (.branch false t162562 [(2,t162563),(4,t162564),(8,t162565)])
theorem t124617_ok : checkTreeNode 12 85 12 [1,5,0,9,0,8,2,11,0,3,4] [] [] t124617 = true := by
  dsimp only [t124617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162562_ok,t162563_ok,t162564_ok,t162565_ok]
  decide +kernel
def t124616 : CertTree := (.branch false t162558 [(2,t162559),(7,t162560),(8,t162561)])
theorem t124616_ok : checkTreeNode 12 85 12 [1,5,0,9,11,8,2,0,0,3,4] [] [] t124616 = true := by
  dsimp only [t124616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162558_ok,t162559_ok,t162560_ok,t162561_ok]
  decide +kernel
def t124615 : CertTree := (.branch false t162554 [(4,t162555),(7,t162556),(8,t162557)])
theorem t124615_ok : checkTreeNode 12 85 12 [1,5,11,9,0,8,2,0,0,3,4] [] [] t124615 = true := by
  dsimp only [t124615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162554_ok,t162555_ok,t162556_ok,t162557_ok]
  decide +kernel
def t124614 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124614_ok : checkTreeNode 12 85 12 [1,5,0,9,0,8,2,0,0,3,4] [11] [] t124614 = true := by
  decide +kernel
def t88198 : CertTree := (.conflictDup 0 3 8 10)
theorem t88198_ok : checkTreeNode 12 85 11 [1,5,8,0,9,0,2,0,10,4,3] [] [] t88198 = true := by
  decide +kernel
def t88197 : CertTree := (.branch false t125075 [(3,t125076),(5,t125077),(8,t125078)])
theorem t88197_ok : checkTreeNode 12 85 11 [1,5,8,0,9,0,2,10,0,4,3] [] [] t88197 = true := by
  dsimp only [t88197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125075_ok,t125076_ok,t125077_ok,t125078_ok]
  decide +kernel
def t88196 : CertTree := (.dual 4 [(1,p 0x5d12107162106),(1,p 0x1344841c2108)] [])
theorem t88196_ok : checkTreeNode 12 85 11 [1,5,8,0,9,10,2,0,0,4,3] [] [] t88196 = true := by
  decide +kernel
def t88195 : CertTree := (.branch false t125071 [(5,t125072),(7,t125073),(8,t125074)])
theorem t88195_ok : checkTreeNode 12 85 11 [1,5,8,10,9,0,2,0,0,4,3] [] [] t88195 = true := by
  dsimp only [t88195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125071_ok,t125072_ok,t125073_ok,t125074_ok]
  decide +kernel
def t88194 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t88194_ok : checkTreeNode 12 85 11 [1,5,8,0,9,0,2,0,0,4,3] [10] [] t88194 = true := by
  decide +kernel
def t88193 : CertTree := (.conflictDup 2 4 8 11)
theorem t88193_ok : checkTreeNode 12 85 11 [1,5,8,9,0,0,2,0,10,4,3] [] [] t88193 = true := by
  decide +kernel
def t88192 : CertTree := (.branch false t125067 [(4,t125068),(5,t125069),(8,t125070)])
theorem t88192_ok : checkTreeNode 12 85 11 [1,5,8,9,0,0,2,10,0,4,3] [] [] t88192 = true := by
  dsimp only [t88192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125067_ok,t125068_ok,t125069_ok,t125070_ok]
  decide +kernel
def t88191 : CertTree := (.dual 5 [(1,p 0xba2420e21061e2948),(1,p 0x1544841c294a)] [])
theorem t88191_ok : checkTreeNode 12 85 11 [1,5,8,9,0,10,2,0,0,4,3] [] [] t88191 = true := by
  decide +kernel
def t88190 : CertTree := (.branch false t125063 [(5,t125064),(7,t125065),(8,t125066)])
theorem t88190_ok : checkTreeNode 12 85 11 [1,5,8,9,10,0,2,0,0,4,3] [] [] t88190 = true := by
  dsimp only [t88190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125063_ok,t125064_ok,t125065_ok,t125066_ok]
  decide +kernel
def t88189 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t88189_ok : checkTreeNode 12 85 11 [1,5,8,9,0,0,2,0,0,4,3] [10] [] t88189 = true := by
  decide +kernel
def t87660 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t87660_ok : checkTreeNode 12 85 11 [1,5,0,0,9,0,2,10,8,3,4] [] [] t87660 = true := by
  decide +kernel
def t87659 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t87659_ok : checkTreeNode 12 85 11 [1,5,0,0,9,10,2,0,8,3,4] [] [] t87659 = true := by
  decide +kernel
def t87658 : CertTree := (.advance 8 10 t124635)
theorem t87658_ok : checkTreeNode 12 85 11 [1,5,0,10,9,0,2,0,8,3,4] [] [] t87658 = true := by
  dsimp only [t87658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124635_ok]
  decide +kernel
def t87657 : CertTree := (.conflictDup 1 3 8 11)
theorem t87657_ok : checkTreeNode 12 85 11 [1,5,10,0,9,0,2,0,8,3,4] [] [] t87657 = true := by
  decide +kernel
def t87656 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t87656_ok : checkTreeNode 12 85 11 [1,5,0,0,9,0,2,0,8,3,4] [10] [] t87656 = true := by
  decide +kernel
def t87655 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t87655_ok : checkTreeNode 12 85 11 [1,5,0,9,0,0,2,10,8,3,4] [] [] t87655 = true := by
  decide +kernel
def t87654 : CertTree := (.dual 2 [(1,p 0x890838529418c6),(1,p 0x529418c6)] [])
theorem t87654_ok : checkTreeNode 12 85 11 [1,5,0,9,0,10,2,0,8,3,4] [] [] t87654 = true := by
  decide +kernel
def t87653 : CertTree := (.advance 8 10 t124634)
theorem t87653_ok : checkTreeNode 12 85 11 [1,5,0,9,10,0,2,0,8,3,4] [] [] t87653 = true := by
  dsimp only [t87653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124634_ok]
  decide +kernel
def t87652 : CertTree := (.conflictDup 1 3 8 11)
theorem t87652_ok : checkTreeNode 12 85 11 [1,5,10,9,0,0,2,0,8,3,4] [] [] t87652 = true := by
  decide +kernel
def t87651 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t87651_ok : checkTreeNode 12 85 11 [1,5,0,9,0,0,2,0,8,3,4] [10] [] t87651 = true := by
  decide +kernel
def t87650 : CertTree := (.branch false t124629 [(2,t124630),(3,t124631),(5,t124632),(8,t124633)])
theorem t87650_ok : checkTreeNode 12 85 11 [1,5,0,0,9,0,2,8,0,3,4] [] [] t87650 = true := by
  dsimp only [t87650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124629_ok,t124630_ok,t124631_ok,t124632_ok,t124633_ok]
  decide +kernel
def t87649 : CertTree := (.branch false t124624 [(2,t124625),(4,t124626),(5,t124627),(8,t124628)])
theorem t87649_ok : checkTreeNode 12 85 11 [1,5,0,9,0,0,2,8,0,3,4] [] [] t87649 = true := by
  dsimp only [t87649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124624_ok,t124625_ok,t124626_ok,t124627_ok,t124628_ok]
  decide +kernel
def t87648 : CertTree := (.branch false t124619 [(2,t124620),(3,t124621),(7,t124622),(8,t124623)])
theorem t87648_ok : checkTreeNode 12 85 11 [1,5,0,0,9,8,2,0,0,3,4] [] [] t87648 = true := by
  dsimp only [t87648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124619_ok,t124620_ok,t124621_ok,t124622_ok,t124623_ok]
  decide +kernel
def t87647 : CertTree := (.branch false t124614 [(2,t124615),(4,t124616),(7,t124617),(8,t124618)])
theorem t87647_ok : checkTreeNode 12 85 11 [1,5,0,9,0,8,2,0,0,3,4] [] [] t87647 = true := by
  dsimp only [t87647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124614_ok,t124615_ok,t124616_ok,t124617_ok,t124618_ok]
  decide +kernel
def t52299 : CertTree := (.conflictDup 1 3 8 10)
theorem t52299_ok : checkTreeNode 12 85 10 [1,5,8,0,0,0,2,0,9,4,3] [] [] t52299 = true := by
  decide +kernel
def t52298 : CertTree := (.dual 10000 [(3333,p 0xa4a47962108),(3334,p 0x94a46962108),(3333,p 0x162108)] [])
theorem t52298_ok : checkTreeNode 12 85 10 [1,5,8,0,0,0,2,9,0,4,3] [] [] t52298 = true := by
  decide +kernel
def t52297 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t52297_ok : checkTreeNode 12 85 10 [1,5,8,0,0,9,2,0,0,4,3] [] [] t52297 = true := by
  decide +kernel
def t52296 : CertTree := (.branch false t88194 [(3,t88195),(5,t88196),(7,t88197),(8,t88198)])
theorem t52296_ok : checkTreeNode 12 85 10 [1,5,8,0,9,0,2,0,0,4,3] [] [] t52296 = true := by
  dsimp only [t52296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88194_ok,t88195_ok,t88196_ok,t88197_ok,t88198_ok]
  decide +kernel
def t52295 : CertTree := (.branch false t88189 [(4,t88190),(5,t88191),(7,t88192),(8,t88193)])
theorem t52295_ok : checkTreeNode 12 85 10 [1,5,8,9,0,0,2,0,0,4,3] [] [] t52295 = true := by
  dsimp only [t52295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88189_ok,t88190_ok,t88191_ok,t88192_ok,t88193_ok]
  decide +kernel
def t52294 : CertTree := (.dual 48 [(2,p 0x175cb41c9a278c41852082902),(1,p 0x175c941c89e68a41842082102),(2,p 0x175c841c89e68841842082102),(3,p 0x1744841c79a2908),(1,p 0x84206962108)] [])
theorem t52294_ok : checkTreeNode 12 85 10 [1,5,8,0,0,0,2,0,0,4,3] [9] [] t52294 = true := by
  decide +kernel
def t51692 : CertTree := (.conflictDup 6 8 8 10)
theorem t51692_ok : checkTreeNode 12 85 10 [1,5,0,0,0,0,2,9,8,3,4] [] [] t51692 = true := by
  decide +kernel
def t51691 : CertTree := (.conflictDup 5 7 8 10)
theorem t51691_ok : checkTreeNode 12 85 10 [1,5,0,0,0,9,2,0,8,3,4] [] [] t51691 = true := by
  decide +kernel
def t51690 : CertTree := (.branch false t87656 [(2,t87657),(3,t87658),(5,t87659),(7,t87660)])
theorem t51690_ok : checkTreeNode 12 85 10 [1,5,0,0,9,0,2,0,8,3,4] [] [] t51690 = true := by
  dsimp only [t51690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87656_ok,t87657_ok,t87658_ok,t87659_ok,t87660_ok]
  decide +kernel
def t51689 : CertTree := (.branch false t87651 [(2,t87652),(4,t87653),(5,t87654),(7,t87655)])
theorem t51689_ok : checkTreeNode 12 85 10 [1,5,0,9,0,0,2,0,8,3,4] [] [] t51689 = true := by
  dsimp only [t51689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87651_ok,t87652_ok,t87653_ok,t87654_ok,t87655_ok]
  decide +kernel
def t51688 : CertTree := (.conflictDup 0 3 8 11)
theorem t51688_ok : checkTreeNode 12 85 10 [1,5,9,0,0,0,2,0,8,3,4] [] [] t51688 = true := by
  decide +kernel
def t51687 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t51687_ok : checkTreeNode 12 85 10 [1,5,0,0,0,0,2,0,8,3,4] [9] [] t51687 = true := by
  decide +kernel
def t51686 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t51686_ok : checkTreeNode 12 85 10 [1,5,0,0,0,0,2,8,9,3,4] [] [] t51686 = true := by
  decide +kernel
def t51685 : CertTree := (.dual 1 [(1,p 0x94a459218c6)] [])
theorem t51685_ok : checkTreeNode 12 85 10 [1,5,0,0,0,9,2,8,0,3,4] [] [] t51685 = true := by
  decide +kernel
def t51684 : CertTree := (.advance 6 8 t87650)
theorem t51684_ok : checkTreeNode 12 85 10 [1,5,0,0,9,0,2,8,0,3,4] [] [] t51684 = true := by
  dsimp only [t51684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87650_ok]
  decide +kernel
def t51683 : CertTree := (.advance 6 8 t87649)
theorem t51683_ok : checkTreeNode 12 85 10 [1,5,0,9,0,0,2,8,0,3,4] [] [] t51683 = true := by
  dsimp only [t51683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87649_ok]
  decide +kernel
def t51682 : CertTree := (.dual 10000 [(3333,p 0xa4a47962108),(3334,p 0x94a46962108),(3333,p 0x162108)] [])
theorem t51682_ok : checkTreeNode 12 85 10 [1,5,9,0,0,0,2,8,0,3,4] [] [] t51682 = true := by
  decide +kernel
def t51681 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t51681_ok : checkTreeNode 12 85 10 [1,5,0,0,0,0,2,8,0,3,4] [9] [] t51681 = true := by
  decide +kernel
def t51680 : CertTree := (.dual 2 [(1,p 0x44841c59218c6),(1,p 0x59218c6)] [])
theorem t51680_ok : checkTreeNode 12 85 10 [1,5,0,0,0,8,2,0,9,3,4] [] [] t51680 = true := by
  decide +kernel
def t51679 : CertTree := (.dual 1 [(1,p 0x94a459218c6)] [])
theorem t51679_ok : checkTreeNode 12 85 10 [1,5,0,0,0,8,2,9,0,3,4] [] [] t51679 = true := by
  decide +kernel
def t51678 : CertTree := (.advance 5 7 t87648)
theorem t51678_ok : checkTreeNode 12 85 10 [1,5,0,0,9,8,2,0,0,3,4] [] [] t51678 = true := by
  dsimp only [t51678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87648_ok]
  decide +kernel
def t51677 : CertTree := (.advance 5 7 t87647)
theorem t51677_ok : checkTreeNode 12 85 10 [1,5,0,9,0,8,2,0,0,3,4] [] [] t51677 = true := by
  dsimp only [t51677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87647_ok]
  decide +kernel
def t51676 : CertTree := (.dual 2 [(1,p 0x5512107162108),(1,p 0x162108)] [])
theorem t51676_ok : checkTreeNode 12 85 10 [1,5,9,0,0,8,2,0,0,3,4] [] [] t51676 = true := by
  decide +kernel
def t51675 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t51675_ok : checkTreeNode 12 85 10 [1,5,0,0,0,8,2,0,0,3,4] [9] [] t51675 = true := by
  decide +kernel
def t27537 : CertTree := (.branch false t52294 [(3,t52295),(4,t52296),(5,t52297),(7,t52298),(8,t52299)])
theorem t27537_ok : checkTreeNode 12 85 9 [1,5,8,0,0,0,2,0,0,4,3] [] [] t27537 = true := by
  dsimp only [t27537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52294_ok,t52295_ok,t52296_ok,t52297_ok,t52298_ok,t52299_ok]
  decide +kernel
def t27536 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t27536_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,2,0,0,4,3] [8] [] t27536 = true := by
  decide +kernel
def t27143 : CertTree := (.branch false t51687 [(2,t51688),(3,t51689),(4,t51690),(5,t51691),(7,t51692)])
theorem t27143_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,2,0,8,3,4] [] [] t27143 = true := by
  dsimp only [t27143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51687_ok,t51688_ok,t51689_ok,t51690_ok,t51691_ok,t51692_ok]
  decide +kernel
def t27142 : CertTree := (.branch false t51681 [(2,t51682),(3,t51683),(4,t51684),(5,t51685),(8,t51686)])
theorem t27142_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,2,8,0,3,4] [] [] t27142 = true := by
  dsimp only [t27142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51681_ok,t51682_ok,t51683_ok,t51684_ok,t51685_ok,t51686_ok]
  decide +kernel
def t27141 : CertTree := (.branch false t51675 [(2,t51676),(3,t51677),(4,t51678),(7,t51679),(8,t51680)])
theorem t27141_ok : checkTreeNode 12 85 9 [1,5,0,0,0,8,2,0,0,3,4] [] [] t27141 = true := by
  dsimp only [t27141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51675_ok,t51676_ok,t51677_ok,t51678_ok,t51679_ok,t51680_ok]
  decide +kernel
end Pure12L85
