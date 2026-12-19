import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210587 : CertTree := (.conflictDup 5 8 8 10)
theorem t210587_ok : checkTreeNode 12 85 17 [1,5,0,10,3,11,4,8,16,7,2] [] [] t210587 = true := by
  decide +kernel
def t210586 : CertTree := (.conflictDup 2 4 4 8)
theorem t210586_ok : checkTreeNode 12 85 17 [1,5,16,10,3,11,4,8,0,7,2] [] [] t210586 = true := by
  decide +kernel
def t210585 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t210585_ok : checkTreeNode 12 85 17 [1,5,0,10,3,11,4,8,0,7,2] [16] [] t210585 = true := by
  decide +kernel
def t209310 : CertTree := (.branch false t210585 [(2,t210586),(8,t210587)])
theorem t209310_ok : checkTreeNode 12 85 16 [1,5,0,10,3,11,4,8,0,7,2] [] [] t209310 = true := by
  dsimp only [t209310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210585_ok,t210586_ok,t210587_ok]
  decide +kernel
def t209309 : CertTree := (.conflictDup 0 3 8 11)
theorem t209309_ok : checkTreeNode 12 85 16 [1,5,15,8,3,13,4,10,12,7,2] [] [] t209309 = true := by
  decide +kernel
def t209308 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209308_ok : checkTreeNode 12 85 16 [1,5,0,8,3,13,4,10,12,7,2] [15] [] t209308 = true := by
  decide +kernel
def t209307 : CertTree := (.conflictDup 5 7 8 11)
theorem t209307_ok : checkTreeNode 12 85 16 [1,5,7,0,3,15,4,10,8,9,2] [] [] t209307 = true := by
  decide +kernel
def t209306 : CertTree := (.conflictDup 1 4 7 10)
theorem t209306_ok : checkTreeNode 12 85 16 [1,5,7,15,3,0,4,10,8,9,2] [] [] t209306 = true := by
  decide +kernel
def t209305 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t209305_ok : checkTreeNode 12 85 16 [1,5,7,0,3,0,4,10,8,9,2] [15] [] t209305 = true := by
  decide +kernel
def t205270 : CertTree := (.conflictDup 5 7 8 10)
theorem t205270_ok : checkTreeNode 12 85 15 [1,5,0,10,3,14,4,8,11,7,2] [] [] t205270 = true := by
  decide +kernel
def t205269 : CertTree := (.conflictDup 0 3 8 11)
theorem t205269_ok : checkTreeNode 12 85 15 [1,5,14,10,3,0,4,8,11,7,2] [] [] t205269 = true := by
  decide +kernel
def t205268 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205268_ok : checkTreeNode 12 85 15 [1,5,0,10,3,0,4,8,11,7,2] [14] [] t205268 = true := by
  decide +kernel
def t205267 : CertTree := (.advance 5 7 t209310)
theorem t205267_ok : checkTreeNode 12 85 15 [1,5,0,10,3,11,4,8,0,7,2] [] [] t205267 = true := by
  dsimp only [t205267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209310_ok]
  decide +kernel
def t205266 : CertTree := (.conflictDup 2 4 8 10)
theorem t205266_ok : checkTreeNode 12 85 15 [1,5,11,10,3,0,4,8,14,7,2] [] [] t205266 = true := by
  decide +kernel
def t205265 : CertTree := (.conflictDup 1 4 5 8)
theorem t205265_ok : checkTreeNode 12 85 15 [1,5,11,10,3,14,4,8,0,7,2] [] [] t205265 = true := by
  decide +kernel
def t205264 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t205264_ok : checkTreeNode 12 85 15 [1,5,11,10,3,0,4,8,0,7,2] [14] [] t205264 = true := by
  decide +kernel
def t205263 : CertTree := (.branch false t209308 [(2,t209309)])
theorem t205263_ok : checkTreeNode 12 85 15 [1,5,0,8,3,13,4,10,12,7,2] [] [] t205263 = true := by
  dsimp only [t205263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209308_ok,t209309_ok]
  decide +kernel
def t205262 : CertTree := (.conflictDup 4 6 8 10)
theorem t205262_ok : checkTreeNode 12 85 15 [1,5,7,0,3,14,4,11,9,8,2] [] [] t205262 = true := by
  decide +kernel
def t205261 : CertTree := (.conflictDup 3 5 8 10)
theorem t205261_ok : checkTreeNode 12 85 15 [1,5,7,14,3,0,4,11,9,8,2] [] [] t205261 = true := by
  decide +kernel
def t205260 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t205260_ok : checkTreeNode 12 85 15 [1,5,7,0,3,0,4,11,9,8,2] [14] [] t205260 = true := by
  decide +kernel
def t205259 : CertTree := (.branch false t209305 [(3,t209306),(5,t209307)])
theorem t205259_ok : checkTreeNode 12 85 15 [1,5,7,0,3,0,4,10,8,9,2] [] [] t205259 = true := by
  dsimp only [t205259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209305_ok,t209306_ok,t209307_ok]
  decide +kernel
def t194671 : CertTree := (.conflictDup 5 7 8 10)
theorem t194671_ok : checkTreeNode 12 85 14 [1,5,0,11,3,13,4,8,10,7,2] [] [] t194671 = true := by
  decide +kernel
def t194670 : CertTree := (.conflictDup 0 3 8 11)
theorem t194670_ok : checkTreeNode 12 85 14 [1,5,13,11,3,0,4,8,10,7,2] [] [] t194670 = true := by
  decide +kernel
def t194669 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194669_ok : checkTreeNode 12 85 14 [1,5,0,11,3,0,4,8,10,7,2] [13] [] t194669 = true := by
  decide +kernel
def t194668 : CertTree := (.branch false t205268 [(2,t205269),(5,t205270)])
theorem t194668_ok : checkTreeNode 12 85 14 [1,5,0,10,3,0,4,8,11,7,2] [] [] t194668 = true := by
  dsimp only [t194668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205268_ok,t205269_ok,t205270_ok]
  decide +kernel
def t194667 : CertTree := (.advance 4 6 t205267)
theorem t194667_ok : checkTreeNode 12 85 14 [1,5,0,10,3,11,4,8,0,7,2] [] [] t194667 = true := by
  dsimp only [t194667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205267_ok]
  decide +kernel
def t194666 : CertTree := (.branch false t205264 [(5,t205265),(8,t205266)])
theorem t194666_ok : checkTreeNode 12 85 14 [1,5,11,10,3,0,4,8,0,7,2] [] [] t194666 = true := by
  dsimp only [t194666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205264_ok,t205265_ok,t205266_ok]
  decide +kernel
def t194665 : CertTree := (.conflictDup 4 7 8 11)
theorem t194665_ok : checkTreeNode 12 85 14 [1,5,10,0,3,13,4,8,11,7,2] [] [] t194665 = true := by
  decide +kernel
def t194664 : CertTree := (.conflictDup 1 4 7 11)
theorem t194664_ok : checkTreeNode 12 85 14 [1,5,10,13,3,0,4,8,11,7,2] [] [] t194664 = true := by
  decide +kernel
def t194663 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t194663_ok : checkTreeNode 12 85 14 [1,5,10,0,3,0,4,8,11,7,2] [13] [] t194663 = true := by
  decide +kernel
def t194662 : CertTree := (.conflictDup 0 5 7 11)
theorem t194662_ok : checkTreeNode 12 85 14 [1,5,10,11,3,0,4,8,13,7,2] [] [] t194662 = true := by
  decide +kernel
def t194661 : CertTree := (.conflictDup 0 3 4 6)
theorem t194661_ok : checkTreeNode 12 85 14 [1,5,10,11,3,13,4,8,0,7,2] [] [] t194661 = true := by
  decide +kernel
def t194660 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194660_ok : checkTreeNode 12 85 14 [1,5,10,11,3,0,4,8,0,7,2] [13] [] t194660 = true := by
  decide +kernel
def t194659 : CertTree := (.conflictDup 5 7 8 10)
theorem t194659_ok : checkTreeNode 12 85 14 [1,5,0,8,3,13,4,12,10,7,2] [] [] t194659 = true := by
  decide +kernel
def t194658 : CertTree := (.conflictDup 0 3 8 11)
theorem t194658_ok : checkTreeNode 12 85 14 [1,5,13,8,3,0,4,12,10,7,2] [] [] t194658 = true := by
  decide +kernel
def t194657 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194657_ok : checkTreeNode 12 85 14 [1,5,0,8,3,0,4,12,10,7,2] [13] [] t194657 = true := by
  decide +kernel
def t194656 : CertTree := (.advance 6 8 t205263)
theorem t194656_ok : checkTreeNode 12 85 14 [1,5,0,8,3,13,4,10,12,7,2] [] [] t194656 = true := by
  dsimp only [t194656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205263_ok]
  decide +kernel
def t194655 : CertTree := (.conflictDup 2 4 8 11)
theorem t194655_ok : checkTreeNode 12 85 14 [1,5,13,8,3,0,4,10,12,7,2] [] [] t194655 = true := by
  decide +kernel
def t194654 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194654_ok : checkTreeNode 12 85 14 [1,5,0,8,3,0,4,10,12,7,2] [13] [] t194654 = true := by
  decide +kernel
def t194653 : CertTree := (.conflictDup 3 6 7 9)
theorem t194653_ok : checkTreeNode 12 85 14 [1,5,0,8,3,12,4,10,13,7,2] [] [] t194653 = true := by
  decide +kernel
def t194652 : CertTree := (.conflictDup 1 4 5 8)
theorem t194652_ok : checkTreeNode 12 85 14 [1,5,13,8,3,12,4,10,0,7,2] [] [] t194652 = true := by
  decide +kernel
def t194651 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194651_ok : checkTreeNode 12 85 14 [1,5,0,8,3,12,4,10,0,7,2] [13] [] t194651 = true := by
  decide +kernel
def t194650 : CertTree := (.conflictDup 4 7 8 10)
theorem t194650_ok : checkTreeNode 12 85 14 [1,5,9,0,3,13,4,7,12,8,2] [] [] t194650 = true := by
  decide +kernel
def t194649 : CertTree := (.conflictDup 2 4 8 11)
theorem t194649_ok : checkTreeNode 12 85 14 [1,5,9,13,3,0,4,7,12,8,2] [] [] t194649 = true := by
  decide +kernel
def t194648 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t194648_ok : checkTreeNode 12 85 14 [1,5,9,0,3,0,4,7,12,8,2] [13] [] t194648 = true := by
  decide +kernel
def t194647 : CertTree := (.conflictDup 5 7 8 10)
theorem t194647_ok : checkTreeNode 12 85 14 [1,5,0,7,3,13,4,12,8,9,2] [] [] t194647 = true := by
  decide +kernel
def t194646 : CertTree := (.conflictDup 0 3 8 11)
theorem t194646_ok : checkTreeNode 12 85 14 [1,5,13,7,3,0,4,12,8,9,2] [] [] t194646 = true := by
  decide +kernel
def t194645 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194645_ok : checkTreeNode 12 85 14 [1,5,0,7,3,0,4,12,8,9,2] [13] [] t194645 = true := by
  decide +kernel
def t194644 : CertTree := (.branch false t205260 [(3,t205261),(5,t205262)])
theorem t194644_ok : checkTreeNode 12 85 14 [1,5,7,0,3,0,4,11,9,8,2] [] [] t194644 = true := by
  dsimp only [t194644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205260_ok,t205261_ok,t205262_ok]
  decide +kernel
def t194643 : CertTree := (.advance 6 8 t205259)
theorem t194643_ok : checkTreeNode 12 85 14 [1,5,7,0,3,0,4,10,8,9,2] [] [] t194643 = true := by
  dsimp only [t194643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205259_ok]
  decide +kernel
def t173196 : CertTree := (.branch false t194669 [(2,t194670),(5,t194671)])
theorem t173196_ok : checkTreeNode 12 85 13 [1,5,0,11,3,0,4,8,10,7,2] [] [] t173196 = true := by
  dsimp only [t173196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194669_ok,t194670_ok,t194671_ok]
  decide +kernel
def t173195 : CertTree := (.advance 3 5 t194668)
theorem t173195_ok : checkTreeNode 12 85 13 [1,5,0,10,3,0,4,8,11,7,2] [] [] t173195 = true := by
  dsimp only [t173195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194668_ok]
  decide +kernel
def t173194 : CertTree := (.advance 3 5 t194667)
theorem t173194_ok : checkTreeNode 12 85 13 [1,5,0,10,3,11,4,8,0,7,2] [] [] t173194 = true := by
  dsimp only [t173194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194667_ok]
  decide +kernel
def t173193 : CertTree := (.advance 3 5 t194666)
theorem t173193_ok : checkTreeNode 12 85 13 [1,5,11,10,3,0,4,8,0,7,2] [] [] t173193 = true := by
  dsimp only [t173193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194666_ok]
  decide +kernel
def t173192 : CertTree := (.branch false t194663 [(3,t194664),(5,t194665)])
theorem t173192_ok : checkTreeNode 12 85 13 [1,5,10,0,3,0,4,8,11,7,2] [] [] t173192 = true := by
  dsimp only [t173192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194663_ok,t194664_ok,t194665_ok]
  decide +kernel
def t173191 : CertTree := (.branch false t194660 [(5,t194661),(8,t194662)])
theorem t173191_ok : checkTreeNode 12 85 13 [1,5,10,11,3,0,4,8,0,7,2] [] [] t173191 = true := by
  dsimp only [t173191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194660_ok,t194661_ok,t194662_ok]
  decide +kernel
def t173190 : CertTree := (.branch false t194657 [(2,t194658),(5,t194659)])
theorem t173190_ok : checkTreeNode 12 85 13 [1,5,0,8,3,0,4,12,10,7,2] [] [] t173190 = true := by
  dsimp only [t173190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194657_ok,t194658_ok,t194659_ok]
  decide +kernel
def t173189 : CertTree := (.conflictDup 4 7 8 11)
theorem t173189_ok : checkTreeNode 12 85 13 [1,5,0,8,3,12,4,0,10,7,2] [] [] t173189 = true := by
  decide +kernel
def t173188 : CertTree := (.conflictDup 1 3 8 10)
theorem t173188_ok : checkTreeNode 12 85 13 [1,5,12,8,3,0,4,0,10,7,2] [] [] t173188 = true := by
  decide +kernel
def t173187 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t173187_ok : checkTreeNode 12 85 13 [1,5,0,8,3,0,4,0,10,7,2] [12] [] t173187 = true := by
  decide +kernel
def t173186 : CertTree := (.branch false t194654 [(2,t194655),(5,t194656)])
theorem t173186_ok : checkTreeNode 12 85 13 [1,5,0,8,3,0,4,10,12,7,2] [] [] t173186 = true := by
  dsimp only [t173186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194654_ok,t194655_ok,t194656_ok]
  decide +kernel
def t173185 : CertTree := (.branch false t194651 [(2,t194652),(8,t194653)])
theorem t173185_ok : checkTreeNode 12 85 13 [1,5,0,8,3,12,4,10,0,7,2] [] [] t173185 = true := by
  dsimp only [t173185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194651_ok,t194652_ok,t194653_ok]
  decide +kernel
def t173184 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x5cb4a04a4e4483143988)] [])
theorem t173184_ok : checkTreeNode 12 85 13 [1,5,12,8,3,0,4,10,0,7,2] [] [] t173184 = true := by
  decide +kernel
def t173183 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t173183_ok : checkTreeNode 12 85 13 [1,5,0,8,3,0,4,10,0,7,2] [12] [] t173183 = true := by
  decide +kernel
def t173182 : CertTree := (.conflictDup 3 6 8 11)
theorem t173182_ok : checkTreeNode 12 85 13 [1,5,0,8,3,10,4,0,12,7,2] [] [] t173182 = true := by
  decide +kernel
def t173181 : CertTree := (.dual 1 [(1,p 0x94a418c6)] [])
theorem t173181_ok : checkTreeNode 12 85 13 [1,5,0,8,3,10,4,12,0,7,2] [] [] t173181 = true := by
  decide +kernel
def t173180 : CertTree := (.conflictDup 1 3 4 7)
theorem t173180_ok : checkTreeNode 12 85 13 [1,5,12,8,3,10,4,0,0,7,2] [] [] t173180 = true := by
  decide +kernel
def t173179 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t173179_ok : checkTreeNode 12 85 13 [1,5,0,8,3,10,4,0,0,7,2] [12] [] t173179 = true := by
  decide +kernel
def t173178 : CertTree := (.conflictDup 4 7 8 11)
theorem t173178_ok : checkTreeNode 12 85 13 [1,5,8,0,3,12,4,11,10,7,2] [] [] t173178 = true := by
  decide +kernel
def t173177 : CertTree := (.conflictDup 1 5 7 10)
theorem t173177_ok : checkTreeNode 12 85 13 [1,5,8,12,3,0,4,11,10,7,2] [] [] t173177 = true := by
  decide +kernel
def t173176 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t173176_ok : checkTreeNode 12 85 13 [1,5,8,0,3,0,4,11,10,7,2] [12] [] t173176 = true := by
  decide +kernel
def t173175 : CertTree := (.conflictDup 4 7 8 11)
theorem t173175_ok : checkTreeNode 12 85 13 [1,5,0,0,3,12,4,7,9,8,2] [] [] t173175 = true := by
  decide +kernel
def t173174 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t173174_ok : checkTreeNode 12 85 13 [1,5,0,12,3,0,4,7,9,8,2] [] [] t173174 = true := by
  decide +kernel
def t173173 : CertTree := (.conflictDup 1 3 8 10)
theorem t173173_ok : checkTreeNode 12 85 13 [1,5,12,0,3,0,4,7,9,8,2] [] [] t173173 = true := by
  decide +kernel
def t173172 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t173172_ok : checkTreeNode 12 85 13 [1,5,0,0,3,0,4,7,9,8,2] [12] [] t173172 = true := by
  decide +kernel
def t173171 : CertTree := (.branch false t194648 [(3,t194649),(5,t194650)])
theorem t173171_ok : checkTreeNode 12 85 13 [1,5,9,0,3,0,4,7,12,8,2] [] [] t173171 = true := by
  dsimp only [t173171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194648_ok,t194649_ok,t194650_ok]
  decide +kernel
def t173170 : CertTree := (.conflictDup 0 3 4 6)
theorem t173170_ok : checkTreeNode 12 85 13 [1,5,9,0,3,12,4,7,0,8,2] [] [] t173170 = true := by
  decide +kernel
def t173169 : CertTree := (.conflictDup 0 3 3 5)
theorem t173169_ok : checkTreeNode 12 85 13 [1,5,9,12,3,0,4,7,0,8,2] [] [] t173169 = true := by
  decide +kernel
def t173168 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t173168_ok : checkTreeNode 12 85 13 [1,5,9,0,3,0,4,7,0,8,2] [12] [] t173168 = true := by
  decide +kernel
def t173167 : CertTree := (.branch false t194645 [(2,t194646),(5,t194647)])
theorem t173167_ok : checkTreeNode 12 85 13 [1,5,0,7,3,0,4,12,8,9,2] [] [] t173167 = true := by
  dsimp only [t173167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194645_ok,t194646_ok,t194647_ok]
  decide +kernel
def t173166 : CertTree := (.conflictDup 4 7 8 11)
theorem t173166_ok : checkTreeNode 12 85 13 [1,5,0,7,3,12,4,0,8,9,2] [] [] t173166 = true := by
  decide +kernel
def t173165 : CertTree := (.conflictDup 2 4 8 11)
theorem t173165_ok : checkTreeNode 12 85 13 [1,5,12,7,3,0,4,0,8,9,2] [] [] t173165 = true := by
  decide +kernel
def t173164 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t173164_ok : checkTreeNode 12 85 13 [1,5,0,7,3,0,4,0,8,9,2] [12] [] t173164 = true := by
  decide +kernel
def t173163 : CertTree := (.advance 0 3 t194644)
theorem t173163_ok : checkTreeNode 12 85 13 [1,5,7,0,3,0,4,11,9,8,2] [] [] t173163 = true := by
  dsimp only [t173163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194644_ok]
  decide +kernel
def t173162 : CertTree := (.advance 0 3 t194643)
theorem t173162_ok : checkTreeNode 12 85 13 [1,5,7,0,3,0,4,10,8,9,2] [] [] t173162 = true := by
  dsimp only [t173162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194643_ok]
  decide +kernel
def t139006 : CertTree := (.conflictDup 5 7 8 10)
theorem t139006_ok : checkTreeNode 12 85 12 [1,5,0,0,3,11,4,10,8,7,2] [] [] t139006 = true := by
  decide +kernel
def t139005 : CertTree := (.conflictDup 3 5 6 8)
theorem t139005_ok : checkTreeNode 12 85 12 [1,5,0,11,3,0,4,10,8,7,2] [] [] t139005 = true := by
  decide +kernel
def t139004 : CertTree := (.conflictDup 0 3 8 11)
theorem t139004_ok : checkTreeNode 12 85 12 [1,5,11,0,3,0,4,10,8,7,2] [] [] t139004 = true := by
  decide +kernel
def t139003 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t139003_ok : checkTreeNode 12 85 12 [1,5,0,0,3,0,4,10,8,7,2] [11] [] t139003 = true := by
  decide +kernel
def t139002 : CertTree := (.conflictDup 6 8 8 10)
theorem t139002_ok : checkTreeNode 12 85 12 [1,5,0,10,3,0,4,11,8,7,2] [] [] t139002 = true := by
  decide +kernel
def t139001 : CertTree := (.conflictDup 5 7 8 10)
theorem t139001_ok : checkTreeNode 12 85 12 [1,5,0,10,3,11,4,0,8,7,2] [] [] t139001 = true := by
  decide +kernel
def t139000 : CertTree := (.conflictDup 0 3 8 11)
theorem t139000_ok : checkTreeNode 12 85 12 [1,5,11,10,3,0,4,0,8,7,2] [] [] t139000 = true := by
  decide +kernel
def t138999 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t138999_ok : checkTreeNode 12 85 12 [1,5,0,10,3,0,4,0,8,7,2] [11] [] t138999 = true := by
  decide +kernel
def t138998 : CertTree := (.conflictDup 4 7 7 9)
theorem t138998_ok : checkTreeNode 12 85 12 [1,5,0,0,3,11,4,8,10,7,2] [] [] t138998 = true := by
  decide +kernel
def t138997 : CertTree := (.advance 6 8 t173196)
theorem t138997_ok : checkTreeNode 12 85 12 [1,5,0,11,3,0,4,8,10,7,2] [] [] t138997 = true := by
  dsimp only [t138997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173196_ok]
  decide +kernel
def t138996 : CertTree := (.conflictDup 0 3 8 10)
theorem t138996_ok : checkTreeNode 12 85 12 [1,5,11,0,3,0,4,8,10,7,2] [] [] t138996 = true := by
  decide +kernel
def t138995 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t138995_ok : checkTreeNode 12 85 12 [1,5,0,0,3,0,4,8,10,7,2] [11] [] t138995 = true := by
  decide +kernel
def t138994 : CertTree := (.dual 4 [(1,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t138994_ok : checkTreeNode 12 85 12 [1,5,0,0,3,10,4,8,11,7,2] [] [] t138994 = true := by
  decide +kernel
def t138993 : CertTree := (.conflictDup 3 5 5 7)
theorem t138993_ok : checkTreeNode 12 85 12 [1,5,0,11,3,10,4,8,0,7,2] [] [] t138993 = true := by
  decide +kernel
def t138992 : CertTree := (.conflictDup 0 3 4 7)
theorem t138992_ok : checkTreeNode 12 85 12 [1,5,11,0,3,10,4,8,0,7,2] [] [] t138992 = true := by
  decide +kernel
def t138991 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t138991_ok : checkTreeNode 12 85 12 [1,5,0,0,3,10,4,8,0,7,2] [11] [] t138991 = true := by
  decide +kernel
def t138990 : CertTree := (.advance 6 8 t173195)
theorem t138990_ok : checkTreeNode 12 85 12 [1,5,0,10,3,0,4,8,11,7,2] [] [] t138990 = true := by
  dsimp only [t138990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173195_ok]
  decide +kernel
def t138989 : CertTree := (.advance 6 8 t173194)
theorem t138989_ok : checkTreeNode 12 85 12 [1,5,0,10,3,11,4,8,0,7,2] [] [] t138989 = true := by
  dsimp only [t138989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173194_ok]
  decide +kernel
def t138988 : CertTree := (.advance 6 8 t173193)
theorem t138988_ok : checkTreeNode 12 85 12 [1,5,11,10,3,0,4,8,0,7,2] [] [] t138988 = true := by
  dsimp only [t138988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173193_ok]
  decide +kernel
def t138987 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t138987_ok : checkTreeNode 12 85 12 [1,5,0,10,3,0,4,8,0,7,2] [11] [] t138987 = true := by
  decide +kernel
def t138986 : CertTree := (.advance 6 8 t173192)
theorem t138986_ok : checkTreeNode 12 85 12 [1,5,10,0,3,0,4,8,11,7,2] [] [] t138986 = true := by
  dsimp only [t138986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173192_ok]
  decide +kernel
def t138985 : CertTree := (.conflictDup 1 3 5 7)
theorem t138985_ok : checkTreeNode 12 85 12 [1,5,10,0,3,11,4,8,0,7,2] [] [] t138985 = true := by
  decide +kernel
def t138984 : CertTree := (.advance 6 8 t173191)
theorem t138984_ok : checkTreeNode 12 85 12 [1,5,10,11,3,0,4,8,0,7,2] [] [] t138984 = true := by
  dsimp only [t138984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173191_ok]
  decide +kernel
def t138983 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t138983_ok : checkTreeNode 12 85 12 [1,5,10,0,3,0,4,8,0,7,2] [11] [] t138983 = true := by
  decide +kernel
def t138982 : CertTree := (.branch false t173187 [(2,t173188),(5,t173189),(7,t173190)])
theorem t138982_ok : checkTreeNode 12 85 12 [1,5,0,8,3,0,4,0,10,7,2] [] [] t138982 = true := by
  dsimp only [t138982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173187_ok,t173188_ok,t173189_ok,t173190_ok]
  decide +kernel
def t138981 : CertTree := (.branch false t173183 [(2,t173184),(5,t173185),(8,t173186)])
theorem t138981_ok : checkTreeNode 12 85 12 [1,5,0,8,3,0,4,10,0,7,2] [] [] t138981 = true := by
  dsimp only [t138981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173183_ok,t173184_ok,t173185_ok,t173186_ok]
  decide +kernel
def t138980 : CertTree := (.branch false t173179 [(2,t173180),(7,t173181),(8,t173182)])
theorem t138980_ok : checkTreeNode 12 85 12 [1,5,0,8,3,10,4,0,0,7,2] [] [] t138980 = true := by
  dsimp only [t138980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173179_ok,t173180_ok,t173181_ok,t173182_ok]
  decide +kernel
def t138979 : CertTree := (.branch false t173176 [(3,t173177),(5,t173178)])
theorem t138979_ok : checkTreeNode 12 85 12 [1,5,8,0,3,0,4,11,10,7,2] [] [] t138979 = true := by
  dsimp only [t138979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173176_ok,t173177_ok,t173178_ok]
  decide +kernel
def t138978 : CertTree := (.conflictDup 0 3 4 6)
theorem t138978_ok : checkTreeNode 12 85 12 [1,5,8,0,3,11,4,0,10,7,2] [] [] t138978 = true := by
  decide +kernel
def t138977 : CertTree := (.conflictDup 2 4 8 11)
theorem t138977_ok : checkTreeNode 12 85 12 [1,5,8,11,3,0,4,0,10,7,2] [] [] t138977 = true := by
  decide +kernel
def t138976 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t138976_ok : checkTreeNode 12 85 12 [1,5,8,0,3,0,4,0,10,7,2] [11] [] t138976 = true := by
  decide +kernel
def t138975 : CertTree := (.conflictDup 5 7 8 10)
theorem t138975_ok : checkTreeNode 12 85 12 [1,5,0,0,3,11,4,9,7,8,2] [] [] t138975 = true := by
  decide +kernel
def t138974 : CertTree := (.dual 10000 [(741,p 0x4c931439882c518828c2),(370,p 0x44831431882c518828c2)] [])
theorem t138974_ok : checkTreeNode 12 85 12 [1,5,0,11,3,0,4,9,7,8,2] [] [] t138974 = true := by
  decide +kernel
def t138973 : CertTree := (.conflictDup 0 3 8 11)
theorem t138973_ok : checkTreeNode 12 85 12 [1,5,11,0,3,0,4,9,7,8,2] [] [] t138973 = true := by
  decide +kernel
def t138972 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t138972_ok : checkTreeNode 12 85 12 [1,5,0,0,3,0,4,9,7,8,2] [11] [] t138972 = true := by
  decide +kernel
def t138971 : CertTree := (.conflictDup 6 8 8 10)
theorem t138971_ok : checkTreeNode 12 85 12 [1,5,0,9,3,0,4,11,7,8,2] [] [] t138971 = true := by
  decide +kernel
def t138970 : CertTree := (.conflictDup 5 7 8 10)
theorem t138970_ok : checkTreeNode 12 85 12 [1,5,0,9,3,11,4,0,7,8,2] [] [] t138970 = true := by
  decide +kernel
def t138969 : CertTree := (.conflictDup 0 3 8 11)
theorem t138969_ok : checkTreeNode 12 85 12 [1,5,11,9,3,0,4,0,7,8,2] [] [] t138969 = true := by
  decide +kernel
def t138968 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t138968_ok : checkTreeNode 12 85 12 [1,5,0,9,3,0,4,0,7,8,2] [11] [] t138968 = true := by
  decide +kernel
def t138967 : CertTree := (.branch false t173172 [(2,t173173),(3,t173174),(5,t173175)])
theorem t138967_ok : checkTreeNode 12 85 12 [1,5,0,0,3,0,4,7,9,8,2] [] [] t138967 = true := by
  dsimp only [t138967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173172_ok,t173173_ok,t173174_ok,t173175_ok]
  decide +kernel
def t138966 : CertTree := (.branch false t173168 [(3,t173169),(5,t173170),(8,t173171)])
theorem t138966_ok : checkTreeNode 12 85 12 [1,5,9,0,3,0,4,7,0,8,2] [] [] t138966 = true := by
  dsimp only [t138966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173168_ok,t173169_ok,t173170_ok,t173171_ok]
  decide +kernel
def t138965 : CertTree := (.branch false t173164 [(2,t173165),(5,t173166),(7,t173167)])
theorem t138965_ok : checkTreeNode 12 85 12 [1,5,0,7,3,0,4,0,8,9,2] [] [] t138965 = true := by
  dsimp only [t138965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173164_ok,t173165_ok,t173166_ok,t173167_ok]
  decide +kernel
def t138964 : CertTree := (.advance 1 3 t173163)
theorem t138964_ok : checkTreeNode 12 85 12 [1,5,7,0,3,0,4,11,9,8,2] [] [] t138964 = true := by
  dsimp only [t138964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173163_ok]
  decide +kernel
def t138963 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t138963_ok : checkTreeNode 12 85 12 [1,5,7,0,3,11,4,0,9,8,2] [] [] t138963 = true := by
  decide +kernel
def t138962 : CertTree := (.dual 10 [(1,p 0x1325071e398a),(2,p 0x1321071e318a)] [])
theorem t138962_ok : checkTreeNode 12 85 12 [1,5,7,11,3,0,4,0,9,8,2] [] [] t138962 = true := by
  decide +kernel
def t138961 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t138961_ok : checkTreeNode 12 85 12 [1,5,7,0,3,0,4,0,9,8,2] [11] [] t138961 = true := by
  decide +kernel
def t138960 : CertTree := (.advance 1 3 t173162)
theorem t138960_ok : checkTreeNode 12 85 12 [1,5,7,0,3,0,4,10,8,9,2] [] [] t138960 = true := by
  dsimp only [t138960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173162_ok]
  decide +kernel
def t100229 : CertTree := (.branch false t139003 [(2,t139004),(3,t139005),(5,t139006)])
theorem t100229_ok : checkTreeNode 12 85 11 [1,5,0,0,3,0,4,10,8,7,2] [] [] t100229 = true := by
  dsimp only [t100229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139003_ok,t139004_ok,t139005_ok,t139006_ok]
  decide +kernel
def t100228 : CertTree := (.conflictDup 4 7 8 11)
theorem t100228_ok : checkTreeNode 12 85 11 [1,5,0,0,3,10,4,0,8,7,2] [] [] t100228 = true := by
  decide +kernel
def t100227 : CertTree := (.branch false t138999 [(2,t139000),(5,t139001),(7,t139002)])
theorem t100227_ok : checkTreeNode 12 85 11 [1,5,0,10,3,0,4,0,8,7,2] [] [] t100227 = true := by
  dsimp only [t100227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138999_ok,t139000_ok,t139001_ok,t139002_ok]
  decide +kernel
def t100226 : CertTree := (.conflictDup 1 3 8 10)
theorem t100226_ok : checkTreeNode 12 85 11 [1,5,10,0,3,0,4,0,8,7,2] [] [] t100226 = true := by
  decide +kernel
def t100225 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t100225_ok : checkTreeNode 12 85 11 [1,5,0,0,3,0,4,0,8,7,2] [10] [] t100225 = true := by
  decide +kernel
def t100224 : CertTree := (.branch false t138995 [(2,t138996),(3,t138997),(5,t138998)])
theorem t100224_ok : checkTreeNode 12 85 11 [1,5,0,0,3,0,4,8,10,7,2] [] [] t100224 = true := by
  dsimp only [t100224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138995_ok,t138996_ok,t138997_ok,t138998_ok]
  decide +kernel
def t100223 : CertTree := (.branch false t138991 [(2,t138992),(3,t138993),(8,t138994)])
theorem t100223_ok : checkTreeNode 12 85 11 [1,5,0,0,3,10,4,8,0,7,2] [] [] t100223 = true := by
  dsimp only [t100223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138991_ok,t138992_ok,t138993_ok,t138994_ok]
  decide +kernel
def t100222 : CertTree := (.branch false t138987 [(2,t138988),(5,t138989),(8,t138990)])
theorem t100222_ok : checkTreeNode 12 85 11 [1,5,0,10,3,0,4,8,0,7,2] [] [] t100222 = true := by
  dsimp only [t100222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138987_ok,t138988_ok,t138989_ok,t138990_ok]
  decide +kernel
def t100221 : CertTree := (.branch false t138983 [(3,t138984),(5,t138985),(8,t138986)])
theorem t100221_ok : checkTreeNode 12 85 11 [1,5,10,0,3,0,4,8,0,7,2] [] [] t100221 = true := by
  dsimp only [t100221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138983_ok,t138984_ok,t138985_ok,t138986_ok]
  decide +kernel
def t100220 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t100220_ok : checkTreeNode 12 85 11 [1,5,0,0,3,0,4,8,0,7,2] [10] [] t100220 = true := by
  decide +kernel
def t100219 : CertTree := (.advance 3 5 t138982)
theorem t100219_ok : checkTreeNode 12 85 11 [1,5,0,8,3,0,4,0,10,7,2] [] [] t100219 = true := by
  dsimp only [t100219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138982_ok]
  decide +kernel
def t100218 : CertTree := (.advance 3 5 t138981)
theorem t100218_ok : checkTreeNode 12 85 11 [1,5,0,8,3,0,4,10,0,7,2] [] [] t100218 = true := by
  dsimp only [t100218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138981_ok]
  decide +kernel
def t100217 : CertTree := (.advance 3 5 t138980)
theorem t100217_ok : checkTreeNode 12 85 11 [1,5,0,8,3,10,4,0,0,7,2] [] [] t100217 = true := by
  dsimp only [t100217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138980_ok]
  decide +kernel
def t100216 : CertTree := (.dual 11 [(1,p 0xbae4a0e4473143188),(1,p 0xba6420e3c73143188)] [])
theorem t100216_ok : checkTreeNode 12 85 11 [1,5,10,8,3,0,4,0,0,7,2] [] [] t100216 = true := by
  decide +kernel
def t100215 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t100215_ok : checkTreeNode 12 85 11 [1,5,0,8,3,0,4,0,0,7,2] [10] [] t100215 = true := by
  decide +kernel
def t100214 : CertTree := (.branch false t138976 [(3,t138977),(5,t138978),(7,t138979)])
theorem t100214_ok : checkTreeNode 12 85 11 [1,5,8,0,3,0,4,0,10,7,2] [] [] t100214 = true := by
  dsimp only [t100214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138976_ok,t138977_ok,t138978_ok,t138979_ok]
  decide +kernel
def t100213 : CertTree := (.conflictDup 0 3 6 8)
theorem t100213_ok : checkTreeNode 12 85 11 [1,5,8,0,3,0,4,10,0,7,2] [] [] t100213 = true := by
  decide +kernel
def t100212 : CertTree := (.conflictDup 0 3 5 7)
theorem t100212_ok : checkTreeNode 12 85 11 [1,5,8,0,3,10,4,0,0,7,2] [] [] t100212 = true := by
  decide +kernel
def t100211 : CertTree := (.conflictDup 1 3 3 5)
theorem t100211_ok : checkTreeNode 12 85 11 [1,5,8,10,3,0,4,0,0,7,2] [] [] t100211 = true := by
  decide +kernel
def t100210 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t100210_ok : checkTreeNode 12 85 11 [1,5,8,0,3,0,4,0,0,7,2] [10] [] t100210 = true := by
  decide +kernel
def t100209 : CertTree := (.branch false t138972 [(2,t138973),(3,t138974),(5,t138975)])
theorem t100209_ok : checkTreeNode 12 85 11 [1,5,0,0,3,0,4,9,7,8,2] [] [] t100209 = true := by
  dsimp only [t100209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138972_ok,t138973_ok,t138974_ok,t138975_ok]
  decide +kernel
def t100208 : CertTree := (.branch false t138968 [(2,t138969),(5,t138970),(7,t138971)])
theorem t100208_ok : checkTreeNode 12 85 11 [1,5,0,9,3,0,4,0,7,8,2] [] [] t100208 = true := by
  dsimp only [t100208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138968_ok,t138969_ok,t138970_ok,t138971_ok]
  decide +kernel
def t100207 : CertTree := (.conflictDup 0 3 6 8)
theorem t100207_ok : checkTreeNode 12 85 11 [1,5,8,0,3,0,4,10,7,9,2] [] [] t100207 = true := by
  decide +kernel
def t100206 : CertTree := (.conflictDup 0 3 5 7)
theorem t100206_ok : checkTreeNode 12 85 11 [1,5,8,0,3,10,4,0,7,9,2] [] [] t100206 = true := by
  decide +kernel
def t100205 : CertTree := (.conflictDup 2 4 8 11)
theorem t100205_ok : checkTreeNode 12 85 11 [1,5,8,10,3,0,4,0,7,9,2] [] [] t100205 = true := by
  decide +kernel
def t100204 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t100204_ok : checkTreeNode 12 85 11 [1,5,8,0,3,0,4,0,7,9,2] [10] [] t100204 = true := by
  decide +kernel
def t100203 : CertTree := (.advance 6 8 t138967)
theorem t100203_ok : checkTreeNode 12 85 11 [1,5,0,0,3,0,4,7,9,8,2] [] [] t100203 = true := by
  dsimp only [t100203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138967_ok]
  decide +kernel
def t100202 : CertTree := (.advance 6 8 t138966)
theorem t100202_ok : checkTreeNode 12 85 11 [1,5,9,0,3,0,4,7,0,8,2] [] [] t100202 = true := by
  dsimp only [t100202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138966_ok]
  decide +kernel
def t100201 : CertTree := (.advance 9 11 t138965)
theorem t100201_ok : checkTreeNode 12 85 11 [1,5,0,7,3,0,4,0,8,9,2] [] [] t100201 = true := by
  dsimp only [t100201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138965_ok]
  decide +kernel
def t100200 : CertTree := (.branch false t138961 [(3,t138962),(5,t138963),(7,t138964)])
theorem t100200_ok : checkTreeNode 12 85 11 [1,5,7,0,3,0,4,0,9,8,2] [] [] t100200 = true := by
  dsimp only [t100200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138961_ok,t138962_ok,t138963_ok,t138964_ok]
  decide +kernel
def t100199 : CertTree := (.advance 9 11 t138960)
theorem t100199_ok : checkTreeNode 12 85 11 [1,5,7,0,3,0,4,10,8,9,2] [] [] t100199 = true := by
  dsimp only [t100199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138960_ok]
  decide +kernel
def t100198 : CertTree := (.conflictDup 4 7 8 10)
theorem t100198_ok : checkTreeNode 12 85 11 [1,5,7,0,3,10,4,0,8,9,2] [] [] t100198 = true := by
  decide +kernel
def t100197 : CertTree := (.conflictDup 2 4 8 10)
theorem t100197_ok : checkTreeNode 12 85 11 [1,5,7,10,3,0,4,0,8,9,2] [] [] t100197 = true := by
  decide +kernel
def t100196 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t100196_ok : checkTreeNode 12 85 11 [1,5,7,0,3,0,4,0,8,9,2] [10] [] t100196 = true := by
  decide +kernel
def t62301 : CertTree := (.branch false t100225 [(2,t100226),(3,t100227),(5,t100228),(7,t100229)])
theorem t62301_ok : checkTreeNode 12 85 10 [1,5,0,0,3,0,4,0,8,7,2] [] [] t62301 = true := by
  dsimp only [t62301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100225_ok,t100226_ok,t100227_ok,t100228_ok,t100229_ok]
  decide +kernel
def t62300 : CertTree := (.branch false t100220 [(2,t100221),(3,t100222),(5,t100223),(8,t100224)])
theorem t62300_ok : checkTreeNode 12 85 10 [1,5,0,0,3,0,4,8,0,7,2] [] [] t62300 = true := by
  dsimp only [t62300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100220_ok,t100221_ok,t100222_ok,t100223_ok,t100224_ok]
  decide +kernel
def t62299 : CertTree := (.branch false t100215 [(2,t100216),(5,t100217),(7,t100218),(8,t100219)])
theorem t62299_ok : checkTreeNode 12 85 10 [1,5,0,8,3,0,4,0,0,7,2] [] [] t62299 = true := by
  dsimp only [t62299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100215_ok,t100216_ok,t100217_ok,t100218_ok,t100219_ok]
  decide +kernel
def t62298 : CertTree := (.branch false t100210 [(3,t100211),(5,t100212),(7,t100213),(8,t100214)])
theorem t62298_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,4,0,0,7,2] [] [] t62298 = true := by
  dsimp only [t62298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100210_ok,t100211_ok,t100212_ok,t100213_ok,t100214_ok]
  decide +kernel
def t62297 : CertTree := (.advance 9 11 t100209)
theorem t62297_ok : checkTreeNode 12 85 10 [1,5,0,0,3,0,4,9,7,8,2] [] [] t62297 = true := by
  dsimp only [t62297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100209_ok]
  decide +kernel
def t62296 : CertTree := (.dual 4 [(1,p 0x890838b1c318818c2),(1,p 0x1121071618c6)] [])
theorem t62296_ok : checkTreeNode 12 85 10 [1,5,0,0,3,9,4,0,7,8,2] [] [] t62296 = true := by
  decide +kernel
def t62295 : CertTree := (.advance 9 11 t100208)
theorem t62295_ok : checkTreeNode 12 85 10 [1,5,0,9,3,0,4,0,7,8,2] [] [] t62295 = true := by
  dsimp only [t62295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100208_ok]
  decide +kernel
def t62294 : CertTree := (.conflictDup 0 3 8 10)
theorem t62294_ok : checkTreeNode 12 85 10 [1,5,9,0,3,0,4,0,7,8,2] [] [] t62294 = true := by
  decide +kernel
def t62293 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t62293_ok : checkTreeNode 12 85 10 [1,5,0,0,3,0,4,0,7,8,2] [9] [] t62293 = true := by
  decide +kernel
def t62292 : CertTree := (.conflictDup 4 6 9 11)
theorem t62292_ok : checkTreeNode 12 85 10 [1,5,0,0,3,8,4,0,7,9,2] [] [] t62292 = true := by
  decide +kernel
def t62291 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t62291_ok : checkTreeNode 12 85 10 [1,5,0,0,3,8,4,9,7,0,2] [] [] t62291 = true := by
  decide +kernel
def t62290 : CertTree := (.conflictDup 3 5 5 7)
theorem t62290_ok : checkTreeNode 12 85 10 [1,5,0,9,3,8,4,0,7,0,2] [] [] t62290 = true := by
  decide +kernel
def t62289 : CertTree := (.conflictDup 0 3 4 7)
theorem t62289_ok : checkTreeNode 12 85 10 [1,5,9,0,3,8,4,0,7,0,2] [] [] t62289 = true := by
  decide +kernel
def t62288 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t62288_ok : checkTreeNode 12 85 10 [1,5,0,0,3,8,4,0,7,0,2] [9] [] t62288 = true := by
  decide +kernel
def t62287 : CertTree := (.conflictDup 3 5 9 11)
theorem t62287_ok : checkTreeNode 12 85 10 [1,5,0,8,3,0,4,0,7,9,2] [] [] t62287 = true := by
  decide +kernel
def t62286 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t62286_ok : checkTreeNode 12 85 10 [1,5,0,8,3,0,4,9,7,0,2] [] [] t62286 = true := by
  decide +kernel
def t62285 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x2e5a924c841c420c2c418820c2),(1731,p 0x5a94)] [])
theorem t62285_ok : checkTreeNode 12 85 10 [1,5,0,8,3,9,4,0,7,0,2] [] [] t62285 = true := by
  decide +kernel
def t62284 : CertTree := (.dual 16 [(2,p 0x172d492e4a0e4473143188),(1,p 0xb96a49121071e318a)] [])
theorem t62284_ok : checkTreeNode 12 85 10 [1,5,9,8,3,0,4,0,7,0,2] [] [] t62284 = true := by
  decide +kernel
def t62283 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t62283_ok : checkTreeNode 12 85 10 [1,5,0,8,3,0,4,0,7,0,2] [9] [] t62283 = true := by
  decide +kernel
def t62282 : CertTree := (.branch false t100204 [(3,t100205),(5,t100206),(7,t100207)])
theorem t62282_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,4,0,7,9,2] [] [] t62282 = true := by
  dsimp only [t62282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100204_ok,t100205_ok,t100206_ok,t100207_ok]
  decide +kernel
def t62281 : CertTree := (.conflictDup 1 3 6 8)
theorem t62281_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,4,9,7,0,2] [] [] t62281 = true := by
  decide +kernel
def t62280 : CertTree := (.conflictDup 1 3 5 7)
theorem t62280_ok : checkTreeNode 12 85 10 [1,5,8,0,3,9,4,0,7,0,2] [] [] t62280 = true := by
  decide +kernel
def t62279 : CertTree := (.dual 16 [(2,p 0x172d492e4a0e4473143188),(1,p 0xb96a49121071e318a)] [])
theorem t62279_ok : checkTreeNode 12 85 10 [1,5,8,9,3,0,4,0,7,0,2] [] [] t62279 = true := by
  decide +kernel
def t62278 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t62278_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,4,0,7,0,2] [9] [] t62278 = true := by
  decide +kernel
def t62277 : CertTree := (.advance 9 11 t100203)
theorem t62277_ok : checkTreeNode 12 85 10 [1,5,0,0,3,0,4,7,9,8,2] [] [] t62277 = true := by
  dsimp only [t62277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100203_ok]
  decide +kernel
def t62276 : CertTree := (.dual 4 [(1,p 0xa92940b1c318818c2),(1,p 0x25291618c6)] [])
theorem t62276_ok : checkTreeNode 12 85 10 [1,5,0,0,3,9,4,7,0,8,2] [] [] t62276 = true := by
  decide +kernel
def t62275 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418834518828c2),(527,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t62275_ok : checkTreeNode 12 85 10 [1,5,0,9,3,0,4,7,0,8,2] [] [] t62275 = true := by
  decide +kernel
def t62274 : CertTree := (.advance 9 11 t100202)
theorem t62274_ok : checkTreeNode 12 85 10 [1,5,9,0,3,0,4,7,0,8,2] [] [] t62274 = true := by
  dsimp only [t62274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100202_ok]
  decide +kernel
def t62273 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t62273_ok : checkTreeNode 12 85 10 [1,5,0,0,3,0,4,7,0,8,2] [9] [] t62273 = true := by
  decide +kernel
def t62272 : CertTree := (.conflictDup 6 8 9 11)
theorem t62272_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,4,7,0,9,2] [] [] t62272 = true := by
  decide +kernel
def t62271 : CertTree := (.dual 10000 [(357,p 0xb96a48b5205a8e4c931468a41852082902),(714,p 0xb96a48b5205a8e4c831468a41852082902),(358,p 0x2e5a923c63142108)] [])
theorem t62271_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,4,7,9,0,2] [] [] t62271 = true := by
  decide +kernel
def t62270 : CertTree := (.conflictDup 1 3 5 7)
theorem t62270_ok : checkTreeNode 12 85 10 [1,5,8,0,3,9,4,7,0,0,2] [] [] t62270 = true := by
  decide +kernel
def t62269 : CertTree := (.dual 10001 [(417,p 0x2eb96940b49c99062873103186),(833,p 0x175cb4a04a4e4473143188),(833,p 0xb528318c)] [])
theorem t62269_ok : checkTreeNode 12 85 10 [1,5,8,9,3,0,4,7,0,0,2] [] [] t62269 = true := by
  decide +kernel
def t62268 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t62268_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,4,7,0,0,2] [9] [] t62268 = true := by
  decide +kernel
def t62267 : CertTree := (.advance 3 5 t100201)
theorem t62267_ok : checkTreeNode 12 85 10 [1,5,0,7,3,0,4,0,8,9,2] [] [] t62267 = true := by
  dsimp only [t62267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100201_ok]
  decide +kernel
def t62266 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t62266_ok : checkTreeNode 12 85 10 [1,5,0,7,3,0,4,9,8,0,2] [] [] t62266 = true := by
  decide +kernel
def t62265 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x2e5a924c841c420c2c418820c2),(1731,p 0x5a94)] [])
theorem t62265_ok : checkTreeNode 12 85 10 [1,5,0,7,3,9,4,0,8,0,2] [] [] t62265 = true := by
  decide +kernel
def t62264 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t62264_ok : checkTreeNode 12 85 10 [1,5,9,7,3,0,4,0,8,0,2] [] [] t62264 = true := by
  decide +kernel
def t62263 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t62263_ok : checkTreeNode 12 85 10 [1,5,0,7,3,0,4,0,8,0,2] [9] [] t62263 = true := by
  decide +kernel
def t62262 : CertTree := (.advance 9 11 t100200)
theorem t62262_ok : checkTreeNode 12 85 10 [1,5,7,0,3,0,4,0,9,8,2] [] [] t62262 = true := by
  dsimp only [t62262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100200_ok]
  decide +kernel
def t62261 : CertTree := (.conflictDup 0 3 6 8)
theorem t62261_ok : checkTreeNode 12 85 10 [1,5,7,0,3,0,4,9,0,8,2] [] [] t62261 = true := by
  decide +kernel
def t62260 : CertTree := (.conflictDup 0 3 5 7)
theorem t62260_ok : checkTreeNode 12 85 10 [1,5,7,0,3,9,4,0,0,8,2] [] [] t62260 = true := by
  decide +kernel
def t62259 : CertTree := (.conflictDup 1 3 3 5)
theorem t62259_ok : checkTreeNode 12 85 10 [1,5,7,9,3,0,4,0,0,8,2] [] [] t62259 = true := by
  decide +kernel
def t62258 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t62258_ok : checkTreeNode 12 85 10 [1,5,7,0,3,0,4,0,0,8,2] [9] [] t62258 = true := by
  decide +kernel
def t62257 : CertTree := (.branch false t100196 [(3,t100197),(5,t100198),(7,t100199)])
theorem t62257_ok : checkTreeNode 12 85 10 [1,5,7,0,3,0,4,0,8,9,2] [] [] t62257 = true := by
  dsimp only [t62257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100196_ok,t100197_ok,t100198_ok,t100199_ok]
  decide +kernel
def t62256 : CertTree := (.conflictDup 0 3 6 8)
theorem t62256_ok : checkTreeNode 12 85 10 [1,5,7,0,3,0,4,9,8,0,2] [] [] t62256 = true := by
  decide +kernel
def t62255 : CertTree := (.conflictDup 0 3 5 7)
theorem t62255_ok : checkTreeNode 12 85 10 [1,5,7,0,3,9,4,0,8,0,2] [] [] t62255 = true := by
  decide +kernel
def t62254 : CertTree := (.conflictDup 1 3 3 5)
theorem t62254_ok : checkTreeNode 12 85 10 [1,5,7,9,3,0,4,0,8,0,2] [] [] t62254 = true := by
  decide +kernel
def t62253 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t62253_ok : checkTreeNode 12 85 10 [1,5,7,0,3,0,4,0,8,0,2] [9] [] t62253 = true := by
  decide +kernel
def t33140 : CertTree := (.advance 9 11 t62301)
theorem t33140_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,4,0,8,7,2] [] [] t33140 = true := by
  dsimp only [t33140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62301_ok]
  decide +kernel
def t33139 : CertTree := (.advance 9 11 t62300)
theorem t33139_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,4,8,0,7,2] [] [] t33139 = true := by
  dsimp only [t33139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62300_ok]
  decide +kernel
def t33138 : CertTree := (.dual 4 [(1,p 0x2e890838b1c318818c2),(1,p 0x4d121071618c6)] [])
theorem t33138_ok : checkTreeNode 12 85 9 [1,5,0,0,3,8,4,0,0,7,2] [] [] t33138 = true := by
  decide +kernel
def t33137 : CertTree := (.advance 9 11 t62299)
theorem t33137_ok : checkTreeNode 12 85 9 [1,5,0,8,3,0,4,0,0,7,2] [] [] t33137 = true := by
  dsimp only [t33137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62299_ok]
  decide +kernel
def t33136 : CertTree := (.advance 9 11 t62298)
theorem t33136_ok : checkTreeNode 12 85 9 [1,5,8,0,3,0,4,0,0,7,2] [] [] t33136 = true := by
  dsimp only [t33136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62298_ok]
  decide +kernel
def t33135 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t33135_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,4,0,0,7,2] [8] [] t33135 = true := by
  decide +kernel
def t33134 : CertTree := (.branch false t62293 [(2,t62294),(3,t62295),(5,t62296),(7,t62297)])
theorem t33134_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,4,0,7,8,2] [] [] t33134 = true := by
  dsimp only [t33134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62293_ok,t62294_ok,t62295_ok,t62296_ok,t62297_ok]
  decide +kernel
def t33133 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t33133_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,4,8,7,0,2] [] [] t33133 = true := by
  decide +kernel
def t33132 : CertTree := (.branch false t62288 [(2,t62289),(3,t62290),(7,t62291),(9,t62292)])
theorem t33132_ok : checkTreeNode 12 85 9 [1,5,0,0,3,8,4,0,7,0,2] [] [] t33132 = true := by
  dsimp only [t33132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62288_ok,t62289_ok,t62290_ok,t62291_ok,t62292_ok]
  decide +kernel
def t33131 : CertTree := (.branch false t62283 [(2,t62284),(5,t62285),(7,t62286),(9,t62287)])
theorem t33131_ok : checkTreeNode 12 85 9 [1,5,0,8,3,0,4,0,7,0,2] [] [] t33131 = true := by
  dsimp only [t33131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62283_ok,t62284_ok,t62285_ok,t62286_ok,t62287_ok]
  decide +kernel
def t33130 : CertTree := (.branch false t62278 [(3,t62279),(5,t62280),(7,t62281),(9,t62282)])
theorem t33130_ok : checkTreeNode 12 85 9 [1,5,8,0,3,0,4,0,7,0,2] [] [] t33130 = true := by
  dsimp only [t33130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62278_ok,t62279_ok,t62280_ok,t62281_ok,t62282_ok]
  decide +kernel
def t33129 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t33129_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,4,0,7,0,2] [8] [] t33129 = true := by
  decide +kernel
def t33128 : CertTree := (.branch false t62273 [(2,t62274),(3,t62275),(5,t62276),(8,t62277)])
theorem t33128_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,4,7,0,8,2] [] [] t33128 = true := by
  dsimp only [t33128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62273_ok,t62274_ok,t62275_ok,t62276_ok,t62277_ok]
  decide +kernel
def t33127 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c990628d2c518828c2),(1,p 0x172d4916a40b51c990628d2c418820c2)] [])
theorem t33127_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,4,7,8,0,2] [] [] t33127 = true := by
  decide +kernel
def t33126 : CertTree := (.conflictDup 4 6 6 8)
theorem t33126_ok : checkTreeNode 12 85 9 [1,5,0,0,3,8,4,7,0,0,2] [] [] t33126 = true := by
  decide +kernel
def t33125 : CertTree := (.conflictDup 3 5 6 8)
theorem t33125_ok : checkTreeNode 12 85 9 [1,5,0,8,3,0,4,7,0,0,2] [] [] t33125 = true := by
  decide +kernel
def t33124 : CertTree := (.branch false t62268 [(3,t62269),(5,t62270),(8,t62271),(9,t62272)])
theorem t33124_ok : checkTreeNode 12 85 9 [1,5,8,0,3,0,4,7,0,0,2] [] [] t33124 = true := by
  dsimp only [t33124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62268_ok,t62269_ok,t62270_ok,t62271_ok,t62272_ok]
  decide +kernel
def t33123 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t33123_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,4,7,0,0,2] [8] [] t33123 = true := by
  decide +kernel
def t33122 : CertTree := (.conflictDup 3 5 9 11)
theorem t33122_ok : checkTreeNode 12 85 9 [1,5,0,7,3,0,4,0,0,8,2] [] [] t33122 = true := by
  decide +kernel
def t33121 : CertTree := (.branch false t62263 [(2,t62264),(5,t62265),(7,t62266),(9,t62267)])
theorem t33121_ok : checkTreeNode 12 85 9 [1,5,0,7,3,0,4,0,8,0,2] [] [] t33121 = true := by
  dsimp only [t33121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62263_ok,t62264_ok,t62265_ok,t62266_ok,t62267_ok]
  decide +kernel
def t33120 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t33120_ok : checkTreeNode 12 85 9 [1,5,0,7,3,0,4,8,0,0,2] [] [] t33120 = true := by
  decide +kernel
def t33119 : CertTree := (.dual 10004 [(499,p 0x175d72907128309414420834618830c2),(277,p 0xbaeb908388418420a34618830c2),(692,p 0x1754842018c6),(1385,p 0xba64210)] [])
theorem t33119_ok : checkTreeNode 12 85 9 [1,5,0,7,3,8,4,0,0,0,2] [] [] t33119 = true := by
  decide +kernel
def t33118 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t33118_ok : checkTreeNode 12 85 9 [1,5,8,7,3,0,4,0,0,0,2] [] [] t33118 = true := by
  decide +kernel
def t33117 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t33117_ok : checkTreeNode 12 85 9 [1,5,0,7,3,0,4,0,0,0,2] [8] [] t33117 = true := by
  decide +kernel
def t33116 : CertTree := (.branch false t62258 [(3,t62259),(5,t62260),(7,t62261),(8,t62262)])
theorem t33116_ok : checkTreeNode 12 85 9 [1,5,7,0,3,0,4,0,0,8,2] [] [] t33116 = true := by
  dsimp only [t33116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62258_ok,t62259_ok,t62260_ok,t62261_ok,t62262_ok]
  decide +kernel
def t33115 : CertTree := (.branch false t62253 [(3,t62254),(5,t62255),(7,t62256),(9,t62257)])
theorem t33115_ok : checkTreeNode 12 85 9 [1,5,7,0,3,0,4,0,8,0,2] [] [] t33115 = true := by
  dsimp only [t33115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62253_ok,t62254_ok,t62255_ok,t62256_ok,t62257_ok]
  decide +kernel
def t33114 : CertTree := (.conflictDup 1 3 6 8)
theorem t33114_ok : checkTreeNode 12 85 9 [1,5,7,0,3,0,4,8,0,0,2] [] [] t33114 = true := by
  decide +kernel
def t33113 : CertTree := (.conflictDup 1 3 5 7)
theorem t33113_ok : checkTreeNode 12 85 9 [1,5,7,0,3,8,4,0,0,0,2] [] [] t33113 = true := by
  decide +kernel
def t33112 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t33112_ok : checkTreeNode 12 85 9 [1,5,7,8,3,0,4,0,0,0,2] [] [] t33112 = true := by
  decide +kernel
def t33111 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t33111_ok : checkTreeNode 12 85 9 [1,5,7,0,3,0,4,0,0,0,2] [8] [] t33111 = true := by
  decide +kernel
def t16595 : CertTree := (.branch false t33135 [(2,t33136),(3,t33137),(5,t33138),(7,t33139),(8,t33140)])
theorem t16595_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,4,0,0,7,2] [] [] t16595 = true := by
  dsimp only [t16595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33135_ok,t33136_ok,t33137_ok,t33138_ok,t33139_ok,t33140_ok]
  decide +kernel
def t16594 : CertTree := (.branch false t33129 [(2,t33130),(3,t33131),(5,t33132),(7,t33133),(9,t33134)])
theorem t16594_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,4,0,7,0,2] [] [] t16594 = true := by
  dsimp only [t16594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33129_ok,t33130_ok,t33131_ok,t33132_ok,t33133_ok,t33134_ok]
  decide +kernel
def t16593 : CertTree := (.branch false t33123 [(2,t33124),(3,t33125),(5,t33126),(8,t33127),(9,t33128)])
theorem t16593_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,4,7,0,0,2] [] [] t16593 = true := by
  dsimp only [t16593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33123_ok,t33124_ok,t33125_ok,t33126_ok,t33127_ok,t33128_ok]
  decide +kernel
def t16592 : CertTree := (.dual 5003 [(195,p 0x2ebae5a0e2d061682933c718838c2),(552,p 0xbae890838b1c318818c2),(97,p 0xba6890838b1c318818c2),(65,p 0x174d121071618c6),(65,p 0x5d321081218c6)] [])
theorem t16592_ok : checkTreeNode 12 85 8 [1,5,0,0,3,7,4,0,0,0,2] [] [] t16592 = true := by
  decide +kernel
def t16591 : CertTree := (.branch false t33117 [(2,t33118),(5,t33119),(7,t33120),(8,t33121),(9,t33122)])
theorem t16591_ok : checkTreeNode 12 85 8 [1,5,0,7,3,0,4,0,0,0,2] [] [] t16591 = true := by
  dsimp only [t16591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33117_ok,t33118_ok,t33119_ok,t33120_ok,t33121_ok,t33122_ok]
  decide +kernel
def t16590 : CertTree := (.branch false t33111 [(3,t33112),(5,t33113),(7,t33114),(8,t33115),(9,t33116)])
theorem t16590_ok : checkTreeNode 12 85 8 [1,5,7,0,3,0,4,0,0,0,2] [] [] t16590 = true := by
  dsimp only [t16590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33111_ok,t33112_ok,t33113_ok,t33114_ok,t33115_ok,t33116_ok]
  decide +kernel
def t16589 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t16589_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,4,0,0,0,2] [7] [] t16589 = true := by
  decide +kernel
def t7691 : CertTree := (.branch false t16589 [(2,t16590),(3,t16591),(5,t16592),(7,t16593),(8,t16594),(9,t16595)])
theorem t7691_ok : checkTreeNode 12 85 7 [1,5,0,0,3,0,4,0,0,0,2] [] [] t7691 = true := by
  dsimp only [t7691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16589_ok,t16590_ok,t16591_ok,t16592_ok,t16593_ok,t16594_ok,t16595_ok]
  decide +kernel
def t2979 : CertTree := (.advance 0 2 t7691)
theorem t2979_ok : checkTreeNode 12 85 6 [1,5,0,0,3,0,4,0,0,0,2] [] [] t2979 = true := by
  dsimp only [t2979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7691_ok]
  decide +kernel
end Pure12L85
