import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202676 : CertTree := (.conflictDup 4 6 8 11)
theorem t202676_ok : checkTreeNode 12 85 15 [1,4,0,7,12,11,2,8,14,6,3] [] [] t202676 = true := by
  decide +kernel
def t202675 : CertTree := (.conflictDup 2 4 5 8)
theorem t202675_ok : checkTreeNode 12 85 15 [1,4,14,7,12,11,2,8,0,6,3] [] [] t202675 = true := by
  decide +kernel
def t202674 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202674_ok : checkTreeNode 12 85 15 [1,4,0,7,12,11,2,8,0,6,3] [14] [] t202674 = true := by
  decide +kernel
def t202673 : CertTree := (.conflictDup 1 4 8 11)
theorem t202673_ok : checkTreeNode 12 85 15 [1,4,12,7,0,11,2,8,14,6,3] [] [] t202673 = true := by
  decide +kernel
def t202672 : CertTree := (.conflictDup 3 5 5 8)
theorem t202672_ok : checkTreeNode 12 85 15 [1,4,12,7,14,11,2,8,0,6,3] [] [] t202672 = true := by
  decide +kernel
def t202671 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t202671_ok : checkTreeNode 12 85 15 [1,4,12,7,0,11,2,8,0,6,3] [14] [] t202671 = true := by
  decide +kernel
def t202670 : CertTree := (.conflictDup 4 6 8 10)
theorem t202670_ok : checkTreeNode 12 85 15 [1,4,0,7,12,8,2,11,14,6,3] [] [] t202670 = true := by
  decide +kernel
def t202669 : CertTree := (.conflictDup 2 4 5 8)
theorem t202669_ok : checkTreeNode 12 85 15 [1,4,14,7,12,8,2,11,0,6,3] [] [] t202669 = true := by
  decide +kernel
def t202668 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202668_ok : checkTreeNode 12 85 15 [1,4,0,7,12,8,2,11,0,6,3] [14] [] t202668 = true := by
  decide +kernel
def t202667 : CertTree := (.conflictDup 1 4 8 11)
theorem t202667_ok : checkTreeNode 12 85 15 [1,4,12,7,0,8,2,11,14,6,3] [] [] t202667 = true := by
  decide +kernel
def t202666 : CertTree := (.conflictDup 3 5 5 8)
theorem t202666_ok : checkTreeNode 12 85 15 [1,4,12,7,14,8,2,11,0,6,3] [] [] t202666 = true := by
  decide +kernel
def t202665 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t202665_ok : checkTreeNode 12 85 15 [1,4,12,7,0,8,2,11,0,6,3] [14] [] t202665 = true := by
  decide +kernel
def t202664 : CertTree := (.conflictDup 5 8 8 11)
theorem t202664_ok : checkTreeNode 12 85 15 [1,4,0,7,8,11,2,10,14,6,3] [] [] t202664 = true := by
  decide +kernel
def t202663 : CertTree := (.conflictDup 2 4 4 7)
theorem t202663_ok : checkTreeNode 12 85 15 [1,4,14,7,8,11,2,10,0,6,3] [] [] t202663 = true := by
  decide +kernel
def t202662 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202662_ok : checkTreeNode 12 85 15 [1,4,0,7,8,11,2,10,0,6,3] [14] [] t202662 = true := by
  decide +kernel
def t202661 : CertTree := (.conflictDup 5 8 8 11)
theorem t202661_ok : checkTreeNode 12 85 15 [1,4,0,7,8,10,2,11,14,6,3] [] [] t202661 = true := by
  decide +kernel
def t202660 : CertTree := (.conflictDup 1 3 4 6)
theorem t202660_ok : checkTreeNode 12 85 15 [1,4,14,7,8,10,2,11,0,6,3] [] [] t202660 = true := by
  decide +kernel
def t202659 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202659_ok : checkTreeNode 12 85 15 [1,4,0,7,8,10,2,11,0,6,3] [14] [] t202659 = true := by
  decide +kernel
def t202658 : CertTree := (.conflictDup 6 8 8 10)
theorem t202658_ok : checkTreeNode 12 85 15 [1,4,7,13,8,0,2,14,10,6,3] [] [] t202658 = true := by
  decide +kernel
def t202657 : CertTree := (.conflictDup 5 7 8 10)
theorem t202657_ok : checkTreeNode 12 85 15 [1,4,7,13,8,14,2,0,10,6,3] [] [] t202657 = true := by
  decide +kernel
def t202656 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t202656_ok : checkTreeNode 12 85 15 [1,4,7,13,8,0,2,0,10,6,3] [14] [] t202656 = true := by
  decide +kernel
def t202222 : CertTree := (.conflictDup 4 6 8 11)
theorem t202222_ok : checkTreeNode 12 85 15 [1,4,0,10,2,14,11,8,7,6,3] [] [] t202222 = true := by
  decide +kernel
def t202221 : CertTree := (.conflictDup 2 4 7 11)
theorem t202221_ok : checkTreeNode 12 85 15 [1,4,14,10,2,0,11,8,7,6,3] [] [] t202221 = true := by
  decide +kernel
def t202220 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202220_ok : checkTreeNode 12 85 15 [1,4,0,10,2,0,11,8,7,6,3] [14] [] t202220 = true := by
  decide +kernel
def t202219 : CertTree := (.conflictDup 4 6 8 11)
theorem t202219_ok : checkTreeNode 12 85 15 [1,4,0,10,2,14,8,11,7,6,3] [] [] t202219 = true := by
  decide +kernel
def t202218 : CertTree := (.conflictDup 2 4 7 10)
theorem t202218_ok : checkTreeNode 12 85 15 [1,4,14,10,2,0,8,11,7,6,3] [] [] t202218 = true := by
  decide +kernel
def t202217 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202217_ok : checkTreeNode 12 85 15 [1,4,0,10,2,0,8,11,7,6,3] [14] [] t202217 = true := by
  decide +kernel
def t202216 : CertTree := (.conflictDup 3 5 8 11)
theorem t202216_ok : checkTreeNode 12 85 15 [1,4,0,14,2,8,12,11,7,6,3] [] [] t202216 = true := by
  decide +kernel
def t202215 : CertTree := (.conflictDup 1 3 7 9)
theorem t202215_ok : checkTreeNode 12 85 15 [1,4,14,0,2,8,12,11,7,6,3] [] [] t202215 = true := by
  decide +kernel
def t202214 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t202214_ok : checkTreeNode 12 85 15 [1,4,0,0,2,8,12,11,7,6,3] [14] [] t202214 = true := by
  decide +kernel
def t202213 : CertTree := (.conflictDup 4 6 8 11)
theorem t202213_ok : checkTreeNode 12 85 15 [1,4,0,8,2,14,12,11,7,6,3] [] [] t202213 = true := by
  decide +kernel
def t202212 : CertTree := (.conflictDup 0 4 7 11)
theorem t202212_ok : checkTreeNode 12 85 15 [1,4,14,8,2,0,12,11,7,6,3] [] [] t202212 = true := by
  decide +kernel
def t202211 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202211_ok : checkTreeNode 12 85 15 [1,4,0,8,2,0,12,11,7,6,3] [14] [] t202211 = true := by
  decide +kernel
def t202210 : CertTree := (.conflictDup 4 6 8 11)
theorem t202210_ok : checkTreeNode 12 85 15 [1,4,0,8,2,14,11,12,7,6,3] [] [] t202210 = true := by
  decide +kernel
def t202209 : CertTree := (.conflictDup 1 5 7 11)
theorem t202209_ok : checkTreeNode 12 85 15 [1,4,14,8,2,0,11,12,7,6,3] [] [] t202209 = true := by
  decide +kernel
def t202208 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202208_ok : checkTreeNode 12 85 15 [1,4,0,8,2,0,11,12,7,6,3] [14] [] t202208 = true := by
  decide +kernel
def t189272 : CertTree := (.conflictDup 3 7 7 11)
theorem t189272_ok : checkTreeNode 12 85 14 [1,4,0,7,11,10,2,13,8,6,3] [] [] t189272 = true := by
  decide +kernel
def t189271 : CertTree := (.conflictDup 1 3 8 11)
theorem t189271_ok : checkTreeNode 12 85 14 [1,4,13,7,11,10,2,0,8,6,3] [] [] t189271 = true := by
  decide +kernel
def t189270 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189270_ok : checkTreeNode 12 85 14 [1,4,0,7,11,10,2,0,8,6,3] [13] [] t189270 = true := by
  decide +kernel
def t189269 : CertTree := (.conflictDup 0 4 6 9)
theorem t189269_ok : checkTreeNode 12 85 14 [1,4,11,7,0,10,2,13,8,6,3] [] [] t189269 = true := by
  decide +kernel
def t189268 : CertTree := (.conflictDup 0 4 4 6)
theorem t189268_ok : checkTreeNode 12 85 14 [1,4,11,7,13,10,2,0,8,6,3] [] [] t189268 = true := by
  decide +kernel
def t189267 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t189267_ok : checkTreeNode 12 85 14 [1,4,11,7,0,10,2,0,8,6,3] [13] [] t189267 = true := by
  decide +kernel
def t189266 : CertTree := (.branch false t202674 [(2,t202675),(8,t202676)])
theorem t189266_ok : checkTreeNode 12 85 14 [1,4,0,7,12,11,2,8,0,6,3] [] [] t189266 = true := by
  dsimp only [t189266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202674_ok,t202675_ok,t202676_ok]
  decide +kernel
def t189265 : CertTree := (.branch false t202671 [(4,t202672),(8,t202673)])
theorem t189265_ok : checkTreeNode 12 85 14 [1,4,12,7,0,11,2,8,0,6,3] [] [] t189265 = true := by
  dsimp only [t189265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202671_ok,t202672_ok,t202673_ok]
  decide +kernel
def t189264 : CertTree := (.conflictDup 5 8 8 11)
theorem t189264_ok : checkTreeNode 12 85 14 [1,4,0,7,11,12,2,8,13,6,3] [] [] t189264 = true := by
  decide +kernel
def t189263 : CertTree := (.conflictDup 0 4 4 7)
theorem t189263_ok : checkTreeNode 12 85 14 [1,4,13,7,11,12,2,8,0,6,3] [] [] t189263 = true := by
  decide +kernel
def t189262 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189262_ok : checkTreeNode 12 85 14 [1,4,0,7,11,12,2,8,0,6,3] [13] [] t189262 = true := by
  decide +kernel
def t189261 : CertTree := (.conflictDup 2 4 8 10)
theorem t189261_ok : checkTreeNode 12 85 14 [1,4,12,7,11,0,2,8,13,6,3] [] [] t189261 = true := by
  decide +kernel
def t189260 : CertTree := (.conflictDup 1 4 5 8)
theorem t189260_ok : checkTreeNode 12 85 14 [1,4,12,7,11,13,2,8,0,6,3] [] [] t189260 = true := by
  decide +kernel
def t189259 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189259_ok : checkTreeNode 12 85 14 [1,4,12,7,11,0,2,8,0,6,3] [13] [] t189259 = true := by
  decide +kernel
def t189258 : CertTree := (.conflictDup 1 4 8 11)
theorem t189258_ok : checkTreeNode 12 85 14 [1,4,11,7,12,0,2,8,13,6,3] [] [] t189258 = true := by
  decide +kernel
def t189257 : CertTree := (.conflictDup 0 4 5 8)
theorem t189257_ok : checkTreeNode 12 85 14 [1,4,11,7,12,13,2,8,0,6,3] [] [] t189257 = true := by
  decide +kernel
def t189256 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189256_ok : checkTreeNode 12 85 14 [1,4,11,7,12,0,2,8,0,6,3] [13] [] t189256 = true := by
  decide +kernel
def t189255 : CertTree := (.conflictDup 3 5 8 11)
theorem t189255_ok : checkTreeNode 12 85 14 [1,4,0,7,13,8,2,12,11,6,3] [] [] t189255 = true := by
  decide +kernel
def t189254 : CertTree := (.conflictDup 2 4 8 11)
theorem t189254_ok : checkTreeNode 12 85 14 [1,4,13,7,0,8,2,12,11,6,3] [] [] t189254 = true := by
  decide +kernel
def t189253 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189253_ok : checkTreeNode 12 85 14 [1,4,0,7,0,8,2,12,11,6,3] [13] [] t189253 = true := by
  decide +kernel
def t189252 : CertTree := (.branch false t202668 [(2,t202669),(8,t202670)])
theorem t189252_ok : checkTreeNode 12 85 14 [1,4,0,7,12,8,2,11,0,6,3] [] [] t189252 = true := by
  dsimp only [t189252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202668_ok,t202669_ok,t202670_ok]
  decide +kernel
def t189251 : CertTree := (.branch false t202665 [(4,t202666),(8,t202667)])
theorem t189251_ok : checkTreeNode 12 85 14 [1,4,12,7,0,8,2,11,0,6,3] [] [] t189251 = true := by
  dsimp only [t189251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202665_ok,t202666_ok,t202667_ok]
  decide +kernel
def t189250 : CertTree := (.conflictDup 5 8 8 11)
theorem t189250_ok : checkTreeNode 12 85 14 [1,4,0,7,11,8,2,12,13,6,3] [] [] t189250 = true := by
  decide +kernel
def t189249 : CertTree := (.conflictDup 0 3 3 5)
theorem t189249_ok : checkTreeNode 12 85 14 [1,4,13,7,11,8,2,12,0,6,3] [] [] t189249 = true := by
  decide +kernel
def t189248 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189248_ok : checkTreeNode 12 85 14 [1,4,0,7,11,8,2,12,0,6,3] [13] [] t189248 = true := by
  decide +kernel
def t189247 : CertTree := (.conflictDup 3 7 7 11)
theorem t189247_ok : checkTreeNode 12 85 14 [1,4,0,7,8,13,2,10,11,6,3] [] [] t189247 = true := by
  decide +kernel
def t189246 : CertTree := (.conflictDup 2 4 8 11)
theorem t189246_ok : checkTreeNode 12 85 14 [1,4,13,7,8,0,2,10,11,6,3] [] [] t189246 = true := by
  decide +kernel
def t189245 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189245_ok : checkTreeNode 12 85 14 [1,4,0,7,8,0,2,10,11,6,3] [13] [] t189245 = true := by
  decide +kernel
def t189244 : CertTree := (.branch false t202662 [(2,t202663),(8,t202664)])
theorem t189244_ok : checkTreeNode 12 85 14 [1,4,0,7,8,11,2,10,0,6,3] [] [] t189244 = true := by
  dsimp only [t189244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202662_ok,t202663_ok,t202664_ok]
  decide +kernel
def t189243 : CertTree := (.branch false t202659 [(2,t202660),(8,t202661)])
theorem t189243_ok : checkTreeNode 12 85 14 [1,4,0,7,8,10,2,11,0,6,3] [] [] t189243 = true := by
  dsimp only [t189243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202659_ok,t202660_ok,t202661_ok]
  decide +kernel
def t189242 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t189242_ok : checkTreeNode 12 85 14 [1,4,7,0,8,0,2,13,10,6,3] [] [] t189242 = true := by
  decide +kernel
def t189241 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t189241_ok : checkTreeNode 12 85 14 [1,4,7,0,8,13,2,0,10,6,3] [] [] t189241 = true := by
  decide +kernel
def t189240 : CertTree := (.branch false t202656 [(5,t202657),(7,t202658)])
theorem t189240_ok : checkTreeNode 12 85 14 [1,4,7,13,8,0,2,0,10,6,3] [] [] t189240 = true := by
  dsimp only [t189240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202656_ok,t202657_ok,t202658_ok]
  decide +kernel
def t189239 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t189239_ok : checkTreeNode 12 85 14 [1,4,7,0,8,0,2,0,10,6,3] [13] [] t189239 = true := by
  decide +kernel
def t188166 : CertTree := (.branch false t202220 [(2,t202221),(5,t202222)])
theorem t188166_ok : checkTreeNode 12 85 14 [1,4,0,10,2,0,11,8,7,6,3] [] [] t188166 = true := by
  dsimp only [t188166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202220_ok,t202221_ok,t202222_ok]
  decide +kernel
def t188165 : CertTree := (.branch false t202217 [(2,t202218),(5,t202219)])
theorem t188165_ok : checkTreeNode 12 85 14 [1,4,0,10,2,0,8,11,7,6,3] [] [] t188165 = true := by
  dsimp only [t188165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202217_ok,t202218_ok,t202219_ok]
  decide +kernel
def t188164 : CertTree := (.branch false t202214 [(2,t202215),(3,t202216)])
theorem t188164_ok : checkTreeNode 12 85 14 [1,4,0,0,2,8,12,11,7,6,3] [] [] t188164 = true := by
  dsimp only [t188164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202214_ok,t202215_ok,t202216_ok]
  decide +kernel
def t188163 : CertTree := (.branch false t202211 [(2,t202212),(5,t202213)])
theorem t188163_ok : checkTreeNode 12 85 14 [1,4,0,8,2,0,12,11,7,6,3] [] [] t188163 = true := by
  dsimp only [t188163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202211_ok,t202212_ok,t202213_ok]
  decide +kernel
def t188162 : CertTree := (.branch false t202208 [(2,t202209),(5,t202210)])
theorem t188162_ok : checkTreeNode 12 85 14 [1,4,0,8,2,0,11,12,7,6,3] [] [] t188162 = true := by
  dsimp only [t188162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202208_ok,t202209_ok,t202210_ok]
  decide +kernel
def t162776 : CertTree := (.branch false t189270 [(2,t189271),(7,t189272)])
theorem t162776_ok : checkTreeNode 12 85 13 [1,4,0,7,11,10,2,0,8,6,3] [] [] t162776 = true := by
  dsimp only [t162776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189270_ok,t189271_ok,t189272_ok]
  decide +kernel
def t162775 : CertTree := (.branch false t189267 [(4,t189268),(7,t189269)])
theorem t162775_ok : checkTreeNode 12 85 13 [1,4,11,7,0,10,2,0,8,6,3] [] [] t162775 = true := by
  dsimp only [t162775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189267_ok,t189268_ok,t189269_ok]
  decide +kernel
def t162774 : CertTree := (.conflictDup 5 8 8 11)
theorem t162774_ok : checkTreeNode 12 85 13 [1,4,0,7,0,11,2,8,12,6,3] [] [] t162774 = true := by
  decide +kernel
def t162773 : CertTree := (.advance 5 7 t189266)
theorem t162773_ok : checkTreeNode 12 85 13 [1,4,0,7,12,11,2,8,0,6,3] [] [] t162773 = true := by
  dsimp only [t162773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189266_ok]
  decide +kernel
def t162772 : CertTree := (.advance 5 7 t189265)
theorem t162772_ok : checkTreeNode 12 85 13 [1,4,12,7,0,11,2,8,0,6,3] [] [] t162772 = true := by
  dsimp only [t162772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189265_ok]
  decide +kernel
def t162771 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t162771_ok : checkTreeNode 12 85 13 [1,4,0,7,0,11,2,8,0,6,3] [12] [] t162771 = true := by
  decide +kernel
def t162770 : CertTree := (.conflictDup 3 5 8 10)
theorem t162770_ok : checkTreeNode 12 85 13 [1,4,0,7,11,0,2,8,12,6,3] [] [] t162770 = true := by
  decide +kernel
def t162769 : CertTree := (.branch false t189262 [(2,t189263),(8,t189264)])
theorem t162769_ok : checkTreeNode 12 85 13 [1,4,0,7,11,12,2,8,0,6,3] [] [] t162769 = true := by
  dsimp only [t162769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189262_ok,t189263_ok,t189264_ok]
  decide +kernel
def t162768 : CertTree := (.branch false t189259 [(5,t189260),(8,t189261)])
theorem t162768_ok : checkTreeNode 12 85 13 [1,4,12,7,11,0,2,8,0,6,3] [] [] t162768 = true := by
  dsimp only [t162768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189259_ok,t189260_ok,t189261_ok]
  decide +kernel
def t162767 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t162767_ok : checkTreeNode 12 85 13 [1,4,0,7,11,0,2,8,0,6,3] [12] [] t162767 = true := by
  decide +kernel
def t162766 : CertTree := (.conflictDup 2 4 8 10)
theorem t162766_ok : checkTreeNode 12 85 13 [1,4,11,7,0,0,2,8,12,6,3] [] [] t162766 = true := by
  decide +kernel
def t162765 : CertTree := (.conflictDup 1 4 5 8)
theorem t162765_ok : checkTreeNode 12 85 13 [1,4,11,7,0,12,2,8,0,6,3] [] [] t162765 = true := by
  decide +kernel
def t162764 : CertTree := (.branch false t189256 [(5,t189257),(8,t189258)])
theorem t162764_ok : checkTreeNode 12 85 13 [1,4,11,7,12,0,2,8,0,6,3] [] [] t162764 = true := by
  dsimp only [t162764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189256_ok,t189257_ok,t189258_ok]
  decide +kernel
def t162763 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t162763_ok : checkTreeNode 12 85 13 [1,4,11,7,0,0,2,8,0,6,3] [12] [] t162763 = true := by
  decide +kernel
def t162762 : CertTree := (.branch false t189253 [(2,t189254),(4,t189255)])
theorem t162762_ok : checkTreeNode 12 85 13 [1,4,0,7,0,8,2,12,11,6,3] [] [] t162762 = true := by
  dsimp only [t162762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189253_ok,t189254_ok,t189255_ok]
  decide +kernel
def t162761 : CertTree := (.conflictDup 4 6 8 11)
theorem t162761_ok : checkTreeNode 12 85 13 [1,4,0,7,12,8,2,0,11,6,3] [] [] t162761 = true := by
  decide +kernel
def t162760 : CertTree := (.conflictDup 0 3 8 10)
theorem t162760_ok : checkTreeNode 12 85 13 [1,4,12,7,0,8,2,0,11,6,3] [] [] t162760 = true := by
  decide +kernel
def t162759 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162759_ok : checkTreeNode 12 85 13 [1,4,0,7,0,8,2,0,11,6,3] [12] [] t162759 = true := by
  decide +kernel
def t162758 : CertTree := (.conflictDup 5 8 8 11)
theorem t162758_ok : checkTreeNode 12 85 13 [1,4,0,7,0,8,2,11,12,6,3] [] [] t162758 = true := by
  decide +kernel
def t162757 : CertTree := (.advance 6 8 t189252)
theorem t162757_ok : checkTreeNode 12 85 13 [1,4,0,7,12,8,2,11,0,6,3] [] [] t162757 = true := by
  dsimp only [t162757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189252_ok]
  decide +kernel
def t162756 : CertTree := (.advance 6 8 t189251)
theorem t162756_ok : checkTreeNode 12 85 13 [1,4,12,7,0,8,2,11,0,6,3] [] [] t162756 = true := by
  dsimp only [t162756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189251_ok]
  decide +kernel
def t162755 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t162755_ok : checkTreeNode 12 85 13 [1,4,0,7,0,8,2,11,0,6,3] [12] [] t162755 = true := by
  decide +kernel
def t162754 : CertTree := (.conflictDup 4 7 8 11)
theorem t162754_ok : checkTreeNode 12 85 13 [1,4,0,7,11,8,2,0,12,6,3] [] [] t162754 = true := by
  decide +kernel
def t162753 : CertTree := (.branch false t189248 [(2,t189249),(8,t189250)])
theorem t162753_ok : checkTreeNode 12 85 13 [1,4,0,7,11,8,2,12,0,6,3] [] [] t162753 = true := by
  dsimp only [t162753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189248_ok,t189249_ok,t189250_ok]
  decide +kernel
def t162752 : CertTree := (.conflictDup 2 4 4 6)
theorem t162752_ok : checkTreeNode 12 85 13 [1,4,12,7,11,8,2,0,0,6,3] [] [] t162752 = true := by
  decide +kernel
def t162751 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t162751_ok : checkTreeNode 12 85 13 [1,4,0,7,11,8,2,0,0,6,3] [12] [] t162751 = true := by
  decide +kernel
def t162750 : CertTree := (.conflictDup 2 4 8 10)
theorem t162750_ok : checkTreeNode 12 85 13 [1,4,11,7,0,8,2,0,12,6,3] [] [] t162750 = true := by
  decide +kernel
def t162749 : CertTree := (.conflictDup 1 4 5 8)
theorem t162749_ok : checkTreeNode 12 85 13 [1,4,11,7,0,8,2,12,0,6,3] [] [] t162749 = true := by
  decide +kernel
def t162748 : CertTree := (.conflictDup 1 4 4 7)
theorem t162748_ok : checkTreeNode 12 85 13 [1,4,11,7,12,8,2,0,0,6,3] [] [] t162748 = true := by
  decide +kernel
def t162747 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t162747_ok : checkTreeNode 12 85 13 [1,4,11,7,0,8,2,0,0,6,3] [12] [] t162747 = true := by
  decide +kernel
def t162746 : CertTree := (.conflictDup 3 6 7 10)
theorem t162746_ok : checkTreeNode 12 85 13 [1,4,0,7,8,12,2,11,10,6,3] [] [] t162746 = true := by
  decide +kernel
def t162745 : CertTree := (.conflictDup 2 4 8 11)
theorem t162745_ok : checkTreeNode 12 85 13 [1,4,12,7,8,0,2,11,10,6,3] [] [] t162745 = true := by
  decide +kernel
def t162744 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t162744_ok : checkTreeNode 12 85 13 [1,4,0,7,8,0,2,11,10,6,3] [12] [] t162744 = true := by
  decide +kernel
def t162743 : CertTree := (.branch false t189245 [(2,t189246),(5,t189247)])
theorem t162743_ok : checkTreeNode 12 85 13 [1,4,0,7,8,0,2,10,11,6,3] [] [] t162743 = true := by
  dsimp only [t162743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189245_ok,t189246_ok,t189247_ok]
  decide +kernel
def t162742 : CertTree := (.advance 5 7 t189244)
theorem t162742_ok : checkTreeNode 12 85 13 [1,4,0,7,8,11,2,10,0,6,3] [] [] t162742 = true := by
  dsimp only [t162742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189244_ok]
  decide +kernel
def t162741 : CertTree := (.advance 6 8 t189243)
theorem t162741_ok : checkTreeNode 12 85 13 [1,4,0,7,8,10,2,11,0,6,3] [] [] t162741 = true := by
  dsimp only [t162741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189243_ok]
  decide +kernel
def t162740 : CertTree := (.branch false t189239 [(3,t189240),(5,t189241),(7,t189242)])
theorem t162740_ok : checkTreeNode 12 85 13 [1,4,7,0,8,0,2,0,10,6,3] [] [] t162740 = true := by
  dsimp only [t162740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189239_ok,t189240_ok,t189241_ok,t189242_ok]
  decide +kernel
def t160999 : CertTree := (.advance 8 10 t188166)
theorem t160999_ok : checkTreeNode 12 85 13 [1,4,0,10,2,0,11,8,7,6,3] [] [] t160999 = true := by
  dsimp only [t160999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188166_ok]
  decide +kernel
def t160998 : CertTree := (.advance 8 10 t188165)
theorem t160998_ok : checkTreeNode 12 85 13 [1,4,0,10,2,0,8,11,7,6,3] [] [] t160998 = true := by
  dsimp only [t160998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188165_ok]
  decide +kernel
def t160997 : CertTree := (.advance 8 10 t188164)
theorem t160997_ok : checkTreeNode 12 85 13 [1,4,0,0,2,8,12,11,7,6,3] [] [] t160997 = true := by
  dsimp only [t160997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188164_ok]
  decide +kernel
def t160996 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t160996_ok : checkTreeNode 12 85 13 [1,4,0,12,2,8,0,11,7,6,3] [] [] t160996 = true := by
  decide +kernel
def t160995 : CertTree := (.conflictDup 1 3 8 11)
theorem t160995_ok : checkTreeNode 12 85 13 [1,4,12,0,2,8,0,11,7,6,3] [] [] t160995 = true := by
  decide +kernel
def t160994 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t160994_ok : checkTreeNode 12 85 13 [1,4,0,0,2,8,0,11,7,6,3] [12] [] t160994 = true := by
  decide +kernel
def t160993 : CertTree := (.conflictDup 5 7 7 9)
theorem t160993_ok : checkTreeNode 12 85 13 [1,4,0,0,2,8,11,12,7,6,3] [] [] t160993 = true := by
  decide +kernel
def t160992 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t160992_ok : checkTreeNode 12 85 13 [1,4,0,12,2,8,11,0,7,6,3] [] [] t160992 = true := by
  decide +kernel
def t160991 : CertTree := (.conflictDup 1 3 8 11)
theorem t160991_ok : checkTreeNode 12 85 13 [1,4,12,0,2,8,11,0,7,6,3] [] [] t160991 = true := by
  decide +kernel
def t160990 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t160990_ok : checkTreeNode 12 85 13 [1,4,0,0,2,8,11,0,7,6,3] [12] [] t160990 = true := by
  decide +kernel
def t160989 : CertTree := (.advance 8 10 t188163)
theorem t160989_ok : checkTreeNode 12 85 13 [1,4,0,8,2,0,12,11,7,6,3] [] [] t160989 = true := by
  dsimp only [t160989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188163_ok]
  decide +kernel
def t160988 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t160988_ok : checkTreeNode 12 85 13 [1,4,0,8,2,12,0,11,7,6,3] [] [] t160988 = true := by
  decide +kernel
def t160987 : CertTree := (.conflictDup 1 3 8 11)
theorem t160987_ok : checkTreeNode 12 85 13 [1,4,12,8,2,0,0,11,7,6,3] [] [] t160987 = true := by
  decide +kernel
def t160986 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t160986_ok : checkTreeNode 12 85 13 [1,4,0,8,2,0,0,11,7,6,3] [12] [] t160986 = true := by
  decide +kernel
def t160985 : CertTree := (.advance 8 10 t188162)
theorem t160985_ok : checkTreeNode 12 85 13 [1,4,0,8,2,0,11,12,7,6,3] [] [] t160985 = true := by
  dsimp only [t160985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188162_ok]
  decide +kernel
def t160984 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t160984_ok : checkTreeNode 12 85 13 [1,4,0,8,2,12,11,0,7,6,3] [] [] t160984 = true := by
  decide +kernel
def t160983 : CertTree := (.conflictDup 1 3 8 11)
theorem t160983_ok : checkTreeNode 12 85 13 [1,4,12,8,2,0,11,0,7,6,3] [] [] t160983 = true := by
  decide +kernel
def t160982 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t160982_ok : checkTreeNode 12 85 13 [1,4,0,8,2,0,11,0,7,6,3] [12] [] t160982 = true := by
  decide +kernel
def t124815 : CertTree := (.dual 10000 [(741,p 0x22394824418820c2),(740,p 0x1e314824418820c2),(371,p 0x394a1c318818c2)] [])
theorem t124815_ok : checkTreeNode 12 85 12 [1,4,0,7,0,10,2,11,8,6,3] [] [] t124815 = true := by
  decide +kernel
def t124814 : CertTree := (.advance 5 7 t162776)
theorem t124814_ok : checkTreeNode 12 85 12 [1,4,0,7,11,10,2,0,8,6,3] [] [] t124814 = true := by
  dsimp only [t124814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162776_ok]
  decide +kernel
def t124813 : CertTree := (.advance 5 7 t162775)
theorem t124813_ok : checkTreeNode 12 85 12 [1,4,11,7,0,10,2,0,8,6,3] [] [] t124813 = true := by
  dsimp only [t124813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162775_ok]
  decide +kernel
def t124812 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124812_ok : checkTreeNode 12 85 12 [1,4,0,7,0,10,2,0,8,6,3] [11] [] t124812 = true := by
  decide +kernel
def t124811 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t124811_ok : checkTreeNode 12 85 12 [1,4,0,7,0,0,2,8,11,6,3] [] [] t124811 = true := by
  decide +kernel
def t124810 : CertTree := (.branch false t162771 [(2,t162772),(4,t162773),(8,t162774)])
theorem t124810_ok : checkTreeNode 12 85 12 [1,4,0,7,0,11,2,8,0,6,3] [] [] t124810 = true := by
  dsimp only [t124810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162771_ok,t162772_ok,t162773_ok,t162774_ok]
  decide +kernel
def t124809 : CertTree := (.branch false t162767 [(2,t162768),(5,t162769),(8,t162770)])
theorem t124809_ok : checkTreeNode 12 85 12 [1,4,0,7,11,0,2,8,0,6,3] [] [] t124809 = true := by
  dsimp only [t124809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162767_ok,t162768_ok,t162769_ok,t162770_ok]
  decide +kernel
def t124808 : CertTree := (.branch false t162763 [(4,t162764),(5,t162765),(8,t162766)])
theorem t124808_ok : checkTreeNode 12 85 12 [1,4,11,7,0,0,2,8,0,6,3] [] [] t124808 = true := by
  dsimp only [t124808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162763_ok,t162764_ok,t162765_ok,t162766_ok]
  decide +kernel
def t124807 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t124807_ok : checkTreeNode 12 85 12 [1,4,0,7,0,0,2,8,0,6,3] [11] [] t124807 = true := by
  decide +kernel
def t124806 : CertTree := (.branch false t162759 [(2,t162760),(4,t162761),(7,t162762)])
theorem t124806_ok : checkTreeNode 12 85 12 [1,4,0,7,0,8,2,0,11,6,3] [] [] t124806 = true := by
  dsimp only [t124806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162759_ok,t162760_ok,t162761_ok,t162762_ok]
  decide +kernel
def t124805 : CertTree := (.branch false t162755 [(2,t162756),(4,t162757),(8,t162758)])
theorem t124805_ok : checkTreeNode 12 85 12 [1,4,0,7,0,8,2,11,0,6,3] [] [] t124805 = true := by
  dsimp only [t124805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162755_ok,t162756_ok,t162757_ok,t162758_ok]
  decide +kernel
def t124804 : CertTree := (.branch false t162751 [(2,t162752),(7,t162753),(8,t162754)])
theorem t124804_ok : checkTreeNode 12 85 12 [1,4,0,7,11,8,2,0,0,6,3] [] [] t124804 = true := by
  dsimp only [t124804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162751_ok,t162752_ok,t162753_ok,t162754_ok]
  decide +kernel
def t124803 : CertTree := (.branch false t162747 [(4,t162748),(7,t162749),(8,t162750)])
theorem t124803_ok : checkTreeNode 12 85 12 [1,4,11,7,0,8,2,0,0,6,3] [] [] t124803 = true := by
  dsimp only [t124803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162747_ok,t162748_ok,t162749_ok,t162750_ok]
  decide +kernel
def t124802 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124802_ok : checkTreeNode 12 85 12 [1,4,0,7,0,8,2,0,0,6,3] [11] [] t124802 = true := by
  decide +kernel
def t124801 : CertTree := (.branch false t162744 [(2,t162745),(5,t162746)])
theorem t124801_ok : checkTreeNode 12 85 12 [1,4,0,7,8,0,2,11,10,6,3] [] [] t124801 = true := by
  dsimp only [t124801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162744_ok,t162745_ok,t162746_ok]
  decide +kernel
def t124800 : CertTree := (.conflictDup 4 6 8 11)
theorem t124800_ok : checkTreeNode 12 85 12 [1,4,0,7,8,11,2,0,10,6,3] [] [] t124800 = true := by
  decide +kernel
def t124799 : CertTree := (.conflictDup 0 3 8 10)
theorem t124799_ok : checkTreeNode 12 85 12 [1,4,11,7,8,0,2,0,10,6,3] [] [] t124799 = true := by
  decide +kernel
def t124798 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t124798_ok : checkTreeNode 12 85 12 [1,4,0,7,8,0,2,0,10,6,3] [11] [] t124798 = true := by
  decide +kernel
def t124797 : CertTree := (.advance 6 8 t162743)
theorem t124797_ok : checkTreeNode 12 85 12 [1,4,0,7,8,0,2,10,11,6,3] [] [] t124797 = true := by
  dsimp only [t124797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162743_ok]
  decide +kernel
def t124796 : CertTree := (.advance 6 8 t162742)
theorem t124796_ok : checkTreeNode 12 85 12 [1,4,0,7,8,11,2,10,0,6,3] [] [] t124796 = true := by
  dsimp only [t124796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162742_ok]
  decide +kernel
def t124795 : CertTree := (.conflictDup 1 3 3 5)
theorem t124795_ok : checkTreeNode 12 85 12 [1,4,11,7,8,0,2,10,0,6,3] [] [] t124795 = true := by
  decide +kernel
def t124794 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t124794_ok : checkTreeNode 12 85 12 [1,4,0,7,8,0,2,10,0,6,3] [11] [] t124794 = true := by
  decide +kernel
def t124793 : CertTree := (.conflictDup 4 7 8 11)
theorem t124793_ok : checkTreeNode 12 85 12 [1,4,0,7,8,10,2,0,11,6,3] [] [] t124793 = true := by
  decide +kernel
def t124792 : CertTree := (.advance 5 7 t162741)
theorem t124792_ok : checkTreeNode 12 85 12 [1,4,0,7,8,10,2,11,0,6,3] [] [] t124792 = true := by
  dsimp only [t124792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162741_ok]
  decide +kernel
def t124791 : CertTree := (.conflictDup 2 4 4 6)
theorem t124791_ok : checkTreeNode 12 85 12 [1,4,11,7,8,10,2,0,0,6,3] [] [] t124791 = true := by
  decide +kernel
def t124790 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t124790_ok : checkTreeNode 12 85 12 [1,4,0,7,8,10,2,0,0,6,3] [11] [] t124790 = true := by
  decide +kernel
def t124789 : CertTree := (.advance 0 3 t162740)
theorem t124789_ok : checkTreeNode 12 85 12 [1,4,7,0,8,0,2,0,10,6,3] [] [] t124789 = true := by
  dsimp only [t124789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162740_ok]
  decide +kernel
def t122738 : CertTree := (.conflictDup 4 6 8 10)
theorem t122738_ok : checkTreeNode 12 85 12 [1,4,0,0,2,11,10,8,7,6,3] [] [] t122738 = true := by
  decide +kernel
def t122737 : CertTree := (.conflictDup 3 5 8 10)
theorem t122737_ok : checkTreeNode 12 85 12 [1,4,0,11,2,0,10,8,7,6,3] [] [] t122737 = true := by
  decide +kernel
def t122736 : CertTree := (.conflictDup 0 3 8 11)
theorem t122736_ok : checkTreeNode 12 85 12 [1,4,11,0,2,0,10,8,7,6,3] [] [] t122736 = true := by
  decide +kernel
def t122735 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t122735_ok : checkTreeNode 12 85 12 [1,4,0,0,2,0,10,8,7,6,3] [11] [] t122735 = true := by
  decide +kernel
def t122734 : CertTree := (.advance 3 5 t160999)
theorem t122734_ok : checkTreeNode 12 85 12 [1,4,0,10,2,0,11,8,7,6,3] [] [] t122734 = true := by
  dsimp only [t122734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160999_ok]
  decide +kernel
def t122733 : CertTree := (.conflictDup 4 6 8 10)
theorem t122733_ok : checkTreeNode 12 85 12 [1,4,0,10,2,11,0,8,7,6,3] [] [] t122733 = true := by
  decide +kernel
def t122732 : CertTree := (.conflictDup 0 3 8 11)
theorem t122732_ok : checkTreeNode 12 85 12 [1,4,11,10,2,0,0,8,7,6,3] [] [] t122732 = true := by
  decide +kernel
def t122731 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t122731_ok : checkTreeNode 12 85 12 [1,4,0,10,2,0,0,8,7,6,3] [11] [] t122731 = true := by
  decide +kernel
def t122730 : CertTree := (.conflictDup 4 6 8 10)
theorem t122730_ok : checkTreeNode 12 85 12 [1,4,0,0,2,11,8,10,7,6,3] [] [] t122730 = true := by
  decide +kernel
def t122729 : CertTree := (.conflictDup 3 5 8 10)
theorem t122729_ok : checkTreeNode 12 85 12 [1,4,0,11,2,0,8,10,7,6,3] [] [] t122729 = true := by
  decide +kernel
def t122728 : CertTree := (.conflictDup 0 3 8 11)
theorem t122728_ok : checkTreeNode 12 85 12 [1,4,11,0,2,0,8,10,7,6,3] [] [] t122728 = true := by
  decide +kernel
def t122727 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t122727_ok : checkTreeNode 12 85 12 [1,4,0,0,2,0,8,10,7,6,3] [11] [] t122727 = true := by
  decide +kernel
def t122726 : CertTree := (.conflictDup 5 7 7 9)
theorem t122726_ok : checkTreeNode 12 85 12 [1,4,0,0,2,10,8,11,7,6,3] [] [] t122726 = true := by
  decide +kernel
def t122725 : CertTree := (.conflictDup 3 5 8 10)
theorem t122725_ok : checkTreeNode 12 85 12 [1,4,0,11,2,10,8,0,7,6,3] [] [] t122725 = true := by
  decide +kernel
def t122724 : CertTree := (.conflictDup 0 3 8 11)
theorem t122724_ok : checkTreeNode 12 85 12 [1,4,11,0,2,10,8,0,7,6,3] [] [] t122724 = true := by
  decide +kernel
def t122723 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t122723_ok : checkTreeNode 12 85 12 [1,4,0,0,2,10,8,0,7,6,3] [11] [] t122723 = true := by
  decide +kernel
def t122722 : CertTree := (.advance 3 5 t160998)
theorem t122722_ok : checkTreeNode 12 85 12 [1,4,0,10,2,0,8,11,7,6,3] [] [] t122722 = true := by
  dsimp only [t122722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160998_ok]
  decide +kernel
def t122721 : CertTree := (.conflictDup 4 6 8 10)
theorem t122721_ok : checkTreeNode 12 85 12 [1,4,0,10,2,11,8,0,7,6,3] [] [] t122721 = true := by
  decide +kernel
def t122720 : CertTree := (.conflictDup 0 3 8 11)
theorem t122720_ok : checkTreeNode 12 85 12 [1,4,11,10,2,0,8,0,7,6,3] [] [] t122720 = true := by
  decide +kernel
def t122719 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t122719_ok : checkTreeNode 12 85 12 [1,4,0,10,2,0,8,0,7,6,3] [11] [] t122719 = true := by
  decide +kernel
def t122718 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t122718_ok : checkTreeNode 12 85 12 [1,4,10,0,2,0,8,11,7,6,3] [] [] t122718 = true := by
  decide +kernel
def t122717 : CertTree := (.conflictDup 4 6 8 10)
theorem t122717_ok : checkTreeNode 12 85 12 [1,4,10,0,2,11,8,0,7,6,3] [] [] t122717 = true := by
  decide +kernel
def t122716 : CertTree := (.conflictDup 3 5 8 10)
theorem t122716_ok : checkTreeNode 12 85 12 [1,4,10,11,2,0,8,0,7,6,3] [] [] t122716 = true := by
  decide +kernel
def t122715 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t122715_ok : checkTreeNode 12 85 12 [1,4,10,0,2,0,8,0,7,6,3] [11] [] t122715 = true := by
  decide +kernel
def t122714 : CertTree := (.branch false t160994 [(2,t160995),(3,t160996),(6,t160997)])
theorem t122714_ok : checkTreeNode 12 85 12 [1,4,0,0,2,8,0,11,7,6,3] [] [] t122714 = true := by
  dsimp only [t122714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160994_ok,t160995_ok,t160996_ok,t160997_ok]
  decide +kernel
def t122713 : CertTree := (.branch false t160990 [(2,t160991),(3,t160992),(7,t160993)])
theorem t122713_ok : checkTreeNode 12 85 12 [1,4,0,0,2,8,11,0,7,6,3] [] [] t122713 = true := by
  dsimp only [t122713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160990_ok,t160991_ok,t160992_ok,t160993_ok]
  decide +kernel
def t122712 : CertTree := (.conflictDup 3 5 8 10)
theorem t122712_ok : checkTreeNode 12 85 12 [1,4,0,11,2,8,0,0,7,6,3] [] [] t122712 = true := by
  decide +kernel
def t122711 : CertTree := (.conflictDup 0 3 8 11)
theorem t122711_ok : checkTreeNode 12 85 12 [1,4,11,0,2,8,0,0,7,6,3] [] [] t122711 = true := by
  decide +kernel
def t122710 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t122710_ok : checkTreeNode 12 85 12 [1,4,0,0,2,8,0,0,7,6,3] [11] [] t122710 = true := by
  decide +kernel
def t122709 : CertTree := (.branch false t160986 [(2,t160987),(5,t160988),(6,t160989)])
theorem t122709_ok : checkTreeNode 12 85 12 [1,4,0,8,2,0,0,11,7,6,3] [] [] t122709 = true := by
  dsimp only [t122709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160986_ok,t160987_ok,t160988_ok,t160989_ok]
  decide +kernel
def t122708 : CertTree := (.branch false t160982 [(2,t160983),(5,t160984),(7,t160985)])
theorem t122708_ok : checkTreeNode 12 85 12 [1,4,0,8,2,0,11,0,7,6,3] [] [] t122708 = true := by
  dsimp only [t122708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160982_ok,t160983_ok,t160984_ok,t160985_ok]
  decide +kernel
def t122707 : CertTree := (.conflictDup 4 6 8 10)
theorem t122707_ok : checkTreeNode 12 85 12 [1,4,0,8,2,11,0,0,7,6,3] [] [] t122707 = true := by
  decide +kernel
def t122706 : CertTree := (.conflictDup 0 3 8 11)
theorem t122706_ok : checkTreeNode 12 85 12 [1,4,11,8,2,0,0,0,7,6,3] [] [] t122706 = true := by
  decide +kernel
def t122705 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t122705_ok : checkTreeNode 12 85 12 [1,4,0,8,2,0,0,0,7,6,3] [11] [] t122705 = true := by
  decide +kernel
def t87893 : CertTree := (.dual 10003 [(476,p 0x9a239482c418820c2),(953,p 0x89e31482c418820c2)] [])
theorem t87893_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,2,10,8,6,3] [] [] t87893 = true := by
  decide +kernel
def t87892 : CertTree := (.branch false t124812 [(2,t124813),(4,t124814),(7,t124815)])
theorem t87892_ok : checkTreeNode 12 85 11 [1,4,0,7,0,10,2,0,8,6,3] [] [] t87892 = true := by
  dsimp only [t87892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124812_ok,t124813_ok,t124814_ok,t124815_ok]
  decide +kernel
def t87891 : CertTree := (.conflictDup 3 5 8 11)
theorem t87891_ok : checkTreeNode 12 85 11 [1,4,0,7,10,0,2,0,8,6,3] [] [] t87891 = true := by
  decide +kernel
def t87890 : CertTree := (.conflictDup 2 4 8 11)
theorem t87890_ok : checkTreeNode 12 85 11 [1,4,10,7,0,0,2,0,8,6,3] [] [] t87890 = true := by
  decide +kernel
def t87889 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t87889_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,2,0,8,6,3] [10] [] t87889 = true := by
  decide +kernel
def t87888 : CertTree := (.branch false t124807 [(2,t124808),(4,t124809),(5,t124810),(8,t124811)])
theorem t87888_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,2,8,0,6,3] [] [] t87888 = true := by
  dsimp only [t87888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124807_ok,t124808_ok,t124809_ok,t124810_ok,t124811_ok]
  decide +kernel
def t87887 : CertTree := (.branch false t124802 [(2,t124803),(4,t124804),(7,t124805),(8,t124806)])
theorem t87887_ok : checkTreeNode 12 85 11 [1,4,0,7,0,8,2,0,0,6,3] [] [] t87887 = true := by
  dsimp only [t87887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124802_ok,t124803_ok,t124804_ok,t124805_ok,t124806_ok]
  decide +kernel
def t87886 : CertTree := (.branch false t124798 [(2,t124799),(5,t124800),(7,t124801)])
theorem t87886_ok : checkTreeNode 12 85 11 [1,4,0,7,8,0,2,0,10,6,3] [] [] t87886 = true := by
  dsimp only [t87886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124798_ok,t124799_ok,t124800_ok,t124801_ok]
  decide +kernel
def t87885 : CertTree := (.branch false t124794 [(2,t124795),(5,t124796),(8,t124797)])
theorem t87885_ok : checkTreeNode 12 85 11 [1,4,0,7,8,0,2,10,0,6,3] [] [] t87885 = true := by
  dsimp only [t87885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124794_ok,t124795_ok,t124796_ok,t124797_ok]
  decide +kernel
def t87884 : CertTree := (.branch false t124790 [(2,t124791),(7,t124792),(8,t124793)])
theorem t87884_ok : checkTreeNode 12 85 11 [1,4,0,7,8,10,2,0,0,6,3] [] [] t87884 = true := by
  dsimp only [t87884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124790_ok,t124791_ok,t124792_ok,t124793_ok]
  decide +kernel
def t87883 : CertTree := (.conflictDup 0 3 3 5)
theorem t87883_ok : checkTreeNode 12 85 11 [1,4,10,7,8,0,2,0,0,6,3] [] [] t87883 = true := by
  decide +kernel
def t87882 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87882_ok : checkTreeNode 12 85 11 [1,4,0,7,8,0,2,0,0,6,3] [10] [] t87882 = true := by
  decide +kernel
def t87881 : CertTree := (.advance 1 3 t124789)
theorem t87881_ok : checkTreeNode 12 85 11 [1,4,7,0,8,0,2,0,10,6,3] [] [] t87881 = true := by
  dsimp only [t87881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124789_ok]
  decide +kernel
def t87880 : CertTree := (.conflictDup 0 3 6 8)
theorem t87880_ok : checkTreeNode 12 85 11 [1,4,7,0,8,0,2,10,0,6,3] [] [] t87880 = true := by
  decide +kernel
def t87879 : CertTree := (.conflictDup 0 3 5 7)
theorem t87879_ok : checkTreeNode 12 85 11 [1,4,7,0,8,10,2,0,0,6,3] [] [] t87879 = true := by
  decide +kernel
def t87878 : CertTree := (.dual 2 [(1,p 0x1544841c398c)] [])
theorem t87878_ok : checkTreeNode 12 85 11 [1,4,7,10,8,0,2,0,0,6,3] [] [] t87878 = true := by
  decide +kernel
def t87877 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t87877_ok : checkTreeNode 12 85 11 [1,4,7,0,8,0,2,0,0,6,3] [10] [] t87877 = true := by
  decide +kernel
def t85700 : CertTree := (.branch false t122735 [(2,t122736),(3,t122737),(5,t122738)])
theorem t85700_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,10,8,7,6,3] [] [] t85700 = true := by
  dsimp only [t85700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122735_ok,t122736_ok,t122737_ok,t122738_ok]
  decide +kernel
def t85699 : CertTree := (.dual 4 [(1,p 0x88e730b1c318818c2),(1,p 0x1ce71618c6)] [])
theorem t85699_ok : checkTreeNode 12 85 11 [1,4,0,0,2,10,0,8,7,6,3] [] [] t85699 = true := by
  decide +kernel
def t85698 : CertTree := (.branch false t122731 [(2,t122732),(5,t122733),(6,t122734)])
theorem t85698_ok : checkTreeNode 12 85 11 [1,4,0,10,2,0,0,8,7,6,3] [] [] t85698 = true := by
  dsimp only [t85698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122731_ok,t122732_ok,t122733_ok,t122734_ok]
  decide +kernel
def t85697 : CertTree := (.conflictDup 0 3 7 9)
theorem t85697_ok : checkTreeNode 12 85 11 [1,4,10,0,2,0,0,8,7,6,3] [] [] t85697 = true := by
  decide +kernel
def t85696 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t85696_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,0,8,7,6,3] [10] [] t85696 = true := by
  decide +kernel
def t85695 : CertTree := (.branch false t122727 [(2,t122728),(3,t122729),(5,t122730)])
theorem t85695_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,8,10,7,6,3] [] [] t85695 = true := by
  dsimp only [t85695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122727_ok,t122728_ok,t122729_ok,t122730_ok]
  decide +kernel
def t85694 : CertTree := (.branch false t122723 [(2,t122724),(3,t122725),(7,t122726)])
theorem t85694_ok : checkTreeNode 12 85 11 [1,4,0,0,2,10,8,0,7,6,3] [] [] t85694 = true := by
  dsimp only [t85694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122723_ok,t122724_ok,t122725_ok,t122726_ok]
  decide +kernel
def t85693 : CertTree := (.branch false t122719 [(2,t122720),(5,t122721),(7,t122722)])
theorem t85693_ok : checkTreeNode 12 85 11 [1,4,0,10,2,0,8,0,7,6,3] [] [] t85693 = true := by
  dsimp only [t85693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122719_ok,t122720_ok,t122721_ok,t122722_ok]
  decide +kernel
def t85692 : CertTree := (.branch false t122715 [(3,t122716),(5,t122717),(7,t122718)])
theorem t85692_ok : checkTreeNode 12 85 11 [1,4,10,0,2,0,8,0,7,6,3] [] [] t85692 = true := by
  dsimp only [t85692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122715_ok,t122716_ok,t122717_ok,t122718_ok]
  decide +kernel
def t85691 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t85691_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,8,0,7,6,3] [10] [] t85691 = true := by
  decide +kernel
def t85690 : CertTree := (.branch false t122710 [(2,t122711),(3,t122712),(6,t122713),(7,t122714)])
theorem t85690_ok : checkTreeNode 12 85 11 [1,4,0,0,2,8,0,0,7,6,3] [] [] t85690 = true := by
  dsimp only [t85690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122710_ok,t122711_ok,t122712_ok,t122713_ok,t122714_ok]
  decide +kernel
def t85689 : CertTree := (.branch false t122705 [(2,t122706),(5,t122707),(6,t122708),(7,t122709)])
theorem t85689_ok : checkTreeNode 12 85 11 [1,4,0,8,2,0,0,0,7,6,3] [] [] t85689 = true := by
  dsimp only [t85689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122705_ok,t122706_ok,t122707_ok,t122708_ok,t122709_ok]
  decide +kernel
def t51946 : CertTree := (.branch false t87889 [(2,t87890),(4,t87891),(5,t87892),(7,t87893)])
theorem t51946_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,2,0,8,6,3] [] [] t51946 = true := by
  dsimp only [t51946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87889_ok,t87890_ok,t87891_ok,t87892_ok,t87893_ok]
  decide +kernel
def t51945 : CertTree := (.advance 6 8 t87888)
theorem t51945_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,2,8,0,6,3] [] [] t51945 = true := by
  dsimp only [t51945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87888_ok]
  decide +kernel
def t51944 : CertTree := (.advance 5 7 t87887)
theorem t51944_ok : checkTreeNode 12 85 10 [1,4,0,7,0,8,2,0,0,6,3] [] [] t51944 = true := by
  dsimp only [t51944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87887_ok]
  decide +kernel
def t51943 : CertTree := (.branch false t87882 [(2,t87883),(5,t87884),(7,t87885),(8,t87886)])
theorem t51943_ok : checkTreeNode 12 85 10 [1,4,0,7,8,0,2,0,0,6,3] [] [] t51943 = true := by
  dsimp only [t51943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87882_ok,t87883_ok,t87884_ok,t87885_ok,t87886_ok]
  decide +kernel
def t51942 : CertTree := (.branch false t87877 [(3,t87878),(5,t87879),(7,t87880),(8,t87881)])
theorem t51942_ok : checkTreeNode 12 85 10 [1,4,7,0,8,0,2,0,0,6,3] [] [] t51942 = true := by
  dsimp only [t51942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87877_ok,t87878_ok,t87879_ok,t87880_ok,t87881_ok]
  decide +kernel
def t49757 : CertTree := (.branch false t85696 [(2,t85697),(3,t85698),(5,t85699),(6,t85700)])
theorem t49757_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,0,8,7,6,3] [] [] t49757 = true := by
  dsimp only [t49757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85696_ok,t85697_ok,t85698_ok,t85699_ok,t85700_ok]
  decide +kernel
def t49756 : CertTree := (.branch false t85691 [(2,t85692),(3,t85693),(5,t85694),(7,t85695)])
theorem t49756_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,8,0,7,6,3] [] [] t49756 = true := by
  dsimp only [t49756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85691_ok,t85692_ok,t85693_ok,t85694_ok,t85695_ok]
  decide +kernel
def t49755 : CertTree := (.advance 4 6 t85690)
theorem t49755_ok : checkTreeNode 12 85 10 [1,4,0,0,2,8,0,0,7,6,3] [] [] t49755 = true := by
  dsimp only [t49755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85690_ok]
  decide +kernel
def t49754 : CertTree := (.advance 3 5 t85689)
theorem t49754_ok : checkTreeNode 12 85 10 [1,4,0,8,2,0,0,0,7,6,3] [] [] t49754 = true := by
  dsimp only [t49754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85689_ok]
  decide +kernel
def t27321 : CertTree := (.advance 9 11 t51946)
theorem t27321_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,2,0,8,6,3] [] [] t27321 = true := by
  dsimp only [t27321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51946_ok]
  decide +kernel
def t27320 : CertTree := (.advance 9 11 t51945)
theorem t27320_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,2,8,0,6,3] [] [] t27320 = true := by
  dsimp only [t27320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51945_ok]
  decide +kernel
def t27319 : CertTree := (.advance 9 11 t51944)
theorem t27319_ok : checkTreeNode 12 85 9 [1,4,0,7,0,8,2,0,0,6,3] [] [] t27319 = true := by
  dsimp only [t27319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51944_ok]
  decide +kernel
def t27318 : CertTree := (.advance 9 11 t51943)
theorem t27318_ok : checkTreeNode 12 85 9 [1,4,0,7,8,0,2,0,0,6,3] [] [] t27318 = true := by
  dsimp only [t27318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51943_ok]
  decide +kernel
def t27317 : CertTree := (.dual 10000 [(3333,p 0x1744841c79a2948),(3334,p 0x4210)] [])
theorem t27317_ok : checkTreeNode 12 85 9 [1,4,8,7,0,0,2,0,0,6,3] [] [] t27317 = true := by
  decide +kernel
def t27316 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t27316_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,2,0,0,6,3] [8] [] t27316 = true := by
  decide +kernel
def t27315 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t27315_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,2,0,8,6,3] [] [] t27315 = true := by
  decide +kernel
def t27314 : CertTree := (.dual 10 [(1,p 0xb96940b49c89e58841842082102),(1,p 0x94a46962108),(4,p 0x6962108),(1,p 0x294a)] [])
theorem t27314_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,2,8,0,6,3] [] [] t27314 = true := by
  decide +kernel
def t27313 : CertTree := (.dual 2 [(1,p 0x1544841c6922106)] [])
theorem t27313_ok : checkTreeNode 12 85 9 [1,4,7,0,0,8,2,0,0,6,3] [] [] t27313 = true := by
  decide +kernel
def t27312 : CertTree := (.advance 9 11 t51942)
theorem t27312_ok : checkTreeNode 12 85 9 [1,4,7,0,8,0,2,0,0,6,3] [] [] t27312 = true := by
  dsimp only [t27312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51942_ok]
  decide +kernel
def t27311 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t27311_ok : checkTreeNode 12 85 9 [1,4,7,8,0,0,2,0,0,6,3] [] [] t27311 = true := by
  decide +kernel
def t27310 : CertTree := (.dual 48 [(2,p 0x175cb41c9a278c41852082902),(1,p 0x175c941c89e68a41842082102),(2,p 0x175c841c89e68841842082102),(3,p 0x1744841c79a2908),(1,p 0x84206962108)] [])
theorem t27310_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,2,0,0,6,3] [8] [] t27310 = true := by
  decide +kernel
def t25745 : CertTree := (.advance 9 11 t49757)
theorem t25745_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,0,8,7,6,3] [] [] t25745 = true := by
  dsimp only [t25745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49757_ok]
  decide +kernel
def t25744 : CertTree := (.advance 9 11 t49756)
theorem t25744_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,8,0,7,6,3] [] [] t25744 = true := by
  dsimp only [t25744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49756_ok]
  decide +kernel
def t25743 : CertTree := (.advance 9 11 t49755)
theorem t25743_ok : checkTreeNode 12 85 9 [1,4,0,0,2,8,0,0,7,6,3] [] [] t25743 = true := by
  dsimp only [t25743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49755_ok]
  decide +kernel
def t25742 : CertTree := (.advance 9 11 t49754)
theorem t25742_ok : checkTreeNode 12 85 9 [1,4,0,8,2,0,0,0,7,6,3] [] [] t25742 = true := by
  dsimp only [t25742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49754_ok]
  decide +kernel
def t25741 : CertTree := (.conflictDup 0 3 8 10)
theorem t25741_ok : checkTreeNode 12 85 9 [1,4,8,0,2,0,0,0,7,6,3] [] [] t25741 = true := by
  decide +kernel
def t25740 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t25740_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,0,0,7,6,3] [8] [] t25740 = true := by
  decide +kernel
def t13667 : CertTree := (.branch false t27316 [(2,t27317),(4,t27318),(5,t27319),(7,t27320),(8,t27321)])
theorem t13667_ok : checkTreeNode 12 85 8 [1,4,0,7,0,0,2,0,0,6,3] [] [] t13667 = true := by
  dsimp only [t13667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27316_ok,t27317_ok,t27318_ok,t27319_ok,t27320_ok,t27321_ok]
  decide +kernel
def t13666 : CertTree := (.branch false t27310 [(3,t27311),(4,t27312),(5,t27313),(7,t27314),(8,t27315)])
theorem t13666_ok : checkTreeNode 12 85 8 [1,4,7,0,0,0,2,0,0,6,3] [] [] t13666 = true := by
  dsimp only [t13666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27310_ok,t27311_ok,t27312_ok,t27313_ok,t27314_ok,t27315_ok]
  decide +kernel
def t13665 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t13665_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,2,0,0,6,3] [7] [] t13665 = true := by
  decide +kernel
def t12629 : CertTree := (.branch false t25740 [(2,t25741),(3,t25742),(5,t25743),(6,t25744),(7,t25745)])
theorem t12629_ok : checkTreeNode 12 85 8 [1,4,0,0,2,0,0,0,7,6,3] [] [] t12629 = true := by
  dsimp only [t12629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25740_ok,t25741_ok,t25742_ok,t25743_ok,t25744_ok,t25745_ok]
  decide +kernel
end Pure12L85
