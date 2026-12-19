import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207603 : CertTree := (.conflictDup 6 8 8 10)
theorem t207603_ok : checkTreeNode 12 85 15 [4,1,0,11,7,6,14,3,9,8,2] [] [] t207603 = true := by
  decide +kernel
def t207602 : CertTree := (.conflictDup 0 3 8 11)
theorem t207602_ok : checkTreeNode 12 85 15 [4,1,14,11,7,6,0,3,9,8,2] [] [] t207602 = true := by
  decide +kernel
def t207601 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207601_ok : checkTreeNode 12 85 15 [4,1,0,11,7,6,0,3,9,8,2] [14] [] t207601 = true := by
  decide +kernel
def t207600 : CertTree := (.conflictDup 5 7 8 11)
theorem t207600_ok : checkTreeNode 12 85 15 [4,1,0,9,7,6,14,3,8,10,2] [] [] t207600 = true := by
  decide +kernel
def t207599 : CertTree := (.conflictDup 2 4 7 11)
theorem t207599_ok : checkTreeNode 12 85 15 [4,1,14,9,7,6,0,3,8,10,2] [] [] t207599 = true := by
  decide +kernel
def t207598 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207598_ok : checkTreeNode 12 85 15 [4,1,0,9,7,6,0,3,8,10,2] [14] [] t207598 = true := by
  decide +kernel
def t200697 : CertTree := (.conflictDup 3 5 8 11)
theorem t200697_ok : checkTreeNode 12 85 14 [4,1,0,12,10,6,8,3,13,7,2] [] [] t200697 = true := by
  decide +kernel
def t200696 : CertTree := (.conflictDup 1 3 5 7)
theorem t200696_ok : checkTreeNode 12 85 14 [4,1,13,12,10,6,8,3,0,7,2] [] [] t200696 = true := by
  decide +kernel
def t200695 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200695_ok : checkTreeNode 12 85 14 [4,1,0,12,10,6,8,3,0,7,2] [13] [] t200695 = true := by
  decide +kernel
def t200694 : CertTree := (.conflictDup 3 5 8 11)
theorem t200694_ok : checkTreeNode 12 85 14 [4,1,0,10,12,6,8,3,13,7,2] [] [] t200694 = true := by
  decide +kernel
def t200693 : CertTree := (.conflictDup 1 3 5 7)
theorem t200693_ok : checkTreeNode 12 85 14 [4,1,13,10,12,6,8,3,0,7,2] [] [] t200693 = true := by
  decide +kernel
def t200692 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200692_ok : checkTreeNode 12 85 14 [4,1,0,10,12,6,8,3,0,7,2] [13] [] t200692 = true := by
  decide +kernel
def t200691 : CertTree := (.conflictDup 2 4 8 11)
theorem t200691_ok : checkTreeNode 12 85 14 [4,1,10,12,8,6,0,3,13,7,2] [] [] t200691 = true := by
  decide +kernel
def t200690 : CertTree := (.conflictDup 2 4 5 8)
theorem t200690_ok : checkTreeNode 12 85 14 [4,1,10,12,8,6,13,3,0,7,2] [] [] t200690 = true := by
  decide +kernel
def t200689 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200689_ok : checkTreeNode 12 85 14 [4,1,10,12,8,6,0,3,0,7,2] [13] [] t200689 = true := by
  decide +kernel
def t200688 : CertTree := (.branch false t207601 [(2,t207602),(6,t207603)])
theorem t200688_ok : checkTreeNode 12 85 14 [4,1,0,11,7,6,0,3,9,8,2] [] [] t200688 = true := by
  dsimp only [t200688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207601_ok,t207602_ok,t207603_ok]
  decide +kernel
def t200687 : CertTree := (.branch false t207598 [(2,t207599),(6,t207600)])
theorem t200687_ok : checkTreeNode 12 85 14 [4,1,0,9,7,6,0,3,8,10,2] [] [] t200687 = true := by
  dsimp only [t200687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207598_ok,t207599_ok,t207600_ok]
  decide +kernel
def t184633 : CertTree := (.conflictDup 4 7 7 11)
theorem t184633_ok : checkTreeNode 12 85 13 [4,1,0,0,10,6,8,3,12,7,2] [] [] t184633 = true := by
  decide +kernel
def t184632 : CertTree := (.branch false t200695 [(2,t200696),(8,t200697)])
theorem t184632_ok : checkTreeNode 12 85 13 [4,1,0,12,10,6,8,3,0,7,2] [] [] t184632 = true := by
  dsimp only [t184632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200695_ok,t200696_ok,t200697_ok]
  decide +kernel
def t184631 : CertTree := (.conflictDup 0 3 5 8)
theorem t184631_ok : checkTreeNode 12 85 13 [4,1,12,0,10,6,8,3,0,7,2] [] [] t184631 = true := by
  decide +kernel
def t184630 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t184630_ok : checkTreeNode 12 85 13 [4,1,0,0,10,6,8,3,0,7,2] [12] [] t184630 = true := by
  decide +kernel
def t184629 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t184629_ok : checkTreeNode 12 85 13 [4,1,0,10,0,6,8,3,12,7,2] [] [] t184629 = true := by
  decide +kernel
def t184628 : CertTree := (.branch false t200692 [(2,t200693),(8,t200694)])
theorem t184628_ok : checkTreeNode 12 85 13 [4,1,0,10,12,6,8,3,0,7,2] [] [] t184628 = true := by
  dsimp only [t184628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200692_ok,t200693_ok,t200694_ok]
  decide +kernel
def t184627 : CertTree := (.conflictDup 0 3 5 8)
theorem t184627_ok : checkTreeNode 12 85 13 [4,1,12,10,0,6,8,3,0,7,2] [] [] t184627 = true := by
  decide +kernel
def t184626 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t184626_ok : checkTreeNode 12 85 13 [4,1,0,10,0,6,8,3,0,7,2] [12] [] t184626 = true := by
  decide +kernel
def t184625 : CertTree := (.conflictDup 0 3 7 9)
theorem t184625_ok : checkTreeNode 12 85 13 [4,1,10,0,8,6,0,3,12,7,2] [] [] t184625 = true := by
  decide +kernel
def t184624 : CertTree := (.conflictDup 0 3 6 8)
theorem t184624_ok : checkTreeNode 12 85 13 [4,1,10,0,8,6,12,3,0,7,2] [] [] t184624 = true := by
  decide +kernel
def t184623 : CertTree := (.branch false t200689 [(6,t200690),(8,t200691)])
theorem t184623_ok : checkTreeNode 12 85 13 [4,1,10,12,8,6,0,3,0,7,2] [] [] t184623 = true := by
  dsimp only [t184623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200689_ok,t200690_ok,t200691_ok]
  decide +kernel
def t184622 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t184622_ok : checkTreeNode 12 85 13 [4,1,10,0,8,6,0,3,0,7,2] [12] [] t184622 = true := by
  decide +kernel
def t184621 : CertTree := (.conflictDup 3 6 7 11)
theorem t184621_ok : checkTreeNode 12 85 13 [4,1,0,8,10,6,11,3,12,7,2] [] [] t184621 = true := by
  decide +kernel
def t184620 : CertTree := (.conflictDup 2 4 5 8)
theorem t184620_ok : checkTreeNode 12 85 13 [4,1,12,8,10,6,11,3,0,7,2] [] [] t184620 = true := by
  decide +kernel
def t184619 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184619_ok : checkTreeNode 12 85 13 [4,1,0,8,10,6,11,3,0,7,2] [12] [] t184619 = true := by
  decide +kernel
def t184618 : CertTree := (.conflictDup 1 4 8 10)
theorem t184618_ok : checkTreeNode 12 85 13 [4,1,10,8,0,6,0,3,12,7,2] [] [] t184618 = true := by
  decide +kernel
def t184617 : CertTree := (.conflictDup 0 3 6 8)
theorem t184617_ok : checkTreeNode 12 85 13 [4,1,10,8,0,6,12,3,0,7,2] [] [] t184617 = true := by
  decide +kernel
def t184616 : CertTree := (.conflictDup 2 4 4 6)
theorem t184616_ok : checkTreeNode 12 85 13 [4,1,10,8,12,6,0,3,0,7,2] [] [] t184616 = true := by
  decide +kernel
def t184615 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t184615_ok : checkTreeNode 12 85 13 [4,1,10,8,0,6,0,3,0,7,2] [12] [] t184615 = true := by
  decide +kernel
def t184614 : CertTree := (.advance 4 6 t200688)
theorem t184614_ok : checkTreeNode 12 85 13 [4,1,0,11,7,6,0,3,9,8,2] [] [] t184614 = true := by
  dsimp only [t184614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200688_ok]
  decide +kernel
def t184613 : CertTree := (.advance 4 6 t200687)
theorem t184613_ok : checkTreeNode 12 85 13 [4,1,0,9,7,6,0,3,8,10,2] [] [] t184613 = true := by
  dsimp only [t184613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200687_ok]
  decide +kernel
def t155248 : CertTree := (.branch false t184630 [(2,t184631),(3,t184632),(8,t184633)])
theorem t155248_ok : checkTreeNode 12 85 12 [4,1,0,0,10,6,8,3,0,7,2] [] [] t155248 = true := by
  dsimp only [t155248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184630_ok,t184631_ok,t184632_ok,t184633_ok]
  decide +kernel
def t155247 : CertTree := (.branch false t184626 [(2,t184627),(4,t184628),(8,t184629)])
theorem t155247_ok : checkTreeNode 12 85 12 [4,1,0,10,0,6,8,3,0,7,2] [] [] t155247 = true := by
  dsimp only [t155247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184626_ok,t184627_ok,t184628_ok,t184629_ok]
  decide +kernel
def t155246 : CertTree := (.conflictDup 5 7 8 10)
theorem t155246_ok : checkTreeNode 12 85 12 [4,1,0,0,8,6,11,3,10,7,2] [] [] t155246 = true := by
  decide +kernel
def t155245 : CertTree := (.conflictDup 3 5 8 11)
theorem t155245_ok : checkTreeNode 12 85 12 [4,1,0,11,8,6,0,3,10,7,2] [] [] t155245 = true := by
  decide +kernel
def t155244 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t155244_ok : checkTreeNode 12 85 12 [4,1,11,0,8,6,0,3,10,7,2] [] [] t155244 = true := by
  decide +kernel
def t155243 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t155243_ok : checkTreeNode 12 85 12 [4,1,0,0,8,6,0,3,10,7,2] [11] [] t155243 = true := by
  decide +kernel
def t155242 : CertTree := (.conflictDup 4 6 7 9)
theorem t155242_ok : checkTreeNode 12 85 12 [4,1,0,0,8,6,10,3,11,7,2] [] [] t155242 = true := by
  decide +kernel
def t155241 : CertTree := (.conflictDup 3 5 5 8)
theorem t155241_ok : checkTreeNode 12 85 12 [4,1,0,11,8,6,10,3,0,7,2] [] [] t155241 = true := by
  decide +kernel
def t155240 : CertTree := (.conflictDup 0 3 5 7)
theorem t155240_ok : checkTreeNode 12 85 12 [4,1,11,0,8,6,10,3,0,7,2] [] [] t155240 = true := by
  decide +kernel
def t155239 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155239_ok : checkTreeNode 12 85 12 [4,1,0,0,8,6,10,3,0,7,2] [11] [] t155239 = true := by
  decide +kernel
def t155238 : CertTree := (.conflictDup 3 5 8 10)
theorem t155238_ok : checkTreeNode 12 85 12 [4,1,0,10,8,6,0,3,11,7,2] [] [] t155238 = true := by
  decide +kernel
def t155237 : CertTree := (.conflictDup 4 6 6 8)
theorem t155237_ok : checkTreeNode 12 85 12 [4,1,0,10,8,6,11,3,0,7,2] [] [] t155237 = true := by
  decide +kernel
def t155236 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t155236_ok : checkTreeNode 12 85 12 [4,1,11,10,8,6,0,3,0,7,2] [] [] t155236 = true := by
  decide +kernel
def t155235 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155235_ok : checkTreeNode 12 85 12 [4,1,0,10,8,6,0,3,0,7,2] [11] [] t155235 = true := by
  decide +kernel
def t155234 : CertTree := (.branch false t184622 [(3,t184623),(6,t184624),(8,t184625)])
theorem t155234_ok : checkTreeNode 12 85 12 [4,1,10,0,8,6,0,3,0,7,2] [] [] t155234 = true := by
  dsimp only [t155234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184622_ok,t184623_ok,t184624_ok,t184625_ok]
  decide +kernel
def t155233 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t155233_ok : checkTreeNode 12 85 12 [4,1,0,8,0,6,10,3,11,7,2] [] [] t155233 = true := by
  decide +kernel
def t155232 : CertTree := (.conflictDup 3 5 5 8)
theorem t155232_ok : checkTreeNode 12 85 12 [4,1,0,8,11,6,10,3,0,7,2] [] [] t155232 = true := by
  decide +kernel
def t155231 : CertTree := (.conflictDup 2 4 5 8)
theorem t155231_ok : checkTreeNode 12 85 12 [4,1,11,8,0,6,10,3,0,7,2] [] [] t155231 = true := by
  decide +kernel
def t155230 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155230_ok : checkTreeNode 12 85 12 [4,1,0,8,0,6,10,3,0,7,2] [11] [] t155230 = true := by
  decide +kernel
def t155229 : CertTree := (.conflictDup 3 5 8 10)
theorem t155229_ok : checkTreeNode 12 85 12 [4,1,0,8,10,6,0,3,11,7,2] [] [] t155229 = true := by
  decide +kernel
def t155228 : CertTree := (.branch false t184619 [(2,t184620),(8,t184621)])
theorem t155228_ok : checkTreeNode 12 85 12 [4,1,0,8,10,6,11,3,0,7,2] [] [] t155228 = true := by
  dsimp only [t155228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184619_ok,t184620_ok,t184621_ok]
  decide +kernel
def t155227 : CertTree := (.conflictDup 0 3 4 6)
theorem t155227_ok : checkTreeNode 12 85 12 [4,1,11,8,10,6,0,3,0,7,2] [] [] t155227 = true := by
  decide +kernel
def t155226 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155226_ok : checkTreeNode 12 85 12 [4,1,0,8,10,6,0,3,0,7,2] [11] [] t155226 = true := by
  decide +kernel
def t155225 : CertTree := (.branch false t184615 [(4,t184616),(6,t184617),(8,t184618)])
theorem t155225_ok : checkTreeNode 12 85 12 [4,1,10,8,0,6,0,3,0,7,2] [] [] t155225 = true := by
  dsimp only [t155225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184615_ok,t184616_ok,t184617_ok,t184618_ok]
  decide +kernel
def t155224 : CertTree := (.conflictDup 5 7 8 10)
theorem t155224_ok : checkTreeNode 12 85 12 [4,1,0,0,7,6,11,3,9,8,2] [] [] t155224 = true := by
  decide +kernel
def t155223 : CertTree := (.advance 7 9 t184614)
theorem t155223_ok : checkTreeNode 12 85 12 [4,1,0,11,7,6,0,3,9,8,2] [] [] t155223 = true := by
  dsimp only [t155223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184614_ok]
  decide +kernel
def t155222 : CertTree := (.conflictDup 1 3 7 9)
theorem t155222_ok : checkTreeNode 12 85 12 [4,1,11,0,7,6,0,3,9,8,2] [] [] t155222 = true := by
  decide +kernel
def t155221 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t155221_ok : checkTreeNode 12 85 12 [4,1,0,0,7,6,0,3,9,8,2] [11] [] t155221 = true := by
  decide +kernel
def t155220 : CertTree := (.conflictDup 3 6 7 10)
theorem t155220_ok : checkTreeNode 12 85 12 [4,1,0,9,7,6,0,3,11,8,2] [] [] t155220 = true := by
  decide +kernel
def t155219 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t155219_ok : checkTreeNode 12 85 12 [4,1,0,9,7,6,11,3,0,8,2] [] [] t155219 = true := by
  decide +kernel
def t155218 : CertTree := (.conflictDup 0 3 3 5)
theorem t155218_ok : checkTreeNode 12 85 12 [4,1,11,9,7,6,0,3,0,8,2] [] [] t155218 = true := by
  decide +kernel
def t155217 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155217_ok : checkTreeNode 12 85 12 [4,1,0,9,7,6,0,3,0,8,2] [11] [] t155217 = true := by
  decide +kernel
def t155216 : CertTree := (.advance 9 11 t184613)
theorem t155216_ok : checkTreeNode 12 85 12 [4,1,0,9,7,6,0,3,8,10,2] [] [] t155216 = true := by
  dsimp only [t155216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184613_ok]
  decide +kernel
def t155215 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t155215_ok : checkTreeNode 12 85 12 [4,1,0,7,0,6,9,3,11,8,2] [] [] t155215 = true := by
  decide +kernel
def t155214 : CertTree := (.conflictDup 3 5 5 8)
theorem t155214_ok : checkTreeNode 12 85 12 [4,1,0,7,11,6,9,3,0,8,2] [] [] t155214 = true := by
  decide +kernel
def t155213 : CertTree := (.conflictDup 1 3 6 8)
theorem t155213_ok : checkTreeNode 12 85 12 [4,1,11,7,0,6,9,3,0,8,2] [] [] t155213 = true := by
  decide +kernel
def t155212 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155212_ok : checkTreeNode 12 85 12 [4,1,0,7,0,6,9,3,0,8,2] [11] [] t155212 = true := by
  decide +kernel
def t155211 : CertTree := (.conflictDup 3 6 7 10)
theorem t155211_ok : checkTreeNode 12 85 12 [4,1,0,7,9,6,0,3,11,8,2] [] [] t155211 = true := by
  decide +kernel
def t155210 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t155210_ok : checkTreeNode 12 85 12 [4,1,0,7,9,6,11,3,0,8,2] [] [] t155210 = true := by
  decide +kernel
def t155209 : CertTree := (.conflictDup 0 3 3 5)
theorem t155209_ok : checkTreeNode 12 85 12 [4,1,11,7,9,6,0,3,0,8,2] [] [] t155209 = true := by
  decide +kernel
def t155208 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155208_ok : checkTreeNode 12 85 12 [4,1,0,7,9,6,0,3,0,8,2] [11] [] t155208 = true := by
  decide +kernel
def t115171 : CertTree := (.conflictDup 5 8 8 10)
theorem t115171_ok : checkTreeNode 12 85 11 [4,1,0,0,0,6,8,3,10,7,2] [] [] t115171 = true := by
  decide +kernel
def t115170 : CertTree := (.advance 6 8 t155248)
theorem t115170_ok : checkTreeNode 12 85 11 [4,1,0,0,10,6,8,3,0,7,2] [] [] t115170 = true := by
  dsimp only [t115170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155248_ok]
  decide +kernel
def t115169 : CertTree := (.advance 6 8 t155247)
theorem t115169_ok : checkTreeNode 12 85 11 [4,1,0,10,0,6,8,3,0,7,2] [] [] t115169 = true := by
  dsimp only [t115169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155247_ok]
  decide +kernel
def t115168 : CertTree := (.conflictDup 1 3 6 8)
theorem t115168_ok : checkTreeNode 12 85 11 [4,1,10,0,0,6,8,3,0,7,2] [] [] t115168 = true := by
  decide +kernel
def t115167 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t115167_ok : checkTreeNode 12 85 11 [4,1,0,0,0,6,8,3,0,7,2] [10] [] t115167 = true := by
  decide +kernel
def t115166 : CertTree := (.branch false t155243 [(2,t155244),(3,t155245),(6,t155246)])
theorem t115166_ok : checkTreeNode 12 85 11 [4,1,0,0,8,6,0,3,10,7,2] [] [] t115166 = true := by
  dsimp only [t115166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155243_ok,t155244_ok,t155245_ok,t155246_ok]
  decide +kernel
def t115165 : CertTree := (.branch false t155239 [(2,t155240),(3,t155241),(8,t155242)])
theorem t115165_ok : checkTreeNode 12 85 11 [4,1,0,0,8,6,10,3,0,7,2] [] [] t115165 = true := by
  dsimp only [t115165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155239_ok,t155240_ok,t155241_ok,t155242_ok]
  decide +kernel
def t115164 : CertTree := (.branch false t155235 [(2,t155236),(6,t155237),(8,t155238)])
theorem t115164_ok : checkTreeNode 12 85 11 [4,1,0,10,8,6,0,3,0,7,2] [] [] t115164 = true := by
  dsimp only [t115164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155235_ok,t155236_ok,t155237_ok,t155238_ok]
  decide +kernel
def t115163 : CertTree := (.advance 1 3 t155234)
theorem t115163_ok : checkTreeNode 12 85 11 [4,1,10,0,8,6,0,3,0,7,2] [] [] t115163 = true := by
  dsimp only [t115163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155234_ok]
  decide +kernel
def t115162 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t115162_ok : checkTreeNode 12 85 11 [4,1,0,0,8,6,0,3,0,7,2] [10] [] t115162 = true := by
  decide +kernel
def t115161 : CertTree := (.dual 5 [(1,p 0x1320e61a314824418818c2)] [])
theorem t115161_ok : checkTreeNode 12 85 11 [4,1,0,8,0,6,0,3,10,7,2] [] [] t115161 = true := by
  decide +kernel
def t115160 : CertTree := (.branch false t155230 [(2,t155231),(4,t155232),(8,t155233)])
theorem t115160_ok : checkTreeNode 12 85 11 [4,1,0,8,0,6,10,3,0,7,2] [] [] t115160 = true := by
  dsimp only [t115160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155230_ok,t155231_ok,t155232_ok,t155233_ok]
  decide +kernel
def t115159 : CertTree := (.branch false t155226 [(2,t155227),(6,t155228),(8,t155229)])
theorem t115159_ok : checkTreeNode 12 85 11 [4,1,0,8,10,6,0,3,0,7,2] [] [] t115159 = true := by
  dsimp only [t115159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155226_ok,t155227_ok,t155228_ok,t155229_ok]
  decide +kernel
def t115158 : CertTree := (.advance 1 3 t155225)
theorem t115158_ok : checkTreeNode 12 85 11 [4,1,10,8,0,6,0,3,0,7,2] [] [] t115158 = true := by
  dsimp only [t115158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155225_ok]
  decide +kernel
def t115157 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115157_ok : checkTreeNode 12 85 11 [4,1,0,8,0,6,0,3,0,7,2] [10] [] t115157 = true := by
  decide +kernel
def t115156 : CertTree := (.branch false t155221 [(2,t155222),(3,t155223),(6,t155224)])
theorem t115156_ok : checkTreeNode 12 85 11 [4,1,0,0,7,6,0,3,9,8,2] [] [] t115156 = true := by
  dsimp only [t115156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155221_ok,t155222_ok,t155223_ok,t155224_ok]
  decide +kernel
def t115155 : CertTree := (.branch false t155217 [(2,t155218),(6,t155219),(8,t155220)])
theorem t115155_ok : checkTreeNode 12 85 11 [4,1,0,9,7,6,0,3,0,8,2] [] [] t115155 = true := by
  dsimp only [t115155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155217_ok,t155218_ok,t155219_ok,t155220_ok]
  decide +kernel
def t115154 : CertTree := (.advance 7 9 t155216)
theorem t115154_ok : checkTreeNode 12 85 11 [4,1,0,9,7,6,0,3,8,10,2] [] [] t115154 = true := by
  dsimp only [t115154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155216_ok]
  decide +kernel
def t115153 : CertTree := (.conflictDup 4 6 6 8)
theorem t115153_ok : checkTreeNode 12 85 11 [4,1,0,9,7,6,10,3,8,0,2] [] [] t115153 = true := by
  decide +kernel
def t115152 : CertTree := (.conflictDup 1 3 7 9)
theorem t115152_ok : checkTreeNode 12 85 11 [4,1,10,9,7,6,0,3,8,0,2] [] [] t115152 = true := by
  decide +kernel
def t115151 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t115151_ok : checkTreeNode 12 85 11 [4,1,0,9,7,6,0,3,8,0,2] [10] [] t115151 = true := by
  decide +kernel
def t115150 : CertTree := (.conflictDup 3 6 8 11)
theorem t115150_ok : checkTreeNode 12 85 11 [4,1,0,8,7,6,0,3,10,9,2] [] [] t115150 = true := by
  decide +kernel
def t115149 : CertTree := (.conflictDup 4 6 6 8)
theorem t115149_ok : checkTreeNode 12 85 11 [4,1,0,8,7,6,10,3,0,9,2] [] [] t115149 = true := by
  decide +kernel
def t115148 : CertTree := (.conflictDup 1 3 9 11)
theorem t115148_ok : checkTreeNode 12 85 11 [4,1,10,8,7,6,0,3,0,9,2] [] [] t115148 = true := by
  decide +kernel
def t115147 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t115147_ok : checkTreeNode 12 85 11 [4,1,0,8,7,6,0,3,0,9,2] [10] [] t115147 = true := by
  decide +kernel
def t115146 : CertTree := (.branch false t155212 [(2,t155213),(4,t155214),(8,t155215)])
theorem t115146_ok : checkTreeNode 12 85 11 [4,1,0,7,0,6,9,3,0,8,2] [] [] t115146 = true := by
  dsimp only [t115146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155212_ok,t155213_ok,t155214_ok,t155215_ok]
  decide +kernel
def t115145 : CertTree := (.branch false t155208 [(2,t155209),(6,t155210),(8,t155211)])
theorem t115145_ok : checkTreeNode 12 85 11 [4,1,0,7,9,6,0,3,0,8,2] [] [] t115145 = true := by
  dsimp only [t115145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155208_ok,t155209_ok,t155210_ok,t155211_ok]
  decide +kernel
def t115144 : CertTree := (.conflictDup 3 6 8 11)
theorem t115144_ok : checkTreeNode 12 85 11 [4,1,0,7,8,6,0,3,10,9,2] [] [] t115144 = true := by
  decide +kernel
def t115143 : CertTree := (.dual 10002 [(556,p 0x172d2816938b4984a4a34618830c2),(277,p 0xb96940949c4a4c24418820c2),(556,p 0x4a521c318818c2)] [])
theorem t115143_ok : checkTreeNode 12 85 11 [4,1,0,7,8,6,10,3,0,9,2] [] [] t115143 = true := by
  decide +kernel
def t115142 : CertTree := (.conflictDup 1 3 9 11)
theorem t115142_ok : checkTreeNode 12 85 11 [4,1,10,7,8,6,0,3,0,9,2] [] [] t115142 = true := by
  decide +kernel
def t115141 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t115141_ok : checkTreeNode 12 85 11 [4,1,0,7,8,6,0,3,0,9,2] [10] [] t115141 = true := by
  decide +kernel
def t115140 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t115140_ok : checkTreeNode 12 85 11 [4,1,7,0,0,6,0,3,10,9,2] [] [] t115140 = true := by
  decide +kernel
def t115139 : CertTree := (.dual 10000 [(909,p 0x2e5a5025271e58841842082102),(909,p 0x1725281a2108),(4546,p 0x162108)] [])
theorem t115139_ok : checkTreeNode 12 85 11 [4,1,7,0,0,6,10,3,0,9,2] [] [] t115139 = true := by
  decide +kernel
def t115138 : CertTree := (.dual 9 [(1,p 0x5cb4a0990730839468a41852082102),(1,p 0x992940839c2108)] [])
theorem t115138_ok : checkTreeNode 12 85 11 [4,1,7,0,10,6,0,3,0,9,2] [] [] t115138 = true := by
  decide +kernel
def t115137 : CertTree := (.dual 4 [(1,p 0xb9294111ce61a2948),(1,p 0x739c294a)] [])
theorem t115137_ok : checkTreeNode 12 85 11 [4,1,7,10,0,6,0,3,0,9,2] [] [] t115137 = true := by
  decide +kernel
def t115136 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t115136_ok : checkTreeNode 12 85 11 [4,1,7,0,0,6,0,3,0,9,2] [10] [] t115136 = true := by
  decide +kernel
def t75960 : CertTree := (.branch false t115167 [(2,t115168),(3,t115169),(4,t115170),(8,t115171)])
theorem t75960_ok : checkTreeNode 12 85 10 [4,1,0,0,0,6,8,3,0,7,2] [] [] t75960 = true := by
  dsimp only [t75960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115167_ok,t115168_ok,t115169_ok,t115170_ok,t115171_ok]
  decide +kernel
def t75959 : CertTree := (.branch false t115162 [(2,t115163),(3,t115164),(6,t115165),(8,t115166)])
theorem t75959_ok : checkTreeNode 12 85 10 [4,1,0,0,8,6,0,3,0,7,2] [] [] t75959 = true := by
  dsimp only [t75959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115162_ok,t115163_ok,t115164_ok,t115165_ok,t115166_ok]
  decide +kernel
def t75958 : CertTree := (.branch false t115157 [(2,t115158),(4,t115159),(6,t115160),(8,t115161)])
theorem t75958_ok : checkTreeNode 12 85 10 [4,1,0,8,0,6,0,3,0,7,2] [] [] t75958 = true := by
  dsimp only [t75958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115157_ok,t115158_ok,t115159_ok,t115160_ok,t115161_ok]
  decide +kernel
def t75957 : CertTree := (.advance 9 11 t115156)
theorem t75957_ok : checkTreeNode 12 85 10 [4,1,0,0,7,6,0,3,9,8,2] [] [] t75957 = true := by
  dsimp only [t75957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115156_ok]
  decide +kernel
def t75956 : CertTree := (.dual 9999 [(714,p 0x5cb4a05a4e292612929134618828c2),(715,p 0x99294091c318818c2)] [])
theorem t75956_ok : checkTreeNode 12 85 10 [4,1,0,0,7,6,9,3,0,8,2] [] [] t75956 = true := by
  decide +kernel
def t75955 : CertTree := (.advance 9 11 t115155)
theorem t75955_ok : checkTreeNode 12 85 10 [4,1,0,9,7,6,0,3,0,8,2] [] [] t75955 = true := by
  dsimp only [t75955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115155_ok]
  decide +kernel
def t75954 : CertTree := (.conflictDup 1 3 9 11)
theorem t75954_ok : checkTreeNode 12 85 10 [4,1,9,0,7,6,0,3,0,8,2] [] [] t75954 = true := by
  decide +kernel
def t75953 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t75953_ok : checkTreeNode 12 85 10 [4,1,0,0,7,6,0,3,0,8,2] [9] [] t75953 = true := by
  decide +kernel
def t75952 : CertTree := (.conflictDup 7 9 9 11)
theorem t75952_ok : checkTreeNode 12 85 10 [4,1,0,0,7,6,0,3,8,9,2] [] [] t75952 = true := by
  decide +kernel
def t75951 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t75951_ok : checkTreeNode 12 85 10 [4,1,0,0,7,6,9,3,8,0,2] [] [] t75951 = true := by
  decide +kernel
def t75950 : CertTree := (.branch false t115151 [(2,t115152),(6,t115153),(9,t115154)])
theorem t75950_ok : checkTreeNode 12 85 10 [4,1,0,9,7,6,0,3,8,0,2] [] [] t75950 = true := by
  dsimp only [t75950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115151_ok,t115152_ok,t115153_ok,t115154_ok]
  decide +kernel
def t75949 : CertTree := (.dual 10001 [(625,p 0xb96a48b520992730839468c41862082902),(938,p 0x5a944473982108),(2187,p 0x16a50739c2108)] [])
theorem t75949_ok : checkTreeNode 12 85 10 [4,1,9,0,7,6,0,3,8,0,2] [] [] t75949 = true := by
  decide +kernel
def t75948 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t75948_ok : checkTreeNode 12 85 10 [4,1,0,0,7,6,0,3,8,0,2] [9] [] t75948 = true := by
  decide +kernel
def t75947 : CertTree := (.branch false t115147 [(2,t115148),(6,t115149),(8,t115150)])
theorem t75947_ok : checkTreeNode 12 85 10 [4,1,0,8,7,6,0,3,0,9,2] [] [] t75947 = true := by
  dsimp only [t75947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115147_ok,t115148_ok,t115149_ok,t115150_ok]
  decide +kernel
def t75946 : CertTree := (.dual 10001 [(526,p 0xb96a48b520b92730939441c834618830c2),(527,p 0x5cb5245a904c839839ca2c418820c2)] [])
theorem t75946_ok : checkTreeNode 12 85 10 [4,1,0,8,7,6,0,3,9,0,2] [] [] t75946 = true := by
  decide +kernel
def t75945 : CertTree := (.conflictDup 3 5 5 7)
theorem t75945_ok : checkTreeNode 12 85 10 [4,1,0,8,7,6,9,3,0,0,2] [] [] t75945 = true := by
  decide +kernel
def t75944 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t75944_ok : checkTreeNode 12 85 10 [4,1,9,8,7,6,0,3,0,0,2] [] [] t75944 = true := by
  decide +kernel
def t75943 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t75943_ok : checkTreeNode 12 85 10 [4,1,0,8,7,6,0,3,0,0,2] [9] [] t75943 = true := by
  decide +kernel
def t75942 : CertTree := (.dual 5 [(1,p 0x1320e61a314824418818c2),(1,p 0x294a)] [])
theorem t75942_ok : checkTreeNode 12 85 10 [4,1,0,7,0,6,0,3,9,8,2] [] [] t75942 = true := by
  decide +kernel
def t75941 : CertTree := (.advance 9 11 t115146)
theorem t75941_ok : checkTreeNode 12 85 10 [4,1,0,7,0,6,9,3,0,8,2] [] [] t75941 = true := by
  dsimp only [t75941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115146_ok]
  decide +kernel
def t75940 : CertTree := (.advance 9 11 t115145)
theorem t75940_ok : checkTreeNode 12 85 10 [4,1,0,7,9,6,0,3,0,8,2] [] [] t75940 = true := by
  dsimp only [t75940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115145_ok]
  decide +kernel
def t75939 : CertTree := (.conflictDup 1 3 9 11)
theorem t75939_ok : checkTreeNode 12 85 10 [4,1,9,7,0,6,0,3,0,8,2] [] [] t75939 = true := by
  decide +kernel
def t75938 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t75938_ok : checkTreeNode 12 85 10 [4,1,0,7,0,6,0,3,0,8,2] [9] [] t75938 = true := by
  decide +kernel
def t75937 : CertTree := (.conflictDup 6 8 9 11)
theorem t75937_ok : checkTreeNode 12 85 10 [4,1,0,7,0,6,8,3,0,9,2] [] [] t75937 = true := by
  decide +kernel
def t75936 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75936_ok : checkTreeNode 12 85 10 [4,1,0,7,0,6,8,3,9,0,2] [] [] t75936 = true := by
  decide +kernel
def t75935 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t75935_ok : checkTreeNode 12 85 10 [4,1,0,7,9,6,8,3,0,0,2] [] [] t75935 = true := by
  decide +kernel
def t75934 : CertTree := (.conflictDup 1 4 5 8)
theorem t75934_ok : checkTreeNode 12 85 10 [4,1,9,7,0,6,8,3,0,0,2] [] [] t75934 = true := by
  decide +kernel
def t75933 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75933_ok : checkTreeNode 12 85 10 [4,1,0,7,0,6,8,3,0,0,2] [9] [] t75933 = true := by
  decide +kernel
def t75932 : CertTree := (.branch false t115141 [(2,t115142),(6,t115143),(8,t115144)])
theorem t75932_ok : checkTreeNode 12 85 10 [4,1,0,7,8,6,0,3,0,9,2] [] [] t75932 = true := by
  dsimp only [t75932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115141_ok,t115142_ok,t115143_ok,t115144_ok]
  decide +kernel
def t75931 : CertTree := (.dual 10001 [(526,p 0xb96a48b520b92730939441c834618830c2),(527,p 0x5cb5245a904c839839ca2c418820c2)] [])
theorem t75931_ok : checkTreeNode 12 85 10 [4,1,0,7,8,6,0,3,9,0,2] [] [] t75931 = true := by
  decide +kernel
def t75930 : CertTree := (.conflictDup 3 5 5 7)
theorem t75930_ok : checkTreeNode 12 85 10 [4,1,0,7,8,6,9,3,0,0,2] [] [] t75930 = true := by
  decide +kernel
def t75929 : CertTree := (.conflictDup 0 3 4 6)
theorem t75929_ok : checkTreeNode 12 85 10 [4,1,9,7,8,6,0,3,0,0,2] [] [] t75929 = true := by
  decide +kernel
def t75928 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t75928_ok : checkTreeNode 12 85 10 [4,1,0,7,8,6,0,3,0,0,2] [9] [] t75928 = true := by
  decide +kernel
def t75927 : CertTree := (.branch false t115136 [(3,t115137),(4,t115138),(6,t115139),(8,t115140)])
theorem t75927_ok : checkTreeNode 12 85 10 [4,1,7,0,0,6,0,3,0,9,2] [] [] t75927 = true := by
  dsimp only [t75927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115136_ok,t115137_ok,t115138_ok,t115139_ok,t115140_ok]
  decide +kernel
def t75926 : CertTree := (.conflictDup 0 3 7 9)
theorem t75926_ok : checkTreeNode 12 85 10 [4,1,7,0,0,6,0,3,9,0,2] [] [] t75926 = true := by
  decide +kernel
def t75925 : CertTree := (.conflictDup 0 3 6 8)
theorem t75925_ok : checkTreeNode 12 85 10 [4,1,7,0,0,6,9,3,0,0,2] [] [] t75925 = true := by
  decide +kernel
def t75924 : CertTree := (.dual 10001 [(625,p 0x175cb4a0992730839468c41862082902),(938,p 0xba64a504473982108),(937,p 0x2e992940739c2108),(1250,p 0xb92948739c2108)] [])
theorem t75924_ok : checkTreeNode 12 85 10 [4,1,7,0,9,6,0,3,0,0,2] [] [] t75924 = true := by
  decide +kernel
def t75923 : CertTree := (.dual 10003 [(426,p 0x175cb4a0990730f18a40c51862882942),(106,p 0x2eb92941120e61a3148),(1596,p 0x2eb92941120e61a2948),(106,p 0x2e992941120e61a2948),(213,p 0x16a50739c294a)] [])
theorem t75923_ok : checkTreeNode 12 85 10 [4,1,7,9,0,6,0,3,0,0,2] [] [] t75923 = true := by
  decide +kernel
def t75922 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t75922_ok : checkTreeNode 12 85 10 [4,1,7,0,0,6,0,3,0,0,2] [9] [] t75922 = true := by
  decide +kernel
def t40980 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] [])
theorem t40980_ok : checkTreeNode 12 85 9 [4,1,0,0,0,6,0,3,8,7,2] [] [] t40980 = true := by
  decide +kernel
def t40979 : CertTree := (.advance 9 11 t75960)
theorem t40979_ok : checkTreeNode 12 85 9 [4,1,0,0,0,6,8,3,0,7,2] [] [] t40979 = true := by
  dsimp only [t40979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75960_ok]
  decide +kernel
def t40978 : CertTree := (.advance 9 11 t75959)
theorem t40978_ok : checkTreeNode 12 85 9 [4,1,0,0,8,6,0,3,0,7,2] [] [] t40978 = true := by
  dsimp only [t40978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75959_ok]
  decide +kernel
def t40977 : CertTree := (.advance 9 11 t75958)
theorem t40977_ok : checkTreeNode 12 85 9 [4,1,0,8,0,6,0,3,0,7,2] [] [] t40977 = true := by
  dsimp only [t40977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75958_ok]
  decide +kernel
def t40976 : CertTree := (.conflictDup 1 3 9 11)
theorem t40976_ok : checkTreeNode 12 85 9 [4,1,8,0,0,6,0,3,0,7,2] [] [] t40976 = true := by
  decide +kernel
def t40975 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t40975_ok : checkTreeNode 12 85 9 [4,1,0,0,0,6,0,3,0,7,2] [8] [] t40975 = true := by
  decide +kernel
def t40974 : CertTree := (.branch false t75953 [(2,t75954),(3,t75955),(6,t75956),(8,t75957)])
theorem t40974_ok : checkTreeNode 12 85 9 [4,1,0,0,7,6,0,3,0,8,2] [] [] t40974 = true := by
  dsimp only [t40974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75953_ok,t75954_ok,t75955_ok,t75956_ok,t75957_ok]
  decide +kernel
def t40973 : CertTree := (.branch false t75948 [(2,t75949),(3,t75950),(6,t75951),(9,t75952)])
theorem t40973_ok : checkTreeNode 12 85 9 [4,1,0,0,7,6,0,3,8,0,2] [] [] t40973 = true := by
  dsimp only [t40973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75948_ok,t75949_ok,t75950_ok,t75951_ok,t75952_ok]
  decide +kernel
def t40972 : CertTree := (.dual 9998 [(476,p 0x175cb4a05a4e2d2612929134618828c2),(794,p 0x2ea92940b1c318818c2),(793,p 0xb92948b1c318818c2),(635,p 0x5c94a42108)] [])
theorem t40972_ok : checkTreeNode 12 85 9 [4,1,0,0,7,6,8,3,0,0,2] [] [] t40972 = true := by
  decide +kernel
def t40971 : CertTree := (.branch false t75943 [(2,t75944),(6,t75945),(8,t75946),(9,t75947)])
theorem t40971_ok : checkTreeNode 12 85 9 [4,1,0,8,7,6,0,3,0,0,2] [] [] t40971 = true := by
  dsimp only [t40971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75943_ok,t75944_ok,t75945_ok,t75946_ok,t75947_ok]
  decide +kernel
def t40970 : CertTree := (.conflictDup 0 3 4 6)
theorem t40970_ok : checkTreeNode 12 85 9 [4,1,8,0,7,6,0,3,0,0,2] [] [] t40970 = true := by
  decide +kernel
def t40969 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t40969_ok : checkTreeNode 12 85 9 [4,1,0,0,7,6,0,3,0,0,2] [8] [] t40969 = true := by
  decide +kernel
def t40968 : CertTree := (.branch false t75938 [(2,t75939),(4,t75940),(6,t75941),(8,t75942)])
theorem t40968_ok : checkTreeNode 12 85 9 [4,1,0,7,0,6,0,3,0,8,2] [] [] t40968 = true := by
  dsimp only [t40968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75938_ok,t75939_ok,t75940_ok,t75941_ok,t75942_ok]
  decide +kernel
def t40967 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314824418820c2)] [])
theorem t40967_ok : checkTreeNode 12 85 9 [4,1,0,7,0,6,0,3,8,0,2] [] [] t40967 = true := by
  decide +kernel
def t40966 : CertTree := (.branch false t75933 [(2,t75934),(4,t75935),(8,t75936),(9,t75937)])
theorem t40966_ok : checkTreeNode 12 85 9 [4,1,0,7,0,6,8,3,0,0,2] [] [] t40966 = true := by
  dsimp only [t40966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75933_ok,t75934_ok,t75935_ok,t75936_ok,t75937_ok]
  decide +kernel
def t40965 : CertTree := (.branch false t75928 [(2,t75929),(6,t75930),(8,t75931),(9,t75932)])
theorem t40965_ok : checkTreeNode 12 85 9 [4,1,0,7,8,6,0,3,0,0,2] [] [] t40965 = true := by
  dsimp only [t40965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75928_ok,t75929_ok,t75930_ok,t75931_ok,t75932_ok]
  decide +kernel
def t40964 : CertTree := (.dual 10000 [(89,p 0x175cb4a099273111ca40c51862883142),(804,p 0x5d72d282641cc3c62902946),(357,p 0x2eb92941120e61a2948),(625,p 0xb9694911ce61a2948),(357,p 0xb9294911ce61a2948)] [])
theorem t40964_ok : checkTreeNode 12 85 9 [4,1,8,7,0,6,0,3,0,0,2] [] [] t40964 = true := by
  decide +kernel
def t40963 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t40963_ok : checkTreeNode 12 85 9 [4,1,0,7,0,6,0,3,0,0,2] [8] [] t40963 = true := by
  decide +kernel
def t40962 : CertTree := (.branch false t75922 [(3,t75923),(4,t75924),(6,t75925),(8,t75926),(9,t75927)])
theorem t40962_ok : checkTreeNode 12 85 9 [4,1,7,0,0,6,0,3,0,0,2] [] [] t40962 = true := by
  dsimp only [t40962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75922_ok,t75923_ok,t75924_ok,t75925_ok,t75926_ok,t75927_ok]
  decide +kernel
def t20117 : CertTree := (.branch false t40975 [(2,t40976),(3,t40977),(4,t40978),(6,t40979),(8,t40980)])
theorem t20117_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,0,3,0,7,2] [] [] t20117 = true := by
  dsimp only [t20117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40975_ok,t40976_ok,t40977_ok,t40978_ok,t40979_ok,t40980_ok]
  decide +kernel
def t20116 : CertTree := (.dual 10001 [(526,p 0x2e5a922d482649cc3cd2c418820c2),(527,p 0x2e5a922d482641cc3cd2c418820c2),(526,p 0x2e5a922d482641cc3cd24418818c2),(526,p 0xa528294a)] [])
theorem t20116_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,0,3,7,0,2] [] [] t20116 = true := by
  decide +kernel
def t20115 : CertTree := (.dual 9998 [(526,p 0x2eb96940b49c5a4c45134618828c2),(263,p 0x2eb96940949c4a4c44d24418820c2),(702,p 0xba64a503491c318818c2),(176,p 0x2e4a522c91c318818c2),(701,p 0xb5282108)] [])
theorem t20115_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,7,3,0,0,2] [] [] t20115 = true := by
  decide +kernel
def t20114 : CertTree := (.branch false t40969 [(2,t40970),(3,t40971),(6,t40972),(8,t40973),(9,t40974)])
theorem t20114_ok : checkTreeNode 12 85 8 [4,1,0,0,7,6,0,3,0,0,2] [] [] t20114 = true := by
  dsimp only [t20114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40969_ok,t40970_ok,t40971_ok,t40972_ok,t40973_ok,t40974_ok]
  decide +kernel
def t20113 : CertTree := (.branch false t40963 [(2,t40964),(4,t40965),(6,t40966),(8,t40967),(9,t40968)])
theorem t20113_ok : checkTreeNode 12 85 8 [4,1,0,7,0,6,0,3,0,0,2] [] [] t20113 = true := by
  dsimp only [t20113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40963_ok,t40964_ok,t40965_ok,t40966_ok,t40967_ok,t40968_ok]
  decide +kernel
def t20112 : CertTree := (.advance 1 3 t40962)
theorem t20112_ok : checkTreeNode 12 85 8 [4,1,7,0,0,6,0,3,0,0,2] [] [] t20112 = true := by
  dsimp only [t20112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40962_ok]
  decide +kernel
def t20111 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t20111_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,0,3,0,0,2] [7] [] t20111 = true := by
  decide +kernel
def t9160 : CertTree := (.dual 10002 [(52,p 0x5cb524ba699e78c41862083102),(206,p 0x5cb524ba689e68a41852082102),(618,p 0x5cb524ba689e68a41842082102),(206,p 0x5cb524ba679e58a41842082102),(413,p 0x2e5a924d33cd2c420c2104),(464,p 0x5cb52499e79a2108),(1031,p 0x79a294a)] [])
theorem t9160_ok : checkTreeNode 12 85 7 [4,1,6,0,0,0,0,0,3,0,2] [] [] t9160 = true := by
  decide +kernel
def t9159 : CertTree := (.dual 48 [(2,p 0xb96a4975d344f34518828c2),(1,p 0xb96a4974d13cd2c418820c2),(2,p 0xb96a4974513cd24418820c2),(3,p 0xb96a49144f34b1c318818c2),(1,p 0xb52889e6962108)] [])
theorem t9159_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,0,0,3,0,2] [6] [] t9159 = true := by
  decide +kernel
def t9155 : CertTree := (.dual 25 [(1,p 0x5cb5245a9055344d2c518820c2),(1,p 0x5cb5245a904d13cd2c418820c2),(2,p 0x5cb5245a904d134d24418818c2)] [])
theorem t9155_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,0,3,6,0,2] [] [] t9155 = true := by
  decide +kernel
def t9154 : CertTree := (.dual 10 [(1,p 0x5d72d2816939344f2c518820c2),(1,p 0xb52869648e18c4)] [])
theorem t9154_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,6,3,0,0,2] [] [] t9154 = true := by
  decide +kernel
def t9153 : CertTree := (.branch false t20111 [(2,t20112),(3,t20113),(4,t20114),(6,t20115),(8,t20116),(9,t20117)])
theorem t9153_ok : checkTreeNode 12 85 7 [4,1,0,0,0,6,0,3,0,0,2] [] [] t9153 = true := by
  dsimp only [t9153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20111_ok,t20112_ok,t20113_ok,t20114_ok,t20115_ok,t20116_ok,t20117_ok]
  decide +kernel
end Pure12L85
