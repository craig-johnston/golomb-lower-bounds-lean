import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211235 : CertTree := (.conflictDup 0 3 7 11)
theorem t211235_ok : checkTreeNode 12 85 20 [1,3,19,11,5,12,10,8,6,7,2] [] [] t211235 = true := by
  decide +kernel
def t211234 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211234_ok : checkTreeNode 12 85 20 [1,3,0,11,5,12,10,8,6,7,2] [19] [] t211234 = true := by
  decide +kernel
def t211159 : CertTree := (.branch false t211234 [(2,t211235)])
theorem t211159_ok : checkTreeNode 12 85 19 [1,3,0,11,5,12,10,8,6,7,2] [] [] t211159 = true := by
  dsimp only [t211159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211234_ok,t211235_ok]
  decide +kernel
def t210988 : CertTree := (.advance 6 8 t211159)
theorem t210988_ok : checkTreeNode 12 85 18 [1,3,0,11,5,12,10,8,6,7,2] [] [] t210988 = true := by
  dsimp only [t210988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211159_ok]
  decide +kernel
def t210452 : CertTree := (.advance 4 6 t210988)
theorem t210452_ok : checkTreeNode 12 85 17 [1,3,0,11,5,12,10,8,6,7,2] [] [] t210452 = true := by
  dsimp only [t210452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210988_ok]
  decide +kernel
def t208953 : CertTree := (.conflictDup 1 3 8 11)
theorem t208953_ok : checkTreeNode 12 85 16 [1,3,15,7,5,9,11,13,10,6,2] [] [] t208953 = true := by
  decide +kernel
def t208952 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208952_ok : checkTreeNode 12 85 16 [1,3,0,7,5,9,11,13,10,6,2] [15] [] t208952 = true := by
  decide +kernel
def t208951 : CertTree := (.advance 3 5 t210452)
theorem t208951_ok : checkTreeNode 12 85 16 [1,3,0,11,5,12,10,8,6,7,2] [] [] t208951 = true := by
  dsimp only [t208951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210452_ok]
  decide +kernel
def t208950 : CertTree := (.conflictDup 6 8 9 11)
theorem t208950_ok : checkTreeNode 12 85 16 [1,3,8,0,5,9,10,7,6,15,2] [] [] t208950 = true := by
  decide +kernel
def t208949 : CertTree := (.conflictDup 2 4 6 9)
theorem t208949_ok : checkTreeNode 12 85 16 [1,3,8,15,5,9,10,7,6,0,2] [] [] t208949 = true := by
  decide +kernel
def t208948 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t208948_ok : checkTreeNode 12 85 16 [1,3,8,0,5,9,10,7,6,0,2] [15] [] t208948 = true := by
  decide +kernel
def t204167 : CertTree := (.branch false t208952 [(2,t208953)])
theorem t204167_ok : checkTreeNode 12 85 15 [1,3,0,7,5,9,11,13,10,6,2] [] [] t204167 = true := by
  dsimp only [t204167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208952_ok,t208953_ok]
  decide +kernel
def t204166 : CertTree := (.advance 8 11 t208951)
theorem t204166_ok : checkTreeNode 12 85 15 [1,3,0,11,5,12,10,8,6,7,2] [] [] t204166 = true := by
  dsimp only [t204166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208951_ok]
  decide +kernel
def t204165 : CertTree := (.conflictDup 6 8 9 11)
theorem t204165_ok : checkTreeNode 12 85 15 [1,3,8,0,5,10,9,7,6,14,2] [] [] t204165 = true := by
  decide +kernel
def t204164 : CertTree := (.conflictDup 2 4 6 9)
theorem t204164_ok : checkTreeNode 12 85 15 [1,3,8,14,5,10,9,7,6,0,2] [] [] t204164 = true := by
  decide +kernel
def t204163 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204163_ok : checkTreeNode 12 85 15 [1,3,8,0,5,10,9,7,6,0,2] [14] [] t204163 = true := by
  decide +kernel
def t204162 : CertTree := (.branch false t208948 [(3,t208949),(9,t208950)])
theorem t204162_ok : checkTreeNode 12 85 15 [1,3,8,0,5,9,10,7,6,0,2] [] [] t204162 = true := by
  dsimp only [t204162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208948_ok,t208949_ok,t208950_ok]
  decide +kernel
def t192675 : CertTree := (.conflictDup 3 6 7 10)
theorem t192675_ok : checkTreeNode 12 85 14 [1,3,0,7,5,13,11,10,9,6,2] [] [] t192675 = true := by
  decide +kernel
def t192674 : CertTree := (.conflictDup 0 3 8 11)
theorem t192674_ok : checkTreeNode 12 85 14 [1,3,13,7,5,0,11,10,9,6,2] [] [] t192674 = true := by
  decide +kernel
def t192673 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192673_ok : checkTreeNode 12 85 14 [1,3,0,7,5,0,11,10,9,6,2] [13] [] t192673 = true := by
  decide +kernel
def t192672 : CertTree := (.conflictDup 3 6 6 8)
theorem t192672_ok : checkTreeNode 12 85 14 [1,3,0,7,5,11,13,10,9,6,2] [] [] t192672 = true := by
  decide +kernel
def t192671 : CertTree := (.conflictDup 0 3 8 11)
theorem t192671_ok : checkTreeNode 12 85 14 [1,3,13,7,5,11,0,10,9,6,2] [] [] t192671 = true := by
  decide +kernel
def t192670 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t192670_ok : checkTreeNode 12 85 14 [1,3,0,7,5,11,0,10,9,6,2] [13] [] t192670 = true := by
  decide +kernel
def t192669 : CertTree := (.conflictDup 4 7 7 11)
theorem t192669_ok : checkTreeNode 12 85 14 [1,3,0,7,5,13,10,11,9,6,2] [] [] t192669 = true := by
  decide +kernel
def t192668 : CertTree := (.conflictDup 0 3 8 11)
theorem t192668_ok : checkTreeNode 12 85 14 [1,3,13,7,5,0,10,11,9,6,2] [] [] t192668 = true := by
  decide +kernel
def t192667 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192667_ok : checkTreeNode 12 85 14 [1,3,0,7,5,0,10,11,9,6,2] [13] [] t192667 = true := by
  decide +kernel
def t192666 : CertTree := (.conflictDup 3 6 6 8)
theorem t192666_ok : checkTreeNode 12 85 14 [1,3,0,7,5,11,10,13,9,6,2] [] [] t192666 = true := by
  decide +kernel
def t192665 : CertTree := (.conflictDup 0 3 8 11)
theorem t192665_ok : checkTreeNode 12 85 14 [1,3,13,7,5,11,10,0,9,6,2] [] [] t192665 = true := by
  decide +kernel
def t192664 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t192664_ok : checkTreeNode 12 85 14 [1,3,0,7,5,11,10,0,9,6,2] [13] [] t192664 = true := by
  decide +kernel
def t192663 : CertTree := (.conflictDup 4 6 8 11)
theorem t192663_ok : checkTreeNode 12 85 14 [1,3,0,7,5,13,11,9,10,6,2] [] [] t192663 = true := by
  decide +kernel
def t192662 : CertTree := (.conflictDup 1 3 8 10)
theorem t192662_ok : checkTreeNode 12 85 14 [1,3,13,7,5,0,11,9,10,6,2] [] [] t192662 = true := by
  decide +kernel
def t192661 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192661_ok : checkTreeNode 12 85 14 [1,3,0,7,5,0,11,9,10,6,2] [13] [] t192661 = true := by
  decide +kernel
def t192660 : CertTree := (.conflictDup 5 7 8 11)
theorem t192660_ok : checkTreeNode 12 85 14 [1,3,0,7,5,11,10,9,13,6,2] [] [] t192660 = true := by
  decide +kernel
def t192659 : CertTree := (.conflictDup 1 3 4 6)
theorem t192659_ok : checkTreeNode 12 85 14 [1,3,13,7,5,11,10,9,0,6,2] [] [] t192659 = true := by
  decide +kernel
def t192658 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192658_ok : checkTreeNode 12 85 14 [1,3,0,7,5,11,10,9,0,6,2] [13] [] t192658 = true := by
  decide +kernel
def t192657 : CertTree := (.conflictDup 4 7 7 11)
theorem t192657_ok : checkTreeNode 12 85 14 [1,3,0,7,5,10,13,9,11,6,2] [] [] t192657 = true := by
  decide +kernel
def t192656 : CertTree := (.conflictDup 0 3 8 10)
theorem t192656_ok : checkTreeNode 12 85 14 [1,3,13,7,5,10,0,9,11,6,2] [] [] t192656 = true := by
  decide +kernel
def t192655 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t192655_ok : checkTreeNode 12 85 14 [1,3,0,7,5,10,0,9,11,6,2] [13] [] t192655 = true := by
  decide +kernel
def t192654 : CertTree := (.conflictDup 5 7 8 11)
theorem t192654_ok : checkTreeNode 12 85 14 [1,3,0,7,5,10,11,9,13,6,2] [] [] t192654 = true := by
  decide +kernel
def t192653 : CertTree := (.conflictDup 2 4 6 8)
theorem t192653_ok : checkTreeNode 12 85 14 [1,3,13,7,5,10,11,9,0,6,2] [] [] t192653 = true := by
  decide +kernel
def t192652 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192652_ok : checkTreeNode 12 85 14 [1,3,0,7,5,10,11,9,0,6,2] [13] [] t192652 = true := by
  decide +kernel
def t192651 : CertTree := (.conflictDup 4 6 8 11)
theorem t192651_ok : checkTreeNode 12 85 14 [1,3,0,7,5,13,9,11,10,6,2] [] [] t192651 = true := by
  decide +kernel
def t192650 : CertTree := (.conflictDup 1 3 8 10)
theorem t192650_ok : checkTreeNode 12 85 14 [1,3,13,7,5,0,9,11,10,6,2] [] [] t192650 = true := by
  decide +kernel
def t192649 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192649_ok : checkTreeNode 12 85 14 [1,3,0,7,5,0,9,11,10,6,2] [13] [] t192649 = true := by
  decide +kernel
def t192648 : CertTree := (.conflictDup 6 8 8 10)
theorem t192648_ok : checkTreeNode 12 85 14 [1,3,0,7,5,11,9,10,13,6,2] [] [] t192648 = true := by
  decide +kernel
def t192647 : CertTree := (.conflictDup 2 4 5 7)
theorem t192647_ok : checkTreeNode 12 85 14 [1,3,13,7,5,11,9,10,0,6,2] [] [] t192647 = true := by
  decide +kernel
def t192646 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192646_ok : checkTreeNode 12 85 14 [1,3,0,7,5,11,9,10,0,6,2] [13] [] t192646 = true := by
  decide +kernel
def t192645 : CertTree := (.conflictDup 5 7 8 10)
theorem t192645_ok : checkTreeNode 12 85 14 [1,3,0,7,5,10,9,11,13,6,2] [] [] t192645 = true := by
  decide +kernel
def t192644 : CertTree := (.conflictDup 2 4 6 8)
theorem t192644_ok : checkTreeNode 12 85 14 [1,3,13,7,5,10,9,11,0,6,2] [] [] t192644 = true := by
  decide +kernel
def t192643 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192643_ok : checkTreeNode 12 85 14 [1,3,0,7,5,10,9,11,0,6,2] [13] [] t192643 = true := by
  decide +kernel
def t192642 : CertTree := (.advance 4 6 t204167)
theorem t192642_ok : checkTreeNode 12 85 14 [1,3,0,7,5,9,11,13,10,6,2] [] [] t192642 = true := by
  dsimp only [t192642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204167_ok]
  decide +kernel
def t192641 : CertTree := (.conflictDup 1 3 8 10)
theorem t192641_ok : checkTreeNode 12 85 14 [1,3,13,7,5,9,11,0,10,6,2] [] [] t192641 = true := by
  decide +kernel
def t192640 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t192640_ok : checkTreeNode 12 85 14 [1,3,0,7,5,9,11,0,10,6,2] [13] [] t192640 = true := by
  decide +kernel
def t192639 : CertTree := (.advance 7 9 t204166)
theorem t192639_ok : checkTreeNode 12 85 14 [1,3,0,11,5,12,10,8,6,7,2] [] [] t192639 = true := by
  dsimp only [t192639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204166_ok]
  decide +kernel
def t192638 : CertTree := (.branch false t204163 [(3,t204164),(9,t204165)])
theorem t192638_ok : checkTreeNode 12 85 14 [1,3,8,0,5,10,9,7,6,0,2] [] [] t192638 = true := by
  dsimp only [t192638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204163_ok,t204164_ok,t204165_ok]
  decide +kernel
def t192637 : CertTree := (.advance 4 6 t204162)
theorem t192637_ok : checkTreeNode 12 85 14 [1,3,8,0,5,9,10,7,6,0,2] [] [] t192637 = true := by
  dsimp only [t192637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204162_ok]
  decide +kernel
def t169173 : CertTree := (.branch false t192673 [(2,t192674),(5,t192675)])
theorem t169173_ok : checkTreeNode 12 85 13 [1,3,0,7,5,0,11,10,9,6,2] [] [] t169173 = true := by
  dsimp only [t169173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192673_ok,t192674_ok,t192675_ok]
  decide +kernel
def t169172 : CertTree := (.branch false t192670 [(2,t192671),(6,t192672)])
theorem t169172_ok : checkTreeNode 12 85 13 [1,3,0,7,5,11,0,10,9,6,2] [] [] t169172 = true := by
  dsimp only [t169172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192670_ok,t192671_ok,t192672_ok]
  decide +kernel
def t169171 : CertTree := (.branch false t192667 [(2,t192668),(5,t192669)])
theorem t169171_ok : checkTreeNode 12 85 13 [1,3,0,7,5,0,10,11,9,6,2] [] [] t169171 = true := by
  dsimp only [t169171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192667_ok,t192668_ok,t192669_ok]
  decide +kernel
def t169170 : CertTree := (.branch false t192664 [(2,t192665),(7,t192666)])
theorem t169170_ok : checkTreeNode 12 85 13 [1,3,0,7,5,11,10,0,9,6,2] [] [] t169170 = true := by
  dsimp only [t169170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192664_ok,t192665_ok,t192666_ok]
  decide +kernel
def t169169 : CertTree := (.branch false t192661 [(2,t192662),(5,t192663)])
theorem t169169_ok : checkTreeNode 12 85 13 [1,3,0,7,5,0,11,9,10,6,2] [] [] t169169 = true := by
  dsimp only [t169169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192661_ok,t192662_ok,t192663_ok]
  decide +kernel
def t169168 : CertTree := (.branch false t192658 [(2,t192659),(8,t192660)])
theorem t169168_ok : checkTreeNode 12 85 13 [1,3,0,7,5,11,10,9,0,6,2] [] [] t169168 = true := by
  dsimp only [t169168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192658_ok,t192659_ok,t192660_ok]
  decide +kernel
def t169167 : CertTree := (.branch false t192655 [(2,t192656),(6,t192657)])
theorem t169167_ok : checkTreeNode 12 85 13 [1,3,0,7,5,10,0,9,11,6,2] [] [] t169167 = true := by
  dsimp only [t169167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192655_ok,t192656_ok,t192657_ok]
  decide +kernel
def t169166 : CertTree := (.branch false t192652 [(2,t192653),(8,t192654)])
theorem t169166_ok : checkTreeNode 12 85 13 [1,3,0,7,5,10,11,9,0,6,2] [] [] t169166 = true := by
  dsimp only [t169166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192652_ok,t192653_ok,t192654_ok]
  decide +kernel
def t169165 : CertTree := (.branch false t192649 [(2,t192650),(5,t192651)])
theorem t169165_ok : checkTreeNode 12 85 13 [1,3,0,7,5,0,9,11,10,6,2] [] [] t169165 = true := by
  dsimp only [t169165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192649_ok,t192650_ok,t192651_ok]
  decide +kernel
def t169164 : CertTree := (.branch false t192646 [(2,t192647),(8,t192648)])
theorem t169164_ok : checkTreeNode 12 85 13 [1,3,0,7,5,11,9,10,0,6,2] [] [] t169164 = true := by
  dsimp only [t169164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192646_ok,t192647_ok,t192648_ok]
  decide +kernel
def t169163 : CertTree := (.branch false t192643 [(2,t192644),(8,t192645)])
theorem t169163_ok : checkTreeNode 12 85 13 [1,3,0,7,5,10,9,11,0,6,2] [] [] t169163 = true := by
  dsimp only [t169163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192643_ok,t192644_ok,t192645_ok]
  decide +kernel
def t169162 : CertTree := (.branch false t192640 [(2,t192641),(7,t192642)])
theorem t169162_ok : checkTreeNode 12 85 13 [1,3,0,7,5,9,11,0,10,6,2] [] [] t169162 = true := by
  dsimp only [t169162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192640_ok,t192641_ok,t192642_ok]
  decide +kernel
def t169161 : CertTree := (.advance 8 10 t192639)
theorem t169161_ok : checkTreeNode 12 85 13 [1,3,0,11,5,12,10,8,6,7,2] [] [] t169161 = true := by
  dsimp only [t169161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192639_ok]
  decide +kernel
def t169160 : CertTree := (.conflictDup 1 3 8 11)
theorem t169160_ok : checkTreeNode 12 85 13 [1,3,12,11,5,0,10,8,6,7,2] [] [] t169160 = true := by
  decide +kernel
def t169159 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169159_ok : checkTreeNode 12 85 13 [1,3,0,11,5,0,10,8,6,7,2] [12] [] t169159 = true := by
  decide +kernel
def t169158 : CertTree := (.advance 7 9 t192638)
theorem t169158_ok : checkTreeNode 12 85 13 [1,3,8,0,5,10,9,7,6,0,2] [] [] t169158 = true := by
  dsimp only [t169158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192638_ok]
  decide +kernel
def t169157 : CertTree := (.advance 7 9 t192637)
theorem t169157_ok : checkTreeNode 12 85 13 [1,3,8,0,5,9,10,7,6,0,2] [] [] t169157 = true := by
  dsimp only [t169157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192637_ok]
  decide +kernel
def t133806 : CertTree := (.advance 3 5 t169173)
theorem t133806_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,11,10,9,6,2] [] [] t133806 = true := by
  dsimp only [t133806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169173_ok]
  decide +kernel
def t133805 : CertTree := (.advance 3 5 t169172)
theorem t133805_ok : checkTreeNode 12 85 12 [1,3,0,7,5,11,0,10,9,6,2] [] [] t133805 = true := by
  dsimp only [t133805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169172_ok]
  decide +kernel
def t133804 : CertTree := (.conflictDup 0 3 8 10)
theorem t133804_ok : checkTreeNode 12 85 12 [1,3,11,7,5,0,0,10,9,6,2] [] [] t133804 = true := by
  decide +kernel
def t133803 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133803_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,0,10,9,6,2] [11] [] t133803 = true := by
  decide +kernel
def t133802 : CertTree := (.advance 3 5 t169171)
theorem t133802_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,10,11,9,6,2] [] [] t133802 = true := by
  dsimp only [t133802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169171_ok]
  decide +kernel
def t133801 : CertTree := (.advance 3 5 t169170)
theorem t133801_ok : checkTreeNode 12 85 12 [1,3,0,7,5,11,10,0,9,6,2] [] [] t133801 = true := by
  dsimp only [t133801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169170_ok]
  decide +kernel
def t133800 : CertTree := (.conflictDup 0 3 8 10)
theorem t133800_ok : checkTreeNode 12 85 12 [1,3,11,7,5,0,10,0,9,6,2] [] [] t133800 = true := by
  decide +kernel
def t133799 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t133799_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,10,0,9,6,2] [11] [] t133799 = true := by
  decide +kernel
def t133798 : CertTree := (.advance 3 5 t169169)
theorem t133798_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,11,9,10,6,2] [] [] t133798 = true := by
  dsimp only [t133798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169169_ok]
  decide +kernel
def t133797 : CertTree := (.conflictDup 4 6 8 10)
theorem t133797_ok : checkTreeNode 12 85 12 [1,3,0,7,5,11,0,9,10,6,2] [] [] t133797 = true := by
  decide +kernel
def t133796 : CertTree := (.conflictDup 2 4 8 11)
theorem t133796_ok : checkTreeNode 12 85 12 [1,3,11,7,5,0,0,9,10,6,2] [] [] t133796 = true := by
  decide +kernel
def t133795 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133795_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,0,9,10,6,2] [11] [] t133795 = true := by
  decide +kernel
def t133794 : CertTree := (.conflictDup 6 8 8 11)
theorem t133794_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,10,9,11,6,2] [] [] t133794 = true := by
  decide +kernel
def t133793 : CertTree := (.advance 3 5 t169168)
theorem t133793_ok : checkTreeNode 12 85 12 [1,3,0,7,5,11,10,9,0,6,2] [] [] t133793 = true := by
  dsimp only [t133793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169168_ok]
  decide +kernel
def t133792 : CertTree := (.dual 11 [(1,p 0x2e5a503c73143988),(1,p 0x2e52503c73143188)] [])
theorem t133792_ok : checkTreeNode 12 85 12 [1,3,11,7,5,0,10,9,0,6,2] [] [] t133792 = true := by
  decide +kernel
def t133791 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133791_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,10,9,0,6,2] [11] [] t133791 = true := by
  decide +kernel
def t133790 : CertTree := (.advance 3 5 t169167)
theorem t133790_ok : checkTreeNode 12 85 12 [1,3,0,7,5,10,0,9,11,6,2] [] [] t133790 = true := by
  dsimp only [t133790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169167_ok]
  decide +kernel
def t133789 : CertTree := (.advance 3 5 t169166)
theorem t133789_ok : checkTreeNode 12 85 12 [1,3,0,7,5,10,11,9,0,6,2] [] [] t133789 = true := by
  dsimp only [t133789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169166_ok]
  decide +kernel
def t133788 : CertTree := (.conflictDup 0 3 4 6)
theorem t133788_ok : checkTreeNode 12 85 12 [1,3,11,7,5,10,0,9,0,6,2] [] [] t133788 = true := by
  decide +kernel
def t133787 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133787_ok : checkTreeNode 12 85 12 [1,3,0,7,5,10,0,9,0,6,2] [11] [] t133787 = true := by
  decide +kernel
def t133786 : CertTree := (.advance 3 5 t169165)
theorem t133786_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,9,11,10,6,2] [] [] t133786 = true := by
  dsimp only [t133786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169165_ok]
  decide +kernel
def t133785 : CertTree := (.conflictDup 4 6 8 10)
theorem t133785_ok : checkTreeNode 12 85 12 [1,3,0,7,5,11,9,0,10,6,2] [] [] t133785 = true := by
  decide +kernel
def t133784 : CertTree := (.conflictDup 2 4 8 11)
theorem t133784_ok : checkTreeNode 12 85 12 [1,3,11,7,5,0,9,0,10,6,2] [] [] t133784 = true := by
  decide +kernel
def t133783 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t133783_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,9,0,10,6,2] [11] [] t133783 = true := by
  decide +kernel
def t133782 : CertTree := (.conflictDup 6 8 8 11)
theorem t133782_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,9,10,11,6,2] [] [] t133782 = true := by
  decide +kernel
def t133781 : CertTree := (.advance 3 5 t169164)
theorem t133781_ok : checkTreeNode 12 85 12 [1,3,0,7,5,11,9,10,0,6,2] [] [] t133781 = true := by
  dsimp only [t133781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169164_ok]
  decide +kernel
def t133780 : CertTree := (.dual 11 [(1,p 0x2e5a503c73143988),(1,p 0x2e52503c73143188)] [])
theorem t133780_ok : checkTreeNode 12 85 12 [1,3,11,7,5,0,9,10,0,6,2] [] [] t133780 = true := by
  decide +kernel
def t133779 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133779_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,9,10,0,6,2] [11] [] t133779 = true := by
  decide +kernel
def t133778 : CertTree := (.conflictDup 5 7 8 11)
theorem t133778_ok : checkTreeNode 12 85 12 [1,3,0,7,5,10,9,0,11,6,2] [] [] t133778 = true := by
  decide +kernel
def t133777 : CertTree := (.advance 3 5 t169163)
theorem t133777_ok : checkTreeNode 12 85 12 [1,3,0,7,5,10,9,11,0,6,2] [] [] t133777 = true := by
  dsimp only [t133777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169163_ok]
  decide +kernel
def t133776 : CertTree := (.conflictDup 0 3 4 6)
theorem t133776_ok : checkTreeNode 12 85 12 [1,3,11,7,5,10,9,0,0,6,2] [] [] t133776 = true := by
  decide +kernel
def t133775 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t133775_ok : checkTreeNode 12 85 12 [1,3,0,7,5,10,9,0,0,6,2] [11] [] t133775 = true := by
  decide +kernel
def t133774 : CertTree := (.conflictDup 3 6 7 9)
theorem t133774_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,0,11,10,6,2] [] [] t133774 = true := by
  decide +kernel
def t133773 : CertTree := (.advance 3 5 t169162)
theorem t133773_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,11,0,10,6,2] [] [] t133773 = true := by
  dsimp only [t133773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169162_ok]
  decide +kernel
def t133772 : CertTree := (.conflictDup 2 4 8 11)
theorem t133772_ok : checkTreeNode 12 85 12 [1,3,11,7,5,9,0,0,10,6,2] [] [] t133772 = true := by
  decide +kernel
def t133771 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t133771_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,0,0,10,6,2] [11] [] t133771 = true := by
  decide +kernel
def t133770 : CertTree := (.conflictDup 3 6 7 9)
theorem t133770_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,0,10,11,6,2] [] [] t133770 = true := by
  decide +kernel
def t133769 : CertTree := (.conflictDup 3 6 6 8)
theorem t133769_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,11,10,0,6,2] [] [] t133769 = true := by
  decide +kernel
def t133768 : CertTree := (.conflictDup 1 3 4 6)
theorem t133768_ok : checkTreeNode 12 85 12 [1,3,11,7,5,9,0,10,0,6,2] [] [] t133768 = true := by
  decide +kernel
def t133767 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133767_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,0,10,0,6,2] [11] [] t133767 = true := by
  decide +kernel
def t133766 : CertTree := (.conflictDup 5 7 8 11)
theorem t133766_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,10,0,11,6,2] [] [] t133766 = true := by
  decide +kernel
def t133765 : CertTree := (.conflictDup 3 6 6 8)
theorem t133765_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,10,11,0,6,2] [] [] t133765 = true := by
  decide +kernel
def t133764 : CertTree := (.conflictDup 1 3 4 6)
theorem t133764_ok : checkTreeNode 12 85 12 [1,3,11,7,5,9,10,0,0,6,2] [] [] t133764 = true := by
  decide +kernel
def t133763 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t133763_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,10,0,0,6,2] [11] [] t133763 = true := by
  decide +kernel
def t133762 : CertTree := (.conflictDup 5 7 7 10)
theorem t133762_ok : checkTreeNode 12 85 12 [1,3,0,0,5,11,10,8,6,7,2] [] [] t133762 = true := by
  decide +kernel
def t133761 : CertTree := (.branch false t169159 [(2,t169160),(5,t169161)])
theorem t133761_ok : checkTreeNode 12 85 12 [1,3,0,11,5,0,10,8,6,7,2] [] [] t133761 = true := by
  dsimp only [t133761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169159_ok,t169160_ok,t169161_ok]
  decide +kernel
def t133760 : CertTree := (.conflictDup 0 3 8 11)
theorem t133760_ok : checkTreeNode 12 85 12 [1,3,11,0,5,0,10,8,6,7,2] [] [] t133760 = true := by
  decide +kernel
def t133759 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t133759_ok : checkTreeNode 12 85 12 [1,3,0,0,5,0,10,8,6,7,2] [11] [] t133759 = true := by
  decide +kernel
def t133758 : CertTree := (.conflictDup 4 6 7 9)
theorem t133758_ok : checkTreeNode 12 85 12 [1,3,0,0,5,11,8,10,6,7,2] [] [] t133758 = true := by
  decide +kernel
def t133757 : CertTree := (.conflictDup 3 5 7 9)
theorem t133757_ok : checkTreeNode 12 85 12 [1,3,0,11,5,0,8,10,6,7,2] [] [] t133757 = true := by
  decide +kernel
def t133756 : CertTree := (.conflictDup 0 3 8 11)
theorem t133756_ok : checkTreeNode 12 85 12 [1,3,11,0,5,0,8,10,6,7,2] [] [] t133756 = true := by
  decide +kernel
def t133755 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t133755_ok : checkTreeNode 12 85 12 [1,3,0,0,5,0,8,10,6,7,2] [11] [] t133755 = true := by
  decide +kernel
def t133754 : CertTree := (.conflictDup 4 6 8 10)
theorem t133754_ok : checkTreeNode 12 85 12 [1,3,0,9,5,11,8,7,6,10,2] [] [] t133754 = true := by
  decide +kernel
def t133753 : CertTree := (.conflictDup 2 5 7 11)
theorem t133753_ok : checkTreeNode 12 85 12 [1,3,11,9,5,0,8,7,6,10,2] [] [] t133753 = true := by
  decide +kernel
def t133752 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133752_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,8,7,6,10,2] [11] [] t133752 = true := by
  decide +kernel
def t133751 : CertTree := (.advance 0 3 t169158)
theorem t133751_ok : checkTreeNode 12 85 12 [1,3,8,0,5,10,9,7,6,0,2] [] [] t133751 = true := by
  dsimp only [t133751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169158_ok]
  decide +kernel
def t133750 : CertTree := (.advance 0 3 t169157)
theorem t133750_ok : checkTreeNode 12 85 12 [1,3,8,0,5,9,10,7,6,0,2] [] [] t133750 = true := by
  dsimp only [t133750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169157_ok]
  decide +kernel
def t133749 : CertTree := (.dual 5 [(1,p 0xf18c5162106),(2,p 0x63182108)] [])
theorem t133749_ok : checkTreeNode 12 85 12 [1,3,9,0,5,0,7,11,6,8,2] [] [] t133749 = true := by
  decide +kernel
def t133748 : CertTree := (.conflictDup 4 6 8 11)
theorem t133748_ok : checkTreeNode 12 85 12 [1,3,9,0,5,11,7,0,6,8,2] [] [] t133748 = true := by
  decide +kernel
def t133747 : CertTree := (.conflictDup 3 5 8 11)
theorem t133747_ok : checkTreeNode 12 85 12 [1,3,9,11,5,0,7,0,6,8,2] [] [] t133747 = true := by
  decide +kernel
def t133746 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t133746_ok : checkTreeNode 12 85 12 [1,3,9,0,5,0,7,0,6,8,2] [11] [] t133746 = true := by
  decide +kernel
def t133745 : CertTree := (.conflictDup 6 8 8 11)
theorem t133745_ok : checkTreeNode 12 85 12 [1,3,0,9,5,8,7,11,6,10,2] [] [] t133745 = true := by
  decide +kernel
def t133744 : CertTree := (.conflictDup 0 3 5 7)
theorem t133744_ok : checkTreeNode 12 85 12 [1,3,11,9,5,8,7,0,6,10,2] [] [] t133744 = true := by
  decide +kernel
def t133743 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t133743_ok : checkTreeNode 12 85 12 [1,3,0,9,5,8,7,0,6,10,2] [11] [] t133743 = true := by
  decide +kernel
def t95508 : CertTree := (.branch false t133803 [(2,t133804),(5,t133805),(6,t133806)])
theorem t95508_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,0,10,9,6,2] [] [] t95508 = true := by
  dsimp only [t95508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133803_ok,t133804_ok,t133805_ok,t133806_ok]
  decide +kernel
def t95507 : CertTree := (.branch false t133799 [(2,t133800),(5,t133801),(7,t133802)])
theorem t95507_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,10,0,9,6,2] [] [] t95507 = true := by
  dsimp only [t95507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133799_ok,t133800_ok,t133801_ok,t133802_ok]
  decide +kernel
def t95506 : CertTree := (.conflictDup 4 6 8 10)
theorem t95506_ok : checkTreeNode 12 85 11 [1,3,0,7,5,10,0,0,9,6,2] [] [] t95506 = true := by
  decide +kernel
def t95505 : CertTree := (.conflictDup 2 4 8 11)
theorem t95505_ok : checkTreeNode 12 85 11 [1,3,10,7,5,0,0,0,9,6,2] [] [] t95505 = true := by
  decide +kernel
def t95504 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t95504_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,0,0,9,6,2] [10] [] t95504 = true := by
  decide +kernel
def t95503 : CertTree := (.branch false t133795 [(2,t133796),(5,t133797),(6,t133798)])
theorem t95503_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,0,9,10,6,2] [] [] t95503 = true := by
  dsimp only [t95503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133795_ok,t133796_ok,t133797_ok,t133798_ok]
  decide +kernel
def t95502 : CertTree := (.branch false t133791 [(2,t133792),(5,t133793),(8,t133794)])
theorem t95502_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,10,9,0,6,2] [] [] t95502 = true := by
  dsimp only [t95502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133791_ok,t133792_ok,t133793_ok,t133794_ok]
  decide +kernel
def t95501 : CertTree := (.branch false t133787 [(2,t133788),(6,t133789),(8,t133790)])
theorem t95501_ok : checkTreeNode 12 85 11 [1,3,0,7,5,10,0,9,0,6,2] [] [] t95501 = true := by
  dsimp only [t95501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133787_ok,t133788_ok,t133789_ok,t133790_ok]
  decide +kernel
def t95500 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t95500_ok : checkTreeNode 12 85 11 [1,3,10,7,5,0,0,9,0,6,2] [] [] t95500 = true := by
  decide +kernel
def t95499 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t95499_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,0,9,0,6,2] [10] [] t95499 = true := by
  decide +kernel
def t95498 : CertTree := (.branch false t133783 [(2,t133784),(5,t133785),(7,t133786)])
theorem t95498_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,9,0,10,6,2] [] [] t95498 = true := by
  dsimp only [t95498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133783_ok,t133784_ok,t133785_ok,t133786_ok]
  decide +kernel
def t95497 : CertTree := (.branch false t133779 [(2,t133780),(5,t133781),(8,t133782)])
theorem t95497_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,9,10,0,6,2] [] [] t95497 = true := by
  dsimp only [t95497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133779_ok,t133780_ok,t133781_ok,t133782_ok]
  decide +kernel
def t95496 : CertTree := (.branch false t133775 [(2,t133776),(7,t133777),(8,t133778)])
theorem t95496_ok : checkTreeNode 12 85 11 [1,3,0,7,5,10,9,0,0,6,2] [] [] t95496 = true := by
  dsimp only [t95496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133775_ok,t133776_ok,t133777_ok,t133778_ok]
  decide +kernel
def t95495 : CertTree := (.dual 10002 [(556,p 0x175ca41c89062873103186),(555,p 0xbae4a0e4473143188),(556,p 0x5d121071e318a)] [])
theorem t95495_ok : checkTreeNode 12 85 11 [1,3,10,7,5,0,9,0,0,6,2] [] [] t95495 = true := by
  decide +kernel
def t95494 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t95494_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,9,0,0,6,2] [10] [] t95494 = true := by
  decide +kernel
def t95493 : CertTree := (.branch false t133771 [(2,t133772),(6,t133773),(7,t133774)])
theorem t95493_ok : checkTreeNode 12 85 11 [1,3,0,7,5,9,0,0,10,6,2] [] [] t95493 = true := by
  dsimp only [t95493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133771_ok,t133772_ok,t133773_ok,t133774_ok]
  decide +kernel
def t95492 : CertTree := (.branch false t133767 [(2,t133768),(6,t133769),(8,t133770)])
theorem t95492_ok : checkTreeNode 12 85 11 [1,3,0,7,5,9,0,10,0,6,2] [] [] t95492 = true := by
  dsimp only [t95492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133767_ok,t133768_ok,t133769_ok,t133770_ok]
  decide +kernel
def t95491 : CertTree := (.branch false t133763 [(2,t133764),(7,t133765),(8,t133766)])
theorem t95491_ok : checkTreeNode 12 85 11 [1,3,0,7,5,9,10,0,0,6,2] [] [] t95491 = true := by
  dsimp only [t95491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133763_ok,t133764_ok,t133765_ok,t133766_ok]
  decide +kernel
def t95490 : CertTree := (.conflictDup 0 3 4 6)
theorem t95490_ok : checkTreeNode 12 85 11 [1,3,10,7,5,9,0,0,0,6,2] [] [] t95490 = true := by
  decide +kernel
def t95489 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t95489_ok : checkTreeNode 12 85 11 [1,3,0,7,5,9,0,0,0,6,2] [10] [] t95489 = true := by
  decide +kernel
def t95488 : CertTree := (.branch false t133759 [(2,t133760),(3,t133761),(5,t133762)])
theorem t95488_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,10,8,6,7,2] [] [] t95488 = true := by
  dsimp only [t95488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133759_ok,t133760_ok,t133761_ok,t133762_ok]
  decide +kernel
def t95487 : CertTree := (.conflictDup 4 6 8 11)
theorem t95487_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,0,8,6,7,2] [] [] t95487 = true := by
  decide +kernel
def t95486 : CertTree := (.conflictDup 3 5 8 11)
theorem t95486_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,0,8,6,7,2] [] [] t95486 = true := by
  decide +kernel
def t95485 : CertTree := (.conflictDup 1 3 8 10)
theorem t95485_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,0,8,6,7,2] [] [] t95485 = true := by
  decide +kernel
def t95484 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t95484_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,0,8,6,7,2] [10] [] t95484 = true := by
  decide +kernel
def t95483 : CertTree := (.branch false t133755 [(2,t133756),(3,t133757),(5,t133758)])
theorem t95483_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,8,10,6,7,2] [] [] t95483 = true := by
  dsimp only [t95483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133755_ok,t133756_ok,t133757_ok,t133758_ok]
  decide +kernel
def t95482 : CertTree := (.conflictDup 4 6 8 11)
theorem t95482_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,8,0,6,7,2] [] [] t95482 = true := by
  decide +kernel
def t95481 : CertTree := (.conflictDup 3 5 8 11)
theorem t95481_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,8,0,6,7,2] [] [] t95481 = true := by
  decide +kernel
def t95480 : CertTree := (.conflictDup 1 3 8 10)
theorem t95480_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,8,0,6,7,2] [] [] t95480 = true := by
  decide +kernel
def t95479 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t95479_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,8,0,6,7,2] [10] [] t95479 = true := by
  decide +kernel
def t95478 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t95478_ok : checkTreeNode 12 85 11 [1,3,0,0,5,9,8,7,6,10,2] [] [] t95478 = true := by
  decide +kernel
def t95477 : CertTree := (.conflictDup 3 5 6 8)
theorem t95477_ok : checkTreeNode 12 85 11 [1,3,0,10,5,9,8,7,6,0,2] [] [] t95477 = true := by
  decide +kernel
def t95476 : CertTree := (.conflictDup 1 3 7 9)
theorem t95476_ok : checkTreeNode 12 85 11 [1,3,10,0,5,9,8,7,6,0,2] [] [] t95476 = true := by
  decide +kernel
def t95475 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t95475_ok : checkTreeNode 12 85 11 [1,3,0,0,5,9,8,7,6,0,2] [10] [] t95475 = true := by
  decide +kernel
def t95474 : CertTree := (.branch false t133752 [(2,t133753),(5,t133754)])
theorem t95474_ok : checkTreeNode 12 85 11 [1,3,0,9,5,0,8,7,6,10,2] [] [] t95474 = true := by
  dsimp only [t95474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133752_ok,t133753_ok,t133754_ok]
  decide +kernel
def t95473 : CertTree := (.conflictDup 4 6 6 8)
theorem t95473_ok : checkTreeNode 12 85 11 [1,3,0,9,5,10,8,7,6,0,2] [] [] t95473 = true := by
  decide +kernel
def t95472 : CertTree := (.conflictDup 1 3 7 9)
theorem t95472_ok : checkTreeNode 12 85 11 [1,3,10,9,5,0,8,7,6,0,2] [] [] t95472 = true := by
  decide +kernel
def t95471 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t95471_ok : checkTreeNode 12 85 11 [1,3,0,9,5,0,8,7,6,0,2] [10] [] t95471 = true := by
  decide +kernel
def t95470 : CertTree := (.conflictDup 0 3 9 11)
theorem t95470_ok : checkTreeNode 12 85 11 [1,3,8,0,5,0,9,7,6,10,2] [] [] t95470 = true := by
  decide +kernel
def t95469 : CertTree := (.advance 1 3 t133751)
theorem t95469_ok : checkTreeNode 12 85 11 [1,3,8,0,5,10,9,7,6,0,2] [] [] t95469 = true := by
  dsimp only [t95469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133751_ok]
  decide +kernel
def t95468 : CertTree := (.conflictDup 0 4 6 9)
theorem t95468_ok : checkTreeNode 12 85 11 [1,3,8,10,5,0,9,7,6,0,2] [] [] t95468 = true := by
  decide +kernel
def t95467 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t95467_ok : checkTreeNode 12 85 11 [1,3,8,0,5,0,9,7,6,0,2] [10] [] t95467 = true := by
  decide +kernel
def t95466 : CertTree := (.conflictDup 0 3 9 11)
theorem t95466_ok : checkTreeNode 12 85 11 [1,3,8,0,5,9,0,7,6,10,2] [] [] t95466 = true := by
  decide +kernel
def t95465 : CertTree := (.advance 1 3 t133750)
theorem t95465_ok : checkTreeNode 12 85 11 [1,3,8,0,5,9,10,7,6,0,2] [] [] t95465 = true := by
  dsimp only [t95465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133750_ok]
  decide +kernel
def t95464 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t95464_ok : checkTreeNode 12 85 11 [1,3,8,10,5,9,0,7,6,0,2] [] [] t95464 = true := by
  decide +kernel
def t95463 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t95463_ok : checkTreeNode 12 85 11 [1,3,8,0,5,9,0,7,6,0,2] [10] [] t95463 = true := by
  decide +kernel
def t95462 : CertTree := (.branch false t133746 [(3,t133747),(5,t133748),(7,t133749)])
theorem t95462_ok : checkTreeNode 12 85 11 [1,3,9,0,5,0,7,0,6,8,2] [] [] t95462 = true := by
  dsimp only [t95462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133746_ok,t133747_ok,t133748_ok,t133749_ok]
  decide +kernel
def t95461 : CertTree := (.conflictDup 1 3 9 11)
theorem t95461_ok : checkTreeNode 12 85 11 [1,3,9,0,5,0,7,8,6,10,2] [] [] t95461 = true := by
  decide +kernel
def t95460 : CertTree := (.conflictDup 4 6 6 8)
theorem t95460_ok : checkTreeNode 12 85 11 [1,3,9,0,5,10,7,8,6,0,2] [] [] t95460 = true := by
  decide +kernel
def t95459 : CertTree := (.conflictDup 3 5 6 8)
theorem t95459_ok : checkTreeNode 12 85 11 [1,3,9,10,5,0,7,8,6,0,2] [] [] t95459 = true := by
  decide +kernel
def t95458 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t95458_ok : checkTreeNode 12 85 11 [1,3,9,0,5,0,7,8,6,0,2] [10] [] t95458 = true := by
  decide +kernel
def t95457 : CertTree := (.branch false t133743 [(2,t133744),(7,t133745)])
theorem t95457_ok : checkTreeNode 12 85 11 [1,3,0,9,5,8,7,0,6,10,2] [] [] t95457 = true := by
  dsimp only [t95457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133743_ok,t133744_ok,t133745_ok]
  decide +kernel
def t95456 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t95456_ok : checkTreeNode 12 85 11 [1,3,0,9,5,8,7,10,6,0,2] [] [] t95456 = true := by
  decide +kernel
def t95455 : CertTree := (.conflictDup 1 3 4 6)
theorem t95455_ok : checkTreeNode 12 85 11 [1,3,10,9,5,8,7,0,6,0,2] [] [] t95455 = true := by
  decide +kernel
def t95454 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95454_ok : checkTreeNode 12 85 11 [1,3,0,9,5,8,7,0,6,0,2] [10] [] t95454 = true := by
  decide +kernel
def t95453 : CertTree := (.conflictDup 6 8 8 11)
theorem t95453_ok : checkTreeNode 12 85 11 [1,3,0,8,5,0,7,10,6,9,2] [] [] t95453 = true := by
  decide +kernel
def t95452 : CertTree := (.conflictDup 5 7 8 11)
theorem t95452_ok : checkTreeNode 12 85 11 [1,3,0,8,5,10,7,0,6,9,2] [] [] t95452 = true := by
  decide +kernel
def t95451 : CertTree := (.conflictDup 1 3 3 5)
theorem t95451_ok : checkTreeNode 12 85 11 [1,3,10,8,5,0,7,0,6,9,2] [] [] t95451 = true := by
  decide +kernel
def t95450 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t95450_ok : checkTreeNode 12 85 11 [1,3,0,8,5,0,7,0,6,9,2] [10] [] t95450 = true := by
  decide +kernel
def t95449 : CertTree := (.conflictDup 6 8 8 10)
theorem t95449_ok : checkTreeNode 12 85 11 [1,3,0,8,5,0,7,9,6,10,2] [] [] t95449 = true := by
  decide +kernel
def t95448 : CertTree := (.conflictDup 4 6 7 9)
theorem t95448_ok : checkTreeNode 12 85 11 [1,3,0,8,5,10,7,9,6,0,2] [] [] t95448 = true := by
  decide +kernel
def t95447 : CertTree := (.conflictDup 0 4 6 9)
theorem t95447_ok : checkTreeNode 12 85 11 [1,3,10,8,5,0,7,9,6,0,2] [] [] t95447 = true := by
  decide +kernel
def t95446 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t95446_ok : checkTreeNode 12 85 11 [1,3,0,8,5,0,7,9,6,0,2] [10] [] t95446 = true := by
  decide +kernel
def t95445 : CertTree := (.conflictDup 5 7 8 10)
theorem t95445_ok : checkTreeNode 12 85 11 [1,3,0,8,5,9,7,0,6,10,2] [] [] t95445 = true := by
  decide +kernel
def t95444 : CertTree := (.conflictDup 5 7 7 9)
theorem t95444_ok : checkTreeNode 12 85 11 [1,3,0,8,5,9,7,10,6,0,2] [] [] t95444 = true := by
  decide +kernel
def t95443 : CertTree := (.conflictDup 1 4 4 7)
theorem t95443_ok : checkTreeNode 12 85 11 [1,3,10,8,5,9,7,0,6,0,2] [] [] t95443 = true := by
  decide +kernel
def t95442 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95442_ok : checkTreeNode 12 85 11 [1,3,0,8,5,9,7,0,6,0,2] [10] [] t95442 = true := by
  decide +kernel
def t95441 : CertTree := (.conflictDup 0 3 9 11)
theorem t95441_ok : checkTreeNode 12 85 11 [1,3,8,0,5,0,7,9,6,10,2] [] [] t95441 = true := by
  decide +kernel
def t95440 : CertTree := (.conflictDup 4 6 7 9)
theorem t95440_ok : checkTreeNode 12 85 11 [1,3,8,0,5,10,7,9,6,0,2] [] [] t95440 = true := by
  decide +kernel
def t95439 : CertTree := (.conflictDup 3 5 7 9)
theorem t95439_ok : checkTreeNode 12 85 11 [1,3,8,10,5,0,7,9,6,0,2] [] [] t95439 = true := by
  decide +kernel
def t95438 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t95438_ok : checkTreeNode 12 85 11 [1,3,8,0,5,0,7,9,6,0,2] [10] [] t95438 = true := by
  decide +kernel
def t95437 : CertTree := (.conflictDup 0 3 9 11)
theorem t95437_ok : checkTreeNode 12 85 11 [1,3,8,0,5,9,7,0,6,10,2] [] [] t95437 = true := by
  decide +kernel
def t95436 : CertTree := (.conflictDup 5 7 7 9)
theorem t95436_ok : checkTreeNode 12 85 11 [1,3,8,0,5,9,7,10,6,0,2] [] [] t95436 = true := by
  decide +kernel
def t95435 : CertTree := (.conflictDup 1 4 4 7)
theorem t95435_ok : checkTreeNode 12 85 11 [1,3,8,10,5,9,7,0,6,0,2] [] [] t95435 = true := by
  decide +kernel
def t95434 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t95434_ok : checkTreeNode 12 85 11 [1,3,8,0,5,9,7,0,6,0,2] [10] [] t95434 = true := by
  decide +kernel
def t58315 : CertTree := (.branch false t95504 [(2,t95505),(5,t95506),(6,t95507),(7,t95508)])
theorem t58315_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,0,0,9,6,2] [] [] t58315 = true := by
  dsimp only [t58315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95504_ok,t95505_ok,t95506_ok,t95507_ok,t95508_ok]
  decide +kernel
def t58314 : CertTree := (.branch false t95499 [(2,t95500),(5,t95501),(6,t95502),(8,t95503)])
theorem t58314_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,0,9,0,6,2] [] [] t58314 = true := by
  dsimp only [t58314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95499_ok,t95500_ok,t95501_ok,t95502_ok,t95503_ok]
  decide +kernel
def t58313 : CertTree := (.branch false t95494 [(2,t95495),(5,t95496),(7,t95497),(8,t95498)])
theorem t58313_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,9,0,0,6,2] [] [] t58313 = true := by
  dsimp only [t58313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95494_ok,t95495_ok,t95496_ok,t95497_ok,t95498_ok]
  decide +kernel
def t58312 : CertTree := (.branch false t95489 [(2,t95490),(6,t95491),(7,t95492),(8,t95493)])
theorem t58312_ok : checkTreeNode 12 85 10 [1,3,0,7,5,9,0,0,0,6,2] [] [] t58312 = true := by
  dsimp only [t58312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95489_ok,t95490_ok,t95491_ok,t95492_ok,t95493_ok]
  decide +kernel
def t58311 : CertTree := (.conflictDup 1 3 3 5)
theorem t58311_ok : checkTreeNode 12 85 10 [1,3,9,7,5,0,0,0,0,6,2] [] [] t58311 = true := by
  decide +kernel
def t58310 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t58310_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,0,0,0,6,2] [9] [] t58310 = true := by
  decide +kernel
def t58309 : CertTree := (.branch false t95484 [(2,t95485),(3,t95486),(5,t95487),(6,t95488)])
theorem t58309_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,0,8,6,7,2] [] [] t58309 = true := by
  dsimp only [t58309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95484_ok,t95485_ok,t95486_ok,t95487_ok,t95488_ok]
  decide +kernel
def t58308 : CertTree := (.branch false t95479 [(2,t95480),(3,t95481),(5,t95482),(7,t95483)])
theorem t58308_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,8,0,6,7,2] [] [] t58308 = true := by
  dsimp only [t58308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95479_ok,t95480_ok,t95481_ok,t95482_ok,t95483_ok]
  decide +kernel
def t58307 : CertTree := (.conflictDup 6 8 8 11)
theorem t58307_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,9,7,6,8,2] [] [] t58307 = true := by
  decide +kernel
def t58306 : CertTree := (.conflictDup 4 6 8 10)
theorem t58306_ok : checkTreeNode 12 85 10 [1,3,0,0,5,9,0,7,6,8,2] [] [] t58306 = true := by
  decide +kernel
def t58305 : CertTree := (.conflictDup 3 5 8 10)
theorem t58305_ok : checkTreeNode 12 85 10 [1,3,0,9,5,0,0,7,6,8,2] [] [] t58305 = true := by
  decide +kernel
def t58304 : CertTree := (.conflictDup 0 3 7 9)
theorem t58304_ok : checkTreeNode 12 85 10 [1,3,9,0,5,0,0,7,6,8,2] [] [] t58304 = true := by
  decide +kernel
def t58303 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t58303_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,0,7,6,8,2] [9] [] t58303 = true := by
  decide +kernel
def t58302 : CertTree := (.conflictDup 6 8 8 10)
theorem t58302_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,8,7,6,9,2] [] [] t58302 = true := by
  decide +kernel
def t58301 : CertTree := (.branch false t95475 [(2,t95476),(3,t95477),(9,t95478)])
theorem t58301_ok : checkTreeNode 12 85 10 [1,3,0,0,5,9,8,7,6,0,2] [] [] t58301 = true := by
  dsimp only [t58301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95475_ok,t95476_ok,t95477_ok,t95478_ok]
  decide +kernel
def t58300 : CertTree := (.branch false t95471 [(2,t95472),(5,t95473),(9,t95474)])
theorem t58300_ok : checkTreeNode 12 85 10 [1,3,0,9,5,0,8,7,6,0,2] [] [] t58300 = true := by
  dsimp only [t58300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95471_ok,t95472_ok,t95473_ok,t95474_ok]
  decide +kernel
def t58299 : CertTree := (.conflictDup 0 3 7 9)
theorem t58299_ok : checkTreeNode 12 85 10 [1,3,9,0,5,0,8,7,6,0,2] [] [] t58299 = true := by
  decide +kernel
def t58298 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t58298_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,8,7,6,0,2] [9] [] t58298 = true := by
  decide +kernel
def t58297 : CertTree := (.conflictDup 1 3 9 11)
theorem t58297_ok : checkTreeNode 12 85 10 [1,3,8,0,5,0,0,7,6,9,2] [] [] t58297 = true := by
  decide +kernel
def t58296 : CertTree := (.branch false t95467 [(3,t95468),(5,t95469),(9,t95470)])
theorem t58296_ok : checkTreeNode 12 85 10 [1,3,8,0,5,0,9,7,6,0,2] [] [] t58296 = true := by
  dsimp only [t58296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95467_ok,t95468_ok,t95469_ok,t95470_ok]
  decide +kernel
def t58295 : CertTree := (.branch false t95463 [(3,t95464),(6,t95465),(9,t95466)])
theorem t58295_ok : checkTreeNode 12 85 10 [1,3,8,0,5,9,0,7,6,0,2] [] [] t58295 = true := by
  dsimp only [t58295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95463_ok,t95464_ok,t95465_ok,t95466_ok]
  decide +kernel
def t58294 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t58294_ok : checkTreeNode 12 85 10 [1,3,8,9,5,0,0,7,6,0,2] [] [] t58294 = true := by
  decide +kernel
def t58293 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t58293_ok : checkTreeNode 12 85 10 [1,3,8,0,5,0,0,7,6,0,2] [9] [] t58293 = true := by
  decide +kernel
def t58292 : CertTree := (.conflictDup 6 8 8 11)
theorem t58292_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,7,9,6,8,2] [] [] t58292 = true := by
  decide +kernel
def t58291 : CertTree := (.conflictDup 5 7 8 11)
theorem t58291_ok : checkTreeNode 12 85 10 [1,3,0,0,5,9,7,0,6,8,2] [] [] t58291 = true := by
  decide +kernel
def t58290 : CertTree := (.conflictDup 3 5 8 10)
theorem t58290_ok : checkTreeNode 12 85 10 [1,3,0,9,5,0,7,0,6,8,2] [] [] t58290 = true := by
  decide +kernel
def t58289 : CertTree := (.advance 9 11 t95462)
theorem t58289_ok : checkTreeNode 12 85 10 [1,3,9,0,5,0,7,0,6,8,2] [] [] t58289 = true := by
  dsimp only [t58289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95462_ok]
  decide +kernel
def t58288 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t58288_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,7,0,6,8,2] [9] [] t58288 = true := by
  decide +kernel
def t58287 : CertTree := (.conflictDup 6 8 8 10)
theorem t58287_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,7,8,6,9,2] [] [] t58287 = true := by
  decide +kernel
def t58286 : CertTree := (.conflictDup 4 6 7 9)
theorem t58286_ok : checkTreeNode 12 85 10 [1,3,0,0,5,9,7,8,6,0,2] [] [] t58286 = true := by
  decide +kernel
def t58285 : CertTree := (.conflictDup 3 5 7 9)
theorem t58285_ok : checkTreeNode 12 85 10 [1,3,0,9,5,0,7,8,6,0,2] [] [] t58285 = true := by
  decide +kernel
def t58284 : CertTree := (.branch false t95458 [(3,t95459),(5,t95460),(9,t95461)])
theorem t58284_ok : checkTreeNode 12 85 10 [1,3,9,0,5,0,7,8,6,0,2] [] [] t58284 = true := by
  dsimp only [t58284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95458_ok,t95459_ok,t95460_ok,t95461_ok]
  decide +kernel
def t58283 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t58283_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,7,8,6,0,2] [9] [] t58283 = true := by
  decide +kernel
def t58282 : CertTree := (.conflictDup 5 7 8 10)
theorem t58282_ok : checkTreeNode 12 85 10 [1,3,0,0,5,8,7,0,6,9,2] [] [] t58282 = true := by
  decide +kernel
def t58281 : CertTree := (.conflictDup 5 7 7 9)
theorem t58281_ok : checkTreeNode 12 85 10 [1,3,0,0,5,8,7,9,6,0,2] [] [] t58281 = true := by
  decide +kernel
def t58280 : CertTree := (.branch false t95454 [(2,t95455),(7,t95456),(9,t95457)])
theorem t58280_ok : checkTreeNode 12 85 10 [1,3,0,9,5,8,7,0,6,0,2] [] [] t58280 = true := by
  dsimp only [t58280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95454_ok,t95455_ok,t95456_ok,t95457_ok]
  decide +kernel
def t58279 : CertTree := (.conflictDup 0 3 4 6)
theorem t58279_ok : checkTreeNode 12 85 10 [1,3,9,0,5,8,7,0,6,0,2] [] [] t58279 = true := by
  decide +kernel
def t58278 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t58278_ok : checkTreeNode 12 85 10 [1,3,0,0,5,8,7,0,6,0,2] [9] [] t58278 = true := by
  decide +kernel
def t58277 : CertTree := (.branch false t95450 [(2,t95451),(5,t95452),(7,t95453)])
theorem t58277_ok : checkTreeNode 12 85 10 [1,3,0,8,5,0,7,0,6,9,2] [] [] t58277 = true := by
  dsimp only [t58277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95450_ok,t95451_ok,t95452_ok,t95453_ok]
  decide +kernel
def t58276 : CertTree := (.branch false t95446 [(2,t95447),(5,t95448),(9,t95449)])
theorem t58276_ok : checkTreeNode 12 85 10 [1,3,0,8,5,0,7,9,6,0,2] [] [] t58276 = true := by
  dsimp only [t58276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95446_ok,t95447_ok,t95448_ok,t95449_ok]
  decide +kernel
def t58275 : CertTree := (.branch false t95442 [(2,t95443),(7,t95444),(9,t95445)])
theorem t58275_ok : checkTreeNode 12 85 10 [1,3,0,8,5,9,7,0,6,0,2] [] [] t58275 = true := by
  dsimp only [t58275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95442_ok,t95443_ok,t95444_ok,t95445_ok]
  decide +kernel
def t58274 : CertTree := (.conflictDup 0 3 3 5)
theorem t58274_ok : checkTreeNode 12 85 10 [1,3,9,8,5,0,7,0,6,0,2] [] [] t58274 = true := by
  decide +kernel
def t58273 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t58273_ok : checkTreeNode 12 85 10 [1,3,0,8,5,0,7,0,6,0,2] [9] [] t58273 = true := by
  decide +kernel
def t58272 : CertTree := (.conflictDup 1 3 9 11)
theorem t58272_ok : checkTreeNode 12 85 10 [1,3,8,0,5,0,7,0,6,9,2] [] [] t58272 = true := by
  decide +kernel
def t58271 : CertTree := (.branch false t95438 [(3,t95439),(5,t95440),(9,t95441)])
theorem t58271_ok : checkTreeNode 12 85 10 [1,3,8,0,5,0,7,9,6,0,2] [] [] t58271 = true := by
  dsimp only [t58271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95438_ok,t95439_ok,t95440_ok,t95441_ok]
  decide +kernel
def t58270 : CertTree := (.branch false t95434 [(3,t95435),(7,t95436),(9,t95437)])
theorem t58270_ok : checkTreeNode 12 85 10 [1,3,8,0,5,9,7,0,6,0,2] [] [] t58270 = true := by
  dsimp only [t58270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95434_ok,t95435_ok,t95436_ok,t95437_ok]
  decide +kernel
def t58269 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t58269_ok : checkTreeNode 12 85 10 [1,3,8,9,5,0,7,0,6,0,2] [] [] t58269 = true := by
  decide +kernel
def t58268 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t58268_ok : checkTreeNode 12 85 10 [1,3,8,0,5,0,7,0,6,0,2] [9] [] t58268 = true := by
  decide +kernel
def t30988 : CertTree := (.branch false t58310 [(2,t58311),(5,t58312),(6,t58313),(7,t58314),(8,t58315)])
theorem t30988_ok : checkTreeNode 12 85 9 [1,3,0,7,5,0,0,0,0,6,2] [] [] t30988 = true := by
  dsimp only [t30988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58310_ok,t58311_ok,t58312_ok,t58313_ok,t58314_ok,t58315_ok]
  decide +kernel
def t30987 : CertTree := (.advance 9 11 t58309)
theorem t30987_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,0,8,6,7,2] [] [] t30987 = true := by
  dsimp only [t30987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58309_ok]
  decide +kernel
def t30986 : CertTree := (.advance 9 11 t58308)
theorem t30986_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,8,0,6,7,2] [] [] t30986 = true := by
  dsimp only [t30986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58308_ok]
  decide +kernel
def t30985 : CertTree := (.conflictDup 4 6 8 10)
theorem t30985_ok : checkTreeNode 12 85 9 [1,3,0,0,5,8,0,0,6,7,2] [] [] t30985 = true := by
  decide +kernel
def t30984 : CertTree := (.conflictDup 3 5 8 10)
theorem t30984_ok : checkTreeNode 12 85 9 [1,3,0,8,5,0,0,0,6,7,2] [] [] t30984 = true := by
  decide +kernel
def t30983 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t30983_ok : checkTreeNode 12 85 9 [1,3,8,0,5,0,0,0,6,7,2] [] [] t30983 = true := by
  decide +kernel
def t30982 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t30982_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,0,0,6,7,2] [8] [] t30982 = true := by
  decide +kernel
def t30981 : CertTree := (.branch false t58303 [(2,t58304),(3,t58305),(5,t58306),(6,t58307)])
theorem t30981_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,0,7,6,8,2] [] [] t30981 = true := by
  dsimp only [t30981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58303_ok,t58304_ok,t58305_ok,t58306_ok,t58307_ok]
  decide +kernel
def t30980 : CertTree := (.branch false t58298 [(2,t58299),(3,t58300),(5,t58301),(9,t58302)])
theorem t30980_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,8,7,6,0,2] [] [] t30980 = true := by
  dsimp only [t30980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58298_ok,t58299_ok,t58300_ok,t58301_ok,t58302_ok]
  decide +kernel
def t30979 : CertTree := (.conflictDup 4 6 7 9)
theorem t30979_ok : checkTreeNode 12 85 9 [1,3,0,0,5,8,0,7,6,0,2] [] [] t30979 = true := by
  decide +kernel
def t30978 : CertTree := (.conflictDup 3 5 7 9)
theorem t30978_ok : checkTreeNode 12 85 9 [1,3,0,8,5,0,0,7,6,0,2] [] [] t30978 = true := by
  decide +kernel
def t30977 : CertTree := (.branch false t58293 [(3,t58294),(5,t58295),(6,t58296),(9,t58297)])
theorem t30977_ok : checkTreeNode 12 85 9 [1,3,8,0,5,0,0,7,6,0,2] [] [] t30977 = true := by
  dsimp only [t30977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58293_ok,t58294_ok,t58295_ok,t58296_ok,t58297_ok]
  decide +kernel
def t30976 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t30976_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,0,7,6,0,2] [8] [] t30976 = true := by
  decide +kernel
def t30975 : CertTree := (.branch false t58288 [(2,t58289),(3,t58290),(5,t58291),(7,t58292)])
theorem t30975_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,7,0,6,8,2] [] [] t30975 = true := by
  dsimp only [t30975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58288_ok,t58289_ok,t58290_ok,t58291_ok,t58292_ok]
  decide +kernel
def t30974 : CertTree := (.branch false t58283 [(2,t58284),(3,t58285),(5,t58286),(9,t58287)])
theorem t30974_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,7,8,6,0,2] [] [] t30974 = true := by
  dsimp only [t30974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58283_ok,t58284_ok,t58285_ok,t58286_ok,t58287_ok]
  decide +kernel
def t30973 : CertTree := (.branch false t58278 [(2,t58279),(3,t58280),(7,t58281),(9,t58282)])
theorem t30973_ok : checkTreeNode 12 85 9 [1,3,0,0,5,8,7,0,6,0,2] [] [] t30973 = true := by
  dsimp only [t30973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58278_ok,t58279_ok,t58280_ok,t58281_ok,t58282_ok]
  decide +kernel
def t30972 : CertTree := (.branch false t58273 [(2,t58274),(5,t58275),(7,t58276),(9,t58277)])
theorem t30972_ok : checkTreeNode 12 85 9 [1,3,0,8,5,0,7,0,6,0,2] [] [] t30972 = true := by
  dsimp only [t30972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58273_ok,t58274_ok,t58275_ok,t58276_ok,t58277_ok]
  decide +kernel
def t30971 : CertTree := (.branch false t58268 [(3,t58269),(5,t58270),(7,t58271),(9,t58272)])
theorem t30971_ok : checkTreeNode 12 85 9 [1,3,8,0,5,0,7,0,6,0,2] [] [] t30971 = true := by
  dsimp only [t30971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58268_ok,t58269_ok,t58270_ok,t58271_ok,t58272_ok]
  decide +kernel
def t30970 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t30970_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,7,0,6,0,2] [8] [] t30970 = true := by
  decide +kernel
def t15521 : CertTree := (.advance 9 11 t30988)
theorem t15521_ok : checkTreeNode 12 85 8 [1,3,0,7,5,0,0,0,0,6,2] [] [] t15521 = true := by
  dsimp only [t15521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30988_ok]
  decide +kernel
def t15520 : CertTree := (.dual 2 [(1,p 0x5513c63182108),(1,p 0x113c63182108)] [])
theorem t15520_ok : checkTreeNode 12 85 8 [1,3,7,0,5,0,0,0,0,6,2] [] [] t15520 = true := by
  decide +kernel
def t15519 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t15519_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,0,0,0,6,2] [7] [] t15519 = true := by
  decide +kernel
def t15518 : CertTree := (.branch false t30982 [(2,t30983),(3,t30984),(5,t30985),(6,t30986),(7,t30987)])
theorem t15518_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,0,0,6,7,2] [] [] t15518 = true := by
  dsimp only [t15518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30982_ok,t30983_ok,t30984_ok,t30985_ok,t30986_ok,t30987_ok]
  decide +kernel
def t15517 : CertTree := (.branch false t30976 [(2,t30977),(3,t30978),(5,t30979),(6,t30980),(9,t30981)])
theorem t15517_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,0,7,6,0,2] [] [] t15517 = true := by
  dsimp only [t15517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30976_ok,t30977_ok,t30978_ok,t30979_ok,t30980_ok,t30981_ok]
  decide +kernel
def t15516 : CertTree := (.branch false t30970 [(2,t30971),(3,t30972),(5,t30973),(7,t30974),(9,t30975)])
theorem t15516_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,7,0,6,0,2] [] [] t15516 = true := by
  dsimp only [t15516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30970_ok,t30971_ok,t30972_ok,t30973_ok,t30974_ok,t30975_ok]
  decide +kernel
end Pure12L85
