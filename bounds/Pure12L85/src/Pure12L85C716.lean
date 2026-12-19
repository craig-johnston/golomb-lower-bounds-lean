import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t184599 : CertTree := (.conflictDup 5 8 8 11)
theorem t184599_ok : checkTreeNode 12 85 13 [4,1,0,6,0,10,8,3,12,7,2] [] [] t184599 = true := by
  decide +kernel
def t184598 : CertTree := (.conflictDup 3 5 5 7)
theorem t184598_ok : checkTreeNode 12 85 13 [4,1,0,6,12,10,8,3,0,7,2] [] [] t184598 = true := by
  decide +kernel
def t184597 : CertTree := (.conflictDup 2 4 5 7)
theorem t184597_ok : checkTreeNode 12 85 13 [4,1,12,6,0,10,8,3,0,7,2] [] [] t184597 = true := by
  decide +kernel
def t184596 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t184596_ok : checkTreeNode 12 85 13 [4,1,0,6,0,10,8,3,0,7,2] [12] [] t184596 = true := by
  decide +kernel
def t184595 : CertTree := (.conflictDup 5 8 8 11)
theorem t184595_ok : checkTreeNode 12 85 13 [4,1,0,6,11,8,10,3,12,7,2] [] [] t184595 = true := by
  decide +kernel
def t184594 : CertTree := (.conflictDup 1 3 6 8)
theorem t184594_ok : checkTreeNode 12 85 13 [4,1,12,6,11,8,10,3,0,7,2] [] [] t184594 = true := by
  decide +kernel
def t184593 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184593_ok : checkTreeNode 12 85 13 [4,1,0,6,11,8,10,3,0,7,2] [12] [] t184593 = true := by
  decide +kernel
def t184592 : CertTree := (.conflictDup 5 7 8 10)
theorem t184592_ok : checkTreeNode 12 85 13 [4,1,0,6,10,8,11,3,12,7,2] [] [] t184592 = true := by
  decide +kernel
def t184591 : CertTree := (.conflictDup 1 4 5 7)
theorem t184591_ok : checkTreeNode 12 85 13 [4,1,12,6,10,8,11,3,0,7,2] [] [] t184591 = true := by
  decide +kernel
def t184590 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184590_ok : checkTreeNode 12 85 13 [4,1,0,6,10,8,11,3,0,7,2] [12] [] t184590 = true := by
  decide +kernel
def t155164 : CertTree := (.branch false t184596 [(2,t184597),(4,t184598),(8,t184599)])
theorem t155164_ok : checkTreeNode 12 85 12 [4,1,0,6,0,10,8,3,0,7,2] [] [] t155164 = true := by
  dsimp only [t155164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184596_ok,t184597_ok,t184598_ok,t184599_ok]
  decide +kernel
def t155163 : CertTree := (.conflictDup 5 7 8 10)
theorem t155163_ok : checkTreeNode 12 85 12 [4,1,0,6,0,8,10,3,11,7,2] [] [] t155163 = true := by
  decide +kernel
def t155162 : CertTree := (.branch false t184593 [(2,t184594),(8,t184595)])
theorem t155162_ok : checkTreeNode 12 85 12 [4,1,0,6,11,8,10,3,0,7,2] [] [] t155162 = true := by
  dsimp only [t155162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184593_ok,t184594_ok,t184595_ok]
  decide +kernel
def t155161 : CertTree := (.conflictDup 1 4 5 7)
theorem t155161_ok : checkTreeNode 12 85 12 [4,1,11,6,0,8,10,3,0,7,2] [] [] t155161 = true := by
  decide +kernel
def t155160 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155160_ok : checkTreeNode 12 85 12 [4,1,0,6,0,8,10,3,0,7,2] [11] [] t155160 = true := by
  decide +kernel
def t155159 : CertTree := (.conflictDup 4 6 8 10)
theorem t155159_ok : checkTreeNode 12 85 12 [4,1,0,6,10,8,0,3,11,7,2] [] [] t155159 = true := by
  decide +kernel
def t155158 : CertTree := (.branch false t184590 [(2,t184591),(8,t184592)])
theorem t155158_ok : checkTreeNode 12 85 12 [4,1,0,6,10,8,11,3,0,7,2] [] [] t155158 = true := by
  dsimp only [t155158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184590_ok,t184591_ok,t184592_ok]
  decide +kernel
def t155157 : CertTree := (.conflictDup 1 4 4 6)
theorem t155157_ok : checkTreeNode 12 85 12 [4,1,11,6,10,8,0,3,0,7,2] [] [] t155157 = true := by
  decide +kernel
def t155156 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155156_ok : checkTreeNode 12 85 12 [4,1,0,6,10,8,0,3,0,7,2] [11] [] t155156 = true := by
  decide +kernel
def t155155 : CertTree := (.conflictDup 3 5 6 8)
theorem t155155_ok : checkTreeNode 12 85 12 [4,1,0,6,8,0,11,3,10,7,2] [] [] t155155 = true := by
  decide +kernel
def t155154 : CertTree := (.conflictDup 4 6 8 11)
theorem t155154_ok : checkTreeNode 12 85 12 [4,1,0,6,8,11,0,3,10,7,2] [] [] t155154 = true := by
  decide +kernel
def t155153 : CertTree := (.conflictDup 2 4 8 10)
theorem t155153_ok : checkTreeNode 12 85 12 [4,1,11,6,8,0,0,3,10,7,2] [] [] t155153 = true := by
  decide +kernel
def t155152 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t155152_ok : checkTreeNode 12 85 12 [4,1,0,6,8,0,0,3,10,7,2] [11] [] t155152 = true := by
  decide +kernel
def t155151 : CertTree := (.conflictDup 4 6 8 10)
theorem t155151_ok : checkTreeNode 12 85 12 [4,1,0,6,8,10,0,3,11,7,2] [] [] t155151 = true := by
  decide +kernel
def t155150 : CertTree := (.conflictDup 3 5 6 8)
theorem t155150_ok : checkTreeNode 12 85 12 [4,1,0,6,8,10,11,3,0,7,2] [] [] t155150 = true := by
  decide +kernel
def t155149 : CertTree := (.conflictDup 1 4 4 6)
theorem t155149_ok : checkTreeNode 12 85 12 [4,1,11,6,8,10,0,3,0,7,2] [] [] t155149 = true := by
  decide +kernel
def t155148 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155148_ok : checkTreeNode 12 85 12 [4,1,0,6,8,10,0,3,0,7,2] [11] [] t155148 = true := by
  decide +kernel
def t155147 : CertTree := (.conflictDup 5 8 8 10)
theorem t155147_ok : checkTreeNode 12 85 12 [4,1,0,6,0,7,9,3,11,8,2] [] [] t155147 = true := by
  decide +kernel
def t155146 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t155146_ok : checkTreeNode 12 85 12 [4,1,0,6,11,7,9,3,0,8,2] [] [] t155146 = true := by
  decide +kernel
def t155145 : CertTree := (.conflictDup 1 3 6 8)
theorem t155145_ok : checkTreeNode 12 85 12 [4,1,11,6,0,7,9,3,0,8,2] [] [] t155145 = true := by
  decide +kernel
def t155144 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155144_ok : checkTreeNode 12 85 12 [4,1,0,6,0,7,9,3,0,8,2] [11] [] t155144 = true := by
  decide +kernel
def t155143 : CertTree := (.conflictDup 3 6 7 10)
theorem t155143_ok : checkTreeNode 12 85 12 [4,1,0,6,9,7,0,3,11,8,2] [] [] t155143 = true := by
  decide +kernel
def t155142 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t155142_ok : checkTreeNode 12 85 12 [4,1,0,6,9,7,11,3,0,8,2] [] [] t155142 = true := by
  decide +kernel
def t155141 : CertTree := (.conflictDup 0 3 4 6)
theorem t155141_ok : checkTreeNode 12 85 12 [4,1,11,6,9,7,0,3,0,8,2] [] [] t155141 = true := by
  decide +kernel
def t155140 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155140_ok : checkTreeNode 12 85 12 [4,1,0,6,9,7,0,3,0,8,2] [11] [] t155140 = true := by
  decide +kernel
def t155139 : CertTree := (.conflictDup 3 6 7 10)
theorem t155139_ok : checkTreeNode 12 85 12 [4,1,0,6,7,9,0,3,11,8,2] [] [] t155139 = true := by
  decide +kernel
def t155138 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t155138_ok : checkTreeNode 12 85 12 [4,1,0,6,7,9,11,3,0,8,2] [] [] t155138 = true := by
  decide +kernel
def t155137 : CertTree := (.conflictDup 0 3 4 6)
theorem t155137_ok : checkTreeNode 12 85 12 [4,1,11,6,7,9,0,3,0,8,2] [] [] t155137 = true := by
  decide +kernel
def t155136 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155136_ok : checkTreeNode 12 85 12 [4,1,0,6,7,9,0,3,0,8,2] [11] [] t155136 = true := by
  decide +kernel
def t115107 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t115107_ok : checkTreeNode 12 85 11 [4,1,0,6,0,0,8,3,10,7,2] [] [] t115107 = true := by
  decide +kernel
def t115106 : CertTree := (.advance 6 8 t155164)
theorem t115106_ok : checkTreeNode 12 85 11 [4,1,0,6,0,10,8,3,0,7,2] [] [] t115106 = true := by
  dsimp only [t115106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155164_ok]
  decide +kernel
def t115105 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t115105_ok : checkTreeNode 12 85 11 [4,1,0,6,10,0,8,3,0,7,2] [] [] t115105 = true := by
  decide +kernel
def t115104 : CertTree := (.conflictDup 1 3 6 8)
theorem t115104_ok : checkTreeNode 12 85 11 [4,1,10,6,0,0,8,3,0,7,2] [] [] t115104 = true := by
  decide +kernel
def t115103 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t115103_ok : checkTreeNode 12 85 11 [4,1,0,6,0,0,8,3,0,7,2] [10] [] t115103 = true := by
  decide +kernel
def t115102 : CertTree := (.dual 5 [(1,p 0x1320e61a314824418818c2)] [])
theorem t115102_ok : checkTreeNode 12 85 11 [4,1,0,6,0,8,0,3,10,7,2] [] [] t115102 = true := by
  decide +kernel
def t115101 : CertTree := (.branch false t155160 [(2,t155161),(4,t155162),(8,t155163)])
theorem t115101_ok : checkTreeNode 12 85 11 [4,1,0,6,0,8,10,3,0,7,2] [] [] t115101 = true := by
  dsimp only [t115101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155160_ok,t155161_ok,t155162_ok,t155163_ok]
  decide +kernel
def t115100 : CertTree := (.branch false t155156 [(2,t155157),(6,t155158),(8,t155159)])
theorem t115100_ok : checkTreeNode 12 85 11 [4,1,0,6,10,8,0,3,0,7,2] [] [] t115100 = true := by
  dsimp only [t115100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155156_ok,t155157_ok,t155158_ok,t155159_ok]
  decide +kernel
def t115099 : CertTree := (.dual 3 [(1,p 0xa9294111ce61a2948)] [])
theorem t115099_ok : checkTreeNode 12 85 11 [4,1,10,6,0,8,0,3,0,7,2] [] [] t115099 = true := by
  decide +kernel
def t115098 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115098_ok : checkTreeNode 12 85 11 [4,1,0,6,0,8,0,3,0,7,2] [10] [] t115098 = true := by
  decide +kernel
def t115097 : CertTree := (.branch false t155152 [(2,t155153),(5,t155154),(6,t155155)])
theorem t115097_ok : checkTreeNode 12 85 11 [4,1,0,6,8,0,0,3,10,7,2] [] [] t115097 = true := by
  dsimp only [t115097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155152_ok,t155153_ok,t155154_ok,t155155_ok]
  decide +kernel
def t115096 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t115096_ok : checkTreeNode 12 85 11 [4,1,0,6,8,0,10,3,0,7,2] [] [] t115096 = true := by
  decide +kernel
def t115095 : CertTree := (.branch false t155148 [(2,t155149),(6,t155150),(8,t155151)])
theorem t115095_ok : checkTreeNode 12 85 11 [4,1,0,6,8,10,0,3,0,7,2] [] [] t115095 = true := by
  dsimp only [t115095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155148_ok,t155149_ok,t155150_ok,t155151_ok]
  decide +kernel
def t115094 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t115094_ok : checkTreeNode 12 85 11 [4,1,10,6,8,0,0,3,0,7,2] [] [] t115094 = true := by
  decide +kernel
def t115093 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t115093_ok : checkTreeNode 12 85 11 [4,1,0,6,8,0,0,3,0,7,2] [10] [] t115093 = true := by
  decide +kernel
def t115092 : CertTree := (.branch false t155144 [(2,t155145),(4,t155146),(8,t155147)])
theorem t115092_ok : checkTreeNode 12 85 11 [4,1,0,6,0,7,9,3,0,8,2] [] [] t115092 = true := by
  dsimp only [t115092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155144_ok,t155145_ok,t155146_ok,t155147_ok]
  decide +kernel
def t115091 : CertTree := (.branch false t155140 [(2,t155141),(6,t155142),(8,t155143)])
theorem t115091_ok : checkTreeNode 12 85 11 [4,1,0,6,9,7,0,3,0,8,2] [] [] t115091 = true := by
  dsimp only [t115091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155140_ok,t155141_ok,t155142_ok,t155143_ok]
  decide +kernel
def t115090 : CertTree := (.conflictDup 3 6 8 11)
theorem t115090_ok : checkTreeNode 12 85 11 [4,1,0,6,8,7,0,3,10,9,2] [] [] t115090 = true := by
  decide +kernel
def t115089 : CertTree := (.dual 33 [(2,p 0x172d281693894984a4a34618830c2),(1,p 0x5cb4a04a4e2c518828c2),(4,p 0x4a52)] [])
theorem t115089_ok : checkTreeNode 12 85 11 [4,1,0,6,8,7,10,3,0,9,2] [] [] t115089 = true := by
  decide +kernel
def t115088 : CertTree := (.conflictDup 1 3 9 11)
theorem t115088_ok : checkTreeNode 12 85 11 [4,1,10,6,8,7,0,3,0,9,2] [] [] t115088 = true := by
  decide +kernel
def t115087 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t115087_ok : checkTreeNode 12 85 11 [4,1,0,6,8,7,0,3,0,9,2] [10] [] t115087 = true := by
  decide +kernel
def t115086 : CertTree := (.branch false t155136 [(2,t155137),(6,t155138),(8,t155139)])
theorem t115086_ok : checkTreeNode 12 85 11 [4,1,0,6,7,9,0,3,0,8,2] [] [] t115086 = true := by
  dsimp only [t115086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155136_ok,t155137_ok,t155138_ok,t155139_ok]
  decide +kernel
def t75898 : CertTree := (.branch false t115103 [(2,t115104),(4,t115105),(5,t115106),(8,t115107)])
theorem t75898_ok : checkTreeNode 12 85 10 [4,1,0,6,0,0,8,3,0,7,2] [] [] t75898 = true := by
  dsimp only [t75898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115103_ok,t115104_ok,t115105_ok,t115106_ok,t115107_ok]
  decide +kernel
def t75897 : CertTree := (.branch false t115098 [(2,t115099),(4,t115100),(6,t115101),(8,t115102)])
theorem t75897_ok : checkTreeNode 12 85 10 [4,1,0,6,0,8,0,3,0,7,2] [] [] t75897 = true := by
  dsimp only [t75897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115098_ok,t115099_ok,t115100_ok,t115101_ok,t115102_ok]
  decide +kernel
def t75896 : CertTree := (.branch false t115093 [(2,t115094),(5,t115095),(6,t115096),(8,t115097)])
theorem t75896_ok : checkTreeNode 12 85 10 [4,1,0,6,8,0,0,3,0,7,2] [] [] t75896 = true := by
  dsimp only [t75896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115093_ok,t115094_ok,t115095_ok,t115096_ok,t115097_ok]
  decide +kernel
def t75895 : CertTree := (.dual 5 [(1,p 0x1320e61a314824418818c2),(1,p 0x294a)] [])
theorem t75895_ok : checkTreeNode 12 85 10 [4,1,0,6,0,7,0,3,9,8,2] [] [] t75895 = true := by
  decide +kernel
def t75894 : CertTree := (.advance 9 11 t115092)
theorem t75894_ok : checkTreeNode 12 85 10 [4,1,0,6,0,7,9,3,0,8,2] [] [] t75894 = true := by
  dsimp only [t75894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115092_ok]
  decide +kernel
def t75893 : CertTree := (.advance 9 11 t115091)
theorem t75893_ok : checkTreeNode 12 85 10 [4,1,0,6,9,7,0,3,0,8,2] [] [] t75893 = true := by
  dsimp only [t75893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115091_ok]
  decide +kernel
def t75892 : CertTree := (.conflictDup 1 3 9 11)
theorem t75892_ok : checkTreeNode 12 85 10 [4,1,9,6,0,7,0,3,0,8,2] [] [] t75892 = true := by
  decide +kernel
def t75891 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t75891_ok : checkTreeNode 12 85 10 [4,1,0,6,0,7,0,3,0,8,2] [9] [] t75891 = true := by
  decide +kernel
def t75890 : CertTree := (.conflictDup 6 8 9 11)
theorem t75890_ok : checkTreeNode 12 85 10 [4,1,0,6,0,7,8,3,0,9,2] [] [] t75890 = true := by
  decide +kernel
def t75889 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75889_ok : checkTreeNode 12 85 10 [4,1,0,6,0,7,8,3,9,0,2] [] [] t75889 = true := by
  decide +kernel
def t75888 : CertTree := (.conflictDup 3 5 5 7)
theorem t75888_ok : checkTreeNode 12 85 10 [4,1,0,6,9,7,8,3,0,0,2] [] [] t75888 = true := by
  decide +kernel
def t75887 : CertTree := (.conflictDup 2 4 5 7)
theorem t75887_ok : checkTreeNode 12 85 10 [4,1,9,6,0,7,8,3,0,0,2] [] [] t75887 = true := by
  decide +kernel
def t75886 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75886_ok : checkTreeNode 12 85 10 [4,1,0,6,0,7,8,3,0,0,2] [9] [] t75886 = true := by
  decide +kernel
def t75885 : CertTree := (.branch false t115087 [(2,t115088),(6,t115089),(8,t115090)])
theorem t75885_ok : checkTreeNode 12 85 10 [4,1,0,6,8,7,0,3,0,9,2] [] [] t75885 = true := by
  dsimp only [t75885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115087_ok,t115088_ok,t115089_ok,t115090_ok]
  decide +kernel
def t75884 : CertTree := (.dual 25 [(1,p 0xb96a48b520b92730939441c834618828c2),(2,p 0x5cb5245a904c839839ca2c418820c2)] [])
theorem t75884_ok : checkTreeNode 12 85 10 [4,1,0,6,8,7,0,3,9,0,2] [] [] t75884 = true := by
  decide +kernel
def t75883 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t75883_ok : checkTreeNode 12 85 10 [4,1,0,6,8,7,9,3,0,0,2] [] [] t75883 = true := by
  decide +kernel
def t75882 : CertTree := (.conflictDup 2 4 4 6)
theorem t75882_ok : checkTreeNode 12 85 10 [4,1,9,6,8,7,0,3,0,0,2] [] [] t75882 = true := by
  decide +kernel
def t75881 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t75881_ok : checkTreeNode 12 85 10 [4,1,0,6,8,7,0,3,0,0,2] [9] [] t75881 = true := by
  decide +kernel
def t75880 : CertTree := (.dual 10002 [(476,p 0x174c831439882c518828c2),(953,p 0x13446314318824418820c2),(952,p 0x318c)] [])
theorem t75880_ok : checkTreeNode 12 85 10 [4,1,0,6,7,0,0,3,9,8,2] [] [] t75880 = true := by
  decide +kernel
def t75879 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t75879_ok : checkTreeNode 12 85 10 [4,1,0,6,7,0,9,3,0,8,2] [] [] t75879 = true := by
  decide +kernel
def t75878 : CertTree := (.advance 9 11 t115086)
theorem t75878_ok : checkTreeNode 12 85 10 [4,1,0,6,7,9,0,3,0,8,2] [] [] t75878 = true := by
  dsimp only [t75878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115086_ok]
  decide +kernel
def t75877 : CertTree := (.conflictDup 1 3 9 11)
theorem t75877_ok : checkTreeNode 12 85 10 [4,1,9,6,7,0,0,3,0,8,2] [] [] t75877 = true := by
  decide +kernel
def t75876 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t75876_ok : checkTreeNode 12 85 10 [4,1,0,6,7,0,0,3,0,8,2] [9] [] t75876 = true := by
  decide +kernel
def t40937 : CertTree := (.dual 5 [(1,p 0x2679a314824418818c2),(1,p 0x79a294a)] [])
theorem t40937_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,0,3,8,7,2] [] [] t40937 = true := by
  decide +kernel
def t40936 : CertTree := (.advance 9 11 t75898)
theorem t40936_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,8,3,0,7,2] [] [] t40936 = true := by
  dsimp only [t40936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75898_ok]
  decide +kernel
def t40935 : CertTree := (.advance 9 11 t75897)
theorem t40935_ok : checkTreeNode 12 85 9 [4,1,0,6,0,8,0,3,0,7,2] [] [] t40935 = true := by
  dsimp only [t40935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75897_ok]
  decide +kernel
def t40934 : CertTree := (.advance 9 11 t75896)
theorem t40934_ok : checkTreeNode 12 85 9 [4,1,0,6,8,0,0,3,0,7,2] [] [] t40934 = true := by
  dsimp only [t40934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75896_ok]
  decide +kernel
def t40933 : CertTree := (.conflictDup 1 3 9 11)
theorem t40933_ok : checkTreeNode 12 85 9 [4,1,8,6,0,0,0,3,0,7,2] [] [] t40933 = true := by
  decide +kernel
def t40932 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t40932_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,0,3,0,7,2] [8] [] t40932 = true := by
  decide +kernel
def t40931 : CertTree := (.conflictDup 6 8 9 11)
theorem t40931_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,7,3,0,8,2] [] [] t40931 = true := by
  decide +kernel
def t40930 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t40930_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,7,3,8,0,2] [] [] t40930 = true := by
  decide +kernel
def t40929 : CertTree := (.dual 10000 [(769,p 0x175cb4a05a4e25262241482c518828c2),(321,p 0xbae525025271a294824418820c2),(192,p 0x5d325281a294824418820c2)] [])
theorem t40929_ok : checkTreeNode 12 85 9 [4,1,0,6,0,8,7,3,0,0,2] [] [] t40929 = true := by
  decide +kernel
def t40928 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t40928_ok : checkTreeNode 12 85 9 [4,1,0,6,8,0,7,3,0,0,2] [] [] t40928 = true := by
  decide +kernel
def t40927 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e45118a40a51852882942),(417,p 0x2eb96940a49c8a23148),(1250,p 0xa528318c)] [])
theorem t40927_ok : checkTreeNode 12 85 9 [4,1,8,6,0,0,7,3,0,0,2] [] [] t40927 = true := by
  decide +kernel
def t40926 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t40926_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,7,3,0,0,2] [8] [] t40926 = true := by
  decide +kernel
def t40925 : CertTree := (.branch false t75891 [(2,t75892),(4,t75893),(6,t75894),(8,t75895)])
theorem t40925_ok : checkTreeNode 12 85 9 [4,1,0,6,0,7,0,3,0,8,2] [] [] t40925 = true := by
  dsimp only [t40925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75891_ok,t75892_ok,t75893_ok,t75894_ok,t75895_ok]
  decide +kernel
def t40924 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314824418820c2)] [])
theorem t40924_ok : checkTreeNode 12 85 9 [4,1,0,6,0,7,0,3,8,0,2] [] [] t40924 = true := by
  decide +kernel
def t40923 : CertTree := (.branch false t75886 [(2,t75887),(4,t75888),(8,t75889),(9,t75890)])
theorem t40923_ok : checkTreeNode 12 85 9 [4,1,0,6,0,7,8,3,0,0,2] [] [] t40923 = true := by
  dsimp only [t40923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75886_ok,t75887_ok,t75888_ok,t75889_ok,t75890_ok]
  decide +kernel
def t40922 : CertTree := (.branch false t75881 [(2,t75882),(6,t75883),(8,t75884),(9,t75885)])
theorem t40922_ok : checkTreeNode 12 85 9 [4,1,0,6,8,7,0,3,0,0,2] [] [] t40922 = true := by
  dsimp only [t40922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75881_ok,t75882_ok,t75883_ok,t75884_ok,t75885_ok]
  decide +kernel
def t40921 : CertTree := (.dual 10000 [(89,p 0x175cb4a099273111ca40c51862883142),(804,p 0x5d72d282641cc3c62902946),(357,p 0x2eb92941120e61a2948),(625,p 0xb9694911ce61a2948),(357,p 0xb9294911ce61a2948)] [])
theorem t40921_ok : checkTreeNode 12 85 9 [4,1,8,6,0,7,0,3,0,0,2] [] [] t40921 = true := by
  decide +kernel
def t40920 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t40920_ok : checkTreeNode 12 85 9 [4,1,0,6,0,7,0,3,0,0,2] [8] [] t40920 = true := by
  decide +kernel
def t40919 : CertTree := (.branch false t75876 [(2,t75877),(5,t75878),(6,t75879),(8,t75880)])
theorem t40919_ok : checkTreeNode 12 85 9 [4,1,0,6,7,0,0,3,0,8,2] [] [] t40919 = true := by
  dsimp only [t40919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75876_ok,t75877_ok,t75878_ok,t75879_ok,t75880_ok]
  decide +kernel
def t40918 : CertTree := (.dual 10003 [(71,p 0x172d4916a4174c9314418834618828c2),(358,p 0x172d4916a4174c831439882c518828c2),(857,p 0x172d4916a41344731431882c418820c2),(714,p 0xb528318c)] [])
theorem t40918_ok : checkTreeNode 12 85 9 [4,1,0,6,7,0,0,3,8,0,2] [] [] t40918 = true := by
  decide +kernel
def t40917 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t40917_ok : checkTreeNode 12 85 9 [4,1,0,6,7,0,8,3,0,0,2] [] [] t40917 = true := by
  decide +kernel
def t40916 : CertTree := (.dual 10002 [(526,p 0x175cb4a0b92730839441c834618828c2),(527,p 0xbae5a504c839841ca2c518820c2),(1052,p 0x2a4a52)] [])
theorem t40916_ok : checkTreeNode 12 85 9 [4,1,0,6,7,8,0,3,0,0,2] [] [] t40916 = true := by
  decide +kernel
def t40915 : CertTree := (.conflictDup 0 3 3 5)
theorem t40915_ok : checkTreeNode 12 85 9 [4,1,8,6,7,0,0,3,0,0,2] [] [] t40915 = true := by
  decide +kernel
def t40914 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t40914_ok : checkTreeNode 12 85 9 [4,1,0,6,7,0,0,3,0,0,2] [8] [] t40914 = true := by
  decide +kernel
def t20103 : CertTree := (.branch false t40932 [(2,t40933),(4,t40934),(5,t40935),(6,t40936),(8,t40937)])
theorem t20103_ok : checkTreeNode 12 85 8 [4,1,0,6,0,0,0,3,0,7,2] [] [] t20103 = true := by
  dsimp only [t20103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40932_ok,t40933_ok,t40934_ok,t40935_ok,t40936_ok,t40937_ok]
  decide +kernel
def t20102 : CertTree := (.dual 10003 [(385,p 0x2e5a922d482e9a2414834618828c2),(961,p 0x2e5a922d482689a314824418820c2),(577,p 0x2d4a1e6962948)] [])
theorem t20102_ok : checkTreeNode 12 85 8 [4,1,0,6,0,0,0,3,7,0,2] [] [] t20102 = true := by
  decide +kernel
def t20101 : CertTree := (.branch false t40926 [(2,t40927),(4,t40928),(5,t40929),(8,t40930),(9,t40931)])
theorem t20101_ok : checkTreeNode 12 85 8 [4,1,0,6,0,0,7,3,0,0,2] [] [] t20101 = true := by
  dsimp only [t20101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40926_ok,t40927_ok,t40928_ok,t40929_ok,t40930_ok,t40931_ok]
  decide +kernel
def t20100 : CertTree := (.branch false t40920 [(2,t40921),(4,t40922),(6,t40923),(8,t40924),(9,t40925)])
theorem t20100_ok : checkTreeNode 12 85 8 [4,1,0,6,0,7,0,3,0,0,2] [] [] t20100 = true := by
  dsimp only [t20100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40920_ok,t40921_ok,t40922_ok,t40923_ok,t40924_ok,t40925_ok]
  decide +kernel
def t20099 : CertTree := (.branch false t40914 [(2,t40915),(5,t40916),(6,t40917),(8,t40918),(9,t40919)])
theorem t20099_ok : checkTreeNode 12 85 8 [4,1,0,6,7,0,0,3,0,0,2] [] [] t20099 = true := by
  dsimp only [t20099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40914_ok,t40915_ok,t40916_ok,t40917_ok,t40918_ok,t40919_ok]
  decide +kernel
def t20098 : CertTree := (.dual 48 [(2,p 0x2eb9694174d11ca40c51852882942),(1,p 0xbae5a504d13c62902946),(2,p 0x5d72d282289e3148),(3,p 0x172d292279a2948),(1,p 0xb52879a294a)] [])
theorem t20098_ok : checkTreeNode 12 85 8 [4,1,7,6,0,0,0,3,0,0,2] [] [] t20098 = true := by
  decide +kernel
def t20097 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t20097_ok : checkTreeNode 12 85 8 [4,1,0,6,0,0,0,3,0,0,2] [7] [] t20097 = true := by
  decide +kernel
def t9151 : CertTree := (.branch false t20097 [(2,t20098),(4,t20099),(5,t20100),(6,t20101),(8,t20102),(9,t20103)])
theorem t9151_ok : checkTreeNode 12 85 7 [4,1,0,6,0,0,0,3,0,0,2] [] [] t9151 = true := by
  dsimp only [t9151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20097_ok,t20098_ok,t20099_ok,t20100_ok,t20101_ok,t20102_ok,t20103_ok]
  decide +kernel
end Pure12L85
