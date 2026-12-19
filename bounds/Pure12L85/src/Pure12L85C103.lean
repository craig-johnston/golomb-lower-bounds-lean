import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t200749 : CertTree := (.conflictDup 0 3 7 9)
theorem t200749_ok : checkTreeNode 12 85 14 [5,1,10,0,8,4,0,3,13,7,2] [] [] t200749 = true := by
  decide +kernel
def t200748 : CertTree := (.conflictDup 0 3 6 8)
theorem t200748_ok : checkTreeNode 12 85 14 [5,1,10,0,8,4,13,3,0,7,2] [] [] t200748 = true := by
  decide +kernel
def t200747 : CertTree := (.dual 8 [(1,p 0x2e5a504c939841ca)] [])
theorem t200747_ok : checkTreeNode 12 85 14 [5,1,10,13,8,4,0,3,0,7,2] [] [] t200747 = true := by
  decide +kernel
def t200746 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t200746_ok : checkTreeNode 12 85 14 [5,1,10,0,8,4,0,3,0,7,2] [13] [] t200746 = true := by
  decide +kernel
def t184765 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t184765_ok : checkTreeNode 12 85 13 [5,1,0,4,0,9,7,12,3,8,2] [] [] t184765 = true := by
  decide +kernel
def t184764 : CertTree := (.conflictDup 3 5 5 7)
theorem t184764_ok : checkTreeNode 12 85 13 [5,1,0,4,12,9,7,0,3,8,2] [] [] t184764 = true := by
  decide +kernel
def t184763 : CertTree := (.conflictDup 1 3 8 11)
theorem t184763_ok : checkTreeNode 12 85 13 [5,1,12,4,0,9,7,0,3,8,2] [] [] t184763 = true := by
  decide +kernel
def t184762 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184762_ok : checkTreeNode 12 85 13 [5,1,0,4,0,9,7,0,3,8,2] [12] [] t184762 = true := by
  decide +kernel
def t184761 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t184761_ok : checkTreeNode 12 85 13 [5,1,0,4,0,7,9,12,3,8,2] [] [] t184761 = true := by
  decide +kernel
def t184760 : CertTree := (.conflictDup 3 5 5 7)
theorem t184760_ok : checkTreeNode 12 85 13 [5,1,0,4,12,7,9,0,3,8,2] [] [] t184760 = true := by
  decide +kernel
def t184759 : CertTree := (.conflictDup 1 3 8 11)
theorem t184759_ok : checkTreeNode 12 85 13 [5,1,12,4,0,7,9,0,3,8,2] [] [] t184759 = true := by
  decide +kernel
def t184758 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184758_ok : checkTreeNode 12 85 13 [5,1,0,4,0,7,9,0,3,8,2] [12] [] t184758 = true := by
  decide +kernel
def t184715 : CertTree := (.branch false t200746 [(3,t200747),(6,t200748),(8,t200749)])
theorem t184715_ok : checkTreeNode 12 85 13 [5,1,10,0,8,4,0,3,0,7,2] [] [] t184715 = true := by
  dsimp only [t184715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200746_ok,t200747_ok,t200748_ok,t200749_ok]
  decide +kernel
def t155379 : CertTree := (.branch false t184762 [(2,t184763),(4,t184764),(7,t184765)])
theorem t155379_ok : checkTreeNode 12 85 12 [5,1,0,4,0,9,7,0,3,8,2] [] [] t155379 = true := by
  dsimp only [t155379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184762_ok,t184763_ok,t184764_ok,t184765_ok]
  decide +kernel
def t155378 : CertTree := (.branch false t184758 [(2,t184759),(4,t184760),(7,t184761)])
theorem t155378_ok : checkTreeNode 12 85 12 [5,1,0,4,0,7,9,0,3,8,2] [] [] t155378 = true := by
  dsimp only [t155378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184758_ok,t184759_ok,t184760_ok,t184761_ok]
  decide +kernel
def t155353 : CertTree := (.conflictDup 3 5 8 10)
theorem t155353_ok : checkTreeNode 12 85 12 [5,1,0,10,8,4,0,3,11,7,2] [] [] t155353 = true := by
  decide +kernel
def t155352 : CertTree := (.conflictDup 3 5 5 8)
theorem t155352_ok : checkTreeNode 12 85 12 [5,1,0,10,8,4,11,3,0,7,2] [] [] t155352 = true := by
  decide +kernel
def t155351 : CertTree := (.conflictDup 1 3 4 6)
theorem t155351_ok : checkTreeNode 12 85 12 [5,1,11,10,8,4,0,3,0,7,2] [] [] t155351 = true := by
  decide +kernel
def t155350 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155350_ok : checkTreeNode 12 85 12 [5,1,0,10,8,4,0,3,0,7,2] [11] [] t155350 = true := by
  decide +kernel
def t155349 : CertTree := (.advance 4 6 t184715)
theorem t155349_ok : checkTreeNode 12 85 12 [5,1,10,0,8,4,0,3,0,7,2] [] [] t155349 = true := by
  dsimp only [t155349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184715_ok]
  decide +kernel
def t115377 : CertTree := (.advance 8 10 t155379)
theorem t115377_ok : checkTreeNode 12 85 11 [5,1,0,4,0,9,7,0,3,8,2] [] [] t115377 = true := by
  dsimp only [t115377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155379_ok]
  decide +kernel
def t115376 : CertTree := (.advance 8 10 t155378)
theorem t115376_ok : checkTreeNode 12 85 11 [5,1,0,4,0,7,9,0,3,8,2] [] [] t115376 = true := by
  dsimp only [t115376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155378_ok]
  decide +kernel
def t115231 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t115231_ok : checkTreeNode 12 85 11 [5,1,0,0,8,4,0,3,10,7,2] [] [] t115231 = true := by
  decide +kernel
def t115230 : CertTree := (.dual 10001 [(645,p 0x5cb4a05a4e292612929134618828c2),(323,p 0x172d2812938d24418818c2),(645,p 0xe18c4)] [])
theorem t115230_ok : checkTreeNode 12 85 11 [5,1,0,0,8,4,10,3,0,7,2] [] [] t115230 = true := by
  decide +kernel
def t115229 : CertTree := (.branch false t155350 [(2,t155351),(6,t155352),(8,t155353)])
theorem t115229_ok : checkTreeNode 12 85 11 [5,1,0,10,8,4,0,3,0,7,2] [] [] t115229 = true := by
  dsimp only [t115229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155350_ok,t155351_ok,t155352_ok,t155353_ok]
  decide +kernel
def t115228 : CertTree := (.advance 1 3 t155349)
theorem t115228_ok : checkTreeNode 12 85 11 [5,1,10,0,8,4,0,3,0,7,2] [] [] t115228 = true := by
  dsimp only [t115228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155349_ok]
  decide +kernel
def t115227 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t115227_ok : checkTreeNode 12 85 11 [5,1,0,0,8,4,0,3,0,7,2] [10] [] t115227 = true := by
  decide +kernel
def t76171 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t76171_ok : checkTreeNode 12 85 10 [5,1,0,0,4,0,7,9,3,8,2] [] [] t76171 = true := by
  decide +kernel
def t76170 : CertTree := (.conflictDup 4 6 8 11)
theorem t76170_ok : checkTreeNode 12 85 10 [5,1,0,0,4,9,7,0,3,8,2] [] [] t76170 = true := by
  decide +kernel
def t76169 : CertTree := (.conflictDup 3 5 8 11)
theorem t76169_ok : checkTreeNode 12 85 10 [5,1,0,9,4,0,7,0,3,8,2] [] [] t76169 = true := by
  decide +kernel
def t76168 : CertTree := (.conflictDup 1 3 9 11)
theorem t76168_ok : checkTreeNode 12 85 10 [5,1,9,0,4,0,7,0,3,8,2] [] [] t76168 = true := by
  decide +kernel
def t76167 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t76167_ok : checkTreeNode 12 85 10 [5,1,0,0,4,0,7,0,3,8,2] [9] [] t76167 = true := by
  decide +kernel
def t76166 : CertTree := (.conflictDup 3 5 8 10)
theorem t76166_ok : checkTreeNode 12 85 10 [5,1,0,8,4,0,7,0,3,9,2] [] [] t76166 = true := by
  decide +kernel
def t76165 : CertTree := (.conflictDup 3 5 7 9)
theorem t76165_ok : checkTreeNode 12 85 10 [5,1,0,8,4,0,7,9,3,0,2] [] [] t76165 = true := by
  decide +kernel
def t76164 : CertTree := (.dual 10003 [(93,p 0x5cb524b9683894184a0a34518828c2),(561,p 0x5cb524b968389418420a34518828c2),(94,p 0x5cb524b968389418420a2c518828c2),(841,p 0x5cb5244a101c318818c2),(93,p 0x5cb52418c6),(94,p 0x2e5292)] [])
theorem t76164_ok : checkTreeNode 12 85 10 [5,1,0,8,4,9,7,0,3,0,2] [] [] t76164 = true := by
  decide +kernel
def t76163 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t76163_ok : checkTreeNode 12 85 10 [5,1,9,8,4,0,7,0,3,0,2] [] [] t76163 = true := by
  decide +kernel
def t76162 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t76162_ok : checkTreeNode 12 85 10 [5,1,0,8,4,0,7,0,3,0,2] [9] [] t76162 = true := by
  decide +kernel
def t76161 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t76161_ok : checkTreeNode 12 85 10 [5,1,0,4,0,0,7,9,3,8,2] [] [] t76161 = true := by
  decide +kernel
def t76160 : CertTree := (.advance 9 11 t115377)
theorem t76160_ok : checkTreeNode 12 85 10 [5,1,0,4,0,9,7,0,3,8,2] [] [] t76160 = true := by
  dsimp only [t76160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115377_ok]
  decide +kernel
def t76159 : CertTree := (.conflictDup 3 5 8 11)
theorem t76159_ok : checkTreeNode 12 85 10 [5,1,0,4,9,0,7,0,3,8,2] [] [] t76159 = true := by
  decide +kernel
def t76158 : CertTree := (.conflictDup 1 3 9 11)
theorem t76158_ok : checkTreeNode 12 85 10 [5,1,9,4,0,0,7,0,3,8,2] [] [] t76158 = true := by
  decide +kernel
def t76157 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t76157_ok : checkTreeNode 12 85 10 [5,1,0,4,0,0,7,0,3,8,2] [9] [] t76157 = true := by
  decide +kernel
def t76156 : CertTree := (.dual 5 [(1,p 0x1320e61a314824418818c2),(1,p 0x294a)] [])
theorem t76156_ok : checkTreeNode 12 85 10 [5,1,0,4,0,7,0,9,3,8,2] [] [] t76156 = true := by
  decide +kernel
def t76155 : CertTree := (.advance 9 11 t115376)
theorem t76155_ok : checkTreeNode 12 85 10 [5,1,0,4,0,7,9,0,3,8,2] [] [] t76155 = true := by
  dsimp only [t76155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115376_ok]
  decide +kernel
def t76154 : CertTree := (.conflictDup 3 5 8 11)
theorem t76154_ok : checkTreeNode 12 85 10 [5,1,0,4,9,7,0,0,3,8,2] [] [] t76154 = true := by
  decide +kernel
def t76153 : CertTree := (.conflictDup 1 3 9 11)
theorem t76153_ok : checkTreeNode 12 85 10 [5,1,9,4,0,7,0,0,3,8,2] [] [] t76153 = true := by
  decide +kernel
def t76152 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t76152_ok : checkTreeNode 12 85 10 [5,1,0,4,0,7,0,0,3,8,2] [9] [] t76152 = true := by
  decide +kernel
def t75991 : CertTree := (.branch false t115227 [(2,t115228),(3,t115229),(6,t115230),(8,t115231)])
theorem t75991_ok : checkTreeNode 12 85 10 [5,1,0,0,8,4,0,3,0,7,2] [] [] t75991 = true := by
  dsimp only [t75991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115227_ok,t115228_ok,t115229_ok,t115230_ok,t115231_ok]
  decide +kernel
def t75990 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t75990_ok : checkTreeNode 12 85 10 [5,1,0,0,7,4,0,3,9,8,2] [] [] t75990 = true := by
  decide +kernel
def t75989 : CertTree := (.dual 9998 [(714,p 0x2e5a502d2712930f24418820c2),(2857,p 0x94a448e18c4),(2143,p 0x2108)] [])
theorem t75989_ok : checkTreeNode 12 85 10 [5,1,0,0,7,4,9,3,0,8,2] [] [] t75989 = true := by
  decide +kernel
def t75988 : CertTree := (.dual 9997 [(833,p 0x5cb4a0b92730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t75988_ok : checkTreeNode 12 85 10 [5,1,0,9,7,4,0,3,0,8,2] [] [] t75988 = true := by
  decide +kernel
def t75987 : CertTree := (.conflictDup 1 3 9 11)
theorem t75987_ok : checkTreeNode 12 85 10 [5,1,9,0,7,4,0,3,0,8,2] [] [] t75987 = true := by
  decide +kernel
def t75986 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t75986_ok : checkTreeNode 12 85 10 [5,1,0,0,7,4,0,3,0,8,2] [9] [] t75986 = true := by
  decide +kernel
def t41092 : CertTree := (.branch false t76167 [(2,t76168),(3,t76169),(5,t76170),(7,t76171)])
theorem t41092_ok : checkTreeNode 12 85 9 [5,1,0,0,4,0,7,0,3,8,2] [] [] t41092 = true := by
  dsimp only [t41092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76167_ok,t76168_ok,t76169_ok,t76170_ok,t76171_ok]
  decide +kernel
def t41091 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t41091_ok : checkTreeNode 12 85 9 [5,1,0,0,4,0,7,8,3,0,2] [] [] t41091 = true := by
  decide +kernel
def t41090 : CertTree := (.dual 10000 [(588,p 0x172d492e5a0e290612828f34618828c2),(588,p 0x172d4912840d1c318818c2),(589,p 0x172d4912840b1c318818c2)] [])
theorem t41090_ok : checkTreeNode 12 85 9 [5,1,0,0,4,8,7,0,3,0,2] [] [] t41090 = true := by
  decide +kernel
def t41089 : CertTree := (.branch false t76162 [(2,t76163),(5,t76164),(7,t76165),(9,t76166)])
theorem t41089_ok : checkTreeNode 12 85 9 [5,1,0,8,4,0,7,0,3,0,2] [] [] t41089 = true := by
  dsimp only [t41089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76162_ok,t76163_ok,t76164_ok,t76165_ok,t76166_ok]
  decide +kernel
def t41088 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a2c420c2104)] [])
theorem t41088_ok : checkTreeNode 12 85 9 [5,1,8,0,4,0,7,0,3,0,2] [] [] t41088 = true := by
  decide +kernel
def t41087 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t41087_ok : checkTreeNode 12 85 9 [5,1,0,0,4,0,7,0,3,0,2] [8] [] t41087 = true := by
  decide +kernel
def t41086 : CertTree := (.branch false t76157 [(2,t76158),(4,t76159),(5,t76160),(7,t76161)])
theorem t41086_ok : checkTreeNode 12 85 9 [5,1,0,4,0,0,7,0,3,8,2] [] [] t41086 = true := by
  dsimp only [t41086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76157_ok,t76158_ok,t76159_ok,t76160_ok,t76161_ok]
  decide +kernel
def t41085 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t41085_ok : checkTreeNode 12 85 9 [5,1,0,4,0,0,7,8,3,0,2] [] [] t41085 = true := by
  decide +kernel
def t41084 : CertTree := (.dual 8 [(1,p 0x172d492e4a0e25061e39482c518820c2)] [])
theorem t41084_ok : checkTreeNode 12 85 9 [5,1,0,4,0,8,7,0,3,0,2] [] [] t41084 = true := by
  decide +kernel
def t41083 : CertTree := (.dual 25 [(1,p 0x172d492e5a0e4c831439882c518828c2),(2,p 0x172d492e4a0e44731439882c518820c2),(2,p 0xb528318c)] [])
theorem t41083_ok : checkTreeNode 12 85 9 [5,1,0,4,8,0,7,0,3,0,2] [] [] t41083 = true := by
  decide +kernel
def t41082 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t41082_ok : checkTreeNode 12 85 9 [5,1,8,4,0,0,7,0,3,0,2] [] [] t41082 = true := by
  decide +kernel
def t41081 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t41081_ok : checkTreeNode 12 85 9 [5,1,0,4,0,0,7,0,3,0,2] [8] [] t41081 = true := by
  decide +kernel
def t41080 : CertTree := (.branch false t76152 [(2,t76153),(4,t76154),(6,t76155),(7,t76156)])
theorem t41080_ok : checkTreeNode 12 85 9 [5,1,0,4,0,7,0,0,3,8,2] [] [] t41080 = true := by
  dsimp only [t41080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76152_ok,t76153_ok,t76154_ok,t76155_ok,t76156_ok]
  decide +kernel
def t41079 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e61e39482c518820c2)] [])
theorem t41079_ok : checkTreeNode 12 85 9 [5,1,0,4,0,7,0,8,3,0,2] [] [] t41079 = true := by
  decide +kernel
def t41078 : CertTree := (.dual 8 [(1,p 0x172d492e4a0e25061e39482c518820c2)] [])
theorem t41078_ok : checkTreeNode 12 85 9 [5,1,0,4,0,7,8,0,3,0,2] [] [] t41078 = true := by
  decide +kernel
def t41077 : CertTree := (.dual 9998 [(526,p 0x172d492eb92730939439c834618828c2),(263,p 0x172d492e98e730739439c82c518820c2),(1053,p 0x2e5a924cf1ce60e18c4)] [])
theorem t41077_ok : checkTreeNode 12 85 9 [5,1,0,4,8,7,0,0,3,0,2] [] [] t41077 = true := by
  decide +kernel
def t41076 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t41076_ok : checkTreeNode 12 85 9 [5,1,8,4,0,7,0,0,3,0,2] [] [] t41076 = true := by
  decide +kernel
def t41075 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t41075_ok : checkTreeNode 12 85 9 [5,1,0,4,0,7,0,0,3,0,2] [8] [] t41075 = true := by
  decide +kernel
def t41002 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] [])
theorem t41002_ok : checkTreeNode 12 85 9 [5,1,0,0,0,4,0,3,8,7,2] [] [] t41002 = true := by
  decide +kernel
def t41001 : CertTree := (.dual 10003 [(1429,p 0x5cb4a04a4e44d24418820c2),(714,p 0x1648e18c4),(714,p 0x162108)] [])
theorem t41001_ok : checkTreeNode 12 85 9 [5,1,0,0,0,4,8,3,0,7,2] [] [] t41001 = true := by
  decide +kernel
def t41000 : CertTree := (.advance 9 11 t75991)
theorem t41000_ok : checkTreeNode 12 85 9 [5,1,0,0,8,4,0,3,0,7,2] [] [] t41000 = true := by
  dsimp only [t41000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75991_ok]
  decide +kernel
def t40999 : CertTree := (.dual 10003 [(417,p 0xb9694172ce622414834618830c2),(833,p 0xb96941120e61e314824418820c2)] [])
theorem t40999_ok : checkTreeNode 12 85 9 [5,1,0,8,0,4,0,3,0,7,2] [] [] t40999 = true := by
  decide +kernel
def t40998 : CertTree := (.conflictDup 1 3 9 11)
theorem t40998_ok : checkTreeNode 12 85 9 [5,1,8,0,0,4,0,3,0,7,2] [] [] t40998 = true := by
  decide +kernel
def t40997 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t40997_ok : checkTreeNode 12 85 9 [5,1,0,0,0,4,0,3,0,7,2] [8] [] t40997 = true := by
  decide +kernel
def t40996 : CertTree := (.branch false t75986 [(2,t75987),(3,t75988),(6,t75989),(8,t75990)])
theorem t40996_ok : checkTreeNode 12 85 9 [5,1,0,0,7,4,0,3,0,8,2] [] [] t40996 = true := by
  dsimp only [t40996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75986_ok,t75987_ok,t75988_ok,t75989_ok,t75990_ok]
  decide +kernel
def t40995 : CertTree := (.conflictDup 4 6 7 9)
theorem t40995_ok : checkTreeNode 12 85 9 [5,1,0,0,7,4,0,3,8,0,2] [] [] t40995 = true := by
  decide +kernel
def t40994 : CertTree := (.conflictDup 4 6 6 8)
theorem t40994_ok : checkTreeNode 12 85 9 [5,1,0,0,7,4,8,3,0,0,2] [] [] t40994 = true := by
  decide +kernel
def t40993 : CertTree := (.dual 10002 [(526,p 0x175cb4a0b92730839441c834618828c2),(527,p 0xbae5a504c839841ca2c518820c2),(1052,p 0x2a4a52)] [])
theorem t40993_ok : checkTreeNode 12 85 9 [5,1,0,8,7,4,0,3,0,0,2] [] [] t40993 = true := by
  decide +kernel
def t40992 : CertTree := (.dual 16 [(1,p 0x175cb4a0992730839468c41862082902),(3,p 0x2e992940839c2108),(2,p 0xb92948739c2108)] [])
theorem t40992_ok : checkTreeNode 12 85 9 [5,1,8,0,7,4,0,3,0,0,2] [] [] t40992 = true := by
  decide +kernel
def t40991 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t40991_ok : checkTreeNode 12 85 9 [5,1,0,0,7,4,0,3,0,0,2] [8] [] t40991 = true := by
  decide +kernel
def t20180 : CertTree := (.dual 2 [(1,p 0x4cf34631458e18c4)] [])
theorem t20180_ok : checkTreeNode 12 85 8 [5,1,0,0,4,0,0,0,3,7,2] [] [] t20180 = true := by
  decide +kernel
def t20179 : CertTree := (.dual 10003 [(556,p 0x2e5a922d482698e628d2c518820c2),(833,p 0x2e5a922d482688e628d24418818c2),(278,p 0x2e5a922d482678c628d24418818c2)] [])
theorem t20179_ok : checkTreeNode 12 85 8 [5,1,0,0,4,0,0,7,3,0,2] [] [] t20179 = true := by
  decide +kernel
def t20178 : CertTree := (.branch false t41087 [(2,t41088),(3,t41089),(5,t41090),(7,t41091),(9,t41092)])
theorem t20178_ok : checkTreeNode 12 85 8 [5,1,0,0,4,0,7,0,3,0,2] [] [] t20178 = true := by
  dsimp only [t20178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41087_ok,t41088_ok,t41089_ok,t41090_ok,t41091_ok,t41092_ok]
  decide +kernel
def t20177 : CertTree := (.dual 16 [(1,p 0x2e5a925d724e612728f34618828c2),(1,p 0x172d492678e730b1c318818c2),(1,p 0xb96a4933c739858e18c4)] [])
theorem t20177_ok : checkTreeNode 12 85 8 [5,1,0,0,4,7,0,0,3,0,2] [] [] t20177 = true := by
  decide +kernel
def t20176 : CertTree := (.dual 10002 [(667,p 0x2e5a925d74c8314398834518828c2),(333,p 0x2e5a925d33c731439882c518820c2),(333,p 0xb96a4933cd18c50e18c4),(334,p 0x5cb52479a318a)] [])
theorem t20176_ok : checkTreeNode 12 85 8 [5,1,0,7,4,0,0,0,3,0,2] [] [] t20176 = true := by
  decide +kernel
def t20175 : CertTree := (.dual 10001 [(357,p 0x2e5a925d34c831468a41852082902),(357,p 0x2e5a925d344731468a41852082902),(715,p 0x172d492699e398a2c420c2104),(714,p 0x2e5a924cf3c63142108)] [])
theorem t20175_ok : checkTreeNode 12 85 8 [5,1,7,0,4,0,0,0,3,0,2] [] [] t20175 = true := by
  decide +kernel
def t20174 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t20174_ok : checkTreeNode 12 85 8 [5,1,0,0,4,0,0,0,3,0,2] [7] [] t20174 = true := by
  decide +kernel
def t20173 : CertTree := (.dual 10002 [(1667,p 0xba679e314824418820c2),(833,p 0x1e6962948),(833,p 0x1e318c)] [])
theorem t20173_ok : checkTreeNode 12 85 8 [5,1,0,4,0,0,0,0,3,7,2] [] [] t20173 = true := by
  decide +kernel
def t20172 : CertTree := (.dual 10003 [(385,p 0x2e5a922d482e9a2414834618828c2),(961,p 0x2e5a922d482689a314824418820c2),(577,p 0x2d4a1e6962948)] [])
theorem t20172_ok : checkTreeNode 12 85 8 [5,1,0,4,0,0,0,7,3,0,2] [] [] t20172 = true := by
  decide +kernel
def t20171 : CertTree := (.branch false t41081 [(2,t41082),(4,t41083),(5,t41084),(7,t41085),(9,t41086)])
theorem t20171_ok : checkTreeNode 12 85 8 [5,1,0,4,0,0,7,0,3,0,2] [] [] t20171 = true := by
  dsimp only [t20171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41081_ok,t41082_ok,t41083_ok,t41084_ok,t41085_ok,t41086_ok]
  decide +kernel
def t20170 : CertTree := (.branch false t41075 [(2,t41076),(4,t41077),(6,t41078),(7,t41079),(9,t41080)])
theorem t20170_ok : checkTreeNode 12 85 8 [5,1,0,4,0,7,0,0,3,0,2] [] [] t20170 = true := by
  dsimp only [t20170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41075_ok,t41076_ok,t41077_ok,t41078_ok,t41079_ok,t41080_ok]
  decide +kernel
def t20169 : CertTree := (.dual 10000 [(536,p 0x2e5a925d74c8314398834518828c2),(535,p 0x2e5a925d33c731439882c518820c2),(179,p 0x172d492679a318a18c40e18c4),(179,p 0x172d492279a318a),(357,p 0xb52889e318c),(178,p 0x2d4a1e318c)] [])
theorem t20169_ok : checkTreeNode 12 85 8 [5,1,0,4,7,0,0,0,3,0,2] [] [] t20169 = true := by
  decide +kernel
def t20168 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t20168_ok : checkTreeNode 12 85 8 [5,1,7,4,0,0,0,0,3,0,2] [] [] t20168 = true := by
  decide +kernel
def t20167 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t20167_ok : checkTreeNode 12 85 8 [5,1,0,4,0,0,0,0,3,0,2] [7] [] t20167 = true := by
  decide +kernel
def t20138 : CertTree := (.branch false t40997 [(2,t40998),(3,t40999),(4,t41000),(6,t41001),(8,t41002)])
theorem t20138_ok : checkTreeNode 12 85 8 [5,1,0,0,0,4,0,3,0,7,2] [] [] t20138 = true := by
  dsimp only [t20138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40997_ok,t40998_ok,t40999_ok,t41000_ok,t41001_ok,t41002_ok]
  decide +kernel
def t20137 : CertTree := (.dual 9998 [(333,p 0x2e5a922d482e59cc4cf34618830c2),(500,p 0x2e5a922d482241cc3cd24418820c2),(500,p 0x2e5a922d482241cc3cd24418818c2),(167,p 0x172d491e39cc3491c318818c2)] [])
theorem t20137_ok : checkTreeNode 12 85 8 [5,1,0,0,0,4,0,3,7,0,2] [] [] t20137 = true := by
  decide +kernel
def t20136 : CertTree := (.dual 9998 [(526,p 0x2eb96940b49c5a4c45134618828c2),(263,p 0x2eb96940949c4a4c44d24418820c2),(702,p 0xba64a503491c318818c2),(176,p 0x2e4a522c91c318818c2),(701,p 0xb5282108)] [])
theorem t20136_ok : checkTreeNode 12 85 8 [5,1,0,0,0,4,7,3,0,0,2] [] [] t20136 = true := by
  decide +kernel
def t20135 : CertTree := (.branch false t40991 [(2,t40992),(3,t40993),(6,t40994),(8,t40995),(9,t40996)])
theorem t20135_ok : checkTreeNode 12 85 8 [5,1,0,0,7,4,0,3,0,0,2] [] [] t20135 = true := by
  dsimp only [t20135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40991_ok,t40992_ok,t40993_ok,t40994_ok,t40995_ok,t40996_ok]
  decide +kernel
def t20134 : CertTree := (.dual 10003 [(208,p 0x2eb96941728e622414834618830c2),(209,p 0x2eb96941524e622414834618830c2),(833,p 0x2eb96941320e61e314824418820c2)] [])
theorem t20134_ok : checkTreeNode 12 85 8 [5,1,0,7,0,4,0,3,0,0,2] [] [] t20134 = true := by
  decide +kernel
def t20133 : CertTree := (.dual 10001 [(417,p 0x2eb96941324e62268c41862082102),(833,p 0x2eb96941120e61e68841842082102),(833,p 0x2e99294111ce61a2108),(834,p 0x5294)] [])
theorem t20133_ok : checkTreeNode 12 85 8 [5,1,7,0,0,4,0,3,0,0,2] [] [] t20133 = true := by
  decide +kernel
def t20132 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t20132_ok : checkTreeNode 12 85 8 [5,1,0,0,0,4,0,3,0,0,2] [7] [] t20132 = true := by
  decide +kernel
def t9168 : CertTree := (.branch false t20174 [(2,t20175),(3,t20176),(5,t20177),(6,t20178),(7,t20179),(9,t20180)])
theorem t9168_ok : checkTreeNode 12 85 7 [5,1,0,0,4,0,0,0,3,0,2] [] [] t9168 = true := by
  dsimp only [t9168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20174_ok,t20175_ok,t20176_ok,t20177_ok,t20178_ok,t20179_ok,t20180_ok]
  decide +kernel
def t9167 : CertTree := (.branch false t20167 [(2,t20168),(4,t20169),(5,t20170),(6,t20171),(7,t20172),(9,t20173)])
theorem t9167_ok : checkTreeNode 12 85 7 [5,1,0,4,0,0,0,0,3,0,2] [] [] t9167 = true := by
  dsimp only [t9167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20167_ok,t20168_ok,t20169_ok,t20170_ok,t20171_ok,t20172_ok,t20173_ok]
  decide +kernel
def t9158 : CertTree := (.branch false t20132 [(2,t20133),(3,t20134),(4,t20135),(6,t20136),(8,t20137),(9,t20138)])
theorem t9158_ok : checkTreeNode 12 85 7 [5,1,0,0,0,4,0,3,0,0,2] [] [] t9158 = true := by
  dsimp only [t9158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20132_ok,t20133_ok,t20134_ok,t20135_ok,t20136_ok,t20137_ok,t20138_ok]
  decide +kernel
def t3600 : CertTree := (.dual 10002 [(488,p 0x175d320c51e68a310b),(488,p 0x1344f18c5163863107),(731,p 0x133cd18c5163863107),(488,p 0x113cd18c5163863107),(1220,p 0x44f18c6084205)] [])
theorem t3600_ok : checkTreeNode 12 85 6 [0,1,0,0,4,0,0,0,3,5,2] [] [] t3600 = true := by
  decide +kernel
def t3599 : CertTree := (.dual 48 [(2,p 0x5cb5245a905d320c51e68a310b),(1,p 0x5cb5245a904d11cc51a5883109),(2,p 0x5cb5245a904511cc51a4883109),(3,p 0x2e5a9244f18c5163863107),(1,p 0x16a50f18c6084205),(15,p 0x3)] [])
theorem t3599_ok : checkTreeNode 12 85 6 [0,1,0,0,4,0,0,5,3,0,2] [] [] t3599 = true := by
  decide +kernel
def t3598 : CertTree := (.dual 10003 [(252,p 0x5cb524b96839320c51e68a310b),(503,p 0x5cb524b9683911cc51e58a310b),(31,p 0x5cb524b92838f1cc51e58a310b),(786,p 0x5cb524990838f1cc5163863107),(158,p 0x172d4910840f1cc5163863105)] [])
theorem t3598_ok : checkTreeNode 12 85 6 [0,1,0,0,4,0,5,0,3,0,2] [] [] t3598 = true := by
  decide +kernel
def t3597 : CertTree := (.dual 10000 [(570,p 0x5cb524bae49cc24e51e68c310d),(302,p 0x5cb524ba239cc1ce51a3863107),(168,p 0x5cb52499e39cc1ce51a3863107),(269,p 0x5cb52499e39cc1ce5163863107),(168,p 0x2e5a924cf1ce6163863105),(134,p 0xb96a4931ce7123863105),(168,p 0xb96a4911ce7123863105)] [])
theorem t3597_ok : checkTreeNode 12 85 6 [0,1,0,0,4,5,0,0,3,0,2] [] [] t3597 = true := by
  decide +kernel
def t3596 : CertTree := (.dual 10004 [(455,p 0x5cb524bae990628731068a310b),(606,p 0x5cb524ba678e628731058a310b),(1363,p 0x2d4a2278c6305)] [])
theorem t3596_ok : checkTreeNode 12 85 6 [0,1,0,5,4,0,0,0,3,0,2] [] [] t3596 = true := by
  decide +kernel
def t3595 : CertTree := (.dual 10003 [(93,p 0x5cb524bae992628f18830a410b),(561,p 0x5cb524bae990628f18830a410b),(94,p 0x5cb524bae990628f14830a410b),(327,p 0xb96a4933cf1cc50a4207),(514,p 0xb96a4933cd18c50a4207),(93,p 0x2e5a923cd18c50a4205),(94,p 0x1729490e7385),(3271,p 0x3)] [])
theorem t3595_ok : checkTreeNode 12 85 6 [0,1,5,0,4,0,0,0,3,0,2] [] [] t3595 = true := by
  decide +kernel
def t3594 : CertTree := (.advance 0 2 t9168)
theorem t3594_ok : checkTreeNode 12 85 6 [5,1,0,0,4,0,0,0,3,0,2] [] [] t3594 = true := by
  dsimp only [t3594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9168_ok]
  decide +kernel
def t3593 : CertTree := (.dual 48 [(2,p 0xb96a4975d320c51e68a310b),(1,p 0xb96a4974d11cc51a5883109),(2,p 0xb96a4974511cc51a4883109),(3,p 0xb96a49144f18c5163863107),(1,p 0x5a9444f18c6084205),(15,p 0x3)] [])
theorem t3593_ok : checkTreeNode 12 85 6 [0,1,0,0,4,0,0,0,3,0,2] [5] [] t3593 = true := by
  decide +kernel
def t3592 : CertTree := (.dual 10000 [(118,p 0x175d33c729068c310b),(947,p 0x174d13c62905883109),(414,p 0x113cf2c52904883107),(1775,p 0x89e68a5285),(415,p 0x1e68a5285)] [])
theorem t3592_ok : checkTreeNode 12 85 6 [0,1,0,4,0,0,0,0,3,5,2] [] [] t3592 = true := by
  decide +kernel
def t3591 : CertTree := (.dual 48 [(2,p 0x5cb5245a905d344729068a310b),(1,p 0x5cb5245a904d13c62905883109),(2,p 0x5cb5245a904513c62904883109),(3,p 0x2e5a9244f3452903863107),(1,p 0x2d4a1e68a5285),(15,p 0x3)] [])
theorem t3591_ok : checkTreeNode 12 85 6 [0,1,0,4,0,0,0,5,3,0,2] [] [] t3591 = true := by
  decide +kernel
def t3590 : CertTree := (.dual 9999 [(435,p 0x5cb524b9483933c729058a3109),(435,p 0x5cb524b9283913c729058a3109),(434,p 0x5cb524b9283913c62905883109),(435,p 0x5cb52478a5285)] [])
theorem t3590_ok : checkTreeNode 12 85 6 [0,1,0,4,0,0,5,0,3,0,2] [] [] t3590 = true := by
  decide +kernel
def t3589 : CertTree := (.dual 9999 [(345,p 0x5cb524ba649cc3c729068c310b),(1034,p 0x5cb524ba641cc3c72904883109),(1724,p 0x14a505)] [])
theorem t3589_ok : checkTreeNode 12 85 6 [0,1,0,4,0,5,0,0,3,0,2] [] [] t3589 = true := by
  decide +kernel
def t3588 : CertTree := (.dual 10004 [(455,p 0x5cb524bae990628731068a310b),(606,p 0x5cb524ba678e628731058a310b),(1363,p 0x2d4a2278c6305)] [])
theorem t3588_ok : checkTreeNode 12 85 6 [0,1,0,4,5,0,0,0,3,0,2] [] [] t3588 = true := by
  decide +kernel
def t3587 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394818a30a510b),(1,p 0x2e5a925d344f18a40a5189),(2,p 0x172d492e8a278c5209),(3,p 0x172d492289e68a5207),(1,p 0xb52889e68a5285),(15,p 0x3)] [])
theorem t3587_ok : checkTreeNode 12 85 6 [0,1,5,4,0,0,0,0,3,0,2] [] [] t3587 = true := by
  decide +kernel
def t3586 : CertTree := (.advance 0 2 t9167)
theorem t3586_ok : checkTreeNode 12 85 6 [5,1,0,4,0,0,0,0,3,0,2] [] [] t3586 = true := by
  dsimp only [t3586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9167_ok]
  decide +kernel
def t3585 : CertTree := (.dual 48 [(2,p 0xb96a4975d344729068a310b),(1,p 0xb96a4974d13c62905883109),(2,p 0xb96a4974513c62904883109),(3,p 0xb96a49144f3452903863107),(1,p 0xb52889e68a5285),(15,p 0x3)] [])
theorem t3585_ok : checkTreeNode 12 85 6 [0,1,0,4,0,0,0,0,3,0,2] [5] [] t3585 = true := by
  decide +kernel
def t3583 : CertTree := (.dual 48 [(2,p 0xba689e68a310b),(1,p 0x9a279a5883109),(2,p 0x8a279a4883109),(3,p 0x89e6963863107),(1,p 0x79a5884205),(15,p 0x3)] [])
theorem t3583_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,0,3,5,4,2] [] [] t3583 = true := by
  decide +kernel
def t3582 : CertTree := (.dual 10003 [(455,p 0x2e5a5029272289a58a3109),(454,p 0x2e5a5025272289a58a3109),(455,p 0x2e5a5025272289a4883109),(454,p 0xc6305),(3637,p 0x3)] [])
theorem t3582_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,5,3,0,4,2] [] [] t3582 = true := by
  decide +kernel
def t3581 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839889a4883109),(1666,p 0x5)] [])
theorem t3581_ok : checkTreeNode 12 85 6 [0,1,0,0,0,5,0,3,0,4,2] [] [] t3581 = true := by
  decide +kernel
def t3580 : CertTree := (.dual 10003 [(455,p 0x2e5a5055120c51a58a3109),(454,p 0x2e5a504d120c51a58a3109),(455,p 0x2e5a504d120c51a4883109),(454,p 0xc6305),(3637,p 0x3)] [])
theorem t3580_ok : checkTreeNode 12 85 6 [0,1,0,0,5,0,0,3,0,4,2] [] [] t3580 = true := by
  decide +kernel
def t3579 : CertTree := (.dual 10003 [(455,p 0x2e5a5055144629058a3109),(454,p 0x2e5a504d144629058a3109),(455,p 0x2e5a504d14462904883109),(454,p 0xc6305),(3637,p 0x3)] [])
theorem t3579_ok : checkTreeNode 12 85 6 [0,1,0,5,0,0,0,3,0,4,2] [] [] t3579 = true := by
  decide +kernel
def t3578 : CertTree := (.conflictDup 1 3 9 11)
theorem t3578_ok : checkTreeNode 12 85 6 [0,1,5,0,0,0,0,3,0,4,2] [] [] t3578 = true := by
  decide +kernel
def t3577 : CertTree := (.conflictDup 0 2 9 11)
theorem t3577_ok : checkTreeNode 12 85 6 [5,1,0,0,0,0,0,3,0,4,2] [] [] t3577 = true := by
  decide +kernel
def t3576 : CertTree := (.dual 48 [(2,p 0x5cb4a0ba689e68a310b),(1,p 0x5cb4a09a279a5883109),(2,p 0x5cb4a08a279a4883109),(3,p 0xb4a489e6963863107),(1,p 0x79a5884205),(15,p 0x3)] [])
theorem t3576_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,0,3,0,4,2] [5] [] t3576 = true := by
  decide +kernel
def t3575 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839889a4883109),(1666,p 0x5)] [])
theorem t3575_ok : checkTreeNode 12 85 6 [0,1,0,0,0,4,0,3,0,5,2] [] [] t3575 = true := by
  decide +kernel
def t3574 : CertTree := (.dual 10001 [(127,p 0x5cb5245a905cb398aa678e310f),(126,p 0x5cb5245a905cb39899e68c310d),(253,p 0x5cb5245a904c839879a5883109),(633,p 0x5cb5245a9044839879a4883109),(507,p 0x2e5a923c73986923863105),(3417,p 0x3)] [])
theorem t3574_ok : checkTreeNode 12 85 6 [0,1,0,0,0,4,0,3,5,0,2] [] [] t3574 = true := by
  decide +kernel
def t3573 : CertTree := (.dual 9999 [(109,p 0x5d72d2816938a49889e68a310b),(656,p 0x5d72d2816938949889e68a310b),(109,p 0x5d72d2816938949889a5883109),(55,p 0x2eb96940949c79a5883109),(109,p 0x2eb96940949c7924883109),(164,p 0x16a5052943863107),(4590,p 0x3)] [])
theorem t3573_ok : checkTreeNode 12 85 6 [0,1,0,0,0,4,5,3,0,0,2] [] [] t3573 = true := by
  decide +kernel
def t3572 : CertTree := (.dual 7 [(1,p 0x5d72d282641cc20e51a58a3107)] [])
theorem t3572_ok : checkTreeNode 12 85 6 [0,1,0,0,5,4,0,3,0,0,2] [] [] t3572 = true := by
  decide +kernel
def t3571 : CertTree := (.dual 10004 [(455,p 0x5d72d282e49cc44729068a310b),(909,p 0x5d72d282241cc3c62904883109),(454,p 0x5a941ce70a5285)] [])
theorem t3571_ok : checkTreeNode 12 85 6 [0,1,0,5,0,4,0,3,0,0,2] [] [] t3571 = true := by
  decide +kernel
def t3570 : CertTree := (.dual 10002 [(196,p 0x5d72d282e49cc44f18830a410b),(196,p 0x5d72d282641cc44d1483084109),(784,p 0x5d72d282641cc3cd1483084109),(197,p 0x5d72d282241cc3cb1483084107),(392,p 0x5a9420e70c5287),(196,p 0x16a503),(3137,p 0x3)] [])
theorem t3570_ok : checkTreeNode 12 85 6 [0,1,5,0,0,4,0,3,0,0,2] [] [] t3570 = true := by
  decide +kernel
def t3569 : CertTree := (.advance 0 2 t9158)
theorem t3569_ok : checkTreeNode 12 85 6 [5,1,0,0,0,4,0,3,0,0,2] [] [] t3569 = true := by
  dsimp only [t3569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9158_ok]
  decide +kernel
def t3568 : CertTree := (.dual 48 [(2,p 0xbae5a505c939889e68a310b),(1,p 0xbae5a504c839879a5883109),(2,p 0xbae5a5044839879a4883109),(3,p 0x2e5a524473986963863107),(1,p 0x16a50739c5884205),(15,p 0x3)] [])
theorem t3568_ok : checkTreeNode 12 85 6 [0,1,0,0,0,4,0,3,0,0,2] [5] [] t3568 = true := by
  decide +kernel
def t1092 : CertTree := (.branch false t3593 [(0,t3594),(2,t3595),(3,t3596),(5,t3597),(6,t3598),(7,t3599),(9,t3600)])
theorem t1092_ok : checkTreeNode 12 85 5 [0,1,0,0,4,0,0,0,3,0,2] [] [] t1092 = true := by
  dsimp only [t1092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3593_ok,t3594_ok,t3595_ok,t3596_ok,t3597_ok,t3598_ok,t3599_ok,t3600_ok]
  decide +kernel
def t1091 : CertTree := (.branch false t3585 [(0,t3586),(2,t3587),(4,t3588),(5,t3589),(6,t3590),(7,t3591),(9,t3592)])
theorem t1091_ok : checkTreeNode 12 85 5 [0,1,0,4,0,0,0,0,3,0,2] [] [] t1091 = true := by
  dsimp only [t1091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3585_ok,t3586_ok,t3587_ok,t3588_ok,t3589_ok,t3590_ok,t3591_ok,t3592_ok]
  decide +kernel
def t1090 : CertTree := (.dual 10002 [(244,p 0xb96a4975d344f18830a410b),(61,p 0xb96a4974d13cd14830a410b),(549,p 0xb96a4974d13cd1483084109),(61,p 0xb96a4974cf3cb1483084109),(183,p 0xb96a4974cf3cb1483084107),(61,p 0xb96a4934cf3cb1483084107),(670,p 0x5cb52499e79e4884187)] [])
theorem t1090_ok : checkTreeNode 12 85 5 [0,1,4,0,0,0,0,0,3,0,2] [] [] t1090 = true := by
  decide +kernel
def t1088 : CertTree := (.dual 48 [(2,p 0x172d492eba689e68a310b),(1,p 0x172d492e9a279a5883109),(2,p 0x172d492e8a279a4883109),(3,p 0x172d492289e6963863107),(1,p 0x2d4a2279a5884205),(15,p 0x3)] [])
theorem t1088_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,0,0,3,0,2] [4] [] t1088 = true := by
  decide +kernel
def t1087 : CertTree := (.branch false t3576 [(0,t3577),(2,t3578),(3,t3579),(4,t3580),(5,t3581),(6,t3582),(8,t3583)])
theorem t1087_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,0,3,0,4,2] [] [] t1087 = true := by
  dsimp only [t1087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3576_ok,t3577_ok,t3578_ok,t3579_ok,t3580_ok,t3581_ok,t3582_ok,t3583_ok]
  decide +kernel
def t1086 : CertTree := (.dual 10000 [(227,p 0xb96a48b520ba699a58a3109),(1023,p 0xb96a48b5209a279a5883109),(341,p 0x5cb52489e6963863107),(341,p 0xb52879a5884205),(454,p 0x68a5285)] [])
theorem t1086_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,0,3,4,0,2] [] [] t1086 = true := by
  decide +kernel
def t1085 : CertTree := (.dual 10001 [(412,p 0xbae5a502d272689e68a310b),(588,p 0xbae5a502d272689a58a3109),(59,p 0x2d4a225923863107),(176,p 0x2d4a1e5923863107),(59,p 0x2d4a1e5923863105),(177,p 0x2d4a1a5923863105),(294,p 0x2d4a1a5884205),(59,p 0x2d4a0c6305),(176,p 0x16a505)] [])
theorem t1085_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,4,3,0,0,2] [] [] t1085 = true := by
  decide +kernel
def t1084 : CertTree := (.branch false t3568 [(0,t3569),(2,t3570),(3,t3571),(4,t3572),(6,t3573),(8,t3574),(9,t3575)])
theorem t1084_ok : checkTreeNode 12 85 5 [0,1,0,0,0,4,0,3,0,0,2] [] [] t1084 = true := by
  dsimp only [t1084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3568_ok,t3569_ok,t3570_ok,t3571_ok,t3572_ok,t3573_ok,t3574_ok,t3575_ok]
  decide +kernel
end Pure12L85
