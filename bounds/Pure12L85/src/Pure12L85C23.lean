import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207149 : CertTree := (.conflictDup 3 5 7 9)
theorem t207149_ok : checkTreeNode 12 85 15 [3,1,0,9,12,8,2,14,7,6,5] [] [] t207149 = true := by
  decide +kernel
def t207148 : CertTree := (.conflictDup 0 3 8 11)
theorem t207148_ok : checkTreeNode 12 85 15 [3,1,14,9,12,8,2,0,7,6,5] [] [] t207148 = true := by
  decide +kernel
def t207147 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207147_ok : checkTreeNode 12 85 15 [3,1,0,9,12,8,2,0,7,6,5] [14] [] t207147 = true := by
  decide +kernel
def t207146 : CertTree := (.conflictDup 3 6 7 10)
theorem t207146_ok : checkTreeNode 12 85 15 [3,1,0,8,9,10,2,14,7,6,5] [] [] t207146 = true := by
  decide +kernel
def t207145 : CertTree := (.conflictDup 0 3 8 11)
theorem t207145_ok : checkTreeNode 12 85 15 [3,1,14,8,9,10,2,0,7,6,5] [] [] t207145 = true := by
  decide +kernel
def t207144 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207144_ok : checkTreeNode 12 85 15 [3,1,0,8,9,10,2,0,7,6,5] [14] [] t207144 = true := by
  decide +kernel
def t199134 : CertTree := (.branch false t207147 [(2,t207148),(7,t207149)])
theorem t199134_ok : checkTreeNode 12 85 14 [3,1,0,9,12,8,2,0,7,6,5] [] [] t199134 = true := by
  dsimp only [t199134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207147_ok,t207148_ok,t207149_ok]
  decide +kernel
def t199133 : CertTree := (.branch false t207144 [(2,t207145),(7,t207146)])
theorem t199133_ok : checkTreeNode 12 85 14 [3,1,0,8,9,10,2,0,7,6,5] [] [] t199133 = true := by
  dsimp only [t199133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207144_ok,t207145_ok,t207146_ok]
  decide +kernel
def t181174 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181174_ok : checkTreeNode 12 85 13 [3,1,0,9,0,8,2,12,7,6,5] [] [] t181174 = true := by
  decide +kernel
def t181173 : CertTree := (.advance 8 10 t199134)
theorem t181173_ok : checkTreeNode 12 85 13 [3,1,0,9,12,8,2,0,7,6,5] [] [] t181173 = true := by
  dsimp only [t181173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199134_ok]
  decide +kernel
def t181172 : CertTree := (.conflictDup 1 3 8 10)
theorem t181172_ok : checkTreeNode 12 85 13 [3,1,12,9,0,8,2,0,7,6,5] [] [] t181172 = true := by
  decide +kernel
def t181171 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181171_ok : checkTreeNode 12 85 13 [3,1,0,9,0,8,2,0,7,6,5] [12] [] t181171 = true := by
  decide +kernel
def t181170 : CertTree := (.advance 8 10 t199133)
theorem t181170_ok : checkTreeNode 12 85 13 [3,1,0,8,9,10,2,0,7,6,5] [] [] t181170 = true := by
  dsimp only [t181170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199133_ok]
  decide +kernel
def t181169 : CertTree := (.conflictDup 6 8 8 10)
theorem t181169_ok : checkTreeNode 12 85 13 [3,1,0,10,0,7,2,12,8,6,5] [] [] t181169 = true := by
  decide +kernel
def t181168 : CertTree := (.conflictDup 4 6 8 11)
theorem t181168_ok : checkTreeNode 12 85 13 [3,1,0,10,12,7,2,0,8,6,5] [] [] t181168 = true := by
  decide +kernel
def t181167 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t181167_ok : checkTreeNode 12 85 13 [3,1,12,10,0,7,2,0,8,6,5] [] [] t181167 = true := by
  decide +kernel
def t181166 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181166_ok : checkTreeNode 12 85 13 [3,1,0,10,0,7,2,0,8,6,5] [12] [] t181166 = true := by
  decide +kernel
def t150168 : CertTree := (.branch false t181171 [(2,t181172),(4,t181173),(7,t181174)])
theorem t150168_ok : checkTreeNode 12 85 12 [3,1,0,9,0,8,2,0,7,6,5] [] [] t150168 = true := by
  dsimp only [t150168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181171_ok,t181172_ok,t181173_ok,t181174_ok]
  decide +kernel
def t150167 : CertTree := (.advance 5 7 t181170)
theorem t150167_ok : checkTreeNode 12 85 12 [3,1,0,8,9,10,2,0,7,6,5] [] [] t150167 = true := by
  dsimp only [t150167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181170_ok]
  decide +kernel
def t150166 : CertTree := (.branch false t181166 [(2,t181167),(4,t181168),(7,t181169)])
theorem t150166_ok : checkTreeNode 12 85 12 [3,1,0,10,0,7,2,0,8,6,5] [] [] t150166 = true := by
  dsimp only [t150166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181166_ok,t181167_ok,t181168_ok,t181169_ok]
  decide +kernel
def t110738 : CertTree := (.advance 9 11 t150168)
theorem t110738_ok : checkTreeNode 12 85 11 [3,1,0,9,0,8,2,0,7,6,5] [] [] t110738 = true := by
  dsimp only [t110738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150168_ok]
  decide +kernel
def t110737 : CertTree := (.conflictDup 3 5 7 9)
theorem t110737_ok : checkTreeNode 12 85 11 [3,1,0,9,8,0,2,10,7,6,5] [] [] t110737 = true := by
  decide +kernel
def t110736 : CertTree := (.conflictDup 4 6 8 11)
theorem t110736_ok : checkTreeNode 12 85 11 [3,1,0,9,8,10,2,0,7,6,5] [] [] t110736 = true := by
  decide +kernel
def t110735 : CertTree := (.conflictDup 1 3 9 11)
theorem t110735_ok : checkTreeNode 12 85 11 [3,1,10,9,8,0,2,0,7,6,5] [] [] t110735 = true := by
  decide +kernel
def t110734 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110734_ok : checkTreeNode 12 85 11 [3,1,0,9,8,0,2,0,7,6,5] [10] [] t110734 = true := by
  decide +kernel
def t110733 : CertTree := (.conflictDup 3 5 7 9)
theorem t110733_ok : checkTreeNode 12 85 11 [3,1,0,8,9,0,2,10,7,6,5] [] [] t110733 = true := by
  decide +kernel
def t110732 : CertTree := (.advance 9 11 t150167)
theorem t110732_ok : checkTreeNode 12 85 11 [3,1,0,8,9,10,2,0,7,6,5] [] [] t110732 = true := by
  dsimp only [t110732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150167_ok]
  decide +kernel
def t110731 : CertTree := (.conflictDup 1 3 9 11)
theorem t110731_ok : checkTreeNode 12 85 11 [3,1,10,8,9,0,2,0,7,6,5] [] [] t110731 = true := by
  decide +kernel
def t110730 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110730_ok : checkTreeNode 12 85 11 [3,1,0,8,9,0,2,0,7,6,5] [10] [] t110730 = true := by
  decide +kernel
def t110729 : CertTree := (.conflictDup 5 8 8 11)
theorem t110729_ok : checkTreeNode 12 85 11 [3,1,0,0,0,7,2,10,8,6,5] [] [] t110729 = true := by
  decide +kernel
def t110728 : CertTree := (.conflictDup 4 7 8 11)
theorem t110728_ok : checkTreeNode 12 85 11 [3,1,0,0,10,7,2,0,8,6,5] [] [] t110728 = true := by
  decide +kernel
def t110727 : CertTree := (.advance 9 11 t150166)
theorem t110727_ok : checkTreeNode 12 85 11 [3,1,0,10,0,7,2,0,8,6,5] [] [] t110727 = true := by
  dsimp only [t110727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150166_ok]
  decide +kernel
def t110726 : CertTree := (.conflictDup 1 3 9 11)
theorem t110726_ok : checkTreeNode 12 85 11 [3,1,10,0,0,7,2,0,8,6,5] [] [] t110726 = true := by
  decide +kernel
def t110725 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t110725_ok : checkTreeNode 12 85 11 [3,1,0,0,0,7,2,0,8,6,5] [10] [] t110725 = true := by
  decide +kernel
def t72684 : CertTree := (.conflictDup 6 8 9 11)
theorem t72684_ok : checkTreeNode 12 85 10 [3,1,0,0,0,8,2,9,7,6,5] [] [] t72684 = true := by
  decide +kernel
def t72683 : CertTree := (.dual 10000 [(3333,p 0x890838b1c318818c2),(3334,p 0x84202108)] [])
theorem t72683_ok : checkTreeNode 12 85 10 [3,1,0,0,9,8,2,0,7,6,5] [] [] t72683 = true := by
  decide +kernel
def t72682 : CertTree := (.advance 5 7 t110738)
theorem t72682_ok : checkTreeNode 12 85 10 [3,1,0,9,0,8,2,0,7,6,5] [] [] t72682 = true := by
  dsimp only [t72682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110738_ok]
  decide +kernel
def t72681 : CertTree := (.conflictDup 0 3 8 10)
theorem t72681_ok : checkTreeNode 12 85 10 [3,1,9,0,0,8,2,0,7,6,5] [] [] t72681 = true := by
  decide +kernel
def t72680 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t72680_ok : checkTreeNode 12 85 10 [3,1,0,0,0,8,2,0,7,6,5] [9] [] t72680 = true := by
  decide +kernel
def t72679 : CertTree := (.conflictDup 6 8 9 11)
theorem t72679_ok : checkTreeNode 12 85 10 [3,1,0,0,8,0,2,9,7,6,5] [] [] t72679 = true := by
  decide +kernel
def t72678 : CertTree := (.conflictDup 5 7 9 11)
theorem t72678_ok : checkTreeNode 12 85 10 [3,1,0,0,8,9,2,0,7,6,5] [] [] t72678 = true := by
  decide +kernel
def t72677 : CertTree := (.branch false t110734 [(2,t110735),(5,t110736),(7,t110737)])
theorem t72677_ok : checkTreeNode 12 85 10 [3,1,0,9,8,0,2,0,7,6,5] [] [] t72677 = true := by
  dsimp only [t72677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110734_ok,t110735_ok,t110736_ok,t110737_ok]
  decide +kernel
def t72676 : CertTree := (.conflictDup 0 3 8 10)
theorem t72676_ok : checkTreeNode 12 85 10 [3,1,9,0,8,0,2,0,7,6,5] [] [] t72676 = true := by
  decide +kernel
def t72675 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t72675_ok : checkTreeNode 12 85 10 [3,1,0,0,8,0,2,0,7,6,5] [9] [] t72675 = true := by
  decide +kernel
def t72674 : CertTree := (.conflictDup 6 8 9 11)
theorem t72674_ok : checkTreeNode 12 85 10 [3,1,0,8,0,0,2,9,7,6,5] [] [] t72674 = true := by
  decide +kernel
def t72673 : CertTree := (.conflictDup 5 7 9 11)
theorem t72673_ok : checkTreeNode 12 85 10 [3,1,0,8,0,9,2,0,7,6,5] [] [] t72673 = true := by
  decide +kernel
def t72672 : CertTree := (.branch false t110730 [(2,t110731),(5,t110732),(7,t110733)])
theorem t72672_ok : checkTreeNode 12 85 10 [3,1,0,8,9,0,2,0,7,6,5] [] [] t72672 = true := by
  dsimp only [t72672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110730_ok,t110731_ok,t110732_ok,t110733_ok]
  decide +kernel
def t72671 : CertTree := (.conflictDup 1 4 8 11)
theorem t72671_ok : checkTreeNode 12 85 10 [3,1,9,8,0,0,2,0,7,6,5] [] [] t72671 = true := by
  decide +kernel
def t72670 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t72670_ok : checkTreeNode 12 85 10 [3,1,0,8,0,0,2,0,7,6,5] [9] [] t72670 = true := by
  decide +kernel
def t72669 : CertTree := (.branch false t110725 [(2,t110726),(3,t110727),(4,t110728),(7,t110729)])
theorem t72669_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,2,0,8,6,5] [] [] t72669 = true := by
  dsimp only [t72669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110725_ok,t110726_ok,t110727_ok,t110728_ok,t110729_ok]
  decide +kernel
def t72668 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t72668_ok : checkTreeNode 12 85 10 [3,1,0,0,0,8,2,9,6,7,5] [] [] t72668 = true := by
  decide +kernel
def t72667 : CertTree := (.dual 20 [(1,p 0x2e5a0e2d061482913c718830c2),(2,p 0x890838b1c318818c2)] [])
theorem t72667_ok : checkTreeNode 12 85 10 [3,1,0,0,9,8,2,0,6,7,5] [] [] t72667 = true := by
  decide +kernel
def t72666 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e394824418820c2)] [])
theorem t72666_ok : checkTreeNode 12 85 10 [3,1,0,9,0,8,2,0,6,7,5] [] [] t72666 = true := by
  decide +kernel
def t72665 : CertTree := (.conflictDup 0 3 8 10)
theorem t72665_ok : checkTreeNode 12 85 10 [3,1,9,0,0,8,2,0,6,7,5] [] [] t72665 = true := by
  decide +kernel
def t72664 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t72664_ok : checkTreeNode 12 85 10 [3,1,0,0,0,8,2,0,6,7,5] [9] [] t72664 = true := by
  decide +kernel
def t39249 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t39249_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,2,8,7,6,5] [] [] t39249 = true := by
  decide +kernel
def t39248 : CertTree := (.branch false t72680 [(2,t72681),(3,t72682),(4,t72683),(7,t72684)])
theorem t39248_ok : checkTreeNode 12 85 9 [3,1,0,0,0,8,2,0,7,6,5] [] [] t39248 = true := by
  dsimp only [t39248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72680_ok,t72681_ok,t72682_ok,t72683_ok,t72684_ok]
  decide +kernel
def t39247 : CertTree := (.branch false t72675 [(2,t72676),(3,t72677),(5,t72678),(7,t72679)])
theorem t39247_ok : checkTreeNode 12 85 9 [3,1,0,0,8,0,2,0,7,6,5] [] [] t39247 = true := by
  dsimp only [t39247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72675_ok,t72676_ok,t72677_ok,t72678_ok,t72679_ok]
  decide +kernel
def t39246 : CertTree := (.branch false t72670 [(2,t72671),(4,t72672),(5,t72673),(7,t72674)])
theorem t39246_ok : checkTreeNode 12 85 9 [3,1,0,8,0,0,2,0,7,6,5] [] [] t39246 = true := by
  dsimp only [t39246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72670_ok,t72671_ok,t72672_ok,t72673_ok,t72674_ok]
  decide +kernel
def t39245 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t39245_ok : checkTreeNode 12 85 9 [3,1,8,0,0,0,2,0,7,6,5] [] [] t39245 = true := by
  decide +kernel
def t39244 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t39244_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,2,0,7,6,5] [8] [] t39244 = true := by
  decide +kernel
def t39243 : CertTree := (.advance 5 7 t72669)
theorem t39243_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,2,0,8,6,5] [] [] t39243 = true := by
  dsimp only [t39243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72669_ok]
  decide +kernel
def t39242 : CertTree := (.dual 9 [(1,p 0xb96940949c4a4c44f24418820c2),(1,p 0x4a523491c318818c2),(1,p 0x2108)] [])
theorem t39242_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,2,8,0,6,5] [] [] t39242 = true := by
  decide +kernel
def t39241 : CertTree := (.dual 10005 [(417,p 0xbae5a0e2d061482913c718838c2),(416,p 0x5d3210710830d1c318818c2),(834,p 0x2e890838b1c318818c2)] [])
theorem t39241_ok : checkTreeNode 12 85 9 [3,1,0,0,8,7,2,0,0,6,5] [] [] t39241 = true := by
  decide +kernel
def t39240 : CertTree := (.dual 10003 [(417,p 0xbae520e25061e394824418820c2),(1250,p 0xba64a0e21061e394824418820c2)] [])
theorem t39240_ok : checkTreeNode 12 85 9 [3,1,0,8,0,7,2,0,0,6,5] [] [] t39240 = true := by
  decide +kernel
def t39239 : CertTree := (.conflictDup 1 3 5 7)
theorem t39239_ok : checkTreeNode 12 85 9 [3,1,8,0,0,7,2,0,0,6,5] [] [] t39239 = true := by
  decide +kernel
def t39238 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t39238_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,2,0,0,6,5] [8] [] t39238 = true := by
  decide +kernel
def t39237 : CertTree := (.dual 50 [(3,p 0x5cb41c990628f2c518828c2),(1,p 0x5ca41c88e628f2c518828c2),(1,p 0x4c841c78e628b24418818c2),(3,p 0x44841c78e628b1c318818c2)] [])
theorem t39237_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,2,0,8,6,5] [] [] t39237 = true := by
  decide +kernel
def t39236 : CertTree := (.dual 10004 [(824,p 0xb96940b49c990628f34518828c2),(235,p 0xb94940a49c890628b24418818c2),(117,p 0x25291e318a1c318818c2)] [])
theorem t39236_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,2,8,0,6,5] [] [] t39236 = true := by
  decide +kernel
def t39235 : CertTree := (.dual 10005 [(417,p 0xbae5a0e2d061482913c718838c2),(416,p 0x5d3210710830d1c318818c2),(834,p 0x2e890838b1c318818c2)] [])
theorem t39235_ok : checkTreeNode 12 85 9 [3,1,0,0,7,8,2,0,0,6,5] [] [] t39235 = true := by
  decide +kernel
def t39234 : CertTree := (.dual 9998 [(72,p 0xbae5a0e54931441883c718838c2),(719,p 0xbae5a0e4c8314398834518828c2),(216,p 0xba64a0e44731439882c518820c2)] [])
theorem t39234_ok : checkTreeNode 12 85 9 [3,1,0,8,7,0,2,0,0,6,5] [] [] t39234 = true := by
  decide +kernel
def t39233 : CertTree := (.dual 9999 [(769,p 0xba64a0e3c731458a41852082902),(3077,p 0x2a89083873182108),(769,p 0x1084063182108)] [])
theorem t39233_ok : checkTreeNode 12 85 9 [3,1,8,0,7,0,2,0,0,6,5] [] [] t39233 = true := by
  decide +kernel
def t39232 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t39232_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,2,0,0,6,5] [8] [] t39232 = true := by
  decide +kernel
def t39231 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t39231_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,2,8,6,7,5] [] [] t39231 = true := by
  decide +kernel
def t39230 : CertTree := (.branch false t72664 [(2,t72665),(3,t72666),(4,t72667),(7,t72668)])
theorem t39230_ok : checkTreeNode 12 85 9 [3,1,0,0,0,8,2,0,6,7,5] [] [] t39230 = true := by
  dsimp only [t39230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72664_ok,t72665_ok,t72666_ok,t72667_ok,t72668_ok]
  decide +kernel
def t39229 : CertTree := (.dual 10001 [(635,p 0x5cb41c990628f2c518828c2),(159,p 0x54a41c88e628f2c518820c2),(317,p 0x4c841c78e628b24418818c2),(476,p 0x44841c78e628b1c318818c2)] [])
theorem t39229_ok : checkTreeNode 12 85 9 [3,1,0,0,8,0,2,0,6,7,5] [] [] t39229 = true := by
  decide +kernel
def t39228 : CertTree := (.dual 9999 [(667,p 0x5ca41c99e39482c518828c2),(666,p 0x54941c89e394824418820c2)] [])
theorem t39228_ok : checkTreeNode 12 85 9 [3,1,0,8,0,0,2,0,6,7,5] [] [] t39228 = true := by
  decide +kernel
def t39227 : CertTree := (.conflictDup 0 3 9 11)
theorem t39227_ok : checkTreeNode 12 85 9 [3,1,8,0,0,0,2,0,6,7,5] [] [] t39227 = true := by
  decide +kernel
def t39226 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t39226_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,2,0,6,7,5] [8] [] t39226 = true := by
  decide +kernel
def t19479 : CertTree := (.branch false t39244 [(2,t39245),(3,t39246),(4,t39247),(5,t39248),(7,t39249)])
theorem t19479_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,2,0,7,6,5] [] [] t19479 = true := by
  dsimp only [t19479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39244_ok,t39245_ok,t39246_ok,t39247_ok,t39248_ok,t39249_ok]
  decide +kernel
def t19478 : CertTree := (.dual 10000 [(333,p 0x172d2816939344f34518828c2),(667,p 0x172d2816939344f2c518820c2),(333,p 0x1e294a1c318818c2)] [])
theorem t19478_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,2,7,0,6,5] [] [] t19478 = true := by
  decide +kernel
def t19477 : CertTree := (.branch false t39238 [(2,t39239),(3,t39240),(4,t39241),(7,t39242),(8,t39243)])
theorem t19477_ok : checkTreeNode 12 85 8 [3,1,0,0,0,7,2,0,0,6,5] [] [] t19477 = true := by
  dsimp only [t19477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39238_ok,t39239_ok,t39240_ok,t39241_ok,t39242_ok,t39243_ok]
  decide +kernel
def t19476 : CertTree := (.branch false t39232 [(2,t39233),(3,t39234),(5,t39235),(7,t39236),(8,t39237)])
theorem t19476_ok : checkTreeNode 12 85 8 [3,1,0,0,7,0,2,0,0,6,5] [] [] t19476 = true := by
  dsimp only [t19476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39232_ok,t39233_ok,t39234_ok,t39235_ok,t39236_ok,t39237_ok]
  decide +kernel
def t19475 : CertTree := (.dual 9999 [(345,p 0x175cb41c99e39482c518828c2),(345,p 0x1754a41c89e39482c518820c2),(689,p 0x1754941c89e394824418820c2)] [])
theorem t19475_ok : checkTreeNode 12 85 8 [3,1,0,7,0,0,2,0,0,6,5] [] [] t19475 = true := by
  decide +kernel
def t19474 : CertTree := (.conflictDup 0 3 9 11)
theorem t19474_ok : checkTreeNode 12 85 8 [3,1,7,0,0,0,2,0,0,6,5] [] [] t19474 = true := by
  decide +kernel
def t19473 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t19473_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,2,0,0,6,5] [7] [] t19473 = true := by
  decide +kernel
def t19472 : CertTree := (.branch false t39226 [(2,t39227),(3,t39228),(4,t39229),(5,t39230),(7,t39231)])
theorem t19472_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,2,0,6,7,5] [] [] t19472 = true := by
  dsimp only [t19472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39226_ok,t39227_ok,t39228_ok,t39229_ok,t39230_ok,t39231_ok]
  decide +kernel
def t19471 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t19471_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,2,7,6,0,5] [] [] t19471 = true := by
  decide +kernel
def t19470 : CertTree := (.dual 10000 [(667,p 0x2e5a9254941c420c3cf24418820c2),(666,p 0x2e5a9254941c420c3cd24418820c2),(667,p 0x172d4926420e3cb1c318818c2)] [])
theorem t19470_ok : checkTreeNode 12 85 8 [3,1,0,0,0,7,2,0,6,0,5] [] [] t19470 = true := by
  decide +kernel
def t19469 : CertTree := (.dual 10000 [(833,p 0x2e5a925ca41c98e628f2c518828c2),(834,p 0x2e5a924c841c78e628b1c318818c2)] [])
theorem t19469_ok : checkTreeNode 12 85 8 [3,1,0,0,7,0,2,0,6,0,5] [] [] t19469 = true := by
  decide +kernel
def t19468 : CertTree := (.dual 8 [(1,p 0x2e5a925ca41c89e39482c518820c2),(1,p 0xa528318c)] [])
theorem t19468_ok : checkTreeNode 12 85 8 [3,1,0,7,0,0,2,0,6,0,5] [] [] t19468 = true := by
  decide +kernel
def t19467 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c79a58841842082102),(833,p 0xb96a49325071e6922106),(2500,p 0x1a294a),(833,p 0x294a)] [])
theorem t19467_ok : checkTreeNode 12 85 8 [3,1,7,0,0,0,2,0,6,0,5] [] [] t19467 = true := by
  decide +kernel
def t19466 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t19466_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,2,0,6,0,5] [7] [] t19466 = true := by
  decide +kernel
def t8950 : CertTree := (.branch false t19473 [(2,t19474),(3,t19475),(4,t19476),(5,t19477),(7,t19478),(8,t19479)])
theorem t8950_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,2,0,0,6,5] [] [] t8950 = true := by
  dsimp only [t8950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19473_ok,t19474_ok,t19475_ok,t19476_ok,t19477_ok,t19478_ok,t19479_ok]
  decide +kernel
def t8949 : CertTree := (.branch false t19466 [(2,t19467),(3,t19468),(4,t19469),(5,t19470),(7,t19471),(9,t19472)])
theorem t8949_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,2,0,6,0,5] [] [] t8949 = true := by
  dsimp only [t8949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19466_ok,t19467_ok,t19468_ok,t19469_ok,t19470_ok,t19471_ok,t19472_ok]
  decide +kernel
def t8948 : CertTree := (.dual 10001 [(455,p 0x5d72d2816939544f34518828c2),(454,p 0x5d72d2816939344f2c518828c2),(455,p 0xb92948f2c91c318818c2)] [])
theorem t8948_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,2,6,0,0,5] [] [] t8948 = true := by
  decide +kernel
def t8947 : CertTree := (.dual 9999 [(319,p 0x5d75cb41c5a0c5513c718838c2),(142,p 0x5d754a41c4a0c44f24418820c2),(709,p 0x5d74c941c420c3cb24418820c2),(36,p 0x2eba2420e3c91c318818c2),(744,p 0x2a4a52)] [])
theorem t8947_ok : checkTreeNode 12 85 7 [3,1,0,0,0,6,2,0,0,0,5] [] [] t8947 = true := by
  decide +kernel
def t8946 : CertTree := (.dual 10000 [(833,p 0x5d75ca41c890628f2c518828c2),(834,p 0x5d74c841c78e628b1c318818c2)] [])
theorem t8946_ok : checkTreeNode 12 85 7 [3,1,0,0,6,0,2,0,0,0,5] [] [] t8946 = true := by
  decide +kernel
def t8945 : CertTree := (.dual 10000 [(192,p 0x5d75cb41c9a2394834518828c2),(481,p 0x5d75cb41c99e39482c518820c2),(192,p 0x5d754941c89e39482c518820c2),(193,p 0x5d74c941c89e39482c518820c2),(192,p 0x5d74c941c89e314824418820c2),(192,p 0x5494a4398c)] [])
theorem t8945_ok : checkTreeNode 12 85 7 [3,1,0,6,0,0,2,0,0,0,5] [] [] t8945 = true := by
  decide +kernel
def t8944 : CertTree := (.dual 10000 [(370,p 0x5d754941c89e68a41852082102),(371,p 0x5d74c941c79e58a41852082102),(864,p 0x5d74c941c79e58841842082102),(123,p 0x5d344841c7962108),(1235,p 0x174d121071e294a),(123,p 0x5d321081a294a),(124,p 0x5494a4294a),(123,p 0xa528294a)] [])
theorem t8944_ok : checkTreeNode 12 85 7 [3,1,6,0,0,0,2,0,0,0,5] [] [] t8944 = true := by
  decide +kernel
def t8943 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f34518828c2),(1,p 0xbaeb9283913cd2c418820c2),(2,p 0xbaeb9083913cd24418820c2),(3,p 0xbae890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t8943_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,2,0,0,0,5] [6] [] t8943 = true := by
  decide +kernel
def t3370 : CertTree := (.branch false t8943 [(2,t8944),(3,t8945),(4,t8946),(5,t8947),(7,t8948),(8,t8949),(9,t8950)])
theorem t3370_ok : checkTreeNode 12 85 6 [3,1,0,0,0,0,2,0,0,0,5] [] [] t3370 = true := by
  dsimp only [t3370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8943_ok,t8944_ok,t8945_ok,t8946_ok,t8947_ok,t8948_ok,t8949_ok,t8950_ok]
  decide +kernel
def t3369 : CertTree := (.dual 10000 [(533,p 0x172d6a2eb96839344f2c518828c2),(267,p 0x172d6a2ea9283913cf24418820c2),(267,p 0x172d6a2e99283913cb24418820c2),(133,p 0x172d6a2e990838f3cb24418820c2),(267,p 0x172d6a2e890838f3cb1c318818c2),(133,p 0x172d6a2e890838f34b1c318818c2)] [])
theorem t3369_ok : checkTreeNode 12 85 6 [3,1,0,0,0,0,2,0,0,5,0] [] [] t3369 = true := by
  decide +kernel
def t3368 : CertTree := (.dual 10001 [(139,p 0x175cb524b96839544f34518828c2),(139,p 0x175cb524b96839344f2c518828c2),(555,p 0x175cb524a9483933cf2c518820c2),(139,p 0x175cb524a9483913cb24418820c2),(695,p 0x175cb524890838f34b1c318818c2),(694,p 0x2e5294)] [])
theorem t3368_ok : checkTreeNode 12 85 6 [3,1,0,0,0,0,2,0,5,0,0] [] [] t3368 = true := by
  decide +kernel
def t3367 : CertTree := (.dual 10000 [(833,p 0x175d72d2814939144d2c518828c2),(417,p 0x175d72d2814939144d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t3367_ok : checkTreeNode 12 85 6 [3,1,0,0,0,0,2,5,0,0,0] [] [] t3367 = true := by
  decide +kernel
def t3366 : CertTree := (.dual 10000 [(294,p 0x175d75cb41c5a0c4d13c718838c2),(784,p 0x175d754941c420c3cd24418820c2),(197,p 0x175d74c841c420c3c91c318818c2),(98,p 0x2ebaa42103491c318818c2),(490,p 0xbaa4a52),(1568,p 0x2e5294)] [])
theorem t3366_ok : checkTreeNode 12 85 6 [3,1,0,0,0,5,2,0,0,0,0] [] [] t3366 = true := by
  decide +kernel
def t3365 : CertTree := (.dual 25 [(1,p 0x175d75cb41c990628f2c518828c2),(1,p 0x175d75ca41c890628f2c518828c2),(1,p 0x175d74c841c78e628b24318818c2),(1,p 0x175d744841c78e628b1c318818c2),(2,p 0x2e5294)] [])
theorem t3365_ok : checkTreeNode 12 85 6 [3,1,0,0,5,0,2,0,0,0,0] [] [] t3365 = true := by
  decide +kernel
def t3364 : CertTree := (.dual 8 [(1,p 0x175d75ca41c89e39482c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t3364_ok : checkTreeNode 12 85 6 [3,1,0,5,0,0,2,0,0,0,0] [] [] t3364 = true := by
  decide +kernel
def t3363 : CertTree := (.dual 10001 [(1429,p 0x175d74c941c89e58841842082102),(1428,p 0x5d755121071e5922106)] [])
theorem t3363_ok : checkTreeNode 12 85 6 [3,1,5,0,0,0,2,0,0,0,0] [] [] t3363 = true := by
  decide +kernel
def t3362 : CertTree := (.dual 48 [(2,p 0x2ebaeb96839344f34518828c2),(1,p 0x2ebaeb9283913cd2c418820c2),(2,p 0x2ebaeb9083913cd24418820c2),(3,p 0x2ebae890838f34b1c318818c2),(1,p 0xb96a5084206962108),(15,p 0x5ad6)] [])
theorem t3362_ok : checkTreeNode 12 85 6 [3,1,0,0,0,0,2,0,0,0,0] [5] [] t3362 = true := by
  decide +kernel
def t977 : CertTree := (.branch false t3362 [(2,t3363),(3,t3364),(4,t3365),(5,t3366),(7,t3367),(8,t3368),(9,t3369),(10,t3370)])
theorem t977_ok : checkTreeNode 12 85 5 [3,1,0,0,0,0,2,0,0,0,0] [] [] t977 = true := by
  dsimp only [t977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3362_ok,t3363_ok,t3364_ok,t3365_ok,t3366_ok,t3367_ok,t3368_ok,t3369_ok,t3370_ok]
  decide +kernel
def t198 : CertTree := (.dual 10003 [(105,p 0x2eb96a4972d072e99e78e310f),(93,p 0x2eb96a4972d072a79e58a310b),(513,p 0x2eb96a4972d072679e58a310b),(93,p 0x2eb96a4972d072679e4883109),(24,p 0x2eb96a49325072679e4883109),(652,p 0x2eb96a49121071e6963863107),(105,p 0x5d72d491e5923863107),(35,p 0xbae5a921cc6084205),(3427,p 0x16b583)] [])
theorem t198_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,2,0,3,0,0] [] [] t198 = true := by
  decide +kernel
def t197 : CertTree := (.dual 9999 [(109,p 0x2ebae5a502d272a89e68a310b),(656,p 0x2ebae5a502d272689e68a310b),(109,p 0x2ebae5a502d272689a5883109),(55,p 0x2ebae5a5025272279a5883109),(109,p 0x2ebae5a502527227924883109),(164,p 0x2e5a944452943863107),(4590,p 0x16b583)] [])
theorem t197_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,2,3,0,0,0] [] [] t197 = true := by
  decide +kernel
def t196 : CertTree := (.dual 10006 [(148,p 0x2ebaeb96838b418aa678e310f),(25,p 0x2ebaeb96838b4188a278e310f),(378,p 0x2ebaeb96838b41889e68c3109),(238,p 0x2ebae89083884187964883107),(345,p 0x2ebaa89083884187924883107),(238,p 0x175d544841c6923863107),(534,p 0x5d72929084205),(3747,p 0x16b583)] [])
theorem t196_ok : checkTreeNode 12 85 4 [0,1,0,0,0,3,2,0,0,0,0] [] [] t196 = true := by
  decide +kernel
def t195 : CertTree := (.dual 10000 [(106,p 0x2ebaeb9683972cc52288e310f),(639,p 0x2ebaeb96839120c51e58a310b),(851,p 0x2ebae890838f18c5163863107),(106,p 0x2eb929485),(3298,p 0x16b583)] [])
theorem t195_ok : checkTreeNode 12 85 4 [0,1,0,0,3,0,2,0,0,0,0] [] [] t195 = true := by
  decide +kernel
def t194 : CertTree := (.dual 10002 [(213,p 0x2ebaeb9683933c729058a310b),(425,p 0x2ebaeb9683913c729058a310b),(213,p 0x2ebaeb9683913c729058a3109),(426,p 0x2ebae99283913c72904883109),(425,p 0x172d4a0e6305),(3404,p 0x16b583)] [])
theorem t194_ok : checkTreeNode 12 85 4 [0,1,0,3,0,0,2,0,0,0,0] [] [] t194 = true := by
  decide +kernel
def t193 : CertTree := (.dual 48 [(2,p 0x2ebaeb96839344f18830a410b),(1,p 0x2ebaeb9283913cd1483084109),(2,p 0x2ebaeb9083913cd1083084109),(3,p 0x5d75d121071e68a4207),(1,p 0x2e5a9421081a5884205),(15,p 0x16b583)] [])
theorem t193_ok : checkTreeNode 12 85 4 [0,1,3,0,0,0,2,0,0,0,0] [] [] t193 = true := by
  decide +kernel
def t192 : CertTree := (.advance 0 2 t977)
theorem t192_ok : checkTreeNode 12 85 4 [3,1,0,0,0,0,2,0,0,0,0] [] [] t192 = true := by
  dsimp only [t192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t977_ok]
  decide +kernel
end Pure12L85
