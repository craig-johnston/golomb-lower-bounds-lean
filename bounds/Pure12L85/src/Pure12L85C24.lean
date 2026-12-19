import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207152 : CertTree := (.conflictDup 3 7 7 11)
theorem t207152_ok : checkTreeNode 12 85 15 [5,1,0,8,12,9,2,14,10,3,4] [] [] t207152 = true := by
  decide +kernel
def t207151 : CertTree := (.conflictDup 1 4 4 7)
theorem t207151_ok : checkTreeNode 12 85 15 [5,1,14,8,12,9,2,0,10,3,4] [] [] t207151 = true := by
  decide +kernel
def t207150 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207150_ok : checkTreeNode 12 85 15 [5,1,0,8,12,9,2,0,10,3,4] [14] [] t207150 = true := by
  decide +kernel
def t199141 : CertTree := (.conflictDup 3 7 7 11)
theorem t199141_ok : checkTreeNode 12 85 14 [5,1,0,9,12,8,2,13,11,3,4] [] [] t199141 = true := by
  decide +kernel
def t199140 : CertTree := (.conflictDup 1 3 8 10)
theorem t199140_ok : checkTreeNode 12 85 14 [5,1,13,9,12,8,2,0,11,3,4] [] [] t199140 = true := by
  decide +kernel
def t199139 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199139_ok : checkTreeNode 12 85 14 [5,1,0,9,12,8,2,0,11,3,4] [13] [] t199139 = true := by
  decide +kernel
def t199138 : CertTree := (.branch false t207150 [(2,t207151),(7,t207152)])
theorem t199138_ok : checkTreeNode 12 85 14 [5,1,0,8,12,9,2,0,10,3,4] [] [] t199138 = true := by
  dsimp only [t199138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207150_ok,t207151_ok,t207152_ok]
  decide +kernel
def t199137 : CertTree := (.conflictDup 3 6 7 10)
theorem t199137_ok : checkTreeNode 12 85 14 [5,1,0,8,9,10,2,13,11,3,4] [] [] t199137 = true := by
  decide +kernel
def t199136 : CertTree := (.conflictDup 1 3 8 10)
theorem t199136_ok : checkTreeNode 12 85 14 [5,1,13,8,9,10,2,0,11,3,4] [] [] t199136 = true := by
  decide +kernel
def t199135 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199135_ok : checkTreeNode 12 85 14 [5,1,0,8,9,10,2,0,11,3,4] [13] [] t199135 = true := by
  decide +kernel
def t181191 : CertTree := (.conflictDup 6 8 8 10)
theorem t181191_ok : checkTreeNode 12 85 13 [5,1,0,9,0,8,2,12,11,3,4] [] [] t181191 = true := by
  decide +kernel
def t181190 : CertTree := (.branch false t199139 [(2,t199140),(7,t199141)])
theorem t181190_ok : checkTreeNode 12 85 13 [5,1,0,9,12,8,2,0,11,3,4] [] [] t181190 = true := by
  dsimp only [t181190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199139_ok,t199140_ok,t199141_ok]
  decide +kernel
def t181189 : CertTree := (.conflictDup 0 3 8 11)
theorem t181189_ok : checkTreeNode 12 85 13 [5,1,12,9,0,8,2,0,11,3,4] [] [] t181189 = true := by
  decide +kernel
def t181188 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181188_ok : checkTreeNode 12 85 13 [5,1,0,9,0,8,2,0,11,3,4] [12] [] t181188 = true := by
  decide +kernel
def t181187 : CertTree := (.conflictDup 4 6 8 11)
theorem t181187_ok : checkTreeNode 12 85 13 [5,1,0,9,11,8,2,0,12,3,4] [] [] t181187 = true := by
  decide +kernel
def t181186 : CertTree := (.dual 13 [(1,p 0x172d2816938b4984a4a3c718828c2)] [])
theorem t181186_ok : checkTreeNode 12 85 13 [5,1,0,9,11,8,2,12,0,3,4] [] [] t181186 = true := by
  decide +kernel
def t181185 : CertTree := (.conflictDup 2 4 4 7)
theorem t181185_ok : checkTreeNode 12 85 13 [5,1,12,9,11,8,2,0,0,3,4] [] [] t181185 = true := by
  decide +kernel
def t181184 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t181184_ok : checkTreeNode 12 85 13 [5,1,0,9,11,8,2,0,0,3,4] [12] [] t181184 = true := by
  decide +kernel
def t181183 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181183_ok : checkTreeNode 12 85 13 [5,1,0,8,0,9,2,12,10,3,4] [] [] t181183 = true := by
  decide +kernel
def t181182 : CertTree := (.advance 8 10 t199138)
theorem t181182_ok : checkTreeNode 12 85 13 [5,1,0,8,12,9,2,0,10,3,4] [] [] t181182 = true := by
  dsimp only [t181182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199138_ok]
  decide +kernel
def t181181 : CertTree := (.conflictDup 1 3 8 10)
theorem t181181_ok : checkTreeNode 12 85 13 [5,1,12,8,0,9,2,0,10,3,4] [] [] t181181 = true := by
  decide +kernel
def t181180 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181180_ok : checkTreeNode 12 85 13 [5,1,0,8,0,9,2,0,10,3,4] [12] [] t181180 = true := by
  decide +kernel
def t181179 : CertTree := (.conflictDup 4 6 8 11)
theorem t181179_ok : checkTreeNode 12 85 13 [5,1,0,8,10,9,2,0,12,3,4] [] [] t181179 = true := by
  decide +kernel
def t181178 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c2c518828c2)] [])
theorem t181178_ok : checkTreeNode 12 85 13 [5,1,0,8,10,9,2,12,0,3,4] [] [] t181178 = true := by
  decide +kernel
def t181177 : CertTree := (.conflictDup 1 4 4 7)
theorem t181177_ok : checkTreeNode 12 85 13 [5,1,12,8,10,9,2,0,0,3,4] [] [] t181177 = true := by
  decide +kernel
def t181176 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t181176_ok : checkTreeNode 12 85 13 [5,1,0,8,10,9,2,0,0,3,4] [12] [] t181176 = true := by
  decide +kernel
def t181175 : CertTree := (.branch false t199135 [(2,t199136),(7,t199137)])
theorem t181175_ok : checkTreeNode 12 85 13 [5,1,0,8,9,10,2,0,11,3,4] [] [] t181175 = true := by
  dsimp only [t181175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199135_ok,t199136_ok,t199137_ok]
  decide +kernel
def t150179 : CertTree := (.branch false t181188 [(2,t181189),(4,t181190),(7,t181191)])
theorem t150179_ok : checkTreeNode 12 85 12 [5,1,0,9,0,8,2,0,11,3,4] [] [] t150179 = true := by
  dsimp only [t150179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181188_ok,t181189_ok,t181190_ok,t181191_ok]
  decide +kernel
def t150178 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e25262239482c518820c2),(1,p 0x14a50e18c4)] [])
theorem t150178_ok : checkTreeNode 12 85 12 [5,1,0,9,0,8,2,11,0,3,4] [] [] t150178 = true := by
  decide +kernel
def t150177 : CertTree := (.branch false t181184 [(2,t181185),(7,t181186),(8,t181187)])
theorem t150177_ok : checkTreeNode 12 85 12 [5,1,0,9,11,8,2,0,0,3,4] [] [] t150177 = true := by
  dsimp only [t150177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181184_ok,t181185_ok,t181186_ok,t181187_ok]
  decide +kernel
def t150176 : CertTree := (.dual 5 [(1,p 0x5d121071a2948),(1,p 0x1544841c294a),(1,p 0x8420294a)] [])
theorem t150176_ok : checkTreeNode 12 85 12 [5,1,11,9,0,8,2,0,0,3,4] [] [] t150176 = true := by
  decide +kernel
def t150175 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t150175_ok : checkTreeNode 12 85 12 [5,1,0,9,0,8,2,0,0,3,4] [11] [] t150175 = true := by
  decide +kernel
def t150174 : CertTree := (.branch false t181180 [(2,t181181),(4,t181182),(7,t181183)])
theorem t150174_ok : checkTreeNode 12 85 12 [5,1,0,8,0,9,2,0,10,3,4] [] [] t150174 = true := by
  dsimp only [t150174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181180_ok,t181181_ok,t181182_ok,t181183_ok]
  decide +kernel
def t150173 : CertTree := (.branch false t181176 [(2,t181177),(7,t181178),(8,t181179)])
theorem t150173_ok : checkTreeNode 12 85 12 [5,1,0,8,10,9,2,0,0,3,4] [] [] t150173 = true := by
  dsimp only [t150173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181176_ok,t181177_ok,t181178_ok,t181179_ok]
  decide +kernel
def t150172 : CertTree := (.advance 5 7 t181175)
theorem t150172_ok : checkTreeNode 12 85 12 [5,1,0,8,9,10,2,0,11,3,4] [] [] t150172 = true := by
  dsimp only [t150172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181175_ok]
  decide +kernel
def t150171 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t150171_ok : checkTreeNode 12 85 12 [5,1,0,8,9,10,2,11,0,3,4] [] [] t150171 = true := by
  decide +kernel
def t150170 : CertTree := (.conflictDup 1 3 5 7)
theorem t150170_ok : checkTreeNode 12 85 12 [5,1,11,8,9,10,2,0,0,3,4] [] [] t150170 = true := by
  decide +kernel
def t150169 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150169_ok : checkTreeNode 12 85 12 [5,1,0,8,9,10,2,0,0,3,4] [11] [] t150169 = true := by
  decide +kernel
def t110749 : CertTree := (.branch false t150175 [(2,t150176),(4,t150177),(7,t150178),(8,t150179)])
theorem t110749_ok : checkTreeNode 12 85 11 [5,1,0,9,0,8,2,0,0,3,4] [] [] t110749 = true := by
  dsimp only [t110749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150175_ok,t150176_ok,t150177_ok,t150178_ok,t150179_ok]
  decide +kernel
def t110748 : CertTree := (.advance 5 7 t150174)
theorem t110748_ok : checkTreeNode 12 85 11 [5,1,0,8,0,9,2,0,10,3,4] [] [] t110748 = true := by
  dsimp only [t110748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150174_ok]
  decide +kernel
def t110747 : CertTree := (.dual 9998 [(833,p 0x5cb4a05a4e25262239482c518820c2),(1667,p 0x4a5214a50e18c4),(833,p 0x294a)] [])
theorem t110747_ok : checkTreeNode 12 85 11 [5,1,0,8,0,9,2,10,0,3,4] [] [] t110747 = true := by
  decide +kernel
def t110746 : CertTree := (.advance 5 7 t150173)
theorem t110746_ok : checkTreeNode 12 85 11 [5,1,0,8,10,9,2,0,0,3,4] [] [] t110746 = true := by
  dsimp only [t110746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150173_ok]
  decide +kernel
def t110745 : CertTree := (.conflictDup 1 3 5 7)
theorem t110745_ok : checkTreeNode 12 85 11 [5,1,10,8,0,9,2,0,0,3,4] [] [] t110745 = true := by
  decide +kernel
def t110744 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110744_ok : checkTreeNode 12 85 11 [5,1,0,8,0,9,2,0,0,3,4] [10] [] t110744 = true := by
  decide +kernel
def t110743 : CertTree := (.conflictDup 3 5 8 11)
theorem t110743_ok : checkTreeNode 12 85 11 [5,1,0,8,9,0,2,0,10,3,4] [] [] t110743 = true := by
  decide +kernel
def t110742 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c831441882c518828c2)] [])
theorem t110742_ok : checkTreeNode 12 85 11 [5,1,0,8,9,0,2,10,0,3,4] [] [] t110742 = true := by
  decide +kernel
def t110741 : CertTree := (.branch false t150169 [(2,t150170),(7,t150171),(8,t150172)])
theorem t110741_ok : checkTreeNode 12 85 11 [5,1,0,8,9,10,2,0,0,3,4] [] [] t110741 = true := by
  dsimp only [t110741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150169_ok,t150170_ok,t150171_ok,t150172_ok]
  decide +kernel
def t110740 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t110740_ok : checkTreeNode 12 85 11 [5,1,10,8,9,0,2,0,0,3,4] [] [] t110740 = true := by
  decide +kernel
def t110739 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110739_ok : checkTreeNode 12 85 11 [5,1,0,8,9,0,2,0,0,3,4] [10] [] t110739 = true := by
  decide +kernel
def t72696 : CertTree := (.dual 5 [(1,p 0x22420e34b1c318818c2),(1,p 0x1121071648e18c4),(1,p 0x2108162108),(1,p 0x2108)] [])
theorem t72696_ok : checkTreeNode 12 85 10 [5,1,0,0,0,8,2,0,9,3,4] [] [] t72696 = true := by
  decide +kernel
def t72695 : CertTree := (.dual 25 [(2,p 0xb96940b49c524c44f2c518820c2),(3,p 0x4a522c91c318818c2),(4,p 0x162108)] [])
theorem t72695_ok : checkTreeNode 12 85 10 [5,1,0,0,0,8,2,9,0,3,4] [] [] t72695 = true := by
  decide +kernel
def t72694 : CertTree := (.dual 20 [(1,p 0xbae5a0e2d061482913c718830c2),(2,p 0x2e890838b1c318818c2)] [])
theorem t72694_ok : checkTreeNode 12 85 10 [5,1,0,0,9,8,2,0,0,3,4] [] [] t72694 = true := by
  decide +kernel
def t72693 : CertTree := (.advance 5 7 t110749)
theorem t72693_ok : checkTreeNode 12 85 10 [5,1,0,9,0,8,2,0,0,3,4] [] [] t72693 = true := by
  dsimp only [t72693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110749_ok]
  decide +kernel
def t72692 : CertTree := (.conflictDup 1 3 5 7)
theorem t72692_ok : checkTreeNode 12 85 10 [5,1,9,0,0,8,2,0,0,3,4] [] [] t72692 = true := by
  decide +kernel
def t72691 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t72691_ok : checkTreeNode 12 85 10 [5,1,0,0,0,8,2,0,0,3,4] [9] [] t72691 = true := by
  decide +kernel
def t72690 : CertTree := (.dual 10000 [(1111,p 0x5cb41c89e39482c518820c2),(556,p 0xf14a50e18c4)] [])
theorem t72690_ok : checkTreeNode 12 85 10 [5,1,0,8,0,0,2,0,9,3,4] [] [] t72690 = true := by
  decide +kernel
def t72689 : CertTree := (.dual 9999 [(476,p 0xb96940b49c9a2394834518828c2),(476,p 0xb96940b49c9a239482c518820c2),(477,p 0x25291e294a1c318818c2)] [])
theorem t72689_ok : checkTreeNode 12 85 10 [5,1,0,8,0,0,2,9,0,3,4] [] [] t72689 = true := by
  decide +kernel
def t72688 : CertTree := (.branch false t110744 [(2,t110745),(4,t110746),(7,t110747),(8,t110748)])
theorem t72688_ok : checkTreeNode 12 85 10 [5,1,0,8,0,9,2,0,0,3,4] [] [] t72688 = true := by
  dsimp only [t72688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110744_ok,t110745_ok,t110746_ok,t110747_ok,t110748_ok]
  decide +kernel
def t72687 : CertTree := (.branch false t110739 [(2,t110740),(5,t110741),(7,t110742),(8,t110743)])
theorem t72687_ok : checkTreeNode 12 85 10 [5,1,0,8,9,0,2,0,0,3,4] [] [] t72687 = true := by
  dsimp only [t72687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110739_ok,t110740_ok,t110741_ok,t110742_ok,t110743_ok]
  decide +kernel
def t72686 : CertTree := (.dual 8 [(1,p 0x5d729072278e520528c2944),(1,p 0x318c)] [])
theorem t72686_ok : checkTreeNode 12 85 10 [5,1,9,8,0,0,2,0,0,3,4] [] [] t72686 = true := by
  decide +kernel
def t72685 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t72685_ok : checkTreeNode 12 85 10 [5,1,0,8,0,0,2,0,0,3,4] [9] [] t72685 = true := by
  decide +kernel
def t39256 : CertTree := (.dual 2 [(1,p 0x44841c79648e18c4),(1,p 0x162108)] [])
theorem t39256_ok : checkTreeNode 12 85 9 [5,1,0,0,0,0,2,0,8,3,4] [] [] t39256 = true := by
  decide +kernel
def t39255 : CertTree := (.dual 10003 [(237,p 0x172d2816939544f34518828c2),(414,p 0x172d2816939344f34518828c2),(237,p 0x172d2816939344f2c518820c2),(59,p 0x172d281493913cb24418820c2),(414,p 0x12948f2c91c318818c2)] [])
theorem t39255_ok : checkTreeNode 12 85 9 [5,1,0,0,0,0,2,8,0,3,4] [] [] t39255 = true := by
  decide +kernel
def t39254 : CertTree := (.branch false t72691 [(2,t72692),(3,t72693),(4,t72694),(7,t72695),(8,t72696)])
theorem t39254_ok : checkTreeNode 12 85 9 [5,1,0,0,0,8,2,0,0,3,4] [] [] t39254 = true := by
  dsimp only [t39254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72691_ok,t72692_ok,t72693_ok,t72694_ok,t72695_ok,t72696_ok]
  decide +kernel
def t39253 : CertTree := (.dual 10000 [(833,p 0x175cb41c890628f2c518828c2),(834,p 0x1744841c78e628b1c318818c2)] [])
theorem t39253_ok : checkTreeNode 12 85 9 [5,1,0,0,8,0,2,0,0,3,4] [] [] t39253 = true := by
  decide +kernel
def t39252 : CertTree := (.branch false t72685 [(2,t72686),(4,t72687),(5,t72688),(7,t72689),(8,t72690)])
theorem t39252_ok : checkTreeNode 12 85 9 [5,1,0,8,0,0,2,0,0,3,4] [] [] t39252 = true := by
  dsimp only [t39252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72685_ok,t72686_ok,t72687_ok,t72688_ok,t72689_ok,t72690_ok]
  decide +kernel
def t39251 : CertTree := (.dual 5 [(1,p 0xba2420e3cb24420c2104),(1,p 0x1544841c7962108),(1,p 0x84206962108)] [])
theorem t39251_ok : checkTreeNode 12 85 9 [5,1,8,0,0,0,2,0,0,3,4] [] [] t39251 = true := by
  decide +kernel
def t39250 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t39250_ok : checkTreeNode 12 85 9 [5,1,0,0,0,0,2,0,0,3,4] [8] [] t39250 = true := by
  decide +kernel
def t19480 : CertTree := (.branch false t39250 [(2,t39251),(3,t39252),(4,t39253),(5,t39254),(7,t39255),(8,t39256)])
theorem t19480_ok : checkTreeNode 12 85 8 [5,1,0,0,0,0,2,0,0,3,4] [] [] t19480 = true := by
  dsimp only [t19480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39250_ok,t39251_ok,t39252_ok,t39253_ok,t39254_ok,t39255_ok,t39256_ok]
  decide +kernel
def t8951 : CertTree := (.advance 9 11 t19480)
theorem t8951_ok : checkTreeNode 12 85 7 [5,1,0,0,0,0,2,0,0,3,4] [] [] t8951 = true := by
  dsimp only [t8951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19480_ok]
  decide +kernel
def t3414 : CertTree := (.dual 48 [(2,p 0x172d072689e68a310b),(1,p 0x1725072279a5883109),(2,p 0x1721072279a4883109),(3,p 0x1121071e6963863107),(1,p 0x21081a5884205),(15,p 0x3)] [])
theorem t3414_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,3,0,5,2,4] [] [] t3414 = true := by
  decide +kernel
def t3413 : CertTree := (.dual 10003 [(455,p 0x2e5a5029272289a58a3109),(454,p 0x2e5a5025272289a58a3109),(455,p 0x2e5a5025272289a4883109),(454,p 0xc6305),(3637,p 0x3)] [])
theorem t3413_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,3,5,0,2,4] [] [] t3413 = true := by
  decide +kernel
def t3412 : CertTree := (.dual 5 [(1,p 0x2ea90838841879a4883107),(2,p 0x3)] [])
theorem t3412_ok : checkTreeNode 12 85 6 [0,1,0,0,0,5,3,0,0,2,4] [] [] t3412 = true := by
  decide +kernel
def t3411 : CertTree := (.dual 10000 [(106,p 0x2eb9683972cc52288e310f),(639,p 0x2eb96839120c51e58a310b),(851,p 0x2e890838f18c5163863107),(106,p 0x129485),(3298,p 0x3)] [])
theorem t3411_ok : checkTreeNode 12 85 6 [0,1,0,0,5,0,3,0,0,2,4] [] [] t3411 = true := by
  decide +kernel
def t3410 : CertTree := (.dual 10004 [(146,p 0x2eb96839744829078e310d),(631,p 0x2eb9483913c729058a3109),(485,p 0x2eb9083913c62904883109),(49,p 0x29291e58a5205),(48,p 0x29291a58a5205),(49,p 0x29290c6305),(4369,p 0x3)] [])
theorem t3410_ok : checkTreeNode 12 85 6 [0,1,0,5,0,0,3,0,0,2,4] [] [] t3410 = true := by
  decide +kernel
def t3409 : CertTree := (.conflictDup 1 3 9 11)
theorem t3409_ok : checkTreeNode 12 85 6 [0,1,5,0,0,0,3,0,0,2,4] [] [] t3409 = true := by
  decide +kernel
def t3408 : CertTree := (.conflictDup 0 2 9 11)
theorem t3408_ok : checkTreeNode 12 85 6 [5,1,0,0,0,0,3,0,0,2,4] [] [] t3408 = true := by
  decide +kernel
def t3407 : CertTree := (.dual 48 [(2,p 0x5d72d072689e68a310b),(1,p 0x5d725072279a5883109),(2,p 0x5d721072279a4883109),(3,p 0x5d121071e6963863107),(1,p 0x21081a5884205),(15,p 0x3)] [])
theorem t3407_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,3,0,0,2,4] [5] [] t3407 = true := by
  decide +kernel
def t3406 : CertTree := (.dual 48 [(2,p 0x175d320c51e68a310b),(1,p 0x174d11cc51a5883109),(2,p 0x174511cc51a4883109),(3,p 0x1144f18c5163863107),(1,p 0x44f18c6084205),(15,p 0x3)] [])
theorem t3406_ok : checkTreeNode 12 85 6 [0,1,0,0,3,0,0,0,5,2,4] [] [] t3406 = true := by
  decide +kernel
def t3405 : CertTree := (.dual 10003 [(455,p 0x2e5a5055120c51a58a3109),(454,p 0x2e5a504d120c51a58a3109),(455,p 0x2e5a504d120c51a4883109),(454,p 0xc6305),(3637,p 0x3)] [])
theorem t3405_ok : checkTreeNode 12 85 6 [0,1,0,0,3,0,0,5,0,2,4] [] [] t3405 = true := by
  decide +kernel
def t3404 : CertTree := (.dual 10000 [(106,p 0x2eb9683972cc52288e310f),(639,p 0x2eb96839120c51e58a310b),(851,p 0x2e890838f18c5163863107),(106,p 0x129485),(3298,p 0x3)] [])
theorem t3404_ok : checkTreeNode 12 85 6 [0,1,0,0,3,0,5,0,0,2,4] [] [] t3404 = true := by
  decide +kernel
def t3403 : CertTree := (.dual 5 [(1,p 0x2eaa241cc1ce51a4883107),(2,p 0x3)] [])
theorem t3403_ok : checkTreeNode 12 85 6 [0,1,0,0,3,5,0,0,0,2,4] [] [] t3403 = true := by
  decide +kernel
def t3402 : CertTree := (.dual 10004 [(146,p 0x2ebaeb90628831078e310d),(631,p 0x2ebaa88e628731058a3109),(485,p 0x2eba288e62863104883109),(49,p 0xa4a478e6305),(97,p 0xa4a478c6305),(4369,p 0x3)] [])
theorem t3402_ok : checkTreeNode 12 85 6 [0,1,0,5,3,0,0,0,0,2,4] [] [] t3402 = true := by
  decide +kernel
def t3401 : CertTree := (.conflictDup 1 3 9 11)
theorem t3401_ok : checkTreeNode 12 85 6 [0,1,5,0,3,0,0,0,0,2,4] [] [] t3401 = true := by
  decide +kernel
def t3400 : CertTree := (.conflictDup 0 2 9 11)
theorem t3400_ok : checkTreeNode 12 85 6 [5,1,0,0,3,0,0,0,0,2,4] [] [] t3400 = true := by
  decide +kernel
def t3399 : CertTree := (.dual 48 [(2,p 0x5d75d320c51e68a310b),(1,p 0x5d74d11cc51a5883109),(2,p 0x5d74511cc51a4883109),(3,p 0x5d144f18c5163863107),(1,p 0x44f18c6084205),(15,p 0x3)] [])
theorem t3399_ok : checkTreeNode 12 85 6 [0,1,0,0,3,0,0,0,0,2,4] [5] [] t3399 = true := by
  decide +kernel
def t3378 : CertTree := (.dual 10003 [(105,p 0x172d072e99e78e310f),(93,p 0x172d072a79e58a310b),(513,p 0x172d072679e58a310b),(93,p 0x172d072679e4883109),(24,p 0x1325072679e4883109),(652,p 0x1121071e6963863107),(105,p 0x1e5923863107),(35,p 0x1cc6084205),(3427,p 0x3)] [])
theorem t3378_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,2,0,5,3,4] [] [] t3378 = true := by
  decide +kernel
def t3377 : CertTree := (.conflictDup 6 8 9 11)
theorem t3377_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,2,5,0,3,4] [] [] t3377 = true := by
  decide +kernel
def t3376 : CertTree := (.conflictDup 5 7 9 11)
theorem t3376_ok : checkTreeNode 12 85 6 [0,1,0,0,0,5,2,0,0,3,4] [] [] t3376 = true := by
  decide +kernel
def t3375 : CertTree := (.dual 10000 [(106,p 0x2eb9683972cc52288e310f),(639,p 0x2eb96839120c51e58a310b),(851,p 0x2e890838f18c5163863107),(106,p 0x129485),(3298,p 0x3)] [])
theorem t3375_ok : checkTreeNode 12 85 6 [0,1,0,0,5,0,2,0,0,3,4] [] [] t3375 = true := by
  decide +kernel
def t3374 : CertTree := (.dual 10004 [(146,p 0x2eb96839744829078e310d),(631,p 0x2eb9483913c729058a3109),(485,p 0x2eb9083913c62904883109),(49,p 0x29291e58a5205),(48,p 0x29291a58a5205),(49,p 0x29290c6305),(4369,p 0x3)] [])
theorem t3374_ok : checkTreeNode 12 85 6 [0,1,0,5,0,0,2,0,0,3,4] [] [] t3374 = true := by
  decide +kernel
def t3373 : CertTree := (.dual 48 [(2,p 0x2eb96839344f18830a410b),(1,p 0x2eb9283913cd1483084109),(2,p 0x2eb9083913cd1083084109),(3,p 0x5d121071e68a4207),(1,p 0x21081a5884205),(15,p 0x3)] [])
theorem t3373_ok : checkTreeNode 12 85 6 [0,1,5,0,0,0,2,0,0,3,4] [] [] t3373 = true := by
  decide +kernel
def t3372 : CertTree := (.advance 0 2 t8951)
theorem t3372_ok : checkTreeNode 12 85 6 [5,1,0,0,0,0,2,0,0,3,4] [] [] t3372 = true := by
  dsimp only [t3372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8951_ok]
  decide +kernel
def t3371 : CertTree := (.dual 48 [(2,p 0x5d72d072689e68a310b),(1,p 0x5d725072279a5883109),(2,p 0x5d721072279a4883109),(3,p 0x5d121071e6963863107),(1,p 0x21081a5884205),(15,p 0x3)] [])
theorem t3371_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,2,0,0,3,4] [5] [] t3371 = true := by
  decide +kernel
def t1032 : CertTree := (.branch false t3407 [(0,t3408),(2,t3409),(3,t3410),(4,t3411),(5,t3412),(7,t3413),(8,t3414)])
theorem t1032_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,3,0,0,2,4] [] [] t1032 = true := by
  dsimp only [t1032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3407_ok,t3408_ok,t3409_ok,t3410_ok,t3411_ok,t3412_ok,t3413_ok,t3414_ok]
  decide +kernel
def t1031 : CertTree := (.dual 48 [(2,p 0x172d6a16b4972d072689e68a310b),(1,p 0x172d6a16b49725072279a5883109),(2,p 0x172d6a16b49721072279a4883109),(3,p 0x172d6a16b49121071e6963863107),(1,p 0x2e5ad421081a5884205),(15,p 0x16b583)] [])
theorem t1031_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,3,0,4,2,0] [] [] t1031 = true := by
  decide +kernel
def t1030 : CertTree := (.dual 10003 [(455,p 0x172d6a2e5a5029272289a58a3109),(454,p 0x172d6a2e5a5025272289a58a3109),(455,p 0x172d6a2e5a5025272289a4883109),(454,p 0x172d6a0c6305),(3637,p 0x16b583)] [])
theorem t1030_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,3,4,0,2,0] [] [] t1030 = true := by
  decide +kernel
def t1029 : CertTree := (.dual 5 [(1,p 0x172d6a2ea90838841879a4883107),(2,p 0x16b583)] [])
theorem t1029_ok : checkTreeNode 12 85 5 [0,1,0,0,0,4,3,0,0,2,0] [] [] t1029 = true := by
  decide +kernel
def t1028 : CertTree := (.dual 10001 [(714,p 0x172d6a2eb96839120c51e68c310b),(715,p 0x172d6a2ea90838f1cc5163863107),(4285,p 0x16b583)] [])
theorem t1028_ok : checkTreeNode 12 85 5 [0,1,0,0,4,0,3,0,0,2,0] [] [] t1028 = true := by
  decide +kernel
def t1027 : CertTree := (.dual 8 [(1,p 0x172d6a2eb9483913c729058a3109),(1,p 0x172d6a0c6305),(2,p 0x16b583)] [])
theorem t1027_ok : checkTreeNode 12 85 5 [0,1,0,4,0,0,3,0,0,2,0] [] [] t1027 = true := by
  decide +kernel
def t1026 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839344f18830a410b),(1,p 0x172d6a2eb9283913cd1483084109),(2,p 0x172d6a2eb9083913cd1083084109),(3,p 0x2e5ad45d121071e68a4207),(1,p 0x2e5ad421081a5884205),(15,p 0x16b583)] [])
theorem t1026_ok : checkTreeNode 12 85 5 [0,1,4,0,0,0,3,0,0,2,0] [] [] t1026 = true := by
  decide +kernel
def t1025 : CertTree := (.dual 10001 [(714,p 0x172d6a2eb96839544f2c518828c2),(715,p 0x172d6a2e890838f3cb24418818c2),(4285,p 0x5ad6)] [])
theorem t1025_ok : checkTreeNode 12 85 5 [4,1,0,0,0,0,3,0,0,2,0] [] [] t1025 = true := by
  decide +kernel
def t1024 : CertTree := (.dual 48 [(2,p 0x2e5ad45d72d072689e68a310b),(1,p 0x2e5ad45d725072279a5883109),(2,p 0x2e5ad45d721072279a4883109),(3,p 0x2e5ad45d121071e6963863107),(1,p 0x2e5ad421081a5884205),(15,p 0x16b583)] [])
theorem t1024_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,3,0,0,2,0] [4] [] t1024 = true := by
  decide +kernel
def t1023 : CertTree := (.branch false t3399 [(0,t3400),(2,t3401),(3,t3402),(5,t3403),(6,t3404),(7,t3405),(8,t3406)])
theorem t1023_ok : checkTreeNode 12 85 5 [0,1,0,0,3,0,0,0,0,2,4] [] [] t1023 = true := by
  dsimp only [t1023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3399_ok,t3400_ok,t3401_ok,t3402_ok,t3403_ok,t3404_ok,t3405_ok,t3406_ok]
  decide +kernel
def t1022 : CertTree := (.dual 48 [(2,p 0x172d6a16b4975d320c51e68a310b),(1,p 0x172d6a16b4974d11cc51a5883109),(2,p 0x172d6a16b4974511cc51a4883109),(3,p 0x172d6a16b49144f18c5163863107),(1,p 0x2e5ad444f18c6084205),(15,p 0x16b583)] [])
theorem t1022_ok : checkTreeNode 12 85 5 [0,1,0,0,3,0,0,0,4,2,0] [] [] t1022 = true := by
  decide +kernel
def t1021 : CertTree := (.dual 10001 [(714,p 0x172d6a2e5a505d120c51e68c310b),(715,p 0x172d6a2e525044f1cc5163863107),(4285,p 0x16b583)] [])
theorem t1021_ok : checkTreeNode 12 85 5 [0,1,0,0,3,0,0,4,0,2,0] [] [] t1021 = true := by
  decide +kernel
def t1020 : CertTree := (.dual 10001 [(714,p 0x172d6a2eb96839120c51e68c310b),(715,p 0x172d6a2ea90838f1cc5163863107),(4285,p 0x16b583)] [])
theorem t1020_ok : checkTreeNode 12 85 5 [0,1,0,0,3,0,4,0,0,2,0] [] [] t1020 = true := by
  decide +kernel
def t1019 : CertTree := (.dual 10001 [(714,p 0x172d6a2ebae41cc20e51e68c310b),(715,p 0x172d6a2eaa239cc1ce5163863107),(4285,p 0x16b583)] [])
theorem t1019_ok : checkTreeNode 12 85 5 [0,1,0,0,3,4,0,0,0,2,0] [] [] t1019 = true := by
  decide +kernel
def t1018 : CertTree := (.dual 10001 [(714,p 0x172d6a2ebae890628731068c310b),(715,p 0xb96b5175513c73143863107),(4285,p 0x16b583)] [])
theorem t1018_ok : checkTreeNode 12 85 5 [0,1,0,4,3,0,0,0,0,2,0] [] [] t1018 = true := by
  decide +kernel
def t1017 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae990628f18830a410b),(1,p 0x172d6a2eba688e628d1483084109),(2,p 0x172d6a2eba288e628d1083084109),(3,p 0x2e5ad45d144f18c50a4207),(1,p 0x2e5ad444f18c6084205),(15,p 0x16b583)] [])
theorem t1017_ok : checkTreeNode 12 85 5 [0,1,4,0,3,0,0,0,0,2,0] [] [] t1017 = true := by
  decide +kernel
def t1016 : CertTree := (.dual 10001 [(714,p 0x172d6a2ebae890628f34618828c2),(715,p 0x172d6a2eaa278e628b1c318818c2),(4285,p 0x5ad6)] [])
theorem t1016_ok : checkTreeNode 12 85 5 [4,1,0,0,3,0,0,0,0,2,0] [] [] t1016 = true := by
  decide +kernel
def t1015 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d320c51e68a310b),(1,p 0x2e5ad45d74d11cc51a5883109),(2,p 0x2e5ad45d74511cc51a4883109),(3,p 0x2e5ad45d144f18c5163863107),(1,p 0x2e5ad444f18c6084205),(15,p 0x16b583)] [])
theorem t1015_ok : checkTreeNode 12 85 5 [0,1,0,0,3,0,0,0,0,2,0] [4] [] t1015 = true := by
  decide +kernel
def t986 : CertTree := (.branch false t3371 [(0,t3372),(2,t3373),(3,t3374),(4,t3375),(5,t3376),(7,t3377),(8,t3378)])
theorem t986_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,2,0,0,3,4] [] [] t986 = true := by
  dsimp only [t986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3371_ok,t3372_ok,t3373_ok,t3374_ok,t3375_ok,t3376_ok,t3377_ok,t3378_ok]
  decide +kernel
def t985 : CertTree := (.dual 48 [(2,p 0x172d6a16b4972d072689e68a310b),(1,p 0x172d6a16b49725072279a5883109),(2,p 0x172d6a16b49721072279a4883109),(3,p 0x172d6a16b49121071e6963863107),(1,p 0x2e5ad421081a5884205),(15,p 0x16b583)] [])
theorem t985_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,2,0,4,3,0] [] [] t985 = true := by
  decide +kernel
def t984 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a502d272689e68a310b),(1,p 0x172d6a2e5a5025272279a5883109),(2,p 0xb96b5172d282279a4883109),(3,p 0x2e5ad42d291e6963863107),(1,p 0x172d6a1a5884205),(15,p 0x16b583)] [])
theorem t984_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,2,4,0,3,0] [] [] t984 = true := by
  decide +kernel
def t983 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96838941889e68a310b),(1,p 0x172d6a2eb92838841879a5883109),(2,p 0x172d6a2eb90838841879a4883109),(3,p 0xb96b51744841c6963863107),(1,p 0xb96b5084205884205),(15,p 0x16b583)] [])
theorem t983_ok : checkTreeNode 12 85 5 [0,1,0,0,0,4,2,0,0,3,0] [] [] t983 = true := by
  decide +kernel
def t982 : CertTree := (.dual 10001 [(714,p 0x172d6a2eb96839120c51e68c310b),(715,p 0x172d6a2ea90838f1cc5163863107),(4285,p 0x16b583)] [])
theorem t982_ok : checkTreeNode 12 85 5 [0,1,0,0,4,0,2,0,0,3,0] [] [] t982 = true := by
  decide +kernel
def t981 : CertTree := (.dual 8 [(1,p 0x172d6a2eb9483913c729058a3109),(1,p 0x172d6a0c6305),(2,p 0x16b583)] [])
theorem t981_ok : checkTreeNode 12 85 5 [0,1,0,4,0,0,2,0,0,3,0] [] [] t981 = true := by
  decide +kernel
def t980 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839344f18830a410b),(1,p 0x172d6a2eb9283913cd1483084109),(2,p 0x172d6a2eb9083913cd1083084109),(3,p 0x2e5ad45d121071e68a4207),(1,p 0x2e5ad421081a5884205),(15,p 0x16b583)] [])
theorem t980_ok : checkTreeNode 12 85 5 [0,1,4,0,0,0,2,0,0,3,0] [] [] t980 = true := by
  decide +kernel
def t979 : CertTree := (.dual 10001 [(714,p 0x172d6a2eb96839544f2c518828c2),(715,p 0x172d6a2e890838f3cb24418818c2),(4285,p 0x5ad6)] [])
theorem t979_ok : checkTreeNode 12 85 5 [4,1,0,0,0,0,2,0,0,3,0] [] [] t979 = true := by
  decide +kernel
def t978 : CertTree := (.dual 48 [(2,p 0x2e5ad45d72d072689e68a310b),(1,p 0x2e5ad45d725072279a5883109),(2,p 0x2e5ad45d721072279a4883109),(3,p 0x2e5ad45d121071e6963863107),(1,p 0x2e5ad421081a5884205),(15,p 0x16b583)] [])
theorem t978_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,2,0,0,3,0] [4] [] t978 = true := by
  decide +kernel
def t243 : CertTree := (.dual 48 [(2,p 0x2ebaebae9a2394818a3162882),(1,p 0x2ebaeba689e314814a3122082),(2,p 0x175d75d144f18a4122082),(3,p 0x175d74513cd14a40e1882),(1,p 0xb96a5113cd14a50a1082),(15,p 0x5ad6)] [])
theorem t243_ok : checkTreeNode 12 85 4 [2,0,1,3,0,0,0,0,0,0,0] [] [] t243 = true := by
  decide +kernel
def t242 : CertTree := (.dual 10000 [(64,p 0x2ebaeba689e68c41852082902),(1019,p 0x2ebaeba689e68a41842082102),(63,p 0x2ebae9a689e68a41842082102),(128,p 0x2ebae9a289e58841842082102),(382,p 0x2ebae8a279a2908),(382,p 0x2eba689e69a2108),(64,p 0xbaa9a279a314a),(382,p 0x17294a2279a294a),(2739,p 0x5ad6)] [])
theorem t242_ok : checkTreeNode 12 85 4 [2,3,1,0,0,0,0,0,0,0,0] [] [] t242 = true := by
  decide +kernel
def t241 : CertTree := (.dual 48 [(2,p 0x5d75d75d344f1883162882),(1,p 0x5d75d74d13cd1483122082),(2,p 0x5d75d74513cd1083122082),(3,p 0x175d74513cd14840e1882),(1,p 0x2e5a9444f34b10840a1082),(15,p 0x5ad6)] [])
theorem t241_ok : checkTreeNode 12 85 4 [2,0,1,0,0,0,0,0,0,0,0] [3] [] t241 = true := by
  decide +kernel
def t233 : CertTree := (.dual 10002 [(357,p 0x175d74d13cd14830a4109),(357,p 0x175d74d13cd1483084109),(357,p 0x175d34d13cb1483084109),(358,p 0x175d34d13c91083084109),(1071,p 0x2e9a279a6884207),(357,p 0x174d11ce70a5287)] [])
theorem t233_ok : checkTreeNode 12 85 4 [0,1,3,0,0,0,0,0,0,0,2] [] [] t233 = true := by
  decide +kernel
def t231 : CertTree := (.dual 48 [(2,p 0x2ebaeba689e68a310b),(1,p 0x2ebae9a279a5883109),(2,p 0x2ebae8a279a4883109),(3,p 0x2eba289e6963863107),(1,p 0x2d4a2279a5884205),(15,p 0x3)] [])
theorem t231_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,0,0,0,0,2] [3] [] t231 = true := by
  decide +kernel
def t229 : CertTree := (.dual 10 [(1,p 0x2e5ad42d692e9a279a5883109),(1,p 0x2e5ad42d692289e6963863107),(1,p 0x172d6a2279a5884205),(1,p 0x16b583)] [])
theorem t229_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,0,0,3,2,0] [] [] t229 = true := by
  decide +kernel
def t228 : CertTree := (.dual 10003 [(455,p 0x2e5ad45cb4a0aa289a58a3109),(454,p 0x2e5ad45cb4a09a289a58a3109),(455,p 0x2e5ad45cb4a09a289a4883109),(454,p 0x172d6a0c6305),(3637,p 0x16b583)] [])
theorem t228_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,0,3,0,2,0] [] [] t228 = true := by
  decide +kernel
def t227 : CertTree := (.branch false t1024 [(0,t1025),(2,t1026),(3,t1027),(4,t1028),(5,t1029),(7,t1030),(8,t1031),(10,t1032)])
theorem t227_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,3,0,0,2,0] [] [] t227 = true := by
  dsimp only [t227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1024_ok,t1025_ok,t1026_ok,t1027_ok,t1028_ok,t1029_ok,t1030_ok,t1031_ok,t1032_ok]
  decide +kernel
def t226 : CertTree := (.dual 5 [(1,p 0x2e5ad45d544839879a4883107),(2,p 0x16b583)] [])
theorem t226_ok : checkTreeNode 12 85 4 [0,1,0,0,0,3,0,0,0,2,0] [] [] t226 = true := by
  decide +kernel
def t225 : CertTree := (.branch false t1015 [(0,t1016),(2,t1017),(3,t1018),(5,t1019),(6,t1020),(7,t1021),(8,t1022),(10,t1023)])
theorem t225_ok : checkTreeNode 12 85 4 [0,1,0,0,3,0,0,0,0,2,0] [] [] t225 = true := by
  dsimp only [t225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1015_ok,t1016_ok,t1017_ok,t1018_ok,t1019_ok,t1020_ok,t1021_ok,t1022_ok,t1023_ok]
  decide +kernel
def t224 : CertTree := (.dual 8 [(1,p 0x2e5ad45d75513c729058a3109),(1,p 0x172d6a0c6305),(2,p 0x16b583)] [])
theorem t224_ok : checkTreeNode 12 85 4 [0,1,0,3,0,0,0,0,0,2,0] [] [] t224 = true := by
  decide +kernel
def t223 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d344f18830a410b),(1,p 0x2e5ad45d74d13cd1483084109),(2,p 0x2e5ad45d74513cd1083084109),(3,p 0x5cb5a8ba289e68a4207),(1,p 0x172d6a2279a5884205),(15,p 0x16b583)] [])
theorem t223_ok : checkTreeNode 12 85 4 [0,1,3,0,0,0,0,0,0,2,0] [] [] t223 = true := by
  decide +kernel
def t221 : CertTree := (.dual 48 [(2,p 0x5cb5a8baeba689e68a310b),(1,p 0x5cb5a8bae9a279a5883109),(2,p 0x5cb5a8bae8a279a4883109),(3,p 0x5cb5a8ba289e6963863107),(1,p 0x172d6a2279a5884205),(15,p 0x16b583)] [])
theorem t221_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,0,0,0,2,0] [3] [] t221 = true := by
  decide +kernel
def t219 : CertTree := (.dual 10 [(1,p 0x2e5ad42d692e9a279a5883109),(1,p 0x2e5ad42d692289e6963863107),(1,p 0x172d6a2279a5884205),(1,p 0x16b583)] [])
theorem t219_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,0,0,2,3,0] [] [] t219 = true := by
  decide +kernel
def t218 : CertTree := (.dual 48 [(2,p 0x2eb96a48b520ba689e68a310b),(1,p 0x2eb96a48b5209a279a5883109),(2,p 0x2eb96a48b5208a279a4883109),(3,p 0x175cb52489e6963863107),(1,p 0x5cb52879a5884205),(15,p 0x16b583)] [])
theorem t218_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,0,3,2,0,0] [] [] t218 = true := by
  decide +kernel
def t217 : CertTree := (.dual 10003 [(105,p 0x2eb96a4972d072e99e78e310f),(93,p 0x2eb96a4972d072a79e58a310b),(513,p 0x2eb96a4972d072679e58a310b),(93,p 0x2eb96a4972d072679e4883109),(24,p 0x2eb96a49325072679e4883109),(652,p 0x2eb96a49121071e6963863107),(105,p 0x5d72d491e5923863107),(35,p 0xbae5a921cc6084205),(3427,p 0x16b583)] [])
theorem t217_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,3,0,2,0,0] [] [] t217 = true := by
  decide +kernel
def t216 : CertTree := (.dual 10001 [(127,p 0x2eb96a4975cb398aa678e310f),(126,p 0x2eb96a4975cb39899e68c310d),(253,p 0x2eb96a4974c839879a5883109),(633,p 0x2eb96a49744839879a4883109),(507,p 0x2eb96a4913c73986923863105),(3417,p 0x16b583)] [])
theorem t216_ok : checkTreeNode 12 85 4 [0,1,0,0,0,3,0,0,2,0,0] [] [] t216 = true := by
  decide +kernel
def t215 : CertTree := (.dual 10003 [(93,p 0x2eb96a4975d324c51e68a310b),(561,p 0x2eb96a4975d320c51e68a310b),(94,p 0x2eb96a4975d320c51e58a310b),(327,p 0x2eb96a4933cf1cc5163863107),(514,p 0x2eb96a4933cd18c5163863107),(93,p 0x2eb96a48f3463145863185),(94,p 0x5d729490e7385),(3271,p 0x16b583)] [])
theorem t215_ok : checkTreeNode 12 85 4 [0,1,0,0,3,0,0,0,2,0,0] [] [] t215 = true := by
  decide +kernel
def t214 : CertTree := (.dual 10000 [(222,p 0x2eb96a4975d344729068a310b),(111,p 0x2eb96a4974d13c72905883109),(889,p 0x2eb96a4974d13c62905883109),(111,p 0x2eb96a4954cf3c62905883109),(389,p 0x175cb52479e58a5205),(111,p 0x5ca52878c6305),(223,p 0x2d6b0c6305),(3000,p 0x16b583)] [])
theorem t214_ok : checkTreeNode 12 85 4 [0,1,0,3,0,0,0,0,2,0,0] [] [] t214 = true := by
  decide +kernel
def t213 : CertTree := (.dual 48 [(2,p 0x2eb96a4975d344f18830a410b),(1,p 0x2eb96a4974d13cd1483084109),(2,p 0x2eb96a4974513cd1083084109),(3,p 0x5d72d492289e68a4207),(1,p 0x172d4a2279a5884205),(15,p 0x16b583)] [])
theorem t213_ok : checkTreeNode 12 85 4 [0,1,3,0,0,0,0,0,2,0,0] [] [] t213 = true := by
  decide +kernel
def t212 : CertTree := (.dual 10000 [(909,p 0x2eb96a4975533cf2c518820c2),(909,p 0x2eb96a4933cf34b1c318818c2),(3637,p 0x5ad6)] [])
theorem t212_ok : checkTreeNode 12 85 4 [3,1,0,0,0,0,0,0,2,0,0] [] [] t212 = true := by
  decide +kernel
def t211 : CertTree := (.dual 48 [(2,p 0x5d72d492eba689e68a310b),(1,p 0x5d72d492e9a279a5883109),(2,p 0x5d72d492e8a279a4883109),(3,p 0x5d72d492289e6963863107),(1,p 0x172d4a2279a5884205),(15,p 0x16b583)] [])
theorem t211_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,0,0,2,0,0] [3] [] t211 = true := by
  decide +kernel
def t199 : CertTree := (.branch false t978 [(0,t979),(2,t980),(3,t981),(4,t982),(5,t983),(7,t984),(8,t985),(10,t986)])
theorem t199_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,2,0,0,3,0] [] [] t199 = true := by
  dsimp only [t199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t978_ok,t979_ok,t980_ok,t981_ok,t982_ok,t983_ok,t984_ok,t985_ok,t986_ok]
  decide +kernel
end Pure12L85
