import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210651 : CertTree := (.conflictDup 0 3 7 9)
theorem t210651_ok : checkTreeNode 12 85 17 [1,11,10,4,0,5,3,16,6,7,2] [] [] t210651 = true := by
  decide +kernel
def t210650 : CertTree := (.conflictDup 1 3 4 6)
theorem t210650_ok : checkTreeNode 12 85 17 [1,11,10,4,16,5,3,0,6,7,2] [] [] t210650 = true := by
  decide +kernel
def t210649 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t210649_ok : checkTreeNode 12 85 17 [1,11,10,4,0,5,3,0,6,7,2] [16] [] t210649 = true := by
  decide +kernel
def t209513 : CertTree := (.branch false t210649 [(4,t210650),(7,t210651)])
theorem t209513_ok : checkTreeNode 12 85 16 [1,11,10,4,0,5,3,0,6,7,2] [] [] t209513 = true := by
  dsimp only [t209513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210649_ok,t210650_ok,t210651_ok]
  decide +kernel
def t205728 : CertTree := (.advance 8 11 t209513)
theorem t205728_ok : checkTreeNode 12 85 15 [1,11,10,4,0,5,3,0,6,7,2] [] [] t205728 = true := by
  dsimp only [t205728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209513_ok]
  decide +kernel
def t205727 : CertTree := (.conflictDup 4 7 7 9)
theorem t205727_ok : checkTreeNode 12 85 15 [1,10,0,4,12,5,3,14,6,7,2] [] [] t205727 = true := by
  decide +kernel
def t205726 : CertTree := (.conflictDup 1 3 3 7)
theorem t205726_ok : checkTreeNode 12 85 15 [1,10,14,4,12,5,3,0,6,7,2] [] [] t205726 = true := by
  decide +kernel
def t205725 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t205725_ok : checkTreeNode 12 85 15 [1,10,0,4,12,5,3,0,6,7,2] [14] [] t205725 = true := by
  decide +kernel
def t205724 : CertTree := (.conflictDup 0 4 7 10)
theorem t205724_ok : checkTreeNode 12 85 15 [1,10,12,4,0,5,3,14,6,7,2] [] [] t205724 = true := by
  decide +kernel
def t205723 : CertTree := (.conflictDup 1 3 4 7)
theorem t205723_ok : checkTreeNode 12 85 15 [1,10,12,4,14,5,3,0,6,7,2] [] [] t205723 = true := by
  decide +kernel
def t205722 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t205722_ok : checkTreeNode 12 85 15 [1,10,12,4,0,5,3,0,6,7,2] [14] [] t205722 = true := by
  decide +kernel
def t205721 : CertTree := (.conflictDup 3 6 8 11)
theorem t205721_ok : checkTreeNode 12 85 15 [1,6,0,4,14,5,3,10,12,9,2] [] [] t205721 = true := by
  decide +kernel
def t205720 : CertTree := (.conflictDup 0 3 8 10)
theorem t205720_ok : checkTreeNode 12 85 15 [1,6,14,4,0,5,3,10,12,9,2] [] [] t205720 = true := by
  decide +kernel
def t205719 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205719_ok : checkTreeNode 12 85 15 [1,6,0,4,0,5,3,10,12,9,2] [14] [] t205719 = true := by
  decide +kernel
def t195727 : CertTree := (.advance 2 4 t205728)
theorem t195727_ok : checkTreeNode 12 85 14 [1,11,10,4,0,5,3,0,6,7,2] [] [] t195727 = true := by
  dsimp only [t195727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205728_ok]
  decide +kernel
def t195726 : CertTree := (.branch false t205725 [(2,t205726),(7,t205727)])
theorem t195726_ok : checkTreeNode 12 85 14 [1,10,0,4,12,5,3,0,6,7,2] [] [] t195726 = true := by
  dsimp only [t195726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205725_ok,t205726_ok,t205727_ok]
  decide +kernel
def t195725 : CertTree := (.branch false t205722 [(4,t205723),(7,t205724)])
theorem t195725_ok : checkTreeNode 12 85 14 [1,10,12,4,0,5,3,0,6,7,2] [] [] t195725 = true := by
  dsimp only [t195725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205722_ok,t205723_ok,t205724_ok]
  decide +kernel
def t195724 : CertTree := (.conflictDup 4 7 8 11)
theorem t195724_ok : checkTreeNode 12 85 14 [1,6,0,4,13,5,3,12,10,9,2] [] [] t195724 = true := by
  decide +kernel
def t195723 : CertTree := (.conflictDup 1 3 8 10)
theorem t195723_ok : checkTreeNode 12 85 14 [1,6,13,4,0,5,3,12,10,9,2] [] [] t195723 = true := by
  decide +kernel
def t195722 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195722_ok : checkTreeNode 12 85 14 [1,6,0,4,0,5,3,12,10,9,2] [13] [] t195722 = true := by
  decide +kernel
def t195721 : CertTree := (.branch false t205719 [(2,t205720),(4,t205721)])
theorem t195721_ok : checkTreeNode 12 85 14 [1,6,0,4,0,5,3,10,12,9,2] [] [] t195721 = true := by
  dsimp only [t195721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205719_ok,t205720_ok,t205721_ok]
  decide +kernel
def t195720 : CertTree := (.conflictDup 0 4 8 11)
theorem t195720_ok : checkTreeNode 12 85 14 [1,11,5,4,0,7,3,0,13,6,2] [] [] t195720 = true := by
  decide +kernel
def t195719 : CertTree := (.conflictDup 1 3 6 8)
theorem t195719_ok : checkTreeNode 12 85 14 [1,11,5,4,0,7,3,13,0,6,2] [] [] t195719 = true := by
  decide +kernel
def t195718 : CertTree := (.conflictDup 1 4 4 6)
theorem t195718_ok : checkTreeNode 12 85 14 [1,11,5,4,13,7,3,0,0,6,2] [] [] t195718 = true := by
  decide +kernel
def t195717 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t195717_ok : checkTreeNode 12 85 14 [1,11,5,4,0,7,3,0,0,6,2] [13] [] t195717 = true := by
  decide +kernel
def t175146 : CertTree := (.advance 8 10 t195727)
theorem t175146_ok : checkTreeNode 12 85 13 [1,11,10,4,0,5,3,0,6,7,2] [] [] t175146 = true := by
  dsimp only [t175146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195727_ok]
  decide +kernel
def t175145 : CertTree := (.conflictDup 6 8 8 11)
theorem t175145_ok : checkTreeNode 12 85 13 [1,10,0,4,0,5,3,12,6,7,2] [] [] t175145 = true := by
  decide +kernel
def t175144 : CertTree := (.advance 8 10 t195726)
theorem t175144_ok : checkTreeNode 12 85 13 [1,10,0,4,12,5,3,0,6,7,2] [] [] t175144 = true := by
  dsimp only [t175144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195726_ok]
  decide +kernel
def t175143 : CertTree := (.advance 8 10 t195725)
theorem t175143_ok : checkTreeNode 12 85 13 [1,10,12,4,0,5,3,0,6,7,2] [] [] t175143 = true := by
  dsimp only [t175143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195725_ok]
  decide +kernel
def t175142 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t175142_ok : checkTreeNode 12 85 13 [1,10,0,4,0,5,3,0,6,7,2] [12] [] t175142 = true := by
  decide +kernel
def t175141 : CertTree := (.conflictDup 5 8 8 11)
theorem t175141_ok : checkTreeNode 12 85 13 [1,0,6,4,0,5,3,12,11,7,2] [] [] t175141 = true := by
  decide +kernel
def t175140 : CertTree := (.conflictDup 4 7 8 11)
theorem t175140_ok : checkTreeNode 12 85 13 [1,0,6,4,12,5,3,0,11,7,2] [] [] t175140 = true := by
  decide +kernel
def t175139 : CertTree := (.conflictDup 1 3 8 10)
theorem t175139_ok : checkTreeNode 12 85 13 [1,12,6,4,0,5,3,0,11,7,2] [] [] t175139 = true := by
  decide +kernel
def t175138 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t175138_ok : checkTreeNode 12 85 13 [1,0,6,4,0,5,3,0,11,7,2] [12] [] t175138 = true := by
  decide +kernel
def t175137 : CertTree := (.branch false t195722 [(2,t195723),(4,t195724)])
theorem t175137_ok : checkTreeNode 12 85 13 [1,6,0,4,0,5,3,12,10,9,2] [] [] t175137 = true := by
  dsimp only [t175137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195722_ok,t195723_ok,t195724_ok]
  decide +kernel
def t175136 : CertTree := (.conflictDup 3 6 8 11)
theorem t175136_ok : checkTreeNode 12 85 13 [1,6,0,4,12,5,3,0,10,9,2] [] [] t175136 = true := by
  decide +kernel
def t175135 : CertTree := (.conflictDup 0 3 8 10)
theorem t175135_ok : checkTreeNode 12 85 13 [1,6,12,4,0,5,3,0,10,9,2] [] [] t175135 = true := by
  decide +kernel
def t175134 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t175134_ok : checkTreeNode 12 85 13 [1,6,0,4,0,5,3,0,10,9,2] [12] [] t175134 = true := by
  decide +kernel
def t175133 : CertTree := (.advance 6 8 t195721)
theorem t175133_ok : checkTreeNode 12 85 13 [1,6,0,4,0,5,3,10,12,9,2] [] [] t175133 = true := by
  dsimp only [t175133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195721_ok]
  decide +kernel
def t175132 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t175132_ok : checkTreeNode 12 85 13 [1,6,0,4,12,5,3,10,0,9,2] [] [] t175132 = true := by
  decide +kernel
def t175131 : CertTree := (.conflictDup 1 3 5 8)
theorem t175131_ok : checkTreeNode 12 85 13 [1,6,12,4,0,5,3,10,0,9,2] [] [] t175131 = true := by
  decide +kernel
def t175130 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t175130_ok : checkTreeNode 12 85 13 [1,6,0,4,0,5,3,10,0,9,2] [12] [] t175130 = true := by
  decide +kernel
def t175129 : CertTree := (.conflictDup 6 8 8 11)
theorem t175129_ok : checkTreeNode 12 85 13 [1,10,0,4,5,0,3,12,7,6,2] [] [] t175129 = true := by
  decide +kernel
def t175128 : CertTree := (.conflictDup 5 7 8 11)
theorem t175128_ok : checkTreeNode 12 85 13 [1,10,0,4,5,12,3,0,7,6,2] [] [] t175128 = true := by
  decide +kernel
def t175127 : CertTree := (.dual 8 [(1,p 0x5ca41c88e62873103186)] [])
theorem t175127_ok : checkTreeNode 12 85 13 [1,10,12,4,5,0,3,0,7,6,2] [] [] t175127 = true := by
  decide +kernel
def t175126 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t175126_ok : checkTreeNode 12 85 13 [1,10,0,4,5,0,3,0,7,6,2] [12] [] t175126 = true := by
  decide +kernel
def t175125 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t175125_ok : checkTreeNode 12 85 13 [1,6,0,4,5,0,3,12,11,8,2] [] [] t175125 = true := by
  decide +kernel
def t175124 : CertTree := (.conflictDup 3 6 8 11)
theorem t175124_ok : checkTreeNode 12 85 13 [1,6,0,4,5,12,3,0,11,8,2] [] [] t175124 = true := by
  decide +kernel
def t175123 : CertTree := (.conflictDup 2 5 8 11)
theorem t175123_ok : checkTreeNode 12 85 13 [1,6,12,4,5,0,3,0,11,8,2] [] [] t175123 = true := by
  decide +kernel
def t175122 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t175122_ok : checkTreeNode 12 85 13 [1,6,0,4,5,0,3,0,11,8,2] [12] [] t175122 = true := by
  decide +kernel
def t175121 : CertTree := (.dual 9 [(1,p 0x1e39481ca3122082)] [])
theorem t175121_ok : checkTreeNode 12 85 13 [1,0,5,4,0,7,3,12,11,6,2] [] [] t175121 = true := by
  decide +kernel
def t175120 : CertTree := (.conflictDup 4 6 8 11)
theorem t175120_ok : checkTreeNode 12 85 13 [1,0,5,4,12,7,3,0,11,6,2] [] [] t175120 = true := by
  decide +kernel
def t175119 : CertTree := (.conflictDup 1 3 8 10)
theorem t175119_ok : checkTreeNode 12 85 13 [1,12,5,4,0,7,3,0,11,6,2] [] [] t175119 = true := by
  decide +kernel
def t175118 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t175118_ok : checkTreeNode 12 85 13 [1,0,5,4,0,7,3,0,11,6,2] [12] [] t175118 = true := by
  decide +kernel
def t175117 : CertTree := (.dual 9 [(1,p 0x1e39481ca3122082)] [])
theorem t175117_ok : checkTreeNode 12 85 13 [1,0,5,4,0,7,3,11,12,6,2] [] [] t175117 = true := by
  decide +kernel
def t175116 : CertTree := (.conflictDup 2 5 5 8)
theorem t175116_ok : checkTreeNode 12 85 13 [1,0,5,4,12,7,3,11,0,6,2] [] [] t175116 = true := by
  decide +kernel
def t175115 : CertTree := (.conflictDup 1 4 5 8)
theorem t175115_ok : checkTreeNode 12 85 13 [1,12,5,4,0,7,3,11,0,6,2] [] [] t175115 = true := by
  decide +kernel
def t175114 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t175114_ok : checkTreeNode 12 85 13 [1,0,5,4,0,7,3,11,0,6,2] [12] [] t175114 = true := by
  decide +kernel
def t175113 : CertTree := (.branch false t195717 [(4,t195718),(7,t195719),(8,t195720)])
theorem t175113_ok : checkTreeNode 12 85 13 [1,11,5,4,0,7,3,0,0,6,2] [] [] t175113 = true := by
  dsimp only [t175113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195717_ok,t195718_ok,t195719_ok,t195720_ok]
  decide +kernel
def t141438 : CertTree := (.conflictDup 2 4 6 8)
theorem t141438_ok : checkTreeNode 12 85 12 [1,0,10,4,0,5,3,11,6,7,2] [] [] t141438 = true := by
  decide +kernel
def t141437 : CertTree := (.conflictDup 3 5 8 11)
theorem t141437_ok : checkTreeNode 12 85 12 [1,0,10,4,11,5,3,0,6,7,2] [] [] t141437 = true := by
  decide +kernel
def t141436 : CertTree := (.advance 0 2 t175146)
theorem t141436_ok : checkTreeNode 12 85 12 [1,11,10,4,0,5,3,0,6,7,2] [] [] t141436 = true := by
  dsimp only [t141436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175146_ok]
  decide +kernel
def t141435 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t141435_ok : checkTreeNode 12 85 12 [1,0,10,4,0,5,3,0,6,7,2] [11] [] t141435 = true := by
  decide +kernel
def t141434 : CertTree := (.branch false t175142 [(2,t175143),(4,t175144),(7,t175145)])
theorem t141434_ok : checkTreeNode 12 85 12 [1,10,0,4,0,5,3,0,6,7,2] [] [] t141434 = true := by
  dsimp only [t141434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175142_ok,t175143_ok,t175144_ok,t175145_ok]
  decide +kernel
def t141433 : CertTree := (.branch false t175138 [(1,t175139),(4,t175140),(7,t175141)])
theorem t141433_ok : checkTreeNode 12 85 12 [1,0,6,4,0,5,3,0,11,7,2] [] [] t141433 = true := by
  dsimp only [t141433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175138_ok,t175139_ok,t175140_ok,t175141_ok]
  decide +kernel
def t141432 : CertTree := (.dual 9996 [(526,p 0x5cb4a05a4e2d262241481ca31a3082),(263,p 0x5cb4a04a4e25261e394818a3122082),(1579,p 0x25290a1082)] [])
theorem t141432_ok : checkTreeNode 12 85 12 [1,0,6,4,0,5,3,11,0,7,2] [] [] t141432 = true := by
  decide +kernel
def t141431 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t141431_ok : checkTreeNode 12 85 12 [1,0,6,4,11,5,3,0,0,7,2] [] [] t141431 = true := by
  decide +kernel
def t141430 : CertTree := (.dual 10003 [(1429,p 0x174c941c420c3c72902946),(2857,p 0x264210)] [])
theorem t141430_ok : checkTreeNode 12 85 12 [1,11,6,4,0,5,3,0,0,7,2] [] [] t141430 = true := by
  decide +kernel
def t141429 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t141429_ok : checkTreeNode 12 85 12 [1,0,6,4,0,5,3,0,0,7,2] [11] [] t141429 = true := by
  decide +kernel
def t141428 : CertTree := (.branch false t175134 [(2,t175135),(4,t175136),(7,t175137)])
theorem t141428_ok : checkTreeNode 12 85 12 [1,6,0,4,0,5,3,0,10,9,2] [] [] t141428 = true := by
  dsimp only [t141428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175134_ok,t175135_ok,t175136_ok,t175137_ok]
  decide +kernel
def t141427 : CertTree := (.branch false t175130 [(2,t175131),(4,t175132),(8,t175133)])
theorem t141427_ok : checkTreeNode 12 85 12 [1,6,0,4,0,5,3,10,0,9,2] [] [] t141427 = true := by
  dsimp only [t141427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175130_ok,t175131_ok,t175132_ok,t175133_ok]
  decide +kernel
def t141426 : CertTree := (.conflictDup 5 8 8 10)
theorem t141426_ok : checkTreeNode 12 85 12 [1,6,0,4,0,5,3,11,9,10,2] [] [] t141426 = true := by
  decide +kernel
def t141425 : CertTree := (.conflictDup 4 7 8 10)
theorem t141425_ok : checkTreeNode 12 85 12 [1,6,0,4,11,5,3,0,9,10,2] [] [] t141425 = true := by
  decide +kernel
def t141424 : CertTree := (.conflictDup 1 4 8 11)
theorem t141424_ok : checkTreeNode 12 85 12 [1,6,11,4,0,5,3,0,9,10,2] [] [] t141424 = true := by
  decide +kernel
def t141423 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141423_ok : checkTreeNode 12 85 12 [1,6,0,4,0,5,3,0,9,10,2] [11] [] t141423 = true := by
  decide +kernel
def t141422 : CertTree := (.branch false t175126 [(2,t175127),(5,t175128),(7,t175129)])
theorem t141422_ok : checkTreeNode 12 85 12 [1,10,0,4,5,0,3,0,7,6,2] [] [] t141422 = true := by
  dsimp only [t141422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175126_ok,t175127_ok,t175128_ok,t175129_ok]
  decide +kernel
def t141421 : CertTree := (.dual 5001 [(469,p 0x44831439882c518828c2),(156,p 0x44831439882c318818c2)] [])
theorem t141421_ok : checkTreeNode 12 85 12 [1,7,0,4,5,0,3,11,6,10,2] [] [] t141421 = true := by
  decide +kernel
def t141420 : CertTree := (.conflictDup 4 6 8 10)
theorem t141420_ok : checkTreeNode 12 85 12 [1,7,0,4,5,11,3,0,6,10,2] [] [] t141420 = true := by
  decide +kernel
def t141419 : CertTree := (.conflictDup 1 3 8 11)
theorem t141419_ok : checkTreeNode 12 85 12 [1,7,11,4,5,0,3,0,6,10,2] [] [] t141419 = true := by
  decide +kernel
def t141418 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141418_ok : checkTreeNode 12 85 12 [1,7,0,4,5,0,3,0,6,10,2] [11] [] t141418 = true := by
  decide +kernel
def t141417 : CertTree := (.branch false t175122 [(2,t175123),(5,t175124),(7,t175125)])
theorem t141417_ok : checkTreeNode 12 85 12 [1,6,0,4,5,0,3,0,11,8,2] [] [] t141417 = true := by
  dsimp only [t141417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175122_ok,t175123_ok,t175124_ok,t175125_ok]
  decide +kernel
def t141416 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t141416_ok : checkTreeNode 12 85 12 [1,6,0,4,5,0,3,11,0,8,2] [] [] t141416 = true := by
  decide +kernel
def t141415 : CertTree := (.dual 9996 [(208,p 0x5d72d0712830841442083c718838c2),(625,p 0x5d72d0712830841442083c518828c2)] [])
theorem t141415_ok : checkTreeNode 12 85 12 [1,6,0,4,5,11,3,0,0,8,2] [] [] t141415 = true := by
  decide +kernel
def t141414 : CertTree := (.dual 9 [(1,p 0x175ca41c89062873103186)] [])
theorem t141414_ok : checkTreeNode 12 85 12 [1,6,11,4,5,0,3,0,0,8,2] [] [] t141414 = true := by
  decide +kernel
def t141413 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141413_ok : checkTreeNode 12 85 12 [1,6,0,4,5,0,3,0,0,8,2] [11] [] t141413 = true := by
  decide +kernel
def t141412 : CertTree := (.dual 5001 [(469,p 0x44831439882c518828c2),(156,p 0x44831439882c318818c2)] [])
theorem t141412_ok : checkTreeNode 12 85 12 [1,6,0,4,5,0,3,11,8,10,2] [] [] t141412 = true := by
  decide +kernel
def t141411 : CertTree := (.conflictDup 3 6 8 11)
theorem t141411_ok : checkTreeNode 12 85 12 [1,6,0,4,5,11,3,0,8,10,2] [] [] t141411 = true := by
  decide +kernel
def t141410 : CertTree := (.conflictDup 2 5 8 11)
theorem t141410_ok : checkTreeNode 12 85 12 [1,6,11,4,5,0,3,0,8,10,2] [] [] t141410 = true := by
  decide +kernel
def t141409 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141409_ok : checkTreeNode 12 85 12 [1,6,0,4,5,0,3,0,8,10,2] [11] [] t141409 = true := by
  decide +kernel
def t141408 : CertTree := (.branch false t175118 [(1,t175119),(4,t175120),(7,t175121)])
theorem t141408_ok : checkTreeNode 12 85 12 [1,0,5,4,0,7,3,0,11,6,2] [] [] t141408 = true := by
  dsimp only [t141408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175118_ok,t175119_ok,t175120_ok,t175121_ok]
  decide +kernel
def t141407 : CertTree := (.branch false t175114 [(1,t175115),(4,t175116),(8,t175117)])
theorem t141407_ok : checkTreeNode 12 85 12 [1,0,5,4,0,7,3,11,0,6,2] [] [] t141407 = true := by
  dsimp only [t141407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175114_ok,t175115_ok,t175116_ok,t175117_ok]
  decide +kernel
def t141406 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t141406_ok : checkTreeNode 12 85 12 [1,0,5,4,11,7,3,0,0,6,2] [] [] t141406 = true := by
  decide +kernel
def t141405 : CertTree := (.advance 0 2 t175113)
theorem t141405_ok : checkTreeNode 12 85 12 [1,11,5,4,0,7,3,0,0,6,2] [] [] t141405 = true := by
  dsimp only [t141405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175113_ok]
  decide +kernel
def t141404 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t141404_ok : checkTreeNode 12 85 12 [1,0,5,4,0,7,3,0,0,6,2] [11] [] t141404 = true := by
  decide +kernel
def t102459 : CertTree := (.conflictDup 6 8 8 10)
theorem t102459_ok : checkTreeNode 12 85 11 [1,0,0,4,0,5,3,10,6,7,2] [] [] t102459 = true := by
  decide +kernel
def t102458 : CertTree := (.conflictDup 4 6 8 11)
theorem t102458_ok : checkTreeNode 12 85 11 [1,0,0,4,10,5,3,0,6,7,2] [] [] t102458 = true := by
  decide +kernel
def t102457 : CertTree := (.branch false t141435 [(1,t141436),(4,t141437),(7,t141438)])
theorem t102457_ok : checkTreeNode 12 85 11 [1,0,10,4,0,5,3,0,6,7,2] [] [] t102457 = true := by
  dsimp only [t102457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141435_ok,t141436_ok,t141437_ok,t141438_ok]
  decide +kernel
def t102456 : CertTree := (.advance 0 2 t141434)
theorem t102456_ok : checkTreeNode 12 85 11 [1,10,0,4,0,5,3,0,6,7,2] [] [] t102456 = true := by
  dsimp only [t102456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141434_ok]
  decide +kernel
def t102455 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t102455_ok : checkTreeNode 12 85 11 [1,0,0,4,0,5,3,0,6,7,2] [10] [] t102455 = true := by
  decide +kernel
def t102454 : CertTree := (.branch false t141429 [(1,t141430),(4,t141431),(7,t141432),(8,t141433)])
theorem t102454_ok : checkTreeNode 12 85 11 [1,0,6,4,0,5,3,0,0,7,2] [] [] t102454 = true := by
  dsimp only [t102454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141429_ok,t141430_ok,t141431_ok,t141432_ok,t141433_ok]
  decide +kernel
def t102453 : CertTree := (.advance 9 11 t141428)
theorem t102453_ok : checkTreeNode 12 85 11 [1,6,0,4,0,5,3,0,10,9,2] [] [] t102453 = true := by
  dsimp only [t102453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141428_ok]
  decide +kernel
def t102452 : CertTree := (.advance 9 11 t141427)
theorem t102452_ok : checkTreeNode 12 85 11 [1,6,0,4,0,5,3,10,0,9,2] [] [] t102452 = true := by
  dsimp only [t102452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141427_ok]
  decide +kernel
def t102451 : CertTree := (.dual 10004 [(556,p 0x5d72d071683094144a083c718838c2),(277,p 0x174c841c420c24418820c2),(1111,p 0x4a52)] [])
theorem t102451_ok : checkTreeNode 12 85 11 [1,6,0,4,10,5,3,0,0,9,2] [] [] t102451 = true := by
  decide +kernel
def t102450 : CertTree := (.dual 5 [(1,p 0xba64a0e21061e3148)] [])
theorem t102450_ok : checkTreeNode 12 85 11 [1,6,10,4,0,5,3,0,0,9,2] [] [] t102450 = true := by
  decide +kernel
def t102449 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t102449_ok : checkTreeNode 12 85 11 [1,6,0,4,0,5,3,0,0,9,2] [10] [] t102449 = true := by
  decide +kernel
def t102448 : CertTree := (.branch false t141423 [(2,t141424),(4,t141425),(7,t141426)])
theorem t102448_ok : checkTreeNode 12 85 11 [1,6,0,4,0,5,3,0,9,10,2] [] [] t102448 = true := by
  dsimp only [t102448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141423_ok,t141424_ok,t141425_ok,t141426_ok]
  decide +kernel
def t102447 : CertTree := (.dual 10002 [(556,p 0x5cb5245a902d4722394824418820c2),(555,p 0x2e5a922d481e394824418820c2),(556,p 0x172d491e314824418820c2)] [])
theorem t102447_ok : checkTreeNode 12 85 11 [1,6,0,4,0,5,3,10,9,0,2] [] [] t102447 = true := by
  decide +kernel
def t102446 : CertTree := (.dual 10006 [(167,p 0xb96a4972d0716830b4144a083c718838c2),(500,p 0xb96a4972d0714830941442083c718838c2),(3500,p 0x5294)] [])
theorem t102446_ok : checkTreeNode 12 85 11 [1,6,0,4,10,5,3,0,9,0,2] [] [] t102446 = true := by
  decide +kernel
def t102445 : CertTree := (.dual 6 [(1,p 0x172d49264a0e25061e3948)] [])
theorem t102445_ok : checkTreeNode 12 85 11 [1,6,10,4,0,5,3,0,9,0,2] [] [] t102445 = true := by
  decide +kernel
def t102444 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t102444_ok : checkTreeNode 12 85 11 [1,6,0,4,0,5,3,0,9,0,2] [10] [] t102444 = true := by
  decide +kernel
def t102443 : CertTree := (.conflictDup 6 8 9 11)
theorem t102443_ok : checkTreeNode 12 85 11 [1,6,0,4,0,5,3,9,0,10,2] [] [] t102443 = true := by
  decide +kernel
def t102442 : CertTree := (.dual 10002 [(556,p 0x5cb5245a902d4722394824418820c2),(555,p 0x2e5a922d481e394824418820c2),(556,p 0x172d491e314824418820c2)] [])
theorem t102442_ok : checkTreeNode 12 85 11 [1,6,0,4,0,5,3,9,10,0,2] [] [] t102442 = true := by
  decide +kernel
def t102441 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t102441_ok : checkTreeNode 12 85 11 [1,6,0,4,10,5,3,9,0,0,2] [] [] t102441 = true := by
  decide +kernel
def t102440 : CertTree := (.conflictDup 0 3 5 8)
theorem t102440_ok : checkTreeNode 12 85 11 [1,6,10,4,0,5,3,9,0,0,2] [] [] t102440 = true := by
  decide +kernel
def t102439 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t102439_ok : checkTreeNode 12 85 11 [1,6,0,4,0,5,3,9,0,0,2] [10] [] t102439 = true := by
  decide +kernel
def t102438 : CertTree := (.conflictDup 6 8 8 10)
theorem t102438_ok : checkTreeNode 12 85 11 [1,0,0,4,5,0,3,10,7,6,2] [] [] t102438 = true := by
  decide +kernel
def t102437 : CertTree := (.conflictDup 4 6 8 11)
theorem t102437_ok : checkTreeNode 12 85 11 [1,0,0,4,5,10,3,0,7,6,2] [] [] t102437 = true := by
  decide +kernel
def t102436 : CertTree := (.dual 9 [(1,p 0x2e5a0e44731439881cc3162882)] [])
theorem t102436_ok : checkTreeNode 12 85 11 [1,0,10,4,5,0,3,0,7,6,2] [] [] t102436 = true := by
  decide +kernel
def t102435 : CertTree := (.advance 0 2 t141422)
theorem t102435_ok : checkTreeNode 12 85 11 [1,10,0,4,5,0,3,0,7,6,2] [] [] t102435 = true := by
  dsimp only [t102435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141422_ok]
  decide +kernel
def t102434 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t102434_ok : checkTreeNode 12 85 11 [1,0,0,4,5,0,3,0,7,6,2] [10] [] t102434 = true := by
  decide +kernel
def t102433 : CertTree := (.branch false t141418 [(2,t141419),(5,t141420),(7,t141421)])
theorem t102433_ok : checkTreeNode 12 85 11 [1,7,0,4,5,0,3,0,6,10,2] [] [] t102433 = true := by
  dsimp only [t102433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141418_ok,t141419_ok,t141420_ok,t141421_ok]
  decide +kernel
def t102432 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t102432_ok : checkTreeNode 12 85 11 [1,7,0,4,5,0,3,10,6,0,2] [] [] t102432 = true := by
  decide +kernel
def t102431 : CertTree := (.dual 10006 [(167,p 0xb96a4972d0716830b4144a083c718838c2),(500,p 0xb96a4972d0714830941442083c718838c2),(3500,p 0x5294)] [])
theorem t102431_ok : checkTreeNode 12 85 11 [1,7,0,4,5,10,3,0,6,0,2] [] [] t102431 = true := by
  decide +kernel
def t102430 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t102430_ok : checkTreeNode 12 85 11 [1,7,10,4,5,0,3,0,6,0,2] [] [] t102430 = true := by
  decide +kernel
def t102429 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t102429_ok : checkTreeNode 12 85 11 [1,7,0,4,5,0,3,0,6,0,2] [10] [] t102429 = true := by
  decide +kernel
def t102428 : CertTree := (.branch false t141413 [(2,t141414),(5,t141415),(7,t141416),(8,t141417)])
theorem t102428_ok : checkTreeNode 12 85 11 [1,6,0,4,5,0,3,0,0,8,2] [] [] t102428 = true := by
  dsimp only [t102428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141413_ok,t141414_ok,t141415_ok,t141416_ok,t141417_ok]
  decide +kernel
def t102427 : CertTree := (.branch false t141409 [(2,t141410),(5,t141411),(7,t141412)])
theorem t102427_ok : checkTreeNode 12 85 11 [1,6,0,4,5,0,3,0,8,10,2] [] [] t102427 = true := by
  dsimp only [t102427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141409_ok,t141410_ok,t141411_ok,t141412_ok]
  decide +kernel
def t102426 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t102426_ok : checkTreeNode 12 85 11 [1,6,0,4,5,0,3,10,8,0,2] [] [] t102426 = true := by
  decide +kernel
def t102425 : CertTree := (.dual 10006 [(167,p 0xb96a4972d0716830b4144a083c718838c2),(500,p 0xb96a4972d0714830941442083c718838c2),(3500,p 0x5294)] [])
theorem t102425_ok : checkTreeNode 12 85 11 [1,6,0,4,5,10,3,0,8,0,2] [] [] t102425 = true := by
  decide +kernel
def t102424 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t102424_ok : checkTreeNode 12 85 11 [1,6,10,4,5,0,3,0,8,0,2] [] [] t102424 = true := by
  decide +kernel
def t102423 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t102423_ok : checkTreeNode 12 85 11 [1,6,0,4,5,0,3,0,8,0,2] [10] [] t102423 = true := by
  decide +kernel
def t102422 : CertTree := (.conflictDup 6 8 8 10)
theorem t102422_ok : checkTreeNode 12 85 11 [1,0,5,4,0,0,3,10,7,6,2] [] [] t102422 = true := by
  decide +kernel
def t102421 : CertTree := (.conflictDup 5 7 8 10)
theorem t102421_ok : checkTreeNode 12 85 11 [1,0,5,4,0,10,3,0,7,6,2] [] [] t102421 = true := by
  decide +kernel
def t102420 : CertTree := (.dual 9 [(1,p 0x2e5a0e44731439881cc3162882)] [])
theorem t102420_ok : checkTreeNode 12 85 11 [1,0,5,4,10,0,3,0,7,6,2] [] [] t102420 = true := by
  decide +kernel
def t102419 : CertTree := (.conflictDup 1 3 8 11)
theorem t102419_ok : checkTreeNode 12 85 11 [1,10,5,4,0,0,3,0,7,6,2] [] [] t102419 = true := by
  decide +kernel
def t102418 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t102418_ok : checkTreeNode 12 85 11 [1,0,5,4,0,0,3,0,7,6,2] [10] [] t102418 = true := by
  decide +kernel
def t102417 : CertTree := (.branch false t141404 [(1,t141405),(4,t141406),(7,t141407),(8,t141408)])
theorem t102417_ok : checkTreeNode 12 85 11 [1,0,5,4,0,7,3,0,0,6,2] [] [] t102417 = true := by
  dsimp only [t102417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141404_ok,t141405_ok,t141406_ok,t141407_ok,t141408_ok]
  decide +kernel
def t64408 : CertTree := (.branch false t102455 [(1,t102456),(2,t102457),(4,t102458),(7,t102459)])
theorem t64408_ok : checkTreeNode 12 85 10 [1,0,0,4,0,5,3,0,6,7,2] [] [] t64408 = true := by
  dsimp only [t64408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102455_ok,t102456_ok,t102457_ok,t102458_ok,t102459_ok]
  decide +kernel
def t64407 : CertTree := (.advance 2 4 t102454)
theorem t64407_ok : checkTreeNode 12 85 10 [1,0,6,4,0,5,3,0,0,7,2] [] [] t64407 = true := by
  dsimp only [t64407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102454_ok]
  decide +kernel
def t64406 : CertTree := (.branch false t102449 [(2,t102450),(4,t102451),(7,t102452),(8,t102453)])
theorem t64406_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,3,0,0,9,2] [] [] t64406 = true := by
  dsimp only [t64406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102449_ok,t102450_ok,t102451_ok,t102452_ok,t102453_ok]
  decide +kernel
def t64405 : CertTree := (.branch false t102444 [(2,t102445),(4,t102446),(7,t102447),(9,t102448)])
theorem t64405_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,3,0,9,0,2] [] [] t64405 = true := by
  dsimp only [t64405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102444_ok,t102445_ok,t102446_ok,t102447_ok,t102448_ok]
  decide +kernel
def t64404 : CertTree := (.branch false t102439 [(2,t102440),(4,t102441),(8,t102442),(9,t102443)])
theorem t64404_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,3,9,0,0,2] [] [] t64404 = true := by
  dsimp only [t64404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102439_ok,t102440_ok,t102441_ok,t102442_ok,t102443_ok]
  decide +kernel
def t64403 : CertTree := (.dual 40 [(2,p 0x175d72d071683094144a083c718838c2),(1,p 0x5d74c841c420c24418820c2),(4,p 0x174c842018c6),(4,p 0x2e4a52)] [])
theorem t64403_ok : checkTreeNode 12 85 10 [1,6,0,4,9,5,3,0,0,0,2] [] [] t64403 = true := by
  decide +kernel
def t64402 : CertTree := (.dual 5 [(1,p 0x2eba64a0e21061e3148)] [])
theorem t64402_ok : checkTreeNode 12 85 10 [1,6,9,4,0,5,3,0,0,0,2] [] [] t64402 = true := by
  decide +kernel
def t64401 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t64401_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,3,0,0,0,2] [9] [] t64401 = true := by
  decide +kernel
def t64400 : CertTree := (.branch false t102434 [(1,t102435),(2,t102436),(5,t102437),(7,t102438)])
theorem t64400_ok : checkTreeNode 12 85 10 [1,0,0,4,5,0,3,0,7,6,2] [] [] t64400 = true := by
  dsimp only [t64400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102434_ok,t102435_ok,t102436_ok,t102437_ok,t102438_ok]
  decide +kernel
def t64399 : CertTree := (.branch false t102429 [(2,t102430),(5,t102431),(7,t102432),(9,t102433)])
theorem t64399_ok : checkTreeNode 12 85 10 [1,7,0,4,5,0,3,0,6,0,2] [] [] t64399 = true := by
  dsimp only [t64399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102429_ok,t102430_ok,t102431_ok,t102432_ok,t102433_ok]
  decide +kernel
def t64398 : CertTree := (.advance 9 11 t102428)
theorem t64398_ok : checkTreeNode 12 85 10 [1,6,0,4,5,0,3,0,0,8,2] [] [] t64398 = true := by
  dsimp only [t64398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102428_ok]
  decide +kernel
def t64397 : CertTree := (.branch false t102423 [(2,t102424),(5,t102425),(7,t102426),(9,t102427)])
theorem t64397_ok : checkTreeNode 12 85 10 [1,6,0,4,5,0,3,0,8,0,2] [] [] t64397 = true := by
  dsimp only [t64397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102423_ok,t102424_ok,t102425_ok,t102426_ok,t102427_ok]
  decide +kernel
def t64396 : CertTree := (.branch false t102418 [(1,t102419),(4,t102420),(5,t102421),(7,t102422)])
theorem t64396_ok : checkTreeNode 12 85 10 [1,0,5,4,0,0,3,0,7,6,2] [] [] t64396 = true := by
  dsimp only [t64396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102418_ok,t102419_ok,t102420_ok,t102421_ok,t102422_ok]
  decide +kernel
def t64395 : CertTree := (.advance 5 7 t102417)
theorem t64395_ok : checkTreeNode 12 85 10 [1,0,5,4,0,7,3,0,0,6,2] [] [] t64395 = true := by
  dsimp only [t64395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102417_ok]
  decide +kernel
def t34457 : CertTree := (.advance 9 11 t64408)
theorem t34457_ok : checkTreeNode 12 85 9 [1,0,0,4,0,5,3,0,6,7,2] [] [] t34457 = true := by
  dsimp only [t34457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64408_ok]
  decide +kernel
def t34456 : CertTree := (.advance 9 11 t64407)
theorem t34456_ok : checkTreeNode 12 85 9 [1,0,6,4,0,5,3,0,0,7,2] [] [] t34456 = true := by
  dsimp only [t34456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64407_ok]
  decide +kernel
def t34455 : CertTree := (.branch false t64401 [(2,t64402),(4,t64403),(7,t64404),(8,t64405),(9,t64406)])
theorem t34455_ok : checkTreeNode 12 85 9 [1,6,0,4,0,5,3,0,0,0,2] [] [] t34455 = true := by
  dsimp only [t34455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64401_ok,t64402_ok,t64403_ok,t64404_ok,t64405_ok,t64406_ok]
  decide +kernel
def t34454 : CertTree := (.advance 3 5 t64400)
theorem t34454_ok : checkTreeNode 12 85 9 [1,0,0,4,5,0,3,0,7,6,2] [] [] t34454 = true := by
  dsimp only [t34454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64400_ok]
  decide +kernel
def t34453 : CertTree := (.advance 3 5 t64399)
theorem t34453_ok : checkTreeNode 12 85 9 [1,7,0,4,5,0,3,0,6,0,2] [] [] t34453 = true := by
  dsimp only [t34453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64399_ok]
  decide +kernel
def t34452 : CertTree := (.advance 3 5 t64398)
theorem t34452_ok : checkTreeNode 12 85 9 [1,6,0,4,5,0,3,0,0,8,2] [] [] t34452 = true := by
  dsimp only [t34452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64398_ok]
  decide +kernel
def t34451 : CertTree := (.advance 3 5 t64397)
theorem t34451_ok : checkTreeNode 12 85 9 [1,6,0,4,5,0,3,0,8,0,2] [] [] t34451 = true := by
  dsimp only [t34451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64397_ok]
  decide +kernel
def t34450 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t34450_ok : checkTreeNode 12 85 9 [1,6,0,4,5,0,3,8,0,0,2] [] [] t34450 = true := by
  decide +kernel
def t34449 : CertTree := (.dual 10005 [(667,p 0x175d72d0716830941442083c718838c2),(1333,p 0x2e4a52)] [])
theorem t34449_ok : checkTreeNode 12 85 9 [1,6,0,4,5,8,3,0,0,0,2] [] [] t34449 = true := by
  decide +kernel
def t34448 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t34448_ok : checkTreeNode 12 85 9 [1,6,8,4,5,0,3,0,0,0,2] [] [] t34448 = true := by
  decide +kernel
def t34447 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t34447_ok : checkTreeNode 12 85 9 [1,6,0,4,5,0,3,0,0,0,2] [8] [] t34447 = true := by
  decide +kernel
def t34446 : CertTree := (.advance 2 4 t64396)
theorem t34446_ok : checkTreeNode 12 85 9 [1,0,5,4,0,0,3,0,7,6,2] [] [] t34446 = true := by
  dsimp only [t34446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64396_ok]
  decide +kernel
def t34445 : CertTree := (.advance 2 4 t64395)
theorem t34445_ok : checkTreeNode 12 85 9 [1,0,5,4,0,7,3,0,0,6,2] [] [] t34445 = true := by
  dsimp only [t34445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64395_ok]
  decide +kernel
def t17409 : CertTree := (.advance 5 7 t34457)
theorem t17409_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,3,0,6,7,2] [] [] t17409 = true := by
  dsimp only [t17409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34457_ok]
  decide +kernel
def t17408 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t17408_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,3,7,6,0,2] [] [] t17408 = true := by
  decide +kernel
def t17407 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t17407_ok : checkTreeNode 12 85 8 [1,0,0,4,7,5,3,0,6,0,2] [] [] t17407 = true := by
  decide +kernel
def t17406 : CertTree := (.dual 8 [(1,p 0x172d492e4a0e25061e394818a3122082),(1,p 0x2d4a0a1082)] [])
theorem t17406_ok : checkTreeNode 12 85 8 [1,0,7,4,0,5,3,0,6,0,2] [] [] t17406 = true := by
  decide +kernel
def t17405 : CertTree := (.conflictDup 0 2 5 7)
theorem t17405_ok : checkTreeNode 12 85 8 [1,7,0,4,0,5,3,0,6,0,2] [] [] t17405 = true := by
  decide +kernel
def t17404 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t17404_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,3,0,6,0,2] [7] [] t17404 = true := by
  decide +kernel
def t17403 : CertTree := (.advance 5 7 t34456)
theorem t17403_ok : checkTreeNode 12 85 8 [1,0,6,4,0,5,3,0,0,7,2] [] [] t17403 = true := by
  dsimp only [t17403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34456_ok]
  decide +kernel
def t17402 : CertTree := (.dual 8 [(1,p 0x172d492e4a0e25061e394818a3122082),(1,p 0x2d4a0a1082)] [])
theorem t17402_ok : checkTreeNode 12 85 8 [1,0,6,4,0,5,3,0,7,0,2] [] [] t17402 = true := by
  decide +kernel
def t17401 : CertTree := (.conflictDup 2 4 6 8)
theorem t17401_ok : checkTreeNode 12 85 8 [1,0,6,4,0,5,3,7,0,0,2] [] [] t17401 = true := by
  decide +kernel
def t17400 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c2105162882),(1,p 0x2ebae4a0e2106122082),(2,p 0x2ebae420e2106122082),(3,p 0x175d121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t17400_ok : checkTreeNode 12 85 8 [1,0,6,4,7,5,3,0,0,0,2] [] [] t17400 = true := by
  decide +kernel
def t17399 : CertTree := (.conflictDup 0 2 5 7)
theorem t17399_ok : checkTreeNode 12 85 8 [1,7,6,4,0,5,3,0,0,0,2] [] [] t17399 = true := by
  decide +kernel
def t17398 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394818a3162882),(1,p 0x2ebae4a0e21061e314814a3122082),(2,p 0x175d7210710830f18a4122082),(3,p 0xbae890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t17398_ok : checkTreeNode 12 85 8 [1,0,6,4,0,5,3,0,0,0,2] [7] [] t17398 = true := by
  decide +kernel
def t17397 : CertTree := (.advance 5 7 t34455)
theorem t17397_ok : checkTreeNode 12 85 8 [1,6,0,4,0,5,3,0,0,0,2] [] [] t17397 = true := by
  dsimp only [t17397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34455_ok]
  decide +kernel
def t17396 : CertTree := (.advance 9 11 t34454)
theorem t17396_ok : checkTreeNode 12 85 8 [1,0,0,4,5,0,3,0,7,6,2] [] [] t17396 = true := by
  dsimp only [t17396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34454_ok]
  decide +kernel
def t17395 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t17395_ok : checkTreeNode 12 85 8 [1,0,0,4,5,0,3,7,0,6,2] [] [] t17395 = true := by
  decide +kernel
def t17394 : CertTree := (.dual 10005 [(417,p 0xbae5a0e2d0616828841079a3082),(277,p 0x1744841c48e1882),(278,p 0x5c842038a1082),(2084,p 0x4c842038a1082),(1111,p 0x18c6)] [])
theorem t17394_ok : checkTreeNode 12 85 8 [1,0,0,4,5,7,3,0,0,6,2] [] [] t17394 = true := by
  decide +kernel
def t17393 : CertTree := (.dual 10001 [(156,p 0xbae5a0e44831439881cc3162882),(313,p 0xbae5a0e44731439881cc3162882),(312,p 0xbae520e447314398818c3162882),(157,p 0xbae520e447314318818c3162882),(156,p 0xbae4a0e447314318818c3162882),(156,p 0xbae420e3c7314318818c3162882)] [])
theorem t17393_ok : checkTreeNode 12 85 8 [1,0,7,4,5,0,3,0,0,6,2] [] [] t17393 = true := by
  decide +kernel
def t17392 : CertTree := (.conflictDup 0 2 9 11)
theorem t17392_ok : checkTreeNode 12 85 8 [1,7,0,4,5,0,3,0,0,6,2] [] [] t17392 = true := by
  decide +kernel
def t17391 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t17391_ok : checkTreeNode 12 85 8 [1,0,0,4,5,0,3,0,0,6,2] [7] [] t17391 = true := by
  decide +kernel
def t17390 : CertTree := (.conflictDup 3 5 9 11)
theorem t17390_ok : checkTreeNode 12 85 8 [1,0,0,4,5,0,3,0,6,7,2] [] [] t17390 = true := by
  decide +kernel
def t17389 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c99062873106962882)] [])
theorem t17389_ok : checkTreeNode 12 85 8 [1,0,0,4,5,0,3,7,6,0,2] [] [] t17389 = true := by
  decide +kernel
def t17388 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t17388_ok : checkTreeNode 12 85 8 [1,0,0,4,5,7,3,0,6,0,2] [] [] t17388 = true := by
  decide +kernel
def t17387 : CertTree := (.dual 10002 [(667,p 0x172d492e5a0e4c8314398818c3162882),(83,p 0x5cb524b96838f1cc5162882),(1000,p 0x5cb524890838f18c50e1882)] [])
theorem t17387_ok : checkTreeNode 12 85 8 [1,0,7,4,5,0,3,0,6,0,2] [] [] t17387 = true := by
  decide +kernel
def t17386 : CertTree := (.advance 0 2 t34453)
theorem t17386_ok : checkTreeNode 12 85 8 [1,7,0,4,5,0,3,0,6,0,2] [] [] t17386 = true := by
  dsimp only [t17386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34453_ok]
  decide +kernel
def t17385 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t17385_ok : checkTreeNode 12 85 8 [1,0,0,4,5,0,3,0,6,0,2] [7] [] t17385 = true := by
  decide +kernel
def t17384 : CertTree := (.branch false t34447 [(2,t34448),(5,t34449),(7,t34450),(8,t34451),(9,t34452)])
theorem t17384_ok : checkTreeNode 12 85 8 [1,6,0,4,5,0,3,0,0,0,2] [] [] t17384 = true := by
  dsimp only [t17384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34447_ok,t34448_ok,t34449_ok,t34450_ok,t34451_ok,t34452_ok]
  decide +kernel
def t17383 : CertTree := (.advance 9 11 t34446)
theorem t17383_ok : checkTreeNode 12 85 8 [1,0,5,4,0,0,3,0,7,6,2] [] [] t17383 = true := by
  dsimp only [t17383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34446_ok]
  decide +kernel
def t17382 : CertTree := (.dual 10000 [(652,p 0xb96940b49c9a239481ca3162882),(145,p 0xb96940b49c89e314814a3122082),(435,p 0xb92940949c896294814a3122082),(652,p 0x18c60a1082)] [])
theorem t17382_ok : checkTreeNode 12 85 8 [1,0,5,4,0,0,3,7,0,6,2] [] [] t17382 = true := by
  decide +kernel
def t17381 : CertTree := (.advance 9 11 t34445)
theorem t17381_ok : checkTreeNode 12 85 8 [1,0,5,4,0,7,3,0,0,6,2] [] [] t17381 = true := by
  dsimp only [t17381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34445_ok]
  decide +kernel
def t17380 : CertTree := (.dual 10001 [(156,p 0xbae5a0e44831439881cc3162882),(313,p 0xbae5a0e44731439881cc3162882),(312,p 0xbae520e447314398818c3162882),(157,p 0xbae520e447314318818c3162882),(156,p 0xbae4a0e447314318818c3162882),(156,p 0xbae420e3c7314318818c3162882)] [])
theorem t17380_ok : checkTreeNode 12 85 8 [1,0,5,4,7,0,3,0,0,6,2] [] [] t17380 = true := by
  decide +kernel
def t17379 : CertTree := (.conflictDup 0 2 9 11)
theorem t17379_ok : checkTreeNode 12 85 8 [1,7,5,4,0,0,3,0,0,6,2] [] [] t17379 = true := by
  decide +kernel
def t17378 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t17378_ok : checkTreeNode 12 85 8 [1,0,5,4,0,0,3,0,0,6,2] [7] [] t17378 = true := by
  decide +kernel
def t8107 : CertTree := (.conflictDup 5 7 9 11)
theorem t8107_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,3,0,0,6,2] [] [] t8107 = true := by
  decide +kernel
def t8106 : CertTree := (.branch false t17404 [(1,t17405),(2,t17406),(4,t17407),(7,t17408),(9,t17409)])
theorem t8106_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,3,0,6,0,2] [] [] t8106 = true := by
  dsimp only [t8106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17404_ok,t17405_ok,t17406_ok,t17407_ok,t17408_ok,t17409_ok]
  decide +kernel
def t8105 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c5a4c4482906962882),(834,p 0xb52848a1082)] [])
theorem t8105_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,3,6,0,0,2] [] [] t8105 = true := by
  decide +kernel
def t8104 : CertTree := (.dual 9998 [(294,p 0x2ebae5a0e290614828841079a3082),(294,p 0x175d7290712830941469a3082),(294,p 0x5d74c841c38e1882),(294,p 0x175c942038e1882),(883,p 0x174c842038a1082),(882,p 0x5294)] [])
theorem t8104_ok : checkTreeNode 12 85 7 [1,0,0,4,6,5,3,0,0,0,2] [] [] t8104 = true := by
  decide +kernel
def t8103 : CertTree := (.branch false t17398 [(1,t17399),(4,t17400),(7,t17401),(8,t17402),(9,t17403)])
theorem t8103_ok : checkTreeNode 12 85 7 [1,0,6,4,0,5,3,0,0,0,2] [] [] t8103 = true := by
  dsimp only [t8103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17398_ok,t17399_ok,t17400_ok,t17401_ok,t17402_ok,t17403_ok]
  decide +kernel
def t8102 : CertTree := (.advance 0 2 t17397)
theorem t8102_ok : checkTreeNode 12 85 7 [1,6,0,4,0,5,3,0,0,0,2] [] [] t8102 = true := by
  dsimp only [t8102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17397_ok]
  decide +kernel
def t8101 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c4472906962882),(1,p 0x5d75c941c420c3c62905922082),(2,p 0x5d75c841c420c3c62904922082),(3,p 0x2eba2420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t8101_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,3,0,0,0,2] [6] [] t8101 = true := by
  decide +kernel
def t8100 : CertTree := (.branch false t17391 [(1,t17392),(2,t17393),(5,t17394),(7,t17395),(8,t17396)])
theorem t8100_ok : checkTreeNode 12 85 7 [1,0,0,4,5,0,3,0,0,6,2] [] [] t8100 = true := by
  dsimp only [t8100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17391_ok,t17392_ok,t17393_ok,t17394_ok,t17395_ok,t17396_ok]
  decide +kernel
def t8099 : CertTree := (.branch false t17385 [(1,t17386),(2,t17387),(5,t17388),(7,t17389),(9,t17390)])
theorem t8099_ok : checkTreeNode 12 85 7 [1,0,0,4,5,0,3,0,6,0,2] [] [] t8099 = true := by
  dsimp only [t8099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17385_ok,t17386_ok,t17387_ok,t17388_ok,t17389_ok,t17390_ok]
  decide +kernel
def t8098 : CertTree := (.conflictDup 3 5 6 8)
theorem t8098_ok : checkTreeNode 12 85 7 [1,0,0,4,5,0,3,6,0,0,2] [] [] t8098 = true := by
  decide +kernel
def t8097 : CertTree := (.conflictDup 3 5 5 7)
theorem t8097_ok : checkTreeNode 12 85 7 [1,0,0,4,5,6,3,0,0,0,2] [] [] t8097 = true := by
  decide +kernel
def t8096 : CertTree := (.dual 10000 [(117,p 0x2ebae5a0e4c831439881cc3162882),(430,p 0x2ebae5a0e4c8314398818c3162882),(117,p 0x2ebae5a0e448314398818c3162882),(78,p 0xbaeb9683911cc5122082),(860,p 0xbae890838f18c50e1882),(195,p 0x2e9a2420e1cc60e1882),(234,p 0x5294)] [])
theorem t8096_ok : checkTreeNode 12 85 7 [1,0,6,4,5,0,3,0,0,0,2] [] [] t8096 = true := by
  decide +kernel
def t8095 : CertTree := (.advance 0 2 t17384)
theorem t8095_ok : checkTreeNode 12 85 7 [1,6,0,4,5,0,3,0,0,0,2] [] [] t8095 = true := by
  dsimp only [t8095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17384_ok]
  decide +kernel
def t8094 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873106962882),(1,p 0x5d75c941c88e62863105922082),(2,p 0x5d75c841c88e62863104922082),(3,p 0x2eba2420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t8094_ok : checkTreeNode 12 85 7 [1,0,0,4,5,0,3,0,0,0,2] [6] [] t8094 = true := by
  decide +kernel
def t8093 : CertTree := (.branch false t17378 [(1,t17379),(4,t17380),(5,t17381),(7,t17382),(8,t17383)])
theorem t8093_ok : checkTreeNode 12 85 7 [1,0,5,4,0,0,3,0,0,6,2] [] [] t8093 = true := by
  dsimp only [t8093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17378_ok,t17379_ok,t17380_ok,t17381_ok,t17382_ok,t17383_ok]
  decide +kernel
def t8092 : CertTree := (.dual 10002 [(728,p 0x2e5a925cb41c99e39481ca3162882),(133,p 0x2e5a925cb41c99e394818a3122082),(464,p 0x172d4926420e3cb14a4122082),(298,p 0x2e5a921cc60a1082)] [])
theorem t8092_ok : checkTreeNode 12 85 7 [1,0,5,4,0,0,3,0,6,0,2] [] [] t8092 = true := by
  decide +kernel
def t8091 : CertTree := (.conflictDup 2 4 6 8)
theorem t8091_ok : checkTreeNode 12 85 7 [1,0,5,4,0,0,3,6,0,0,2] [] [] t8091 = true := by
  decide +kernel
def t8090 : CertTree := (.conflictDup 2 4 5 7)
theorem t8090_ok : checkTreeNode 12 85 7 [1,0,5,4,0,6,3,0,0,0,2] [] [] t8090 = true := by
  decide +kernel
def t8089 : CertTree := (.dual 10000 [(117,p 0x2ebae5a0e4c831439881cc3162882),(430,p 0x2ebae5a0e4c8314398818c3162882),(117,p 0x2ebae5a0e448314398818c3162882),(78,p 0xbaeb9683911cc5122082),(860,p 0xbae890838f18c50e1882),(195,p 0x2e9a2420e1cc60e1882),(234,p 0x5294)] [])
theorem t8089_ok : checkTreeNode 12 85 7 [1,0,5,4,6,0,3,0,0,0,2] [] [] t8089 = true := by
  decide +kernel
def t8088 : CertTree := (.dual 10002 [(55,p 0x2ebae5a0e4d11ca40c51862883142),(164,p 0x2ebae5a0e4d11ca40c51852882942),(54,p 0x2ebae4a0e45118a40c51852882942),(765,p 0xbaeb9283913c62902946),(55,p 0xbaea9083913c62902946),(492,p 0x5d744841c79a2948),(328,p 0x5d321081e294a),(218,p 0x5a9421081a294a)] [])
theorem t8088_ok : checkTreeNode 12 85 7 [1,6,5,4,0,0,3,0,0,0,2] [] [] t8088 = true := by
  decide +kernel
def t8087 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394818a3162882),(1,p 0x5d75c941c89e314814a3122082),(2,p 0x2ebae420e44f18a4122082),(3,p 0x2eba2420e3cd14a40e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t8087_ok : checkTreeNode 12 85 7 [1,0,5,4,0,0,3,0,0,0,2] [6] [] t8087 = true := by
  decide +kernel
def t3080 : CertTree := (.branch false t8101 [(1,t8102),(2,t8103),(4,t8104),(7,t8105),(8,t8106),(9,t8107)])
theorem t3080_ok : checkTreeNode 12 85 6 [1,0,0,4,0,5,3,0,0,0,2] [] [] t3080 = true := by
  dsimp only [t3080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8101_ok,t8102_ok,t8103_ok,t8104_ok,t8105_ok,t8106_ok,t8107_ok]
  decide +kernel
def t3079 : CertTree := (.branch false t8094 [(1,t8095),(2,t8096),(5,t8097),(7,t8098),(8,t8099),(9,t8100)])
theorem t3079_ok : checkTreeNode 12 85 6 [1,0,0,4,5,0,3,0,0,0,2] [] [] t3079 = true := by
  dsimp only [t3079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8094_ok,t8095_ok,t8096_ok,t8097_ok,t8098_ok,t8099_ok,t8100_ok]
  decide +kernel
def t3078 : CertTree := (.branch false t8087 [(1,t8088),(4,t8089),(5,t8090),(7,t8091),(8,t8092),(9,t8093)])
theorem t3078_ok : checkTreeNode 12 85 6 [1,0,5,4,0,0,3,0,0,0,2] [] [] t3078 = true := by
  dsimp only [t3078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8087_ok,t8088_ok,t8089_ok,t8090_ok,t8091_ok,t8092_ok,t8093_ok]
  decide +kernel
end Pure12L85
