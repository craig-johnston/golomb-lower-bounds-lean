import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209549 : CertTree := (.conflictDup 1 4 7 9)
theorem t209549_ok : checkTreeNode 11 72 14 [1,9,8,3,0,2,4,13,7,5] [] [] t209549 = true := by
  decide +kernel
def t209548 : CertTree := (.conflictDup 0 3 3 6)
theorem t209548_ok : checkTreeNode 11 72 14 [1,9,8,3,13,2,4,0,7,5] [] [] t209548 = true := by
  decide +kernel
def t209547 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209547_ok : checkTreeNode 11 72 14 [1,9,8,3,0,2,4,0,7,5] [13] [] t209547 = true := by
  decide +kernel
def t187160 : CertTree := (.branch false t209547 [(4,t209548),(7,t209549)])
theorem t187160_ok : checkTreeNode 11 72 13 [1,9,8,3,0,2,4,0,7,5] [] [] t187160 = true := by
  dsimp only [t187160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209547_ok,t209548_ok,t209549_ok]
  decide +kernel
def t156143 : CertTree := (.advance 8 10 t187160)
theorem t156143_ok : checkTreeNode 11 72 12 [1,9,8,3,0,2,4,0,7,5] [] [] t156143 = true := by
  dsimp only [t156143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187160_ok]
  decide +kernel
def t156142 : CertTree := (.conflictDup 1 3 7 9)
theorem t156142_ok : checkTreeNode 11 72 12 [1,8,10,3,0,2,4,11,7,5] [] [] t156142 = true := by
  decide +kernel
def t156141 : CertTree := (.conflictDup 2 4 4 6)
theorem t156141_ok : checkTreeNode 11 72 12 [1,8,10,3,11,2,4,0,7,5] [] [] t156141 = true := by
  decide +kernel
def t156140 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t156140_ok : checkTreeNode 11 72 12 [1,8,10,3,0,2,4,0,7,5] [11] [] t156140 = true := by
  decide +kernel
def t156139 : CertTree := (.conflictDup 1 4 7 9)
theorem t156139_ok : checkTreeNode 11 72 12 [1,7,10,3,0,2,4,11,9,5] [] [] t156139 = true := by
  decide +kernel
def t156138 : CertTree := (.conflictDup 3 5 8 10)
theorem t156138_ok : checkTreeNode 11 72 12 [1,7,10,3,11,2,4,0,9,5] [] [] t156138 = true := by
  decide +kernel
def t156137 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t156137_ok : checkTreeNode 11 72 12 [1,7,10,3,0,2,4,0,9,5] [11] [] t156137 = true := by
  decide +kernel
def t156136 : CertTree := (.conflictDup 6 8 8 10)
theorem t156136_ok : checkTreeNode 11 72 12 [1,7,9,3,0,2,4,11,10,5] [] [] t156136 = true := by
  decide +kernel
def t156135 : CertTree := (.conflictDup 0 3 4 7)
theorem t156135_ok : checkTreeNode 11 72 12 [1,7,9,3,11,2,4,0,10,5] [] [] t156135 = true := by
  decide +kernel
def t156134 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t156134_ok : checkTreeNode 11 72 12 [1,7,9,3,0,2,4,0,10,5] [11] [] t156134 = true := by
  decide +kernel
def t156133 : CertTree := (.conflictDup 4 6 8 10)
theorem t156133_ok : checkTreeNode 11 72 12 [1,4,0,3,11,2,8,9,7,6] [] [] t156133 = true := by
  decide +kernel
def t156132 : CertTree := (.conflictDup 0 3 7 9)
theorem t156132_ok : checkTreeNode 11 72 12 [1,4,11,3,0,2,8,9,7,6] [] [] t156132 = true := by
  decide +kernel
def t156131 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t156131_ok : checkTreeNode 11 72 12 [1,4,0,3,0,2,8,9,7,6] [11] [] t156131 = true := by
  decide +kernel
def t156130 : CertTree := (.conflictDup 3 5 8 10)
theorem t156130_ok : checkTreeNode 11 72 12 [1,4,0,3,11,2,7,10,8,6] [] [] t156130 = true := by
  decide +kernel
def t156129 : CertTree := (.conflictDup 2 4 8 10)
theorem t156129_ok : checkTreeNode 11 72 12 [1,4,11,3,0,2,7,10,8,6] [] [] t156129 = true := by
  decide +kernel
def t156128 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t156128_ok : checkTreeNode 11 72 12 [1,4,0,3,0,2,7,10,8,6] [11] [] t156128 = true := by
  decide +kernel
def t156127 : CertTree := (.conflictDup 4 7 7 9)
theorem t156127_ok : checkTreeNode 11 72 12 [1,4,0,3,10,2,7,11,8,6] [] [] t156127 = true := by
  decide +kernel
def t156126 : CertTree := (.conflictDup 2 4 8 10)
theorem t156126_ok : checkTreeNode 11 72 12 [1,4,11,3,10,2,7,0,8,6] [] [] t156126 = true := by
  decide +kernel
def t156125 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t156125_ok : checkTreeNode 11 72 12 [1,4,0,3,10,2,7,0,8,6] [11] [] t156125 = true := by
  decide +kernel
def t156124 : CertTree := (.conflictDup 3 6 8 10)
theorem t156124_ok : checkTreeNode 11 72 12 [1,4,0,3,11,2,7,8,10,6] [] [] t156124 = true := by
  decide +kernel
def t156123 : CertTree := (.conflictDup 0 3 8 10)
theorem t156123_ok : checkTreeNode 11 72 12 [1,4,11,3,0,2,7,8,10,6] [] [] t156123 = true := by
  decide +kernel
def t156122 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t156122_ok : checkTreeNode 11 72 12 [1,4,0,3,0,2,7,8,10,6] [11] [] t156122 = true := by
  decide +kernel
def t156121 : CertTree := (.conflictDup 4 6 8 10)
theorem t156121_ok : checkTreeNode 11 72 12 [1,4,0,3,11,2,8,9,6,7] [] [] t156121 = true := by
  decide +kernel
def t156120 : CertTree := (.conflictDup 1 3 7 9)
theorem t156120_ok : checkTreeNode 11 72 12 [1,4,11,3,0,2,8,9,6,7] [] [] t156120 = true := by
  decide +kernel
def t156119 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t156119_ok : checkTreeNode 11 72 12 [1,4,0,3,0,2,8,9,6,7] [11] [] t156119 = true := by
  decide +kernel
def t118913 : CertTree := (.advance 2 4 t156143)
theorem t118913_ok : checkTreeNode 11 72 11 [1,9,8,3,0,2,4,0,7,5] [] [] t118913 = true := by
  dsimp only [t118913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156143_ok]
  decide +kernel
def t118912 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t118912_ok : checkTreeNode 11 72 11 [1,8,0,3,0,2,4,10,7,5] [] [] t118912 = true := by
  decide +kernel
def t118911 : CertTree := (.conflictDup 4 6 8 10)
theorem t118911_ok : checkTreeNode 11 72 11 [1,8,0,3,10,2,4,0,7,5] [] [] t118911 = true := by
  decide +kernel
def t118910 : CertTree := (.branch false t156140 [(4,t156141),(7,t156142)])
theorem t118910_ok : checkTreeNode 11 72 11 [1,8,10,3,0,2,4,0,7,5] [] [] t118910 = true := by
  dsimp only [t118910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156140_ok,t156141_ok,t156142_ok]
  decide +kernel
def t118909 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t118909_ok : checkTreeNode 11 72 11 [1,8,0,3,0,2,4,0,7,5] [10] [] t118909 = true := by
  decide +kernel
def t118908 : CertTree := (.conflictDup 6 8 8 10)
theorem t118908_ok : checkTreeNode 11 72 11 [1,7,0,3,0,2,4,10,9,5] [] [] t118908 = true := by
  decide +kernel
def t118907 : CertTree := (.dual 16 [(1,p 0x15290714830a41442083c618830c2),(3,p 0x842018c6)] [])
theorem t118907_ok : checkTreeNode 11 72 11 [1,7,0,3,10,2,4,0,9,5] [] [] t118907 = true := by
  decide +kernel
def t118906 : CertTree := (.branch false t156137 [(4,t156138),(7,t156139)])
theorem t118906_ok : checkTreeNode 11 72 11 [1,7,10,3,0,2,4,0,9,5] [] [] t118906 = true := by
  dsimp only [t118906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156137_ok,t156138_ok,t156139_ok]
  decide +kernel
def t118905 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t118905_ok : checkTreeNode 11 72 11 [1,7,0,3,0,2,4,0,9,5] [10] [] t118905 = true := by
  decide +kernel
def t118904 : CertTree := (.branch false t156134 [(4,t156135),(7,t156136)])
theorem t118904_ok : checkTreeNode 11 72 11 [1,7,9,3,0,2,4,0,10,5] [] [] t118904 = true := by
  dsimp only [t118904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156134_ok,t156135_ok,t156136_ok]
  decide +kernel
def t118903 : CertTree := (.conflictDup 1 3 5 8)
theorem t118903_ok : checkTreeNode 11 72 11 [1,7,9,3,0,2,4,10,0,5] [] [] t118903 = true := by
  decide +kernel
def t118902 : CertTree := (.conflictDup 1 3 4 7)
theorem t118902_ok : checkTreeNode 11 72 11 [1,7,9,3,10,2,4,0,0,5] [] [] t118902 = true := by
  decide +kernel
def t118901 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t118901_ok : checkTreeNode 11 72 11 [1,7,9,3,0,2,4,0,0,5] [10] [] t118901 = true := by
  decide +kernel
def t118900 : CertTree := (.conflictDup 3 5 8 10)
theorem t118900_ok : checkTreeNode 11 72 11 [1,4,0,3,10,2,9,8,7,6] [] [] t118900 = true := by
  decide +kernel
def t118899 : CertTree := (.conflictDup 2 4 8 10)
theorem t118899_ok : checkTreeNode 11 72 11 [1,4,10,3,0,2,9,8,7,6] [] [] t118899 = true := by
  decide +kernel
def t118898 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t118898_ok : checkTreeNode 11 72 11 [1,4,0,3,0,2,9,8,7,6] [10] [] t118898 = true := by
  decide +kernel
def t118897 : CertTree := (.conflictDup 4 7 7 10)
theorem t118897_ok : checkTreeNode 11 72 11 [1,4,0,3,9,2,10,8,7,6] [] [] t118897 = true := by
  decide +kernel
def t118896 : CertTree := (.conflictDup 2 4 8 10)
theorem t118896_ok : checkTreeNode 11 72 11 [1,4,10,3,9,2,0,8,7,6] [] [] t118896 = true := by
  decide +kernel
def t118895 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t118895_ok : checkTreeNode 11 72 11 [1,4,0,3,9,2,0,8,7,6] [10] [] t118895 = true := by
  decide +kernel
def t118894 : CertTree := (.branch false t156131 [(2,t156132),(4,t156133)])
theorem t118894_ok : checkTreeNode 11 72 11 [1,4,0,3,0,2,8,9,7,6] [] [] t118894 = true := by
  dsimp only [t118894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156131_ok,t156132_ok,t156133_ok]
  decide +kernel
def t118893 : CertTree := (.conflictDup 4 7 7 10)
theorem t118893_ok : checkTreeNode 11 72 11 [1,4,0,3,10,2,9,7,8,6] [] [] t118893 = true := by
  decide +kernel
def t118892 : CertTree := (.conflictDup 1 3 8 10)
theorem t118892_ok : checkTreeNode 11 72 11 [1,4,10,3,0,2,9,7,8,6] [] [] t118892 = true := by
  decide +kernel
def t118891 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t118891_ok : checkTreeNode 11 72 11 [1,4,0,3,0,2,9,7,8,6] [10] [] t118891 = true := by
  decide +kernel
def t118890 : CertTree := (.branch false t156128 [(2,t156129),(4,t156130)])
theorem t118890_ok : checkTreeNode 11 72 11 [1,4,0,3,0,2,7,10,8,6] [] [] t118890 = true := by
  dsimp only [t118890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156128_ok,t156129_ok,t156130_ok]
  decide +kernel
def t118889 : CertTree := (.branch false t156125 [(2,t156126),(7,t156127)])
theorem t118889_ok : checkTreeNode 11 72 11 [1,4,0,3,10,2,7,0,8,6] [] [] t118889 = true := by
  dsimp only [t118889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156125_ok,t156126_ok,t156127_ok]
  decide +kernel
def t118888 : CertTree := (.conflictDup 1 3 8 10)
theorem t118888_ok : checkTreeNode 11 72 11 [1,4,10,3,0,2,7,0,8,6] [] [] t118888 = true := by
  decide +kernel
def t118887 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t118887_ok : checkTreeNode 11 72 11 [1,4,0,3,0,2,7,0,8,6] [10] [] t118887 = true := by
  decide +kernel
def t118886 : CertTree := (.branch false t156122 [(2,t156123),(4,t156124)])
theorem t118886_ok : checkTreeNode 11 72 11 [1,4,0,3,0,2,7,8,10,6] [] [] t118886 = true := by
  dsimp only [t118886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156122_ok,t156123_ok,t156124_ok]
  decide +kernel
def t118885 : CertTree := (.conflictDup 3 6 6 8)
theorem t118885_ok : checkTreeNode 11 72 11 [1,4,0,3,10,2,7,8,0,6] [] [] t118885 = true := by
  decide +kernel
def t118884 : CertTree := (.conflictDup 0 3 6 8)
theorem t118884_ok : checkTreeNode 11 72 11 [1,4,10,3,0,2,7,8,0,6] [] [] t118884 = true := by
  decide +kernel
def t118883 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t118883_ok : checkTreeNode 11 72 11 [1,4,0,3,0,2,7,8,0,6] [10] [] t118883 = true := by
  decide +kernel
def t118882 : CertTree := (.conflictDup 3 5 8 10)
theorem t118882_ok : checkTreeNode 11 72 11 [1,4,0,3,10,2,9,8,6,7] [] [] t118882 = true := by
  decide +kernel
def t118881 : CertTree := (.conflictDup 2 4 8 10)
theorem t118881_ok : checkTreeNode 11 72 11 [1,4,10,3,0,2,9,8,6,7] [] [] t118881 = true := by
  decide +kernel
def t118880 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t118880_ok : checkTreeNode 11 72 11 [1,4,0,3,0,2,9,8,6,7] [10] [] t118880 = true := by
  decide +kernel
def t118879 : CertTree := (.branch false t156119 [(2,t156120),(4,t156121)])
theorem t118879_ok : checkTreeNode 11 72 11 [1,4,0,3,0,2,8,9,6,7] [] [] t118879 = true := by
  dsimp only [t118879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156119_ok,t156120_ok,t156121_ok]
  decide +kernel
def t80396 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t80396_ok : checkTreeNode 11 72 10 [1,0,8,3,0,2,4,9,7,5] [] [] t80396 = true := by
  decide +kernel
def t80395 : CertTree := (.conflictDup 3 5 8 10)
theorem t80395_ok : checkTreeNode 11 72 10 [1,0,8,3,9,2,4,0,7,5] [] [] t80395 = true := by
  decide +kernel
def t80394 : CertTree := (.advance 0 2 t118913)
theorem t80394_ok : checkTreeNode 11 72 10 [1,9,8,3,0,2,4,0,7,5] [] [] t80394 = true := by
  dsimp only [t80394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118913_ok]
  decide +kernel
def t80393 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t80393_ok : checkTreeNode 11 72 10 [1,0,8,3,0,2,4,0,7,5] [9] [] t80393 = true := by
  decide +kernel
def t80392 : CertTree := (.branch false t118909 [(2,t118910),(4,t118911),(7,t118912)])
theorem t80392_ok : checkTreeNode 11 72 10 [1,8,0,3,0,2,4,0,7,5] [] [] t80392 = true := by
  dsimp only [t80392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118909_ok,t118910_ok,t118911_ok,t118912_ok]
  decide +kernel
def t80391 : CertTree := (.branch false t118905 [(2,t118906),(4,t118907),(7,t118908)])
theorem t80391_ok : checkTreeNode 11 72 10 [1,7,0,3,0,2,4,0,9,5] [] [] t80391 = true := by
  dsimp only [t80391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118905_ok,t118906_ok,t118907_ok,t118908_ok]
  decide +kernel
def t80390 : CertTree := (.dual 6 [(1,p 0x54a4a04a4e25261e394824418820c2)] [])
theorem t80390_ok : checkTreeNode 11 72 10 [1,7,0,3,0,2,4,9,0,5] [] [] t80390 = true := by
  decide +kernel
def t80389 : CertTree := (.dual 10005 [(667,p 0x555290714830941442083c718838c2),(2000,p 0x264210)] [])
theorem t80389_ok : checkTreeNode 11 72 10 [1,7,0,3,9,2,4,0,0,5] [] [] t80389 = true := by
  decide +kernel
def t80388 : CertTree := (.branch false t118901 [(4,t118902),(7,t118903),(8,t118904)])
theorem t80388_ok : checkTreeNode 11 72 10 [1,7,9,3,0,2,4,0,0,5] [] [] t80388 = true := by
  dsimp only [t80388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118901_ok,t118902_ok,t118903_ok,t118904_ok]
  decide +kernel
def t80387 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t80387_ok : checkTreeNode 11 72 10 [1,7,0,3,0,2,4,0,0,5] [9] [] t80387 = true := by
  decide +kernel
def t80386 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t80386_ok : checkTreeNode 11 72 10 [1,0,4,3,0,2,8,9,6,5] [] [] t80386 = true := by
  decide +kernel
def t80385 : CertTree := (.conflictDup 4 6 8 10)
theorem t80385_ok : checkTreeNode 11 72 10 [1,0,4,3,9,2,8,0,6,5] [] [] t80385 = true := by
  decide +kernel
def t80384 : CertTree := (.conflictDup 0 2 5 7)
theorem t80384_ok : checkTreeNode 11 72 10 [1,9,4,3,0,2,8,0,6,5] [] [] t80384 = true := by
  decide +kernel
def t80383 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t80383_ok : checkTreeNode 11 72 10 [1,0,4,3,0,2,8,0,6,5] [9] [] t80383 = true := by
  decide +kernel
def t80382 : CertTree := (.branch false t118898 [(2,t118899),(4,t118900)])
theorem t80382_ok : checkTreeNode 11 72 10 [1,4,0,3,0,2,9,8,7,6] [] [] t80382 = true := by
  dsimp only [t80382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118898_ok,t118899_ok,t118900_ok]
  decide +kernel
def t80381 : CertTree := (.branch false t118895 [(2,t118896),(6,t118897)])
theorem t80381_ok : checkTreeNode 11 72 10 [1,4,0,3,9,2,0,8,7,6] [] [] t80381 = true := by
  dsimp only [t80381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118895_ok,t118896_ok,t118897_ok]
  decide +kernel
def t80380 : CertTree := (.conflictDup 1 3 8 10)
theorem t80380_ok : checkTreeNode 11 72 10 [1,4,9,3,0,2,0,8,7,6] [] [] t80380 = true := by
  decide +kernel
def t80379 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80379_ok : checkTreeNode 11 72 10 [1,4,0,3,0,2,0,8,7,6] [9] [] t80379 = true := by
  decide +kernel
def t80378 : CertTree := (.advance 5 7 t118894)
theorem t80378_ok : checkTreeNode 11 72 10 [1,4,0,3,0,2,8,9,7,6] [] [] t80378 = true := by
  dsimp only [t80378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118894_ok]
  decide +kernel
def t80377 : CertTree := (.dual 10005 [(667,p 0x15290714830941442083c718838c2),(2000,p 0x4210)] [])
theorem t80377_ok : checkTreeNode 11 72 10 [1,4,0,3,9,2,8,0,7,6] [] [] t80377 = true := by
  decide +kernel
def t80376 : CertTree := (.conflictDup 1 3 8 10)
theorem t80376_ok : checkTreeNode 11 72 10 [1,4,9,3,0,2,8,0,7,6] [] [] t80376 = true := by
  decide +kernel
def t80375 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t80375_ok : checkTreeNode 11 72 10 [1,4,0,3,0,2,8,0,7,6] [9] [] t80375 = true := by
  decide +kernel
def t80374 : CertTree := (.branch false t118891 [(2,t118892),(4,t118893)])
theorem t80374_ok : checkTreeNode 11 72 10 [1,4,0,3,0,2,9,7,8,6] [] [] t80374 = true := by
  dsimp only [t80374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118891_ok,t118892_ok,t118893_ok]
  decide +kernel
def t80373 : CertTree := (.conflictDup 3 6 8 10)
theorem t80373_ok : checkTreeNode 11 72 10 [1,4,0,3,9,2,0,7,8,6] [] [] t80373 = true := by
  decide +kernel
def t80372 : CertTree := (.conflictDup 0 3 8 10)
theorem t80372_ok : checkTreeNode 11 72 10 [1,4,9,3,0,2,0,7,8,6] [] [] t80372 = true := by
  decide +kernel
def t80371 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80371_ok : checkTreeNode 11 72 10 [1,4,0,3,0,2,0,7,8,6] [9] [] t80371 = true := by
  decide +kernel
def t80370 : CertTree := (.conflictDup 6 8 8 10)
theorem t80370_ok : checkTreeNode 11 72 10 [1,4,0,3,0,2,8,7,9,6] [] [] t80370 = true := by
  decide +kernel
def t80369 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t80369_ok : checkTreeNode 11 72 10 [1,4,0,3,9,2,8,7,0,6] [] [] t80369 = true := by
  decide +kernel
def t80368 : CertTree := (.conflictDup 0 4 5 8)
theorem t80368_ok : checkTreeNode 11 72 10 [1,4,9,3,0,2,8,7,0,6] [] [] t80368 = true := by
  decide +kernel
def t80367 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t80367_ok : checkTreeNode 11 72 10 [1,4,0,3,0,2,8,7,0,6] [9] [] t80367 = true := by
  decide +kernel
def t80366 : CertTree := (.branch false t118887 [(2,t118888),(4,t118889),(7,t118890)])
theorem t80366_ok : checkTreeNode 11 72 10 [1,4,0,3,0,2,7,0,8,6] [] [] t80366 = true := by
  dsimp only [t80366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118887_ok,t118888_ok,t118889_ok,t118890_ok]
  decide +kernel
def t80365 : CertTree := (.branch false t118883 [(2,t118884),(4,t118885),(8,t118886)])
theorem t80365_ok : checkTreeNode 11 72 10 [1,4,0,3,0,2,7,8,0,6] [] [] t80365 = true := by
  dsimp only [t80365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118883_ok,t118884_ok,t118885_ok,t118886_ok]
  decide +kernel
def t80364 : CertTree := (.branch false t118880 [(2,t118881),(4,t118882)])
theorem t80364_ok : checkTreeNode 11 72 10 [1,4,0,3,0,2,9,8,6,7] [] [] t80364 = true := by
  dsimp only [t80364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118880_ok,t118881_ok,t118882_ok]
  decide +kernel
def t80363 : CertTree := (.conflictDup 3 6 7 9)
theorem t80363_ok : checkTreeNode 11 72 10 [1,4,0,3,9,2,0,8,6,7] [] [] t80363 = true := by
  decide +kernel
def t80362 : CertTree := (.conflictDup 1 3 8 10)
theorem t80362_ok : checkTreeNode 11 72 10 [1,4,9,3,0,2,0,8,6,7] [] [] t80362 = true := by
  decide +kernel
def t80361 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80361_ok : checkTreeNode 11 72 10 [1,4,0,3,0,2,0,8,6,7] [9] [] t80361 = true := by
  decide +kernel
def t80360 : CertTree := (.advance 5 7 t118879)
theorem t80360_ok : checkTreeNode 11 72 10 [1,4,0,3,0,2,8,9,6,7] [] [] t80360 = true := by
  dsimp only [t80360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118879_ok]
  decide +kernel
def t80359 : CertTree := (.dual 10005 [(667,p 0x15290714830941442083c718838c2),(2000,p 0x4210)] [])
theorem t80359_ok : checkTreeNode 11 72 10 [1,4,0,3,9,2,8,0,6,7] [] [] t80359 = true := by
  decide +kernel
def t80358 : CertTree := (.conflictDup 1 3 8 10)
theorem t80358_ok : checkTreeNode 11 72 10 [1,4,9,3,0,2,8,0,6,7] [] [] t80358 = true := by
  decide +kernel
def t80357 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t80357_ok : checkTreeNode 11 72 10 [1,4,0,3,0,2,8,0,6,7] [9] [] t80357 = true := by
  decide +kernel
def t80356 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t80356_ok : checkTreeNode 11 72 10 [1,4,0,3,0,2,9,7,6,8] [] [] t80356 = true := by
  decide +kernel
def t80355 : CertTree := (.conflictDup 3 6 8 10)
theorem t80355_ok : checkTreeNode 11 72 10 [1,4,0,3,9,2,0,7,6,8] [] [] t80355 = true := by
  decide +kernel
def t80354 : CertTree := (.conflictDup 0 3 8 10)
theorem t80354_ok : checkTreeNode 11 72 10 [1,4,9,3,0,2,0,7,6,8] [] [] t80354 = true := by
  decide +kernel
def t80353 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80353_ok : checkTreeNode 11 72 10 [1,4,0,3,0,2,0,7,6,8] [9] [] t80353 = true := by
  decide +kernel
def t80352 : CertTree := (.conflictDup 6 8 8 10)
theorem t80352_ok : checkTreeNode 11 72 10 [1,4,0,3,0,2,9,6,8,7] [] [] t80352 = true := by
  decide +kernel
def t80351 : CertTree := (.conflictDup 3 6 7 9)
theorem t80351_ok : checkTreeNode 11 72 10 [1,4,0,3,9,2,0,6,8,7] [] [] t80351 = true := by
  decide +kernel
def t80350 : CertTree := (.conflictDup 0 3 7 9)
theorem t80350_ok : checkTreeNode 11 72 10 [1,4,9,3,0,2,0,6,8,7] [] [] t80350 = true := by
  decide +kernel
def t80349 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80349_ok : checkTreeNode 11 72 10 [1,4,0,3,0,2,0,6,8,7] [9] [] t80349 = true := by
  decide +kernel
def t80348 : CertTree := (.conflictDup 6 8 8 10)
theorem t80348_ok : checkTreeNode 11 72 10 [1,4,0,3,0,2,9,6,7,8] [] [] t80348 = true := by
  decide +kernel
def t80347 : CertTree := (.dual 12 [(1,p 0xa92730939441c834618830c2)] [])
theorem t80347_ok : checkTreeNode 11 72 10 [1,4,0,3,9,2,0,6,7,8] [] [] t80347 = true := by
  decide +kernel
def t80346 : CertTree := (.conflictDup 1 3 7 9)
theorem t80346_ok : checkTreeNode 11 72 10 [1,4,9,3,0,2,0,6,7,8] [] [] t80346 = true := by
  decide +kernel
def t80345 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80345_ok : checkTreeNode 11 72 10 [1,4,0,3,0,2,0,6,7,8] [9] [] t80345 = true := by
  decide +kernel
def t46735 : CertTree := (.conflictDup 6 8 8 10)
theorem t46735_ok : checkTreeNode 11 72 9 [1,0,0,3,0,2,4,8,7,5] [] [] t46735 = true := by
  decide +kernel
def t46734 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(1154,p 0xa1082)] [])
theorem t46734_ok : checkTreeNode 11 72 9 [1,0,0,3,8,2,4,0,7,5] [] [] t46734 = true := by
  decide +kernel
def t46733 : CertTree := (.branch false t80393 [(1,t80394),(4,t80395),(7,t80396)])
theorem t46733_ok : checkTreeNode 11 72 9 [1,0,8,3,0,2,4,0,7,5] [] [] t46733 = true := by
  dsimp only [t46733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80393_ok,t80394_ok,t80395_ok,t80396_ok]
  decide +kernel
def t46732 : CertTree := (.advance 0 2 t80392)
theorem t46732_ok : checkTreeNode 11 72 9 [1,8,0,3,0,2,4,0,7,5] [] [] t46732 = true := by
  dsimp only [t46732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80392_ok]
  decide +kernel
def t46731 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t46731_ok : checkTreeNode 11 72 9 [1,0,0,3,0,2,4,0,7,5] [8] [] t46731 = true := by
  decide +kernel
def t46730 : CertTree := (.branch false t80387 [(2,t80388),(4,t80389),(7,t80390),(8,t80391)])
theorem t46730_ok : checkTreeNode 11 72 9 [1,7,0,3,0,2,4,0,0,5] [] [] t46730 = true := by
  dsimp only [t46730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80387_ok,t80388_ok,t80389_ok,t80390_ok,t80391_ok]
  decide +kernel
def t46729 : CertTree := (.dual 10002 [(1111,p 0x1524e61a314818a3122082),(556,p 0x1120e61a314818a3122082)] [])
theorem t46729_ok : checkTreeNode 11 72 9 [1,0,4,3,0,2,0,8,6,5] [] [] t46729 = true := by
  decide +kernel
def t46728 : CertTree := (.branch false t80383 [(1,t80384),(4,t80385),(7,t80386)])
theorem t46728_ok : checkTreeNode 11 72 9 [1,0,4,3,0,2,8,0,6,5] [] [] t46728 = true := by
  dsimp only [t46728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80383_ok,t80384_ok,t80385_ok,t80386_ok]
  decide +kernel
def t46727 : CertTree := (.conflictDup 3 5 8 10)
theorem t46727_ok : checkTreeNode 11 72 9 [1,0,4,3,8,2,0,0,6,5] [] [] t46727 = true := by
  decide +kernel
def t46726 : CertTree := (.dual 4 [(1,p 0x54f1ce61a2948),(1,p 0x113c7398294a)] [])
theorem t46726_ok : checkTreeNode 11 72 9 [1,8,4,3,0,2,0,0,6,5] [] [] t46726 = true := by
  decide +kernel
def t46725 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t46725_ok : checkTreeNode 11 72 9 [1,0,4,3,0,2,0,0,6,5] [8] [] t46725 = true := by
  decide +kernel
def t46724 : CertTree := (.branch false t80379 [(2,t80380),(4,t80381),(6,t80382)])
theorem t46724_ok : checkTreeNode 11 72 9 [1,4,0,3,0,2,0,8,7,6] [] [] t46724 = true := by
  dsimp only [t46724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80379_ok,t80380_ok,t80381_ok,t80382_ok]
  decide +kernel
def t46723 : CertTree := (.branch false t80375 [(2,t80376),(4,t80377),(7,t80378)])
theorem t46723_ok : checkTreeNode 11 72 9 [1,4,0,3,0,2,8,0,7,6] [] [] t46723 = true := by
  dsimp only [t46723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80375_ok,t80376_ok,t80377_ok,t80378_ok]
  decide +kernel
def t46722 : CertTree := (.conflictDup 3 6 8 10)
theorem t46722_ok : checkTreeNode 11 72 9 [1,4,0,3,8,2,0,0,7,6] [] [] t46722 = true := by
  decide +kernel
def t46721 : CertTree := (.conflictDup 0 3 8 10)
theorem t46721_ok : checkTreeNode 11 72 9 [1,4,8,3,0,2,0,0,7,6] [] [] t46721 = true := by
  decide +kernel
def t46720 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t46720_ok : checkTreeNode 11 72 9 [1,4,0,3,0,2,0,0,7,6] [8] [] t46720 = true := by
  decide +kernel
def t46719 : CertTree := (.branch false t80371 [(2,t80372),(4,t80373),(6,t80374)])
theorem t46719_ok : checkTreeNode 11 72 9 [1,4,0,3,0,2,0,7,8,6] [] [] t46719 = true := by
  dsimp only [t46719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80371_ok,t80372_ok,t80373_ok,t80374_ok]
  decide +kernel
def t46718 : CertTree := (.branch false t80367 [(2,t80368),(4,t80369),(8,t80370)])
theorem t46718_ok : checkTreeNode 11 72 9 [1,4,0,3,0,2,8,7,0,6] [] [] t46718 = true := by
  dsimp only [t46718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80367_ok,t80368_ok,t80369_ok,t80370_ok]
  decide +kernel
def t46717 : CertTree := (.dual 12 [(1,p 0x54a4a0a94730839441c834618830c2)] [])
theorem t46717_ok : checkTreeNode 11 72 9 [1,4,0,3,8,2,0,7,0,6] [] [] t46717 = true := by
  decide +kernel
def t46716 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0x2a5250448398314a)] [])
theorem t46716_ok : checkTreeNode 11 72 9 [1,4,8,3,0,2,0,7,0,6] [] [] t46716 = true := by
  decide +kernel
def t46715 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t46715_ok : checkTreeNode 11 72 9 [1,4,0,3,0,2,0,7,0,6] [8] [] t46715 = true := by
  decide +kernel
def t46714 : CertTree := (.advance 5 7 t80366)
theorem t46714_ok : checkTreeNode 11 72 9 [1,4,0,3,0,2,7,0,8,6] [] [] t46714 = true := by
  dsimp only [t46714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80366_ok]
  decide +kernel
def t46713 : CertTree := (.advance 5 7 t80365)
theorem t46713_ok : checkTreeNode 11 72 9 [1,4,0,3,0,2,7,8,0,6] [] [] t46713 = true := by
  dsimp only [t46713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80365_ok]
  decide +kernel
def t46712 : CertTree := (.dual 9998 [(526,p 0x555290714830a41442083c718838c2),(527,p 0x1544841c18c6),(1579,p 0x54842018c6),(526,p 0x264210)] [])
theorem t46712_ok : checkTreeNode 11 72 9 [1,4,0,3,8,2,7,0,0,6] [] [] t46712 = true := by
  decide +kernel
def t46711 : CertTree := (.dual 40 [(1,p 0x55529071483111ca40e51862883142),(10,p 0x2a8908388418314a),(6,p 0xa4a4294a)] [])
theorem t46711_ok : checkTreeNode 11 72 9 [1,4,8,3,0,2,7,0,0,6] [] [] t46711 = true := by
  decide +kernel
def t46710 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t46710_ok : checkTreeNode 11 72 9 [1,4,0,3,0,2,7,0,0,6] [8] [] t46710 = true := by
  decide +kernel
def t46709 : CertTree := (.branch false t80361 [(2,t80362),(4,t80363),(6,t80364)])
theorem t46709_ok : checkTreeNode 11 72 9 [1,4,0,3,0,2,0,8,6,7] [] [] t46709 = true := by
  dsimp only [t46709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80361_ok,t80362_ok,t80363_ok,t80364_ok]
  decide +kernel
def t46708 : CertTree := (.branch false t80357 [(2,t80358),(4,t80359),(7,t80360)])
theorem t46708_ok : checkTreeNode 11 72 9 [1,4,0,3,0,2,8,0,6,7] [] [] t46708 = true := by
  dsimp only [t46708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80357_ok,t80358_ok,t80359_ok,t80360_ok]
  decide +kernel
def t46707 : CertTree := (.conflictDup 3 6 8 10)
theorem t46707_ok : checkTreeNode 11 72 9 [1,4,0,3,8,2,0,0,6,7] [] [] t46707 = true := by
  decide +kernel
def t46706 : CertTree := (.conflictDup 0 3 8 10)
theorem t46706_ok : checkTreeNode 11 72 9 [1,4,8,3,0,2,0,0,6,7] [] [] t46706 = true := by
  decide +kernel
def t46705 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t46705_ok : checkTreeNode 11 72 9 [1,4,0,3,0,2,0,0,6,7] [8] [] t46705 = true := by
  decide +kernel
def t46704 : CertTree := (.branch false t80353 [(2,t80354),(4,t80355),(6,t80356)])
theorem t46704_ok : checkTreeNode 11 72 9 [1,4,0,3,0,2,0,7,6,8] [] [] t46704 = true := by
  dsimp only [t46704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80353_ok,t80354_ok,t80355_ok,t80356_ok]
  decide +kernel
def t46703 : CertTree := (.dual 33 [(1,p 0xa94a48a520528e29462641483c718838c2),(3,p 0x2a529229481e314824418820c2)] [])
theorem t46703_ok : checkTreeNode 11 72 9 [1,4,0,3,0,2,8,7,6,0] [] [] t46703 = true := by
  decide +kernel
def t46702 : CertTree := (.conflictDup 3 6 7 9)
theorem t46702_ok : checkTreeNode 11 72 9 [1,4,0,3,8,2,0,7,6,0] [] [] t46702 = true := by
  decide +kernel
def t46701 : CertTree := (.conflictDup 0 3 7 9)
theorem t46701_ok : checkTreeNode 11 72 9 [1,4,8,3,0,2,0,7,6,0] [] [] t46701 = true := by
  decide +kernel
def t46700 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t46700_ok : checkTreeNode 11 72 9 [1,4,0,3,0,2,0,7,6,0] [8] [] t46700 = true := by
  decide +kernel
def t46699 : CertTree := (.branch false t80349 [(2,t80350),(4,t80351),(6,t80352)])
theorem t46699_ok : checkTreeNode 11 72 9 [1,4,0,3,0,2,0,6,8,7] [] [] t46699 = true := by
  dsimp only [t46699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80349_ok,t80350_ok,t80351_ok,t80352_ok]
  decide +kernel
def t46698 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271a314824418820c2)] [])
theorem t46698_ok : checkTreeNode 11 72 9 [1,4,0,3,0,2,8,6,0,7] [] [] t46698 = true := by
  decide +kernel
def t46697 : CertTree := (.dual 10000 [(556,p 0x54a4a0a94730939441c834618830c2),(277,p 0x54a4a0992730839441c834618830c2),(3334,p 0x4a52)] [])
theorem t46697_ok : checkTreeNode 11 72 9 [1,4,0,3,8,2,0,6,0,7] [] [] t46697 = true := by
  decide +kernel
def t46696 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0x2a5250448398314a)] [])
theorem t46696_ok : checkTreeNode 11 72 9 [1,4,8,3,0,2,0,6,0,7] [] [] t46696 = true := by
  decide +kernel
def t46695 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t46695_ok : checkTreeNode 11 72 9 [1,4,0,3,0,2,0,6,0,7] [8] [] t46695 = true := by
  decide +kernel
def t46694 : CertTree := (.branch false t80345 [(2,t80346),(4,t80347),(6,t80348)])
theorem t46694_ok : checkTreeNode 11 72 9 [1,4,0,3,0,2,0,6,7,8] [] [] t46694 = true := by
  dsimp only [t46694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80345_ok,t80346_ok,t80347_ok,t80348_ok]
  decide +kernel
def t46693 : CertTree := (.dual 33 [(1,p 0xa94a48a520528e29462641483c718838c2),(3,p 0x2a529229481e314824418820c2)] [])
theorem t46693_ok : checkTreeNode 11 72 9 [1,4,0,3,0,2,8,6,7,0] [] [] t46693 = true := by
  decide +kernel
def t46692 : CertTree := (.conflictDup 3 6 7 9)
theorem t46692_ok : checkTreeNode 11 72 9 [1,4,0,3,8,2,0,6,7,0] [] [] t46692 = true := by
  decide +kernel
def t46691 : CertTree := (.conflictDup 0 3 7 9)
theorem t46691_ok : checkTreeNode 11 72 9 [1,4,8,3,0,2,0,6,7,0] [] [] t46691 = true := by
  decide +kernel
def t46690 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t46690_ok : checkTreeNode 11 72 9 [1,4,0,3,0,2,0,6,7,0] [8] [] t46690 = true := by
  decide +kernel
def t23311 : CertTree := (.branch false t46731 [(1,t46732),(2,t46733),(4,t46734),(7,t46735)])
theorem t23311_ok : checkTreeNode 11 72 8 [1,0,0,3,0,2,4,0,7,5] [] [] t23311 = true := by
  dsimp only [t23311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46731_ok,t46732_ok,t46733_ok,t46734_ok,t46735_ok]
  decide +kernel
def t23310 : CertTree := (.dual 5000 [(156,p 0xa94940a49c524c4472906962882),(469,p 0xa94940a49c524c4472904922082)] [])
theorem t23310_ok : checkTreeNode 11 72 8 [1,0,0,3,0,2,4,7,0,5] [] [] t23310 = true := by
  decide +kernel
def t23309 : CertTree := (.dual 10005 [(667,p 0xaaa520e290614828a41079e3882),(1000,p 0x29290a1082)] [])
theorem t23309_ok : checkTreeNode 11 72 8 [1,0,0,3,7,2,4,0,0,5] [] [] t23309 = true := by
  decide +kernel
def t23308 : CertTree := (.dual 25 [(1,p 0xaaa520e29061e39481ca3122082),(1,p 0xaaa520e29061e394818a3122082),(1,p 0xaaa4a0e25061e394818a3122082),(3,p 0x25290a1082)] [])
theorem t23308_ok : checkTreeNode 11 72 8 [1,0,7,3,0,2,4,0,0,5] [] [] t23308 = true := by
  decide +kernel
def t23307 : CertTree := (.advance 0 2 t46730)
theorem t23307_ok : checkTreeNode 11 72 8 [1,7,0,3,0,2,4,0,0,5] [] [] t23307 = true := by
  dsimp only [t23307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46730_ok]
  decide +kernel
def t23306 : CertTree := (.dual 30 [(1,p 0x1554a41c520c4472906962882),(2,p 0x1554a41c420c3c62905922082),(2,p 0x2a521034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t23306_ok : checkTreeNode 11 72 8 [1,0,0,3,0,2,4,0,0,5] [7] [] t23306 = true := by
  decide +kernel
def t23305 : CertTree := (.branch false t46725 [(1,t46726),(4,t46727),(6,t46728),(7,t46729)])
theorem t23305_ok : checkTreeNode 11 72 8 [1,0,4,3,0,2,0,0,6,5] [] [] t23305 = true := by
  dsimp only [t23305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46725_ok,t46726_ok,t46727_ok,t46728_ok,t46729_ok]
  decide +kernel
def t23304 : CertTree := (.branch false t46720 [(2,t46721),(4,t46722),(6,t46723),(7,t46724)])
theorem t23304_ok : checkTreeNode 11 72 8 [1,4,0,3,0,2,0,0,7,6] [] [] t23304 = true := by
  dsimp only [t23304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46720_ok,t46721_ok,t46722_ok,t46723_ok,t46724_ok]
  decide +kernel
def t23303 : CertTree := (.branch false t46715 [(2,t46716),(4,t46717),(6,t46718),(8,t46719)])
theorem t23303_ok : checkTreeNode 11 72 8 [1,4,0,3,0,2,0,7,0,6] [] [] t23303 = true := by
  dsimp only [t23303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46715_ok,t46716_ok,t46717_ok,t46718_ok,t46719_ok]
  decide +kernel
def t23302 : CertTree := (.branch false t46710 [(2,t46711),(4,t46712),(7,t46713),(8,t46714)])
theorem t23302_ok : checkTreeNode 11 72 8 [1,4,0,3,0,2,7,0,0,6] [] [] t23302 = true := by
  dsimp only [t23302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46710_ok,t46711_ok,t46712_ok,t46713_ok,t46714_ok]
  decide +kernel
def t23301 : CertTree := (.dual 9997 [(833,p 0xaaaa92730839441c834618830c2),(834,p 0xaa239ce),(833,p 0x264210),(833,p 0x4a52)] [])
theorem t23301_ok : checkTreeNode 11 72 8 [1,4,0,3,7,2,0,0,0,6] [] [] t23301 = true := by
  decide +kernel
def t23300 : CertTree := (.dual 3 [(1,p 0x154d11ce61a2948)] [])
theorem t23300_ok : checkTreeNode 11 72 8 [1,4,7,3,0,2,0,0,0,6] [] [] t23300 = true := by
  decide +kernel
def t23299 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t23299_ok : checkTreeNode 11 72 8 [1,4,0,3,0,2,0,0,0,6] [7] [] t23299 = true := by
  decide +kernel
def t23298 : CertTree := (.branch false t46705 [(2,t46706),(4,t46707),(6,t46708),(7,t46709)])
theorem t23298_ok : checkTreeNode 11 72 8 [1,4,0,3,0,2,0,0,6,7] [] [] t23298 = true := by
  dsimp only [t23298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46705_ok,t46706_ok,t46707_ok,t46708_ok,t46709_ok]
  decide +kernel
def t23297 : CertTree := (.branch false t46700 [(2,t46701),(4,t46702),(6,t46703),(9,t46704)])
theorem t23297_ok : checkTreeNode 11 72 8 [1,4,0,3,0,2,0,7,6,0] [] [] t23297 = true := by
  dsimp only [t23297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46700_ok,t46701_ok,t46702_ok,t46703_ok,t46704_ok]
  decide +kernel
def t23296 : CertTree := (.dual 7 [(1,p 0x1529492a4a0e25061e39482c418820c2)] [])
theorem t23296_ok : checkTreeNode 11 72 8 [1,4,0,3,0,2,7,0,6,0] [] [] t23296 = true := by
  decide +kernel
def t23295 : CertTree := (.dual 9999 [(714,p 0x1529492aa94730939441c834618830c2),(119,p 0x1529492a890730739439c834618830c2),(834,p 0xa5284210),(5238,p 0x5294)] [])
theorem t23295_ok : checkTreeNode 11 72 8 [1,4,0,3,7,2,0,0,6,0] [] [] t23295 = true := by
  decide +kernel
def t23294 : CertTree := (.dual 2 [(1,p 0xa94a4933c7398314a)] [])
theorem t23294_ok : checkTreeNode 11 72 8 [1,4,7,3,0,2,0,0,6,0] [] [] t23294 = true := by
  decide +kernel
def t23293 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t23293_ok : checkTreeNode 11 72 8 [1,4,0,3,0,2,0,0,6,0] [7] [] t23293 = true := by
  decide +kernel
def t23292 : CertTree := (.branch false t46695 [(2,t46696),(4,t46697),(6,t46698),(8,t46699)])
theorem t23292_ok : checkTreeNode 11 72 8 [1,4,0,3,0,2,0,6,0,7] [] [] t23292 = true := by
  dsimp only [t23292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46695_ok,t46696_ok,t46697_ok,t46698_ok,t46699_ok]
  decide +kernel
def t23291 : CertTree := (.branch false t46690 [(2,t46691),(4,t46692),(6,t46693),(9,t46694)])
theorem t23291_ok : checkTreeNode 11 72 8 [1,4,0,3,0,2,0,6,7,0] [] [] t23291 = true := by
  dsimp only [t23291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46690_ok,t46691_ok,t46692_ok,t46693_ok,t46694_ok]
  decide +kernel
def t23290 : CertTree := (.dual 10002 [(357,p 0x1554a4a0524e292622394834518828c2),(714,p 0x1554a4a0524e25261e394824418820c2),(358,p 0x1554a4a04a4e25261e314824418820c2)] [])
theorem t23290_ok : checkTreeNode 11 72 8 [1,4,0,3,0,2,7,6,0,0] [] [] t23290 = true := by
  decide +kernel
def t23289 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t23289_ok : checkTreeNode 11 72 8 [1,4,0,3,7,2,0,6,0,0] [] [] t23289 = true := by
  decide +kernel
def t23288 : CertTree := (.dual 4 [(1,p 0x2aa94941120e61a3148)] [])
theorem t23288_ok : checkTreeNode 11 72 8 [1,4,7,3,0,2,0,6,0,0] [] [] t23288 = true := by
  decide +kernel
def t23287 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t23287_ok : checkTreeNode 11 72 8 [1,4,0,3,0,2,0,6,0,0] [7] [] t23287 = true := by
  decide +kernel
def t9044 : CertTree := (.branch false t23306 [(1,t23307),(2,t23308),(4,t23309),(7,t23310),(8,t23311)])
theorem t9044_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,4,0,0,5] [] [] t9044 = true := by
  dsimp only [t9044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23306_ok,t23307_ok,t23308_ok,t23309_ok,t23310_ok,t23311_ok]
  decide +kernel
def t9043 : CertTree := (.advance 2 4 t23305)
theorem t9043_ok : checkTreeNode 11 72 7 [1,0,4,3,0,2,0,0,6,5] [] [] t9043 = true := by
  dsimp only [t9043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23305_ok]
  decide +kernel
def t9042 : CertTree := (.dual 10002 [(1111,p 0xa94941524e61a314818a3122082),(556,p 0xa94941120e61a314818a3122082)] [])
theorem t9042_ok : checkTreeNode 11 72 7 [1,0,4,3,0,2,0,6,0,5] [] [] t9042 = true := by
  decide +kernel
def t9041 : CertTree := (.dual 9999 [(278,p 0xaaa520e29061e39481ca3122082),(833,p 0xaaa520e25061e39481ca3122082),(833,p 0x1521080e1882),(278,p 0x4a52)] [])
theorem t9041_ok : checkTreeNode 11 72 7 [1,0,4,3,0,2,6,0,0,5] [] [] t9041 = true := by
  decide +kernel
def t9040 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t9040_ok : checkTreeNode 11 72 7 [1,0,4,3,6,2,0,0,0,5] [] [] t9040 = true := by
  decide +kernel
def t9039 : CertTree := (.conflictDup 0 2 2 4)
theorem t9039_ok : checkTreeNode 11 72 7 [1,6,4,3,0,2,0,0,0,5] [] [] t9039 = true := by
  decide +kernel
def t9038 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t9038_ok : checkTreeNode 11 72 7 [1,0,4,3,0,2,0,0,0,5] [6] [] t9038 = true := by
  decide +kernel
def t9037 : CertTree := (.branch false t23299 [(2,t23300),(4,t23301),(6,t23302),(7,t23303),(8,t23304)])
theorem t9037_ok : checkTreeNode 11 72 7 [1,4,0,3,0,2,0,0,0,6] [] [] t9037 = true := by
  dsimp only [t9037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23299_ok,t23300_ok,t23301_ok,t23302_ok,t23303_ok,t23304_ok]
  decide +kernel
def t9036 : CertTree := (.branch false t23293 [(2,t23294),(4,t23295),(6,t23296),(7,t23297),(9,t23298)])
theorem t9036_ok : checkTreeNode 11 72 7 [1,4,0,3,0,2,0,0,6,0] [] [] t9036 = true := by
  dsimp only [t9036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23293_ok,t23294_ok,t23295_ok,t23296_ok,t23297_ok,t23298_ok]
  decide +kernel
def t9035 : CertTree := (.branch false t23287 [(2,t23288),(4,t23289),(6,t23290),(8,t23291),(9,t23292)])
theorem t9035_ok : checkTreeNode 11 72 7 [1,4,0,3,0,2,0,6,0,0] [] [] t9035 = true := by
  dsimp only [t9035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23287_ok,t23288_ok,t23289_ok,t23290_ok,t23291_ok,t23292_ok]
  decide +kernel
def t9034 : CertTree := (.dual 10005 [(159,p 0x2aaaa520e29062239483c718838c2),(1111,p 0x2aaaa4a0e25061e394824418820c2),(159,p 0x2aaa6420e21061e314824418820c2),(1587,p 0x2a4a52),(3968,p 0x5294)] [])
theorem t9034_ok : checkTreeNode 11 72 7 [1,4,0,3,0,2,6,0,0,0] [] [] t9034 = true := by
  decide +kernel
def t9033 : CertTree := (.dual 9998 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2a9a239ce),(833,p 0xaa64210),(2500,p 0x2a4a52)] [])
theorem t9033_ok : checkTreeNode 11 72 7 [1,4,0,3,6,2,0,0,0,0] [] [] t9033 = true := by
  decide +kernel
def t9032 : CertTree := (.dual 16 [(1,p 0x155554c939878c520628c3144),(1,p 0x15555448398394a),(1,p 0x155553c7398314a),(1,p 0x155513c7398314a),(5,p 0x5294)] [])
theorem t9032_ok : checkTreeNode 11 72 7 [1,4,6,3,0,2,0,0,0,0] [] [] t9032 = true := by
  decide +kernel
def t9031 : CertTree := (.dual 30 [(1,p 0x55555528e622394834518828c2),(2,p 0x55555520e61e31482c418820c2),(2,p 0x55554f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t9031_ok : checkTreeNode 11 72 7 [1,4,0,3,0,2,0,0,0,0] [6] [] t9031 = true := by
  decide +kernel
def t2748 : CertTree := (.advance 5 7 t9044)
theorem t2748_ok : checkTreeNode 11 72 6 [1,0,0,3,0,2,4,0,0,5] [] [] t2748 = true := by
  dsimp only [t2748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9044_ok]
  decide +kernel
def t2747 : CertTree := (.dual 8 [(1,p 0x2a529254a41c4a0c3c72906922082),(1,p 0x294a0a1082)] [])
theorem t2747_ok : checkTreeNode 11 72 6 [1,0,0,3,0,2,4,0,5,0] [] [] t2747 = true := by
  decide +kernel
def t2746 : CertTree := (.dual 8 [(1,p 0x2aa94940a49c4a4c3c72906922082),(1,p 0x1525290a1082)] [])
theorem t2746_ok : checkTreeNode 11 72 6 [1,0,0,3,0,2,4,5,0,0] [] [] t2746 = true := by
  decide +kernel
def t2745 : CertTree := (.dual 30 [(1,p 0x1555529071483084146962882),(2,p 0xaaaa9483884185922082),(2,p 0x1554a42038e1882),(1,p 0x1529290a1082),(9,p 0x5294)] [])
theorem t2745_ok : checkTreeNode 11 72 6 [1,0,0,3,5,2,4,0,0,0] [] [] t2745 = true := by
  decide +kernel
def t2744 : CertTree := (.dual 8 [(1,p 0x2aaaa520e25061e394818a3122082),(1,p 0x1525290a1082)] [])
theorem t2744_ok : checkTreeNode 11 72 6 [1,0,5,3,0,2,4,0,0,0] [] [] t2744 = true := by
  decide +kernel
def t2743 : CertTree := (.conflictDup 0 2 5 7)
theorem t2743_ok : checkTreeNode 11 72 6 [1,5,0,3,0,2,4,0,0,0] [] [] t2743 = true := by
  decide +kernel
def t2742 : CertTree := (.dual 30 [(1,p 0x55554a41c520c4472906962882),(2,p 0x55554a41c420c3c62905922082),(2,p 0xaaa521034529038e1882),(1,p 0x2a525214a50a1082),(9,p 0x5294)] [])
theorem t2742_ok : checkTreeNode 11 72 6 [1,0,0,3,0,2,4,0,0,0] [5] [] t2742 = true := by
  decide +kernel
def t2741 : CertTree := (.branch false t9038 [(1,t9039),(4,t9040),(6,t9041),(7,t9042),(8,t9043)])
theorem t2741_ok : checkTreeNode 11 72 6 [1,0,4,3,0,2,0,0,0,5] [] [] t2741 = true := by
  dsimp only [t2741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9038_ok,t9039_ok,t9040_ok,t9041_ok,t9042_ok,t9043_ok]
  decide +kernel
def t2740 : CertTree := (.dual 10000 [(1207,p 0x2a529255324e61e314818a3122082),(172,p 0x2a529255320e61a314818a3122082),(173,p 0x1529492678e730d14a4122082),(172,p 0x2a529244f1ce60e1882)] [])
theorem t2740_ok : checkTreeNode 11 72 6 [1,0,4,3,0,2,0,0,5,0] [] [] t2740 = true := by
  decide +kernel
def t2739 : CertTree := (.dual 10002 [(833,p 0x2aa94941520e61e314818a3122082),(834,p 0x2aa94941320e61a314814a3122082),(416,p 0xaa64a50)] [])
theorem t2739_ok : checkTreeNode 11 72 6 [1,0,4,3,0,2,0,5,0,0] [] [] t2739 = true := by
  decide +kernel
def t2738 : CertTree := (.conflictDup 2 4 5 7)
theorem t2738_ok : checkTreeNode 11 72 6 [1,0,4,3,0,2,5,0,0,0] [] [] t2738 = true := by
  decide +kernel
def t2737 : CertTree := (.conflictDup 2 4 4 6)
theorem t2737_ok : checkTreeNode 11 72 6 [1,0,4,3,5,2,0,0,0,0] [] [] t2737 = true := by
  decide +kernel
def t2736 : CertTree := (.dual 30 [(1,p 0x2aaaaa9473111ca40c51852882942),(2,p 0xaaaaaa41cc3c62902946),(2,p 0x55554f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t2736_ok : checkTreeNode 11 72 6 [1,5,4,3,0,2,0,0,0,0] [] [] t2736 = true := by
  decide +kernel
def t2735 : CertTree := (.dual 30 [(1,p 0x55555528e622394818a3162882),(2,p 0x55555520e61e314814a3122082),(2,p 0x2aaaa78e730d14a40e1882),(1,p 0x54a4a439ce14a50a1082),(9,p 0x5294)] [])
theorem t2735_ok : checkTreeNode 11 72 6 [1,0,4,3,0,2,0,0,0,0] [5] [] t2735 = true := by
  decide +kernel
def t2734 : CertTree := (.branch false t9031 [(2,t9032),(4,t9033),(6,t9034),(7,t9035),(8,t9036),(9,t9037)])
theorem t2734_ok : checkTreeNode 11 72 6 [1,4,0,3,0,2,0,0,0,0] [] [] t2734 = true := by
  dsimp only [t2734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9031_ok,t9032_ok,t9033_ok,t9034_ok,t9035_ok,t9036_ok,t9037_ok]
  decide +kernel
def t575 : CertTree := (.branch false t2742 [(1,t2743),(2,t2744),(4,t2745),(7,t2746),(8,t2747),(9,t2748)])
theorem t575_ok : checkTreeNode 11 72 5 [1,0,0,3,0,2,4,0,0,0] [] [] t575 = true := by
  dsimp only [t575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2742_ok,t2743_ok,t2744_ok,t2745_ok,t2746_ok,t2747_ok,t2748_ok]
  decide +kernel
def t574 : CertTree := (.dual 10004 [(650,p 0x55555528e612728939069a3082),(73,p 0x55554f1ce60e728739069a3082),(606,p 0x5554c739c48a1082),(58,p 0x1554942048a1082),(607,p 0x1529290a1082)] [])
theorem t574_ok : checkTreeNode 11 72 5 [1,0,0,3,4,2,0,0,0,0] [] [] t574 = true := by
  decide +kernel
def t573 : CertTree := (.branch false t2735 [(1,t2736),(4,t2737),(6,t2738),(7,t2739),(8,t2740),(9,t2741)])
theorem t573_ok : checkTreeNode 11 72 5 [1,0,4,3,0,2,0,0,0,0] [] [] t573 = true := by
  dsimp only [t573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2735_ok,t2736_ok,t2737_ok,t2738_ok,t2739_ok,t2740_ok,t2741_ok]
  decide +kernel
def t572 : CertTree := (.advance 0 2 t2734)
theorem t572_ok : checkTreeNode 11 72 5 [1,4,0,3,0,2,0,0,0,0] [] [] t572 = true := by
  dsimp only [t572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2734_ok]
  decide +kernel
end Pure11L72
