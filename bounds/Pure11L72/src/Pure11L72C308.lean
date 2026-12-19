import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229680 : CertTree := (.conflictDup 0 4 6 9)
theorem t229680_ok : checkTreeNode 11 72 17 [3,6,16,1,10,4,8,13,5,2] [] [] t229680 = true := by
  decide +kernel
def t229679 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t229679_ok : checkTreeNode 11 72 17 [3,6,0,1,10,4,8,13,5,2] [16] [] t229679 = true := by
  decide +kernel
def t229678 : CertTree := (.conflictDup 3 6 7 9)
theorem t229678_ok : checkTreeNode 11 72 17 [3,9,5,1,16,4,7,13,8,2] [] [] t229678 = true := by
  decide +kernel
def t229677 : CertTree := (.dual 30 [(1,p 0x111ca40c51852882942),(2,p 0x3c62902946),(2,p 0x1a2948),(1,p 0x294a)] [])
theorem t229677_ok : checkTreeNode 11 72 17 [3,9,5,1,0,4,7,13,8,2] [16] [] t229677 = true := by
  decide +kernel
def t228199 : CertTree := (.branch false t229679 [(2,t229680)])
theorem t228199_ok : checkTreeNode 11 72 16 [3,6,0,1,10,4,8,13,5,2] [] [] t228199 = true := by
  dsimp only [t228199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229679_ok,t229680_ok]
  decide +kernel
def t228198 : CertTree := (.branch false t229677 [(4,t229678)])
theorem t228198_ok : checkTreeNode 11 72 16 [3,9,5,1,0,4,7,13,8,2] [] [] t228198 = true := by
  dsimp only [t228198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229677_ok,t229678_ok]
  decide +kernel
def t225213 : CertTree := (.advance 3 6 t228199)
theorem t225213_ok : checkTreeNode 11 72 15 [3,6,0,1,10,4,8,13,5,2] [] [] t225213 = true := by
  dsimp only [t225213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228199_ok]
  decide +kernel
def t225212 : CertTree := (.advance 1 4 t228198)
theorem t225212_ok : checkTreeNode 11 72 15 [3,9,5,1,0,4,7,13,8,2] [] [] t225212 = true := by
  dsimp only [t225212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228198_ok]
  decide +kernel
def t218914 : CertTree := (.advance 4 6 t225213)
theorem t218914_ok : checkTreeNode 11 72 14 [3,6,0,1,10,4,8,13,5,2] [] [] t218914 = true := by
  dsimp only [t218914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225213_ok]
  decide +kernel
def t218913 : CertTree := (.conflictDup 0 3 4 7)
theorem t218913_ok : checkTreeNode 11 72 14 [3,6,13,1,10,4,8,0,5,2] [] [] t218913 = true := by
  decide +kernel
def t218912 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t218912_ok : checkTreeNode 11 72 14 [3,6,0,1,10,4,8,0,5,2] [13] [] t218912 = true := by
  decide +kernel
def t218911 : CertTree := (.conflictDup 0 4 7 10)
theorem t218911_ok : checkTreeNode 11 72 14 [3,6,10,1,0,4,8,13,5,2] [] [] t218911 = true := by
  decide +kernel
def t218910 : CertTree := (.conflictDup 1 4 4 6)
theorem t218910_ok : checkTreeNode 11 72 14 [3,6,10,1,13,4,8,0,5,2] [] [] t218910 = true := by
  decide +kernel
def t218909 : CertTree := (.dual 5 [(1,p 0x2a4a0e3462902946)] [])
theorem t218909_ok : checkTreeNode 11 72 14 [3,6,10,1,0,4,8,0,5,2] [13] [] t218909 = true := by
  decide +kernel
def t218908 : CertTree := (.conflictDup 3 7 7 10)
theorem t218908_ok : checkTreeNode 11 72 14 [3,7,0,1,11,4,5,13,6,2] [] [] t218908 = true := by
  decide +kernel
def t218907 : CertTree := (.conflictDup 1 3 4 7)
theorem t218907_ok : checkTreeNode 11 72 14 [3,7,13,1,11,4,5,0,6,2] [] [] t218907 = true := by
  decide +kernel
def t218906 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t218906_ok : checkTreeNode 11 72 14 [3,7,0,1,11,4,5,0,6,2] [13] [] t218906 = true := by
  decide +kernel
def t218905 : CertTree := (.conflictDup 0 3 7 10)
theorem t218905_ok : checkTreeNode 11 72 14 [3,7,11,1,0,4,5,13,6,2] [] [] t218905 = true := by
  decide +kernel
def t218904 : CertTree := (.conflictDup 0 4 4 7)
theorem t218904_ok : checkTreeNode 11 72 14 [3,7,11,1,13,4,5,0,6,2] [] [] t218904 = true := by
  decide +kernel
def t218903 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t218903_ok : checkTreeNode 11 72 14 [3,7,11,1,0,4,5,0,6,2] [13] [] t218903 = true := by
  decide +kernel
def t218902 : CertTree := (.conflictDup 0 4 6 8)
theorem t218902_ok : checkTreeNode 11 72 14 [3,8,6,1,0,4,5,13,10,2] [] [] t218902 = true := by
  decide +kernel
def t218901 : CertTree := (.conflictDup 0 3 4 6)
theorem t218901_ok : checkTreeNode 11 72 14 [3,8,6,1,13,4,5,0,10,2] [] [] t218901 = true := by
  decide +kernel
def t218900 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218900_ok : checkTreeNode 11 72 14 [3,8,6,1,0,4,5,0,10,2] [13] [] t218900 = true := by
  decide +kernel
def t218899 : CertTree := (.advance 1 3 t225212)
theorem t218899_ok : checkTreeNode 11 72 14 [3,9,5,1,0,4,7,13,8,2] [] [] t218899 = true := by
  dsimp only [t218899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225212_ok]
  decide +kernel
def t218898 : CertTree := (.conflictDup 0 3 4 6)
theorem t218898_ok : checkTreeNode 11 72 14 [3,9,5,1,13,4,7,0,8,2] [] [] t218898 = true := by
  decide +kernel
def t218897 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218897_ok : checkTreeNode 11 72 14 [3,9,5,1,0,4,7,0,8,2] [13] [] t218897 = true := by
  decide +kernel
def t218896 : CertTree := (.conflictDup 3 7 7 10)
theorem t218896_ok : checkTreeNode 11 72 14 [3,5,0,1,11,4,6,13,7,2] [] [] t218896 = true := by
  decide +kernel
def t218895 : CertTree := (.conflictDup 0 3 4 7)
theorem t218895_ok : checkTreeNode 11 72 14 [3,5,13,1,11,4,6,0,7,2] [] [] t218895 = true := by
  decide +kernel
def t218894 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t218894_ok : checkTreeNode 11 72 14 [3,5,0,1,11,4,6,0,7,2] [13] [] t218894 = true := by
  decide +kernel
def t218893 : CertTree := (.conflictDup 0 4 7 9)
theorem t218893_ok : checkTreeNode 11 72 14 [3,5,11,1,0,4,6,13,7,2] [] [] t218893 = true := by
  decide +kernel
def t218892 : CertTree := (.conflictDup 1 4 4 6)
theorem t218892_ok : checkTreeNode 11 72 14 [3,5,11,1,13,4,6,0,7,2] [] [] t218892 = true := by
  decide +kernel
def t218891 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t218891_ok : checkTreeNode 11 72 14 [3,5,11,1,0,4,6,0,7,2] [13] [] t218891 = true := by
  decide +kernel
def t205165 : CertTree := (.conflictDup 1 3 7 10)
theorem t205165_ok : checkTreeNode 11 72 13 [3,11,8,1,0,4,6,12,5,2] [] [] t205165 = true := by
  decide +kernel
def t205164 : CertTree := (.conflictDup 0 3 4 7)
theorem t205164_ok : checkTreeNode 11 72 13 [3,11,8,1,12,4,6,0,5,2] [] [] t205164 = true := by
  decide +kernel
def t205163 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t205163_ok : checkTreeNode 11 72 13 [3,11,8,1,0,4,6,0,5,2] [12] [] t205163 = true := by
  decide +kernel
def t205162 : CertTree := (.conflictDup 0 4 6 8)
theorem t205162_ok : checkTreeNode 11 72 13 [3,6,10,1,0,4,12,8,5,2] [] [] t205162 = true := by
  decide +kernel
def t205161 : CertTree := (.conflictDup 3 5 7 9)
theorem t205161_ok : checkTreeNode 11 72 13 [3,6,10,1,12,4,0,8,5,2] [] [] t205161 = true := by
  decide +kernel
def t205160 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t205160_ok : checkTreeNode 11 72 13 [3,6,10,1,0,4,0,8,5,2] [12] [] t205160 = true := by
  decide +kernel
def t205159 : CertTree := (.branch false t218912 [(2,t218913),(7,t218914)])
theorem t205159_ok : checkTreeNode 11 72 13 [3,6,0,1,10,4,8,0,5,2] [] [] t205159 = true := by
  dsimp only [t205159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218912_ok,t218913_ok,t218914_ok]
  decide +kernel
def t205158 : CertTree := (.branch false t218909 [(4,t218910),(7,t218911)])
theorem t205158_ok : checkTreeNode 11 72 13 [3,6,10,1,0,4,8,0,5,2] [] [] t205158 = true := by
  dsimp only [t205158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218909_ok,t218910_ok,t218911_ok]
  decide +kernel
def t205157 : CertTree := (.conflictDup 3 6 7 9)
theorem t205157_ok : checkTreeNode 11 72 13 [3,7,0,1,12,4,5,11,6,2] [] [] t205157 = true := by
  decide +kernel
def t205156 : CertTree := (.conflictDup 1 3 7 10)
theorem t205156_ok : checkTreeNode 11 72 13 [3,7,12,1,0,4,5,11,6,2] [] [] t205156 = true := by
  decide +kernel
def t205155 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205155_ok : checkTreeNode 11 72 13 [3,7,0,1,0,4,5,11,6,2] [12] [] t205155 = true := by
  decide +kernel
def t205154 : CertTree := (.branch false t218906 [(2,t218907),(7,t218908)])
theorem t205154_ok : checkTreeNode 11 72 13 [3,7,0,1,11,4,5,0,6,2] [] [] t205154 = true := by
  dsimp only [t205154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218906_ok,t218907_ok,t218908_ok]
  decide +kernel
def t205153 : CertTree := (.branch false t218903 [(4,t218904),(7,t218905)])
theorem t205153_ok : checkTreeNode 11 72 13 [3,7,11,1,0,4,5,0,6,2] [] [] t205153 = true := by
  dsimp only [t205153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218903_ok,t218904_ok,t218905_ok]
  decide +kernel
def t205152 : CertTree := (.branch false t218900 [(4,t218901),(7,t218902)])
theorem t205152_ok : checkTreeNode 11 72 13 [3,8,6,1,0,4,5,0,10,2] [] [] t205152 = true := by
  dsimp only [t205152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218900_ok,t218901_ok,t218902_ok]
  decide +kernel
def t205151 : CertTree := (.branch false t218897 [(4,t218898),(7,t218899)])
theorem t205151_ok : checkTreeNode 11 72 13 [3,9,5,1,0,4,7,0,8,2] [] [] t205151 = true := by
  dsimp only [t205151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218897_ok,t218898_ok,t218899_ok]
  decide +kernel
def t205150 : CertTree := (.conflictDup 3 6 6 8)
theorem t205150_ok : checkTreeNode 11 72 13 [3,5,0,1,12,4,6,11,7,2] [] [] t205150 = true := by
  decide +kernel
def t205149 : CertTree := (.conflictDup 0 3 7 10)
theorem t205149_ok : checkTreeNode 11 72 13 [3,5,12,1,0,4,6,11,7,2] [] [] t205149 = true := by
  decide +kernel
def t205148 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t205148_ok : checkTreeNode 11 72 13 [3,5,0,1,0,4,6,11,7,2] [12] [] t205148 = true := by
  decide +kernel
def t205147 : CertTree := (.branch false t218894 [(2,t218895),(7,t218896)])
theorem t205147_ok : checkTreeNode 11 72 13 [3,5,0,1,11,4,6,0,7,2] [] [] t205147 = true := by
  dsimp only [t205147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218894_ok,t218895_ok,t218896_ok]
  decide +kernel
def t205146 : CertTree := (.branch false t218891 [(4,t218892),(7,t218893)])
theorem t205146_ok : checkTreeNode 11 72 13 [3,5,11,1,0,4,6,0,7,2] [] [] t205146 = true := by
  dsimp only [t205146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218891_ok,t218892_ok,t218893_ok]
  decide +kernel
def t180101 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082)] [])
theorem t180101_ok : checkTreeNode 11 72 12 [3,0,8,1,0,4,6,11,5,2] [] [] t180101 = true := by
  decide +kernel
def t180100 : CertTree := (.dual 13 [(1,p 0x2a520e2106162082),(1,p 0x152907122082)] [])
theorem t180100_ok : checkTreeNode 11 72 12 [3,0,8,1,11,4,6,0,5,2] [] [] t180100 = true := by
  decide +kernel
def t180099 : CertTree := (.branch false t205163 [(4,t205164),(7,t205165)])
theorem t180099_ok : checkTreeNode 11 72 12 [3,11,8,1,0,4,6,0,5,2] [] [] t180099 = true := by
  dsimp only [t180099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205163_ok,t205164_ok,t205165_ok]
  decide +kernel
def t180098 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t180098_ok : checkTreeNode 11 72 12 [3,0,8,1,0,4,6,0,5,2] [11] [] t180098 = true := by
  decide +kernel
def t180097 : CertTree := (.conflictDup 4 6 7 10)
theorem t180097_ok : checkTreeNode 11 72 12 [3,6,0,1,11,4,10,8,5,2] [] [] t180097 = true := by
  decide +kernel
def t180096 : CertTree := (.conflictDup 1 4 6 8)
theorem t180096_ok : checkTreeNode 11 72 12 [3,6,11,1,0,4,10,8,5,2] [] [] t180096 = true := by
  decide +kernel
def t180095 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t180095_ok : checkTreeNode 11 72 12 [3,6,0,1,0,4,10,8,5,2] [11] [] t180095 = true := by
  decide +kernel
def t180094 : CertTree := (.branch false t205160 [(4,t205161),(6,t205162)])
theorem t180094_ok : checkTreeNode 11 72 12 [3,6,10,1,0,4,0,8,5,2] [] [] t180094 = true := by
  dsimp only [t180094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205160_ok,t205161_ok,t205162_ok]
  decide +kernel
def t180093 : CertTree := (.conflictDup 4 6 7 9)
theorem t180093_ok : checkTreeNode 11 72 12 [3,6,0,1,11,4,8,10,5,2] [] [] t180093 = true := by
  decide +kernel
def t180092 : CertTree := (.conflictDup 1 3 7 10)
theorem t180092_ok : checkTreeNode 11 72 12 [3,6,11,1,0,4,8,10,5,2] [] [] t180092 = true := by
  decide +kernel
def t180091 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t180091_ok : checkTreeNode 11 72 12 [3,6,0,1,0,4,8,10,5,2] [11] [] t180091 = true := by
  decide +kernel
def t180090 : CertTree := (.advance 5 7 t205159)
theorem t180090_ok : checkTreeNode 11 72 12 [3,6,0,1,10,4,8,0,5,2] [] [] t180090 = true := by
  dsimp only [t180090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205159_ok]
  decide +kernel
def t180089 : CertTree := (.advance 5 7 t205158)
theorem t180089_ok : checkTreeNode 11 72 12 [3,6,10,1,0,4,8,0,5,2] [] [] t180089 = true := by
  dsimp only [t180089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205158_ok]
  decide +kernel
def t180088 : CertTree := (.branch false t205155 [(2,t205156),(4,t205157)])
theorem t180088_ok : checkTreeNode 11 72 12 [3,7,0,1,0,4,5,11,6,2] [] [] t180088 = true := by
  dsimp only [t180088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205155_ok,t205156_ok,t205157_ok]
  decide +kernel
def t180087 : CertTree := (.advance 3 5 t205154)
theorem t180087_ok : checkTreeNode 11 72 12 [3,7,0,1,11,4,5,0,6,2] [] [] t180087 = true := by
  dsimp only [t180087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205154_ok]
  decide +kernel
def t180086 : CertTree := (.advance 2 4 t205153)
theorem t180086_ok : checkTreeNode 11 72 12 [3,7,11,1,0,4,5,0,6,2] [] [] t180086 = true := by
  dsimp only [t180086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205153_ok]
  decide +kernel
def t180085 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t180085_ok : checkTreeNode 11 72 12 [3,7,0,1,0,4,5,0,6,2] [11] [] t180085 = true := by
  decide +kernel
def t180084 : CertTree := (.advance 8 10 t205152)
theorem t180084_ok : checkTreeNode 11 72 12 [3,8,6,1,0,4,5,0,10,2] [] [] t180084 = true := by
  dsimp only [t180084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205152_ok]
  decide +kernel
def t180083 : CertTree := (.conflictDup 2 5 7 10)
theorem t180083_ok : checkTreeNode 11 72 12 [3,0,5,1,11,4,10,8,7,2] [] [] t180083 = true := by
  decide +kernel
def t180082 : CertTree := (.conflictDup 1 4 7 10)
theorem t180082_ok : checkTreeNode 11 72 12 [3,11,5,1,0,4,10,8,7,2] [] [] t180082 = true := by
  decide +kernel
def t180081 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t180081_ok : checkTreeNode 11 72 12 [3,0,5,1,0,4,10,8,7,2] [11] [] t180081 = true := by
  decide +kernel
def t180080 : CertTree := (.conflictDup 2 5 7 9)
theorem t180080_ok : checkTreeNode 11 72 12 [3,0,5,1,11,4,8,10,7,2] [] [] t180080 = true := by
  decide +kernel
def t180079 : CertTree := (.conflictDup 0 3 7 10)
theorem t180079_ok : checkTreeNode 11 72 12 [3,11,5,1,0,4,8,10,7,2] [] [] t180079 = true := by
  decide +kernel
def t180078 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t180078_ok : checkTreeNode 11 72 12 [3,0,5,1,0,4,8,10,7,2] [11] [] t180078 = true := by
  decide +kernel
def t180077 : CertTree := (.conflictDup 0 3 7 9)
theorem t180077_ok : checkTreeNode 11 72 12 [3,10,5,1,0,4,8,11,7,2] [] [] t180077 = true := by
  decide +kernel
def t180076 : CertTree := (.conflictDup 3 5 5 7)
theorem t180076_ok : checkTreeNode 11 72 12 [3,10,5,1,11,4,8,0,7,2] [] [] t180076 = true := by
  decide +kernel
def t180075 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180075_ok : checkTreeNode 11 72 12 [3,10,5,1,0,4,8,0,7,2] [11] [] t180075 = true := by
  decide +kernel
def t180074 : CertTree := (.advance 0 2 t205151)
theorem t180074_ok : checkTreeNode 11 72 12 [3,9,5,1,0,4,7,0,8,2] [] [] t180074 = true := by
  dsimp only [t180074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205151_ok]
  decide +kernel
def t180073 : CertTree := (.conflictDup 4 6 7 10)
theorem t180073_ok : checkTreeNode 11 72 12 [3,5,0,1,11,4,10,6,7,2] [] [] t180073 = true := by
  decide +kernel
def t180072 : CertTree := (.conflictDup 1 3 6 8)
theorem t180072_ok : checkTreeNode 11 72 12 [3,5,11,1,0,4,10,6,7,2] [] [] t180072 = true := by
  decide +kernel
def t180071 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180071_ok : checkTreeNode 11 72 12 [3,5,0,1,0,4,10,6,7,2] [11] [] t180071 = true := by
  decide +kernel
def t180070 : CertTree := (.branch false t205148 [(2,t205149),(4,t205150)])
theorem t180070_ok : checkTreeNode 11 72 12 [3,5,0,1,0,4,6,11,7,2] [] [] t180070 = true := by
  dsimp only [t180070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205148_ok,t205149_ok,t205150_ok]
  decide +kernel
def t180069 : CertTree := (.advance 3 5 t205147)
theorem t180069_ok : checkTreeNode 11 72 12 [3,5,0,1,11,4,6,0,7,2] [] [] t180069 = true := by
  dsimp only [t180069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205147_ok]
  decide +kernel
def t180068 : CertTree := (.advance 2 4 t205146)
theorem t180068_ok : checkTreeNode 11 72 12 [3,5,11,1,0,4,6,0,7,2] [] [] t180068 = true := by
  dsimp only [t180068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205146_ok]
  decide +kernel
def t180067 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t180067_ok : checkTreeNode 11 72 12 [3,5,0,1,0,4,6,0,7,2] [11] [] t180067 = true := by
  decide +kernel
def t146409 : CertTree := (.dual 10002 [(833,p 0x1e394814a3122082),(834,p 0x1a314814a3122082)] [])
theorem t146409_ok : checkTreeNode 11 72 11 [3,0,8,1,0,4,10,6,5,2] [] [] t146409 = true := by
  decide +kernel
def t146408 : CertTree := (.conflictDup 3 5 7 9)
theorem t146408_ok : checkTreeNode 11 72 11 [3,0,8,1,10,4,0,6,5,2] [] [] t146408 = true := by
  decide +kernel
def t146407 : CertTree := (.conflictDup 0 2 7 10)
theorem t146407_ok : checkTreeNode 11 72 11 [3,10,8,1,0,4,0,6,5,2] [] [] t146407 = true := by
  decide +kernel
def t146406 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t146406_ok : checkTreeNode 11 72 11 [3,0,8,1,0,4,0,6,5,2] [10] [] t146406 = true := by
  decide +kernel
def t146405 : CertTree := (.branch false t180098 [(1,t180099),(4,t180100),(7,t180101)])
theorem t146405_ok : checkTreeNode 11 72 11 [3,0,8,1,0,4,6,0,5,2] [] [] t146405 = true := by
  dsimp only [t146405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180098_ok,t180099_ok,t180100_ok,t180101_ok]
  decide +kernel
def t146404 : CertTree := (.branch false t180095 [(2,t180096),(4,t180097)])
theorem t146404_ok : checkTreeNode 11 72 11 [3,6,0,1,0,4,10,8,5,2] [] [] t146404 = true := by
  dsimp only [t146404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180095_ok,t180096_ok,t180097_ok]
  decide +kernel
def t146403 : CertTree := (.conflictDup 3 6 7 10)
theorem t146403_ok : checkTreeNode 11 72 11 [3,6,0,1,10,4,0,8,5,2] [] [] t146403 = true := by
  decide +kernel
def t146402 : CertTree := (.advance 2 4 t180094)
theorem t146402_ok : checkTreeNode 11 72 11 [3,6,10,1,0,4,0,8,5,2] [] [] t146402 = true := by
  dsimp only [t146402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180094_ok]
  decide +kernel
def t146401 : CertTree := (.dual 11 [(1,p 0x1520e61e39482c418820c2),(1,p 0x88e730d18a41220c4)] [])
theorem t146401_ok : checkTreeNode 11 72 11 [3,6,0,1,0,4,0,8,5,2] [10] [] t146401 = true := by
  decide +kernel
def t146400 : CertTree := (.branch false t180091 [(2,t180092),(4,t180093)])
theorem t146400_ok : checkTreeNode 11 72 11 [3,6,0,1,0,4,8,10,5,2] [] [] t146400 = true := by
  dsimp only [t146400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180091_ok,t180092_ok,t180093_ok]
  decide +kernel
def t146399 : CertTree := (.advance 3 5 t180090)
theorem t146399_ok : checkTreeNode 11 72 11 [3,6,0,1,10,4,8,0,5,2] [] [] t146399 = true := by
  dsimp only [t146399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180090_ok]
  decide +kernel
def t146398 : CertTree := (.advance 2 4 t180089)
theorem t146398_ok : checkTreeNode 11 72 11 [3,6,10,1,0,4,8,0,5,2] [] [] t146398 = true := by
  dsimp only [t146398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180089_ok]
  decide +kernel
def t146397 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t146397_ok : checkTreeNode 11 72 11 [3,6,0,1,0,4,8,0,5,2] [10] [] t146397 = true := by
  decide +kernel
def t146396 : CertTree := (.conflictDup 3 6 8 10)
theorem t146396_ok : checkTreeNode 11 72 11 [3,6,0,1,7,4,0,5,10,2] [] [] t146396 = true := by
  decide +kernel
def t146395 : CertTree := (.dual 10 [(1,p 0x54a4a0524e34518828c2),(2,p 0x5252)] [])
theorem t146395_ok : checkTreeNode 11 72 11 [3,6,0,1,7,4,10,5,0,2] [] [] t146395 = true := by
  decide +kernel
def t146394 : CertTree := (.conflictDup 2 4 4 6)
theorem t146394_ok : checkTreeNode 11 72 11 [3,6,10,1,7,4,0,5,0,2] [] [] t146394 = true := by
  decide +kernel
def t146393 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t146393_ok : checkTreeNode 11 72 11 [3,6,0,1,7,4,0,5,0,2] [10] [] t146393 = true := by
  decide +kernel
def t146392 : CertTree := (.branch false t180085 [(2,t180086),(4,t180087),(7,t180088)])
theorem t146392_ok : checkTreeNode 11 72 11 [3,7,0,1,0,4,5,0,6,2] [] [] t146392 = true := by
  dsimp only [t146392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180085_ok,t180086_ok,t180087_ok,t180088_ok]
  decide +kernel
def t146391 : CertTree := (.advance 0 2 t180084)
theorem t146391_ok : checkTreeNode 11 72 11 [3,8,6,1,0,4,5,0,10,2] [] [] t146391 = true := by
  dsimp only [t146391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180084_ok]
  decide +kernel
def t146390 : CertTree := (.conflictDup 1 4 6 8)
theorem t146390_ok : checkTreeNode 11 72 11 [3,8,6,1,0,4,5,10,0,2] [] [] t146390 = true := by
  decide +kernel
def t146389 : CertTree := (.conflictDup 1 3 4 6)
theorem t146389_ok : checkTreeNode 11 72 11 [3,8,6,1,10,4,5,0,0,2] [] [] t146389 = true := by
  decide +kernel
def t146388 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t146388_ok : checkTreeNode 11 72 11 [3,8,6,1,0,4,5,0,0,2] [10] [] t146388 = true := by
  decide +kernel
def t146387 : CertTree := (.branch false t180081 [(1,t180082),(4,t180083)])
theorem t146387_ok : checkTreeNode 11 72 11 [3,0,5,1,0,4,10,8,7,2] [] [] t146387 = true := by
  dsimp only [t146387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180081_ok,t180082_ok,t180083_ok]
  decide +kernel
def t146386 : CertTree := (.conflictDup 3 6 7 9)
theorem t146386_ok : checkTreeNode 11 72 11 [3,0,5,1,10,4,0,8,7,2] [] [] t146386 = true := by
  decide +kernel
def t146385 : CertTree := (.conflictDup 1 3 7 9)
theorem t146385_ok : checkTreeNode 11 72 11 [3,10,5,1,0,4,0,8,7,2] [] [] t146385 = true := by
  decide +kernel
def t146384 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t146384_ok : checkTreeNode 11 72 11 [3,0,5,1,0,4,0,8,7,2] [10] [] t146384 = true := by
  decide +kernel
def t146383 : CertTree := (.branch false t180078 [(1,t180079),(4,t180080)])
theorem t146383_ok : checkTreeNode 11 72 11 [3,0,5,1,0,4,8,10,7,2] [] [] t146383 = true := by
  dsimp only [t146383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180078_ok,t180079_ok,t180080_ok]
  decide +kernel
def t146382 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t146382_ok : checkTreeNode 11 72 11 [3,0,5,1,10,4,8,0,7,2] [] [] t146382 = true := by
  decide +kernel
def t146381 : CertTree := (.branch false t180075 [(4,t180076),(7,t180077)])
theorem t146381_ok : checkTreeNode 11 72 11 [3,10,5,1,0,4,8,0,7,2] [] [] t146381 = true := by
  dsimp only [t146381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180075_ok,t180076_ok,t180077_ok]
  decide +kernel
def t146380 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146380_ok : checkTreeNode 11 72 11 [3,0,5,1,0,4,8,0,7,2] [10] [] t146380 = true := by
  decide +kernel
def t146379 : CertTree := (.advance 5 7 t180074)
theorem t146379_ok : checkTreeNode 11 72 11 [3,9,5,1,0,4,7,0,8,2] [] [] t146379 = true := by
  dsimp only [t146379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180074_ok]
  decide +kernel
def t146378 : CertTree := (.branch false t180071 [(2,t180072),(4,t180073)])
theorem t146378_ok : checkTreeNode 11 72 11 [3,5,0,1,0,4,10,6,7,2] [] [] t146378 = true := by
  dsimp only [t146378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180071_ok,t180072_ok,t180073_ok]
  decide +kernel
def t146377 : CertTree := (.conflictDup 3 6 7 10)
theorem t146377_ok : checkTreeNode 11 72 11 [3,5,0,1,10,4,0,6,7,2] [] [] t146377 = true := by
  decide +kernel
def t146376 : CertTree := (.conflictDup 1 3 7 10)
theorem t146376_ok : checkTreeNode 11 72 11 [3,5,10,1,0,4,0,6,7,2] [] [] t146376 = true := by
  decide +kernel
def t146375 : CertTree := (.dual 11 [(1,p 0x1520e61e39482c418820c2),(1,p 0x88e730d18a41220c4)] [])
theorem t146375_ok : checkTreeNode 11 72 11 [3,5,0,1,0,4,0,6,7,2] [10] [] t146375 = true := by
  decide +kernel
def t146374 : CertTree := (.branch false t180067 [(2,t180068),(4,t180069),(7,t180070)])
theorem t146374_ok : checkTreeNode 11 72 11 [3,5,0,1,0,4,6,0,7,2] [] [] t146374 = true := by
  dsimp only [t146374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180067_ok,t180068_ok,t180069_ok,t180070_ok]
  decide +kernel
def t107247 : CertTree := (.branch false t146406 [(1,t146407),(4,t146408),(6,t146409)])
theorem t107247_ok : checkTreeNode 11 72 10 [3,0,8,1,0,4,0,6,5,2] [] [] t107247 = true := by
  dsimp only [t107247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146406_ok,t146407_ok,t146408_ok,t146409_ok]
  decide +kernel
def t107246 : CertTree := (.advance 5 7 t146405)
theorem t107246_ok : checkTreeNode 11 72 10 [3,0,8,1,0,4,6,0,5,2] [] [] t107246 = true := by
  dsimp only [t107246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146405_ok]
  decide +kernel
def t107245 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t107245_ok : checkTreeNode 11 72 10 [3,8,0,1,0,4,6,9,5,2] [] [] t107245 = true := by
  decide +kernel
def t107244 : CertTree := (.conflictDup 3 5 5 7)
theorem t107244_ok : checkTreeNode 11 72 10 [3,8,0,1,9,4,6,0,5,2] [] [] t107244 = true := by
  decide +kernel
def t107243 : CertTree := (.conflictDup 2 4 5 7)
theorem t107243_ok : checkTreeNode 11 72 10 [3,8,9,1,0,4,6,0,5,2] [] [] t107243 = true := by
  decide +kernel
def t107242 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t107242_ok : checkTreeNode 11 72 10 [3,8,0,1,0,4,6,0,5,2] [9] [] t107242 = true := by
  decide +kernel
def t107241 : CertTree := (.branch false t146401 [(2,t146402),(4,t146403),(6,t146404)])
theorem t107241_ok : checkTreeNode 11 72 10 [3,6,0,1,0,4,0,8,5,2] [] [] t107241 = true := by
  dsimp only [t107241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146401_ok,t146402_ok,t146403_ok,t146404_ok]
  decide +kernel
def t107240 : CertTree := (.branch false t146397 [(2,t146398),(4,t146399),(7,t146400)])
theorem t107240_ok : checkTreeNode 11 72 10 [3,6,0,1,0,4,8,0,5,2] [] [] t107240 = true := by
  dsimp only [t107240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146397_ok,t146398_ok,t146399_ok,t146400_ok]
  decide +kernel
def t107239 : CertTree := (.conflictDup 5 7 7 10)
theorem t107239_ok : checkTreeNode 11 72 10 [3,7,0,1,0,4,9,5,6,2] [] [] t107239 = true := by
  decide +kernel
def t107238 : CertTree := (.conflictDup 4 6 7 10)
theorem t107238_ok : checkTreeNode 11 72 10 [3,7,0,1,9,4,0,5,6,2] [] [] t107238 = true := by
  decide +kernel
def t107237 : CertTree := (.conflictDup 0 2 2 4)
theorem t107237_ok : checkTreeNode 11 72 10 [3,7,9,1,0,4,0,5,6,2] [] [] t107237 = true := by
  decide +kernel
def t107236 : CertTree := (.dual 9998 [(1034,p 0x1520e61e39482c418820c2),(345,p 0x111ce61a314824418820c2),(345,p 0x1e39cc34629020c6)] [])
theorem t107236_ok : checkTreeNode 11 72 10 [3,7,0,1,0,4,0,5,6,2] [9] [] t107236 = true := by
  decide +kernel
def t107235 : CertTree := (.conflictDup 5 7 7 9)
theorem t107235_ok : checkTreeNode 11 72 10 [3,0,6,1,0,4,9,5,8,2] [] [] t107235 = true := by
  decide +kernel
def t107234 : CertTree := (.conflictDup 3 5 8 10)
theorem t107234_ok : checkTreeNode 11 72 10 [3,0,6,1,9,4,0,5,8,2] [] [] t107234 = true := by
  decide +kernel
def t107233 : CertTree := (.conflictDup 1 3 7 10)
theorem t107233_ok : checkTreeNode 11 72 10 [3,9,6,1,0,4,0,5,8,2] [] [] t107233 = true := by
  decide +kernel
def t107232 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t107232_ok : checkTreeNode 11 72 10 [3,0,6,1,0,4,0,5,8,2] [9] [] t107232 = true := by
  decide +kernel
def t107231 : CertTree := (.branch false t146393 [(2,t146394),(6,t146395),(8,t146396)])
theorem t107231_ok : checkTreeNode 11 72 10 [3,6,0,1,7,4,0,5,0,2] [] [] t107231 = true := by
  dsimp only [t107231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146393_ok,t146394_ok,t146395_ok,t146396_ok]
  decide +kernel
def t107230 : CertTree := (.advance 0 2 t146392)
theorem t107230_ok : checkTreeNode 11 72 10 [3,7,0,1,0,4,5,0,6,2] [] [] t107230 = true := by
  dsimp only [t107230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146392_ok]
  decide +kernel
def t107229 : CertTree := (.branch false t146388 [(4,t146389),(7,t146390),(8,t146391)])
theorem t107229_ok : checkTreeNode 11 72 10 [3,8,6,1,0,4,5,0,0,2] [] [] t107229 = true := by
  dsimp only [t107229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146388_ok,t146389_ok,t146390_ok,t146391_ok]
  decide +kernel
def t107228 : CertTree := (.branch false t146384 [(1,t146385),(4,t146386),(6,t146387)])
theorem t107228_ok : checkTreeNode 11 72 10 [3,0,5,1,0,4,0,8,7,2] [] [] t107228 = true := by
  dsimp only [t107228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146384_ok,t146385_ok,t146386_ok,t146387_ok]
  decide +kernel
def t107227 : CertTree := (.branch false t146380 [(1,t146381),(4,t146382),(7,t146383)])
theorem t107227_ok : checkTreeNode 11 72 10 [3,0,5,1,0,4,8,0,7,2] [] [] t107227 = true := by
  dsimp only [t107227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146380_ok,t146381_ok,t146382_ok,t146383_ok]
  decide +kernel
def t107226 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t107226_ok : checkTreeNode 11 72 10 [3,0,5,1,0,4,9,7,8,2] [] [] t107226 = true := by
  decide +kernel
def t107225 : CertTree := (.conflictDup 3 5 8 10)
theorem t107225_ok : checkTreeNode 11 72 10 [3,0,5,1,9,4,0,7,8,2] [] [] t107225 = true := by
  decide +kernel
def t107224 : CertTree := (.conflictDup 0 3 7 10)
theorem t107224_ok : checkTreeNode 11 72 10 [3,9,5,1,0,4,0,7,8,2] [] [] t107224 = true := by
  decide +kernel
def t107223 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t107223_ok : checkTreeNode 11 72 10 [3,0,5,1,0,4,0,7,8,2] [9] [] t107223 = true := by
  decide +kernel
def t107222 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t107222_ok : checkTreeNode 11 72 10 [3,0,5,1,0,4,7,9,8,2] [] [] t107222 = true := by
  decide +kernel
def t107221 : CertTree := (.conflictDup 3 5 8 10)
theorem t107221_ok : checkTreeNode 11 72 10 [3,0,5,1,9,4,7,0,8,2] [] [] t107221 = true := by
  decide +kernel
def t107220 : CertTree := (.advance 8 10 t146379)
theorem t107220_ok : checkTreeNode 11 72 10 [3,9,5,1,0,4,7,0,8,2] [] [] t107220 = true := by
  dsimp only [t107220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146379_ok]
  decide +kernel
def t107219 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t107219_ok : checkTreeNode 11 72 10 [3,0,5,1,0,4,7,0,8,2] [9] [] t107219 = true := by
  decide +kernel
def t107218 : CertTree := (.conflictDup 5 7 8 10)
theorem t107218_ok : checkTreeNode 11 72 10 [3,0,5,1,0,4,7,8,9,2] [] [] t107218 = true := by
  decide +kernel
def t107217 : CertTree := (.conflictDup 2 5 6 8)
theorem t107217_ok : checkTreeNode 11 72 10 [3,0,5,1,9,4,7,8,0,2] [] [] t107217 = true := by
  decide +kernel
def t107216 : CertTree := (.conflictDup 1 4 6 8)
theorem t107216_ok : checkTreeNode 11 72 10 [3,9,5,1,0,4,7,8,0,2] [] [] t107216 = true := by
  decide +kernel
def t107215 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t107215_ok : checkTreeNode 11 72 10 [3,0,5,1,0,4,7,8,0,2] [9] [] t107215 = true := by
  decide +kernel
def t107214 : CertTree := (.branch false t146375 [(2,t146376),(4,t146377),(6,t146378)])
theorem t107214_ok : checkTreeNode 11 72 10 [3,5,0,1,0,4,0,6,7,2] [] [] t107214 = true := by
  dsimp only [t107214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146375_ok,t146376_ok,t146377_ok,t146378_ok]
  decide +kernel
def t107213 : CertTree := (.conflictDup 5 7 8 10)
theorem t107213_ok : checkTreeNode 11 72 10 [3,5,0,1,0,4,7,6,9,2] [] [] t107213 = true := by
  decide +kernel
def t107212 : CertTree := (.conflictDup 4 6 6 8)
theorem t107212_ok : checkTreeNode 11 72 10 [3,5,0,1,9,4,7,6,0,2] [] [] t107212 = true := by
  decide +kernel
def t107211 : CertTree := (.conflictDup 0 3 5 8)
theorem t107211_ok : checkTreeNode 11 72 10 [3,5,9,1,0,4,7,6,0,2] [] [] t107211 = true := by
  decide +kernel
def t107210 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t107210_ok : checkTreeNode 11 72 10 [3,5,0,1,0,4,7,6,0,2] [9] [] t107210 = true := by
  decide +kernel
def t107209 : CertTree := (.advance 5 7 t146374)
theorem t107209_ok : checkTreeNode 11 72 10 [3,5,0,1,0,4,6,0,7,2] [] [] t107209 = true := by
  dsimp only [t107209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146374_ok]
  decide +kernel
def t107208 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t107208_ok : checkTreeNode 11 72 10 [3,5,0,1,0,4,6,7,9,2] [] [] t107208 = true := by
  decide +kernel
def t107207 : CertTree := (.conflictDup 4 6 6 8)
theorem t107207_ok : checkTreeNode 11 72 10 [3,5,0,1,9,4,6,7,0,2] [] [] t107207 = true := by
  decide +kernel
def t107206 : CertTree := (.conflictDup 0 3 5 8)
theorem t107206_ok : checkTreeNode 11 72 10 [3,5,9,1,0,4,6,7,0,2] [] [] t107206 = true := by
  decide +kernel
def t107205 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t107205_ok : checkTreeNode 11 72 10 [3,5,0,1,0,4,6,7,0,2] [9] [] t107205 = true := by
  decide +kernel
def t67848 : CertTree := (.dual 10002 [(556,p 0x3c72905922082),(555,p 0x3c62905922082),(556,p 0x3c62904921082)] [])
theorem t67848_ok : checkTreeNode 11 72 9 [3,0,0,1,0,4,8,6,5,2] [] [] t67848 = true := by
  decide +kernel
def t67847 : CertTree := (.conflictDup 3 6 7 10)
theorem t67847_ok : checkTreeNode 11 72 9 [3,0,0,1,8,4,0,6,5,2] [] [] t67847 = true := by
  decide +kernel
def t67846 : CertTree := (.advance 2 4 t107247)
theorem t67846_ok : checkTreeNode 11 72 9 [3,0,8,1,0,4,0,6,5,2] [] [] t67846 = true := by
  dsimp only [t67846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107247_ok]
  decide +kernel
def t67845 : CertTree := (.conflictDup 0 2 7 9)
theorem t67845_ok : checkTreeNode 11 72 9 [3,8,0,1,0,4,0,6,5,2] [] [] t67845 = true := by
  decide +kernel
def t67844 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t67844_ok : checkTreeNode 11 72 9 [3,0,0,1,0,4,0,6,5,2] [8] [] t67844 = true := by
  decide +kernel
def t67843 : CertTree := (.dual 10002 [(556,p 0x3c72905922082),(555,p 0x3c62905922082),(556,p 0x3c62904921082)] [])
theorem t67843_ok : checkTreeNode 11 72 9 [3,0,0,1,0,4,6,8,5,2] [] [] t67843 = true := by
  decide +kernel
def t67842 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(2308,p 0x1084)] [])
theorem t67842_ok : checkTreeNode 11 72 9 [3,0,0,1,8,4,6,0,5,2] [] [] t67842 = true := by
  decide +kernel
def t67841 : CertTree := (.advance 2 4 t107246)
theorem t67841_ok : checkTreeNode 11 72 9 [3,0,8,1,0,4,6,0,5,2] [] [] t67841 = true := by
  dsimp only [t67841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107246_ok]
  decide +kernel
def t67840 : CertTree := (.branch false t107242 [(2,t107243),(4,t107244),(7,t107245)])
theorem t67840_ok : checkTreeNode 11 72 9 [3,8,0,1,0,4,6,0,5,2] [] [] t67840 = true := by
  dsimp only [t67840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107242_ok,t107243_ok,t107244_ok,t107245_ok]
  decide +kernel
def t67839 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t67839_ok : checkTreeNode 11 72 9 [3,0,0,1,0,4,6,0,5,2] [8] [] t67839 = true := by
  decide +kernel
def t67838 : CertTree := (.advance 0 2 t107241)
theorem t67838_ok : checkTreeNode 11 72 9 [3,6,0,1,0,4,0,8,5,2] [] [] t67838 = true := by
  dsimp only [t67838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107241_ok]
  decide +kernel
def t67837 : CertTree := (.advance 0 2 t107240)
theorem t67837_ok : checkTreeNode 11 72 9 [3,6,0,1,0,4,8,0,5,2] [] [] t67837 = true := by
  dsimp only [t67837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107240_ok]
  decide +kernel
def t67836 : CertTree := (.conflictDup 0 2 3 5)
theorem t67836_ok : checkTreeNode 11 72 9 [3,6,0,1,8,4,0,0,5,2] [] [] t67836 = true := by
  decide +kernel
def t67835 : CertTree := (.conflictDup 0 2 2 4)
theorem t67835_ok : checkTreeNode 11 72 9 [3,6,8,1,0,4,0,0,5,2] [] [] t67835 = true := by
  decide +kernel
def t67834 : CertTree := (.dual 10002 [(373,p 0x55528e622394834518828c2),(821,p 0x55520e61e31482c418820c2),(75,p 0x54f1ce61a31482c418820c2),(298,p 0x2108162948)] [])
theorem t67834_ok : checkTreeNode 11 72 9 [3,6,0,1,0,4,0,0,5,2] [8] [] t67834 = true := by
  decide +kernel
def t67833 : CertTree := (.branch false t107236 [(2,t107237),(4,t107238),(6,t107239)])
theorem t67833_ok : checkTreeNode 11 72 9 [3,7,0,1,0,4,0,5,6,2] [] [] t67833 = true := by
  dsimp only [t67833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107236_ok,t107237_ok,t107238_ok,t107239_ok]
  decide +kernel
def t67832 : CertTree := (.conflictDup 4 6 8 10)
theorem t67832_ok : checkTreeNode 11 72 9 [3,0,0,1,6,4,0,5,8,2] [] [] t67832 = true := by
  decide +kernel
def t67831 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t67831_ok : checkTreeNode 11 72 9 [3,0,0,1,6,4,8,5,0,2] [] [] t67831 = true := by
  decide +kernel
def t67830 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t67830_ok : checkTreeNode 11 72 9 [3,0,8,1,6,4,0,5,0,2] [] [] t67830 = true := by
  decide +kernel
def t67829 : CertTree := (.conflictDup 0 2 3 6)
theorem t67829_ok : checkTreeNode 11 72 9 [3,8,0,1,6,4,0,5,0,2] [] [] t67829 = true := by
  decide +kernel
def t67828 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t67828_ok : checkTreeNode 11 72 9 [3,0,0,1,6,4,0,5,0,2] [8] [] t67828 = true := by
  decide +kernel
def t67827 : CertTree := (.branch false t107232 [(1,t107233),(4,t107234),(6,t107235)])
theorem t67827_ok : checkTreeNode 11 72 9 [3,0,6,1,0,4,0,5,8,2] [] [] t67827 = true := by
  dsimp only [t67827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107232_ok,t107233_ok,t107234_ok,t107235_ok]
  decide +kernel
def t67826 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e29261e394818a3122082),(1111,p 0x2a525025271a314814a3122082)] [])
theorem t67826_ok : checkTreeNode 11 72 9 [3,0,6,1,0,4,8,5,0,2] [] [] t67826 = true := by
  decide +kernel
def t67825 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t67825_ok : checkTreeNode 11 72 9 [3,0,6,1,8,4,0,5,0,2] [] [] t67825 = true := by
  decide +kernel
def t67824 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t67824_ok : checkTreeNode 11 72 9 [3,8,6,1,0,4,0,5,0,2] [] [] t67824 = true := by
  decide +kernel
def t67823 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t67823_ok : checkTreeNode 11 72 9 [3,0,6,1,0,4,0,5,0,2] [8] [] t67823 = true := by
  decide +kernel
def t67822 : CertTree := (.dual 20 [(1,p 0x2241482c518820c2),(1,p 0x1e394824418820c2),(1,p 0x1a314824418820c2)] [])
theorem t67822_ok : checkTreeNode 11 72 9 [3,6,0,1,0,4,7,5,8,2] [] [] t67822 = true := by
  decide +kernel
def t67821 : CertTree := (.conflictDup 4 6 6 8)
theorem t67821_ok : checkTreeNode 11 72 9 [3,6,0,1,8,4,7,5,0,2] [] [] t67821 = true := by
  decide +kernel
def t67820 : CertTree := (.conflictDup 0 2 2 4)
theorem t67820_ok : checkTreeNode 11 72 9 [3,6,8,1,0,4,7,5,0,2] [] [] t67820 = true := by
  decide +kernel
def t67819 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t67819_ok : checkTreeNode 11 72 9 [3,6,0,1,0,4,7,5,0,2] [8] [] t67819 = true := by
  decide +kernel
def t67818 : CertTree := (.advance 0 2 t107231)
theorem t67818_ok : checkTreeNode 11 72 9 [3,6,0,1,7,4,0,5,0,2] [] [] t67818 = true := by
  dsimp only [t67818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107231_ok]
  decide +kernel
def t67817 : CertTree := (.advance 5 7 t107230)
theorem t67817_ok : checkTreeNode 11 72 9 [3,7,0,1,0,4,5,0,6,2] [] [] t67817 = true := by
  dsimp only [t67817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107230_ok]
  decide +kernel
def t67816 : CertTree := (.dual 9 [(1,p 0x2a520e29061e39481ca3122082),(3,p 0x1084)] [])
theorem t67816_ok : checkTreeNode 11 72 9 [3,0,6,1,0,4,5,0,8,2] [] [] t67816 = true := by
  decide +kernel
def t67815 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e29261e394818a3122082),(1111,p 0x2a525025271a314814a3122082)] [])
theorem t67815_ok : checkTreeNode 11 72 9 [3,0,6,1,0,4,5,8,0,2] [] [] t67815 = true := by
  decide +kernel
def t67814 : CertTree := (.conflictDup 3 5 5 7)
theorem t67814_ok : checkTreeNode 11 72 9 [3,0,6,1,8,4,5,0,0,2] [] [] t67814 = true := by
  decide +kernel
def t67813 : CertTree := (.advance 5 7 t107229)
theorem t67813_ok : checkTreeNode 11 72 9 [3,8,6,1,0,4,5,0,0,2] [] [] t67813 = true := by
  dsimp only [t67813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107229_ok]
  decide +kernel
def t67812 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t67812_ok : checkTreeNode 11 72 9 [3,0,6,1,0,4,5,0,0,2] [8] [] t67812 = true := by
  decide +kernel
def t67811 : CertTree := (.advance 8 10 t107228)
theorem t67811_ok : checkTreeNode 11 72 9 [3,0,5,1,0,4,0,8,7,2] [] [] t67811 = true := by
  dsimp only [t67811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107228_ok]
  decide +kernel
def t67810 : CertTree := (.advance 8 10 t107227)
theorem t67810_ok : checkTreeNode 11 72 9 [3,0,5,1,0,4,8,0,7,2] [] [] t67810 = true := by
  dsimp only [t67810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107227_ok]
  decide +kernel
def t67809 : CertTree := (.conflictDup 3 5 8 10)
theorem t67809_ok : checkTreeNode 11 72 9 [3,0,5,1,8,4,0,0,7,2] [] [] t67809 = true := by
  decide +kernel
def t67808 : CertTree := (.dual 5 [(1,p 0xaa239cc3462902946),(1,p 0x89e39cc)] [])
theorem t67808_ok : checkTreeNode 11 72 9 [3,8,5,1,0,4,0,0,7,2] [] [] t67808 = true := by
  decide +kernel
def t67807 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67807_ok : checkTreeNode 11 72 9 [3,0,5,1,0,4,0,0,7,2] [8] [] t67807 = true := by
  decide +kernel
def t67806 : CertTree := (.branch false t107223 [(1,t107224),(4,t107225),(6,t107226)])
theorem t67806_ok : checkTreeNode 11 72 9 [3,0,5,1,0,4,0,7,8,2] [] [] t67806 = true := by
  dsimp only [t67806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107223_ok,t107224_ok,t107225_ok,t107226_ok]
  decide +kernel
def t67805 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e29261e394818a3122082),(1111,p 0x2a525025271a314814a3122082)] [])
theorem t67805_ok : checkTreeNode 11 72 9 [3,0,5,1,0,4,8,7,0,2] [] [] t67805 = true := by
  decide +kernel
def t67804 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t67804_ok : checkTreeNode 11 72 9 [3,0,5,1,8,4,0,7,0,2] [] [] t67804 = true := by
  decide +kernel
def t67803 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t67803_ok : checkTreeNode 11 72 9 [3,8,5,1,0,4,0,7,0,2] [] [] t67803 = true := by
  decide +kernel
def t67802 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t67802_ok : checkTreeNode 11 72 9 [3,0,5,1,0,4,0,7,0,2] [8] [] t67802 = true := by
  decide +kernel
def t67801 : CertTree := (.branch false t107219 [(1,t107220),(4,t107221),(7,t107222)])
theorem t67801_ok : checkTreeNode 11 72 9 [3,0,5,1,0,4,7,0,8,2] [] [] t67801 = true := by
  dsimp only [t67801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107219_ok,t107220_ok,t107221_ok,t107222_ok]
  decide +kernel
def t67800 : CertTree := (.branch false t107215 [(1,t107216),(4,t107217),(8,t107218)])
theorem t67800_ok : checkTreeNode 11 72 9 [3,0,5,1,0,4,7,8,0,2] [] [] t67800 = true := by
  dsimp only [t67800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107215_ok,t107216_ok,t107217_ok,t107218_ok]
  decide +kernel
def t67799 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t67799_ok : checkTreeNode 11 72 9 [3,0,5,1,8,4,7,0,0,2] [] [] t67799 = true := by
  decide +kernel
def t67798 : CertTree := (.conflictDup 0 2 5 7)
theorem t67798_ok : checkTreeNode 11 72 9 [3,8,5,1,0,4,7,0,0,2] [] [] t67798 = true := by
  decide +kernel
def t67797 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t67797_ok : checkTreeNode 11 72 9 [3,0,5,1,0,4,7,0,0,2] [8] [] t67797 = true := by
  decide +kernel
def t67796 : CertTree := (.advance 8 10 t107214)
theorem t67796_ok : checkTreeNode 11 72 9 [3,5,0,1,0,4,0,6,7,2] [] [] t67796 = true := by
  dsimp only [t67796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107214_ok]
  decide +kernel
def t67795 : CertTree := (.branch false t107210 [(2,t107211),(4,t107212),(8,t107213)])
theorem t67795_ok : checkTreeNode 11 72 9 [3,5,0,1,0,4,7,6,0,2] [] [] t67795 = true := by
  dsimp only [t67795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107210_ok,t107211_ok,t107212_ok,t107213_ok]
  decide +kernel
def t67794 : CertTree := (.advance 8 10 t107209)
theorem t67794_ok : checkTreeNode 11 72 9 [3,5,0,1,0,4,6,0,7,2] [] [] t67794 = true := by
  dsimp only [t67794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107209_ok]
  decide +kernel
def t67793 : CertTree := (.branch false t107205 [(2,t107206),(4,t107207),(8,t107208)])
theorem t67793_ok : checkTreeNode 11 72 9 [3,5,0,1,0,4,6,7,0,2] [] [] t67793 = true := by
  dsimp only [t67793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107205_ok,t107206_ok,t107207_ok,t107208_ok]
  decide +kernel
def t36300 : CertTree := (.branch false t67844 [(1,t67845),(2,t67846),(4,t67847),(6,t67848)])
theorem t36300_ok : checkTreeNode 11 72 8 [3,0,0,1,0,4,0,6,5,2] [] [] t36300 = true := by
  dsimp only [t36300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67844_ok,t67845_ok,t67846_ok,t67847_ok,t67848_ok]
  decide +kernel
def t36299 : CertTree := (.branch false t67839 [(1,t67840),(2,t67841),(4,t67842),(7,t67843)])
theorem t36299_ok : checkTreeNode 11 72 8 [3,0,0,1,0,4,6,0,5,2] [] [] t36299 = true := by
  dsimp only [t36299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67839_ok,t67840_ok,t67841_ok,t67842_ok,t67843_ok]
  decide +kernel
def t36298 : CertTree := (.branch false t67834 [(2,t67835),(4,t67836),(6,t67837),(7,t67838)])
theorem t36298_ok : checkTreeNode 11 72 8 [3,6,0,1,0,4,0,0,5,2] [] [] t36298 = true := by
  dsimp only [t36298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67834_ok,t67835_ok,t67836_ok,t67837_ok,t67838_ok]
  decide +kernel
def t36297 : CertTree := (.conflictDup 5 7 7 9)
theorem t36297_ok : checkTreeNode 11 72 8 [3,0,0,1,0,4,7,5,6,2] [] [] t36297 = true := by
  decide +kernel
def t36296 : CertTree := (.conflictDup 3 5 8 10)
theorem t36296_ok : checkTreeNode 11 72 8 [3,0,0,1,7,4,0,5,6,2] [] [] t36296 = true := by
  decide +kernel
def t36295 : CertTree := (.conflictDup 2 4 8 10)
theorem t36295_ok : checkTreeNode 11 72 8 [3,0,7,1,0,4,0,5,6,2] [] [] t36295 = true := by
  decide +kernel
def t36294 : CertTree := (.advance 8 10 t67833)
theorem t36294_ok : checkTreeNode 11 72 8 [3,7,0,1,0,4,0,5,6,2] [] [] t36294 = true := by
  dsimp only [t36294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67833_ok]
  decide +kernel
def t36293 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36293_ok : checkTreeNode 11 72 8 [3,0,0,1,0,4,0,5,6,2] [7] [] t36293 = true := by
  decide +kernel
def t36292 : CertTree := (.dual 9999 [(769,p 0x3c72905922082),(2308,p 0x2c529048a1082),(769,p 0x1084)] [])
theorem t36292_ok : checkTreeNode 11 72 8 [3,0,0,1,0,4,6,5,7,2] [] [] t36292 = true := by
  decide +kernel
def t36291 : CertTree := (.conflictDup 4 6 6 8)
theorem t36291_ok : checkTreeNode 11 72 8 [3,0,0,1,7,4,6,5,0,2] [] [] t36291 = true := by
  decide +kernel
def t36290 : CertTree := (.dual 10004 [(556,p 0x54a4a0524e292622414818a3122082),(1111,p 0x15292812938d18a4122082)] [])
theorem t36290_ok : checkTreeNode 11 72 8 [3,0,7,1,0,4,6,5,0,2] [] [] t36290 = true := by
  decide +kernel
def t36289 : CertTree := (.conflictDup 0 2 5 7)
theorem t36289_ok : checkTreeNode 11 72 8 [3,7,0,1,0,4,6,5,0,2] [] [] t36289 = true := by
  decide +kernel
def t36288 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t36288_ok : checkTreeNode 11 72 8 [3,0,0,1,0,4,6,5,0,2] [7] [] t36288 = true := by
  decide +kernel
def t36287 : CertTree := (.branch false t67828 [(1,t67829),(2,t67830),(6,t67831),(8,t67832)])
theorem t36287_ok : checkTreeNode 11 72 8 [3,0,0,1,6,4,0,5,0,2] [] [] t36287 = true := by
  dsimp only [t36287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67828_ok,t67829_ok,t67830_ok,t67831_ok,t67832_ok]
  decide +kernel
def t36286 : CertTree := (.branch false t67823 [(1,t67824),(4,t67825),(6,t67826),(8,t67827)])
theorem t36286_ok : checkTreeNode 11 72 8 [3,0,6,1,0,4,0,5,0,2] [] [] t36286 = true := by
  dsimp only [t36286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67823_ok,t67824_ok,t67825_ok,t67826_ok,t67827_ok]
  decide +kernel
def t36285 : CertTree := (.conflictDup 0 2 8 10)
theorem t36285_ok : checkTreeNode 11 72 8 [3,6,0,1,0,4,0,5,7,2] [] [] t36285 = true := by
  decide +kernel
def t36284 : CertTree := (.branch false t67819 [(2,t67820),(4,t67821),(8,t67822)])
theorem t36284_ok : checkTreeNode 11 72 8 [3,6,0,1,0,4,7,5,0,2] [] [] t36284 = true := by
  dsimp only [t36284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67819_ok,t67820_ok,t67821_ok,t67822_ok]
  decide +kernel
def t36283 : CertTree := (.advance 3 5 t67818)
theorem t36283_ok : checkTreeNode 11 72 8 [3,6,0,1,7,4,0,5,0,2] [] [] t36283 = true := by
  dsimp only [t36283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67818_ok]
  decide +kernel
def t36282 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t36282_ok : checkTreeNode 11 72 8 [3,6,7,1,0,4,0,5,0,2] [] [] t36282 = true := by
  decide +kernel
def t36281 : CertTree := (.dual 20 [(1,p 0xa94941528e622394834518828c2),(1,p 0xa94941520e61e31482c418820c2),(1,p 0xa94940f1ce61a29481c318818c2)] [])
theorem t36281_ok : checkTreeNode 11 72 8 [3,6,0,1,0,4,0,5,0,2] [7] [] t36281 = true := by
  decide +kernel
def t36280 : CertTree := (.dual 9999 [(769,p 0x3c72905922082),(2308,p 0x2c529048a1082),(769,p 0x1084)] [])
theorem t36280_ok : checkTreeNode 11 72 8 [3,0,0,1,0,4,5,7,6,2] [] [] t36280 = true := by
  decide +kernel
def t36279 : CertTree := (.conflictDup 3 5 8 10)
theorem t36279_ok : checkTreeNode 11 72 8 [3,0,0,1,7,4,5,0,6,2] [] [] t36279 = true := by
  decide +kernel
def t36278 : CertTree := (.conflictDup 2 4 8 10)
theorem t36278_ok : checkTreeNode 11 72 8 [3,0,7,1,0,4,5,0,6,2] [] [] t36278 = true := by
  decide +kernel
def t36277 : CertTree := (.advance 8 10 t67817)
theorem t36277_ok : checkTreeNode 11 72 8 [3,7,0,1,0,4,5,0,6,2] [] [] t36277 = true := by
  dsimp only [t36277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67817_ok]
  decide +kernel
def t36276 : CertTree := (.dual 9999 [(222,p 0x54a41c520c3c729079a3082),(889,p 0x54a41c520c3c72906922082)] [])
theorem t36276_ok : checkTreeNode 11 72 8 [3,0,0,1,0,4,5,0,6,2] [7] [] t36276 = true := by
  decide +kernel
def t36275 : CertTree := (.branch false t67812 [(1,t67813),(4,t67814),(7,t67815),(8,t67816)])
theorem t36275_ok : checkTreeNode 11 72 8 [3,0,6,1,0,4,5,0,0,2] [] [] t36275 = true := by
  dsimp only [t36275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67812_ok,t67813_ok,t67814_ok,t67815_ok,t67816_ok]
  decide +kernel
def t36274 : CertTree := (.branch false t67807 [(1,t67808),(4,t67809),(6,t67810),(7,t67811)])
theorem t36274_ok : checkTreeNode 11 72 8 [3,0,5,1,0,4,0,0,7,2] [] [] t36274 = true := by
  dsimp only [t36274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67807_ok,t67808_ok,t67809_ok,t67810_ok,t67811_ok]
  decide +kernel
def t36273 : CertTree := (.branch false t67802 [(1,t67803),(4,t67804),(6,t67805),(8,t67806)])
theorem t36273_ok : checkTreeNode 11 72 8 [3,0,5,1,0,4,0,7,0,2] [] [] t36273 = true := by
  dsimp only [t36273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67802_ok,t67803_ok,t67804_ok,t67805_ok,t67806_ok]
  decide +kernel
def t36272 : CertTree := (.branch false t67797 [(1,t67798),(4,t67799),(7,t67800),(8,t67801)])
theorem t36272_ok : checkTreeNode 11 72 8 [3,0,5,1,0,4,7,0,0,2] [] [] t36272 = true := by
  dsimp only [t36272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67797_ok,t67798_ok,t67799_ok,t67800_ok,t67801_ok]
  decide +kernel
def t36271 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t36271_ok : checkTreeNode 11 72 8 [3,0,5,1,7,4,0,0,0,2] [] [] t36271 = true := by
  decide +kernel
def t36270 : CertTree := (.dual 10001 [(833,p 0x2aaa241cc3462903146),(834,p 0x1555120e6162948),(1666,p 0x1544f1ce6162948)] [])
theorem t36270_ok : checkTreeNode 11 72 8 [3,7,5,1,0,4,0,0,0,2] [] [] t36270 = true := by
  decide +kernel
def t36269 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t36269_ok : checkTreeNode 11 72 8 [3,0,5,1,0,4,0,0,0,2] [7] [] t36269 = true := by
  decide +kernel
def t36268 : CertTree := (.advance 0 2 t67796)
theorem t36268_ok : checkTreeNode 11 72 8 [3,5,0,1,0,4,0,6,7,2] [] [] t36268 = true := by
  dsimp only [t36268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67796_ok]
  decide +kernel
def t36267 : CertTree := (.advance 0 2 t67795)
theorem t36267_ok : checkTreeNode 11 72 8 [3,5,0,1,0,4,7,6,0,2] [] [] t36267 = true := by
  dsimp only [t36267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67795_ok]
  decide +kernel
def t36266 : CertTree := (.conflictDup 0 2 3 5)
theorem t36266_ok : checkTreeNode 11 72 8 [3,5,0,1,7,4,0,6,0,2] [] [] t36266 = true := by
  decide +kernel
def t36265 : CertTree := (.conflictDup 0 2 2 4)
theorem t36265_ok : checkTreeNode 11 72 8 [3,5,7,1,0,4,0,6,0,2] [] [] t36265 = true := by
  decide +kernel
def t36264 : CertTree := (.dual 20 [(1,p 0xa94941528e622394834518828c2),(1,p 0xa94941520e61e31482c418820c2),(1,p 0xa94940f1ce61a29481c318818c2)] [])
theorem t36264_ok : checkTreeNode 11 72 8 [3,5,0,1,0,4,0,6,0,2] [7] [] t36264 = true := by
  decide +kernel
def t36263 : CertTree := (.advance 0 2 t67794)
theorem t36263_ok : checkTreeNode 11 72 8 [3,5,0,1,0,4,6,0,7,2] [] [] t36263 = true := by
  dsimp only [t36263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67794_ok]
  decide +kernel
def t36262 : CertTree := (.advance 0 2 t67793)
theorem t36262_ok : checkTreeNode 11 72 8 [3,5,0,1,0,4,6,7,0,2] [] [] t36262 = true := by
  dsimp only [t36262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67793_ok]
  decide +kernel
def t36261 : CertTree := (.conflictDup 0 2 3 5)
theorem t36261_ok : checkTreeNode 11 72 8 [3,5,0,1,7,4,6,0,0,2] [] [] t36261 = true := by
  decide +kernel
def t36260 : CertTree := (.conflictDup 0 2 2 4)
theorem t36260_ok : checkTreeNode 11 72 8 [3,5,7,1,0,4,6,0,0,2] [] [] t36260 = true := by
  decide +kernel
def t36259 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t36259_ok : checkTreeNode 11 72 8 [3,5,0,1,0,4,6,0,0,2] [7] [] t36259 = true := by
  decide +kernel
def t16773 : CertTree := (.advance 8 10 t36300)
theorem t16773_ok : checkTreeNode 11 72 7 [3,0,0,1,0,4,0,6,5,2] [] [] t16773 = true := by
  dsimp only [t16773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36300_ok]
  decide +kernel
def t16772 : CertTree := (.advance 8 10 t36299)
theorem t16772_ok : checkTreeNode 11 72 7 [3,0,0,1,0,4,6,0,5,2] [] [] t16772 = true := by
  dsimp only [t16772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36299_ok]
  decide +kernel
def t16771 : CertTree := (.conflictDup 3 5 8 10)
theorem t16771_ok : checkTreeNode 11 72 7 [3,0,0,1,6,4,0,0,5,2] [] [] t16771 = true := by
  decide +kernel
def t16770 : CertTree := (.conflictDup 2 4 8 10)
theorem t16770_ok : checkTreeNode 11 72 7 [3,0,6,1,0,4,0,0,5,2] [] [] t16770 = true := by
  decide +kernel
def t16769 : CertTree := (.advance 8 10 t36298)
theorem t16769_ok : checkTreeNode 11 72 7 [3,6,0,1,0,4,0,0,5,2] [] [] t16769 = true := by
  dsimp only [t16769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36298_ok]
  decide +kernel
def t16768 : CertTree := (.dual 20 [(1,p 0xaaa51cc4472906962882),(1,p 0xaaa41cc3c62905922082),(1,p 0xa9e39cc34529038e1882)] [])
theorem t16768_ok : checkTreeNode 11 72 7 [3,0,0,1,0,4,0,0,5,2] [6] [] t16768 = true := by
  decide +kernel
def t16767 : CertTree := (.branch false t36293 [(1,t36294),(2,t36295),(4,t36296),(6,t36297)])
theorem t16767_ok : checkTreeNode 11 72 7 [3,0,0,1,0,4,0,5,6,2] [] [] t16767 = true := by
  dsimp only [t16767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36293_ok,t36294_ok,t36295_ok,t36296_ok,t36297_ok]
  decide +kernel
def t16766 : CertTree := (.branch false t36288 [(1,t36289),(2,t36290),(4,t36291),(8,t36292)])
theorem t16766_ok : checkTreeNode 11 72 7 [3,0,0,1,0,4,6,5,0,2] [] [] t16766 = true := by
  dsimp only [t16766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36288_ok,t36289_ok,t36290_ok,t36291_ok,t36292_ok]
  decide +kernel
def t16765 : CertTree := (.advance 3 5 t36287)
theorem t16765_ok : checkTreeNode 11 72 7 [3,0,0,1,6,4,0,5,0,2] [] [] t16765 = true := by
  dsimp only [t16765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36287_ok]
  decide +kernel
def t16764 : CertTree := (.advance 2 4 t36286)
theorem t16764_ok : checkTreeNode 11 72 7 [3,0,6,1,0,4,0,5,0,2] [] [] t16764 = true := by
  dsimp only [t16764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36286_ok]
  decide +kernel
def t16763 : CertTree := (.branch false t36281 [(2,t36282),(4,t36283),(6,t36284),(8,t36285)])
theorem t16763_ok : checkTreeNode 11 72 7 [3,6,0,1,0,4,0,5,0,2] [] [] t16763 = true := by
  dsimp only [t16763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36281_ok,t36282_ok,t36283_ok,t36284_ok,t36285_ok]
  decide +kernel
def t16762 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t16762_ok : checkTreeNode 11 72 7 [3,0,0,1,0,4,0,5,0,2] [6] [] t16762 = true := by
  decide +kernel
def t16761 : CertTree := (.branch false t36276 [(1,t36277),(2,t36278),(4,t36279),(7,t36280)])
theorem t16761_ok : checkTreeNode 11 72 7 [3,0,0,1,0,4,5,0,6,2] [] [] t16761 = true := by
  dsimp only [t16761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36276_ok,t36277_ok,t36278_ok,t36279_ok,t36280_ok]
  decide +kernel
def t16760 : CertTree := (.dual 10001 [(417,p 0xa94940a49c524c4482906922082),(833,p 0xa94940a49c524c3c72905922082),(417,p 0x48a1082)] [])
theorem t16760_ok : checkTreeNode 11 72 7 [3,0,0,1,0,4,5,6,0,2] [] [] t16760 = true := by
  decide +kernel
def t16759 : CertTree := (.dual 10000 [(312,p 0xaaa520e290612828941079a3082),(313,p 0xaaa520e250610828841069a3082),(938,p 0x54942048a1082),(156,p 0x54842048a1082),(781,p 0x1521080a1082)] [])
theorem t16759_ok : checkTreeNode 11 72 7 [3,0,0,1,6,4,5,0,0,2] [] [] t16759 = true := by
  decide +kernel
def t16758 : CertTree := (.advance 2 4 t36275)
theorem t16758_ok : checkTreeNode 11 72 7 [3,0,6,1,0,4,5,0,0,2] [] [] t16758 = true := by
  dsimp only [t16758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36275_ok]
  decide +kernel
def t16757 : CertTree := (.conflictDup 0 2 5 7)
theorem t16757_ok : checkTreeNode 11 72 7 [3,6,0,1,0,4,5,0,0,2] [] [] t16757 = true := by
  decide +kernel
def t16756 : CertTree := (.dual 30 [(1,p 0x1554a41c520c4472906962882),(2,p 0x1554a41c420c3c62905922082),(2,p 0x2a521034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t16756_ok : checkTreeNode 11 72 7 [3,0,0,1,0,4,5,0,0,2] [6] [] t16756 = true := by
  decide +kernel
def t16755 : CertTree := (.branch false t36269 [(1,t36270),(4,t36271),(6,t36272),(7,t36273),(8,t36274)])
theorem t16755_ok : checkTreeNode 11 72 7 [3,0,5,1,0,4,0,0,0,2] [] [] t16755 = true := by
  dsimp only [t16755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36269_ok,t36270_ok,t36271_ok,t36272_ok,t36273_ok,t36274_ok]
  decide +kernel
def t16754 : CertTree := (.conflictDup 0 2 8 10)
theorem t16754_ok : checkTreeNode 11 72 7 [3,5,0,1,0,4,0,0,6,2] [] [] t16754 = true := by
  decide +kernel
def t16753 : CertTree := (.branch false t36264 [(2,t36265),(4,t36266),(6,t36267),(8,t36268)])
theorem t16753_ok : checkTreeNode 11 72 7 [3,5,0,1,0,4,0,6,0,2] [] [] t16753 = true := by
  dsimp only [t16753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36264_ok,t36265_ok,t36266_ok,t36267_ok,t36268_ok]
  decide +kernel
def t16752 : CertTree := (.branch false t36259 [(2,t36260),(4,t36261),(7,t36262),(8,t36263)])
theorem t16752_ok : checkTreeNode 11 72 7 [3,5,0,1,0,4,6,0,0,2] [] [] t16752 = true := by
  dsimp only [t16752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36259_ok,t36260_ok,t36261_ok,t36262_ok,t36263_ok]
  decide +kernel
def t16751 : CertTree := (.dual 9998 [(833,p 0xaaaa90730839441c834618830c2),(1667,p 0xaa239ce),(833,p 0x2a4210)] [])
theorem t16751_ok : checkTreeNode 11 72 7 [3,5,0,1,6,4,0,0,0,2] [] [] t16751 = true := by
  decide +kernel
def t16750 : CertTree := (.dual 10000 [(227,p 0x2aaa241cc3c72903146),(909,p 0x1555120e61a3148),(455,p 0x154d120e61a3148),(909,p 0x154cf1ce61a2948),(682,p 0x2a89e39cc)] [])
theorem t16750_ok : checkTreeNode 11 72 7 [3,5,6,1,0,4,0,0,0,2] [] [] t16750 = true := by
  decide +kernel
def t16749 : CertTree := (.dual 20 [(1,p 0x1555528e622394834518828c2),(1,p 0x1555520e61e31482c418820c2),(1,p 0x1554f1ce61a29481c318818c2)] [])
theorem t16749_ok : checkTreeNode 11 72 7 [3,5,0,1,0,4,0,0,0,2] [6] [] t16749 = true := by
  decide +kernel
def t5922 : CertTree := (.branch false t16768 [(1,t16769),(2,t16770),(4,t16771),(6,t16772),(7,t16773)])
theorem t5922_ok : checkTreeNode 11 72 6 [3,0,0,1,0,4,0,0,5,2] [] [] t5922 = true := by
  dsimp only [t5922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16768_ok,t16769_ok,t16770_ok,t16771_ok,t16772_ok,t16773_ok]
  decide +kernel
def t5921 : CertTree := (.branch false t16762 [(1,t16763),(2,t16764),(4,t16765),(6,t16766),(8,t16767)])
theorem t5921_ok : checkTreeNode 11 72 6 [3,0,0,1,0,4,0,5,0,2] [] [] t5921 = true := by
  dsimp only [t5921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16762_ok,t16763_ok,t16764_ok,t16765_ok,t16766_ok,t16767_ok]
  decide +kernel
def t5920 : CertTree := (.branch false t16756 [(1,t16757),(2,t16758),(4,t16759),(7,t16760),(8,t16761)])
theorem t5920_ok : checkTreeNode 11 72 6 [3,0,0,1,0,4,5,0,0,2] [] [] t5920 = true := by
  dsimp only [t5920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16756_ok,t16757_ok,t16758_ok,t16759_ok,t16760_ok,t16761_ok]
  decide +kernel
def t5919 : CertTree := (.dual 9999 [(118,p 0x1555528e614728a39079a3082),(558,p 0x1555528e610728839069a3082),(883,p 0x154c739c48a1082),(323,p 0x5511ce70a1082),(89,p 0x52521ce70a1082),(323,p 0x29290a1082)] [])
theorem t5919_ok : checkTreeNode 11 72 6 [3,0,0,1,5,4,0,0,0,2] [] [] t5919 = true := by
  decide +kernel
def t5918 : CertTree := (.advance 2 4 t16755)
theorem t5918_ok : checkTreeNode 11 72 6 [3,0,5,1,0,4,0,0,0,2] [] [] t5918 = true := by
  dsimp only [t5918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16755_ok]
  decide +kernel
def t5917 : CertTree := (.branch false t16749 [(2,t16750),(4,t16751),(6,t16752),(7,t16753),(8,t16754)])
theorem t5917_ok : checkTreeNode 11 72 6 [3,5,0,1,0,4,0,0,0,2] [] [] t5917 = true := by
  dsimp only [t5917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16749_ok,t16750_ok,t16751_ok,t16752_ok,t16753_ok,t16754_ok]
  decide +kernel
def t5916 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc4472906962882),(2,p 0x2aaaa41cc3c62905922082),(2,p 0x2aa9e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t5916_ok : checkTreeNode 11 72 6 [3,0,0,1,0,4,0,0,0,2] [5] [] t5916 = true := by
  decide +kernel
def t1638 : CertTree := (.branch false t5916 [(1,t5917),(2,t5918),(4,t5919),(6,t5920),(7,t5921),(8,t5922)])
theorem t1638_ok : checkTreeNode 11 72 5 [3,0,0,1,0,4,0,0,0,2] [] [] t1638 = true := by
  dsimp only [t1638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5916_ok,t5917_ok,t5918_ok,t5919_ok,t5920_ok,t5921_ok,t5922_ok]
  decide +kernel
end Pure11L72
