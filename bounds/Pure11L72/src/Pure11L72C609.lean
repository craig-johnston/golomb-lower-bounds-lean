import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230547 : CertTree := (.conflictDup 1 5 6 10)
theorem t230547_ok : checkTreeNode 11 72 19 [4,3,5,18,1,13,10,6,9,2] [] [] t230547 = true := by
  decide +kernel
def t230546 : CertTree := (.dual 1 [] [])
theorem t230546_ok : checkTreeNode 11 72 19 [4,3,5,0,1,13,10,6,9,2] [18] [] t230546 = true := by
  decide +kernel
def t230306 : CertTree := (.branch false t230546 [(3,t230547)])
theorem t230306_ok : checkTreeNode 11 72 18 [4,3,5,0,1,13,10,6,9,2] [] [] t230306 = true := by
  dsimp only [t230306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230546_ok,t230547_ok]
  decide +kernel
def t229804 : CertTree := (.advance 7 10 t230306)
theorem t229804_ok : checkTreeNode 11 72 17 [4,3,5,0,1,13,10,6,9,2] [] [] t229804 = true := by
  dsimp only [t229804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230306_ok]
  decide +kernel
def t228410 : CertTree := (.advance 6 8 t229804)
theorem t228410_ok : checkTreeNode 11 72 16 [4,3,5,0,1,13,10,6,9,2] [] [] t228410 = true := by
  dsimp only [t228410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229804_ok]
  decide +kernel
def t228409 : CertTree := (.conflictDup 1 6 6 10)
theorem t228409_ok : checkTreeNode 11 72 16 [4,3,5,15,1,9,14,6,11,2] [] [] t228409 = true := by
  decide +kernel
def t228408 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228408_ok : checkTreeNode 11 72 16 [4,3,5,0,1,9,14,6,11,2] [15] [] t228408 = true := by
  decide +kernel
def t225683 : CertTree := (.conflictDup 2 4 7 10)
theorem t225683_ok : checkTreeNode 11 72 15 [4,3,14,5,1,12,11,9,8,2] [] [] t225683 = true := by
  decide +kernel
def t225682 : CertTree := (.dual 11 [(1,p 0x3c518828c2)] [])
theorem t225682_ok : checkTreeNode 11 72 15 [4,3,0,5,1,12,11,9,8,2] [14] [] t225682 = true := by
  decide +kernel
def t225681 : CertTree := (.advance 7 9 t228410)
theorem t225681_ok : checkTreeNode 11 72 15 [4,3,5,0,1,13,10,6,9,2] [] [] t225681 = true := by
  dsimp only [t225681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228410_ok]
  decide +kernel
def t225680 : CertTree := (.branch false t228408 [(3,t228409)])
theorem t225680_ok : checkTreeNode 11 72 15 [4,3,5,0,1,9,14,6,11,2] [] [] t225680 = true := by
  dsimp only [t225680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228408_ok,t228409_ok]
  decide +kernel
def t225679 : CertTree := (.conflictDup 2 4 7 10)
theorem t225679_ok : checkTreeNode 11 72 15 [4,3,5,14,1,9,0,6,11,2] [] [] t225679 = true := by
  decide +kernel
def t225678 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t225678_ok : checkTreeNode 11 72 15 [4,3,5,0,1,9,0,6,11,2] [14] [] t225678 = true := by
  decide +kernel
def t225677 : CertTree := (.conflictDup 2 4 7 10)
theorem t225677_ok : checkTreeNode 11 72 15 [3,9,13,7,1,10,5,14,4,2] [] [] t225677 = true := by
  decide +kernel
def t225676 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225676_ok : checkTreeNode 11 72 15 [3,9,13,7,1,10,5,0,4,2] [14] [] t225676 = true := by
  decide +kernel
def t220041 : CertTree := (.branch false t225682 [(2,t225683)])
theorem t220041_ok : checkTreeNode 11 72 14 [4,3,0,5,1,12,11,9,8,2] [] [] t220041 = true := by
  dsimp only [t220041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225682_ok,t225683_ok]
  decide +kernel
def t220040 : CertTree := (.conflictDup 4 7 7 9)
theorem t220040_ok : checkTreeNode 11 72 14 [4,3,0,5,1,11,9,13,8,2] [] [] t220040 = true := by
  decide +kernel
def t220039 : CertTree := (.conflictDup 0 3 5 7)
theorem t220039_ok : checkTreeNode 11 72 14 [4,3,13,5,1,11,9,0,8,2] [] [] t220039 = true := by
  decide +kernel
def t220038 : CertTree := (.dual 9 [(1,p 0xa948388418420a2c518828c2)] [])
theorem t220038_ok : checkTreeNode 11 72 14 [4,3,0,5,1,11,9,0,8,2] [13] [] t220038 = true := by
  decide +kernel
def t220037 : CertTree := (.advance 4 6 t225681)
theorem t220037_ok : checkTreeNode 11 72 14 [4,3,5,0,1,13,10,6,9,2] [] [] t220037 = true := by
  dsimp only [t220037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225681_ok]
  decide +kernel
def t220036 : CertTree := (.conflictDup 0 4 6 9)
theorem t220036_ok : checkTreeNode 11 72 14 [4,3,5,13,1,0,10,6,9,2] [] [] t220036 = true := by
  decide +kernel
def t220035 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t220035_ok : checkTreeNode 11 72 14 [4,3,5,0,1,0,10,6,9,2] [13] [] t220035 = true := by
  decide +kernel
def t220034 : CertTree := (.conflictDup 6 8 8 10)
theorem t220034_ok : checkTreeNode 11 72 14 [4,3,5,0,1,10,9,6,13,2] [] [] t220034 = true := by
  decide +kernel
def t220033 : CertTree := (.conflictDup 0 4 5 8)
theorem t220033_ok : checkTreeNode 11 72 14 [4,3,5,13,1,10,9,6,0,2] [] [] t220033 = true := by
  decide +kernel
def t220032 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t220032_ok : checkTreeNode 11 72 14 [4,3,5,0,1,10,9,6,0,2] [13] [] t220032 = true := by
  decide +kernel
def t220031 : CertTree := (.branch false t225678 [(3,t225679),(6,t225680)])
theorem t220031_ok : checkTreeNode 11 72 14 [4,3,5,0,1,9,0,6,11,2] [] [] t220031 = true := by
  dsimp only [t220031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225678_ok,t225679_ok,t225680_ok]
  decide +kernel
def t220030 : CertTree := (.conflictDup 4 7 7 10)
theorem t220030_ok : checkTreeNode 11 72 14 [4,3,5,0,1,9,11,6,13,2] [] [] t220030 = true := by
  decide +kernel
def t220029 : CertTree := (.conflictDup 0 5 5 8)
theorem t220029_ok : checkTreeNode 11 72 14 [4,3,5,13,1,9,11,6,0,2] [] [] t220029 = true := by
  decide +kernel
def t220028 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t220028_ok : checkTreeNode 11 72 14 [4,3,5,0,1,9,11,6,0,2] [13] [] t220028 = true := by
  decide +kernel
def t220027 : CertTree := (.conflictDup 5 7 7 9)
theorem t220027_ok : checkTreeNode 11 72 14 [4,3,5,0,1,13,6,10,9,2] [] [] t220027 = true := by
  decide +kernel
def t220026 : CertTree := (.conflictDup 1 4 7 10)
theorem t220026_ok : checkTreeNode 11 72 14 [4,3,5,13,1,0,6,10,9,2] [] [] t220026 = true := by
  decide +kernel
def t220025 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t220025_ok : checkTreeNode 11 72 14 [4,3,5,0,1,0,6,10,9,2] [13] [] t220025 = true := by
  decide +kernel
def t220024 : CertTree := (.conflictDup 6 8 8 10)
theorem t220024_ok : checkTreeNode 11 72 14 [4,3,5,0,1,10,6,9,13,2] [] [] t220024 = true := by
  decide +kernel
def t220023 : CertTree := (.conflictDup 0 4 5 8)
theorem t220023_ok : checkTreeNode 11 72 14 [4,3,5,13,1,10,6,9,0,2] [] [] t220023 = true := by
  decide +kernel
def t220022 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t220022_ok : checkTreeNode 11 72 14 [4,3,5,0,1,10,6,9,0,2] [13] [] t220022 = true := by
  decide +kernel
def t220021 : CertTree := (.conflictDup 3 6 6 8)
theorem t220021_ok : checkTreeNode 11 72 14 [3,9,0,7,1,10,5,13,4,2] [] [] t220021 = true := by
  decide +kernel
def t220020 : CertTree := (.branch false t225676 [(7,t225677)])
theorem t220020_ok : checkTreeNode 11 72 14 [3,9,13,7,1,10,5,0,4,2] [] [] t220020 = true := by
  dsimp only [t220020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225676_ok,t225677_ok]
  decide +kernel
def t220019 : CertTree := (.dual 9 [(1,p 0xa948388418420a2c518828c2)] [])
theorem t220019_ok : checkTreeNode 11 72 14 [3,9,0,7,1,10,5,0,4,2] [13] [] t220019 = true := by
  decide +kernel
def t220018 : CertTree := (.conflictDup 4 7 7 9)
theorem t220018_ok : checkTreeNode 11 72 14 [3,7,0,8,1,11,5,13,4,2] [] [] t220018 = true := by
  decide +kernel
def t220017 : CertTree := (.conflictDup 1 3 3 6)
theorem t220017_ok : checkTreeNode 11 72 14 [3,7,13,8,1,11,5,0,4,2] [] [] t220017 = true := by
  decide +kernel
def t220016 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t220016_ok : checkTreeNode 11 72 14 [3,7,0,8,1,11,5,0,4,2] [13] [] t220016 = true := by
  decide +kernel
def t207199 : CertTree := (.advance 4 6 t220041)
theorem t207199_ok : checkTreeNode 11 72 13 [4,3,0,5,1,12,11,9,8,2] [] [] t207199 = true := by
  dsimp only [t207199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220041_ok]
  decide +kernel
def t207198 : CertTree := (.conflictDup 0 3 7 10)
theorem t207198_ok : checkTreeNode 11 72 13 [4,3,12,5,1,0,11,9,8,2] [] [] t207198 = true := by
  decide +kernel
def t207197 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t207197_ok : checkTreeNode 11 72 13 [4,3,0,5,1,0,11,9,8,2] [12] [] t207197 = true := by
  decide +kernel
def t207196 : CertTree := (.conflictDup 5 7 7 10)
theorem t207196_ok : checkTreeNode 11 72 13 [4,3,0,5,1,12,9,11,8,2] [] [] t207196 = true := by
  decide +kernel
def t207195 : CertTree := (.conflictDup 1 5 7 10)
theorem t207195_ok : checkTreeNode 11 72 13 [4,3,12,5,1,0,9,11,8,2] [] [] t207195 = true := by
  decide +kernel
def t207194 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t207194_ok : checkTreeNode 11 72 13 [4,3,0,5,1,0,9,11,8,2] [12] [] t207194 = true := by
  decide +kernel
def t207193 : CertTree := (.branch false t220038 [(2,t220039),(7,t220040)])
theorem t207193_ok : checkTreeNode 11 72 13 [4,3,0,5,1,11,9,0,8,2] [] [] t207193 = true := by
  dsimp only [t207193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220038_ok,t220039_ok,t220040_ok]
  decide +kernel
def t207192 : CertTree := (.conflictDup 3 6 6 8)
theorem t207192_ok : checkTreeNode 11 72 13 [4,3,0,5,1,12,10,8,9,2] [] [] t207192 = true := by
  decide +kernel
def t207191 : CertTree := (.conflictDup 0 3 7 10)
theorem t207191_ok : checkTreeNode 11 72 13 [4,3,12,5,1,0,10,8,9,2] [] [] t207191 = true := by
  decide +kernel
def t207190 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t207190_ok : checkTreeNode 11 72 13 [4,3,0,5,1,0,10,8,9,2] [12] [] t207190 = true := by
  decide +kernel
def t207189 : CertTree := (.conflictDup 5 7 7 10)
theorem t207189_ok : checkTreeNode 11 72 13 [4,3,0,5,1,9,12,8,11,2] [] [] t207189 = true := by
  decide +kernel
def t207188 : CertTree := (.conflictDup 1 5 7 10)
theorem t207188_ok : checkTreeNode 11 72 13 [4,3,12,5,1,9,0,8,11,2] [] [] t207188 = true := by
  decide +kernel
def t207187 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t207187_ok : checkTreeNode 11 72 13 [4,3,0,5,1,9,0,8,11,2] [12] [] t207187 = true := by
  decide +kernel
def t207186 : CertTree := (.conflictDup 4 7 7 10)
theorem t207186_ok : checkTreeNode 11 72 13 [4,3,0,5,1,12,8,10,9,2] [] [] t207186 = true := by
  decide +kernel
def t207185 : CertTree := (.conflictDup 1 5 7 10)
theorem t207185_ok : checkTreeNode 11 72 13 [4,3,12,5,1,0,8,10,9,2] [] [] t207185 = true := by
  decide +kernel
def t207184 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t207184_ok : checkTreeNode 11 72 13 [4,3,0,5,1,0,8,10,9,2] [12] [] t207184 = true := by
  decide +kernel
def t207183 : CertTree := (.branch false t220035 [(3,t220036),(5,t220037)])
theorem t207183_ok : checkTreeNode 11 72 13 [4,3,5,0,1,0,10,6,9,2] [] [] t207183 = true := by
  dsimp only [t207183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220035_ok,t220036_ok,t220037_ok]
  decide +kernel
def t207182 : CertTree := (.branch false t220032 [(3,t220033),(8,t220034)])
theorem t207182_ok : checkTreeNode 11 72 13 [4,3,5,0,1,10,9,6,0,2] [] [] t207182 = true := by
  dsimp only [t207182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220032_ok,t220033_ok,t220034_ok]
  decide +kernel
def t207181 : CertTree := (.advance 8 10 t220031)
theorem t207181_ok : checkTreeNode 11 72 13 [4,3,5,0,1,9,0,6,11,2] [] [] t207181 = true := by
  dsimp only [t207181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220031_ok]
  decide +kernel
def t207180 : CertTree := (.branch false t220028 [(3,t220029),(8,t220030)])
theorem t207180_ok : checkTreeNode 11 72 13 [4,3,5,0,1,9,11,6,0,2] [] [] t207180 = true := by
  dsimp only [t207180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220028_ok,t220029_ok,t220030_ok]
  decide +kernel
def t207179 : CertTree := (.branch false t220025 [(3,t220026),(5,t220027)])
theorem t207179_ok : checkTreeNode 11 72 13 [4,3,5,0,1,0,6,10,9,2] [] [] t207179 = true := by
  dsimp only [t207179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220025_ok,t220026_ok,t220027_ok]
  decide +kernel
def t207178 : CertTree := (.branch false t220022 [(3,t220023),(8,t220024)])
theorem t207178_ok : checkTreeNode 11 72 13 [4,3,5,0,1,10,6,9,0,2] [] [] t207178 = true := by
  dsimp only [t207178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220022_ok,t220023_ok,t220024_ok]
  decide +kernel
def t207177 : CertTree := (.conflictDup 2 4 7 10)
theorem t207177_ok : checkTreeNode 11 72 13 [3,0,11,7,1,9,5,12,4,2] [] [] t207177 = true := by
  decide +kernel
def t207176 : CertTree := (.conflictDup 0 2 4 7)
theorem t207176_ok : checkTreeNode 11 72 13 [3,12,11,7,1,9,5,0,4,2] [] [] t207176 = true := by
  decide +kernel
def t207175 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t207175_ok : checkTreeNode 11 72 13 [3,0,11,7,1,9,5,0,4,2] [12] [] t207175 = true := by
  decide +kernel
def t207174 : CertTree := (.branch false t220019 [(2,t220020),(7,t220021)])
theorem t207174_ok : checkTreeNode 11 72 13 [3,9,0,7,1,10,5,0,4,2] [] [] t207174 = true := by
  dsimp only [t207174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220019_ok,t220020_ok,t220021_ok]
  decide +kernel
def t207173 : CertTree := (.conflictDup 2 5 7 10)
theorem t207173_ok : checkTreeNode 11 72 13 [3,0,7,10,1,8,5,12,4,2] [] [] t207173 = true := by
  decide +kernel
def t207172 : CertTree := (.conflictDup 1 3 3 6)
theorem t207172_ok : checkTreeNode 11 72 13 [3,12,7,10,1,8,5,0,4,2] [] [] t207172 = true := by
  decide +kernel
def t207171 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t207171_ok : checkTreeNode 11 72 13 [3,0,7,10,1,8,5,0,4,2] [12] [] t207171 = true := by
  decide +kernel
def t207170 : CertTree := (.conflictDup 0 3 7 10)
theorem t207170_ok : checkTreeNode 11 72 13 [3,8,7,9,1,0,5,12,4,2] [] [] t207170 = true := by
  decide +kernel
def t207169 : CertTree := (.conflictDup 2 5 5 7)
theorem t207169_ok : checkTreeNode 11 72 13 [3,8,7,9,1,12,5,0,4,2] [] [] t207169 = true := by
  decide +kernel
def t207168 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t207168_ok : checkTreeNode 11 72 13 [3,8,7,9,1,0,5,0,4,2] [12] [] t207168 = true := by
  decide +kernel
def t207167 : CertTree := (.conflictDup 1 3 7 10)
theorem t207167_ok : checkTreeNode 11 72 13 [3,7,11,0,1,8,5,12,4,2] [] [] t207167 = true := by
  decide +kernel
def t207166 : CertTree := (.conflictDup 3 5 5 7)
theorem t207166_ok : checkTreeNode 11 72 13 [3,7,11,12,1,8,5,0,4,2] [] [] t207166 = true := by
  decide +kernel
def t207165 : CertTree := (.dual 5 [(1,p 0x54841c3108),(1,p 0x84202908)] [])
theorem t207165_ok : checkTreeNode 11 72 13 [3,7,11,0,1,8,5,0,4,2] [12] [] t207165 = true := by
  decide +kernel
def t207164 : CertTree := (.conflictDup 5 7 7 10)
theorem t207164_ok : checkTreeNode 11 72 13 [3,7,0,8,1,12,5,11,4,2] [] [] t207164 = true := by
  decide +kernel
def t207163 : CertTree := (.conflictDup 0 3 6 10)
theorem t207163_ok : checkTreeNode 11 72 13 [3,7,12,8,1,0,5,11,4,2] [] [] t207163 = true := by
  decide +kernel
def t207162 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t207162_ok : checkTreeNode 11 72 13 [3,7,0,8,1,0,5,11,4,2] [12] [] t207162 = true := by
  decide +kernel
def t207161 : CertTree := (.branch false t220016 [(2,t220017),(7,t220018)])
theorem t207161_ok : checkTreeNode 11 72 13 [3,7,0,8,1,11,5,0,4,2] [] [] t207161 = true := by
  dsimp only [t207161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220016_ok,t220017_ok,t220018_ok]
  decide +kernel
def t207160 : CertTree := (.conflictDup 1 3 7 10)
theorem t207160_ok : checkTreeNode 11 72 13 [3,7,11,8,1,0,5,12,4,2] [] [] t207160 = true := by
  decide +kernel
def t207159 : CertTree := (.conflictDup 1 3 4 7)
theorem t207159_ok : checkTreeNode 11 72 13 [3,7,11,8,1,12,5,0,4,2] [] [] t207159 = true := by
  decide +kernel
def t207158 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t207158_ok : checkTreeNode 11 72 13 [3,7,11,8,1,0,5,0,4,2] [12] [] t207158 = true := by
  decide +kernel
def t182702 : CertTree := (.branch false t207197 [(2,t207198),(5,t207199)])
theorem t182702_ok : checkTreeNode 11 72 12 [4,3,0,5,1,0,11,9,8,2] [] [] t182702 = true := by
  dsimp only [t182702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207197_ok,t207198_ok,t207199_ok]
  decide +kernel
def t182701 : CertTree := (.conflictDup 3 6 7 9)
theorem t182701_ok : checkTreeNode 11 72 12 [4,3,0,5,1,11,0,9,8,2] [] [] t182701 = true := by
  decide +kernel
def t182700 : CertTree := (.conflictDup 1 4 7 10)
theorem t182700_ok : checkTreeNode 11 72 12 [4,3,11,5,1,0,0,9,8,2] [] [] t182700 = true := by
  decide +kernel
def t182699 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t182699_ok : checkTreeNode 11 72 12 [4,3,0,5,1,0,0,9,8,2] [11] [] t182699 = true := by
  decide +kernel
def t182698 : CertTree := (.branch false t207194 [(2,t207195),(5,t207196)])
theorem t182698_ok : checkTreeNode 11 72 12 [4,3,0,5,1,0,9,11,8,2] [] [] t182698 = true := by
  dsimp only [t182698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207194_ok,t207195_ok,t207196_ok]
  decide +kernel
def t182697 : CertTree := (.advance 4 6 t207193)
theorem t182697_ok : checkTreeNode 11 72 12 [4,3,0,5,1,11,9,0,8,2] [] [] t182697 = true := by
  dsimp only [t182697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207193_ok]
  decide +kernel
def t182696 : CertTree := (.dual 6 [(1,p 0x2a4a0e3c73143988)] [])
theorem t182696_ok : checkTreeNode 11 72 12 [4,3,11,5,1,0,9,0,8,2] [] [] t182696 = true := by
  decide +kernel
def t182695 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t182695_ok : checkTreeNode 11 72 12 [4,3,0,5,1,0,9,0,8,2] [11] [] t182695 = true := by
  decide +kernel
def t182694 : CertTree := (.branch false t207190 [(2,t207191),(5,t207192)])
theorem t182694_ok : checkTreeNode 11 72 12 [4,3,0,5,1,0,10,8,9,2] [] [] t182694 = true := by
  dsimp only [t182694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207190_ok,t207191_ok,t207192_ok]
  decide +kernel
def t182693 : CertTree := (.conflictDup 4 6 8 10)
theorem t182693_ok : checkTreeNode 11 72 12 [4,3,0,5,1,11,9,8,10,2] [] [] t182693 = true := by
  decide +kernel
def t182692 : CertTree := (.conflictDup 1 5 7 10)
theorem t182692_ok : checkTreeNode 11 72 12 [4,3,11,5,1,0,9,8,10,2] [] [] t182692 = true := by
  decide +kernel
def t182691 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t182691_ok : checkTreeNode 11 72 12 [4,3,0,5,1,0,9,8,10,2] [11] [] t182691 = true := by
  decide +kernel
def t182690 : CertTree := (.branch false t207187 [(2,t207188),(6,t207189)])
theorem t182690_ok : checkTreeNode 11 72 12 [4,3,0,5,1,9,0,8,11,2] [] [] t182690 = true := by
  dsimp only [t182690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207187_ok,t207188_ok,t207189_ok]
  decide +kernel
def t182689 : CertTree := (.dual 11 [(1,p 0x54a4a0524e34618828c2)] [])
theorem t182689_ok : checkTreeNode 11 72 12 [4,3,0,5,1,9,11,8,0,2] [] [] t182689 = true := by
  decide +kernel
def t182688 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t182688_ok : checkTreeNode 11 72 12 [4,3,11,5,1,9,0,8,0,2] [] [] t182688 = true := by
  decide +kernel
def t182687 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t182687_ok : checkTreeNode 11 72 12 [4,3,0,5,1,9,0,8,0,2] [11] [] t182687 = true := by
  decide +kernel
def t182686 : CertTree := (.branch false t207184 [(2,t207185),(5,t207186)])
theorem t182686_ok : checkTreeNode 11 72 12 [4,3,0,5,1,0,8,10,9,2] [] [] t182686 = true := by
  dsimp only [t182686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207184_ok,t207185_ok,t207186_ok]
  decide +kernel
def t182685 : CertTree := (.conflictDup 4 6 8 10)
theorem t182685_ok : checkTreeNode 11 72 12 [4,3,0,5,1,11,8,9,10,2] [] [] t182685 = true := by
  decide +kernel
def t182684 : CertTree := (.conflictDup 1 4 7 9)
theorem t182684_ok : checkTreeNode 11 72 12 [4,3,11,5,1,0,8,9,10,2] [] [] t182684 = true := by
  decide +kernel
def t182683 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t182683_ok : checkTreeNode 11 72 12 [4,3,0,5,1,0,8,9,10,2] [11] [] t182683 = true := by
  decide +kernel
def t182682 : CertTree := (.advance 0 3 t207183)
theorem t182682_ok : checkTreeNode 11 72 12 [4,3,5,0,1,0,10,6,9,2] [] [] t182682 = true := by
  dsimp only [t182682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207183_ok]
  decide +kernel
def t182681 : CertTree := (.advance 0 3 t207182)
theorem t182681_ok : checkTreeNode 11 72 12 [4,3,5,0,1,10,9,6,0,2] [] [] t182681 = true := by
  dsimp only [t182681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207182_ok]
  decide +kernel
def t182680 : CertTree := (.advance 0 3 t207181)
theorem t182680_ok : checkTreeNode 11 72 12 [4,3,5,0,1,9,0,6,11,2] [] [] t182680 = true := by
  dsimp only [t182680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207181_ok]
  decide +kernel
def t182679 : CertTree := (.advance 0 3 t207180)
theorem t182679_ok : checkTreeNode 11 72 12 [4,3,5,0,1,9,11,6,0,2] [] [] t182679 = true := by
  dsimp only [t182679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207180_ok]
  decide +kernel
def t182678 : CertTree := (.conflictDup 0 3 3 5)
theorem t182678_ok : checkTreeNode 11 72 12 [4,3,5,11,1,9,0,6,0,2] [] [] t182678 = true := by
  decide +kernel
def t182677 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t182677_ok : checkTreeNode 11 72 12 [4,3,5,0,1,9,0,6,0,2] [11] [] t182677 = true := by
  decide +kernel
def t182676 : CertTree := (.advance 0 3 t207179)
theorem t182676_ok : checkTreeNode 11 72 12 [4,3,5,0,1,0,6,10,9,2] [] [] t182676 = true := by
  dsimp only [t182676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207179_ok]
  decide +kernel
def t182675 : CertTree := (.advance 0 3 t207178)
theorem t182675_ok : checkTreeNode 11 72 12 [4,3,5,0,1,10,6,9,0,2] [] [] t182675 = true := by
  dsimp only [t182675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207178_ok]
  decide +kernel
def t182674 : CertTree := (.conflictDup 3 6 7 10)
theorem t182674_ok : checkTreeNode 11 72 12 [3,0,0,7,1,9,5,11,4,2] [] [] t182674 = true := by
  decide +kernel
def t182673 : CertTree := (.branch false t207175 [(1,t207176),(7,t207177)])
theorem t182673_ok : checkTreeNode 11 72 12 [3,0,11,7,1,9,5,0,4,2] [] [] t182673 = true := by
  dsimp only [t182673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207175_ok,t207176_ok,t207177_ok]
  decide +kernel
def t182672 : CertTree := (.conflictDup 0 2 5 7)
theorem t182672_ok : checkTreeNode 11 72 12 [3,11,0,7,1,9,5,0,4,2] [] [] t182672 = true := by
  decide +kernel
def t182671 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t182671_ok : checkTreeNode 11 72 12 [3,0,0,7,1,9,5,0,4,2] [11] [] t182671 = true := by
  decide +kernel
def t182670 : CertTree := (.conflictDup 2 5 7 10)
theorem t182670_ok : checkTreeNode 11 72 12 [3,10,9,7,1,0,5,11,4,2] [] [] t182670 = true := by
  decide +kernel
def t182669 : CertTree := (.conflictDup 2 4 5 7)
theorem t182669_ok : checkTreeNode 11 72 12 [3,10,9,7,1,11,5,0,4,2] [] [] t182669 = true := by
  decide +kernel
def t182668 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t182668_ok : checkTreeNode 11 72 12 [3,10,9,7,1,0,5,0,4,2] [11] [] t182668 = true := by
  decide +kernel
def t182667 : CertTree := (.conflictDup 5 7 7 10)
theorem t182667_ok : checkTreeNode 11 72 12 [3,9,0,7,1,11,5,10,4,2] [] [] t182667 = true := by
  decide +kernel
def t182666 : CertTree := (.conflictDup 2 5 6 9)
theorem t182666_ok : checkTreeNode 11 72 12 [3,9,11,7,1,0,5,10,4,2] [] [] t182666 = true := by
  decide +kernel
def t182665 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t182665_ok : checkTreeNode 11 72 12 [3,9,0,7,1,0,5,10,4,2] [11] [] t182665 = true := by
  decide +kernel
def t182664 : CertTree := (.advance 0 2 t207174)
theorem t182664_ok : checkTreeNode 11 72 12 [3,9,0,7,1,10,5,0,4,2] [] [] t182664 = true := by
  dsimp only [t182664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207174_ok]
  decide +kernel
def t182663 : CertTree := (.conflictDup 2 4 7 10)
theorem t182663_ok : checkTreeNode 11 72 12 [3,9,10,7,1,0,5,11,4,2] [] [] t182663 = true := by
  decide +kernel
def t182662 : CertTree := (.conflictDup 2 4 4 7)
theorem t182662_ok : checkTreeNode 11 72 12 [3,9,10,7,1,11,5,0,4,2] [] [] t182662 = true := by
  decide +kernel
def t182661 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t182661_ok : checkTreeNode 11 72 12 [3,9,10,7,1,0,5,0,4,2] [11] [] t182661 = true := by
  decide +kernel
def t182660 : CertTree := (.branch false t207171 [(1,t207172),(7,t207173)])
theorem t182660_ok : checkTreeNode 11 72 12 [3,0,7,10,1,8,5,0,4,2] [] [] t182660 = true := by
  dsimp only [t182660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207171_ok,t207172_ok,t207173_ok]
  decide +kernel
def t182659 : CertTree := (.conflictDup 1 3 7 10)
theorem t182659_ok : checkTreeNode 11 72 12 [3,10,7,8,1,0,5,11,4,2] [] [] t182659 = true := by
  decide +kernel
def t182658 : CertTree := (.conflictDup 2 5 5 7)
theorem t182658_ok : checkTreeNode 11 72 12 [3,10,7,8,1,11,5,0,4,2] [] [] t182658 = true := by
  decide +kernel
def t182657 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t182657_ok : checkTreeNode 11 72 12 [3,10,7,8,1,0,5,0,4,2] [11] [] t182657 = true := by
  decide +kernel
def t182656 : CertTree := (.branch false t207168 [(5,t207169),(7,t207170)])
theorem t182656_ok : checkTreeNode 11 72 12 [3,8,7,9,1,0,5,0,4,2] [] [] t182656 = true := by
  dsimp only [t182656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207168_ok,t207169_ok,t207170_ok]
  decide +kernel
def t182655 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t182655_ok : checkTreeNode 11 72 12 [3,7,0,0,1,8,5,11,4,2] [] [] t182655 = true := by
  decide +kernel
def t182654 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t182654_ok : checkTreeNode 11 72 12 [3,7,0,11,1,8,5,0,4,2] [] [] t182654 = true := by
  decide +kernel
def t182653 : CertTree := (.branch false t207165 [(3,t207166),(7,t207167)])
theorem t182653_ok : checkTreeNode 11 72 12 [3,7,11,0,1,8,5,0,4,2] [] [] t182653 = true := by
  dsimp only [t182653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207165_ok,t207166_ok,t207167_ok]
  decide +kernel
def t182652 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t182652_ok : checkTreeNode 11 72 12 [3,7,0,0,1,8,5,0,4,2] [11] [] t182652 = true := by
  decide +kernel
def t182651 : CertTree := (.branch false t207162 [(2,t207163),(5,t207164)])
theorem t182651_ok : checkTreeNode 11 72 12 [3,7,0,8,1,0,5,11,4,2] [] [] t182651 = true := by
  dsimp only [t182651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207162_ok,t207163_ok,t207164_ok]
  decide +kernel
def t182650 : CertTree := (.advance 4 6 t207161)
theorem t182650_ok : checkTreeNode 11 72 12 [3,7,0,8,1,11,5,0,4,2] [] [] t182650 = true := by
  dsimp only [t182650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207161_ok]
  decide +kernel
def t182649 : CertTree := (.branch false t207158 [(5,t207159),(7,t207160)])
theorem t182649_ok : checkTreeNode 11 72 12 [3,7,11,8,1,0,5,0,4,2] [] [] t182649 = true := by
  dsimp only [t182649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207158_ok,t207159_ok,t207160_ok]
  decide +kernel
def t182648 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t182648_ok : checkTreeNode 11 72 12 [3,7,0,8,1,0,5,0,4,2] [11] [] t182648 = true := by
  decide +kernel
def t149708 : CertTree := (.branch false t182699 [(2,t182700),(5,t182701),(6,t182702)])
theorem t149708_ok : checkTreeNode 11 72 11 [4,3,0,5,1,0,0,9,8,2] [] [] t149708 = true := by
  dsimp only [t149708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182699_ok,t182700_ok,t182701_ok,t182702_ok]
  decide +kernel
def t149707 : CertTree := (.branch false t182695 [(2,t182696),(5,t182697),(7,t182698)])
theorem t149707_ok : checkTreeNode 11 72 11 [4,3,0,5,1,0,9,0,8,2] [] [] t149707 = true := by
  dsimp only [t149707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182695_ok,t182696_ok,t182697_ok,t182698_ok]
  decide +kernel
def t149706 : CertTree := (.advance 8 10 t182694)
theorem t149706_ok : checkTreeNode 11 72 11 [4,3,0,5,1,0,10,8,9,2] [] [] t149706 = true := by
  dsimp only [t149706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182694_ok]
  decide +kernel
def t149705 : CertTree := (.conflictDup 4 6 8 10)
theorem t149705_ok : checkTreeNode 11 72 11 [4,3,0,5,1,10,0,8,9,2] [] [] t149705 = true := by
  decide +kernel
def t149704 : CertTree := (.conflictDup 1 5 7 10)
theorem t149704_ok : checkTreeNode 11 72 11 [4,3,10,5,1,0,0,8,9,2] [] [] t149704 = true := by
  decide +kernel
def t149703 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t149703_ok : checkTreeNode 11 72 11 [4,3,0,5,1,0,0,8,9,2] [10] [] t149703 = true := by
  decide +kernel
def t149702 : CertTree := (.branch false t182691 [(2,t182692),(5,t182693)])
theorem t149702_ok : checkTreeNode 11 72 11 [4,3,0,5,1,0,9,8,10,2] [] [] t149702 = true := by
  dsimp only [t149702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182691_ok,t182692_ok,t182693_ok]
  decide +kernel
def t149701 : CertTree := (.dual 10000 [(909,p 0x54a4a0524e34618828c2),(4546,p 0x4a52)] [])
theorem t149701_ok : checkTreeNode 11 72 11 [4,3,0,5,1,10,9,8,0,2] [] [] t149701 = true := by
  decide +kernel
def t149700 : CertTree := (.conflictDup 0 3 6 8)
theorem t149700_ok : checkTreeNode 11 72 11 [4,3,10,5,1,0,9,8,0,2] [] [] t149700 = true := by
  decide +kernel
def t149699 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t149699_ok : checkTreeNode 11 72 11 [4,3,0,5,1,0,9,8,0,2] [10] [] t149699 = true := by
  decide +kernel
def t149698 : CertTree := (.branch false t182687 [(2,t182688),(6,t182689),(8,t182690)])
theorem t149698_ok : checkTreeNode 11 72 11 [4,3,0,5,1,9,0,8,0,2] [] [] t149698 = true := by
  dsimp only [t149698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182687_ok,t182688_ok,t182689_ok,t182690_ok]
  decide +kernel
def t149697 : CertTree := (.advance 8 10 t182686)
theorem t149697_ok : checkTreeNode 11 72 11 [4,3,0,5,1,0,8,10,9,2] [] [] t149697 = true := by
  dsimp only [t149697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182686_ok]
  decide +kernel
def t149696 : CertTree := (.conflictDup 4 6 8 10)
theorem t149696_ok : checkTreeNode 11 72 11 [4,3,0,5,1,10,8,0,9,2] [] [] t149696 = true := by
  decide +kernel
def t149695 : CertTree := (.dual 10000 [(833,p 0x2a520e4483143988),(834,p 0x1521071e398a)] [])
theorem t149695_ok : checkTreeNode 11 72 11 [4,3,10,5,1,0,8,0,9,2] [] [] t149695 = true := by
  decide +kernel
def t149694 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t149694_ok : checkTreeNode 11 72 11 [4,3,0,5,1,0,8,0,9,2] [10] [] t149694 = true := by
  decide +kernel
def t149693 : CertTree := (.branch false t182683 [(2,t182684),(5,t182685)])
theorem t149693_ok : checkTreeNode 11 72 11 [4,3,0,5,1,0,8,9,10,2] [] [] t149693 = true := by
  dsimp only [t149693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182683_ok,t182684_ok,t182685_ok]
  decide +kernel
def t149692 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2),(3,p 0x4a52)] [])
theorem t149692_ok : checkTreeNode 11 72 11 [4,3,0,5,1,10,8,9,0,2] [] [] t149692 = true := by
  decide +kernel
def t149691 : CertTree := (.conflictDup 0 3 6 8)
theorem t149691_ok : checkTreeNode 11 72 11 [4,3,10,5,1,0,8,9,0,2] [] [] t149691 = true := by
  decide +kernel
def t149690 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t149690_ok : checkTreeNode 11 72 11 [4,3,0,5,1,0,8,9,0,2] [10] [] t149690 = true := by
  decide +kernel
def t149689 : CertTree := (.advance 8 10 t182682)
theorem t149689_ok : checkTreeNode 11 72 11 [4,3,5,0,1,0,10,6,9,2] [] [] t149689 = true := by
  dsimp only [t149689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182682_ok]
  decide +kernel
def t149688 : CertTree := (.conflictDup 4 6 8 10)
theorem t149688_ok : checkTreeNode 11 72 11 [4,3,5,0,1,10,0,6,9,2] [] [] t149688 = true := by
  decide +kernel
def t149687 : CertTree := (.conflictDup 3 5 8 10)
theorem t149687_ok : checkTreeNode 11 72 11 [4,3,5,10,1,0,0,6,9,2] [] [] t149687 = true := by
  decide +kernel
def t149686 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t149686_ok : checkTreeNode 11 72 11 [4,3,5,0,1,0,0,6,9,2] [10] [] t149686 = true := by
  decide +kernel
def t149685 : CertTree := (.conflictDup 0 3 8 10)
theorem t149685_ok : checkTreeNode 11 72 11 [4,3,5,0,1,0,9,6,10,2] [] [] t149685 = true := by
  decide +kernel
def t149684 : CertTree := (.advance 4 6 t182681)
theorem t149684_ok : checkTreeNode 11 72 11 [4,3,5,0,1,10,9,6,0,2] [] [] t149684 = true := by
  dsimp only [t149684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182681_ok]
  decide +kernel
def t149683 : CertTree := (.conflictDup 2 4 6 8)
theorem t149683_ok : checkTreeNode 11 72 11 [4,3,5,10,1,0,9,6,0,2] [] [] t149683 = true := by
  decide +kernel
def t149682 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t149682_ok : checkTreeNode 11 72 11 [4,3,5,0,1,0,9,6,0,2] [10] [] t149682 = true := by
  decide +kernel
def t149681 : CertTree := (.branch false t182677 [(3,t182678),(6,t182679),(8,t182680)])
theorem t149681_ok : checkTreeNode 11 72 11 [4,3,5,0,1,9,0,6,0,2] [] [] t149681 = true := by
  dsimp only [t149681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182677_ok,t182678_ok,t182679_ok,t182680_ok]
  decide +kernel
def t149680 : CertTree := (.advance 8 10 t182676)
theorem t149680_ok : checkTreeNode 11 72 11 [4,3,5,0,1,0,6,10,9,2] [] [] t149680 = true := by
  dsimp only [t149680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182676_ok]
  decide +kernel
def t149679 : CertTree := (.conflictDup 4 6 8 10)
theorem t149679_ok : checkTreeNode 11 72 11 [4,3,5,0,1,10,6,0,9,2] [] [] t149679 = true := by
  decide +kernel
def t149678 : CertTree := (.conflictDup 3 5 8 10)
theorem t149678_ok : checkTreeNode 11 72 11 [4,3,5,10,1,0,6,0,9,2] [] [] t149678 = true := by
  decide +kernel
def t149677 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t149677_ok : checkTreeNode 11 72 11 [4,3,5,0,1,0,6,0,9,2] [10] [] t149677 = true := by
  decide +kernel
def t149676 : CertTree := (.conflictDup 0 3 8 10)
theorem t149676_ok : checkTreeNode 11 72 11 [4,3,5,0,1,0,6,9,10,2] [] [] t149676 = true := by
  decide +kernel
def t149675 : CertTree := (.advance 4 6 t182675)
theorem t149675_ok : checkTreeNode 11 72 11 [4,3,5,0,1,10,6,9,0,2] [] [] t149675 = true := by
  dsimp only [t149675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182675_ok]
  decide +kernel
def t149674 : CertTree := (.conflictDup 2 4 6 8)
theorem t149674_ok : checkTreeNode 11 72 11 [4,3,5,10,1,0,6,9,0,2] [] [] t149674 = true := by
  decide +kernel
def t149673 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t149673_ok : checkTreeNode 11 72 11 [4,3,5,0,1,0,6,9,0,2] [10] [] t149673 = true := by
  decide +kernel
def t149672 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t149672_ok : checkTreeNode 11 72 11 [3,0,9,0,1,7,5,10,4,2] [] [] t149672 = true := by
  decide +kernel
def t149671 : CertTree := (.dual 9997 [(833,p 0x54a41c520c29051a3082),(1667,p 0x1084)] [])
theorem t149671_ok : checkTreeNode 11 72 11 [3,0,9,10,1,7,5,0,4,2] [] [] t149671 = true := by
  decide +kernel
def t149670 : CertTree := (.conflictDup 0 2 4 7)
theorem t149670_ok : checkTreeNode 11 72 11 [3,10,9,0,1,7,5,0,4,2] [] [] t149670 = true := by
  decide +kernel
def t149669 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t149669_ok : checkTreeNode 11 72 11 [3,0,9,0,1,7,5,0,4,2] [10] [] t149669 = true := by
  decide +kernel
def t149668 : CertTree := (.conflictDup 5 7 7 10)
theorem t149668_ok : checkTreeNode 11 72 11 [3,0,0,7,1,10,5,9,4,2] [] [] t149668 = true := by
  decide +kernel
def t149667 : CertTree := (.conflictDup 2 5 6 9)
theorem t149667_ok : checkTreeNode 11 72 11 [3,0,10,7,1,0,5,9,4,2] [] [] t149667 = true := by
  decide +kernel
def t149666 : CertTree := (.conflictDup 0 2 7 9)
theorem t149666_ok : checkTreeNode 11 72 11 [3,10,0,7,1,0,5,9,4,2] [] [] t149666 = true := by
  decide +kernel
def t149665 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t149665_ok : checkTreeNode 11 72 11 [3,0,0,7,1,0,5,9,4,2] [10] [] t149665 = true := by
  decide +kernel
def t149664 : CertTree := (.branch false t182671 [(1,t182672),(2,t182673),(7,t182674)])
theorem t149664_ok : checkTreeNode 11 72 11 [3,0,0,7,1,9,5,0,4,2] [] [] t149664 = true := by
  dsimp only [t149664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182671_ok,t182672_ok,t182673_ok,t182674_ok]
  decide +kernel
def t149663 : CertTree := (.conflictDup 2 4 7 10)
theorem t149663_ok : checkTreeNode 11 72 11 [3,0,9,7,1,0,5,10,4,2] [] [] t149663 = true := by
  decide +kernel
def t149662 : CertTree := (.conflictDup 2 4 4 7)
theorem t149662_ok : checkTreeNode 11 72 11 [3,0,9,7,1,10,5,0,4,2] [] [] t149662 = true := by
  decide +kernel
def t149661 : CertTree := (.branch false t182668 [(5,t182669),(7,t182670)])
theorem t149661_ok : checkTreeNode 11 72 11 [3,10,9,7,1,0,5,0,4,2] [] [] t149661 = true := by
  dsimp only [t149661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182668_ok,t182669_ok,t182670_ok]
  decide +kernel
def t149660 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t149660_ok : checkTreeNode 11 72 11 [3,0,9,7,1,0,5,0,4,2] [10] [] t149660 = true := by
  decide +kernel
def t149659 : CertTree := (.branch false t182665 [(2,t182666),(5,t182667)])
theorem t149659_ok : checkTreeNode 11 72 11 [3,9,0,7,1,0,5,10,4,2] [] [] t149659 = true := by
  dsimp only [t149659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182665_ok,t182666_ok,t182667_ok]
  decide +kernel
def t149658 : CertTree := (.advance 4 6 t182664)
theorem t149658_ok : checkTreeNode 11 72 11 [3,9,0,7,1,10,5,0,4,2] [] [] t149658 = true := by
  dsimp only [t149658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182664_ok]
  decide +kernel
def t149657 : CertTree := (.branch false t182661 [(5,t182662),(7,t182663)])
theorem t149657_ok : checkTreeNode 11 72 11 [3,9,10,7,1,0,5,0,4,2] [] [] t149657 = true := by
  dsimp only [t149657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182661_ok,t182662_ok,t182663_ok]
  decide +kernel
def t149656 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t149656_ok : checkTreeNode 11 72 11 [3,9,0,7,1,0,5,0,4,2] [10] [] t149656 = true := by
  decide +kernel
def t149655 : CertTree := (.conflictDup 4 7 7 9)
theorem t149655_ok : checkTreeNode 11 72 11 [3,0,7,0,1,8,5,10,4,2] [] [] t149655 = true := by
  decide +kernel
def t149654 : CertTree := (.advance 3 5 t182660)
theorem t149654_ok : checkTreeNode 11 72 11 [3,0,7,10,1,8,5,0,4,2] [] [] t149654 = true := by
  dsimp only [t149654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182660_ok]
  decide +kernel
def t149653 : CertTree := (.conflictDup 0 2 5 7)
theorem t149653_ok : checkTreeNode 11 72 11 [3,10,7,0,1,8,5,0,4,2] [] [] t149653 = true := by
  decide +kernel
def t149652 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t149652_ok : checkTreeNode 11 72 11 [3,0,7,0,1,8,5,0,4,2] [10] [] t149652 = true := by
  decide +kernel
def t149651 : CertTree := (.conflictDup 2 5 7 10)
theorem t149651_ok : checkTreeNode 11 72 11 [3,0,7,8,1,0,5,10,4,2] [] [] t149651 = true := by
  decide +kernel
def t149650 : CertTree := (.conflictDup 2 4 5 7)
theorem t149650_ok : checkTreeNode 11 72 11 [3,0,7,8,1,10,5,0,4,2] [] [] t149650 = true := by
  decide +kernel
def t149649 : CertTree := (.branch false t182657 [(5,t182658),(7,t182659)])
theorem t149649_ok : checkTreeNode 11 72 11 [3,10,7,8,1,0,5,0,4,2] [] [] t149649 = true := by
  dsimp only [t149649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182657_ok,t182658_ok,t182659_ok]
  decide +kernel
def t149648 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t149648_ok : checkTreeNode 11 72 11 [3,0,7,8,1,0,5,0,4,2] [10] [] t149648 = true := by
  decide +kernel
def t149647 : CertTree := (.advance 0 2 t182656)
theorem t149647_ok : checkTreeNode 11 72 11 [3,8,7,9,1,0,5,0,4,2] [] [] t149647 = true := by
  dsimp only [t149647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182656_ok]
  decide +kernel
def t149646 : CertTree := (.branch false t182652 [(2,t182653),(3,t182654),(7,t182655)])
theorem t149646_ok : checkTreeNode 11 72 11 [3,7,0,0,1,8,5,0,4,2] [] [] t149646 = true := by
  dsimp only [t149646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182652_ok,t182653_ok,t182654_ok,t182655_ok]
  decide +kernel
def t149645 : CertTree := (.branch false t182648 [(2,t182649),(5,t182650),(7,t182651)])
theorem t149645_ok : checkTreeNode 11 72 11 [3,7,0,8,1,0,5,0,4,2] [] [] t149645 = true := by
  dsimp only [t149645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182648_ok,t182649_ok,t182650_ok,t182651_ok]
  decide +kernel
def t110502 : CertTree := (.advance 8 10 t149708)
theorem t110502_ok : checkTreeNode 11 72 10 [4,3,0,5,1,0,0,9,8,2] [] [] t110502 = true := by
  dsimp only [t110502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149708_ok]
  decide +kernel
def t110501 : CertTree := (.advance 8 10 t149707)
theorem t110501_ok : checkTreeNode 11 72 10 [4,3,0,5,1,0,9,0,8,2] [] [] t110501 = true := by
  dsimp only [t110501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149707_ok]
  decide +kernel
def t110500 : CertTree := (.conflictDup 4 6 8 10)
theorem t110500_ok : checkTreeNode 11 72 10 [4,3,0,5,1,9,0,0,8,2] [] [] t110500 = true := by
  decide +kernel
def t110499 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t110499_ok : checkTreeNode 11 72 10 [4,3,9,5,1,0,0,0,8,2] [] [] t110499 = true := by
  decide +kernel
def t110498 : CertTree := (.dual 10002 [(370,p 0x5554c8314418834618830c2),(618,p 0x55544731439882c518828c2),(61,p 0x4cf3463143188),(247,p 0x99e318c),(432,p 0x89e318c),(247,p 0x2239ce),(679,p 0x4210)] [])
theorem t110498_ok : checkTreeNode 11 72 10 [4,3,0,5,1,0,0,0,8,2] [9] [] t110498 = true := by
  decide +kernel
def t110497 : CertTree := (.branch false t149703 [(2,t149704),(5,t149705),(6,t149706)])
theorem t110497_ok : checkTreeNode 11 72 10 [4,3,0,5,1,0,0,8,9,2] [] [] t110497 = true := by
  dsimp only [t110497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149703_ok,t149704_ok,t149705_ok,t149706_ok]
  decide +kernel
def t110496 : CertTree := (.branch false t149699 [(2,t149700),(5,t149701),(8,t149702)])
theorem t110496_ok : checkTreeNode 11 72 10 [4,3,0,5,1,0,9,8,0,2] [] [] t110496 = true := by
  dsimp only [t110496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149699_ok,t149700_ok,t149701_ok,t149702_ok]
  decide +kernel
def t110495 : CertTree := (.advance 4 6 t149698)
theorem t110495_ok : checkTreeNode 11 72 10 [4,3,0,5,1,9,0,8,0,2] [] [] t110495 = true := by
  dsimp only [t110495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149698_ok]
  decide +kernel
def t110494 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t110494_ok : checkTreeNode 11 72 10 [4,3,9,5,1,0,0,8,0,2] [] [] t110494 = true := by
  decide +kernel
def t110493 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t110493_ok : checkTreeNode 11 72 10 [4,3,0,5,1,0,0,8,0,2] [9] [] t110493 = true := by
  decide +kernel
def t110492 : CertTree := (.branch false t149694 [(2,t149695),(5,t149696),(7,t149697)])
theorem t110492_ok : checkTreeNode 11 72 10 [4,3,0,5,1,0,8,0,9,2] [] [] t110492 = true := by
  dsimp only [t110492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149694_ok,t149695_ok,t149696_ok,t149697_ok]
  decide +kernel
def t110491 : CertTree := (.branch false t149690 [(2,t149691),(5,t149692),(8,t149693)])
theorem t110491_ok : checkTreeNode 11 72 10 [4,3,0,5,1,0,8,9,0,2] [] [] t110491 = true := by
  dsimp only [t110491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149690_ok,t149691_ok,t149692_ok,t149693_ok]
  decide +kernel
def t110490 : CertTree := (.dual 11 [(1,p 0x5552907108308414420834618828c2),(2,p 0x264210)] [])
theorem t110490_ok : checkTreeNode 11 72 10 [4,3,0,5,1,9,8,0,0,2] [] [] t110490 = true := by
  decide +kernel
def t110489 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t110489_ok : checkTreeNode 11 72 10 [4,3,9,5,1,0,8,0,0,2] [] [] t110489 = true := by
  decide +kernel
def t110488 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t110488_ok : checkTreeNode 11 72 10 [4,3,0,5,1,0,8,0,0,2] [9] [] t110488 = true := by
  decide +kernel
def t110487 : CertTree := (.branch false t149686 [(3,t149687),(5,t149688),(6,t149689)])
theorem t110487_ok : checkTreeNode 11 72 10 [4,3,5,0,1,0,0,6,9,2] [] [] t110487 = true := by
  dsimp only [t110487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149686_ok,t149687_ok,t149688_ok,t149689_ok]
  decide +kernel
def t110486 : CertTree := (.branch false t149682 [(3,t149683),(5,t149684),(8,t149685)])
theorem t110486_ok : checkTreeNode 11 72 10 [4,3,5,0,1,0,9,6,0,2] [] [] t110486 = true := by
  dsimp only [t110486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149682_ok,t149683_ok,t149684_ok,t149685_ok]
  decide +kernel
def t110485 : CertTree := (.advance 4 6 t149681)
theorem t110485_ok : checkTreeNode 11 72 10 [4,3,5,0,1,9,0,6,0,2] [] [] t110485 = true := by
  dsimp only [t110485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149681_ok]
  decide +kernel
def t110484 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t110484_ok : checkTreeNode 11 72 10 [4,3,5,9,1,0,0,6,0,2] [] [] t110484 = true := by
  decide +kernel
def t110483 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t110483_ok : checkTreeNode 11 72 10 [4,3,5,0,1,0,0,6,0,2] [9] [] t110483 = true := by
  decide +kernel
def t110482 : CertTree := (.branch false t149677 [(3,t149678),(5,t149679),(7,t149680)])
theorem t110482_ok : checkTreeNode 11 72 10 [4,3,5,0,1,0,6,0,9,2] [] [] t110482 = true := by
  dsimp only [t110482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149677_ok,t149678_ok,t149679_ok,t149680_ok]
  decide +kernel
def t110481 : CertTree := (.branch false t149673 [(3,t149674),(5,t149675),(8,t149676)])
theorem t110481_ok : checkTreeNode 11 72 10 [4,3,5,0,1,0,6,9,0,2] [] [] t110481 = true := by
  dsimp only [t110481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149673_ok,t149674_ok,t149675_ok,t149676_ok]
  decide +kernel
def t110480 : CertTree := (.dual 2 [(1,p 0x1544841c2908)] [])
theorem t110480_ok : checkTreeNode 11 72 10 [4,3,5,0,1,9,6,0,0,2] [] [] t110480 = true := by
  decide +kernel
def t110479 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t110479_ok : checkTreeNode 11 72 10 [4,3,5,9,1,0,6,0,0,2] [] [] t110479 = true := by
  decide +kernel
def t110478 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t110478_ok : checkTreeNode 11 72 10 [4,3,5,0,1,0,6,0,0,2] [9] [] t110478 = true := by
  decide +kernel
def t110477 : CertTree := (.conflictDup 4 7 7 9)
theorem t110477_ok : checkTreeNode 11 72 10 [3,0,0,0,1,7,5,9,4,2] [] [] t110477 = true := by
  decide +kernel
def t110476 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941079a2882),(1429,p 0xe1084),(2143,p 0x1084)] [])
theorem t110476_ok : checkTreeNode 11 72 10 [3,0,0,9,1,7,5,0,4,2] [] [] t110476 = true := by
  decide +kernel
def t110475 : CertTree := (.branch false t149669 [(1,t149670),(3,t149671),(7,t149672)])
theorem t110475_ok : checkTreeNode 11 72 10 [3,0,9,0,1,7,5,0,4,2] [] [] t110475 = true := by
  dsimp only [t110475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149669_ok,t149670_ok,t149671_ok,t149672_ok]
  decide +kernel
def t110474 : CertTree := (.conflictDup 0 2 5 7)
theorem t110474_ok : checkTreeNode 11 72 10 [3,9,0,0,1,7,5,0,4,2] [] [] t110474 = true := by
  decide +kernel
def t110473 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e6962882),(2,p 0x2a520e21061a5922082),(2,p 0x29081638e1882),(1,p 0x10840a1082)] [])
theorem t110473_ok : checkTreeNode 11 72 10 [3,0,0,0,1,7,5,0,4,2] [9] [] t110473 = true := by
  decide +kernel
def t110472 : CertTree := (.branch false t149665 [(1,t149666),(2,t149667),(5,t149668)])
theorem t110472_ok : checkTreeNode 11 72 10 [3,0,0,7,1,0,5,9,4,2] [] [] t110472 = true := by
  dsimp only [t110472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149665_ok,t149666_ok,t149667_ok,t149668_ok]
  decide +kernel
def t110471 : CertTree := (.advance 4 6 t149664)
theorem t110471_ok : checkTreeNode 11 72 10 [3,0,0,7,1,9,5,0,4,2] [] [] t110471 = true := by
  dsimp only [t110471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149664_ok]
  decide +kernel
def t110470 : CertTree := (.branch false t149660 [(1,t149661),(5,t149662),(7,t149663)])
theorem t110470_ok : checkTreeNode 11 72 10 [3,0,9,7,1,0,5,0,4,2] [] [] t110470 = true := by
  dsimp only [t110470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149660_ok,t149661_ok,t149662_ok,t149663_ok]
  decide +kernel
def t110469 : CertTree := (.branch false t149656 [(2,t149657),(5,t149658),(7,t149659)])
theorem t110469_ok : checkTreeNode 11 72 10 [3,9,0,7,1,0,5,0,4,2] [] [] t110469 = true := by
  dsimp only [t110469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149656_ok,t149657_ok,t149658_ok,t149659_ok]
  decide +kernel
def t110468 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t110468_ok : checkTreeNode 11 72 10 [3,0,0,7,1,0,5,0,4,2] [9] [] t110468 = true := by
  decide +kernel
def t110467 : CertTree := (.branch false t149652 [(1,t149653),(3,t149654),(7,t149655)])
theorem t110467_ok : checkTreeNode 11 72 10 [3,0,7,0,1,8,5,0,4,2] [] [] t110467 = true := by
  dsimp only [t110467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149652_ok,t149653_ok,t149654_ok,t149655_ok]
  decide +kernel
def t110466 : CertTree := (.branch false t149648 [(1,t149649),(5,t149650),(7,t149651)])
theorem t110466_ok : checkTreeNode 11 72 10 [3,0,7,8,1,0,5,0,4,2] [] [] t110466 = true := by
  dsimp only [t110466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149648_ok,t149649_ok,t149650_ok,t149651_ok]
  decide +kernel
def t110465 : CertTree := (.conflictDup 1 3 7 10)
theorem t110465_ok : checkTreeNode 11 72 10 [3,8,7,0,1,0,5,9,4,2] [] [] t110465 = true := by
  decide +kernel
def t110464 : CertTree := (.conflictDup 1 3 4 7)
theorem t110464_ok : checkTreeNode 11 72 10 [3,8,7,0,1,9,5,0,4,2] [] [] t110464 = true := by
  decide +kernel
def t110463 : CertTree := (.advance 3 5 t149647)
theorem t110463_ok : checkTreeNode 11 72 10 [3,8,7,9,1,0,5,0,4,2] [] [] t110463 = true := by
  dsimp only [t110463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149647_ok]
  decide +kernel
def t110462 : CertTree := (.dual 10002 [(1429,p 0xa94838f1cc51a2906),(1428,p 0x42103463142908)] [])
theorem t110462_ok : checkTreeNode 11 72 10 [3,8,7,0,1,0,5,0,4,2] [9] [] t110462 = true := by
  decide +kernel
def t110461 : CertTree := (.conflictDup 5 7 7 10)
theorem t110461_ok : checkTreeNode 11 72 10 [3,7,0,0,1,9,5,8,4,2] [] [] t110461 = true := by
  decide +kernel
def t110460 : CertTree := (.conflictDup 0 2 3 5)
theorem t110460_ok : checkTreeNode 11 72 10 [3,7,0,9,1,0,5,8,4,2] [] [] t110460 = true := by
  decide +kernel
def t110459 : CertTree := (.conflictDup 0 3 6 10)
theorem t110459_ok : checkTreeNode 11 72 10 [3,7,9,0,1,0,5,8,4,2] [] [] t110459 = true := by
  decide +kernel
def t110458 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110458_ok : checkTreeNode 11 72 10 [3,7,0,0,1,0,5,8,4,2] [9] [] t110458 = true := by
  decide +kernel
def t110457 : CertTree := (.advance 0 2 t149646)
theorem t110457_ok : checkTreeNode 11 72 10 [3,7,0,0,1,8,5,0,4,2] [] [] t110457 = true := by
  dsimp only [t110457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149646_ok]
  decide +kernel
def t110456 : CertTree := (.advance 0 2 t149645)
theorem t110456_ok : checkTreeNode 11 72 10 [3,7,0,8,1,0,5,0,4,2] [] [] t110456 = true := by
  dsimp only [t110456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149645_ok]
  decide +kernel
def t110455 : CertTree := (.conflictDup 1 3 7 10)
theorem t110455_ok : checkTreeNode 11 72 10 [3,7,8,0,1,0,5,9,4,2] [] [] t110455 = true := by
  decide +kernel
def t110454 : CertTree := (.conflictDup 1 3 4 7)
theorem t110454_ok : checkTreeNode 11 72 10 [3,7,8,0,1,9,5,0,4,2] [] [] t110454 = true := by
  decide +kernel
def t110453 : CertTree := (.conflictDup 0 2 3 5)
theorem t110453_ok : checkTreeNode 11 72 10 [3,7,8,9,1,0,5,0,4,2] [] [] t110453 = true := by
  decide +kernel
def t110452 : CertTree := (.dual 10002 [(1429,p 0xa94838f1cc51a2906),(1428,p 0x42103463142908)] [])
theorem t110452_ok : checkTreeNode 11 72 10 [3,7,8,0,1,0,5,0,4,2] [9] [] t110452 = true := by
  decide +kernel
def t70779 : CertTree := (.branch false t110498 [(2,t110499),(5,t110500),(6,t110501),(7,t110502)])
theorem t70779_ok : checkTreeNode 11 72 9 [4,3,0,5,1,0,0,0,8,2] [] [] t70779 = true := by
  dsimp only [t70779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110498_ok,t110499_ok,t110500_ok,t110501_ok,t110502_ok]
  decide +kernel
def t70778 : CertTree := (.branch false t110493 [(2,t110494),(5,t110495),(6,t110496),(8,t110497)])
theorem t70778_ok : checkTreeNode 11 72 9 [4,3,0,5,1,0,0,8,0,2] [] [] t70778 = true := by
  dsimp only [t70778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110493_ok,t110494_ok,t110495_ok,t110496_ok,t110497_ok]
  decide +kernel
def t70777 : CertTree := (.branch false t110488 [(2,t110489),(5,t110490),(7,t110491),(8,t110492)])
theorem t70777_ok : checkTreeNode 11 72 9 [4,3,0,5,1,0,8,0,0,2] [] [] t70777 = true := by
  dsimp only [t70777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110488_ok,t110489_ok,t110490_ok,t110491_ok,t110492_ok]
  decide +kernel
def t70776 : CertTree := (.dual 10004 [(667,p 0xaaaa90730839441c834618830c2),(2000,p 0x1544739c18c6),(1333,p 0x9a239ce),(667,p 0x264210)] [])
theorem t70776_ok : checkTreeNode 11 72 9 [4,3,0,5,1,8,0,0,0,2] [] [] t70776 = true := by
  decide +kernel
def t70775 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t70775_ok : checkTreeNode 11 72 9 [4,3,8,5,1,0,0,0,0,2] [] [] t70775 = true := by
  decide +kernel
def t70774 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t70774_ok : checkTreeNode 11 72 9 [4,3,0,5,1,0,0,0,0,2] [8] [] t70774 = true := by
  decide +kernel
def t70773 : CertTree := (.branch false t110483 [(3,t110484),(5,t110485),(6,t110486),(8,t110487)])
theorem t70773_ok : checkTreeNode 11 72 9 [4,3,5,0,1,0,0,6,0,2] [] [] t70773 = true := by
  dsimp only [t70773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110483_ok,t110484_ok,t110485_ok,t110486_ok,t110487_ok]
  decide +kernel
def t70772 : CertTree := (.branch false t110478 [(3,t110479),(5,t110480),(7,t110481),(8,t110482)])
theorem t70772_ok : checkTreeNode 11 72 9 [4,3,5,0,1,0,6,0,0,2] [] [] t70772 = true := by
  dsimp only [t70772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110478_ok,t110479_ok,t110480_ok,t110481_ok,t110482_ok]
  decide +kernel
def t70771 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70771_ok : checkTreeNode 11 72 9 [3,0,7,0,1,0,8,5,4,2] [] [] t70771 = true := by
  decide +kernel
def t70770 : CertTree := (.conflictDup 4 6 7 9)
theorem t70770_ok : checkTreeNode 11 72 9 [3,0,7,0,1,8,0,5,4,2] [] [] t70770 = true := by
  decide +kernel
def t70769 : CertTree := (.conflictDup 3 5 7 9)
theorem t70769_ok : checkTreeNode 11 72 9 [3,0,7,8,1,0,0,5,4,2] [] [] t70769 = true := by
  decide +kernel
def t70768 : CertTree := (.conflictDup 0 2 7 10)
theorem t70768_ok : checkTreeNode 11 72 9 [3,8,7,0,1,0,0,5,4,2] [] [] t70768 = true := by
  decide +kernel
def t70767 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t70767_ok : checkTreeNode 11 72 9 [3,0,7,0,1,0,0,5,4,2] [8] [] t70767 = true := by
  decide +kernel
def t70766 : CertTree := (.conflictDup 5 7 7 10)
theorem t70766_ok : checkTreeNode 11 72 9 [3,0,0,0,1,8,5,7,4,2] [] [] t70766 = true := by
  decide +kernel
def t70765 : CertTree := (.dual 10 [(2,p 0x3c731458e1082),(1,p 0x34631438a1082),(1,p 0x38a1082)] [])
theorem t70765_ok : checkTreeNode 11 72 9 [3,0,0,8,1,0,5,7,4,2] [] [] t70765 = true := by
  decide +kernel
def t70764 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70764_ok : checkTreeNode 11 72 9 [3,0,8,0,1,0,5,7,4,2] [] [] t70764 = true := by
  decide +kernel
def t70763 : CertTree := (.conflictDup 0 2 7 9)
theorem t70763_ok : checkTreeNode 11 72 9 [3,8,0,0,1,0,5,7,4,2] [] [] t70763 = true := by
  decide +kernel
def t70762 : CertTree := (.dual 30 [(1,p 0x1520c51e6962882),(2,p 0x111cc51a5922082),(2,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t70762_ok : checkTreeNode 11 72 9 [3,0,0,0,1,0,5,7,4,2] [8] [] t70762 = true := by
  decide +kernel
def t70761 : CertTree := (.branch false t110473 [(1,t110474),(2,t110475),(3,t110476),(7,t110477)])
theorem t70761_ok : checkTreeNode 11 72 9 [3,0,0,0,1,7,5,0,4,2] [] [] t70761 = true := by
  dsimp only [t70761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110473_ok,t110474_ok,t110475_ok,t110476_ok,t110477_ok]
  decide +kernel
def t70760 : CertTree := (.branch false t110468 [(1,t110469),(2,t110470),(5,t110471),(7,t110472)])
theorem t70760_ok : checkTreeNode 11 72 9 [3,0,0,7,1,0,5,0,4,2] [] [] t70760 = true := by
  dsimp only [t70760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110468_ok,t110469_ok,t110470_ok,t110471_ok,t110472_ok]
  decide +kernel
def t70759 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70759_ok : checkTreeNode 11 72 9 [3,0,7,0,1,0,5,8,4,2] [] [] t70759 = true := by
  decide +kernel
def t70758 : CertTree := (.advance 4 6 t110467)
theorem t70758_ok : checkTreeNode 11 72 9 [3,0,7,0,1,8,5,0,4,2] [] [] t70758 = true := by
  dsimp only [t70758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110467_ok]
  decide +kernel
def t70757 : CertTree := (.advance 3 5 t110466)
theorem t70757_ok : checkTreeNode 11 72 9 [3,0,7,8,1,0,5,0,4,2] [] [] t70757 = true := by
  dsimp only [t70757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110466_ok]
  decide +kernel
def t70756 : CertTree := (.branch false t110462 [(3,t110463),(5,t110464),(7,t110465)])
theorem t70756_ok : checkTreeNode 11 72 9 [3,8,7,0,1,0,5,0,4,2] [] [] t70756 = true := by
  dsimp only [t70756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110462_ok,t110463_ok,t110464_ok,t110465_ok]
  decide +kernel
def t70755 : CertTree := (.dual 10000 [(769,p 0x54a41ca90628f1883162882),(385,p 0x54a41c78e628b14830e1882)] [])
theorem t70755_ok : checkTreeNode 11 72 9 [3,0,7,0,1,0,5,0,4,2] [8] [] t70755 = true := by
  decide +kernel
def t70754 : CertTree := (.branch false t110458 [(2,t110459),(3,t110460),(5,t110461)])
theorem t70754_ok : checkTreeNode 11 72 9 [3,7,0,0,1,0,5,8,4,2] [] [] t70754 = true := by
  dsimp only [t70754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110458_ok,t110459_ok,t110460_ok,t110461_ok]
  decide +kernel
def t70753 : CertTree := (.advance 4 6 t110457)
theorem t70753_ok : checkTreeNode 11 72 9 [3,7,0,0,1,8,5,0,4,2] [] [] t70753 = true := by
  dsimp only [t70753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110457_ok]
  decide +kernel
def t70752 : CertTree := (.advance 3 5 t110456)
theorem t70752_ok : checkTreeNode 11 72 9 [3,7,0,8,1,0,5,0,4,2] [] [] t70752 = true := by
  dsimp only [t70752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110456_ok]
  decide +kernel
def t70751 : CertTree := (.branch false t110452 [(3,t110453),(5,t110454),(7,t110455)])
theorem t70751_ok : checkTreeNode 11 72 9 [3,7,8,0,1,0,5,0,4,2] [] [] t70751 = true := by
  dsimp only [t70751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110452_ok,t110453_ok,t110454_ok,t110455_ok]
  decide +kernel
def t70750 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x54841c78e628b1c318818c2)] [])
theorem t70750_ok : checkTreeNode 11 72 9 [3,7,0,0,1,0,5,0,4,2] [8] [] t70750 = true := by
  decide +kernel
def t38820 : CertTree := (.branch false t70774 [(2,t70775),(5,t70776),(6,t70777),(7,t70778),(8,t70779)])
theorem t38820_ok : checkTreeNode 11 72 8 [4,3,0,5,1,0,0,0,0,2] [] [] t38820 = true := by
  dsimp only [t38820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70774_ok,t70775_ok,t70776_ok,t70777_ok,t70778_ok,t70779_ok]
  decide +kernel
def t38819 : CertTree := (.advance 1 3 t70773)
theorem t38819_ok : checkTreeNode 11 72 8 [4,3,5,0,1,0,0,6,0,2] [] [] t38819 = true := by
  dsimp only [t38819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70773_ok]
  decide +kernel
def t38818 : CertTree := (.advance 1 3 t70772)
theorem t38818_ok : checkTreeNode 11 72 8 [4,3,5,0,1,0,6,0,0,2] [] [] t38818 = true := by
  dsimp only [t38818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70772_ok]
  decide +kernel
def t38817 : CertTree := (.dual 2 [(1,p 0xd18c51638a1082)] [])
theorem t38817_ok : checkTreeNode 11 72 8 [3,0,0,0,1,0,7,5,4,2] [] [] t38817 = true := by
  decide +kernel
def t38816 : CertTree := (.dual 40 [(2,p 0x2a51cc28e51a58e1882),(15,p 0x1ce71638a1082),(1,p 0x739c38a1082),(14,p 0x18c6)] [])
theorem t38816_ok : checkTreeNode 11 72 8 [3,0,0,0,1,7,0,5,4,2] [] [] t38816 = true := by
  decide +kernel
def t38815 : CertTree := (.dual 9 [(1,p 0x2668c628631058e1082),(1,p 0x1134631458a1082),(2,p 0x1134631438a1082)] [])
theorem t38815_ok : checkTreeNode 11 72 8 [3,0,0,7,1,0,0,5,4,2] [] [] t38815 = true := by
  decide +kernel
def t38814 : CertTree := (.branch false t70767 [(1,t70768),(3,t70769),(5,t70770),(6,t70771)])
theorem t38814_ok : checkTreeNode 11 72 8 [3,0,7,0,1,0,0,5,4,2] [] [] t38814 = true := by
  dsimp only [t38814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70767_ok,t70768_ok,t70769_ok,t70770_ok,t70771_ok]
  decide +kernel
def t38813 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t38813_ok : checkTreeNode 11 72 8 [3,7,0,0,1,0,0,5,4,2] [] [] t38813 = true := by
  decide +kernel
def t38812 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t38812_ok : checkTreeNode 11 72 8 [3,0,0,0,1,0,0,5,4,2] [7] [] t38812 = true := by
  decide +kernel
def t38811 : CertTree := (.branch false t70762 [(1,t70763),(2,t70764),(3,t70765),(5,t70766)])
theorem t38811_ok : checkTreeNode 11 72 8 [3,0,0,0,1,0,5,7,4,2] [] [] t38811 = true := by
  dsimp only [t38811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70762_ok,t70763_ok,t70764_ok,t70765_ok,t70766_ok]
  decide +kernel
def t38810 : CertTree := (.advance 4 6 t70761)
theorem t38810_ok : checkTreeNode 11 72 8 [3,0,0,0,1,7,5,0,4,2] [] [] t38810 = true := by
  dsimp only [t38810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70761_ok]
  decide +kernel
def t38809 : CertTree := (.advance 3 5 t70760)
theorem t38809_ok : checkTreeNode 11 72 8 [3,0,0,7,1,0,5,0,4,2] [] [] t38809 = true := by
  dsimp only [t38809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70760_ok]
  decide +kernel
def t38808 : CertTree := (.branch false t70755 [(1,t70756),(3,t70757),(5,t70758),(7,t70759)])
theorem t38808_ok : checkTreeNode 11 72 8 [3,0,7,0,1,0,5,0,4,2] [] [] t38808 = true := by
  dsimp only [t38808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70755_ok,t70756_ok,t70757_ok,t70758_ok,t70759_ok]
  decide +kernel
def t38807 : CertTree := (.branch false t70750 [(2,t70751),(3,t70752),(5,t70753),(7,t70754)])
theorem t38807_ok : checkTreeNode 11 72 8 [3,7,0,0,1,0,5,0,4,2] [] [] t38807 = true := by
  dsimp only [t38807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70750_ok,t70751_ok,t70752_ok,t70753_ok,t70754_ok]
  decide +kernel
def t38806 : CertTree := (.dual 20 [(1,p 0xa94839520c51e6962882),(1,p 0xa9483911cc51a5922082),(1,p 0x14840f18c51638e1882)] [])
theorem t38806_ok : checkTreeNode 11 72 8 [3,0,0,0,1,0,5,0,4,2] [7] [] t38806 = true := by
  decide +kernel
def t18629 : CertTree := (.advance 0 2 t38820)
theorem t18629_ok : checkTreeNode 11 72 7 [4,3,0,5,1,0,0,0,0,2] [] [] t18629 = true := by
  dsimp only [t18629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38820_ok]
  decide +kernel
def t18628 : CertTree := (.conflictDup 1 3 8 10)
theorem t18628_ok : checkTreeNode 11 72 7 [4,3,5,0,1,0,0,0,6,2] [] [] t18628 = true := by
  decide +kernel
def t18627 : CertTree := (.advance 0 2 t38819)
theorem t18627_ok : checkTreeNode 11 72 7 [4,3,5,0,1,0,0,6,0,2] [] [] t18627 = true := by
  dsimp only [t18627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38819_ok]
  decide +kernel
def t18626 : CertTree := (.advance 0 2 t38818)
theorem t18626_ok : checkTreeNode 11 72 7 [4,3,5,0,1,0,6,0,0,2] [] [] t18626 = true := by
  dsimp only [t18626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38818_ok]
  decide +kernel
def t18625 : CertTree := (.conflictDup 0 2 4 6)
theorem t18625_ok : checkTreeNode 11 72 7 [4,3,5,0,1,6,0,0,0,2] [] [] t18625 = true := by
  decide +kernel
def t18624 : CertTree := (.conflictDup 0 2 3 5)
theorem t18624_ok : checkTreeNode 11 72 7 [4,3,5,6,1,0,0,0,0,2] [] [] t18624 = true := by
  decide +kernel
def t18623 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t18623_ok : checkTreeNode 11 72 7 [4,3,5,0,1,0,0,0,0,2] [6] [] t18623 = true := by
  decide +kernel
def t18622 : CertTree := (.branch false t38812 [(1,t38813),(2,t38814),(3,t38815),(5,t38816),(6,t38817)])
theorem t18622_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,0,5,4,2] [] [] t18622 = true := by
  dsimp only [t18622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38812_ok,t38813_ok,t38814_ok,t38815_ok,t38816_ok,t38817_ok]
  decide +kernel
def t18621 : CertTree := (.branch false t38806 [(1,t38807),(2,t38808),(3,t38809),(5,t38810),(7,t38811)])
theorem t18621_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,5,0,4,2] [] [] t18621 = true := by
  dsimp only [t18621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38806_ok,t38807_ok,t38808_ok,t38809_ok,t38810_ok,t38811_ok]
  decide +kernel
def t6780 : CertTree := (.advance 3 5 t18629)
theorem t6780_ok : checkTreeNode 11 72 6 [4,3,0,5,1,0,0,0,0,2] [] [] t6780 = true := by
  dsimp only [t6780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18629_ok]
  decide +kernel
def t6779 : CertTree := (.branch false t18623 [(3,t18624),(5,t18625),(6,t18626),(7,t18627),(8,t18628)])
theorem t6779_ok : checkTreeNode 11 72 6 [4,3,5,0,1,0,0,0,0,2] [] [] t6779 = true := by
  dsimp only [t6779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18623_ok,t18624_ok,t18625_ok,t18626_ok,t18627_ok,t18628_ok]
  decide +kernel
def t6778 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f34518828c2),(2,p 0x2aaaa88e628d2c418820c2),(2,p 0x2aa9e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t6778_ok : checkTreeNode 11 72 6 [4,3,0,0,1,0,0,0,0,2] [5] [] t6778 = true := by
  decide +kernel
def t6777 : CertTree := (.advance 8 10 t18622)
theorem t6777_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,0,5,4,2] [] [] t6777 = true := by
  dsimp only [t6777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18622_ok]
  decide +kernel
def t6776 : CertTree := (.advance 8 10 t18621)
theorem t6776_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,5,0,4,2] [] [] t6776 = true := by
  dsimp only [t6776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18621_ok]
  decide +kernel
end Pure11L72
