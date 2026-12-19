import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229628 : CertTree := (.conflictDup 2 5 7 10)
theorem t229628_ok : checkTreeNode 11 72 17 [4,10,1,8,12,6,7,16,3,2] [] [] t229628 = true := by
  decide +kernel
def t229627 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229627_ok : checkTreeNode 11 72 17 [4,10,1,8,12,6,7,0,3,2] [16] [] t229627 = true := by
  decide +kernel
def t228065 : CertTree := (.conflictDup 5 7 7 10)
theorem t228065_ok : checkTreeNode 11 72 16 [4,8,1,10,7,14,6,15,3,2] [] [] t228065 = true := by
  decide +kernel
def t228064 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228064_ok : checkTreeNode 11 72 16 [4,8,1,10,7,14,6,0,3,2] [15] [] t228064 = true := by
  decide +kernel
def t228063 : CertTree := (.branch false t229627 [(7,t229628)])
theorem t228063_ok : checkTreeNode 11 72 16 [4,10,1,8,12,6,7,0,3,2] [] [] t228063 = true := by
  dsimp only [t228063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229627_ok,t229628_ok]
  decide +kernel
def t225001 : CertTree := (.conflictDup 2 5 7 10)
theorem t225001_ok : checkTreeNode 11 72 15 [4,11,1,8,10,7,6,14,3,2] [] [] t225001 = true := by
  decide +kernel
def t225000 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225000_ok : checkTreeNode 11 72 15 [4,11,1,8,10,7,6,0,3,2] [14] [] t225000 = true := by
  decide +kernel
def t224999 : CertTree := (.conflictDup 1 4 7 10)
theorem t224999_ok : checkTreeNode 11 72 15 [4,8,1,10,7,0,6,14,3,2] [] [] t224999 = true := by
  decide +kernel
def t224998 : CertTree := (.branch false t228064 [(7,t228065)])
theorem t224998_ok : checkTreeNode 11 72 15 [4,8,1,10,7,14,6,0,3,2] [] [] t224998 = true := by
  dsimp only [t224998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228064_ok,t228065_ok]
  decide +kernel
def t224997 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t224997_ok : checkTreeNode 11 72 15 [4,8,1,10,7,0,6,0,3,2] [14] [] t224997 = true := by
  decide +kernel
def t224996 : CertTree := (.advance 0 3 t228063)
theorem t224996_ok : checkTreeNode 11 72 15 [4,10,1,8,12,6,7,0,3,2] [] [] t224996 = true := by
  dsimp only [t224996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228063_ok]
  decide +kernel
def t218185 : CertTree := (.branch false t225000 [(7,t225001)])
theorem t218185_ok : checkTreeNode 11 72 14 [4,11,1,8,10,7,6,0,3,2] [] [] t218185 = true := by
  dsimp only [t218185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225000_ok,t225001_ok]
  decide +kernel
def t218184 : CertTree := (.branch false t224997 [(5,t224998),(7,t224999)])
theorem t218184_ok : checkTreeNode 11 72 14 [4,8,1,10,7,0,6,0,3,2] [] [] t218184 = true := by
  dsimp only [t218184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224997_ok,t224998_ok,t224999_ok]
  decide +kernel
def t218183 : CertTree := (.conflictDup 4 6 6 8)
theorem t218183_ok : checkTreeNode 11 72 14 [4,7,1,0,10,9,6,13,3,2] [] [] t218183 = true := by
  decide +kernel
def t218182 : CertTree := (.conflictDup 0 4 4 7)
theorem t218182_ok : checkTreeNode 11 72 14 [4,7,1,13,10,9,6,0,3,2] [] [] t218182 = true := by
  decide +kernel
def t218181 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t218181_ok : checkTreeNode 11 72 14 [4,7,1,0,10,9,6,0,3,2] [13] [] t218181 = true := by
  decide +kernel
def t218180 : CertTree := (.conflictDup 5 7 7 9)
theorem t218180_ok : checkTreeNode 11 72 14 [4,7,1,0,9,10,6,13,3,2] [] [] t218180 = true := by
  decide +kernel
def t218179 : CertTree := (.conflictDup 0 4 4 7)
theorem t218179_ok : checkTreeNode 11 72 14 [4,7,1,13,9,10,6,0,3,2] [] [] t218179 = true := by
  decide +kernel
def t218178 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t218178_ok : checkTreeNode 11 72 14 [4,7,1,0,9,10,6,0,3,2] [13] [] t218178 = true := by
  decide +kernel
def t218177 : CertTree := (.conflictDup 3 6 6 10)
theorem t218177_ok : checkTreeNode 11 72 14 [4,0,1,8,11,6,13,7,3,2] [] [] t218177 = true := by
  decide +kernel
def t218176 : CertTree := (.conflictDup 0 2 4 6)
theorem t218176_ok : checkTreeNode 11 72 14 [4,13,1,8,11,6,0,7,3,2] [] [] t218176 = true := by
  decide +kernel
def t218175 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t218175_ok : checkTreeNode 11 72 14 [4,0,1,8,11,6,0,7,3,2] [13] [] t218175 = true := by
  decide +kernel
def t218174 : CertTree := (.advance 0 2 t224996)
theorem t218174_ok : checkTreeNode 11 72 14 [4,10,1,8,12,6,7,0,3,2] [] [] t218174 = true := by
  dsimp only [t218174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224996_ok]
  decide +kernel
def t218173 : CertTree := (.conflictDup 4 6 7 9)
theorem t218173_ok : checkTreeNode 11 72 14 [4,7,1,0,10,6,9,13,3,2] [] [] t218173 = true := by
  decide +kernel
def t218172 : CertTree := (.conflictDup 0 4 4 7)
theorem t218172_ok : checkTreeNode 11 72 14 [4,7,1,13,10,6,9,0,3,2] [] [] t218172 = true := by
  decide +kernel
def t218171 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t218171_ok : checkTreeNode 11 72 14 [4,7,1,0,10,6,9,0,3,2] [13] [] t218171 = true := by
  decide +kernel
def t218170 : CertTree := (.conflictDup 5 7 7 9)
theorem t218170_ok : checkTreeNode 11 72 14 [4,7,1,0,9,6,10,13,3,2] [] [] t218170 = true := by
  decide +kernel
def t218169 : CertTree := (.conflictDup 0 4 4 7)
theorem t218169_ok : checkTreeNode 11 72 14 [4,7,1,13,9,6,10,0,3,2] [] [] t218169 = true := by
  decide +kernel
def t218168 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t218168_ok : checkTreeNode 11 72 14 [4,7,1,0,9,6,10,0,3,2] [13] [] t218168 = true := by
  decide +kernel
def t203874 : CertTree := (.advance 5 7 t218185)
theorem t203874_ok : checkTreeNode 11 72 13 [4,11,1,8,10,7,6,0,3,2] [] [] t203874 = true := by
  dsimp only [t203874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218185_ok]
  decide +kernel
def t203873 : CertTree := (.conflictDup 0 3 7 9)
theorem t203873_ok : checkTreeNode 11 72 13 [4,10,1,8,0,7,6,12,3,2] [] [] t203873 = true := by
  decide +kernel
def t203872 : CertTree := (.conflictDup 1 4 4 6)
theorem t203872_ok : checkTreeNode 11 72 13 [4,10,1,8,12,7,6,0,3,2] [] [] t203872 = true := by
  decide +kernel
def t203871 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t203871_ok : checkTreeNode 11 72 13 [4,10,1,8,0,7,6,0,3,2] [12] [] t203871 = true := by
  decide +kernel
def t203870 : CertTree := (.advance 0 3 t218184)
theorem t203870_ok : checkTreeNode 11 72 13 [4,8,1,10,7,0,6,0,3,2] [] [] t203870 = true := by
  dsimp only [t203870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218184_ok]
  decide +kernel
def t203869 : CertTree := (.conflictDup 2 5 7 10)
theorem t203869_ok : checkTreeNode 11 72 13 [4,10,1,7,9,0,6,12,3,2] [] [] t203869 = true := by
  decide +kernel
def t203868 : CertTree := (.conflictDup 1 4 5 7)
theorem t203868_ok : checkTreeNode 11 72 13 [4,10,1,7,9,12,6,0,3,2] [] [] t203868 = true := by
  decide +kernel
def t203867 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t203867_ok : checkTreeNode 11 72 13 [4,10,1,7,9,0,6,0,3,2] [12] [] t203867 = true := by
  decide +kernel
def t203866 : CertTree := (.branch false t218181 [(3,t218182),(7,t218183)])
theorem t203866_ok : checkTreeNode 11 72 13 [4,7,1,0,10,9,6,0,3,2] [] [] t203866 = true := by
  dsimp only [t203866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218181_ok,t218182_ok,t218183_ok]
  decide +kernel
def t203865 : CertTree := (.branch false t218178 [(3,t218179),(7,t218180)])
theorem t203865_ok : checkTreeNode 11 72 13 [4,7,1,0,9,10,6,0,3,2] [] [] t203865 = true := by
  dsimp only [t203865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218178_ok,t218179_ok,t218180_ok]
  decide +kernel
def t203864 : CertTree := (.branch false t218175 [(1,t218176),(6,t218177)])
theorem t203864_ok : checkTreeNode 11 72 13 [4,0,1,8,11,6,0,7,3,2] [] [] t203864 = true := by
  dsimp only [t203864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218175_ok,t218176_ok,t218177_ok]
  decide +kernel
def t203863 : CertTree := (.conflictDup 0 3 7 9)
theorem t203863_ok : checkTreeNode 11 72 13 [4,10,1,8,0,6,7,12,3,2] [] [] t203863 = true := by
  decide +kernel
def t203862 : CertTree := (.advance 5 7 t218174)
theorem t203862_ok : checkTreeNode 11 72 13 [4,10,1,8,12,6,7,0,3,2] [] [] t203862 = true := by
  dsimp only [t203862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218174_ok]
  decide +kernel
def t203861 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t203861_ok : checkTreeNode 11 72 13 [4,10,1,8,0,6,7,0,3,2] [12] [] t203861 = true := by
  decide +kernel
def t203860 : CertTree := (.branch false t218171 [(3,t218172),(7,t218173)])
theorem t203860_ok : checkTreeNode 11 72 13 [4,7,1,0,10,6,9,0,3,2] [] [] t203860 = true := by
  dsimp only [t203860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218171_ok,t218172_ok,t218173_ok]
  decide +kernel
def t203859 : CertTree := (.branch false t218168 [(3,t218169),(7,t218170)])
theorem t203859_ok : checkTreeNode 11 72 13 [4,7,1,0,9,6,10,0,3,2] [] [] t203859 = true := by
  dsimp only [t203859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218168_ok,t218169_ok,t218170_ok]
  decide +kernel
def t178185 : CertTree := (.conflictDup 5 7 7 10)
theorem t178185_ok : checkTreeNode 11 72 12 [2,3,0,1,6,10,11,9,4,8] [] [] t178185 = true := by
  decide +kernel
def t178184 : CertTree := (.conflictDup 2 4 8 10)
theorem t178184_ok : checkTreeNode 11 72 12 [2,3,11,1,6,10,0,9,4,8] [] [] t178184 = true := by
  decide +kernel
def t178183 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t178183_ok : checkTreeNode 11 72 12 [2,3,0,1,6,10,0,9,4,8] [11] [] t178183 = true := by
  decide +kernel
def t178083 : CertTree := (.conflictDup 3 5 6 8)
theorem t178083_ok : checkTreeNode 11 72 12 [4,0,1,9,8,7,6,11,3,2] [] [] t178083 = true := by
  decide +kernel
def t178082 : CertTree := (.conflictDup 1 4 4 7)
theorem t178082_ok : checkTreeNode 11 72 12 [4,11,1,9,8,7,6,0,3,2] [] [] t178082 = true := by
  decide +kernel
def t178081 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t178081_ok : checkTreeNode 11 72 12 [4,0,1,9,8,7,6,0,3,2] [11] [] t178081 = true := by
  decide +kernel
def t178080 : CertTree := (.conflictDup 4 6 6 8)
theorem t178080_ok : checkTreeNode 11 72 12 [4,0,1,8,10,7,6,11,3,2] [] [] t178080 = true := by
  decide +kernel
def t178079 : CertTree := (.advance 1 3 t203874)
theorem t178079_ok : checkTreeNode 11 72 12 [4,11,1,8,10,7,6,0,3,2] [] [] t178079 = true := by
  dsimp only [t178079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203874_ok]
  decide +kernel
def t178078 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t178078_ok : checkTreeNode 11 72 12 [4,0,1,8,10,7,6,0,3,2] [11] [] t178078 = true := by
  decide +kernel
def t178077 : CertTree := (.branch false t203871 [(4,t203872),(7,t203873)])
theorem t178077_ok : checkTreeNode 11 72 12 [4,10,1,8,0,7,6,0,3,2] [] [] t178077 = true := by
  dsimp only [t178077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203871_ok,t203872_ok,t203873_ok]
  decide +kernel
def t178076 : CertTree := (.conflictDup 3 5 7 10)
theorem t178076_ok : checkTreeNode 11 72 12 [4,0,1,9,7,8,6,11,3,2] [] [] t178076 = true := by
  decide +kernel
def t178075 : CertTree := (.conflictDup 1 4 4 7)
theorem t178075_ok : checkTreeNode 11 72 12 [4,11,1,9,7,8,6,0,3,2] [] [] t178075 = true := by
  decide +kernel
def t178074 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t178074_ok : checkTreeNode 11 72 12 [4,0,1,9,7,8,6,0,3,2] [11] [] t178074 = true := by
  decide +kernel
def t178073 : CertTree := (.conflictDup 5 7 7 10)
theorem t178073_ok : checkTreeNode 11 72 12 [4,8,1,0,7,10,6,11,3,2] [] [] t178073 = true := by
  decide +kernel
def t178072 : CertTree := (.conflictDup 0 2 2 4)
theorem t178072_ok : checkTreeNode 11 72 12 [4,8,1,11,7,10,6,0,3,2] [] [] t178072 = true := by
  decide +kernel
def t178071 : CertTree := (.dual 3 [(1,p 0x2908162106)] [])
theorem t178071_ok : checkTreeNode 11 72 12 [4,8,1,0,7,10,6,0,3,2] [11] [] t178071 = true := by
  decide +kernel
def t178070 : CertTree := (.advance 0 2 t203870)
theorem t178070_ok : checkTreeNode 11 72 12 [4,8,1,10,7,0,6,0,3,2] [] [] t178070 = true := by
  dsimp only [t178070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203870_ok]
  decide +kernel
def t178069 : CertTree := (.conflictDup 3 5 6 8)
theorem t178069_ok : checkTreeNode 11 72 12 [4,0,1,7,10,9,6,11,3,2] [] [] t178069 = true := by
  decide +kernel
def t178068 : CertTree := (.conflictDup 0 2 5 7)
theorem t178068_ok : checkTreeNode 11 72 12 [4,11,1,7,10,9,6,0,3,2] [] [] t178068 = true := by
  decide +kernel
def t178067 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t178067_ok : checkTreeNode 11 72 12 [4,0,1,7,10,9,6,0,3,2] [11] [] t178067 = true := by
  decide +kernel
def t178066 : CertTree := (.branch false t203867 [(5,t203868),(7,t203869)])
theorem t178066_ok : checkTreeNode 11 72 12 [4,10,1,7,9,0,6,0,3,2] [] [] t178066 = true := by
  dsimp only [t178066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203867_ok,t203868_ok,t203869_ok]
  decide +kernel
def t178065 : CertTree := (.conflictDup 0 3 7 9)
theorem t178065_ok : checkTreeNode 11 72 12 [4,9,1,7,0,0,6,11,3,2] [] [] t178065 = true := by
  decide +kernel
def t178064 : CertTree := (.conflictDup 1 4 5 7)
theorem t178064_ok : checkTreeNode 11 72 12 [4,9,1,7,0,11,6,0,3,2] [] [] t178064 = true := by
  decide +kernel
def t178063 : CertTree := (.dual 5 [(1,p 0x1525071e318a)] [])
theorem t178063_ok : checkTreeNode 11 72 12 [4,9,1,7,11,0,6,0,3,2] [] [] t178063 = true := by
  decide +kernel
def t178062 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t178062_ok : checkTreeNode 11 72 12 [4,9,1,7,0,0,6,0,3,2] [11] [] t178062 = true := by
  decide +kernel
def t178061 : CertTree := (.advance 0 3 t203866)
theorem t178061_ok : checkTreeNode 11 72 12 [4,7,1,0,10,9,6,0,3,2] [] [] t178061 = true := by
  dsimp only [t178061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203866_ok]
  decide +kernel
def t178060 : CertTree := (.advance 0 3 t203865)
theorem t178060_ok : checkTreeNode 11 72 12 [4,7,1,0,9,10,6,0,3,2] [] [] t178060 = true := by
  dsimp only [t178060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203865_ok]
  decide +kernel
def t178059 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t178059_ok : checkTreeNode 11 72 12 [4,0,1,8,0,6,11,7,3,2] [] [] t178059 = true := by
  decide +kernel
def t178058 : CertTree := (.advance 7 10 t203864)
theorem t178058_ok : checkTreeNode 11 72 12 [4,0,1,8,11,6,0,7,3,2] [] [] t178058 = true := by
  dsimp only [t178058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203864_ok]
  decide +kernel
def t178057 : CertTree := (.conflictDup 1 3 7 10)
theorem t178057_ok : checkTreeNode 11 72 12 [4,11,1,8,0,6,0,7,3,2] [] [] t178057 = true := by
  decide +kernel
def t178056 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t178056_ok : checkTreeNode 11 72 12 [4,0,1,8,0,6,0,7,3,2] [11] [] t178056 = true := by
  decide +kernel
def t178055 : CertTree := (.conflictDup 4 6 7 9)
theorem t178055_ok : checkTreeNode 11 72 12 [4,0,1,9,8,6,7,11,3,2] [] [] t178055 = true := by
  decide +kernel
def t178054 : CertTree := (.conflictDup 1 4 4 7)
theorem t178054_ok : checkTreeNode 11 72 12 [4,11,1,9,8,6,7,0,3,2] [] [] t178054 = true := by
  decide +kernel
def t178053 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t178053_ok : checkTreeNode 11 72 12 [4,0,1,9,8,6,7,0,3,2] [11] [] t178053 = true := by
  decide +kernel
def t178052 : CertTree := (.conflictDup 4 6 7 10)
theorem t178052_ok : checkTreeNode 11 72 12 [4,0,1,8,10,6,7,11,3,2] [] [] t178052 = true := by
  decide +kernel
def t178051 : CertTree := (.conflictDup 0 3 4 6)
theorem t178051_ok : checkTreeNode 11 72 12 [4,11,1,8,10,6,7,0,3,2] [] [] t178051 = true := by
  decide +kernel
def t178050 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t178050_ok : checkTreeNode 11 72 12 [4,0,1,8,10,6,7,0,3,2] [11] [] t178050 = true := by
  decide +kernel
def t178049 : CertTree := (.branch false t203861 [(4,t203862),(7,t203863)])
theorem t178049_ok : checkTreeNode 11 72 12 [4,10,1,8,0,6,7,0,3,2] [] [] t178049 = true := by
  dsimp only [t178049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203861_ok,t203862_ok,t203863_ok]
  decide +kernel
def t178048 : CertTree := (.conflictDup 3 5 7 10)
theorem t178048_ok : checkTreeNode 11 72 12 [4,0,1,9,7,6,8,11,3,2] [] [] t178048 = true := by
  decide +kernel
def t178047 : CertTree := (.conflictDup 1 4 4 7)
theorem t178047_ok : checkTreeNode 11 72 12 [4,11,1,9,7,6,8,0,3,2] [] [] t178047 = true := by
  decide +kernel
def t178046 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t178046_ok : checkTreeNode 11 72 12 [4,0,1,9,7,6,8,0,3,2] [11] [] t178046 = true := by
  decide +kernel
def t178045 : CertTree := (.conflictDup 3 6 6 10)
theorem t178045_ok : checkTreeNode 11 72 12 [4,0,1,7,11,6,10,9,3,2] [] [] t178045 = true := by
  decide +kernel
def t178044 : CertTree := (.conflictDup 1 3 7 9)
theorem t178044_ok : checkTreeNode 11 72 12 [4,11,1,7,0,6,10,9,3,2] [] [] t178044 = true := by
  decide +kernel
def t178043 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t178043_ok : checkTreeNode 11 72 12 [4,0,1,7,0,6,10,9,3,2] [11] [] t178043 = true := by
  decide +kernel
def t178042 : CertTree := (.conflictDup 3 6 6 9)
theorem t178042_ok : checkTreeNode 11 72 12 [4,0,1,7,10,6,11,9,3,2] [] [] t178042 = true := by
  decide +kernel
def t178041 : CertTree := (.conflictDup 1 3 7 9)
theorem t178041_ok : checkTreeNode 11 72 12 [4,11,1,7,10,6,0,9,3,2] [] [] t178041 = true := by
  decide +kernel
def t178040 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t178040_ok : checkTreeNode 11 72 12 [4,0,1,7,10,6,0,9,3,2] [11] [] t178040 = true := by
  decide +kernel
def t178039 : CertTree := (.conflictDup 4 6 7 10)
theorem t178039_ok : checkTreeNode 11 72 12 [4,0,1,7,10,6,9,11,3,2] [] [] t178039 = true := by
  decide +kernel
def t178038 : CertTree := (.conflictDup 0 2 5 7)
theorem t178038_ok : checkTreeNode 11 72 12 [4,11,1,7,10,6,9,0,3,2] [] [] t178038 = true := by
  decide +kernel
def t178037 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t178037_ok : checkTreeNode 11 72 12 [4,0,1,7,10,6,9,0,3,2] [11] [] t178037 = true := by
  decide +kernel
def t178036 : CertTree := (.advance 0 3 t203860)
theorem t178036_ok : checkTreeNode 11 72 12 [4,7,1,0,10,6,9,0,3,2] [] [] t178036 = true := by
  dsimp only [t178036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203860_ok]
  decide +kernel
def t178035 : CertTree := (.advance 0 3 t203859)
theorem t178035_ok : checkTreeNode 11 72 12 [4,7,1,0,9,6,10,0,3,2] [] [] t178035 = true := by
  dsimp only [t178035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203859_ok]
  decide +kernel
def t144291 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t144291_ok : checkTreeNode 11 72 11 [2,3,0,1,6,0,10,9,4,8] [] [] t144291 = true := by
  decide +kernel
def t144290 : CertTree := (.branch false t178183 [(2,t178184),(6,t178185)])
theorem t144290_ok : checkTreeNode 11 72 11 [2,3,0,1,6,10,0,9,4,8] [] [] t144290 = true := by
  dsimp only [t144290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178183_ok,t178184_ok,t178185_ok]
  decide +kernel
def t144289 : CertTree := (.conflictDup 1 3 7 9)
theorem t144289_ok : checkTreeNode 11 72 11 [2,3,10,1,6,0,0,9,4,8] [] [] t144289 = true := by
  decide +kernel
def t144288 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t144288_ok : checkTreeNode 11 72 11 [2,3,0,1,6,0,0,9,4,8] [10] [] t144288 = true := by
  decide +kernel
def t144132 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t144132_ok : checkTreeNode 11 72 11 [4,0,1,0,8,7,10,6,3,2] [] [] t144132 = true := by
  decide +kernel
def t144131 : CertTree := (.conflictDup 2 4 7 10)
theorem t144131_ok : checkTreeNode 11 72 11 [4,0,1,10,8,7,0,6,3,2] [] [] t144131 = true := by
  decide +kernel
def t144130 : CertTree := (.conflictDup 1 3 7 10)
theorem t144130_ok : checkTreeNode 11 72 11 [4,10,1,0,8,7,0,6,3,2] [] [] t144130 = true := by
  decide +kernel
def t144129 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t144129_ok : checkTreeNode 11 72 11 [4,0,1,0,8,7,0,6,3,2] [10] [] t144129 = true := by
  decide +kernel
def t144128 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t144128_ok : checkTreeNode 11 72 11 [4,0,1,0,7,8,10,6,3,2] [] [] t144128 = true := by
  decide +kernel
def t144127 : CertTree := (.conflictDup 2 4 7 10)
theorem t144127_ok : checkTreeNode 11 72 11 [4,0,1,10,7,8,0,6,3,2] [] [] t144127 = true := by
  decide +kernel
def t144126 : CertTree := (.conflictDup 1 3 7 10)
theorem t144126_ok : checkTreeNode 11 72 11 [4,10,1,0,7,8,0,6,3,2] [] [] t144126 = true := by
  decide +kernel
def t144125 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t144125_ok : checkTreeNode 11 72 11 [4,0,1,0,7,8,0,6,3,2] [10] [] t144125 = true := by
  decide +kernel
def t144124 : CertTree := (.branch false t178081 [(1,t178082),(7,t178083)])
theorem t144124_ok : checkTreeNode 11 72 11 [4,0,1,9,8,7,6,0,3,2] [] [] t144124 = true := by
  dsimp only [t144124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178081_ok,t178082_ok,t178083_ok]
  decide +kernel
def t144123 : CertTree := (.conflictDup 5 7 7 9)
theorem t144123_ok : checkTreeNode 11 72 11 [4,0,1,8,0,7,6,10,3,2] [] [] t144123 = true := by
  decide +kernel
def t144122 : CertTree := (.branch false t178078 [(1,t178079),(7,t178080)])
theorem t144122_ok : checkTreeNode 11 72 11 [4,0,1,8,10,7,6,0,3,2] [] [] t144122 = true := by
  dsimp only [t144122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178078_ok,t178079_ok,t178080_ok]
  decide +kernel
def t144121 : CertTree := (.advance 1 3 t178077)
theorem t144121_ok : checkTreeNode 11 72 11 [4,10,1,8,0,7,6,0,3,2] [] [] t144121 = true := by
  dsimp only [t144121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178077_ok]
  decide +kernel
def t144120 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144120_ok : checkTreeNode 11 72 11 [4,0,1,8,0,7,6,0,3,2] [10] [] t144120 = true := by
  decide +kernel
def t144119 : CertTree := (.branch false t178074 [(1,t178075),(7,t178076)])
theorem t144119_ok : checkTreeNode 11 72 11 [4,0,1,9,7,8,6,0,3,2] [] [] t144119 = true := by
  dsimp only [t144119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178074_ok,t178075_ok,t178076_ok]
  decide +kernel
def t144118 : CertTree := (.conflictDup 3 5 7 10)
theorem t144118_ok : checkTreeNode 11 72 11 [4,0,1,8,7,0,6,10,3,2] [] [] t144118 = true := by
  decide +kernel
def t144117 : CertTree := (.conflictDup 2 5 5 7)
theorem t144117_ok : checkTreeNode 11 72 11 [4,0,1,8,7,10,6,0,3,2] [] [] t144117 = true := by
  decide +kernel
def t144116 : CertTree := (.conflictDup 0 3 3 5)
theorem t144116_ok : checkTreeNode 11 72 11 [4,10,1,8,7,0,6,0,3,2] [] [] t144116 = true := by
  decide +kernel
def t144115 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t144115_ok : checkTreeNode 11 72 11 [4,0,1,8,7,0,6,0,3,2] [10] [] t144115 = true := by
  decide +kernel
def t144114 : CertTree := (.conflictDup 0 3 7 9)
theorem t144114_ok : checkTreeNode 11 72 11 [4,8,1,0,7,0,6,10,3,2] [] [] t144114 = true := by
  decide +kernel
def t144113 : CertTree := (.branch false t178071 [(3,t178072),(7,t178073)])
theorem t144113_ok : checkTreeNode 11 72 11 [4,8,1,0,7,10,6,0,3,2] [] [] t144113 = true := by
  dsimp only [t144113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178071_ok,t178072_ok,t178073_ok]
  decide +kernel
def t144112 : CertTree := (.advance 2 4 t178070)
theorem t144112_ok : checkTreeNode 11 72 11 [4,8,1,10,7,0,6,0,3,2] [] [] t144112 = true := by
  dsimp only [t144112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178070_ok]
  decide +kernel
def t144111 : CertTree := (.dual 3 [(1,p 0x14840f18c5162106)] [])
theorem t144111_ok : checkTreeNode 11 72 11 [4,8,1,0,7,0,6,0,3,2] [10] [] t144111 = true := by
  decide +kernel
def t144110 : CertTree := (.conflictDup 5 7 7 10)
theorem t144110_ok : checkTreeNode 11 72 11 [4,0,1,7,0,9,6,10,3,2] [] [] t144110 = true := by
  decide +kernel
def t144109 : CertTree := (.branch false t178067 [(1,t178068),(7,t178069)])
theorem t144109_ok : checkTreeNode 11 72 11 [4,0,1,7,10,9,6,0,3,2] [] [] t144109 = true := by
  dsimp only [t144109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178067_ok,t178068_ok,t178069_ok]
  decide +kernel
def t144108 : CertTree := (.conflictDup 0 3 5 7)
theorem t144108_ok : checkTreeNode 11 72 11 [4,10,1,7,0,9,6,0,3,2] [] [] t144108 = true := by
  decide +kernel
def t144107 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144107_ok : checkTreeNode 11 72 11 [4,0,1,7,0,9,6,0,3,2] [10] [] t144107 = true := by
  decide +kernel
def t144106 : CertTree := (.conflictDup 3 5 6 8)
theorem t144106_ok : checkTreeNode 11 72 11 [4,0,1,7,9,0,6,10,3,2] [] [] t144106 = true := by
  decide +kernel
def t144105 : CertTree := (.conflictDup 3 5 5 7)
theorem t144105_ok : checkTreeNode 11 72 11 [4,0,1,7,9,10,6,0,3,2] [] [] t144105 = true := by
  decide +kernel
def t144104 : CertTree := (.advance 1 3 t178066)
theorem t144104_ok : checkTreeNode 11 72 11 [4,10,1,7,9,0,6,0,3,2] [] [] t144104 = true := by
  dsimp only [t144104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178066_ok]
  decide +kernel
def t144103 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t144103_ok : checkTreeNode 11 72 11 [4,0,1,7,9,0,6,0,3,2] [10] [] t144103 = true := by
  decide +kernel
def t144102 : CertTree := (.branch false t178062 [(4,t178063),(5,t178064),(7,t178065)])
theorem t144102_ok : checkTreeNode 11 72 11 [4,9,1,7,0,0,6,0,3,2] [] [] t144102 = true := by
  dsimp only [t144102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178062_ok,t178063_ok,t178064_ok,t178065_ok]
  decide +kernel
def t144101 : CertTree := (.conflictDup 5 7 7 10)
theorem t144101_ok : checkTreeNode 11 72 11 [4,7,1,0,0,9,6,10,3,2] [] [] t144101 = true := by
  decide +kernel
def t144100 : CertTree := (.advance 0 2 t178061)
theorem t144100_ok : checkTreeNode 11 72 11 [4,7,1,0,10,9,6,0,3,2] [] [] t144100 = true := by
  dsimp only [t144100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178061_ok]
  decide +kernel
def t144099 : CertTree := (.conflictDup 0 2 2 4)
theorem t144099_ok : checkTreeNode 11 72 11 [4,7,1,10,0,9,6,0,3,2] [] [] t144099 = true := by
  decide +kernel
def t144098 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t144098_ok : checkTreeNode 11 72 11 [4,7,1,0,0,9,6,0,3,2] [10] [] t144098 = true := by
  decide +kernel
def t144097 : CertTree := (.dual 2 [(1,p 0x18c6122106),(1,p 0x318c)] [])
theorem t144097_ok : checkTreeNode 11 72 11 [4,7,1,0,9,0,6,10,3,2] [] [] t144097 = true := by
  decide +kernel
def t144096 : CertTree := (.advance 0 2 t178060)
theorem t144096_ok : checkTreeNode 11 72 11 [4,7,1,0,9,10,6,0,3,2] [] [] t144096 = true := by
  dsimp only [t144096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178060_ok]
  decide +kernel
def t144095 : CertTree := (.conflictDup 0 2 2 4)
theorem t144095_ok : checkTreeNode 11 72 11 [4,7,1,10,9,0,6,0,3,2] [] [] t144095 = true := by
  decide +kernel
def t144094 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t144094_ok : checkTreeNode 11 72 11 [4,7,1,0,9,0,6,0,3,2] [10] [] t144094 = true := by
  decide +kernel
def t144093 : CertTree := (.branch false t178056 [(1,t178057),(4,t178058),(6,t178059)])
theorem t144093_ok : checkTreeNode 11 72 11 [4,0,1,8,0,6,0,7,3,2] [] [] t144093 = true := by
  dsimp only [t144093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178056_ok,t178057_ok,t178058_ok,t178059_ok]
  decide +kernel
def t144092 : CertTree := (.branch false t178053 [(1,t178054),(7,t178055)])
theorem t144092_ok : checkTreeNode 11 72 11 [4,0,1,9,8,6,7,0,3,2] [] [] t144092 = true := by
  dsimp only [t144092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178053_ok,t178054_ok,t178055_ok]
  decide +kernel
def t144091 : CertTree := (.conflictDup 5 7 7 9)
theorem t144091_ok : checkTreeNode 11 72 11 [4,0,1,8,0,6,7,10,3,2] [] [] t144091 = true := by
  decide +kernel
def t144090 : CertTree := (.branch false t178050 [(1,t178051),(7,t178052)])
theorem t144090_ok : checkTreeNode 11 72 11 [4,0,1,8,10,6,7,0,3,2] [] [] t144090 = true := by
  dsimp only [t144090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178050_ok,t178051_ok,t178052_ok]
  decide +kernel
def t144089 : CertTree := (.advance 1 3 t178049)
theorem t144089_ok : checkTreeNode 11 72 11 [4,10,1,8,0,6,7,0,3,2] [] [] t144089 = true := by
  dsimp only [t144089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178049_ok]
  decide +kernel
def t144088 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144088_ok : checkTreeNode 11 72 11 [4,0,1,8,0,6,7,0,3,2] [10] [] t144088 = true := by
  decide +kernel
def t144087 : CertTree := (.branch false t178046 [(1,t178047),(7,t178048)])
theorem t144087_ok : checkTreeNode 11 72 11 [4,0,1,9,7,6,8,0,3,2] [] [] t144087 = true := by
  dsimp only [t144087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178046_ok,t178047_ok,t178048_ok]
  decide +kernel
def t144086 : CertTree := (.conflictDup 3 5 7 10)
theorem t144086_ok : checkTreeNode 11 72 11 [4,0,1,8,7,6,0,10,3,2] [] [] t144086 = true := by
  decide +kernel
def t144085 : CertTree := (.conflictDup 2 5 5 7)
theorem t144085_ok : checkTreeNode 11 72 11 [4,0,1,8,7,6,10,0,3,2] [] [] t144085 = true := by
  decide +kernel
def t144084 : CertTree := (.conflictDup 0 3 3 5)
theorem t144084_ok : checkTreeNode 11 72 11 [4,10,1,8,7,6,0,0,3,2] [] [] t144084 = true := by
  decide +kernel
def t144083 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t144083_ok : checkTreeNode 11 72 11 [4,0,1,8,7,6,0,0,3,2] [10] [] t144083 = true := by
  decide +kernel
def t144082 : CertTree := (.branch false t178043 [(1,t178044),(4,t178045)])
theorem t144082_ok : checkTreeNode 11 72 11 [4,0,1,7,0,6,10,9,3,2] [] [] t144082 = true := by
  dsimp only [t144082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178043_ok,t178044_ok,t178045_ok]
  decide +kernel
def t144081 : CertTree := (.branch false t178040 [(1,t178041),(6,t178042)])
theorem t144081_ok : checkTreeNode 11 72 11 [4,0,1,7,10,6,0,9,3,2] [] [] t144081 = true := by
  dsimp only [t144081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178040_ok,t178041_ok,t178042_ok]
  decide +kernel
def t144080 : CertTree := (.conflictDup 0 2 7 10)
theorem t144080_ok : checkTreeNode 11 72 11 [4,10,1,7,0,6,0,9,3,2] [] [] t144080 = true := by
  decide +kernel
def t144079 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t144079_ok : checkTreeNode 11 72 11 [4,0,1,7,0,6,0,9,3,2] [10] [] t144079 = true := by
  decide +kernel
def t144078 : CertTree := (.conflictDup 5 7 7 10)
theorem t144078_ok : checkTreeNode 11 72 11 [4,0,1,7,0,6,9,10,3,2] [] [] t144078 = true := by
  decide +kernel
def t144077 : CertTree := (.branch false t178037 [(1,t178038),(7,t178039)])
theorem t144077_ok : checkTreeNode 11 72 11 [4,0,1,7,10,6,9,0,3,2] [] [] t144077 = true := by
  dsimp only [t144077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178037_ok,t178038_ok,t178039_ok]
  decide +kernel
def t144076 : CertTree := (.conflictDup 0 3 5 7)
theorem t144076_ok : checkTreeNode 11 72 11 [4,10,1,7,0,6,9,0,3,2] [] [] t144076 = true := by
  decide +kernel
def t144075 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144075_ok : checkTreeNode 11 72 11 [4,0,1,7,0,6,9,0,3,2] [10] [] t144075 = true := by
  decide +kernel
def t144074 : CertTree := (.conflictDup 4 6 7 10)
theorem t144074_ok : checkTreeNode 11 72 11 [4,0,1,7,9,6,0,10,3,2] [] [] t144074 = true := by
  decide +kernel
def t144073 : CertTree := (.conflictDup 3 5 5 7)
theorem t144073_ok : checkTreeNode 11 72 11 [4,0,1,7,9,6,10,0,3,2] [] [] t144073 = true := by
  decide +kernel
def t144072 : CertTree := (.conflictDup 0 3 4 6)
theorem t144072_ok : checkTreeNode 11 72 11 [4,10,1,7,9,6,0,0,3,2] [] [] t144072 = true := by
  decide +kernel
def t144071 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t144071_ok : checkTreeNode 11 72 11 [4,0,1,7,9,6,0,0,3,2] [10] [] t144071 = true := by
  decide +kernel
def t144070 : CertTree := (.conflictDup 5 7 7 10)
theorem t144070_ok : checkTreeNode 11 72 11 [4,7,1,0,0,6,9,10,3,2] [] [] t144070 = true := by
  decide +kernel
def t144069 : CertTree := (.advance 0 2 t178036)
theorem t144069_ok : checkTreeNode 11 72 11 [4,7,1,0,10,6,9,0,3,2] [] [] t144069 = true := by
  dsimp only [t144069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178036_ok]
  decide +kernel
def t144068 : CertTree := (.conflictDup 0 2 2 4)
theorem t144068_ok : checkTreeNode 11 72 11 [4,7,1,10,0,6,9,0,3,2] [] [] t144068 = true := by
  decide +kernel
def t144067 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t144067_ok : checkTreeNode 11 72 11 [4,7,1,0,0,6,9,0,3,2] [10] [] t144067 = true := by
  decide +kernel
def t144066 : CertTree := (.conflictDup 4 6 7 10)
theorem t144066_ok : checkTreeNode 11 72 11 [4,7,1,0,9,6,0,10,3,2] [] [] t144066 = true := by
  decide +kernel
def t144065 : CertTree := (.advance 0 2 t178035)
theorem t144065_ok : checkTreeNode 11 72 11 [4,7,1,0,9,6,10,0,3,2] [] [] t144065 = true := by
  dsimp only [t144065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178035_ok]
  decide +kernel
def t144064 : CertTree := (.conflictDup 0 2 2 4)
theorem t144064_ok : checkTreeNode 11 72 11 [4,7,1,10,9,6,0,0,3,2] [] [] t144064 = true := by
  decide +kernel
def t144063 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t144063_ok : checkTreeNode 11 72 11 [4,7,1,0,9,6,0,0,3,2] [10] [] t144063 = true := by
  decide +kernel
def t104969 : CertTree := (.branch false t144288 [(2,t144289),(5,t144290),(6,t144291)])
theorem t104969_ok : checkTreeNode 11 72 10 [2,3,0,1,6,0,0,9,4,8] [] [] t104969 = true := by
  dsimp only [t104969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144288_ok,t144289_ok,t144290_ok,t144291_ok]
  decide +kernel
def t104968 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t104968_ok : checkTreeNode 11 72 10 [2,3,0,1,6,0,9,0,4,8] [] [] t104968 = true := by
  decide +kernel
def t104967 : CertTree := (.dual 9 [(1,p 0x2a990730739439c82c518828c2),(2,p 0x2239ce)] [])
theorem t104967_ok : checkTreeNode 11 72 10 [2,3,0,1,6,9,0,0,4,8] [] [] t104967 = true := by
  decide +kernel
def t104966 : CertTree := (.conflictDup 1 3 8 10)
theorem t104966_ok : checkTreeNode 11 72 10 [2,3,9,1,6,0,0,0,4,8] [] [] t104966 = true := by
  decide +kernel
def t104965 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t104965_ok : checkTreeNode 11 72 10 [2,3,0,1,6,0,0,0,4,8] [9] [] t104965 = true := by
  decide +kernel
def t104714 : CertTree := (.branch false t144129 [(1,t144130),(3,t144131),(6,t144132)])
theorem t104714_ok : checkTreeNode 11 72 10 [4,0,1,0,8,7,0,6,3,2] [] [] t104714 = true := by
  dsimp only [t104714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144129_ok,t144130_ok,t144131_ok,t144132_ok]
  decide +kernel
def t104713 : CertTree := (.branch false t144125 [(1,t144126),(3,t144127),(6,t144128)])
theorem t104713_ok : checkTreeNode 11 72 10 [4,0,1,0,7,8,0,6,3,2] [] [] t104713 = true := by
  dsimp only [t104713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144125_ok,t144126_ok,t144127_ok,t144128_ok]
  decide +kernel
def t104712 : CertTree := (.conflictDup 4 6 6 8)
theorem t104712_ok : checkTreeNode 11 72 10 [4,0,1,0,8,7,6,9,3,2] [] [] t104712 = true := by
  decide +kernel
def t104711 : CertTree := (.advance 2 4 t144124)
theorem t104711_ok : checkTreeNode 11 72 10 [4,0,1,9,8,7,6,0,3,2] [] [] t104711 = true := by
  dsimp only [t104711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144124_ok]
  decide +kernel
def t104710 : CertTree := (.conflictDup 0 2 5 7)
theorem t104710_ok : checkTreeNode 11 72 10 [4,9,1,0,8,7,6,0,3,2] [] [] t104710 = true := by
  decide +kernel
def t104709 : CertTree := (.dual 11 [(1,p 0x2a520e290612828f1c83162082)] [])
theorem t104709_ok : checkTreeNode 11 72 10 [4,0,1,0,8,7,6,0,3,2] [9] [] t104709 = true := by
  decide +kernel
def t104708 : CertTree := (.branch false t144120 [(1,t144121),(4,t144122),(7,t144123)])
theorem t104708_ok : checkTreeNode 11 72 10 [4,0,1,8,0,7,6,0,3,2] [] [] t104708 = true := by
  dsimp only [t104708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144120_ok,t144121_ok,t144122_ok,t144123_ok]
  decide +kernel
def t104707 : CertTree := (.conflictDup 5 7 7 10)
theorem t104707_ok : checkTreeNode 11 72 10 [4,0,1,0,7,8,6,9,3,2] [] [] t104707 = true := by
  decide +kernel
def t104706 : CertTree := (.advance 2 4 t144119)
theorem t104706_ok : checkTreeNode 11 72 10 [4,0,1,9,7,8,6,0,3,2] [] [] t104706 = true := by
  dsimp only [t104706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144119_ok]
  decide +kernel
def t104705 : CertTree := (.conflictDup 0 3 5 7)
theorem t104705_ok : checkTreeNode 11 72 10 [4,9,1,0,7,8,6,0,3,2] [] [] t104705 = true := by
  decide +kernel
def t104704 : CertTree := (.dual 11 [(1,p 0x2a520e290612828f1c83162082)] [])
theorem t104704_ok : checkTreeNode 11 72 10 [4,0,1,0,7,8,6,0,3,2] [9] [] t104704 = true := by
  decide +kernel
def t104703 : CertTree := (.branch false t144115 [(1,t144116),(5,t144117),(7,t144118)])
theorem t104703_ok : checkTreeNode 11 72 10 [4,0,1,8,7,0,6,0,3,2] [] [] t104703 = true := by
  dsimp only [t104703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144115_ok,t144116_ok,t144117_ok,t144118_ok]
  decide +kernel
def t104702 : CertTree := (.branch false t144111 [(3,t144112),(5,t144113),(7,t144114)])
theorem t104702_ok : checkTreeNode 11 72 10 [4,8,1,0,7,0,6,0,3,2] [] [] t104702 = true := by
  dsimp only [t104702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144111_ok,t144112_ok,t144113_ok,t144114_ok]
  decide +kernel
def t104701 : CertTree := (.dual 9999 [(526,p 0xa9e314818a3122082),(527,p 0x89a294814a3121882),(1052,p 0x79a294814a30e1882)] [])
theorem t104701_ok : checkTreeNode 11 72 10 [4,0,1,7,0,0,6,9,3,2] [] [] t104701 = true := by
  decide +kernel
def t104700 : CertTree := (.branch false t144107 [(1,t144108),(4,t144109),(7,t144110)])
theorem t104700_ok : checkTreeNode 11 72 10 [4,0,1,7,0,9,6,0,3,2] [] [] t104700 = true := by
  dsimp only [t104700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144107_ok,t144108_ok,t144109_ok,t144110_ok]
  decide +kernel
def t104699 : CertTree := (.branch false t144103 [(1,t144104),(5,t144105),(7,t144106)])
theorem t104699_ok : checkTreeNode 11 72 10 [4,0,1,7,9,0,6,0,3,2] [] [] t104699 = true := by
  dsimp only [t104699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144103_ok,t144104_ok,t144105_ok,t144106_ok]
  decide +kernel
def t104698 : CertTree := (.advance 1 3 t144102)
theorem t104698_ok : checkTreeNode 11 72 10 [4,9,1,7,0,0,6,0,3,2] [] [] t104698 = true := by
  dsimp only [t104698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144102_ok]
  decide +kernel
def t104697 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t104697_ok : checkTreeNode 11 72 10 [4,0,1,7,0,0,6,0,3,2] [9] [] t104697 = true := by
  decide +kernel
def t104696 : CertTree := (.conflictDup 0 3 7 9)
theorem t104696_ok : checkTreeNode 11 72 10 [4,7,1,0,0,0,6,9,3,2] [] [] t104696 = true := by
  decide +kernel
def t104695 : CertTree := (.branch false t144098 [(3,t144099),(4,t144100),(7,t144101)])
theorem t104695_ok : checkTreeNode 11 72 10 [4,7,1,0,0,9,6,0,3,2] [] [] t104695 = true := by
  dsimp only [t104695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144098_ok,t144099_ok,t144100_ok,t144101_ok]
  decide +kernel
def t104694 : CertTree := (.branch false t144094 [(3,t144095),(5,t144096),(7,t144097)])
theorem t104694_ok : checkTreeNode 11 72 10 [4,7,1,0,9,0,6,0,3,2] [] [] t104694 = true := by
  dsimp only [t104694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144094_ok,t144095_ok,t144096_ok,t144097_ok]
  decide +kernel
def t104693 : CertTree := (.dual 10000 [(1111,p 0xa94838f3452902946),(1111,p 0x1321071e294a),(4445,p 0x1a294a)] [])
theorem t104693_ok : checkTreeNode 11 72 10 [4,7,1,9,0,0,6,0,3,2] [] [] t104693 = true := by
  decide +kernel
def t104692 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t104692_ok : checkTreeNode 11 72 10 [4,7,1,0,0,0,6,0,3,2] [9] [] t104692 = true := by
  decide +kernel
def t104691 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t104691_ok : checkTreeNode 11 72 10 [4,0,1,0,8,6,9,7,3,2] [] [] t104691 = true := by
  decide +kernel
def t104690 : CertTree := (.conflictDup 2 4 7 9)
theorem t104690_ok : checkTreeNode 11 72 10 [4,0,1,9,8,6,0,7,3,2] [] [] t104690 = true := by
  decide +kernel
def t104689 : CertTree := (.conflictDup 1 3 7 9)
theorem t104689_ok : checkTreeNode 11 72 10 [4,9,1,0,8,6,0,7,3,2] [] [] t104689 = true := by
  decide +kernel
def t104688 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104688_ok : checkTreeNode 11 72 10 [4,0,1,0,8,6,0,7,3,2] [9] [] t104688 = true := by
  decide +kernel
def t104687 : CertTree := (.advance 7 9 t144093)
theorem t104687_ok : checkTreeNode 11 72 10 [4,0,1,8,0,6,0,7,3,2] [] [] t104687 = true := by
  dsimp only [t104687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144093_ok]
  decide +kernel
def t104686 : CertTree := (.conflictDup 4 6 7 10)
theorem t104686_ok : checkTreeNode 11 72 10 [4,0,1,0,8,6,7,9,3,2] [] [] t104686 = true := by
  decide +kernel
def t104685 : CertTree := (.advance 2 4 t144092)
theorem t104685_ok : checkTreeNode 11 72 10 [4,0,1,9,8,6,7,0,3,2] [] [] t104685 = true := by
  dsimp only [t104685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144092_ok]
  decide +kernel
def t104684 : CertTree := (.conflictDup 0 2 5 7)
theorem t104684_ok : checkTreeNode 11 72 10 [4,9,1,0,8,6,7,0,3,2] [] [] t104684 = true := by
  decide +kernel
def t104683 : CertTree := (.dual 11 [(1,p 0x2a520e290612828f1c83162082)] [])
theorem t104683_ok : checkTreeNode 11 72 10 [4,0,1,0,8,6,7,0,3,2] [9] [] t104683 = true := by
  decide +kernel
def t104682 : CertTree := (.branch false t144088 [(1,t144089),(4,t144090),(7,t144091)])
theorem t104682_ok : checkTreeNode 11 72 10 [4,0,1,8,0,6,7,0,3,2] [] [] t104682 = true := by
  dsimp only [t104682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144088_ok,t144089_ok,t144090_ok,t144091_ok]
  decide +kernel
def t104681 : CertTree := (.conflictDup 5 7 7 10)
theorem t104681_ok : checkTreeNode 11 72 10 [4,0,1,0,7,6,8,9,3,2] [] [] t104681 = true := by
  decide +kernel
def t104680 : CertTree := (.advance 2 4 t144087)
theorem t104680_ok : checkTreeNode 11 72 10 [4,0,1,9,7,6,8,0,3,2] [] [] t104680 = true := by
  dsimp only [t104680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144087_ok]
  decide +kernel
def t104679 : CertTree := (.conflictDup 0 3 5 7)
theorem t104679_ok : checkTreeNode 11 72 10 [4,9,1,0,7,6,8,0,3,2] [] [] t104679 = true := by
  decide +kernel
def t104678 : CertTree := (.dual 11 [(1,p 0x2a520e290612828f1c83162082)] [])
theorem t104678_ok : checkTreeNode 11 72 10 [4,0,1,0,7,6,8,0,3,2] [9] [] t104678 = true := by
  decide +kernel
def t104677 : CertTree := (.branch false t144083 [(1,t144084),(6,t144085),(7,t144086)])
theorem t104677_ok : checkTreeNode 11 72 10 [4,0,1,8,7,6,0,0,3,2] [] [] t104677 = true := by
  dsimp only [t104677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144083_ok,t144084_ok,t144085_ok,t144086_ok]
  decide +kernel
def t104676 : CertTree := (.branch false t144079 [(1,t144080),(4,t144081),(6,t144082)])
theorem t104676_ok : checkTreeNode 11 72 10 [4,0,1,7,0,6,0,9,3,2] [] [] t104676 = true := by
  dsimp only [t104676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144079_ok,t144080_ok,t144081_ok,t144082_ok]
  decide +kernel
def t104675 : CertTree := (.branch false t144075 [(1,t144076),(4,t144077),(7,t144078)])
theorem t104675_ok : checkTreeNode 11 72 10 [4,0,1,7,0,6,9,0,3,2] [] [] t104675 = true := by
  dsimp only [t104675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144075_ok,t144076_ok,t144077_ok,t144078_ok]
  decide +kernel
def t104674 : CertTree := (.branch false t144071 [(1,t144072),(6,t144073),(7,t144074)])
theorem t104674_ok : checkTreeNode 11 72 10 [4,0,1,7,9,6,0,0,3,2] [] [] t104674 = true := by
  dsimp only [t104674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144071_ok,t144072_ok,t144073_ok,t144074_ok]
  decide +kernel
def t104673 : CertTree := (.dual 10000 [(2222,p 0xa9e39cc3452902946),(1111,p 0x153c7398294a),(3334,p 0x39ce)] [])
theorem t104673_ok : checkTreeNode 11 72 10 [4,9,1,7,0,6,0,0,3,2] [] [] t104673 = true := by
  decide +kernel
def t104672 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t104672_ok : checkTreeNode 11 72 10 [4,0,1,7,0,6,0,0,3,2] [9] [] t104672 = true := by
  decide +kernel
def t104671 : CertTree := (.conflictDup 0 3 7 9)
theorem t104671_ok : checkTreeNode 11 72 10 [4,7,1,0,0,6,0,9,3,2] [] [] t104671 = true := by
  decide +kernel
def t104670 : CertTree := (.branch false t144067 [(3,t144068),(4,t144069),(7,t144070)])
theorem t104670_ok : checkTreeNode 11 72 10 [4,7,1,0,0,6,9,0,3,2] [] [] t104670 = true := by
  dsimp only [t104670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144067_ok,t144068_ok,t144069_ok,t144070_ok]
  decide +kernel
def t104669 : CertTree := (.branch false t144063 [(3,t144064),(6,t144065),(7,t144066)])
theorem t104669_ok : checkTreeNode 11 72 10 [4,7,1,0,9,6,0,0,3,2] [] [] t104669 = true := by
  dsimp only [t104669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144063_ok,t144064_ok,t144065_ok,t144066_ok]
  decide +kernel
def t104668 : CertTree := (.dual 5 [(1,p 0x5511ce61a2948),(1,p 0x44739c294a),(1,p 0x739c294a)] [])
theorem t104668_ok : checkTreeNode 11 72 10 [4,7,1,9,0,6,0,0,3,2] [] [] t104668 = true := by
  decide +kernel
def t104667 : CertTree := (.dual 30 [(1,p 0x55528e62278c41852082902),(2,p 0x55520e61e68a41842082102),(2,p 0x54f1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t104667_ok : checkTreeNode 11 72 10 [4,7,1,0,0,6,0,0,3,2] [9] [] t104667 = true := by
  decide +kernel
def t66007 : CertTree := (.branch false t104965 [(2,t104966),(5,t104967),(6,t104968),(7,t104969)])
theorem t66007_ok : checkTreeNode 11 72 9 [2,3,0,1,6,0,0,0,4,8] [] [] t66007 = true := by
  dsimp only [t66007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104965_ok,t104966_ok,t104967_ok,t104968_ok,t104969_ok]
  decide +kernel
def t66006 : CertTree := (.dual 10002 [(370,p 0x15294914a4154c8314418834618830c2),(618,p 0x15294914a41544731439882c518828c2),(61,p 0xa94a48f3463143188),(679,p 0x1529491e318c),(247,p 0x54a52439ce),(62,p 0x2a5292),(1296,p 0x5294)] [])
theorem t66006_ok : checkTreeNode 11 72 9 [2,3,0,1,6,0,0,8,4,0] [] [] t66006 = true := by
  decide +kernel
def t66005 : CertTree := (.dual 9999 [(667,p 0x1529492a520e4c731439882c518820c2),(666,p 0x1529492a520e44731439882c418820c2),(4667,p 0x5294)] [])
theorem t66005_ok : checkTreeNode 11 72 9 [2,3,0,1,6,0,8,0,4,0] [] [] t66005 = true := by
  decide +kernel
def t66004 : CertTree := (.dual 10002 [(370,p 0x1529492aa92730839441c834618830c2),(618,p 0x1529492aa90730739439c82c518828c2),(308,p 0x1529492639ce),(679,p 0x1529492239ce),(62,p 0x54a5244210),(617,p 0xa5284210),(679,p 0x5294)] [])
theorem t66004_ok : checkTreeNode 11 72 9 [2,3,0,1,6,8,0,0,4,0] [] [] t66004 = true := by
  decide +kernel
def t66003 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t66003_ok : checkTreeNode 11 72 9 [2,3,8,1,6,0,0,0,4,0] [] [] t66003 = true := by
  decide +kernel
def t66002 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t66002_ok : checkTreeNode 11 72 9 [2,3,0,1,6,0,0,0,4,0] [8] [] t66002 = true := by
  decide +kernel
def t65815 : CertTree := (.dual 9999 [(278,p 0x44d1483122082),(833,p 0x3cd1483122082),(278,p 0x3cb14830e1882),(555,p 0x3c910830e1882)] [])
theorem t65815_ok : checkTreeNode 11 72 9 [4,0,1,0,0,7,8,6,3,2] [] [] t65815 = true := by
  decide +kernel
def t65814 : CertTree := (.advance 7 9 t104714)
theorem t65814_ok : checkTreeNode 11 72 9 [4,0,1,0,8,7,0,6,3,2] [] [] t65814 = true := by
  dsimp only [t65814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104714_ok]
  decide +kernel
def t65813 : CertTree := (.conflictDup 2 4 7 9)
theorem t65813_ok : checkTreeNode 11 72 9 [4,0,1,8,0,7,0,6,3,2] [] [] t65813 = true := by
  decide +kernel
def t65812 : CertTree := (.conflictDup 1 3 7 9)
theorem t65812_ok : checkTreeNode 11 72 9 [4,8,1,0,0,7,0,6,3,2] [] [] t65812 = true := by
  decide +kernel
def t65811 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t65811_ok : checkTreeNode 11 72 9 [4,0,1,0,0,7,0,6,3,2] [8] [] t65811 = true := by
  decide +kernel
def t65810 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65810_ok : checkTreeNode 11 72 9 [4,0,1,0,7,0,8,6,3,2] [] [] t65810 = true := by
  decide +kernel
def t65809 : CertTree := (.advance 7 9 t104713)
theorem t65809_ok : checkTreeNode 11 72 9 [4,0,1,0,7,8,0,6,3,2] [] [] t65809 = true := by
  dsimp only [t65809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104713_ok]
  decide +kernel
def t65808 : CertTree := (.conflictDup 2 4 7 9)
theorem t65808_ok : checkTreeNode 11 72 9 [4,0,1,8,7,0,0,6,3,2] [] [] t65808 = true := by
  decide +kernel
def t65807 : CertTree := (.conflictDup 1 3 7 9)
theorem t65807_ok : checkTreeNode 11 72 9 [4,8,1,0,7,0,0,6,3,2] [] [] t65807 = true := by
  decide +kernel
def t65806 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t65806_ok : checkTreeNode 11 72 9 [4,0,1,0,7,0,0,6,3,2] [8] [] t65806 = true := by
  decide +kernel
def t65805 : CertTree := (.conflictDup 5 7 7 10)
theorem t65805_ok : checkTreeNode 11 72 9 [4,0,1,0,0,7,6,8,3,2] [] [] t65805 = true := by
  decide +kernel
def t65804 : CertTree := (.branch false t104709 [(1,t104710),(3,t104711),(7,t104712)])
theorem t65804_ok : checkTreeNode 11 72 9 [4,0,1,0,8,7,6,0,3,2] [] [] t65804 = true := by
  dsimp only [t65804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104709_ok,t104710_ok,t104711_ok,t104712_ok]
  decide +kernel
def t65803 : CertTree := (.advance 2 4 t104708)
theorem t65803_ok : checkTreeNode 11 72 9 [4,0,1,8,0,7,6,0,3,2] [] [] t65803 = true := by
  dsimp only [t65803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104708_ok]
  decide +kernel
def t65802 : CertTree := (.conflictDup 0 3 5 7)
theorem t65802_ok : checkTreeNode 11 72 9 [4,8,1,0,0,7,6,0,3,2] [] [] t65802 = true := by
  decide +kernel
def t65801 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t65801_ok : checkTreeNode 11 72 9 [4,0,1,0,0,7,6,0,3,2] [8] [] t65801 = true := by
  decide +kernel
def t65800 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65800_ok : checkTreeNode 11 72 9 [4,0,1,0,7,0,6,8,3,2] [] [] t65800 = true := by
  decide +kernel
def t65799 : CertTree := (.branch false t104704 [(1,t104705),(3,t104706),(7,t104707)])
theorem t65799_ok : checkTreeNode 11 72 9 [4,0,1,0,7,8,6,0,3,2] [] [] t65799 = true := by
  dsimp only [t65799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104704_ok,t104705_ok,t104706_ok,t104707_ok]
  decide +kernel
def t65798 : CertTree := (.advance 2 4 t104703)
theorem t65798_ok : checkTreeNode 11 72 9 [4,0,1,8,7,0,6,0,3,2] [] [] t65798 = true := by
  dsimp only [t65798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104703_ok]
  decide +kernel
def t65797 : CertTree := (.advance 1 3 t104702)
theorem t65797_ok : checkTreeNode 11 72 9 [4,8,1,0,7,0,6,0,3,2] [] [] t65797 = true := by
  dsimp only [t65797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104702_ok]
  decide +kernel
def t65796 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65796_ok : checkTreeNode 11 72 9 [4,0,1,0,7,0,6,0,3,2] [8] [] t65796 = true := by
  decide +kernel
def t65795 : CertTree := (.branch false t104697 [(1,t104698),(4,t104699),(5,t104700),(7,t104701)])
theorem t65795_ok : checkTreeNode 11 72 9 [4,0,1,7,0,0,6,0,3,2] [] [] t65795 = true := by
  dsimp only [t65795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104697_ok,t104698_ok,t104699_ok,t104700_ok,t104701_ok]
  decide +kernel
def t65794 : CertTree := (.branch false t104692 [(3,t104693),(4,t104694),(5,t104695),(7,t104696)])
theorem t65794_ok : checkTreeNode 11 72 9 [4,7,1,0,0,0,6,0,3,2] [] [] t65794 = true := by
  dsimp only [t65794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104692_ok,t104693_ok,t104694_ok,t104695_ok,t104696_ok]
  decide +kernel
def t65793 : CertTree := (.dual 9999 [(278,p 0x44d1483122082),(833,p 0x3cd1483122082),(278,p 0x3cb14830e1882),(555,p 0x3c910830e1882)] [])
theorem t65793_ok : checkTreeNode 11 72 9 [4,0,1,0,0,6,8,7,3,2] [] [] t65793 = true := by
  decide +kernel
def t65792 : CertTree := (.branch false t104688 [(1,t104689),(3,t104690),(6,t104691)])
theorem t65792_ok : checkTreeNode 11 72 9 [4,0,1,0,8,6,0,7,3,2] [] [] t65792 = true := by
  dsimp only [t65792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104688_ok,t104689_ok,t104690_ok,t104691_ok]
  decide +kernel
def t65791 : CertTree := (.advance 2 4 t104687)
theorem t65791_ok : checkTreeNode 11 72 9 [4,0,1,8,0,6,0,7,3,2] [] [] t65791 = true := by
  dsimp only [t65791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104687_ok]
  decide +kernel
def t65790 : CertTree := (.conflictDup 0 2 7 10)
theorem t65790_ok : checkTreeNode 11 72 9 [4,8,1,0,0,6,0,7,3,2] [] [] t65790 = true := by
  decide +kernel
def t65789 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t65789_ok : checkTreeNode 11 72 9 [4,0,1,0,0,6,0,7,3,2] [8] [] t65789 = true := by
  decide +kernel
def t65788 : CertTree := (.conflictDup 5 7 7 10)
theorem t65788_ok : checkTreeNode 11 72 9 [4,0,1,0,0,6,7,8,3,2] [] [] t65788 = true := by
  decide +kernel
def t65787 : CertTree := (.branch false t104683 [(1,t104684),(3,t104685),(7,t104686)])
theorem t65787_ok : checkTreeNode 11 72 9 [4,0,1,0,8,6,7,0,3,2] [] [] t65787 = true := by
  dsimp only [t65787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104683_ok,t104684_ok,t104685_ok,t104686_ok]
  decide +kernel
def t65786 : CertTree := (.advance 2 4 t104682)
theorem t65786_ok : checkTreeNode 11 72 9 [4,0,1,8,0,6,7,0,3,2] [] [] t65786 = true := by
  dsimp only [t65786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104682_ok]
  decide +kernel
def t65785 : CertTree := (.conflictDup 0 3 5 7)
theorem t65785_ok : checkTreeNode 11 72 9 [4,8,1,0,0,6,7,0,3,2] [] [] t65785 = true := by
  decide +kernel
def t65784 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t65784_ok : checkTreeNode 11 72 9 [4,0,1,0,0,6,7,0,3,2] [8] [] t65784 = true := by
  decide +kernel
def t65783 : CertTree := (.conflictDup 4 6 7 10)
theorem t65783_ok : checkTreeNode 11 72 9 [4,0,1,0,7,6,0,8,3,2] [] [] t65783 = true := by
  decide +kernel
def t65782 : CertTree := (.branch false t104678 [(1,t104679),(3,t104680),(7,t104681)])
theorem t65782_ok : checkTreeNode 11 72 9 [4,0,1,0,7,6,8,0,3,2] [] [] t65782 = true := by
  dsimp only [t65782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104678_ok,t104679_ok,t104680_ok,t104681_ok]
  decide +kernel
def t65781 : CertTree := (.advance 2 4 t104677)
theorem t65781_ok : checkTreeNode 11 72 9 [4,0,1,8,7,6,0,0,3,2] [] [] t65781 = true := by
  dsimp only [t65781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104677_ok]
  decide +kernel
def t65780 : CertTree := (.conflictDup 0 3 4 6)
theorem t65780_ok : checkTreeNode 11 72 9 [4,8,1,0,7,6,0,0,3,2] [] [] t65780 = true := by
  decide +kernel
def t65779 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65779_ok : checkTreeNode 11 72 9 [4,0,1,0,7,6,0,0,3,2] [8] [] t65779 = true := by
  decide +kernel
def t65778 : CertTree := (.branch false t104672 [(1,t104673),(4,t104674),(6,t104675),(7,t104676)])
theorem t65778_ok : checkTreeNode 11 72 9 [4,0,1,7,0,6,0,0,3,2] [] [] t65778 = true := by
  dsimp only [t65778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104672_ok,t104673_ok,t104674_ok,t104675_ok,t104676_ok]
  decide +kernel
def t65777 : CertTree := (.branch false t104667 [(3,t104668),(4,t104669),(6,t104670),(7,t104671)])
theorem t65777_ok : checkTreeNode 11 72 9 [4,7,1,0,0,6,0,0,3,2] [] [] t65777 = true := by
  dsimp only [t65777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104667_ok,t104668_ok,t104669_ok,t104670_ok,t104671_ok]
  decide +kernel
def t34908 : CertTree := (.branch false t66002 [(2,t66003),(5,t66004),(6,t66005),(7,t66006),(9,t66007)])
theorem t34908_ok : checkTreeNode 11 72 8 [2,3,0,1,6,0,0,0,4,0] [] [] t34908 = true := by
  dsimp only [t34908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66002_ok,t66003_ok,t66004_ok,t66005_ok,t66006_ok,t66007_ok]
  decide +kernel
def t34796 : CertTree := (.dual 9 [(1,p 0x133cb1483121882),(1,p 0xf34b14830e1882)] [])
theorem t34796_ok : checkTreeNode 11 72 8 [4,0,1,0,0,0,7,6,3,2] [] [] t34796 = true := by
  decide +kernel
def t34795 : CertTree := (.branch false t65811 [(1,t65812),(3,t65813),(4,t65814),(6,t65815)])
theorem t34795_ok : checkTreeNode 11 72 8 [4,0,1,0,0,7,0,6,3,2] [] [] t34795 = true := by
  dsimp only [t34795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65811_ok,t65812_ok,t65813_ok,t65814_ok,t65815_ok]
  decide +kernel
def t34794 : CertTree := (.branch false t65806 [(1,t65807),(3,t65808),(5,t65809),(6,t65810)])
theorem t34794_ok : checkTreeNode 11 72 8 [4,0,1,0,7,0,0,6,3,2] [] [] t34794 = true := by
  dsimp only [t34794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65806_ok,t65807_ok,t65808_ok,t65809_ok,t65810_ok]
  decide +kernel
def t34793 : CertTree := (.dual 10002 [(1667,p 0x2a79a294814a3122082),(1666,p 0x79a294a),(1667,p 0x1a294a),(1667,p 0x318c)] [])
theorem t34793_ok : checkTreeNode 11 72 8 [4,0,1,7,0,0,0,6,3,2] [] [] t34793 = true := by
  decide +kernel
def t34792 : CertTree := (.conflictDup 0 2 7 10)
theorem t34792_ok : checkTreeNode 11 72 8 [4,7,1,0,0,0,0,6,3,2] [] [] t34792 = true := by
  decide +kernel
def t34791 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t34791_ok : checkTreeNode 11 72 8 [4,0,1,0,0,0,0,6,3,2] [7] [] t34791 = true := by
  decide +kernel
def t34790 : CertTree := (.dual 9 [(1,p 0x133cb1483121882),(1,p 0xf34b14830e1882)] [])
theorem t34790_ok : checkTreeNode 11 72 8 [4,0,1,0,0,0,6,7,3,2] [] [] t34790 = true := by
  decide +kernel
def t34789 : CertTree := (.branch false t65801 [(1,t65802),(3,t65803),(4,t65804),(7,t65805)])
theorem t34789_ok : checkTreeNode 11 72 8 [4,0,1,0,0,7,6,0,3,2] [] [] t34789 = true := by
  dsimp only [t34789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65801_ok,t65802_ok,t65803_ok,t65804_ok,t65805_ok]
  decide +kernel
def t34788 : CertTree := (.branch false t65796 [(1,t65797),(3,t65798),(5,t65799),(7,t65800)])
theorem t34788_ok : checkTreeNode 11 72 8 [4,0,1,0,7,0,6,0,3,2] [] [] t34788 = true := by
  dsimp only [t34788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65796_ok,t65797_ok,t65798_ok,t65799_ok,t65800_ok]
  decide +kernel
def t34787 : CertTree := (.advance 2 4 t65795)
theorem t34787_ok : checkTreeNode 11 72 8 [4,0,1,7,0,0,6,0,3,2] [] [] t34787 = true := by
  dsimp only [t34787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65795_ok]
  decide +kernel
def t34786 : CertTree := (.advance 1 3 t65794)
theorem t34786_ok : checkTreeNode 11 72 8 [4,7,1,0,0,0,6,0,3,2] [] [] t34786 = true := by
  dsimp only [t34786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65794_ok]
  decide +kernel
def t34785 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t34785_ok : checkTreeNode 11 72 8 [4,0,1,0,0,0,6,0,3,2] [7] [] t34785 = true := by
  decide +kernel
def t34784 : CertTree := (.branch false t65789 [(1,t65790),(3,t65791),(4,t65792),(6,t65793)])
theorem t34784_ok : checkTreeNode 11 72 8 [4,0,1,0,0,6,0,7,3,2] [] [] t34784 = true := by
  dsimp only [t34784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65789_ok,t65790_ok,t65791_ok,t65792_ok,t65793_ok]
  decide +kernel
def t34783 : CertTree := (.branch false t65784 [(1,t65785),(3,t65786),(4,t65787),(7,t65788)])
theorem t34783_ok : checkTreeNode 11 72 8 [4,0,1,0,0,6,7,0,3,2] [] [] t34783 = true := by
  dsimp only [t34783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65784_ok,t65785_ok,t65786_ok,t65787_ok,t65788_ok]
  decide +kernel
def t34782 : CertTree := (.branch false t65779 [(1,t65780),(3,t65781),(6,t65782),(7,t65783)])
theorem t34782_ok : checkTreeNode 11 72 8 [4,0,1,0,7,6,0,0,3,2] [] [] t34782 = true := by
  dsimp only [t34782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65779_ok,t65780_ok,t65781_ok,t65782_ok,t65783_ok]
  decide +kernel
def t34781 : CertTree := (.advance 2 4 t65778)
theorem t34781_ok : checkTreeNode 11 72 8 [4,0,1,7,0,6,0,0,3,2] [] [] t34781 = true := by
  dsimp only [t34781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65778_ok]
  decide +kernel
def t34780 : CertTree := (.advance 1 3 t65777)
theorem t34780_ok : checkTreeNode 11 72 8 [4,7,1,0,0,6,0,0,3,2] [] [] t34780 = true := by
  dsimp only [t34780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65777_ok]
  decide +kernel
def t34779 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t34779_ok : checkTreeNode 11 72 8 [4,0,1,0,0,6,0,0,3,2] [7] [] t34779 = true := by
  decide +kernel
def t15550 : CertTree := (.advance 3 5 t34908)
theorem t15550_ok : checkTreeNode 11 72 7 [2,3,0,1,6,0,0,0,4,0] [] [] t15550 = true := by
  dsimp only [t15550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34908_ok]
  decide +kernel
def t15549 : CertTree := (.dual 30 [(1,p 0x2a52925555511ca40c51852882942),(2,p 0xa94a4955513c62902946),(2,p 0x54a524a9e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t15549_ok : checkTreeNode 11 72 7 [2,3,6,1,0,0,0,0,4,0] [] [] t15549 = true := by
  decide +kernel
def t15548 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394834518828c2),(2,p 0x54a524aaa89e31482c418820c2),(2,p 0x54a524a9e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t15548_ok : checkTreeNode 11 72 7 [2,3,0,1,0,0,0,0,4,0] [6] [] t15548 = true := by
  decide +kernel
def t15505 : CertTree := (.branch false t34791 [(1,t34792),(3,t34793),(4,t34794),(5,t34795),(6,t34796)])
theorem t15505_ok : checkTreeNode 11 72 7 [4,0,1,0,0,0,0,6,3,2] [] [] t15505 = true := by
  dsimp only [t15505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34791_ok,t34792_ok,t34793_ok,t34794_ok,t34795_ok,t34796_ok]
  decide +kernel
def t15504 : CertTree := (.branch false t34785 [(1,t34786),(3,t34787),(4,t34788),(5,t34789),(7,t34790)])
theorem t15504_ok : checkTreeNode 11 72 7 [4,0,1,0,0,0,6,0,3,2] [] [] t15504 = true := by
  dsimp only [t15504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34785_ok,t34786_ok,t34787_ok,t34788_ok,t34789_ok,t34790_ok]
  decide +kernel
def t15503 : CertTree := (.branch false t34779 [(1,t34780),(3,t34781),(4,t34782),(6,t34783),(7,t34784)])
theorem t15503_ok : checkTreeNode 11 72 7 [4,0,1,0,0,6,0,0,3,2] [] [] t15503 = true := by
  dsimp only [t15503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34779_ok,t34780_ok,t34781_ok,t34782_ok,t34783_ok,t34784_ok]
  decide +kernel
end Pure11L72
