import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t215418 : CertTree := (.conflictDup 1 3 8 10)
theorem t215418_ok : checkTreeNode 11 72 14 [2,1,13,10,7,5,4,11,8,6] [] [] t215418 = true := by
  decide +kernel
def t215417 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215417_ok : checkTreeNode 11 72 14 [2,1,0,10,7,5,4,11,8,6] [13] [] t215417 = true := by
  decide +kernel
def t198053 : CertTree := (.branch false t215417 [(2,t215418)])
theorem t198053_ok : checkTreeNode 11 72 13 [2,1,0,10,7,5,4,11,8,6] [] [] t198053 = true := by
  dsimp only [t198053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215417_ok,t215418_ok]
  decide +kernel
def t198052 : CertTree := (.conflictDup 0 4 7 9)
theorem t198052_ok : checkTreeNode 11 72 13 [2,1,10,7,0,5,4,12,8,6] [] [] t198052 = true := by
  decide +kernel
def t198051 : CertTree := (.conflictDup 2 4 4 6)
theorem t198051_ok : checkTreeNode 11 72 13 [2,1,10,7,12,5,4,0,8,6] [] [] t198051 = true := by
  decide +kernel
def t198050 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t198050_ok : checkTreeNode 11 72 13 [2,1,10,7,0,5,4,0,8,6] [12] [] t198050 = true := by
  decide +kernel
def t170192 : CertTree := (.conflictDup 3 5 5 8)
theorem t170192_ok : checkTreeNode 11 72 12 [2,1,0,8,11,5,4,10,7,6] [] [] t170192 = true := by
  decide +kernel
def t170191 : CertTree := (.conflictDup 0 3 6 8)
theorem t170191_ok : checkTreeNode 11 72 12 [2,1,11,8,0,5,4,10,7,6] [] [] t170191 = true := by
  decide +kernel
def t170190 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170190_ok : checkTreeNode 11 72 12 [2,1,0,8,0,5,4,10,7,6] [11] [] t170190 = true := by
  decide +kernel
def t170189 : CertTree := (.conflictDup 3 5 7 9)
theorem t170189_ok : checkTreeNode 11 72 12 [2,1,0,8,10,5,4,11,7,6] [] [] t170189 = true := by
  decide +kernel
def t170188 : CertTree := (.conflictDup 2 4 4 7)
theorem t170188_ok : checkTreeNode 11 72 12 [2,1,11,8,10,5,4,0,7,6] [] [] t170188 = true := by
  decide +kernel
def t170187 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170187_ok : checkTreeNode 11 72 12 [2,1,0,8,10,5,4,0,7,6] [11] [] t170187 = true := by
  decide +kernel
def t170186 : CertTree := (.advance 4 6 t198053)
theorem t170186_ok : checkTreeNode 11 72 12 [2,1,0,10,7,5,4,11,8,6] [] [] t170186 = true := by
  dsimp only [t170186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198053_ok]
  decide +kernel
def t170185 : CertTree := (.conflictDup 0 3 8 10)
theorem t170185_ok : checkTreeNode 11 72 12 [2,1,11,10,7,5,4,0,8,6] [] [] t170185 = true := by
  decide +kernel
def t170184 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170184_ok : checkTreeNode 11 72 12 [2,1,0,10,7,5,4,0,8,6] [11] [] t170184 = true := by
  decide +kernel
def t170183 : CertTree := (.conflictDup 4 7 7 9)
theorem t170183_ok : checkTreeNode 11 72 12 [2,1,0,7,10,5,4,11,8,6] [] [] t170183 = true := by
  decide +kernel
def t170182 : CertTree := (.conflictDup 0 3 8 10)
theorem t170182_ok : checkTreeNode 11 72 12 [2,1,11,7,10,5,4,0,8,6] [] [] t170182 = true := by
  decide +kernel
def t170181 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170181_ok : checkTreeNode 11 72 12 [2,1,0,7,10,5,4,0,8,6] [11] [] t170181 = true := by
  decide +kernel
def t170180 : CertTree := (.branch false t198050 [(4,t198051),(7,t198052)])
theorem t170180_ok : checkTreeNode 11 72 12 [2,1,10,7,0,5,4,0,8,6] [] [] t170180 = true := by
  dsimp only [t170180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198050_ok,t198051_ok,t198052_ok]
  decide +kernel
def t170179 : CertTree := (.conflictDup 4 6 8 10)
theorem t170179_ok : checkTreeNode 11 72 12 [2,1,0,7,11,5,4,8,10,6] [] [] t170179 = true := by
  decide +kernel
def t170178 : CertTree := (.conflictDup 2 4 7 9)
theorem t170178_ok : checkTreeNode 11 72 12 [2,1,11,7,0,5,4,8,10,6] [] [] t170178 = true := by
  decide +kernel
def t170177 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170177_ok : checkTreeNode 11 72 12 [2,1,0,7,0,5,4,8,10,6] [11] [] t170177 = true := by
  decide +kernel
def t170176 : CertTree := (.conflictDup 3 5 6 8)
theorem t170176_ok : checkTreeNode 11 72 12 [2,1,0,7,8,5,4,11,10,6] [] [] t170176 = true := by
  decide +kernel
def t170175 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t170175_ok : checkTreeNode 11 72 12 [2,1,11,7,8,5,4,0,10,6] [] [] t170175 = true := by
  decide +kernel
def t170174 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170174_ok : checkTreeNode 11 72 12 [2,1,0,7,8,5,4,0,10,6] [11] [] t170174 = true := by
  decide +kernel
def t170173 : CertTree := (.conflictDup 4 7 8 10)
theorem t170173_ok : checkTreeNode 11 72 12 [2,1,0,7,8,5,4,10,11,6] [] [] t170173 = true := by
  decide +kernel
def t170172 : CertTree := (.conflictDup 0 3 6 8)
theorem t170172_ok : checkTreeNode 11 72 12 [2,1,11,7,8,5,4,10,0,6] [] [] t170172 = true := by
  decide +kernel
def t170171 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t170171_ok : checkTreeNode 11 72 12 [2,1,0,7,8,5,4,10,0,6] [11] [] t170171 = true := by
  decide +kernel
def t170170 : CertTree := (.conflictDup 4 6 6 8)
theorem t170170_ok : checkTreeNode 11 72 12 [2,1,0,8,10,5,4,11,6,7] [] [] t170170 = true := by
  decide +kernel
def t170169 : CertTree := (.conflictDup 2 4 4 7)
theorem t170169_ok : checkTreeNode 11 72 12 [2,1,11,8,10,5,4,0,6,7] [] [] t170169 = true := by
  decide +kernel
def t170168 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170168_ok : checkTreeNode 11 72 12 [2,1,0,8,10,5,4,0,6,7] [11] [] t170168 = true := by
  decide +kernel
def t170167 : CertTree := (.conflictDup 3 5 7 9)
theorem t170167_ok : checkTreeNode 11 72 12 [2,1,0,10,7,5,4,11,6,8] [] [] t170167 = true := by
  decide +kernel
def t170166 : CertTree := (.conflictDup 0 3 8 10)
theorem t170166_ok : checkTreeNode 11 72 12 [2,1,11,10,7,5,4,0,6,8] [] [] t170166 = true := by
  decide +kernel
def t170165 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170165_ok : checkTreeNode 11 72 12 [2,1,0,10,7,5,4,0,6,8] [11] [] t170165 = true := by
  decide +kernel
def t170164 : CertTree := (.conflictDup 3 5 7 9)
theorem t170164_ok : checkTreeNode 11 72 12 [2,1,0,7,10,5,4,11,6,8] [] [] t170164 = true := by
  decide +kernel
def t170163 : CertTree := (.conflictDup 0 3 8 10)
theorem t170163_ok : checkTreeNode 11 72 12 [2,1,11,7,10,5,4,0,6,8] [] [] t170163 = true := by
  decide +kernel
def t170162 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170162_ok : checkTreeNode 11 72 12 [2,1,0,7,10,5,4,0,6,8] [11] [] t170162 = true := by
  decide +kernel
def t133875 : CertTree := (.branch false t170190 [(2,t170191),(4,t170192)])
theorem t133875_ok : checkTreeNode 11 72 11 [2,1,0,8,0,5,4,10,7,6] [] [] t133875 = true := by
  dsimp only [t133875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170190_ok,t170191_ok,t170192_ok]
  decide +kernel
def t133874 : CertTree := (.branch false t170187 [(2,t170188),(7,t170189)])
theorem t133874_ok : checkTreeNode 11 72 11 [2,1,0,8,10,5,4,0,7,6] [] [] t133874 = true := by
  dsimp only [t133874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170187_ok,t170188_ok,t170189_ok]
  decide +kernel
def t133873 : CertTree := (.conflictDup 0 3 8 10)
theorem t133873_ok : checkTreeNode 11 72 11 [2,1,10,8,0,5,4,0,7,6] [] [] t133873 = true := by
  decide +kernel
def t133872 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t133872_ok : checkTreeNode 11 72 11 [2,1,0,8,0,5,4,0,7,6] [10] [] t133872 = true := by
  decide +kernel
def t133871 : CertTree := (.conflictDup 5 8 8 10)
theorem t133871_ok : checkTreeNode 11 72 11 [2,1,0,8,0,5,4,7,10,6] [] [] t133871 = true := by
  decide +kernel
def t133870 : CertTree := (.dual 10004 [(455,p 0xa94940a49c524c34518828c2),(909,p 0xa94940a49c4a4c24418820c2)] [])
theorem t133870_ok : checkTreeNode 11 72 11 [2,1,0,8,10,5,4,7,0,6] [] [] t133870 = true := by
  decide +kernel
def t133869 : CertTree := (.conflictDup 1 3 6 8)
theorem t133869_ok : checkTreeNode 11 72 11 [2,1,10,8,0,5,4,7,0,6] [] [] t133869 = true := by
  decide +kernel
def t133868 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t133868_ok : checkTreeNode 11 72 11 [2,1,0,8,0,5,4,7,0,6] [10] [] t133868 = true := by
  decide +kernel
def t133867 : CertTree := (.conflictDup 6 8 8 10)
theorem t133867_ok : checkTreeNode 11 72 11 [2,1,0,0,7,5,4,10,8,6] [] [] t133867 = true := by
  decide +kernel
def t133866 : CertTree := (.branch false t170184 [(2,t170185),(7,t170186)])
theorem t133866_ok : checkTreeNode 11 72 11 [2,1,0,10,7,5,4,0,8,6] [] [] t133866 = true := by
  dsimp only [t133866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170184_ok,t170185_ok,t170186_ok]
  decide +kernel
def t133865 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t133865_ok : checkTreeNode 11 72 11 [2,1,10,0,7,5,4,0,8,6] [] [] t133865 = true := by
  decide +kernel
def t133864 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t133864_ok : checkTreeNode 11 72 11 [2,1,0,0,7,5,4,0,8,6] [10] [] t133864 = true := by
  decide +kernel
def t133863 : CertTree := (.conflictDup 4 7 8 10)
theorem t133863_ok : checkTreeNode 11 72 11 [2,1,0,8,7,5,4,0,10,6] [] [] t133863 = true := by
  decide +kernel
def t133862 : CertTree := (.dual 14 [(1,p 0x15292814938a4984a4a3c718830c2)] [])
theorem t133862_ok : checkTreeNode 11 72 11 [2,1,0,8,7,5,4,10,0,6] [] [] t133862 = true := by
  decide +kernel
def t133861 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a),(2,p 0x1554a41c420c),(2,p 0x2a5210),(1,p 0x5252)] [])
theorem t133861_ok : checkTreeNode 11 72 11 [2,1,10,8,7,5,4,0,0,6] [] [] t133861 = true := by
  decide +kernel
def t133860 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t133860_ok : checkTreeNode 11 72 11 [2,1,0,8,7,5,4,0,0,6] [10] [] t133860 = true := by
  decide +kernel
def t133859 : CertTree := (.conflictDup 6 8 8 10)
theorem t133859_ok : checkTreeNode 11 72 11 [2,1,0,7,0,5,4,10,8,6] [] [] t133859 = true := by
  decide +kernel
def t133858 : CertTree := (.branch false t170181 [(2,t170182),(7,t170183)])
theorem t133858_ok : checkTreeNode 11 72 11 [2,1,0,7,10,5,4,0,8,6] [] [] t133858 = true := by
  dsimp only [t133858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170181_ok,t170182_ok,t170183_ok]
  decide +kernel
def t133857 : CertTree := (.advance 1 3 t170180)
theorem t133857_ok : checkTreeNode 11 72 11 [2,1,10,7,0,5,4,0,8,6] [] [] t133857 = true := by
  dsimp only [t133857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170180_ok]
  decide +kernel
def t133856 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t133856_ok : checkTreeNode 11 72 11 [2,1,0,7,0,5,4,0,8,6] [10] [] t133856 = true := by
  decide +kernel
def t133855 : CertTree := (.branch false t170177 [(2,t170178),(4,t170179)])
theorem t133855_ok : checkTreeNode 11 72 11 [2,1,0,7,0,5,4,8,10,6] [] [] t133855 = true := by
  dsimp only [t133855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170177_ok,t170178_ok,t170179_ok]
  decide +kernel
def t133854 : CertTree := (.conflictDup 3 5 5 8)
theorem t133854_ok : checkTreeNode 11 72 11 [2,1,0,7,10,5,4,8,0,6] [] [] t133854 = true := by
  decide +kernel
def t133853 : CertTree := (.conflictDup 2 4 5 8)
theorem t133853_ok : checkTreeNode 11 72 11 [2,1,10,7,0,5,4,8,0,6] [] [] t133853 = true := by
  decide +kernel
def t133852 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t133852_ok : checkTreeNode 11 72 11 [2,1,0,7,0,5,4,8,0,6] [10] [] t133852 = true := by
  decide +kernel
def t133851 : CertTree := (.branch false t170174 [(2,t170175),(7,t170176)])
theorem t133851_ok : checkTreeNode 11 72 11 [2,1,0,7,8,5,4,0,10,6] [] [] t133851 = true := by
  dsimp only [t133851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170174_ok,t170175_ok,t170176_ok]
  decide +kernel
def t133850 : CertTree := (.branch false t170171 [(2,t170172),(8,t170173)])
theorem t133850_ok : checkTreeNode 11 72 11 [2,1,0,7,8,5,4,10,0,6] [] [] t133850 = true := by
  dsimp only [t133850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170171_ok,t170172_ok,t170173_ok]
  decide +kernel
def t133849 : CertTree := (.conflictDup 2 4 4 7)
theorem t133849_ok : checkTreeNode 11 72 11 [2,1,10,7,8,5,4,0,0,6] [] [] t133849 = true := by
  decide +kernel
def t133848 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t133848_ok : checkTreeNode 11 72 11 [2,1,0,7,8,5,4,0,0,6] [10] [] t133848 = true := by
  decide +kernel
def t133847 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t133847_ok : checkTreeNode 11 72 11 [2,1,0,8,0,5,4,10,6,7] [] [] t133847 = true := by
  decide +kernel
def t133846 : CertTree := (.branch false t170168 [(2,t170169),(7,t170170)])
theorem t133846_ok : checkTreeNode 11 72 11 [2,1,0,8,10,5,4,0,6,7] [] [] t133846 = true := by
  dsimp only [t133846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170168_ok,t170169_ok,t170170_ok]
  decide +kernel
def t133845 : CertTree := (.conflictDup 0 3 8 10)
theorem t133845_ok : checkTreeNode 11 72 11 [2,1,10,8,0,5,4,0,6,7] [] [] t133845 = true := by
  decide +kernel
def t133844 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t133844_ok : checkTreeNode 11 72 11 [2,1,0,8,0,5,4,0,6,7] [10] [] t133844 = true := by
  decide +kernel
def t133843 : CertTree := (.conflictDup 6 8 8 10)
theorem t133843_ok : checkTreeNode 11 72 11 [2,1,0,0,7,5,4,10,6,8] [] [] t133843 = true := by
  decide +kernel
def t133842 : CertTree := (.branch false t170165 [(2,t170166),(7,t170167)])
theorem t133842_ok : checkTreeNode 11 72 11 [2,1,0,10,7,5,4,0,6,8] [] [] t133842 = true := by
  dsimp only [t133842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170165_ok,t170166_ok,t170167_ok]
  decide +kernel
def t133841 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t133841_ok : checkTreeNode 11 72 11 [2,1,10,0,7,5,4,0,6,8] [] [] t133841 = true := by
  decide +kernel
def t133840 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t133840_ok : checkTreeNode 11 72 11 [2,1,0,0,7,5,4,0,6,8] [10] [] t133840 = true := by
  decide +kernel
def t133839 : CertTree := (.conflictDup 6 8 8 10)
theorem t133839_ok : checkTreeNode 11 72 11 [2,1,0,7,0,5,4,10,6,8] [] [] t133839 = true := by
  decide +kernel
def t133838 : CertTree := (.branch false t170162 [(2,t170163),(7,t170164)])
theorem t133838_ok : checkTreeNode 11 72 11 [2,1,0,7,10,5,4,0,6,8] [] [] t133838 = true := by
  dsimp only [t133838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170162_ok,t170163_ok,t170164_ok]
  decide +kernel
def t133837 : CertTree := (.dual 5 [(1,p 0x264a0e21061e3148)] [])
theorem t133837_ok : checkTreeNode 11 72 11 [2,1,10,7,0,5,4,0,6,8] [] [] t133837 = true := by
  decide +kernel
def t133836 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t133836_ok : checkTreeNode 11 72 11 [2,1,0,7,0,5,4,0,6,8] [10] [] t133836 = true := by
  decide +kernel
def t133835 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t133835_ok : checkTreeNode 11 72 11 [2,1,0,6,0,5,4,10,8,7] [] [] t133835 = true := by
  decide +kernel
def t133834 : CertTree := (.conflictDup 4 6 8 10)
theorem t133834_ok : checkTreeNode 11 72 11 [2,1,0,6,10,5,4,0,8,7] [] [] t133834 = true := by
  decide +kernel
def t133833 : CertTree := (.dual 4 [(1,p 0x26420e21061e2948)] [])
theorem t133833_ok : checkTreeNode 11 72 11 [2,1,10,6,0,5,4,0,8,7] [] [] t133833 = true := by
  decide +kernel
def t133832 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t133832_ok : checkTreeNode 11 72 11 [2,1,0,6,0,5,4,0,8,7] [10] [] t133832 = true := by
  decide +kernel
def t133831 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t133831_ok : checkTreeNode 11 72 11 [2,1,0,6,0,5,4,10,7,8] [] [] t133831 = true := by
  decide +kernel
def t133830 : CertTree := (.conflictDup 4 6 8 10)
theorem t133830_ok : checkTreeNode 11 72 11 [2,1,0,6,10,5,4,0,7,8] [] [] t133830 = true := by
  decide +kernel
def t133829 : CertTree := (.dual 5 [(1,p 0x264a0e21061e3148)] [])
theorem t133829_ok : checkTreeNode 11 72 11 [2,1,10,6,0,5,4,0,7,8] [] [] t133829 = true := by
  decide +kernel
def t133828 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t133828_ok : checkTreeNode 11 72 11 [2,1,0,6,0,5,4,0,7,8] [10] [] t133828 = true := by
  decide +kernel
def t94531 : CertTree := (.branch false t133872 [(2,t133873),(4,t133874),(7,t133875)])
theorem t94531_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,4,0,7,6] [] [] t94531 = true := by
  dsimp only [t94531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133872_ok,t133873_ok,t133874_ok,t133875_ok]
  decide +kernel
def t94530 : CertTree := (.branch false t133868 [(2,t133869),(4,t133870),(8,t133871)])
theorem t94530_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,4,7,0,6] [] [] t94530 = true := by
  dsimp only [t94530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133868_ok,t133869_ok,t133870_ok,t133871_ok]
  decide +kernel
def t94529 : CertTree := (.branch false t133864 [(2,t133865),(3,t133866),(7,t133867)])
theorem t94529_ok : checkTreeNode 11 72 10 [2,1,0,0,7,5,4,0,8,6] [] [] t94529 = true := by
  dsimp only [t94529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133864_ok,t133865_ok,t133866_ok,t133867_ok]
  decide +kernel
def t94528 : CertTree := (.branch false t133860 [(2,t133861),(7,t133862),(8,t133863)])
theorem t94528_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,4,0,0,6] [] [] t94528 = true := by
  dsimp only [t94528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133860_ok,t133861_ok,t133862_ok,t133863_ok]
  decide +kernel
def t94527 : CertTree := (.branch false t133856 [(2,t133857),(4,t133858),(7,t133859)])
theorem t94527_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,4,0,8,6] [] [] t94527 = true := by
  dsimp only [t94527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133856_ok,t133857_ok,t133858_ok,t133859_ok]
  decide +kernel
def t94526 : CertTree := (.branch false t133852 [(2,t133853),(4,t133854),(8,t133855)])
theorem t94526_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,4,8,0,6] [] [] t94526 = true := by
  dsimp only [t94526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133852_ok,t133853_ok,t133854_ok,t133855_ok]
  decide +kernel
def t94525 : CertTree := (.branch false t133848 [(2,t133849),(7,t133850),(8,t133851)])
theorem t94525_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,4,0,0,6] [] [] t94525 = true := by
  dsimp only [t94525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133848_ok,t133849_ok,t133850_ok,t133851_ok]
  decide +kernel
def t94524 : CertTree := (.branch false t133844 [(2,t133845),(4,t133846),(7,t133847)])
theorem t94524_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,4,0,6,7] [] [] t94524 = true := by
  dsimp only [t94524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133844_ok,t133845_ok,t133846_ok,t133847_ok]
  decide +kernel
def t94523 : CertTree := (.branch false t133840 [(2,t133841),(3,t133842),(7,t133843)])
theorem t94523_ok : checkTreeNode 11 72 10 [2,1,0,0,7,5,4,0,6,8] [] [] t94523 = true := by
  dsimp only [t94523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133840_ok,t133841_ok,t133842_ok,t133843_ok]
  decide +kernel
def t94522 : CertTree := (.branch false t133836 [(2,t133837),(4,t133838),(7,t133839)])
theorem t94522_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,4,0,6,8] [] [] t94522 = true := by
  dsimp only [t94522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133836_ok,t133837_ok,t133838_ok,t133839_ok]
  decide +kernel
def t94521 : CertTree := (.branch false t133832 [(2,t133833),(4,t133834),(7,t133835)])
theorem t94521_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,4,0,8,7] [] [] t94521 = true := by
  dsimp only [t94521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133832_ok,t133833_ok,t133834_ok,t133835_ok]
  decide +kernel
def t94520 : CertTree := (.branch false t133828 [(2,t133829),(4,t133830),(7,t133831)])
theorem t94520_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,4,0,7,8] [] [] t94520 = true := by
  dsimp only [t94520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133828_ok,t133829_ok,t133830_ok,t133831_ok]
  decide +kernel
def t57518 : CertTree := (.dual 9999 [(1111,p 0x44f24418820c2),(370,p 0x3cb24418820c2),(371,p 0x3491c318818c2)] [])
theorem t57518_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,4,8,7,6] [] [] t57518 = true := by
  decide +kernel
def t57517 : CertTree := (.conflictDup 4 6 8 10)
theorem t57517_ok : checkTreeNode 11 72 9 [2,1,0,0,8,5,4,0,7,6] [] [] t57517 = true := by
  decide +kernel
def t57516 : CertTree := (.advance 5 7 t94531)
theorem t57516_ok : checkTreeNode 11 72 9 [2,1,0,8,0,5,4,0,7,6] [] [] t57516 = true := by
  dsimp only [t57516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94531_ok]
  decide +kernel
def t57515 : CertTree := (.conflictDup 1 3 5 7)
theorem t57515_ok : checkTreeNode 11 72 9 [2,1,8,0,0,5,4,0,7,6] [] [] t57515 = true := by
  decide +kernel
def t57514 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t57514_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,4,0,7,6] [8] [] t57514 = true := by
  decide +kernel
def t57513 : CertTree := (.dual 9999 [(1111,p 0x44f24418820c2),(370,p 0x3cb24418820c2),(371,p 0x3491c318818c2)] [])
theorem t57513_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,4,7,8,6] [] [] t57513 = true := by
  decide +kernel
def t57512 : CertTree := (.dual 9999 [(1333,p 0x2a5250292712930f24418820c2),(667,p 0x1294891c318818c2)] [])
theorem t57512_ok : checkTreeNode 11 72 9 [2,1,0,0,8,5,4,7,0,6] [] [] t57512 = true := by
  decide +kernel
def t57511 : CertTree := (.advance 5 7 t94530)
theorem t57511_ok : checkTreeNode 11 72 9 [2,1,0,8,0,5,4,7,0,6] [] [] t57511 = true := by
  dsimp only [t57511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94530_ok]
  decide +kernel
def t57510 : CertTree := (.conflictDup 0 3 6 8)
theorem t57510_ok : checkTreeNode 11 72 9 [2,1,8,0,0,5,4,7,0,6] [] [] t57510 = true := by
  decide +kernel
def t57509 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t57509_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,4,7,0,6] [8] [] t57509 = true := by
  decide +kernel
def t57508 : CertTree := (.advance 5 7 t94529)
theorem t57508_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,4,0,8,6] [] [] t57508 = true := by
  dsimp only [t57508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94529_ok]
  decide +kernel
def t57507 : CertTree := (.conflictDup 4 6 6 8)
theorem t57507_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,4,8,0,6] [] [] t57507 = true := by
  decide +kernel
def t57506 : CertTree := (.advance 5 7 t94528)
theorem t57506_ok : checkTreeNode 11 72 9 [2,1,0,8,7,5,4,0,0,6] [] [] t57506 = true := by
  dsimp only [t57506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94528_ok]
  decide +kernel
def t57505 : CertTree := (.conflictDup 1 3 5 7)
theorem t57505_ok : checkTreeNode 11 72 9 [2,1,8,0,7,5,4,0,0,6] [] [] t57505 = true := by
  decide +kernel
def t57504 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t57504_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,4,0,0,6] [8] [] t57504 = true := by
  decide +kernel
def t57503 : CertTree := (.advance 5 7 t94527)
theorem t57503_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,4,0,8,6] [] [] t57503 = true := by
  dsimp only [t57503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94527_ok]
  decide +kernel
def t57502 : CertTree := (.advance 5 7 t94526)
theorem t57502_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,4,8,0,6] [] [] t57502 = true := by
  dsimp only [t57502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94526_ok]
  decide +kernel
def t57501 : CertTree := (.advance 5 7 t94525)
theorem t57501_ok : checkTreeNode 11 72 9 [2,1,0,7,8,5,4,0,0,6] [] [] t57501 = true := by
  dsimp only [t57501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94525_ok]
  decide +kernel
def t57500 : CertTree := (.conflictDup 1 3 5 7)
theorem t57500_ok : checkTreeNode 11 72 9 [2,1,8,7,0,5,4,0,0,6] [] [] t57500 = true := by
  decide +kernel
def t57499 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t57499_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,4,0,0,6] [8] [] t57499 = true := by
  decide +kernel
def t57498 : CertTree := (.dual 9999 [(1111,p 0x44f24418820c2),(370,p 0x3cb24418820c2),(371,p 0x3491c318818c2)] [])
theorem t57498_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,4,8,6,7] [] [] t57498 = true := by
  decide +kernel
def t57497 : CertTree := (.conflictDup 4 6 8 10)
theorem t57497_ok : checkTreeNode 11 72 9 [2,1,0,0,8,5,4,0,6,7] [] [] t57497 = true := by
  decide +kernel
def t57496 : CertTree := (.advance 5 7 t94524)
theorem t57496_ok : checkTreeNode 11 72 9 [2,1,0,8,0,5,4,0,6,7] [] [] t57496 = true := by
  dsimp only [t57496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94524_ok]
  decide +kernel
def t57495 : CertTree := (.conflictDup 1 3 5 7)
theorem t57495_ok : checkTreeNode 11 72 9 [2,1,8,0,0,5,4,0,6,7] [] [] t57495 = true := by
  decide +kernel
def t57494 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t57494_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,4,0,6,7] [8] [] t57494 = true := by
  decide +kernel
def t57493 : CertTree := (.advance 5 7 t94523)
theorem t57493_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,4,0,6,8] [] [] t57493 = true := by
  dsimp only [t57493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94523_ok]
  decide +kernel
def t57492 : CertTree := (.conflictDup 4 6 6 8)
theorem t57492_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,4,8,6,0] [] [] t57492 = true := by
  decide +kernel
def t57491 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t57491_ok : checkTreeNode 11 72 9 [2,1,0,8,7,5,4,0,6,0] [] [] t57491 = true := by
  decide +kernel
def t57490 : CertTree := (.conflictDup 1 3 5 7)
theorem t57490_ok : checkTreeNode 11 72 9 [2,1,8,0,7,5,4,0,6,0] [] [] t57490 = true := by
  decide +kernel
def t57489 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t57489_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,4,0,6,0] [8] [] t57489 = true := by
  decide +kernel
def t57488 : CertTree := (.advance 5 7 t94522)
theorem t57488_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,4,0,6,8] [] [] t57488 = true := by
  dsimp only [t57488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94522_ok]
  decide +kernel
def t57487 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t57487_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,4,8,6,0] [] [] t57487 = true := by
  decide +kernel
def t57486 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t57486_ok : checkTreeNode 11 72 9 [2,1,0,7,8,5,4,0,6,0] [] [] t57486 = true := by
  decide +kernel
def t57485 : CertTree := (.conflictDup 1 3 5 7)
theorem t57485_ok : checkTreeNode 11 72 9 [2,1,8,7,0,5,4,0,6,0] [] [] t57485 = true := by
  decide +kernel
def t57484 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t57484_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,4,0,6,0] [8] [] t57484 = true := by
  decide +kernel
def t57483 : CertTree := (.conflictDup 4 7 8 10)
theorem t57483_ok : checkTreeNode 11 72 9 [2,1,0,0,6,5,4,0,8,7] [] [] t57483 = true := by
  decide +kernel
def t57482 : CertTree := (.dual 10002 [(741,p 0x54a4a0524e252612928f2c518828c2),(370,p 0x15292812938d1c318818c2),(741,p 0xa92940b1c318818c2)] [])
theorem t57482_ok : checkTreeNode 11 72 9 [2,1,0,0,6,5,4,8,0,7] [] [] t57482 = true := by
  decide +kernel
def t57481 : CertTree := (.dual 5000 [(185,p 0x555290714830941442083c718838c2),(278,p 0x555290712830841442082c518820c2)] [])
theorem t57481_ok : checkTreeNode 11 72 9 [2,1,0,8,6,5,4,0,0,7] [] [] t57481 = true := by
  decide +kernel
def t57480 : CertTree := (.conflictDup 1 3 5 7)
theorem t57480_ok : checkTreeNode 11 72 9 [2,1,8,0,6,5,4,0,0,7] [] [] t57480 = true := by
  decide +kernel
def t57479 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t57479_ok : checkTreeNode 11 72 9 [2,1,0,0,6,5,4,0,0,7] [8] [] t57479 = true := by
  decide +kernel
def t57478 : CertTree := (.advance 5 7 t94521)
theorem t57478_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,4,0,8,7] [] [] t57478 = true := by
  dsimp only [t57478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94521_ok]
  decide +kernel
def t57477 : CertTree := (.dual 4999 [(128,p 0x54a4a0524e25262239482c518828c2),(513,p 0x54a4a0524e25261e394824418820c2),(128,p 0x2a4a5025271e314824418820c2)] [])
theorem t57477_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,4,8,0,7] [] [] t57477 = true := by
  decide +kernel
def t57476 : CertTree := (.dual 5000 [(185,p 0x555290714830941442083c718838c2),(278,p 0x555290712830841442082c518820c2)] [])
theorem t57476_ok : checkTreeNode 11 72 9 [2,1,0,6,8,5,4,0,0,7] [] [] t57476 = true := by
  decide +kernel
def t57475 : CertTree := (.conflictDup 1 3 5 7)
theorem t57475_ok : checkTreeNode 11 72 9 [2,1,8,6,0,5,4,0,0,7] [] [] t57475 = true := by
  decide +kernel
def t57474 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t57474_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,4,0,0,7] [8] [] t57474 = true := by
  decide +kernel
def t57473 : CertTree := (.advance 5 7 t94520)
theorem t57473_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,4,0,7,8] [] [] t57473 = true := by
  dsimp only [t57473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94520_ok]
  decide +kernel
def t57472 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t57472_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,4,8,7,0] [] [] t57472 = true := by
  decide +kernel
def t57471 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t57471_ok : checkTreeNode 11 72 9 [2,1,0,6,8,5,4,0,7,0] [] [] t57471 = true := by
  decide +kernel
def t57470 : CertTree := (.conflictDup 1 3 5 7)
theorem t57470_ok : checkTreeNode 11 72 9 [2,1,8,6,0,5,4,0,7,0] [] [] t57470 = true := by
  decide +kernel
def t57469 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t57469_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,4,0,7,0] [8] [] t57469 = true := by
  decide +kernel
def t29507 : CertTree := (.branch false t57514 [(2,t57515),(3,t57516),(4,t57517),(7,t57518)])
theorem t29507_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,4,0,7,6] [] [] t29507 = true := by
  dsimp only [t29507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57514_ok,t57515_ok,t57516_ok,t57517_ok,t57518_ok]
  decide +kernel
def t29506 : CertTree := (.branch false t57509 [(2,t57510),(3,t57511),(4,t57512),(8,t57513)])
theorem t29506_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,4,7,0,6] [] [] t29506 = true := by
  dsimp only [t29506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57509_ok,t57510_ok,t57511_ok,t57512_ok,t57513_ok]
  decide +kernel
def t29505 : CertTree := (.branch false t57504 [(2,t57505),(3,t57506),(7,t57507),(8,t57508)])
theorem t29505_ok : checkTreeNode 11 72 8 [2,1,0,0,7,5,4,0,0,6] [] [] t29505 = true := by
  dsimp only [t29505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57504_ok,t57505_ok,t57506_ok,t57507_ok,t57508_ok]
  decide +kernel
def t29504 : CertTree := (.branch false t57499 [(2,t57500),(4,t57501),(7,t57502),(8,t57503)])
theorem t29504_ok : checkTreeNode 11 72 8 [2,1,0,7,0,5,4,0,0,6] [] [] t29504 = true := by
  dsimp only [t29504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57499_ok,t57500_ok,t57501_ok,t57502_ok,t57503_ok]
  decide +kernel
def t29503 : CertTree := (.dual 10 [(2,p 0xaa6420e21061e48841842082102),(1,p 0x55121071a2108),(1,p 0x2929162108)] [])
theorem t29503_ok : checkTreeNode 11 72 8 [2,1,7,0,0,5,4,0,0,6] [] [] t29503 = true := by
  decide +kernel
def t29502 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t29502_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,4,0,0,6] [7] [] t29502 = true := by
  decide +kernel
def t29501 : CertTree := (.branch false t57494 [(2,t57495),(3,t57496),(4,t57497),(7,t57498)])
theorem t29501_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,4,0,6,7] [] [] t29501 = true := by
  dsimp only [t29501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57494_ok,t57495_ok,t57496_ok,t57497_ok,t57498_ok]
  decide +kernel
def t29500 : CertTree := (.dual 3 [(1,p 0x54a524529034b1c318818c2)] [])
theorem t29500_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,4,7,6,0] [] [] t29500 = true := by
  decide +kernel
def t29499 : CertTree := (.branch false t57489 [(2,t57490),(3,t57491),(7,t57492),(9,t57493)])
theorem t29499_ok : checkTreeNode 11 72 8 [2,1,0,0,7,5,4,0,6,0] [] [] t29499 = true := by
  dsimp only [t29499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57489_ok,t57490_ok,t57491_ok,t57492_ok,t57493_ok]
  decide +kernel
def t29498 : CertTree := (.branch false t57484 [(2,t57485),(4,t57486),(7,t57487),(9,t57488)])
theorem t29498_ok : checkTreeNode 11 72 8 [2,1,0,7,0,5,4,0,6,0] [] [] t29498 = true := by
  dsimp only [t29498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57484_ok,t57485_ok,t57486_ok,t57487_ok,t57488_ok]
  decide +kernel
def t29497 : CertTree := (.dual 10002 [(455,p 0x1529492a520e25061e58841842082102),(909,p 0xa94a49325071e58841842082102),(1363,p 0x2a529225081a2108),(1818,p 0x152949162108)] [])
theorem t29497_ok : checkTreeNode 11 72 8 [2,1,7,0,0,5,4,0,6,0] [] [] t29497 = true := by
  decide +kernel
def t29496 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t29496_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,4,0,6,0] [7] [] t29496 = true := by
  decide +kernel
def t29495 : CertTree := (.branch false t57479 [(2,t57480),(3,t57481),(7,t57482),(8,t57483)])
theorem t29495_ok : checkTreeNode 11 72 8 [2,1,0,0,6,5,4,0,0,7] [] [] t29495 = true := by
  dsimp only [t29495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57479_ok,t57480_ok,t57481_ok,t57482_ok,t57483_ok]
  decide +kernel
def t29494 : CertTree := (.dual 20 [(1,p 0x1529492a520e29061482913c718830c2),(1,p 0xa94a493210710830b1c318818c2),(1,p 0x54a524990838b1c318818c2)] [])
theorem t29494_ok : checkTreeNode 11 72 8 [2,1,0,0,6,5,4,0,7,0] [] [] t29494 = true := by
  decide +kernel
def t29493 : CertTree := (.conflictDup 4 6 6 8)
theorem t29493_ok : checkTreeNode 11 72 8 [2,1,0,0,6,5,4,7,0,0] [] [] t29493 = true := by
  decide +kernel
def t29492 : CertTree := (.dual 10 [(1,p 0xaaaa94838a418420a34518828c2)] [])
theorem t29492_ok : checkTreeNode 11 72 8 [2,1,0,7,6,5,4,0,0,0] [] [] t29492 = true := by
  decide +kernel
def t29491 : CertTree := (.dual 10005 [(556,p 0x15555290714830841478e41862082102),(1111,p 0x5554c841c420c24420c2104),(4444,p 0x5294)] [])
theorem t29491_ok : checkTreeNode 11 72 8 [2,1,7,0,6,5,4,0,0,0] [] [] t29491 = true := by
  decide +kernel
def t29490 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290610828f34518828c2),(2,p 0x15555290710830d2c418820c2),(2,p 0x2aa94840b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t29490_ok : checkTreeNode 11 72 8 [2,1,0,0,6,5,4,0,0,0] [7] [] t29490 = true := by
  decide +kernel
def t29489 : CertTree := (.branch false t57474 [(2,t57475),(4,t57476),(7,t57477),(8,t57478)])
theorem t29489_ok : checkTreeNode 11 72 8 [2,1,0,6,0,5,4,0,0,7] [] [] t29489 = true := by
  dsimp only [t29489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57474_ok,t57475_ok,t57476_ok,t57477_ok,t57478_ok]
  decide +kernel
def t29488 : CertTree := (.branch false t57469 [(2,t57470),(4,t57471),(7,t57472),(9,t57473)])
theorem t29488_ok : checkTreeNode 11 72 8 [2,1,0,6,0,5,4,0,7,0] [] [] t29488 = true := by
  dsimp only [t29488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57469_ok,t57470_ok,t57471_ok,t57472_ok,t57473_ok]
  decide +kernel
def t29487 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t29487_ok : checkTreeNode 11 72 8 [2,1,0,6,0,5,4,7,0,0] [] [] t29487 = true := by
  decide +kernel
def t29486 : CertTree := (.dual 10 [(1,p 0xaaaa94838a418420a34518828c2)] [])
theorem t29486_ok : checkTreeNode 11 72 8 [2,1,0,6,7,5,4,0,0,0] [] [] t29486 = true := by
  decide +kernel
def t29485 : CertTree := (.dual 30 [(1,p 0x1555529071483111ca40c51852882942),(2,p 0x55554a41c420c3c62902946),(2,p 0x55529081a2948),(1,p 0x54a4a4294a),(9,p 0x5294)] [])
theorem t29485_ok : checkTreeNode 11 72 8 [2,1,7,6,0,5,4,0,0,0] [] [] t29485 = true := by
  decide +kernel
def t29484 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290622394834518828c2),(2,p 0x2aaaa520e21061e31482c418820c2),(2,p 0x55529081a29481c318818c2),(1,p 0x54a4a4294a),(9,p 0x5294)] [])
theorem t29484_ok : checkTreeNode 11 72 8 [2,1,0,6,0,5,4,0,0,0] [7] [] t29484 = true := by
  decide +kernel
def t12234 : CertTree := (.branch false t29502 [(2,t29503),(3,t29504),(4,t29505),(7,t29506),(8,t29507)])
theorem t12234_ok : checkTreeNode 11 72 7 [2,1,0,0,0,5,4,0,0,6] [] [] t12234 = true := by
  dsimp only [t12234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29502_ok,t29503_ok,t29504_ok,t29505_ok,t29506_ok,t29507_ok]
  decide +kernel
def t12233 : CertTree := (.branch false t29496 [(2,t29497),(3,t29498),(4,t29499),(7,t29500),(9,t29501)])
theorem t12233_ok : checkTreeNode 11 72 7 [2,1,0,0,0,5,4,0,6,0] [] [] t12233 = true := by
  dsimp only [t12233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29496_ok,t29497_ok,t29498_ok,t29499_ok,t29500_ok,t29501_ok]
  decide +kernel
def t12232 : CertTree := (.dual 9999 [(294,p 0x2aa94940a49c524c44f34518828c2),(882,p 0x2aa94940a49c524c44f24418820c2),(589,p 0x2a4a522c91c318818c2)] [])
theorem t12232_ok : checkTreeNode 11 72 7 [2,1,0,0,0,5,4,6,0,0] [] [] t12232 = true := by
  decide +kernel
def t12231 : CertTree := (.branch false t29490 [(2,t29491),(3,t29492),(7,t29493),(8,t29494),(9,t29495)])
theorem t12231_ok : checkTreeNode 11 72 7 [2,1,0,0,6,5,4,0,0,0] [] [] t12231 = true := by
  dsimp only [t12231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29490_ok,t29491_ok,t29492_ok,t29493_ok,t29494_ok,t29495_ok]
  decide +kernel
def t12230 : CertTree := (.branch false t29484 [(2,t29485),(4,t29486),(7,t29487),(8,t29488),(9,t29489)])
theorem t12230_ok : checkTreeNode 11 72 7 [2,1,0,6,0,5,4,0,0,0] [] [] t12230 = true := by
  dsimp only [t12230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29484_ok,t29485_ok,t29486_ok,t29487_ok,t29488_ok,t29489_ok]
  decide +kernel
def t12229 : CertTree := (.conflictDup 0 3 5 7)
theorem t12229_ok : checkTreeNode 11 72 7 [2,1,6,0,0,5,4,0,0,0] [] [] t12229 = true := by
  decide +kernel
def t12228 : CertTree := (.dual 30 [(1,p 0x55554a41c520c44f34518828c2),(2,p 0x55554a41c420c3cd2c418820c2),(2,p 0xaaa521034b1c318818c2),(1,p 0x152929162108),(9,p 0x5294)] [])
theorem t12228_ok : checkTreeNode 11 72 7 [2,1,0,0,0,5,4,0,0,0] [6] [] t12228 = true := by
  decide +kernel
def t3830 : CertTree := (.branch false t12228 [(2,t12229),(3,t12230),(4,t12231),(7,t12232),(8,t12233),(9,t12234)])
theorem t3830_ok : checkTreeNode 11 72 6 [2,1,0,0,0,5,4,0,0,0] [] [] t3830 = true := by
  dsimp only [t3830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12228_ok,t12229_ok,t12230_ok,t12231_ok,t12232_ok,t12233_ok,t12234_ok]
  decide +kernel
end Pure11L72
