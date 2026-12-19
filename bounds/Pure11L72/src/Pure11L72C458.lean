import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t158763 : CertTree := (.conflictDup 4 6 8 10)
theorem t158763_ok : checkTreeNode 11 72 12 [1,3,0,10,8,9,5,2,11,6] [] [] t158763 = true := by
  decide +kernel
def t158762 : CertTree := (.conflictDup 1 3 5 7)
theorem t158762_ok : checkTreeNode 11 72 12 [1,3,11,10,8,9,5,2,0,6] [] [] t158762 = true := by
  decide +kernel
def t158761 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158761_ok : checkTreeNode 11 72 12 [1,3,0,10,8,9,5,2,0,6] [11] [] t158761 = true := by
  decide +kernel
def t158760 : CertTree := (.conflictDup 3 5 8 10)
theorem t158760_ok : checkTreeNode 11 72 12 [1,3,10,9,8,0,5,2,11,6] [] [] t158760 = true := by
  decide +kernel
def t158759 : CertTree := (.conflictDup 2 4 4 6)
theorem t158759_ok : checkTreeNode 11 72 12 [1,3,10,9,8,11,5,2,0,6] [] [] t158759 = true := by
  decide +kernel
def t158758 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158758_ok : checkTreeNode 11 72 12 [1,3,10,9,8,0,5,2,0,6] [11] [] t158758 = true := by
  decide +kernel
def t158757 : CertTree := (.conflictDup 5 8 8 10)
theorem t158757_ok : checkTreeNode 11 72 12 [1,3,9,0,8,10,5,2,11,6] [] [] t158757 = true := by
  decide +kernel
def t158756 : CertTree := (.conflictDup 1 4 4 7)
theorem t158756_ok : checkTreeNode 11 72 12 [1,3,9,11,8,10,5,2,0,6] [] [] t158756 = true := by
  decide +kernel
def t158755 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t158755_ok : checkTreeNode 11 72 12 [1,3,9,0,8,10,5,2,0,6] [11] [] t158755 = true := by
  decide +kernel
def t158754 : CertTree := (.conflictDup 2 4 7 10)
theorem t158754_ok : checkTreeNode 11 72 12 [1,3,9,10,8,0,5,2,11,6] [] [] t158754 = true := by
  decide +kernel
def t158753 : CertTree := (.conflictDup 3 5 5 8)
theorem t158753_ok : checkTreeNode 11 72 12 [1,3,9,10,8,11,5,2,0,6] [] [] t158753 = true := by
  decide +kernel
def t158752 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158752_ok : checkTreeNode 11 72 12 [1,3,9,10,8,0,5,2,0,6] [11] [] t158752 = true := by
  decide +kernel
def t158751 : CertTree := (.conflictDup 4 6 7 10)
theorem t158751_ok : checkTreeNode 11 72 12 [1,3,0,8,10,9,5,2,11,6] [] [] t158751 = true := by
  decide +kernel
def t158750 : CertTree := (.conflictDup 1 3 5 7)
theorem t158750_ok : checkTreeNode 11 72 12 [1,3,11,8,10,9,5,2,0,6] [] [] t158750 = true := by
  decide +kernel
def t158749 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158749_ok : checkTreeNode 11 72 12 [1,3,0,8,10,9,5,2,0,6] [11] [] t158749 = true := by
  decide +kernel
def t158748 : CertTree := (.conflictDup 3 5 8 10)
theorem t158748_ok : checkTreeNode 11 72 12 [1,3,10,8,9,0,5,2,11,6] [] [] t158748 = true := by
  decide +kernel
def t158747 : CertTree := (.conflictDup 2 4 5 8)
theorem t158747_ok : checkTreeNode 11 72 12 [1,3,10,8,9,11,5,2,0,6] [] [] t158747 = true := by
  decide +kernel
def t158746 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158746_ok : checkTreeNode 11 72 12 [1,3,10,8,9,0,5,2,0,6] [11] [] t158746 = true := by
  decide +kernel
def t121949 : CertTree := (.conflictDup 5 8 8 10)
theorem t121949_ok : checkTreeNode 11 72 11 [1,3,0,0,8,9,5,2,10,6] [] [] t121949 = true := by
  decide +kernel
def t121948 : CertTree := (.branch false t158761 [(2,t158762),(8,t158763)])
theorem t121948_ok : checkTreeNode 11 72 11 [1,3,0,10,8,9,5,2,0,6] [] [] t121948 = true := by
  dsimp only [t121948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158761_ok,t158762_ok,t158763_ok]
  decide +kernel
def t121947 : CertTree := (.conflictDup 0 3 5 7)
theorem t121947_ok : checkTreeNode 11 72 11 [1,3,10,0,8,9,5,2,0,6] [] [] t121947 = true := by
  decide +kernel
def t121946 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t121946_ok : checkTreeNode 11 72 11 [1,3,0,0,8,9,5,2,0,6] [10] [] t121946 = true := by
  decide +kernel
def t121945 : CertTree := (.conflictDup 3 5 6 9)
theorem t121945_ok : checkTreeNode 11 72 11 [1,3,0,9,8,0,5,2,10,6] [] [] t121945 = true := by
  decide +kernel
def t121944 : CertTree := (.conflictDup 3 5 5 8)
theorem t121944_ok : checkTreeNode 11 72 11 [1,3,0,9,8,10,5,2,0,6] [] [] t121944 = true := by
  decide +kernel
def t121943 : CertTree := (.branch false t158758 [(5,t158759),(8,t158760)])
theorem t121943_ok : checkTreeNode 11 72 11 [1,3,10,9,8,0,5,2,0,6] [] [] t121943 = true := by
  dsimp only [t121943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158758_ok,t158759_ok,t158760_ok]
  decide +kernel
def t121942 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t121942_ok : checkTreeNode 11 72 11 [1,3,0,9,8,0,5,2,0,6] [10] [] t121942 = true := by
  decide +kernel
def t121941 : CertTree := (.conflictDup 1 3 7 9)
theorem t121941_ok : checkTreeNode 11 72 11 [1,3,9,0,8,0,5,2,10,6] [] [] t121941 = true := by
  decide +kernel
def t121940 : CertTree := (.branch false t158755 [(3,t158756),(8,t158757)])
theorem t121940_ok : checkTreeNode 11 72 11 [1,3,9,0,8,10,5,2,0,6] [] [] t121940 = true := by
  dsimp only [t121940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158755_ok,t158756_ok,t158757_ok]
  decide +kernel
def t121939 : CertTree := (.branch false t158752 [(5,t158753),(8,t158754)])
theorem t121939_ok : checkTreeNode 11 72 11 [1,3,9,10,8,0,5,2,0,6] [] [] t121939 = true := by
  dsimp only [t121939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158752_ok,t158753_ok,t158754_ok]
  decide +kernel
def t121938 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t121938_ok : checkTreeNode 11 72 11 [1,3,9,0,8,0,5,2,0,6] [10] [] t121938 = true := by
  decide +kernel
def t121937 : CertTree := (.conflictDup 5 8 8 10)
theorem t121937_ok : checkTreeNode 11 72 11 [1,3,0,8,0,9,5,2,10,6] [] [] t121937 = true := by
  decide +kernel
def t121936 : CertTree := (.branch false t158749 [(2,t158750),(8,t158751)])
theorem t121936_ok : checkTreeNode 11 72 11 [1,3,0,8,10,9,5,2,0,6] [] [] t121936 = true := by
  dsimp only [t121936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158749_ok,t158750_ok,t158751_ok]
  decide +kernel
def t121935 : CertTree := (.conflictDup 0 3 5 7)
theorem t121935_ok : checkTreeNode 11 72 11 [1,3,10,8,0,9,5,2,0,6] [] [] t121935 = true := by
  decide +kernel
def t121934 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t121934_ok : checkTreeNode 11 72 11 [1,3,0,8,0,9,5,2,0,6] [10] [] t121934 = true := by
  decide +kernel
def t121933 : CertTree := (.conflictDup 3 5 6 9)
theorem t121933_ok : checkTreeNode 11 72 11 [1,3,0,8,9,0,5,2,10,6] [] [] t121933 = true := by
  decide +kernel
def t121932 : CertTree := (.conflictDup 3 5 5 8)
theorem t121932_ok : checkTreeNode 11 72 11 [1,3,0,8,9,10,5,2,0,6] [] [] t121932 = true := by
  decide +kernel
def t121931 : CertTree := (.branch false t158746 [(5,t158747),(8,t158748)])
theorem t121931_ok : checkTreeNode 11 72 11 [1,3,10,8,9,0,5,2,0,6] [] [] t121931 = true := by
  dsimp only [t121931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158746_ok,t158747_ok,t158748_ok]
  decide +kernel
def t121930 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t121930_ok : checkTreeNode 11 72 11 [1,3,0,8,9,0,5,2,0,6] [10] [] t121930 = true := by
  decide +kernel
def t83290 : CertTree := (.dual 4 [(1,p 0x88c628b24318818c2)] [])
theorem t83290_ok : checkTreeNode 11 72 10 [1,3,0,0,8,0,5,2,9,6] [] [] t83290 = true := by
  decide +kernel
def t83289 : CertTree := (.branch false t121946 [(2,t121947),(3,t121948),(8,t121949)])
theorem t83289_ok : checkTreeNode 11 72 10 [1,3,0,0,8,9,5,2,0,6] [] [] t83289 = true := by
  dsimp only [t83289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121946_ok,t121947_ok,t121948_ok,t121949_ok]
  decide +kernel
def t83288 : CertTree := (.branch false t121942 [(2,t121943),(5,t121944),(8,t121945)])
theorem t83288_ok : checkTreeNode 11 72 10 [1,3,0,9,8,0,5,2,0,6] [] [] t83288 = true := by
  dsimp only [t83288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121942_ok,t121943_ok,t121944_ok,t121945_ok]
  decide +kernel
def t83287 : CertTree := (.branch false t121938 [(3,t121939),(5,t121940),(8,t121941)])
theorem t83287_ok : checkTreeNode 11 72 10 [1,3,9,0,8,0,5,2,0,6] [] [] t83287 = true := by
  dsimp only [t83287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121938_ok,t121939_ok,t121940_ok,t121941_ok]
  decide +kernel
def t83286 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t83286_ok : checkTreeNode 11 72 10 [1,3,0,0,8,0,5,2,0,6] [9] [] t83286 = true := by
  decide +kernel
def t83285 : CertTree := (.dual 4 [(1,p 0x89a294824318818c2)] [])
theorem t83285_ok : checkTreeNode 11 72 10 [1,3,0,8,0,0,5,2,9,6] [] [] t83285 = true := by
  decide +kernel
def t83284 : CertTree := (.branch false t121934 [(2,t121935),(4,t121936),(8,t121937)])
theorem t83284_ok : checkTreeNode 11 72 10 [1,3,0,8,0,9,5,2,0,6] [] [] t83284 = true := by
  dsimp only [t83284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121934_ok,t121935_ok,t121936_ok,t121937_ok]
  decide +kernel
def t83283 : CertTree := (.branch false t121930 [(2,t121931),(5,t121932),(8,t121933)])
theorem t83283_ok : checkTreeNode 11 72 10 [1,3,0,8,9,0,5,2,0,6] [] [] t83283 = true := by
  dsimp only [t83283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121930_ok,t121931_ok,t121932_ok,t121933_ok]
  decide +kernel
def t83282 : CertTree := (.dual 16 [(1,p 0x54a4a0524e45118a40a51852882942),(2,p 0xa94940949c89a2948),(1,p 0x1a294a)] [])
theorem t83282_ok : checkTreeNode 11 72 10 [1,3,9,8,0,0,5,2,0,6] [] [] t83282 = true := by
  decide +kernel
def t83281 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t83281_ok : checkTreeNode 11 72 10 [1,3,0,8,0,0,5,2,0,6] [9] [] t83281 = true := by
  decide +kernel
def t49211 : CertTree := (.dual 4 [(1,p 0x1134b24318818c2),(1,p 0x162108)] [])
theorem t49211_ok : checkTreeNode 11 72 9 [1,3,0,0,0,0,5,2,8,6] [] [] t49211 = true := by
  decide +kernel
def t49210 : CertTree := (.dual 6 [(1,p 0x54a4a0524e44d24418820c2)] [])
theorem t49210_ok : checkTreeNode 11 72 9 [1,3,0,0,0,8,5,2,0,6] [] [] t49210 = true := by
  decide +kernel
def t49209 : CertTree := (.branch false t83286 [(2,t83287),(3,t83288),(5,t83289),(8,t83290)])
theorem t49209_ok : checkTreeNode 11 72 9 [1,3,0,0,8,0,5,2,0,6] [] [] t49209 = true := by
  dsimp only [t49209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83286_ok,t83287_ok,t83288_ok,t83289_ok,t83290_ok]
  decide +kernel
def t49208 : CertTree := (.branch false t83281 [(2,t83282),(4,t83283),(5,t83284),(8,t83285)])
theorem t49208_ok : checkTreeNode 11 72 9 [1,3,0,8,0,0,5,2,0,6] [] [] t49208 = true := by
  dsimp only [t49208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83281_ok,t83282_ok,t83283_ok,t83284_ok,t83285_ok]
  decide +kernel
def t49207 : CertTree := (.dual 6 [(1,p 0xa94940a49c8a258a41842082102)] [])
theorem t49207_ok : checkTreeNode 11 72 9 [1,3,8,0,0,0,5,2,0,6] [] [] t49207 = true := by
  decide +kernel
def t49206 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t49206_ok : checkTreeNode 11 72 9 [1,3,0,0,0,0,5,2,0,6] [8] [] t49206 = true := by
  decide +kernel
def t24951 : CertTree := (.branch false t49206 [(2,t49207),(3,t49208),(4,t49209),(5,t49210),(8,t49211)])
theorem t24951_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,5,2,0,6] [] [] t24951 = true := by
  dsimp only [t24951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49206_ok,t49207_ok,t49208_ok,t49209_ok,t49210_ok,t49211_ok]
  decide +kernel
def t10045 : CertTree := (.advance 6 8 t24951)
theorem t10045_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,5,2,0,6] [] [] t10045 = true := by
  dsimp only [t10045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24951_ok]
  decide +kernel
def t10044 : CertTree := (.dual 9 [(1,p 0x2a5292294814a3933cb24418820c2),(1,p 0x15294914a40f34b1c318818c2),(2,p 0x294a162108)] [])
theorem t10044_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,5,2,6,0] [] [] t10044 = true := by
  decide +kernel
def t10043 : CertTree := (.dual 6 [(1,p 0x2aa94940949c4a4c44d24418820c2)] [])
theorem t10043_ok : checkTreeNode 11 72 7 [1,3,0,0,0,6,5,2,0,0] [] [] t10043 = true := by
  decide +kernel
def t10042 : CertTree := (.dual 10002 [(536,p 0x2aa94940a49c990628d2c518828c2),(535,p 0x2aa94940a49c990628d2c418820c2),(358,p 0x2aa94940a49c88c628b24318818c2),(357,p 0x5494a42108),(3928,p 0x5294)] [])
theorem t10042_ok : checkTreeNode 11 72 7 [1,3,0,0,6,0,5,2,0,0] [] [] t10042 = true := by
  decide +kernel
def t10041 : CertTree := (.dual 10003 [(714,p 0x2aa94940a49c9a231482c418820c2),(715,p 0x2aa94940a49c89e31482c418820c2),(357,p 0x154c94a0294a),(3928,p 0x5294)] [])
theorem t10041_ok : checkTreeNode 11 72 7 [1,3,0,6,0,0,5,2,0,0] [] [] t10041 = true := by
  decide +kernel
def t10040 : CertTree := (.dual 9997 [(247,p 0x2aa94940a49c9a268a41852082902),(185,p 0x2aa94940a49c9a258a41852082902),(617,p 0x2aa94940a49c9a258a41842082102),(247,p 0x2aa94940a49c8a258a41842082102),(185,p 0x2aa94940a49c89e58a41842082102),(62,p 0x5494a4294a)] [])
theorem t10040_ok : checkTreeNode 11 72 7 [1,3,6,0,0,0,5,2,0,0] [] [] t10040 = true := by
  decide +kernel
def t10039 : CertTree := (.dual 30 [(1,p 0x555292814939544f34518828c2),(2,p 0x55529281493913cd2c418820c2),(2,p 0x2aa94940f34b1c318818c2),(1,p 0x54a4a46962108),(9,p 0x5294)] [])
theorem t10039_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,5,2,0,0] [6] [] t10039 = true := by
  decide +kernel
def t3109 : CertTree := (.branch false t10039 [(2,t10040),(3,t10041),(4,t10042),(5,t10043),(8,t10044),(9,t10045)])
theorem t3109_ok : checkTreeNode 11 72 6 [1,3,0,0,0,0,5,2,0,0] [] [] t3109 = true := by
  dsimp only [t3109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10039_ok,t10040_ok,t10041_ok,t10042_ok,t10043_ok,t10044_ok,t10045_ok]
  decide +kernel
end Pure11L72
