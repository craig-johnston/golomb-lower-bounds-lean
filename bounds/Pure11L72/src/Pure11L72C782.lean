import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t215075 : CertTree := (.conflictDup 3 5 7 10)
theorem t215075_ok : checkTreeNode 11 72 14 [1,8,12,7,11,4,10,13,3,2] [6] [] t215075 = true := by
  decide +kernel
def t215074 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t215074_ok : checkTreeNode 11 72 14 [1,8,12,7,11,4,10,0,3,2] [13,6] [] t215074 = true := by
  decide +kernel
def t197232 : CertTree := (.conflictDup 4 6 7 9)
theorem t197232_ok : checkTreeNode 11 72 13 [1,8,0,7,11,4,10,12,3,2] [6] [] t197232 = true := by
  decide +kernel
def t197231 : CertTree := (.branch false t215074 [(7,t215075)])
theorem t197231_ok : checkTreeNode 11 72 13 [1,8,12,7,11,4,10,0,3,2] [6] [] t197231 = true := by
  dsimp only [t197231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215074_ok,t215075_ok]
  decide +kernel
def t197230 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197230_ok : checkTreeNode 11 72 13 [1,8,0,7,11,4,10,0,3,2] [12,6] [] t197230 = true := by
  decide +kernel
def t197229 : CertTree := (.conflictDup 0 4 6 10)
theorem t197229_ok : checkTreeNode 11 72 13 [1,8,11,7,0,4,10,12,3,2] [6] [] t197229 = true := by
  decide +kernel
def t197228 : CertTree := (.conflictDup 1 4 4 7)
theorem t197228_ok : checkTreeNode 11 72 13 [1,8,11,7,12,4,10,0,3,2] [6] [] t197228 = true := by
  decide +kernel
def t197227 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t197227_ok : checkTreeNode 11 72 13 [1,8,11,7,0,4,10,0,3,2] [12,6] [] t197227 = true := by
  decide +kernel
def t168916 : CertTree := (.conflictDup 5 7 7 9)
theorem t168916_ok : checkTreeNode 11 72 12 [1,8,0,7,0,4,10,11,3,2] [6] [] t168916 = true := by
  decide +kernel
def t168915 : CertTree := (.branch false t197230 [(2,t197231),(7,t197232)])
theorem t168915_ok : checkTreeNode 11 72 12 [1,8,0,7,11,4,10,0,3,2] [6] [] t168915 = true := by
  dsimp only [t168915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197230_ok,t197231_ok,t197232_ok]
  decide +kernel
def t168914 : CertTree := (.branch false t197227 [(4,t197228),(7,t197229)])
theorem t168914_ok : checkTreeNode 11 72 12 [1,8,11,7,0,4,10,0,3,2] [6] [] t168914 = true := by
  dsimp only [t168914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197227_ok,t197228_ok,t197229_ok]
  decide +kernel
def t168913 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t168913_ok : checkTreeNode 11 72 12 [1,8,0,7,0,4,10,0,3,2] [11,6] [] t168913 = true := by
  decide +kernel
def t132272 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t132272_ok : checkTreeNode 11 72 11 [1,8,0,7,0,4,0,10,3,2] [6] [] t132272 = true := by
  decide +kernel
def t132271 : CertTree := (.branch false t168913 [(2,t168914),(4,t168915),(7,t168916)])
theorem t132271_ok : checkTreeNode 11 72 11 [1,8,0,7,0,4,10,0,3,2] [6] [] t132271 = true := by
  dsimp only [t132271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168913_ok,t168914_ok,t168915_ok,t168916_ok]
  decide +kernel
def t132270 : CertTree := (.dual 10000 [(1667,p 0xa9e39cc24318818c2),(1666,p 0x153c739820c6)] [])
theorem t132270_ok : checkTreeNode 11 72 11 [1,8,0,7,10,4,0,0,3,2] [6] [] t132270 = true := by
  decide +kernel
def t132269 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t132269_ok : checkTreeNode 11 72 11 [1,8,10,7,0,4,0,0,3,2] [6] [] t132269 = true := by
  decide +kernel
def t132268 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t132268_ok : checkTreeNode 11 72 11 [1,8,0,7,0,4,0,0,3,2] [10,6] [] t132268 = true := by
  decide +kernel
def t92585 : CertTree := (.branch false t132268 [(2,t132269),(4,t132270),(6,t132271),(7,t132272)])
theorem t92585_ok : checkTreeNode 11 72 10 [1,8,0,7,0,4,0,0,3,2] [6] [] t92585 = true := by
  dsimp only [t92585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132268_ok,t132269_ok,t132270_ok,t132271_ok,t132272_ok]
  decide +kernel
def t56008 : CertTree := (.dual 10000 [(909,p 0x2a51cc3c62906922082),(455,p 0x1e39cc34629048e1882),(454,p 0x1e39cc34629048a1082)] [])
theorem t56008_ok : checkTreeNode 11 72 9 [1,0,0,7,0,4,0,8,3,2] [6] [] t56008 = true := by
  decide +kernel
def t56007 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72906922082),(1,p 0x529438a1082)] [])
theorem t56007_ok : checkTreeNode 11 72 9 [1,0,0,7,0,4,8,0,3,2] [6] [] t56007 = true := by
  decide +kernel
def t56006 : CertTree := (.dual 10000 [(3333,p 0x153c739848a1082),(1667,p 0x3c739848a1082)] [])
theorem t56006_ok : checkTreeNode 11 72 9 [1,0,0,7,8,4,0,0,3,2] [6] [] t56006 = true := by
  decide +kernel
def t56005 : CertTree := (.dual 10000 [(714,p 0x55528e61e394818a3122082),(238,p 0x2a78e730d18a40e1882),(953,p 0x2a78e730d14a40e1882),(476,p 0x39ce14a50a1082)] [])
theorem t56005_ok : checkTreeNode 11 72 9 [1,0,8,7,0,4,0,0,3,2] [6] [] t56005 = true := by
  decide +kernel
def t56004 : CertTree := (.advance 0 2 t92585)
theorem t56004_ok : checkTreeNode 11 72 9 [1,8,0,7,0,4,0,0,3,2] [6] [] t56004 = true := by
  dsimp only [t56004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92585_ok]
  decide +kernel
def t56003 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t56003_ok : checkTreeNode 11 72 9 [1,0,0,7,0,4,0,0,3,2] [8,6] [] t56003 = true := by
  decide +kernel
def t28907 : CertTree := (.dual 8 [(1,p 0x54839879a5922082),(1,p 0x739c69238a1082)] [])
theorem t28907_ok : checkTreeNode 11 72 8 [1,0,0,0,0,4,0,7,3,2] [6] [] t28907 = true := by
  decide +kernel
def t28906 : CertTree := (.dual 10001 [(806,p 0xa94838a41879e6922082),(162,p 0xa94838841879648e1882),(645,p 0x842069238a1082),(968,p 0x842059238a1082),(645,p 0x59238a1082)] [])
theorem t28906_ok : checkTreeNode 11 72 8 [1,0,0,0,0,4,7,0,3,2] [6] [] t28906 = true := by
  decide +kernel
def t28905 : CertTree := (.dual 10000 [(769,p 0xaa639cc1ce51a58e1882),(385,p 0xaa639cc1ce51a48e1882),(769,p 0xa9e39cc1ce51a48e1882),(385,p 0xa9e39cc1ce51638e1882),(384,p 0x4cf1ce61638a1082)] [])
theorem t28905_ok : checkTreeNode 11 72 8 [1,0,0,0,7,4,0,0,3,2] [6] [] t28905 = true := by
  decide +kernel
def t28904 : CertTree := (.branch false t56003 [(1,t56004),(2,t56005),(4,t56006),(6,t56007),(7,t56008)])
theorem t28904_ok : checkTreeNode 11 72 8 [1,0,0,7,0,4,0,0,3,2] [6] [] t28904 = true := by
  dsimp only [t28904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56003_ok,t56004_ok,t56005_ok,t56006_ok,t56007_ok,t56008_ok]
  decide +kernel
def t28903 : CertTree := (.dual 16 [(1,p 0xaaa51cc3cf1883122082),(2,p 0xa9e39cc34b10830e1882),(1,p 0x2278e730d10840a1082)] [])
theorem t28903_ok : checkTreeNode 11 72 8 [1,0,7,0,0,4,0,0,3,2] [6] [] t28903 = true := by
  decide +kernel
def t28902 : CertTree := (.dual 4 [(1,p 0xa9e39cc3491c318818c2),(1,p 0x113c739869218c6),(2,p 0x2108)] [])
theorem t28902_ok : checkTreeNode 11 72 8 [1,7,0,0,0,4,0,0,3,2] [6] [] t28902 = true := by
  decide +kernel
def t28901 : CertTree := (.dual 30 [(1,p 0x1554a39889e6962882),(2,p 0x1554839879a5922082),(2,p 0x153c739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t28901_ok : checkTreeNode 11 72 8 [1,0,0,0,0,4,0,0,3,2] [7,6] [] t28901 = true := by
  decide +kernel
def t12067 : CertTree := (.branch false t28901 [(1,t28902),(2,t28903),(3,t28904),(4,t28905),(6,t28906),(7,t28907)])
theorem t12067_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,0,0,3,2] [6] [] t12067 = true := by
  dsimp only [t12067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28901_ok,t28902_ok,t28903_ok,t28904_ok,t28905_ok,t28906_ok,t28907_ok]
  decide +kernel
end Pure11L72
