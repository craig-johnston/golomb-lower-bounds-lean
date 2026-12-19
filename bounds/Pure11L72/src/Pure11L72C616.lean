import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207694 : CertTree := (.conflictDup 2 4 7 9)
theorem t207694_ok : checkTreeNode 11 72 14 [1,2,6,13,10,4,11,7,12,5] [] [] t207694 = true := by
  decide +kernel
def t207693 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207693_ok : checkTreeNode 11 72 14 [1,2,6,0,10,4,11,7,12,5] [13] [] t207693 = true := by
  decide +kernel
def t183477 : CertTree := (.conflictDup 3 6 6 8)
theorem t183477_ok : checkTreeNode 11 72 13 [1,2,0,9,6,4,7,12,8,5] [] [] t183477 = true := by
  decide +kernel
def t183476 : CertTree := (.conflictDup 0 3 3 5)
theorem t183476_ok : checkTreeNode 11 72 13 [1,2,12,9,6,4,7,0,8,5] [] [] t183476 = true := by
  decide +kernel
def t183475 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t183475_ok : checkTreeNode 11 72 13 [1,2,0,9,6,4,7,0,8,5] [12] [] t183475 = true := by
  decide +kernel
def t183474 : CertTree := (.conflictDup 4 7 8 10)
theorem t183474_ok : checkTreeNode 11 72 13 [1,2,0,8,6,4,7,9,12,5] [] [] t183474 = true := by
  decide +kernel
def t183473 : CertTree := (.conflictDup 2 4 5 8)
theorem t183473_ok : checkTreeNode 11 72 13 [1,2,12,8,6,4,7,9,0,5] [] [] t183473 = true := by
  decide +kernel
def t183472 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t183472_ok : checkTreeNode 11 72 13 [1,2,0,8,6,4,7,9,0,5] [12] [] t183472 = true := by
  decide +kernel
def t183471 : CertTree := (.conflictDup 4 6 8 10)
theorem t183471_ok : checkTreeNode 11 72 13 [1,2,6,0,12,4,10,7,11,5] [] [] t183471 = true := by
  decide +kernel
def t183470 : CertTree := (.conflictDup 2 4 7 9)
theorem t183470_ok : checkTreeNode 11 72 13 [1,2,6,12,0,4,10,7,11,5] [] [] t183470 = true := by
  decide +kernel
def t183469 : CertTree := (.dual 30 [(1,p 0x2278c41852082902),(2,p 0x1e68a41842082102),(2,p 0x1a2908),(1,p 0x162108)] [])
theorem t183469_ok : checkTreeNode 11 72 13 [1,2,6,0,0,4,10,7,11,5] [12] [] t183469 = true := by
  decide +kernel
def t183468 : CertTree := (.conflictDup 6 8 8 10)
theorem t183468_ok : checkTreeNode 11 72 13 [1,2,6,0,11,4,10,7,12,5] [] [] t183468 = true := by
  decide +kernel
def t183467 : CertTree := (.conflictDup 0 4 5 8)
theorem t183467_ok : checkTreeNode 11 72 13 [1,2,6,12,11,4,10,7,0,5] [] [] t183467 = true := by
  decide +kernel
def t183466 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t183466_ok : checkTreeNode 11 72 13 [1,2,6,0,11,4,10,7,0,5] [12] [] t183466 = true := by
  decide +kernel
def t183465 : CertTree := (.conflictDup 5 7 8 10)
theorem t183465_ok : checkTreeNode 11 72 13 [1,2,6,0,10,4,12,7,11,5] [] [] t183465 = true := by
  decide +kernel
def t183464 : CertTree := (.conflictDup 2 4 7 9)
theorem t183464_ok : checkTreeNode 11 72 13 [1,2,6,12,10,4,0,7,11,5] [] [] t183464 = true := by
  decide +kernel
def t183463 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t183463_ok : checkTreeNode 11 72 13 [1,2,6,0,10,4,0,7,11,5] [12] [] t183463 = true := by
  decide +kernel
def t183462 : CertTree := (.branch false t207693 [(3,t207694)])
theorem t183462_ok : checkTreeNode 11 72 13 [1,2,6,0,10,4,11,7,12,5] [] [] t183462 = true := by
  dsimp only [t183462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207693_ok,t207694_ok]
  decide +kernel
def t183461 : CertTree := (.conflictDup 2 4 6 8)
theorem t183461_ok : checkTreeNode 11 72 13 [1,2,6,12,10,4,11,7,0,5] [] [] t183461 = true := by
  decide +kernel
def t183460 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t183460_ok : checkTreeNode 11 72 13 [1,2,6,0,10,4,11,7,0,5] [12] [] t183460 = true := by
  decide +kernel
def t183459 : CertTree := (.conflictDup 2 4 8 10)
theorem t183459_ok : checkTreeNode 11 72 13 [1,2,6,11,10,4,0,7,12,5] [] [] t183459 = true := by
  decide +kernel
def t183458 : CertTree := (.conflictDup 1 4 6 8)
theorem t183458_ok : checkTreeNode 11 72 13 [1,2,6,11,10,4,12,7,0,5] [] [] t183458 = true := by
  decide +kernel
def t183457 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t183457_ok : checkTreeNode 11 72 13 [1,2,6,11,10,4,0,7,0,5] [12] [] t183457 = true := by
  decide +kernel
def t183456 : CertTree := (.conflictDup 0 4 7 9)
theorem t183456_ok : checkTreeNode 11 72 13 [1,2,6,10,11,4,0,7,12,5] [] [] t183456 = true := by
  decide +kernel
def t183455 : CertTree := (.conflictDup 0 4 6 8)
theorem t183455_ok : checkTreeNode 11 72 13 [1,2,6,10,11,4,12,7,0,5] [] [] t183455 = true := by
  decide +kernel
def t183454 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t183454_ok : checkTreeNode 11 72 13 [1,2,6,10,11,4,0,7,0,5] [12] [] t183454 = true := by
  decide +kernel
def t150988 : CertTree := (.conflictDup 3 5 6 8)
theorem t150988_ok : checkTreeNode 11 72 12 [1,2,0,11,6,4,9,8,7,5] [] [] t150988 = true := by
  decide +kernel
def t150987 : CertTree := (.conflictDup 1 3 5 7)
theorem t150987_ok : checkTreeNode 11 72 12 [1,2,11,0,6,4,9,8,7,5] [] [] t150987 = true := by
  decide +kernel
def t150986 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t150986_ok : checkTreeNode 11 72 12 [1,2,0,0,6,4,9,8,7,5] [11] [] t150986 = true := by
  decide +kernel
def t150985 : CertTree := (.conflictDup 4 7 7 10)
theorem t150985_ok : checkTreeNode 11 72 12 [1,2,0,8,6,4,11,9,7,5] [] [] t150985 = true := by
  decide +kernel
def t150984 : CertTree := (.conflictDup 1 4 7 10)
theorem t150984_ok : checkTreeNode 11 72 12 [1,2,11,8,6,4,0,9,7,5] [] [] t150984 = true := by
  decide +kernel
def t150983 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t150983_ok : checkTreeNode 11 72 12 [1,2,0,8,6,4,0,9,7,5] [11] [] t150983 = true := by
  decide +kernel
def t150982 : CertTree := (.conflictDup 3 6 7 9)
theorem t150982_ok : checkTreeNode 11 72 12 [1,2,0,8,6,4,9,11,7,5] [] [] t150982 = true := by
  decide +kernel
def t150981 : CertTree := (.conflictDup 1 3 5 7)
theorem t150981_ok : checkTreeNode 11 72 12 [1,2,11,8,6,4,9,0,7,5] [] [] t150981 = true := by
  decide +kernel
def t150980 : CertTree := (.dual 15 [(1,p 0x15290714830a41442083c718838c2)] [])
theorem t150980_ok : checkTreeNode 11 72 12 [1,2,0,8,6,4,9,0,7,5] [11] [] t150980 = true := by
  decide +kernel
def t150979 : CertTree := (.conflictDup 3 6 7 10)
theorem t150979_ok : checkTreeNode 11 72 12 [1,2,0,11,6,4,8,7,9,5] [] [] t150979 = true := by
  decide +kernel
def t150978 : CertTree := (.conflictDup 0 3 8 10)
theorem t150978_ok : checkTreeNode 11 72 12 [1,2,11,0,6,4,8,7,9,5] [] [] t150978 = true := by
  decide +kernel
def t150977 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t150977_ok : checkTreeNode 11 72 12 [1,2,0,0,6,4,8,7,9,5] [11] [] t150977 = true := by
  decide +kernel
def t150976 : CertTree := (.conflictDup 6 8 8 10)
theorem t150976_ok : checkTreeNode 11 72 12 [1,2,0,8,6,4,9,7,11,5] [] [] t150976 = true := by
  decide +kernel
def t150975 : CertTree := (.conflictDup 1 3 5 7)
theorem t150975_ok : checkTreeNode 11 72 12 [1,2,11,8,6,4,9,7,0,5] [] [] t150975 = true := by
  decide +kernel
def t150974 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t150974_ok : checkTreeNode 11 72 12 [1,2,0,8,6,4,9,7,0,5] [11] [] t150974 = true := by
  decide +kernel
def t150973 : CertTree := (.branch false t183475 [(2,t183476),(7,t183477)])
theorem t150973_ok : checkTreeNode 11 72 12 [1,2,0,9,6,4,7,0,8,5] [] [] t150973 = true := by
  dsimp only [t150973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183475_ok,t183476_ok,t183477_ok]
  decide +kernel
def t150972 : CertTree := (.branch false t183472 [(2,t183473),(8,t183474)])
theorem t150972_ok : checkTreeNode 11 72 12 [1,2,0,8,6,4,7,9,0,5] [] [] t150972 = true := by
  dsimp only [t150972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183472_ok,t183473_ok,t183474_ok]
  decide +kernel
def t150971 : CertTree := (.conflictDup 3 7 7 10)
theorem t150971_ok : checkTreeNode 11 72 12 [1,2,0,7,6,4,8,11,9,5] [] [] t150971 = true := by
  decide +kernel
def t150970 : CertTree := (.conflictDup 0 3 8 10)
theorem t150970_ok : checkTreeNode 11 72 12 [1,2,11,7,6,4,8,0,9,5] [] [] t150970 = true := by
  decide +kernel
def t150969 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150969_ok : checkTreeNode 11 72 12 [1,2,0,7,6,4,8,0,9,5] [11] [] t150969 = true := by
  decide +kernel
def t150968 : CertTree := (.conflictDup 2 4 7 9)
theorem t150968_ok : checkTreeNode 11 72 12 [1,2,11,6,8,4,9,7,10,5] [] [] t150968 = true := by
  decide +kernel
def t150967 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t150967_ok : checkTreeNode 11 72 12 [1,2,0,6,8,4,9,7,10,5] [11] [] t150967 = true := by
  decide +kernel
def t150966 : CertTree := (.conflictDup 5 7 8 10)
theorem t150966_ok : checkTreeNode 11 72 12 [1,2,6,0,0,4,11,7,10,5] [] [] t150966 = true := by
  decide +kernel
def t150965 : CertTree := (.conflictDup 4 6 8 10)
theorem t150965_ok : checkTreeNode 11 72 12 [1,2,6,0,11,4,0,7,10,5] [] [] t150965 = true := by
  decide +kernel
def t150964 : CertTree := (.conflictDup 2 4 7 9)
theorem t150964_ok : checkTreeNode 11 72 12 [1,2,6,11,0,4,0,7,10,5] [] [] t150964 = true := by
  decide +kernel
def t150963 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t150963_ok : checkTreeNode 11 72 12 [1,2,6,0,0,4,0,7,10,5] [11] [] t150963 = true := by
  decide +kernel
def t150962 : CertTree := (.branch false t183469 [(3,t183470),(4,t183471)])
theorem t150962_ok : checkTreeNode 11 72 12 [1,2,6,0,0,4,10,7,11,5] [] [] t150962 = true := by
  dsimp only [t150962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183469_ok,t183470_ok,t183471_ok]
  decide +kernel
def t150961 : CertTree := (.branch false t183466 [(3,t183467),(8,t183468)])
theorem t150961_ok : checkTreeNode 11 72 12 [1,2,6,0,11,4,10,7,0,5] [] [] t150961 = true := by
  dsimp only [t150961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183466_ok,t183467_ok,t183468_ok]
  decide +kernel
def t150960 : CertTree := (.conflictDup 2 4 6 8)
theorem t150960_ok : checkTreeNode 11 72 12 [1,2,6,11,0,4,10,7,0,5] [] [] t150960 = true := by
  decide +kernel
def t150959 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t150959_ok : checkTreeNode 11 72 12 [1,2,6,0,0,4,10,7,0,5] [11] [] t150959 = true := by
  decide +kernel
def t150958 : CertTree := (.branch false t183463 [(3,t183464),(6,t183465)])
theorem t150958_ok : checkTreeNode 11 72 12 [1,2,6,0,10,4,0,7,11,5] [] [] t150958 = true := by
  dsimp only [t150958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183463_ok,t183464_ok,t183465_ok]
  decide +kernel
def t150957 : CertTree := (.branch false t183460 [(3,t183461),(8,t183462)])
theorem t150957_ok : checkTreeNode 11 72 12 [1,2,6,0,10,4,11,7,0,5] [] [] t150957 = true := by
  dsimp only [t150957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183460_ok,t183461_ok,t183462_ok]
  decide +kernel
def t150956 : CertTree := (.branch false t183457 [(6,t183458),(8,t183459)])
theorem t150956_ok : checkTreeNode 11 72 12 [1,2,6,11,10,4,0,7,0,5] [] [] t150956 = true := by
  dsimp only [t150956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183457_ok,t183458_ok,t183459_ok]
  decide +kernel
def t150955 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t150955_ok : checkTreeNode 11 72 12 [1,2,6,0,10,4,0,7,0,5] [11] [] t150955 = true := by
  decide +kernel
def t150954 : CertTree := (.conflictDup 2 4 8 10)
theorem t150954_ok : checkTreeNode 11 72 12 [1,2,6,10,0,4,0,7,11,5] [] [] t150954 = true := by
  decide +kernel
def t150953 : CertTree := (.conflictDup 1 4 6 8)
theorem t150953_ok : checkTreeNode 11 72 12 [1,2,6,10,0,4,11,7,0,5] [] [] t150953 = true := by
  decide +kernel
def t150952 : CertTree := (.branch false t183454 [(6,t183455),(8,t183456)])
theorem t150952_ok : checkTreeNode 11 72 12 [1,2,6,10,11,4,0,7,0,5] [] [] t150952 = true := by
  dsimp only [t150952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183454_ok,t183455_ok,t183456_ok]
  decide +kernel
def t150951 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t150951_ok : checkTreeNode 11 72 12 [1,2,6,10,0,4,0,7,0,5] [11] [] t150951 = true := by
  decide +kernel
def t112280 : CertTree := (.branch false t150986 [(2,t150987),(3,t150988)])
theorem t112280_ok : checkTreeNode 11 72 11 [1,2,0,0,6,4,9,8,7,5] [] [] t112280 = true := by
  dsimp only [t112280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150986_ok,t150987_ok,t150988_ok]
  decide +kernel
def t112279 : CertTree := (.branch false t150983 [(2,t150984),(6,t150985)])
theorem t112279_ok : checkTreeNode 11 72 11 [1,2,0,8,6,4,0,9,7,5] [] [] t112279 = true := by
  dsimp only [t112279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150983_ok,t150984_ok,t150985_ok]
  decide +kernel
def t112278 : CertTree := (.branch false t150980 [(2,t150981),(7,t150982)])
theorem t112278_ok : checkTreeNode 11 72 11 [1,2,0,8,6,4,9,0,7,5] [] [] t112278 = true := by
  dsimp only [t112278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150980_ok,t150981_ok,t150982_ok]
  decide +kernel
def t112277 : CertTree := (.branch false t150977 [(2,t150978),(3,t150979)])
theorem t112277_ok : checkTreeNode 11 72 11 [1,2,0,0,6,4,8,7,9,5] [] [] t112277 = true := by
  dsimp only [t112277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150977_ok,t150978_ok,t150979_ok]
  decide +kernel
def t112276 : CertTree := (.branch false t150974 [(2,t150975),(8,t150976)])
theorem t112276_ok : checkTreeNode 11 72 11 [1,2,0,8,6,4,9,7,0,5] [] [] t112276 = true := by
  dsimp only [t112276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150974_ok,t150975_ok,t150976_ok]
  decide +kernel
def t112275 : CertTree := (.advance 5 7 t150973)
theorem t112275_ok : checkTreeNode 11 72 11 [1,2,0,9,6,4,7,0,8,5] [] [] t112275 = true := by
  dsimp only [t112275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150973_ok]
  decide +kernel
def t112274 : CertTree := (.advance 5 7 t150972)
theorem t112274_ok : checkTreeNode 11 72 11 [1,2,0,8,6,4,7,9,0,5] [] [] t112274 = true := by
  dsimp only [t112274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150972_ok]
  decide +kernel
def t112273 : CertTree := (.branch false t150969 [(2,t150970),(7,t150971)])
theorem t112273_ok : checkTreeNode 11 72 11 [1,2,0,7,6,4,8,0,9,5] [] [] t112273 = true := by
  dsimp only [t112273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150969_ok,t150970_ok,t150971_ok]
  decide +kernel
def t112272 : CertTree := (.conflictDup 3 6 7 10)
theorem t112272_ok : checkTreeNode 11 72 11 [1,2,0,6,10,4,9,8,7,5] [] [] t112272 = true := by
  decide +kernel
def t112271 : CertTree := (.conflictDup 1 3 8 10)
theorem t112271_ok : checkTreeNode 11 72 11 [1,2,10,6,0,4,9,8,7,5] [] [] t112271 = true := by
  decide +kernel
def t112270 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112270_ok : checkTreeNode 11 72 11 [1,2,0,6,0,4,9,8,7,5] [10] [] t112270 = true := by
  decide +kernel
def t112269 : CertTree := (.conflictDup 4 6 8 10)
theorem t112269_ok : checkTreeNode 11 72 11 [1,2,0,6,10,4,8,7,9,5] [] [] t112269 = true := by
  decide +kernel
def t112268 : CertTree := (.conflictDup 2 4 7 9)
theorem t112268_ok : checkTreeNode 11 72 11 [1,2,10,6,0,4,8,7,9,5] [] [] t112268 = true := by
  decide +kernel
def t112267 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112267_ok : checkTreeNode 11 72 11 [1,2,0,6,0,4,8,7,9,5] [10] [] t112267 = true := by
  decide +kernel
def t112266 : CertTree := (.branch false t150967 [(2,t150968)])
theorem t112266_ok : checkTreeNode 11 72 11 [1,2,0,6,8,4,9,7,10,5] [] [] t112266 = true := by
  dsimp only [t112266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150967_ok,t150968_ok]
  decide +kernel
def t112265 : CertTree := (.conflictDup 2 4 6 8)
theorem t112265_ok : checkTreeNode 11 72 11 [1,2,10,6,8,4,9,7,0,5] [] [] t112265 = true := by
  decide +kernel
def t112264 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112264_ok : checkTreeNode 11 72 11 [1,2,0,6,8,4,9,7,0,5] [10] [] t112264 = true := by
  decide +kernel
def t112263 : CertTree := (.conflictDup 3 5 6 8)
theorem t112263_ok : checkTreeNode 11 72 11 [1,2,0,6,10,4,7,9,8,5] [] [] t112263 = true := by
  decide +kernel
def t112262 : CertTree := (.conflictDup 0 3 8 10)
theorem t112262_ok : checkTreeNode 11 72 11 [1,2,10,6,0,4,7,9,8,5] [] [] t112262 = true := by
  decide +kernel
def t112261 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112261_ok : checkTreeNode 11 72 11 [1,2,0,6,0,4,7,9,8,5] [10] [] t112261 = true := by
  decide +kernel
def t112260 : CertTree := (.conflictDup 4 6 8 10)
theorem t112260_ok : checkTreeNode 11 72 11 [1,2,0,6,10,4,7,8,9,5] [] [] t112260 = true := by
  decide +kernel
def t112259 : CertTree := (.conflictDup 0 4 5 8)
theorem t112259_ok : checkTreeNode 11 72 11 [1,2,10,6,0,4,7,8,9,5] [] [] t112259 = true := by
  decide +kernel
def t112258 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112258_ok : checkTreeNode 11 72 11 [1,2,0,6,0,4,7,8,9,5] [10] [] t112258 = true := by
  decide +kernel
def t112257 : CertTree := (.conflictDup 4 7 7 9)
theorem t112257_ok : checkTreeNode 11 72 11 [1,2,0,6,8,4,7,9,10,5] [] [] t112257 = true := by
  decide +kernel
def t112256 : CertTree := (.conflictDup 2 4 6 8)
theorem t112256_ok : checkTreeNode 11 72 11 [1,2,10,6,8,4,7,9,0,5] [] [] t112256 = true := by
  decide +kernel
def t112255 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112255_ok : checkTreeNode 11 72 11 [1,2,0,6,8,4,7,9,0,5] [10] [] t112255 = true := by
  decide +kernel
def t112254 : CertTree := (.conflictDup 4 7 7 9)
theorem t112254_ok : checkTreeNode 11 72 11 [1,2,0,6,7,4,8,10,9,5] [] [] t112254 = true := by
  decide +kernel
def t112253 : CertTree := (.conflictDup 1 3 5 7)
theorem t112253_ok : checkTreeNode 11 72 11 [1,2,10,6,7,4,8,0,9,5] [] [] t112253 = true := by
  decide +kernel
def t112252 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t112252_ok : checkTreeNode 11 72 11 [1,2,0,6,7,4,8,0,9,5] [10] [] t112252 = true := by
  decide +kernel
def t112251 : CertTree := (.branch false t150963 [(3,t150964),(4,t150965),(6,t150966)])
theorem t112251_ok : checkTreeNode 11 72 11 [1,2,6,0,0,4,0,7,10,5] [] [] t112251 = true := by
  dsimp only [t112251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150963_ok,t150964_ok,t150965_ok,t150966_ok]
  decide +kernel
def t112250 : CertTree := (.branch false t150959 [(3,t150960),(4,t150961),(8,t150962)])
theorem t112250_ok : checkTreeNode 11 72 11 [1,2,6,0,0,4,10,7,0,5] [] [] t112250 = true := by
  dsimp only [t112250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150959_ok,t150960_ok,t150961_ok,t150962_ok]
  decide +kernel
def t112249 : CertTree := (.branch false t150955 [(3,t150956),(6,t150957),(8,t150958)])
theorem t112249_ok : checkTreeNode 11 72 11 [1,2,6,0,10,4,0,7,0,5] [] [] t112249 = true := by
  dsimp only [t112249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150955_ok,t150956_ok,t150957_ok,t150958_ok]
  decide +kernel
def t112248 : CertTree := (.branch false t150951 [(4,t150952),(6,t150953),(8,t150954)])
theorem t112248_ok : checkTreeNode 11 72 11 [1,2,6,10,0,4,0,7,0,5] [] [] t112248 = true := by
  dsimp only [t112248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150951_ok,t150952_ok,t150953_ok,t150954_ok]
  decide +kernel
def t112247 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t112247_ok : checkTreeNode 11 72 11 [1,2,6,0,0,4,0,7,0,5] [10] [] t112247 = true := by
  decide +kernel
def t111982 : CertTree := (.conflictDup 3 6 6 9)
theorem t111982_ok : checkTreeNode 11 72 11 [1,2,0,10,4,8,9,7,6,5] [] [] t111982 = true := by
  decide +kernel
def t111981 : CertTree := (.conflictDup 0 3 7 9)
theorem t111981_ok : checkTreeNode 11 72 11 [1,2,10,0,4,8,9,7,6,5] [] [] t111981 = true := by
  decide +kernel
def t111980 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t111980_ok : checkTreeNode 11 72 11 [1,2,0,0,4,8,9,7,6,5] [10] [] t111980 = true := by
  decide +kernel
def t111979 : CertTree := (.conflictDup 3 6 6 9)
theorem t111979_ok : checkTreeNode 11 72 11 [1,2,0,8,4,10,9,7,6,5] [] [] t111979 = true := by
  decide +kernel
def t111978 : CertTree := (.conflictDup 2 4 7 10)
theorem t111978_ok : checkTreeNode 11 72 11 [1,2,10,8,4,0,9,7,6,5] [] [] t111978 = true := by
  decide +kernel
def t111977 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2),(1,p 0x318c)] [])
theorem t111977_ok : checkTreeNode 11 72 11 [1,2,0,8,4,0,9,7,6,5] [10] [] t111977 = true := by
  decide +kernel
def t111976 : CertTree := (.conflictDup 3 5 7 9)
theorem t111976_ok : checkTreeNode 11 72 11 [1,2,0,10,4,9,7,8,6,5] [] [] t111976 = true := by
  decide +kernel
def t111975 : CertTree := (.conflictDup 0 3 4 6)
theorem t111975_ok : checkTreeNode 11 72 11 [1,2,10,0,4,9,7,8,6,5] [] [] t111975 = true := by
  decide +kernel
def t111974 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t111974_ok : checkTreeNode 11 72 11 [1,2,0,0,4,9,7,8,6,5] [10] [] t111974 = true := by
  decide +kernel
def t111973 : CertTree := (.conflictDup 4 6 7 9)
theorem t111973_ok : checkTreeNode 11 72 11 [1,2,0,9,4,10,7,8,6,5] [] [] t111973 = true := by
  decide +kernel
def t111972 : CertTree := (.conflictDup 2 4 7 10)
theorem t111972_ok : checkTreeNode 11 72 11 [1,2,10,9,4,0,7,8,6,5] [] [] t111972 = true := by
  decide +kernel
def t111971 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111971_ok : checkTreeNode 11 72 11 [1,2,0,9,4,0,7,8,6,5] [10] [] t111971 = true := by
  decide +kernel
def t111970 : CertTree := (.conflictDup 3 6 7 10)
theorem t111970_ok : checkTreeNode 11 72 11 [1,2,0,9,4,8,7,10,6,5] [] [] t111970 = true := by
  decide +kernel
def t111969 : CertTree := (.conflictDup 2 4 4 7)
theorem t111969_ok : checkTreeNode 11 72 11 [1,2,10,9,4,8,7,0,6,5] [] [] t111969 = true := by
  decide +kernel
def t111968 : CertTree := (.dual 10004 [(667,p 0x15290714830a41442083c618830c2),(1333,p 0x842018c6)] [])
theorem t111968_ok : checkTreeNode 11 72 11 [1,2,0,9,4,8,7,0,6,5] [10] [] t111968 = true := by
  decide +kernel
def t111967 : CertTree := (.conflictDup 3 6 6 9)
theorem t111967_ok : checkTreeNode 11 72 11 [1,2,0,8,4,10,7,9,6,5] [] [] t111967 = true := by
  decide +kernel
def t111966 : CertTree := (.conflictDup 1 4 7 10)
theorem t111966_ok : checkTreeNode 11 72 11 [1,2,10,8,4,0,7,9,6,5] [] [] t111966 = true := by
  decide +kernel
def t111965 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t111965_ok : checkTreeNode 11 72 11 [1,2,0,8,4,0,7,9,6,5] [10] [] t111965 = true := by
  decide +kernel
def t111964 : CertTree := (.conflictDup 3 6 7 10)
theorem t111964_ok : checkTreeNode 11 72 11 [1,2,0,8,4,9,7,10,6,5] [] [] t111964 = true := by
  decide +kernel
def t111963 : CertTree := (.conflictDup 1 4 4 7)
theorem t111963_ok : checkTreeNode 11 72 11 [1,2,10,8,4,9,7,0,6,5] [] [] t111963 = true := by
  decide +kernel
def t111962 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t111962_ok : checkTreeNode 11 72 11 [1,2,0,8,4,9,7,0,6,5] [10] [] t111962 = true := by
  decide +kernel
def t72884 : CertTree := (.advance 4 6 t112280)
theorem t72884_ok : checkTreeNode 11 72 10 [1,2,0,0,6,4,9,8,7,5] [] [] t72884 = true := by
  dsimp only [t72884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112280_ok]
  decide +kernel
def t72883 : CertTree := (.conflictDup 3 5 7 9)
theorem t72883_ok : checkTreeNode 11 72 10 [1,2,0,9,6,4,0,8,7,5] [] [] t72883 = true := by
  decide +kernel
def t72882 : CertTree := (.conflictDup 0 3 8 10)
theorem t72882_ok : checkTreeNode 11 72 10 [1,2,9,0,6,4,0,8,7,5] [] [] t72882 = true := by
  decide +kernel
def t72881 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t72881_ok : checkTreeNode 11 72 10 [1,2,0,0,6,4,0,8,7,5] [9] [] t72881 = true := by
  decide +kernel
def t72880 : CertTree := (.advance 4 6 t112279)
theorem t72880_ok : checkTreeNode 11 72 10 [1,2,0,8,6,4,0,9,7,5] [] [] t72880 = true := by
  dsimp only [t72880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112279_ok]
  decide +kernel
def t72879 : CertTree := (.advance 4 6 t112278)
theorem t72879_ok : checkTreeNode 11 72 10 [1,2,0,8,6,4,9,0,7,5] [] [] t72879 = true := by
  dsimp only [t72879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112278_ok]
  decide +kernel
def t72878 : CertTree := (.conflictDup 0 3 8 10)
theorem t72878_ok : checkTreeNode 11 72 10 [1,2,9,8,6,4,0,0,7,5] [] [] t72878 = true := by
  decide +kernel
def t72877 : CertTree := (.dual 10004 [(667,p 0x2aa90730839441c834618830c2),(2000,p 0x44739c18c6),(1333,p 0x2239ce),(667,p 0x4210)] [])
theorem t72877_ok : checkTreeNode 11 72 10 [1,2,0,8,6,4,0,0,7,5] [9] [] t72877 = true := by
  decide +kernel
def t72876 : CertTree := (.conflictDup 5 7 8 10)
theorem t72876_ok : checkTreeNode 11 72 10 [1,2,0,0,6,4,9,7,8,5] [] [] t72876 = true := by
  decide +kernel
def t72875 : CertTree := (.conflictDup 3 5 7 9)
theorem t72875_ok : checkTreeNode 11 72 10 [1,2,0,9,6,4,0,7,8,5] [] [] t72875 = true := by
  decide +kernel
def t72874 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t72874_ok : checkTreeNode 11 72 10 [1,2,9,0,6,4,0,7,8,5] [] [] t72874 = true := by
  decide +kernel
def t72873 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t72873_ok : checkTreeNode 11 72 10 [1,2,0,0,6,4,0,7,8,5] [9] [] t72873 = true := by
  decide +kernel
def t72872 : CertTree := (.advance 4 6 t112277)
theorem t72872_ok : checkTreeNode 11 72 10 [1,2,0,0,6,4,8,7,9,5] [] [] t72872 = true := by
  dsimp only [t72872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112277_ok]
  decide +kernel
def t72871 : CertTree := (.conflictDup 3 5 6 8)
theorem t72871_ok : checkTreeNode 11 72 10 [1,2,0,9,6,4,8,7,0,5] [] [] t72871 = true := by
  decide +kernel
def t72870 : CertTree := (.conflictDup 0 3 5 7)
theorem t72870_ok : checkTreeNode 11 72 10 [1,2,9,0,6,4,8,7,0,5] [] [] t72870 = true := by
  decide +kernel
def t72869 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t72869_ok : checkTreeNode 11 72 10 [1,2,0,0,6,4,8,7,0,5] [9] [] t72869 = true := by
  decide +kernel
def t72868 : CertTree := (.conflictDup 3 5 8 10)
theorem t72868_ok : checkTreeNode 11 72 10 [1,2,0,8,6,4,0,7,9,5] [] [] t72868 = true := by
  decide +kernel
def t72867 : CertTree := (.advance 4 6 t112276)
theorem t72867_ok : checkTreeNode 11 72 10 [1,2,0,8,6,4,9,7,0,5] [] [] t72867 = true := by
  dsimp only [t72867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112276_ok]
  decide +kernel
def t72866 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t72866_ok : checkTreeNode 11 72 10 [1,2,9,8,6,4,0,7,0,5] [] [] t72866 = true := by
  decide +kernel
def t72865 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72865_ok : checkTreeNode 11 72 10 [1,2,0,8,6,4,0,7,0,5] [9] [] t72865 = true := by
  decide +kernel
def t72864 : CertTree := (.conflictDup 4 7 7 9)
theorem t72864_ok : checkTreeNode 11 72 10 [1,2,0,0,6,4,7,9,8,5] [] [] t72864 = true := by
  decide +kernel
def t72863 : CertTree := (.advance 4 6 t112275)
theorem t72863_ok : checkTreeNode 11 72 10 [1,2,0,9,6,4,7,0,8,5] [] [] t72863 = true := by
  dsimp only [t72863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112275_ok]
  decide +kernel
def t72862 : CertTree := (.conflictDup 1 3 5 7)
theorem t72862_ok : checkTreeNode 11 72 10 [1,2,9,0,6,4,7,0,8,5] [] [] t72862 = true := by
  decide +kernel
def t72861 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t72861_ok : checkTreeNode 11 72 10 [1,2,0,0,6,4,7,0,8,5] [9] [] t72861 = true := by
  decide +kernel
def t72860 : CertTree := (.conflictDup 4 7 7 9)
theorem t72860_ok : checkTreeNode 11 72 10 [1,2,0,0,6,4,7,8,9,5] [] [] t72860 = true := by
  decide +kernel
def t72859 : CertTree := (.conflictDup 3 5 6 8)
theorem t72859_ok : checkTreeNode 11 72 10 [1,2,0,9,6,4,7,8,0,5] [] [] t72859 = true := by
  decide +kernel
def t72858 : CertTree := (.conflictDup 1 3 5 7)
theorem t72858_ok : checkTreeNode 11 72 10 [1,2,9,0,6,4,7,8,0,5] [] [] t72858 = true := by
  decide +kernel
def t72857 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t72857_ok : checkTreeNode 11 72 10 [1,2,0,0,6,4,7,8,0,5] [9] [] t72857 = true := by
  decide +kernel
def t72856 : CertTree := (.conflictDup 3 5 8 10)
theorem t72856_ok : checkTreeNode 11 72 10 [1,2,0,8,6,4,7,0,9,5] [] [] t72856 = true := by
  decide +kernel
def t72855 : CertTree := (.advance 4 6 t112274)
theorem t72855_ok : checkTreeNode 11 72 10 [1,2,0,8,6,4,7,9,0,5] [] [] t72855 = true := by
  dsimp only [t72855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112274_ok]
  decide +kernel
def t72854 : CertTree := (.conflictDup 1 3 5 7)
theorem t72854_ok : checkTreeNode 11 72 10 [1,2,9,8,6,4,7,0,0,5] [] [] t72854 = true := by
  decide +kernel
def t72853 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t72853_ok : checkTreeNode 11 72 10 [1,2,0,8,6,4,7,0,0,5] [9] [] t72853 = true := by
  decide +kernel
def t72852 : CertTree := (.conflictDup 3 6 7 9)
theorem t72852_ok : checkTreeNode 11 72 10 [1,2,0,7,6,4,0,8,9,5] [] [] t72852 = true := by
  decide +kernel
def t72851 : CertTree := (.conflictDup 3 6 6 8)
theorem t72851_ok : checkTreeNode 11 72 10 [1,2,0,7,6,4,9,8,0,5] [] [] t72851 = true := by
  decide +kernel
def t72850 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t72850_ok : checkTreeNode 11 72 10 [1,2,9,7,6,4,0,8,0,5] [] [] t72850 = true := by
  decide +kernel
def t72849 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72849_ok : checkTreeNode 11 72 10 [1,2,0,7,6,4,0,8,0,5] [9] [] t72849 = true := by
  decide +kernel
def t72848 : CertTree := (.advance 4 6 t112273)
theorem t72848_ok : checkTreeNode 11 72 10 [1,2,0,7,6,4,8,0,9,5] [] [] t72848 = true := by
  dsimp only [t72848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112273_ok]
  decide +kernel
def t72847 : CertTree := (.conflictDup 3 6 6 8)
theorem t72847_ok : checkTreeNode 11 72 10 [1,2,0,7,6,4,8,9,0,5] [] [] t72847 = true := by
  decide +kernel
def t72846 : CertTree := (.conflictDup 0 3 5 7)
theorem t72846_ok : checkTreeNode 11 72 10 [1,2,9,7,6,4,8,0,0,5] [] [] t72846 = true := by
  decide +kernel
def t72845 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t72845_ok : checkTreeNode 11 72 10 [1,2,0,7,6,4,8,0,0,5] [9] [] t72845 = true := by
  decide +kernel
def t72844 : CertTree := (.branch false t112270 [(2,t112271),(4,t112272)])
theorem t72844_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,9,8,7,5] [] [] t72844 = true := by
  dsimp only [t72844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112270_ok,t112271_ok,t112272_ok]
  decide +kernel
def t72843 : CertTree := (.conflictDup 3 5 7 9)
theorem t72843_ok : checkTreeNode 11 72 10 [1,2,0,6,9,4,0,8,7,5] [] [] t72843 = true := by
  decide +kernel
def t72842 : CertTree := (.conflictDup 0 3 8 10)
theorem t72842_ok : checkTreeNode 11 72 10 [1,2,9,6,0,4,0,8,7,5] [] [] t72842 = true := by
  decide +kernel
def t72841 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t72841_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,0,8,7,5] [9] [] t72841 = true := by
  decide +kernel
def t72840 : CertTree := (.conflictDup 5 7 8 10)
theorem t72840_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,9,7,8,5] [] [] t72840 = true := by
  decide +kernel
def t72839 : CertTree := (.conflictDup 4 6 8 10)
theorem t72839_ok : checkTreeNode 11 72 10 [1,2,0,6,9,4,0,7,8,5] [] [] t72839 = true := by
  decide +kernel
def t72838 : CertTree := (.conflictDup 2 4 7 9)
theorem t72838_ok : checkTreeNode 11 72 10 [1,2,9,6,0,4,0,7,8,5] [] [] t72838 = true := by
  decide +kernel
def t72837 : CertTree := (.dual 7 [(1,p 0x1520e61e31482c418820c2)] [])
theorem t72837_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,0,7,8,5] [9] [] t72837 = true := by
  decide +kernel
def t72836 : CertTree := (.branch false t112267 [(2,t112268),(4,t112269)])
theorem t72836_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,8,7,9,5] [] [] t72836 = true := by
  dsimp only [t72836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112267_ok,t112268_ok,t112269_ok]
  decide +kernel
def t72835 : CertTree := (.conflictDup 3 5 6 8)
theorem t72835_ok : checkTreeNode 11 72 10 [1,2,0,6,9,4,8,7,0,5] [] [] t72835 = true := by
  decide +kernel
def t72834 : CertTree := (.conflictDup 2 4 6 8)
theorem t72834_ok : checkTreeNode 11 72 10 [1,2,9,6,0,4,8,7,0,5] [] [] t72834 = true := by
  decide +kernel
def t72833 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t72833_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,8,7,0,5] [9] [] t72833 = true := by
  decide +kernel
def t72832 : CertTree := (.conflictDup 3 5 8 10)
theorem t72832_ok : checkTreeNode 11 72 10 [1,2,0,6,8,4,0,7,9,5] [] [] t72832 = true := by
  decide +kernel
def t72831 : CertTree := (.branch false t112264 [(2,t112265),(8,t112266)])
theorem t72831_ok : checkTreeNode 11 72 10 [1,2,0,6,8,4,9,7,0,5] [] [] t72831 = true := by
  dsimp only [t72831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112264_ok,t112265_ok,t112266_ok]
  decide +kernel
def t72830 : CertTree := (.conflictDup 0 3 4 6)
theorem t72830_ok : checkTreeNode 11 72 10 [1,2,9,6,8,4,0,7,0,5] [] [] t72830 = true := by
  decide +kernel
def t72829 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72829_ok : checkTreeNode 11 72 10 [1,2,0,6,8,4,0,7,0,5] [9] [] t72829 = true := by
  decide +kernel
def t72828 : CertTree := (.branch false t112261 [(2,t112262),(4,t112263)])
theorem t72828_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,7,9,8,5] [] [] t72828 = true := by
  dsimp only [t72828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112261_ok,t112262_ok,t112263_ok]
  decide +kernel
def t72827 : CertTree := (.conflictDup 4 6 8 10)
theorem t72827_ok : checkTreeNode 11 72 10 [1,2,0,6,9,4,7,0,8,5] [] [] t72827 = true := by
  decide +kernel
def t72826 : CertTree := (.conflictDup 1 3 5 7)
theorem t72826_ok : checkTreeNode 11 72 10 [1,2,9,6,0,4,7,0,8,5] [] [] t72826 = true := by
  decide +kernel
def t72825 : CertTree := (.dual 9999 [(833,p 0x2a520e29061e394834618820c2),(278,p 0x2a520e29061e394824418820c2)] [])
theorem t72825_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,7,0,8,5] [9] [] t72825 = true := by
  decide +kernel
def t72824 : CertTree := (.branch false t112258 [(2,t112259),(4,t112260)])
theorem t72824_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,7,8,9,5] [] [] t72824 = true := by
  dsimp only [t72824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112258_ok,t112259_ok,t112260_ok]
  decide +kernel
def t72823 : CertTree := (.conflictDup 3 5 6 8)
theorem t72823_ok : checkTreeNode 11 72 10 [1,2,0,6,9,4,7,8,0,5] [] [] t72823 = true := by
  decide +kernel
def t72822 : CertTree := (.conflictDup 2 4 6 8)
theorem t72822_ok : checkTreeNode 11 72 10 [1,2,9,6,0,4,7,8,0,5] [] [] t72822 = true := by
  decide +kernel
def t72821 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t72821_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,7,8,0,5] [9] [] t72821 = true := by
  decide +kernel
def t72820 : CertTree := (.conflictDup 3 5 8 10)
theorem t72820_ok : checkTreeNode 11 72 10 [1,2,0,6,8,4,7,0,9,5] [] [] t72820 = true := by
  decide +kernel
def t72819 : CertTree := (.branch false t112255 [(2,t112256),(8,t112257)])
theorem t72819_ok : checkTreeNode 11 72 10 [1,2,0,6,8,4,7,9,0,5] [] [] t72819 = true := by
  dsimp only [t72819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112255_ok,t112256_ok,t112257_ok]
  decide +kernel
def t72818 : CertTree := (.conflictDup 1 3 5 7)
theorem t72818_ok : checkTreeNode 11 72 10 [1,2,9,6,8,4,7,0,0,5] [] [] t72818 = true := by
  decide +kernel
def t72817 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t72817_ok : checkTreeNode 11 72 10 [1,2,0,6,8,4,7,0,0,5] [9] [] t72817 = true := by
  decide +kernel
def t72816 : CertTree := (.conflictDup 3 6 7 9)
theorem t72816_ok : checkTreeNode 11 72 10 [1,2,0,6,7,4,0,8,9,5] [] [] t72816 = true := by
  decide +kernel
def t72815 : CertTree := (.conflictDup 3 6 6 8)
theorem t72815_ok : checkTreeNode 11 72 10 [1,2,0,6,7,4,9,8,0,5] [] [] t72815 = true := by
  decide +kernel
def t72814 : CertTree := (.conflictDup 1 3 4 6)
theorem t72814_ok : checkTreeNode 11 72 10 [1,2,9,6,7,4,0,8,0,5] [] [] t72814 = true := by
  decide +kernel
def t72813 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72813_ok : checkTreeNode 11 72 10 [1,2,0,6,7,4,0,8,0,5] [9] [] t72813 = true := by
  decide +kernel
def t72812 : CertTree := (.branch false t112252 [(2,t112253),(7,t112254)])
theorem t72812_ok : checkTreeNode 11 72 10 [1,2,0,6,7,4,8,0,9,5] [] [] t72812 = true := by
  dsimp only [t72812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112252_ok,t112253_ok,t112254_ok]
  decide +kernel
def t72811 : CertTree := (.conflictDup 3 6 6 8)
theorem t72811_ok : checkTreeNode 11 72 10 [1,2,0,6,7,4,8,9,0,5] [] [] t72811 = true := by
  decide +kernel
def t72810 : CertTree := (.conflictDup 0 3 5 7)
theorem t72810_ok : checkTreeNode 11 72 10 [1,2,9,6,7,4,8,0,0,5] [] [] t72810 = true := by
  decide +kernel
def t72809 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t72809_ok : checkTreeNode 11 72 10 [1,2,0,6,7,4,8,0,0,5] [9] [] t72809 = true := by
  decide +kernel
def t72808 : CertTree := (.branch false t112247 [(3,t112248),(4,t112249),(6,t112250),(8,t112251)])
theorem t72808_ok : checkTreeNode 11 72 10 [1,2,6,0,0,4,0,7,0,5] [] [] t72808 = true := by
  dsimp only [t72808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112247_ok,t112248_ok,t112249_ok,t112250_ok,t112251_ok]
  decide +kernel
def t72528 : CertTree := (.conflictDup 4 6 7 9)
theorem t72528_ok : checkTreeNode 11 72 10 [1,2,0,0,4,9,8,7,6,5] [] [] t72528 = true := by
  decide +kernel
def t72527 : CertTree := (.conflictDup 3 5 7 9)
theorem t72527_ok : checkTreeNode 11 72 10 [1,2,0,9,4,0,8,7,6,5] [] [] t72527 = true := by
  decide +kernel
def t72526 : CertTree := (.conflictDup 1 3 8 10)
theorem t72526_ok : checkTreeNode 11 72 10 [1,2,9,0,4,0,8,7,6,5] [] [] t72526 = true := by
  decide +kernel
def t72525 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72525_ok : checkTreeNode 11 72 10 [1,2,0,0,4,0,8,7,6,5] [9] [] t72525 = true := by
  decide +kernel
def t72524 : CertTree := (.branch false t111980 [(2,t111981),(3,t111982)])
theorem t72524_ok : checkTreeNode 11 72 10 [1,2,0,0,4,8,9,7,6,5] [] [] t72524 = true := by
  dsimp only [t72524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111980_ok,t111981_ok,t111982_ok]
  decide +kernel
def t72523 : CertTree := (.conflictDup 3 5 7 9)
theorem t72523_ok : checkTreeNode 11 72 10 [1,2,0,9,4,8,0,7,6,5] [] [] t72523 = true := by
  decide +kernel
def t72522 : CertTree := (.conflictDup 1 3 8 10)
theorem t72522_ok : checkTreeNode 11 72 10 [1,2,9,0,4,8,0,7,6,5] [] [] t72522 = true := by
  decide +kernel
def t72521 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t72521_ok : checkTreeNode 11 72 10 [1,2,0,0,4,8,0,7,6,5] [9] [] t72521 = true := by
  decide +kernel
def t72520 : CertTree := (.branch false t111977 [(2,t111978),(5,t111979)])
theorem t72520_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,9,7,6,5] [] [] t72520 = true := by
  dsimp only [t72520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111977_ok,t111978_ok,t111979_ok]
  decide +kernel
def t72519 : CertTree := (.conflictDup 4 6 7 9)
theorem t72519_ok : checkTreeNode 11 72 10 [1,2,0,8,4,9,0,7,6,5] [] [] t72519 = true := by
  decide +kernel
def t72518 : CertTree := (.conflictDup 1 3 8 10)
theorem t72518_ok : checkTreeNode 11 72 10 [1,2,9,8,4,0,0,7,6,5] [] [] t72518 = true := by
  decide +kernel
def t72517 : CertTree := (.dual 8 [(1,p 0x1544731431882c418820c2),(1,p 0xf34631418c6)] [])
theorem t72517_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,0,7,6,5] [9] [] t72517 = true := by
  decide +kernel
def t72516 : CertTree := (.branch false t111974 [(2,t111975),(3,t111976)])
theorem t72516_ok : checkTreeNode 11 72 10 [1,2,0,0,4,9,7,8,6,5] [] [] t72516 = true := by
  dsimp only [t72516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111974_ok,t111975_ok,t111976_ok]
  decide +kernel
def t72515 : CertTree := (.branch false t111971 [(2,t111972),(5,t111973)])
theorem t72515_ok : checkTreeNode 11 72 10 [1,2,0,9,4,0,7,8,6,5] [] [] t72515 = true := by
  dsimp only [t72515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111971_ok,t111972_ok,t111973_ok]
  decide +kernel
def t72514 : CertTree := (.conflictDup 1 3 8 10)
theorem t72514_ok : checkTreeNode 11 72 10 [1,2,9,0,4,0,7,8,6,5] [] [] t72514 = true := by
  decide +kernel
def t72513 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72513_ok : checkTreeNode 11 72 10 [1,2,0,0,4,0,7,8,6,5] [9] [] t72513 = true := by
  decide +kernel
def t72512 : CertTree := (.conflictDup 5 7 7 9)
theorem t72512_ok : checkTreeNode 11 72 10 [1,2,0,0,4,8,7,9,6,5] [] [] t72512 = true := by
  decide +kernel
def t72511 : CertTree := (.branch false t111968 [(2,t111969),(7,t111970)])
theorem t72511_ok : checkTreeNode 11 72 10 [1,2,0,9,4,8,7,0,6,5] [] [] t72511 = true := by
  dsimp only [t72511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111968_ok,t111969_ok,t111970_ok]
  decide +kernel
def t72510 : CertTree := (.conflictDup 1 3 8 10)
theorem t72510_ok : checkTreeNode 11 72 10 [1,2,9,0,4,8,7,0,6,5] [] [] t72510 = true := by
  decide +kernel
def t72509 : CertTree := (.dual 9999 [(294,p 0x2a520e29061482913c718830c2),(294,p 0x2a520e290614828f34618828c2),(883,p 0x990838b1c318818c2)] [])
theorem t72509_ok : checkTreeNode 11 72 10 [1,2,0,0,4,8,7,0,6,5] [9] [] t72509 = true := by
  decide +kernel
def t72508 : CertTree := (.branch false t111965 [(2,t111966),(5,t111967)])
theorem t72508_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,7,9,6,5] [] [] t72508 = true := by
  dsimp only [t72508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111965_ok,t111966_ok,t111967_ok]
  decide +kernel
def t72507 : CertTree := (.branch false t111962 [(2,t111963),(7,t111964)])
theorem t72507_ok : checkTreeNode 11 72 10 [1,2,0,8,4,9,7,0,6,5] [] [] t72507 = true := by
  dsimp only [t72507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111962_ok,t111963_ok,t111964_ok]
  decide +kernel
def t72506 : CertTree := (.conflictDup 1 3 8 10)
theorem t72506_ok : checkTreeNode 11 72 10 [1,2,9,8,4,0,7,0,6,5] [] [] t72506 = true := by
  decide +kernel
def t72505 : CertTree := (.dual 10000 [(833,p 0x2a520e44831439882c518828c2),(834,p 0x1521071e398a1c318818c2)] [])
theorem t72505_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,7,0,6,5] [9] [] t72505 = true := by
  decide +kernel
def t40582 : CertTree := (.branch false t72881 [(2,t72882),(3,t72883),(6,t72884)])
theorem t40582_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,0,8,7,5] [] [] t40582 = true := by
  dsimp only [t40582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72881_ok,t72882_ok,t72883_ok,t72884_ok]
  decide +kernel
def t40581 : CertTree := (.conflictDup 5 7 8 10)
theorem t40581_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,8,0,7,5] [] [] t40581 = true := by
  decide +kernel
def t40580 : CertTree := (.branch false t72877 [(2,t72878),(6,t72879),(7,t72880)])
theorem t40580_ok : checkTreeNode 11 72 9 [1,2,0,8,6,4,0,0,7,5] [] [] t40580 = true := by
  dsimp only [t40580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72877_ok,t72878_ok,t72879_ok,t72880_ok]
  decide +kernel
def t40579 : CertTree := (.conflictDup 1 3 4 6)
theorem t40579_ok : checkTreeNode 11 72 9 [1,2,8,0,6,4,0,0,7,5] [] [] t40579 = true := by
  decide +kernel
def t40578 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t40578_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,0,0,7,5] [8] [] t40578 = true := by
  decide +kernel
def t40577 : CertTree := (.branch false t72873 [(2,t72874),(3,t72875),(6,t72876)])
theorem t40577_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,0,7,8,5] [] [] t40577 = true := by
  dsimp only [t40577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72873_ok,t72874_ok,t72875_ok,t72876_ok]
  decide +kernel
def t40576 : CertTree := (.branch false t72869 [(2,t72870),(3,t72871),(8,t72872)])
theorem t40576_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,8,7,0,5] [] [] t40576 = true := by
  dsimp only [t40576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72869_ok,t72870_ok,t72871_ok,t72872_ok]
  decide +kernel
def t40575 : CertTree := (.branch false t72865 [(2,t72866),(6,t72867),(8,t72868)])
theorem t40575_ok : checkTreeNode 11 72 9 [1,2,0,8,6,4,0,7,0,5] [] [] t40575 = true := by
  dsimp only [t40575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72865_ok,t72866_ok,t72867_ok,t72868_ok]
  decide +kernel
def t40574 : CertTree := (.conflictDup 1 3 4 6)
theorem t40574_ok : checkTreeNode 11 72 9 [1,2,8,0,6,4,0,7,0,5] [] [] t40574 = true := by
  decide +kernel
def t40573 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t40573_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,0,7,0,5] [8] [] t40573 = true := by
  decide +kernel
def t40572 : CertTree := (.branch false t72861 [(2,t72862),(3,t72863),(7,t72864)])
theorem t40572_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,7,0,8,5] [] [] t40572 = true := by
  dsimp only [t40572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72861_ok,t72862_ok,t72863_ok,t72864_ok]
  decide +kernel
def t40571 : CertTree := (.branch false t72857 [(2,t72858),(3,t72859),(8,t72860)])
theorem t40571_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,7,8,0,5] [] [] t40571 = true := by
  dsimp only [t40571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72857_ok,t72858_ok,t72859_ok,t72860_ok]
  decide +kernel
def t40570 : CertTree := (.branch false t72853 [(2,t72854),(7,t72855),(8,t72856)])
theorem t40570_ok : checkTreeNode 11 72 9 [1,2,0,8,6,4,7,0,0,5] [] [] t40570 = true := by
  dsimp only [t40570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72853_ok,t72854_ok,t72855_ok,t72856_ok]
  decide +kernel
def t40569 : CertTree := (.conflictDup 0 3 5 7)
theorem t40569_ok : checkTreeNode 11 72 9 [1,2,8,0,6,4,7,0,0,5] [] [] t40569 = true := by
  decide +kernel
def t40568 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t40568_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,7,0,0,5] [8] [] t40568 = true := by
  decide +kernel
def t40567 : CertTree := (.conflictDup 3 5 8 10)
theorem t40567_ok : checkTreeNode 11 72 9 [1,2,0,7,6,4,0,0,8,5] [] [] t40567 = true := by
  decide +kernel
def t40566 : CertTree := (.branch false t72849 [(2,t72850),(6,t72851),(8,t72852)])
theorem t40566_ok : checkTreeNode 11 72 9 [1,2,0,7,6,4,0,8,0,5] [] [] t40566 = true := by
  dsimp only [t40566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72849_ok,t72850_ok,t72851_ok,t72852_ok]
  decide +kernel
def t40565 : CertTree := (.branch false t72845 [(2,t72846),(7,t72847),(8,t72848)])
theorem t40565_ok : checkTreeNode 11 72 9 [1,2,0,7,6,4,8,0,0,5] [] [] t40565 = true := by
  dsimp only [t40565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72845_ok,t72846_ok,t72847_ok,t72848_ok]
  decide +kernel
def t40564 : CertTree := (.conflictDup 1 3 4 6)
theorem t40564_ok : checkTreeNode 11 72 9 [1,2,8,7,6,4,0,0,0,5] [] [] t40564 = true := by
  decide +kernel
def t40563 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t40563_ok : checkTreeNode 11 72 9 [1,2,0,7,6,4,0,0,0,5] [8] [] t40563 = true := by
  decide +kernel
def t40562 : CertTree := (.branch false t72841 [(2,t72842),(4,t72843),(6,t72844)])
theorem t40562_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,0,8,7,5] [] [] t40562 = true := by
  dsimp only [t40562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72841_ok,t72842_ok,t72843_ok,t72844_ok]
  decide +kernel
def t40561 : CertTree := (.conflictDup 5 7 8 10)
theorem t40561_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,8,0,7,5] [] [] t40561 = true := by
  decide +kernel
def t40560 : CertTree := (.conflictDup 4 6 8 10)
theorem t40560_ok : checkTreeNode 11 72 9 [1,2,0,6,8,4,0,0,7,5] [] [] t40560 = true := by
  decide +kernel
def t40559 : CertTree := (.dual 2 [(1,p 0x4cf1ce6162948)] [])
theorem t40559_ok : checkTreeNode 11 72 9 [1,2,8,6,0,4,0,0,7,5] [] [] t40559 = true := by
  decide +kernel
def t40558 : CertTree := (.dual 10003 [(667,p 0x55528e622394834518828c2),(333,p 0x55520e61e31482c418820c2),(167,p 0x4cf1ce61a314824418820c2)] [])
theorem t40558_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,0,0,7,5] [8] [] t40558 = true := by
  decide +kernel
def t40557 : CertTree := (.branch false t72837 [(2,t72838),(4,t72839),(6,t72840)])
theorem t40557_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,0,7,8,5] [] [] t40557 = true := by
  dsimp only [t40557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72837_ok,t72838_ok,t72839_ok,t72840_ok]
  decide +kernel
def t40556 : CertTree := (.branch false t72833 [(2,t72834),(4,t72835),(8,t72836)])
theorem t40556_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,8,7,0,5] [] [] t40556 = true := by
  dsimp only [t40556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72833_ok,t72834_ok,t72835_ok,t72836_ok]
  decide +kernel
def t40555 : CertTree := (.branch false t72829 [(2,t72830),(6,t72831),(8,t72832)])
theorem t40555_ok : checkTreeNode 11 72 9 [1,2,0,6,8,4,0,7,0,5] [] [] t40555 = true := by
  dsimp only [t40555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72829_ok,t72830_ok,t72831_ok,t72832_ok]
  decide +kernel
def t40554 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t40554_ok : checkTreeNode 11 72 9 [1,2,8,6,0,4,0,7,0,5] [] [] t40554 = true := by
  decide +kernel
def t40553 : CertTree := (.dual 7 [(1,p 0xa94941520e61e31482c418820c2)] [])
theorem t40553_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,0,7,0,5] [8] [] t40553 = true := by
  decide +kernel
def t40552 : CertTree := (.branch false t72825 [(2,t72826),(4,t72827),(7,t72828)])
theorem t40552_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,7,0,8,5] [] [] t40552 = true := by
  dsimp only [t40552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72825_ok,t72826_ok,t72827_ok,t72828_ok]
  decide +kernel
def t40551 : CertTree := (.branch false t72821 [(2,t72822),(4,t72823),(8,t72824)])
theorem t40551_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,7,8,0,5] [] [] t40551 = true := by
  dsimp only [t40551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72821_ok,t72822_ok,t72823_ok,t72824_ok]
  decide +kernel
def t40550 : CertTree := (.branch false t72817 [(2,t72818),(7,t72819),(8,t72820)])
theorem t40550_ok : checkTreeNode 11 72 9 [1,2,0,6,8,4,7,0,0,5] [] [] t40550 = true := by
  dsimp only [t40550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72817_ok,t72818_ok,t72819_ok,t72820_ok]
  decide +kernel
def t40549 : CertTree := (.conflictDup 0 3 5 7)
theorem t40549_ok : checkTreeNode 11 72 9 [1,2,8,6,0,4,7,0,0,5] [] [] t40549 = true := by
  decide +kernel
def t40548 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t40548_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,7,0,0,5] [8] [] t40548 = true := by
  decide +kernel
def t40547 : CertTree := (.conflictDup 3 5 8 10)
theorem t40547_ok : checkTreeNode 11 72 9 [1,2,0,6,7,4,0,0,8,5] [] [] t40547 = true := by
  decide +kernel
def t40546 : CertTree := (.branch false t72813 [(2,t72814),(6,t72815),(8,t72816)])
theorem t40546_ok : checkTreeNode 11 72 9 [1,2,0,6,7,4,0,8,0,5] [] [] t40546 = true := by
  dsimp only [t40546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72813_ok,t72814_ok,t72815_ok,t72816_ok]
  decide +kernel
def t40545 : CertTree := (.branch false t72809 [(2,t72810),(7,t72811),(8,t72812)])
theorem t40545_ok : checkTreeNode 11 72 9 [1,2,0,6,7,4,8,0,0,5] [] [] t40545 = true := by
  dsimp only [t40545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72809_ok,t72810_ok,t72811_ok,t72812_ok]
  decide +kernel
def t40544 : CertTree := (.conflictDup 0 3 4 6)
theorem t40544_ok : checkTreeNode 11 72 9 [1,2,8,6,7,4,0,0,0,5] [] [] t40544 = true := by
  decide +kernel
def t40543 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t40543_ok : checkTreeNode 11 72 9 [1,2,0,6,7,4,0,0,0,5] [8] [] t40543 = true := by
  decide +kernel
def t40542 : CertTree := (.advance 0 3 t72808)
theorem t40542_ok : checkTreeNode 11 72 9 [1,2,6,0,0,4,0,7,0,5] [] [] t40542 = true := by
  dsimp only [t40542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72808_ok]
  decide +kernel
def t40230 : CertTree := (.branch false t72525 [(2,t72526),(3,t72527),(5,t72528)])
theorem t40230_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,8,7,6,5] [] [] t40230 = true := by
  dsimp only [t40230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72525_ok,t72526_ok,t72527_ok,t72528_ok]
  decide +kernel
def t40229 : CertTree := (.branch false t72521 [(2,t72522),(3,t72523),(6,t72524)])
theorem t40229_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,0,7,6,5] [] [] t40229 = true := by
  dsimp only [t40229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72521_ok,t72522_ok,t72523_ok,t72524_ok]
  decide +kernel
def t40228 : CertTree := (.branch false t72517 [(2,t72518),(5,t72519),(6,t72520)])
theorem t40228_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,0,7,6,5] [] [] t40228 = true := by
  dsimp only [t40228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72517_ok,t72518_ok,t72519_ok,t72520_ok]
  decide +kernel
def t40227 : CertTree := (.conflictDup 0 3 8 10)
theorem t40227_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,0,7,6,5] [] [] t40227 = true := by
  decide +kernel
def t40226 : CertTree := (.dual 4 [(1,p 0x1334631458e18c4),(1,p 0xf34631458e18c4)] [])
theorem t40226_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,0,7,6,5] [8] [] t40226 = true := by
  decide +kernel
def t40225 : CertTree := (.branch false t72513 [(2,t72514),(3,t72515),(5,t72516)])
theorem t40225_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,7,8,6,5] [] [] t40225 = true := by
  dsimp only [t40225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72513_ok,t72514_ok,t72515_ok,t72516_ok]
  decide +kernel
def t40224 : CertTree := (.branch false t72509 [(2,t72510),(3,t72511),(7,t72512)])
theorem t40224_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,7,0,6,5] [] [] t40224 = true := by
  dsimp only [t40224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72509_ok,t72510_ok,t72511_ok,t72512_ok]
  decide +kernel
def t40223 : CertTree := (.branch false t72505 [(2,t72506),(5,t72507),(7,t72508)])
theorem t40223_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,7,0,6,5] [] [] t40223 = true := by
  dsimp only [t40223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72505_ok,t72506_ok,t72507_ok,t72508_ok]
  decide +kernel
def t40222 : CertTree := (.conflictDup 0 3 8 10)
theorem t40222_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,7,0,6,5] [] [] t40222 = true := by
  decide +kernel
def t40221 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] [])
theorem t40221_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,7,0,6,5] [8] [] t40221 = true := by
  decide +kernel
def t19493 : CertTree := (.branch false t40578 [(2,t40579),(3,t40580),(6,t40581),(7,t40582)])
theorem t19493_ok : checkTreeNode 11 72 8 [1,2,0,0,6,4,0,0,7,5] [] [] t19493 = true := by
  dsimp only [t19493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40578_ok,t40579_ok,t40580_ok,t40581_ok,t40582_ok]
  decide +kernel
def t19492 : CertTree := (.branch false t40573 [(2,t40574),(3,t40575),(6,t40576),(8,t40577)])
theorem t19492_ok : checkTreeNode 11 72 8 [1,2,0,0,6,4,0,7,0,5] [] [] t19492 = true := by
  dsimp only [t19492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40573_ok,t40574_ok,t40575_ok,t40576_ok,t40577_ok]
  decide +kernel
def t19491 : CertTree := (.branch false t40568 [(2,t40569),(3,t40570),(7,t40571),(8,t40572)])
theorem t19491_ok : checkTreeNode 11 72 8 [1,2,0,0,6,4,7,0,0,5] [] [] t19491 = true := by
  dsimp only [t19491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40568_ok,t40569_ok,t40570_ok,t40571_ok,t40572_ok]
  decide +kernel
def t19490 : CertTree := (.branch false t40563 [(2,t40564),(6,t40565),(7,t40566),(8,t40567)])
theorem t19490_ok : checkTreeNode 11 72 8 [1,2,0,7,6,4,0,0,0,5] [] [] t19490 = true := by
  dsimp only [t19490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40563_ok,t40564_ok,t40565_ok,t40566_ok,t40567_ok]
  decide +kernel
def t19489 : CertTree := (.conflictDup 0 3 4 6)
theorem t19489_ok : checkTreeNode 11 72 8 [1,2,7,0,6,4,0,0,0,5] [] [] t19489 = true := by
  decide +kernel
def t19488 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t19488_ok : checkTreeNode 11 72 8 [1,2,0,0,6,4,0,0,0,5] [7] [] t19488 = true := by
  decide +kernel
def t19487 : CertTree := (.branch false t40558 [(2,t40559),(4,t40560),(6,t40561),(7,t40562)])
theorem t19487_ok : checkTreeNode 11 72 8 [1,2,0,6,0,4,0,0,7,5] [] [] t19487 = true := by
  dsimp only [t19487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40558_ok,t40559_ok,t40560_ok,t40561_ok,t40562_ok]
  decide +kernel
def t19486 : CertTree := (.branch false t40553 [(2,t40554),(4,t40555),(6,t40556),(8,t40557)])
theorem t19486_ok : checkTreeNode 11 72 8 [1,2,0,6,0,4,0,7,0,5] [] [] t19486 = true := by
  dsimp only [t19486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40553_ok,t40554_ok,t40555_ok,t40556_ok,t40557_ok]
  decide +kernel
def t19485 : CertTree := (.branch false t40548 [(2,t40549),(4,t40550),(7,t40551),(8,t40552)])
theorem t19485_ok : checkTreeNode 11 72 8 [1,2,0,6,0,4,7,0,0,5] [] [] t19485 = true := by
  dsimp only [t19485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40548_ok,t40549_ok,t40550_ok,t40551_ok,t40552_ok]
  decide +kernel
def t19484 : CertTree := (.branch false t40543 [(2,t40544),(6,t40545),(7,t40546),(8,t40547)])
theorem t19484_ok : checkTreeNode 11 72 8 [1,2,0,6,7,4,0,0,0,5] [] [] t19484 = true := by
  dsimp only [t19484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40543_ok,t40544_ok,t40545_ok,t40546_ok,t40547_ok]
  decide +kernel
def t19483 : CertTree := (.dual 10000 [(227,p 0x2aaa241cc3c72903146),(909,p 0x1555120e61a3148),(455,p 0x154d120e61a3148),(909,p 0x154cf1ce61a2948),(682,p 0x2a89e39cc)] [])
theorem t19483_ok : checkTreeNode 11 72 8 [1,2,7,6,0,4,0,0,0,5] [] [] t19483 = true := by
  decide +kernel
def t19482 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t19482_ok : checkTreeNode 11 72 8 [1,2,0,6,0,4,0,0,0,5] [7] [] t19482 = true := by
  decide +kernel
def t19481 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t19481_ok : checkTreeNode 11 72 8 [1,2,6,0,0,4,0,0,7,5] [] [] t19481 = true := by
  decide +kernel
def t19480 : CertTree := (.advance 1 3 t40542)
theorem t19480_ok : checkTreeNode 11 72 8 [1,2,6,0,0,4,0,7,0,5] [] [] t19480 = true := by
  dsimp only [t19480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40542_ok]
  decide +kernel
def t19479 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t19479_ok : checkTreeNode 11 72 8 [1,2,6,0,0,4,7,0,0,5] [] [] t19479 = true := by
  decide +kernel
def t19478 : CertTree := (.dual 20 [(1,p 0xaaa88e730739468c41862083102),(8,p 0x1544739c2108),(8,p 0x2239ce)] [])
theorem t19478_ok : checkTreeNode 11 72 8 [1,2,6,0,7,4,0,0,0,5] [] [] t19478 = true := by
  decide +kernel
def t19477 : CertTree := (.dual 10000 [(227,p 0x2aaa241cc3c72903146),(909,p 0x1555120e61a3148),(455,p 0x154d120e61a3148),(909,p 0x154cf1ce61a2948),(682,p 0x2a89e39cc)] [])
theorem t19477_ok : checkTreeNode 11 72 8 [1,2,6,7,0,4,0,0,0,5] [] [] t19477 = true := by
  decide +kernel
def t19476 : CertTree := (.dual 30 [(1,p 0x1555528e62278c41852082902),(2,p 0x1555520e61e68a41842082102),(2,p 0x1554f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t19476_ok : checkTreeNode 11 72 8 [1,2,6,0,0,4,0,0,0,5] [7] [] t19476 = true := by
  decide +kernel
def t19337 : CertTree := (.branch false t40226 [(2,t40227),(3,t40228),(5,t40229),(6,t40230)])
theorem t19337_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,0,7,6,5] [] [] t19337 = true := by
  dsimp only [t19337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40226_ok,t40227_ok,t40228_ok,t40229_ok,t40230_ok]
  decide +kernel
def t19336 : CertTree := (.branch false t40221 [(2,t40222),(3,t40223),(5,t40224),(7,t40225)])
theorem t19336_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,7,0,6,5] [] [] t19336 = true := by
  dsimp only [t19336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40221_ok,t40222_ok,t40223_ok,t40224_ok,t40225_ok]
  decide +kernel
def t19335 : CertTree := (.conflictDup 4 6 8 10)
theorem t19335_ok : checkTreeNode 11 72 8 [1,2,0,0,4,7,0,0,6,5] [] [] t19335 = true := by
  decide +kernel
def t19334 : CertTree := (.conflictDup 3 5 8 10)
theorem t19334_ok : checkTreeNode 11 72 8 [1,2,0,7,4,0,0,0,6,5] [] [] t19334 = true := by
  decide +kernel
def t19333 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t19333_ok : checkTreeNode 11 72 8 [1,2,7,0,4,0,0,0,6,5] [] [] t19333 = true := by
  decide +kernel
def t19332 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t19332_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,0,0,6,5] [7] [] t19332 = true := by
  decide +kernel
def t7041 : CertTree := (.branch false t19488 [(2,t19489),(3,t19490),(6,t19491),(7,t19492),(8,t19493)])
theorem t7041_ok : checkTreeNode 11 72 7 [1,2,0,0,6,4,0,0,0,5] [] [] t7041 = true := by
  dsimp only [t7041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19488_ok,t19489_ok,t19490_ok,t19491_ok,t19492_ok,t19493_ok]
  decide +kernel
def t7040 : CertTree := (.branch false t19482 [(2,t19483),(4,t19484),(6,t19485),(7,t19486),(8,t19487)])
theorem t7040_ok : checkTreeNode 11 72 7 [1,2,0,6,0,4,0,0,0,5] [] [] t7040 = true := by
  dsimp only [t7040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19482_ok,t19483_ok,t19484_ok,t19485_ok,t19486_ok,t19487_ok]
  decide +kernel
def t7039 : CertTree := (.branch false t19476 [(3,t19477),(4,t19478),(6,t19479),(7,t19480),(8,t19481)])
theorem t7039_ok : checkTreeNode 11 72 7 [1,2,6,0,0,4,0,0,0,5] [] [] t7039 = true := by
  dsimp only [t7039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19476_ok,t19477_ok,t19478_ok,t19479_ok,t19480_ok,t19481_ok]
  decide +kernel
def t7038 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f34518828c2),(2,p 0x2aaaa41cc3cd2c418820c2),(2,p 0x2aa9e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t7038_ok : checkTreeNode 11 72 7 [1,2,0,0,0,4,0,0,0,5] [6] [] t7038 = true := by
  decide +kernel
def t7002 : CertTree := (.branch false t19332 [(2,t19333),(3,t19334),(5,t19335),(6,t19336),(7,t19337)])
theorem t7002_ok : checkTreeNode 11 72 7 [1,2,0,0,4,0,0,0,6,5] [] [] t7002 = true := by
  dsimp only [t7002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19332_ok,t19333_ok,t19334_ok,t19335_ok,t19336_ok,t19337_ok]
  decide +kernel
end Pure11L72
