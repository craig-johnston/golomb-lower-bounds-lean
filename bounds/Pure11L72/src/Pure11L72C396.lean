import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207777 : CertTree := (.conflictDup 1 3 7 10)
theorem t207777_ok : checkTreeNode 11 72 14 [1,2,13,8,10,7,12,4,5,6] [] [] t207777 = true := by
  decide +kernel
def t207776 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207776_ok : checkTreeNode 11 72 14 [1,2,0,8,10,7,12,4,5,6] [13] [] t207776 = true := by
  decide +kernel
def t207775 : CertTree := (.conflictDup 1 3 7 10)
theorem t207775_ok : checkTreeNode 11 72 14 [1,2,13,7,10,8,12,4,5,6] [] [] t207775 = true := by
  decide +kernel
def t207774 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207774_ok : checkTreeNode 11 72 14 [1,2,0,7,10,8,12,4,5,6] [13] [] t207774 = true := by
  decide +kernel
def t207773 : CertTree := (.conflictDup 0 3 7 10)
theorem t207773_ok : checkTreeNode 11 72 14 [1,2,13,10,8,6,11,4,5,7] [] [] t207773 = true := by
  decide +kernel
def t207772 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207772_ok : checkTreeNode 11 72 14 [1,2,0,10,8,6,11,4,5,7] [13] [] t207772 = true := by
  decide +kernel
def t207771 : CertTree := (.conflictDup 0 3 7 10)
theorem t207771_ok : checkTreeNode 11 72 14 [1,2,13,6,8,10,11,4,5,7] [] [] t207771 = true := by
  decide +kernel
def t207770 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207770_ok : checkTreeNode 11 72 14 [1,2,0,6,8,10,11,4,5,7] [13] [] t207770 = true := by
  decide +kernel
def t183665 : CertTree := (.conflictDup 4 6 6 9)
theorem t183665_ok : checkTreeNode 11 72 13 [1,2,0,8,12,7,10,4,5,6] [] [] t183665 = true := by
  decide +kernel
def t183664 : CertTree := (.conflictDup 0 3 7 10)
theorem t183664_ok : checkTreeNode 11 72 13 [1,2,12,8,0,7,10,4,5,6] [] [] t183664 = true := by
  decide +kernel
def t183663 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183663_ok : checkTreeNode 11 72 13 [1,2,0,8,0,7,10,4,5,6] [12] [] t183663 = true := by
  decide +kernel
def t183662 : CertTree := (.branch false t207776 [(2,t207777)])
theorem t183662_ok : checkTreeNode 11 72 13 [1,2,0,8,10,7,12,4,5,6] [] [] t183662 = true := by
  dsimp only [t183662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207776_ok,t207777_ok]
  decide +kernel
def t183661 : CertTree := (.conflictDup 0 3 7 10)
theorem t183661_ok : checkTreeNode 11 72 13 [1,2,12,8,10,7,0,4,5,6] [] [] t183661 = true := by
  decide +kernel
def t183660 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t183660_ok : checkTreeNode 11 72 13 [1,2,0,8,10,7,0,4,5,6] [12] [] t183660 = true := by
  decide +kernel
def t183659 : CertTree := (.conflictDup 3 5 6 9)
theorem t183659_ok : checkTreeNode 11 72 13 [1,2,0,7,12,8,10,4,5,6] [] [] t183659 = true := by
  decide +kernel
def t183658 : CertTree := (.conflictDup 0 3 7 10)
theorem t183658_ok : checkTreeNode 11 72 13 [1,2,12,7,0,8,10,4,5,6] [] [] t183658 = true := by
  decide +kernel
def t183657 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183657_ok : checkTreeNode 11 72 13 [1,2,0,7,0,8,10,4,5,6] [12] [] t183657 = true := by
  decide +kernel
def t183656 : CertTree := (.branch false t207774 [(2,t207775)])
theorem t183656_ok : checkTreeNode 11 72 13 [1,2,0,7,10,8,12,4,5,6] [] [] t183656 = true := by
  dsimp only [t183656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207774_ok,t207775_ok]
  decide +kernel
def t183655 : CertTree := (.conflictDup 0 3 7 10)
theorem t183655_ok : checkTreeNode 11 72 13 [1,2,12,7,10,8,0,4,5,6] [] [] t183655 = true := by
  decide +kernel
def t183654 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t183654_ok : checkTreeNode 11 72 13 [1,2,0,7,10,8,0,4,5,6] [12] [] t183654 = true := by
  decide +kernel
def t183653 : CertTree := (.branch false t207772 [(2,t207773)])
theorem t183653_ok : checkTreeNode 11 72 13 [1,2,0,10,8,6,11,4,5,7] [] [] t183653 = true := by
  dsimp only [t183653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207772_ok,t207773_ok]
  decide +kernel
def t183652 : CertTree := (.branch false t207770 [(2,t207771)])
theorem t183652_ok : checkTreeNode 11 72 13 [1,2,0,6,8,10,11,4,5,7] [] [] t183652 = true := by
  dsimp only [t183652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207770_ok,t207771_ok]
  decide +kernel
def t151361 : CertTree := (.branch false t183663 [(2,t183664),(4,t183665)])
theorem t151361_ok : checkTreeNode 11 72 12 [1,2,0,8,0,7,10,4,5,6] [] [] t151361 = true := by
  dsimp only [t151361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183663_ok,t183664_ok,t183665_ok]
  decide +kernel
def t151360 : CertTree := (.branch false t183660 [(2,t183661),(6,t183662)])
theorem t151360_ok : checkTreeNode 11 72 12 [1,2,0,8,10,7,0,4,5,6] [] [] t151360 = true := by
  dsimp only [t151360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183660_ok,t183661_ok,t183662_ok]
  decide +kernel
def t151359 : CertTree := (.branch false t183657 [(2,t183658),(4,t183659)])
theorem t151359_ok : checkTreeNode 11 72 12 [1,2,0,7,0,8,10,4,5,6] [] [] t151359 = true := by
  dsimp only [t151359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183657_ok,t183658_ok,t183659_ok]
  decide +kernel
def t151358 : CertTree := (.branch false t183654 [(2,t183655),(6,t183656)])
theorem t151358_ok : checkTreeNode 11 72 12 [1,2,0,7,10,8,0,4,5,6] [] [] t151358 = true := by
  dsimp only [t151358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183654_ok,t183655_ok,t183656_ok]
  decide +kernel
def t151357 : CertTree := (.advance 8 10 t183653)
theorem t151357_ok : checkTreeNode 11 72 12 [1,2,0,10,8,6,11,4,5,7] [] [] t151357 = true := by
  dsimp only [t151357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183653_ok]
  decide +kernel
def t151356 : CertTree := (.conflictDup 0 3 4 6)
theorem t151356_ok : checkTreeNode 11 72 12 [1,2,11,10,8,6,0,4,5,7] [] [] t151356 = true := by
  decide +kernel
def t151355 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t151355_ok : checkTreeNode 11 72 12 [1,2,0,10,8,6,0,4,5,7] [11] [] t151355 = true := by
  decide +kernel
def t151354 : CertTree := (.conflictDup 4 6 7 10)
theorem t151354_ok : checkTreeNode 11 72 12 [1,2,0,7,11,6,10,4,5,8] [] [] t151354 = true := by
  decide +kernel
def t151353 : CertTree := (.conflictDup 1 3 8 10)
theorem t151353_ok : checkTreeNode 11 72 12 [1,2,11,7,0,6,10,4,5,8] [] [] t151353 = true := by
  decide +kernel
def t151352 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151352_ok : checkTreeNode 11 72 12 [1,2,0,7,0,6,10,4,5,8] [11] [] t151352 = true := by
  decide +kernel
def t151351 : CertTree := (.conflictDup 6 8 8 10)
theorem t151351_ok : checkTreeNode 11 72 12 [1,2,0,8,6,7,11,4,5,10] [] [] t151351 = true := by
  decide +kernel
def t151350 : CertTree := (.conflictDup 2 4 7 10)
theorem t151350_ok : checkTreeNode 11 72 12 [1,2,11,8,6,7,0,4,5,10] [] [] t151350 = true := by
  decide +kernel
def t151349 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t151349_ok : checkTreeNode 11 72 12 [1,2,0,8,6,7,0,4,5,10] [11] [] t151349 = true := by
  decide +kernel
def t151348 : CertTree := (.conflictDup 6 8 8 10)
theorem t151348_ok : checkTreeNode 11 72 12 [1,2,0,7,6,8,11,4,5,10] [] [] t151348 = true := by
  decide +kernel
def t151347 : CertTree := (.conflictDup 0 3 4 6)
theorem t151347_ok : checkTreeNode 11 72 12 [1,2,11,7,6,8,0,4,5,10] [] [] t151347 = true := by
  decide +kernel
def t151346 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t151346_ok : checkTreeNode 11 72 12 [1,2,0,7,6,8,0,4,5,10] [11] [] t151346 = true := by
  decide +kernel
def t151345 : CertTree := (.conflictDup 4 6 6 9)
theorem t151345_ok : checkTreeNode 11 72 12 [1,2,0,6,11,8,10,4,5,7] [] [] t151345 = true := by
  decide +kernel
def t151344 : CertTree := (.conflictDup 1 4 6 9)
theorem t151344_ok : checkTreeNode 11 72 12 [1,2,11,6,0,8,10,4,5,7] [] [] t151344 = true := by
  decide +kernel
def t151343 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151343_ok : checkTreeNode 11 72 12 [1,2,0,6,0,8,10,4,5,7] [11] [] t151343 = true := by
  decide +kernel
def t151342 : CertTree := (.advance 8 10 t183652)
theorem t151342_ok : checkTreeNode 11 72 12 [1,2,0,6,8,10,11,4,5,7] [] [] t151342 = true := by
  dsimp only [t151342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183652_ok]
  decide +kernel
def t151341 : CertTree := (.conflictDup 0 3 3 5)
theorem t151341_ok : checkTreeNode 11 72 12 [1,2,11,6,8,10,0,4,5,7] [] [] t151341 = true := by
  decide +kernel
def t151340 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t151340_ok : checkTreeNode 11 72 12 [1,2,0,6,8,10,0,4,5,7] [11] [] t151340 = true := by
  decide +kernel
def t112989 : CertTree := (.advance 8 10 t151361)
theorem t112989_ok : checkTreeNode 11 72 11 [1,2,0,8,0,7,10,4,5,6] [] [] t112989 = true := by
  dsimp only [t112989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151361_ok]
  decide +kernel
def t112988 : CertTree := (.advance 8 10 t151360)
theorem t112988_ok : checkTreeNode 11 72 11 [1,2,0,8,10,7,0,4,5,6] [] [] t112988 = true := by
  dsimp only [t112988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151360_ok]
  decide +kernel
def t112987 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t112987_ok : checkTreeNode 11 72 11 [1,2,10,8,0,7,0,4,5,6] [] [] t112987 = true := by
  decide +kernel
def t112986 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t112986_ok : checkTreeNode 11 72 11 [1,2,0,8,0,7,0,4,5,6] [10] [] t112986 = true := by
  decide +kernel
def t112985 : CertTree := (.conflictDup 4 6 6 9)
theorem t112985_ok : checkTreeNode 11 72 11 [1,2,0,0,7,10,8,4,5,6] [] [] t112985 = true := by
  decide +kernel
def t112984 : CertTree := (.conflictDup 3 5 6 9)
theorem t112984_ok : checkTreeNode 11 72 11 [1,2,0,10,7,0,8,4,5,6] [] [] t112984 = true := by
  decide +kernel
def t112983 : CertTree := (.conflictDup 1 3 6 8)
theorem t112983_ok : checkTreeNode 11 72 11 [1,2,10,0,7,0,8,4,5,6] [] [] t112983 = true := by
  decide +kernel
def t112982 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t112982_ok : checkTreeNode 11 72 11 [1,2,0,0,7,0,8,4,5,6] [10] [] t112982 = true := by
  decide +kernel
def t112981 : CertTree := (.dual 10002 [(1667,p 0x1a294824418820c2),(5000,p 0x294a)] [])
theorem t112981_ok : checkTreeNode 11 72 11 [1,2,0,7,0,10,8,4,5,6] [] [] t112981 = true := by
  decide +kernel
def t112980 : CertTree := (.conflictDup 3 5 6 9)
theorem t112980_ok : checkTreeNode 11 72 11 [1,2,0,7,10,0,8,4,5,6] [] [] t112980 = true := by
  decide +kernel
def t112979 : CertTree := (.conflictDup 2 4 6 9)
theorem t112979_ok : checkTreeNode 11 72 11 [1,2,10,7,0,0,8,4,5,6] [] [] t112979 = true := by
  decide +kernel
def t112978 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t112978_ok : checkTreeNode 11 72 11 [1,2,0,7,0,0,8,4,5,6] [10] [] t112978 = true := by
  decide +kernel
def t112977 : CertTree := (.advance 8 10 t151359)
theorem t112977_ok : checkTreeNode 11 72 11 [1,2,0,7,0,8,10,4,5,6] [] [] t112977 = true := by
  dsimp only [t112977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151359_ok]
  decide +kernel
def t112976 : CertTree := (.advance 8 10 t151358)
theorem t112976_ok : checkTreeNode 11 72 11 [1,2,0,7,10,8,0,4,5,6] [] [] t112976 = true := by
  dsimp only [t112976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151358_ok]
  decide +kernel
def t112975 : CertTree := (.dual 10000 [(455,p 0x1524e61a3148),(681,p 0x1320e61a3148),(1591,p 0x20e71a2948),(228,p 0x739c314a),(227,p 0x294a)] [])
theorem t112975_ok : checkTreeNode 11 72 11 [1,2,10,7,0,8,0,4,5,6] [] [] t112975 = true := by
  decide +kernel
def t112974 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t112974_ok : checkTreeNode 11 72 11 [1,2,0,7,0,8,0,4,5,6] [10] [] t112974 = true := by
  decide +kernel
def t112973 : CertTree := (.conflictDup 5 7 7 10)
theorem t112973_ok : checkTreeNode 11 72 11 [1,2,0,0,8,6,10,4,5,7] [] [] t112973 = true := by
  decide +kernel
def t112972 : CertTree := (.branch false t151355 [(2,t151356),(6,t151357)])
theorem t112972_ok : checkTreeNode 11 72 11 [1,2,0,10,8,6,0,4,5,7] [] [] t112972 = true := by
  dsimp only [t112972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151355_ok,t151356_ok,t151357_ok]
  decide +kernel
def t112971 : CertTree := (.conflictDup 1 3 8 10)
theorem t112971_ok : checkTreeNode 11 72 11 [1,2,10,0,8,6,0,4,5,7] [] [] t112971 = true := by
  decide +kernel
def t112970 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t112970_ok : checkTreeNode 11 72 11 [1,2,0,0,8,6,0,4,5,7] [10] [] t112970 = true := by
  decide +kernel
def t112969 : CertTree := (.conflictDup 5 7 7 10)
theorem t112969_ok : checkTreeNode 11 72 11 [1,2,0,8,0,6,10,4,5,7] [] [] t112969 = true := by
  decide +kernel
def t112968 : CertTree := (.conflictDup 4 6 7 10)
theorem t112968_ok : checkTreeNode 11 72 11 [1,2,0,8,10,6,0,4,5,7] [] [] t112968 = true := by
  decide +kernel
def t112967 : CertTree := (.conflictDup 1 3 8 10)
theorem t112967_ok : checkTreeNode 11 72 11 [1,2,10,8,0,6,0,4,5,7] [] [] t112967 = true := by
  decide +kernel
def t112966 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t112966_ok : checkTreeNode 11 72 11 [1,2,0,8,0,6,0,4,5,7] [10] [] t112966 = true := by
  decide +kernel
def t112965 : CertTree := (.conflictDup 3 5 8 10)
theorem t112965_ok : checkTreeNode 11 72 11 [1,2,0,8,7,6,0,4,5,10] [] [] t112965 = true := by
  decide +kernel
def t112964 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t112964_ok : checkTreeNode 11 72 11 [1,2,0,8,7,6,10,4,5,0] [] [] t112964 = true := by
  decide +kernel
def t112963 : CertTree := (.conflictDup 0 3 4 6)
theorem t112963_ok : checkTreeNode 11 72 11 [1,2,10,8,7,6,0,4,5,0] [] [] t112963 = true := by
  decide +kernel
def t112962 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t112962_ok : checkTreeNode 11 72 11 [1,2,0,8,7,6,0,4,5,0] [10] [] t112962 = true := by
  decide +kernel
def t112961 : CertTree := (.branch false t151352 [(2,t151353),(4,t151354)])
theorem t112961_ok : checkTreeNode 11 72 11 [1,2,0,7,0,6,10,4,5,8] [] [] t112961 = true := by
  dsimp only [t112961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151352_ok,t151353_ok,t151354_ok]
  decide +kernel
def t112960 : CertTree := (.conflictDup 3 5 7 10)
theorem t112960_ok : checkTreeNode 11 72 11 [1,2,0,7,10,6,0,4,5,8] [] [] t112960 = true := by
  decide +kernel
def t112959 : CertTree := (.conflictDup 0 3 8 10)
theorem t112959_ok : checkTreeNode 11 72 11 [1,2,10,7,0,6,0,4,5,8] [] [] t112959 = true := by
  decide +kernel
def t112958 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t112958_ok : checkTreeNode 11 72 11 [1,2,0,7,0,6,0,4,5,8] [10] [] t112958 = true := by
  decide +kernel
def t112957 : CertTree := (.conflictDup 3 5 8 10)
theorem t112957_ok : checkTreeNode 11 72 11 [1,2,0,7,8,6,0,4,5,10] [] [] t112957 = true := by
  decide +kernel
def t112956 : CertTree := (.conflictDup 4 6 6 8)
theorem t112956_ok : checkTreeNode 11 72 11 [1,2,0,7,8,6,10,4,5,0] [] [] t112956 = true := by
  decide +kernel
def t112955 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c8),(2,p 0x54a524529054839839ca),(2,p 0x2a529229481e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t112955_ok : checkTreeNode 11 72 11 [1,2,10,7,8,6,0,4,5,0] [] [] t112955 = true := by
  decide +kernel
def t112954 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t112954_ok : checkTreeNode 11 72 11 [1,2,0,7,8,6,0,4,5,0] [10] [] t112954 = true := by
  decide +kernel
def t112953 : CertTree := (.conflictDup 4 6 6 8)
theorem t112953_ok : checkTreeNode 11 72 11 [1,2,0,0,6,8,10,4,5,7] [] [] t112953 = true := by
  decide +kernel
def t112952 : CertTree := (.conflictDup 3 5 7 10)
theorem t112952_ok : checkTreeNode 11 72 11 [1,2,0,10,6,8,0,4,5,7] [] [] t112952 = true := by
  decide +kernel
def t112951 : CertTree := (.conflictDup 1 3 8 10)
theorem t112951_ok : checkTreeNode 11 72 11 [1,2,10,0,6,8,0,4,5,7] [] [] t112951 = true := by
  decide +kernel
def t112950 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t112950_ok : checkTreeNode 11 72 11 [1,2,0,0,6,8,0,4,5,7] [10] [] t112950 = true := by
  decide +kernel
def t112949 : CertTree := (.conflictDup 3 5 6 8)
theorem t112949_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,10,4,5,7] [] [] t112949 = true := by
  decide +kernel
def t112948 : CertTree := (.conflictDup 4 6 7 10)
theorem t112948_ok : checkTreeNode 11 72 11 [1,2,0,8,6,10,0,4,5,7] [] [] t112948 = true := by
  decide +kernel
def t112947 : CertTree := (.conflictDup 1 3 8 10)
theorem t112947_ok : checkTreeNode 11 72 11 [1,2,10,8,6,0,0,4,5,7] [] [] t112947 = true := by
  decide +kernel
def t112946 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t112946_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,0,4,5,7] [10] [] t112946 = true := by
  decide +kernel
def t112945 : CertTree := (.branch false t151349 [(2,t151350),(6,t151351)])
theorem t112945_ok : checkTreeNode 11 72 11 [1,2,0,8,6,7,0,4,5,10] [] [] t112945 = true := by
  dsimp only [t112945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151349_ok,t151350_ok,t151351_ok]
  decide +kernel
def t112944 : CertTree := (.conflictDup 3 5 6 8)
theorem t112944_ok : checkTreeNode 11 72 11 [1,2,0,8,6,7,10,4,5,0] [] [] t112944 = true := by
  decide +kernel
def t112943 : CertTree := (.conflictDup 0 3 4 6)
theorem t112943_ok : checkTreeNode 11 72 11 [1,2,10,8,6,7,0,4,5,0] [] [] t112943 = true := by
  decide +kernel
def t112942 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t112942_ok : checkTreeNode 11 72 11 [1,2,0,8,6,7,0,4,5,0] [10] [] t112942 = true := by
  decide +kernel
def t112941 : CertTree := (.branch false t151346 [(2,t151347),(6,t151348)])
theorem t112941_ok : checkTreeNode 11 72 11 [1,2,0,7,6,8,0,4,5,10] [] [] t112941 = true := by
  dsimp only [t112941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151346_ok,t151347_ok,t151348_ok]
  decide +kernel
def t112940 : CertTree := (.conflictDup 4 6 6 8)
theorem t112940_ok : checkTreeNode 11 72 11 [1,2,0,7,6,8,10,4,5,0] [] [] t112940 = true := by
  decide +kernel
def t112939 : CertTree := (.conflictDup 0 3 3 5)
theorem t112939_ok : checkTreeNode 11 72 11 [1,2,10,7,6,8,0,4,5,0] [] [] t112939 = true := by
  decide +kernel
def t112938 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t112938_ok : checkTreeNode 11 72 11 [1,2,0,7,6,8,0,4,5,0] [10] [] t112938 = true := by
  decide +kernel
def t112937 : CertTree := (.branch false t151343 [(2,t151344),(4,t151345)])
theorem t112937_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,10,4,5,7] [] [] t112937 = true := by
  dsimp only [t112937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151343_ok,t151344_ok,t151345_ok]
  decide +kernel
def t112936 : CertTree := (.conflictDup 3 5 7 10)
theorem t112936_ok : checkTreeNode 11 72 11 [1,2,0,6,10,8,0,4,5,7] [] [] t112936 = true := by
  decide +kernel
def t112935 : CertTree := (.conflictDup 1 3 8 10)
theorem t112935_ok : checkTreeNode 11 72 11 [1,2,10,6,0,8,0,4,5,7] [] [] t112935 = true := by
  decide +kernel
def t112934 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t112934_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,0,4,5,7] [10] [] t112934 = true := by
  decide +kernel
def t112933 : CertTree := (.conflictDup 3 5 6 8)
theorem t112933_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,10,4,5,7] [] [] t112933 = true := by
  decide +kernel
def t112932 : CertTree := (.branch false t151340 [(2,t151341),(6,t151342)])
theorem t112932_ok : checkTreeNode 11 72 11 [1,2,0,6,8,10,0,4,5,7] [] [] t112932 = true := by
  dsimp only [t112932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151340_ok,t151341_ok,t151342_ok]
  decide +kernel
def t112931 : CertTree := (.conflictDup 1 3 8 10)
theorem t112931_ok : checkTreeNode 11 72 11 [1,2,10,6,8,0,0,4,5,7] [] [] t112931 = true := by
  decide +kernel
def t112930 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t112930_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,0,4,5,7] [10] [] t112930 = true := by
  decide +kernel
def t112929 : CertTree := (.conflictDup 5 7 7 10)
theorem t112929_ok : checkTreeNode 11 72 11 [1,2,0,6,0,10,7,4,5,8] [] [] t112929 = true := by
  decide +kernel
def t112928 : CertTree := (.conflictDup 3 5 6 9)
theorem t112928_ok : checkTreeNode 11 72 11 [1,2,0,6,10,0,7,4,5,8] [] [] t112928 = true := by
  decide +kernel
def t112927 : CertTree := (.conflictDup 0 3 8 10)
theorem t112927_ok : checkTreeNode 11 72 11 [1,2,10,6,0,0,7,4,5,8] [] [] t112927 = true := by
  decide +kernel
def t112926 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t112926_ok : checkTreeNode 11 72 11 [1,2,0,6,0,0,7,4,5,8] [10] [] t112926 = true := by
  decide +kernel
def t112925 : CertTree := (.conflictDup 5 7 7 10)
theorem t112925_ok : checkTreeNode 11 72 11 [1,2,0,6,0,7,10,4,5,8] [] [] t112925 = true := by
  decide +kernel
def t112924 : CertTree := (.conflictDup 4 6 7 10)
theorem t112924_ok : checkTreeNode 11 72 11 [1,2,0,6,10,7,0,4,5,8] [] [] t112924 = true := by
  decide +kernel
def t112923 : CertTree := (.conflictDup 0 3 8 10)
theorem t112923_ok : checkTreeNode 11 72 11 [1,2,10,6,0,7,0,4,5,8] [] [] t112923 = true := by
  decide +kernel
def t112922 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t112922_ok : checkTreeNode 11 72 11 [1,2,0,6,0,7,0,4,5,8] [10] [] t112922 = true := by
  decide +kernel
def t112921 : CertTree := (.conflictDup 4 6 8 10)
theorem t112921_ok : checkTreeNode 11 72 11 [1,2,0,6,8,7,0,4,5,10] [] [] t112921 = true := by
  decide +kernel
def t112920 : CertTree := (.conflictDup 3 5 6 8)
theorem t112920_ok : checkTreeNode 11 72 11 [1,2,0,6,8,7,10,4,5,0] [] [] t112920 = true := by
  decide +kernel
def t112919 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c8),(2,p 0x54a524529054839839ca),(2,p 0x2a529229481e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t112919_ok : checkTreeNode 11 72 11 [1,2,10,6,8,7,0,4,5,0] [] [] t112919 = true := by
  decide +kernel
def t112918 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t112918_ok : checkTreeNode 11 72 11 [1,2,0,6,8,7,0,4,5,0] [10] [] t112918 = true := by
  decide +kernel
def t112917 : CertTree := (.conflictDup 4 6 8 10)
theorem t112917_ok : checkTreeNode 11 72 11 [1,2,0,6,7,8,0,4,5,10] [] [] t112917 = true := by
  decide +kernel
def t112916 : CertTree := (.dual 9999 [(667,p 0xa94a48a520528e2c518820c2),(666,p 0xa94a48a520528e2c418820c2),(4667,p 0x5294)] [])
theorem t112916_ok : checkTreeNode 11 72 11 [1,2,0,6,7,8,10,4,5,0] [] [] t112916 = true := by
  decide +kernel
def t112915 : CertTree := (.conflictDup 0 3 3 5)
theorem t112915_ok : checkTreeNode 11 72 11 [1,2,10,6,7,8,0,4,5,0] [] [] t112915 = true := by
  decide +kernel
def t112914 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t112914_ok : checkTreeNode 11 72 11 [1,2,0,6,7,8,0,4,5,0] [10] [] t112914 = true := by
  decide +kernel
def t73849 : CertTree := (.branch false t112986 [(2,t112987),(4,t112988),(6,t112989)])
theorem t73849_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,0,4,5,6] [] [] t73849 = true := by
  dsimp only [t73849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112986_ok,t112987_ok,t112988_ok,t112989_ok]
  decide +kernel
def t73848 : CertTree := (.branch false t112982 [(2,t112983),(3,t112984),(5,t112985)])
theorem t73848_ok : checkTreeNode 11 72 10 [1,2,0,0,7,0,8,4,5,6] [] [] t73848 = true := by
  dsimp only [t73848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112982_ok,t112983_ok,t112984_ok,t112985_ok]
  decide +kernel
def t73847 : CertTree := (.branch false t112978 [(2,t112979),(4,t112980),(5,t112981)])
theorem t73847_ok : checkTreeNode 11 72 10 [1,2,0,7,0,0,8,4,5,6] [] [] t73847 = true := by
  dsimp only [t73847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112978_ok,t112979_ok,t112980_ok,t112981_ok]
  decide +kernel
def t73846 : CertTree := (.branch false t112974 [(2,t112975),(4,t112976),(6,t112977)])
theorem t73846_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,0,4,5,6] [] [] t73846 = true := by
  dsimp only [t73846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112974_ok,t112975_ok,t112976_ok,t112977_ok]
  decide +kernel
def t73845 : CertTree := (.branch false t112970 [(2,t112971),(3,t112972),(6,t112973)])
theorem t73845_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,0,4,5,7] [] [] t73845 = true := by
  dsimp only [t73845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112970_ok,t112971_ok,t112972_ok,t112973_ok]
  decide +kernel
def t73844 : CertTree := (.branch false t112966 [(2,t112967),(4,t112968),(6,t112969)])
theorem t73844_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,0,4,5,7] [] [] t73844 = true := by
  dsimp only [t73844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112966_ok,t112967_ok,t112968_ok,t112969_ok]
  decide +kernel
def t73843 : CertTree := (.branch false t112962 [(2,t112963),(6,t112964),(9,t112965)])
theorem t73843_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,0,4,5,0] [] [] t73843 = true := by
  dsimp only [t73843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112962_ok,t112963_ok,t112964_ok,t112965_ok]
  decide +kernel
def t73842 : CertTree := (.branch false t112958 [(2,t112959),(4,t112960),(6,t112961)])
theorem t73842_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,0,4,5,8] [] [] t73842 = true := by
  dsimp only [t73842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112958_ok,t112959_ok,t112960_ok,t112961_ok]
  decide +kernel
def t73841 : CertTree := (.branch false t112954 [(2,t112955),(6,t112956),(9,t112957)])
theorem t73841_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,0,4,5,0] [] [] t73841 = true := by
  dsimp only [t73841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112954_ok,t112955_ok,t112956_ok,t112957_ok]
  decide +kernel
def t73840 : CertTree := (.branch false t112950 [(2,t112951),(3,t112952),(6,t112953)])
theorem t73840_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,0,4,5,7] [] [] t73840 = true := by
  dsimp only [t73840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112950_ok,t112951_ok,t112952_ok,t112953_ok]
  decide +kernel
def t73839 : CertTree := (.branch false t112946 [(2,t112947),(5,t112948),(6,t112949)])
theorem t73839_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,0,4,5,7] [] [] t73839 = true := by
  dsimp only [t73839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112946_ok,t112947_ok,t112948_ok,t112949_ok]
  decide +kernel
def t73838 : CertTree := (.branch false t112942 [(2,t112943),(6,t112944),(9,t112945)])
theorem t73838_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,0,4,5,0] [] [] t73838 = true := by
  dsimp only [t73838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112942_ok,t112943_ok,t112944_ok,t112945_ok]
  decide +kernel
def t73837 : CertTree := (.branch false t112938 [(2,t112939),(6,t112940),(9,t112941)])
theorem t73837_ok : checkTreeNode 11 72 10 [1,2,0,7,6,8,0,4,5,0] [] [] t73837 = true := by
  dsimp only [t73837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112938_ok,t112939_ok,t112940_ok,t112941_ok]
  decide +kernel
def t73836 : CertTree := (.branch false t112934 [(2,t112935),(4,t112936),(6,t112937)])
theorem t73836_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,0,4,5,7] [] [] t73836 = true := by
  dsimp only [t73836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112934_ok,t112935_ok,t112936_ok,t112937_ok]
  decide +kernel
def t73835 : CertTree := (.branch false t112930 [(2,t112931),(5,t112932),(6,t112933)])
theorem t73835_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,0,4,5,7] [] [] t73835 = true := by
  dsimp only [t73835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112930_ok,t112931_ok,t112932_ok,t112933_ok]
  decide +kernel
def t73834 : CertTree := (.branch false t112926 [(2,t112927),(4,t112928),(5,t112929)])
theorem t73834_ok : checkTreeNode 11 72 10 [1,2,0,6,0,0,7,4,5,8] [] [] t73834 = true := by
  dsimp only [t73834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112926_ok,t112927_ok,t112928_ok,t112929_ok]
  decide +kernel
def t73833 : CertTree := (.branch false t112922 [(2,t112923),(4,t112924),(6,t112925)])
theorem t73833_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,0,4,5,8] [] [] t73833 = true := by
  dsimp only [t73833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112922_ok,t112923_ok,t112924_ok,t112925_ok]
  decide +kernel
def t73832 : CertTree := (.branch false t112918 [(2,t112919),(6,t112920),(9,t112921)])
theorem t73832_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,0,4,5,0] [] [] t73832 = true := by
  dsimp only [t73832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112918_ok,t112919_ok,t112920_ok,t112921_ok]
  decide +kernel
def t73831 : CertTree := (.branch false t112914 [(2,t112915),(6,t112916),(9,t112917)])
theorem t73831_ok : checkTreeNode 11 72 10 [1,2,0,6,7,8,0,4,5,0] [] [] t73831 = true := by
  dsimp only [t73831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112914_ok,t112915_ok,t112916_ok,t112917_ok]
  decide +kernel
def t41381 : CertTree := (.conflictDup 5 7 7 10)
theorem t41381_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,8,4,5,6] [] [] t41381 = true := by
  decide +kernel
def t41380 : CertTree := (.conflictDup 4 6 7 10)
theorem t41380_ok : checkTreeNode 11 72 9 [1,2,0,0,8,7,0,4,5,6] [] [] t41380 = true := by
  decide +kernel
def t41379 : CertTree := (.advance 7 9 t73849)
theorem t41379_ok : checkTreeNode 11 72 9 [1,2,0,8,0,7,0,4,5,6] [] [] t41379 = true := by
  dsimp only [t41379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73849_ok]
  decide +kernel
def t41378 : CertTree := (.conflictDup 0 3 8 10)
theorem t41378_ok : checkTreeNode 11 72 9 [1,2,8,0,0,7,0,4,5,6] [] [] t41378 = true := by
  decide +kernel
def t41377 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t41377_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,0,4,5,6] [8] [] t41377 = true := by
  decide +kernel
def t41376 : CertTree := (.advance 7 9 t73848)
theorem t41376_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,8,4,5,6] [] [] t41376 = true := by
  dsimp only [t41376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73848_ok]
  decide +kernel
def t41375 : CertTree := (.conflictDup 4 6 7 10)
theorem t41375_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,0,4,5,6] [] [] t41375 = true := by
  decide +kernel
def t41374 : CertTree := (.conflictDup 3 5 7 10)
theorem t41374_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,0,4,5,6] [] [] t41374 = true := by
  decide +kernel
def t41373 : CertTree := (.conflictDup 0 3 8 10)
theorem t41373_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,0,4,5,6] [] [] t41373 = true := by
  decide +kernel
def t41372 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t41372_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,0,4,5,6] [8] [] t41372 = true := by
  decide +kernel
def t41371 : CertTree := (.advance 7 9 t73847)
theorem t41371_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,8,4,5,6] [] [] t41371 = true := by
  dsimp only [t41371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73847_ok]
  decide +kernel
def t41370 : CertTree := (.advance 7 9 t73846)
theorem t41370_ok : checkTreeNode 11 72 9 [1,2,0,7,0,8,0,4,5,6] [] [] t41370 = true := by
  dsimp only [t41370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73846_ok]
  decide +kernel
def t41369 : CertTree := (.conflictDup 3 5 7 10)
theorem t41369_ok : checkTreeNode 11 72 9 [1,2,0,7,8,0,0,4,5,6] [] [] t41369 = true := by
  decide +kernel
def t41368 : CertTree := (.conflictDup 0 3 8 10)
theorem t41368_ok : checkTreeNode 11 72 9 [1,2,8,7,0,0,0,4,5,6] [] [] t41368 = true := by
  decide +kernel
def t41367 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t41367_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,0,4,5,6] [8] [] t41367 = true := by
  decide +kernel
def t41366 : CertTree := (.conflictDup 6 8 8 10)
theorem t41366_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,8,4,5,7] [] [] t41366 = true := by
  decide +kernel
def t41365 : CertTree := (.advance 7 9 t73845)
theorem t41365_ok : checkTreeNode 11 72 9 [1,2,0,0,8,6,0,4,5,7] [] [] t41365 = true := by
  dsimp only [t41365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73845_ok]
  decide +kernel
def t41364 : CertTree := (.advance 7 9 t73844)
theorem t41364_ok : checkTreeNode 11 72 9 [1,2,0,8,0,6,0,4,5,7] [] [] t41364 = true := by
  dsimp only [t41364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73844_ok]
  decide +kernel
def t41363 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t41363_ok : checkTreeNode 11 72 9 [1,2,8,0,0,6,0,4,5,7] [] [] t41363 = true := by
  decide +kernel
def t41362 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t41362_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,0,4,5,7] [8] [] t41362 = true := by
  decide +kernel
def t41361 : CertTree := (.conflictDup 4 6 8 10)
theorem t41361_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,0,4,5,8] [] [] t41361 = true := by
  decide +kernel
def t41360 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t41360_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,8,4,5,0] [] [] t41360 = true := by
  decide +kernel
def t41359 : CertTree := (.advance 7 9 t73843)
theorem t41359_ok : checkTreeNode 11 72 9 [1,2,0,8,7,6,0,4,5,0] [] [] t41359 = true := by
  dsimp only [t41359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73843_ok]
  decide +kernel
def t41358 : CertTree := (.dual 5000 [(294,p 0xa94a48a520a94730839478c41852082902),(1765,p 0xa94a48739c2108)] [])
theorem t41358_ok : checkTreeNode 11 72 9 [1,2,8,0,7,6,0,4,5,0] [] [] t41358 = true := by
  decide +kernel
def t41357 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t41357_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,0,4,5,0] [8] [] t41357 = true := by
  decide +kernel
def t41356 : CertTree := (.advance 7 9 t73842)
theorem t41356_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,0,4,5,8] [] [] t41356 = true := by
  dsimp only [t41356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73842_ok]
  decide +kernel
def t41355 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t41355_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,8,4,5,0] [] [] t41355 = true := by
  decide +kernel
def t41354 : CertTree := (.advance 7 9 t73841)
theorem t41354_ok : checkTreeNode 11 72 9 [1,2,0,7,8,6,0,4,5,0] [] [] t41354 = true := by
  dsimp only [t41354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73841_ok]
  decide +kernel
def t41353 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t41353_ok : checkTreeNode 11 72 9 [1,2,8,7,0,6,0,4,5,0] [] [] t41353 = true := by
  decide +kernel
def t41352 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t41352_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,0,4,5,0] [8] [] t41352 = true := by
  decide +kernel
def t41351 : CertTree := (.conflictDup 6 8 8 10)
theorem t41351_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,8,4,5,7] [] [] t41351 = true := by
  decide +kernel
def t41350 : CertTree := (.advance 7 9 t73840)
theorem t41350_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,0,4,5,7] [] [] t41350 = true := by
  dsimp only [t41350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73840_ok]
  decide +kernel
def t41349 : CertTree := (.advance 7 9 t73839)
theorem t41349_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,0,4,5,7] [] [] t41349 = true := by
  dsimp only [t41349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73839_ok]
  decide +kernel
def t41348 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t41348_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,0,4,5,7] [] [] t41348 = true := by
  decide +kernel
def t41347 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t41347_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,0,4,5,7] [8] [] t41347 = true := by
  decide +kernel
def t41346 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t41346_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,7,4,5,8] [] [] t41346 = true := by
  decide +kernel
def t41345 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t41345_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,7,4,5,0] [] [] t41345 = true := by
  decide +kernel
def t41344 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t41344_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,7,4,5,0] [] [] t41344 = true := by
  decide +kernel
def t41343 : CertTree := (.conflictDup 0 3 6 8)
theorem t41343_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,7,4,5,0] [] [] t41343 = true := by
  decide +kernel
def t41342 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t41342_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,7,4,5,0] [8] [] t41342 = true := by
  decide +kernel
def t41341 : CertTree := (.conflictDup 4 6 8 10)
theorem t41341_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,0,4,5,8] [] [] t41341 = true := by
  decide +kernel
def t41340 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t41340_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,8,4,5,0] [] [] t41340 = true := by
  decide +kernel
def t41339 : CertTree := (.advance 7 9 t73838)
theorem t41339_ok : checkTreeNode 11 72 9 [1,2,0,8,6,7,0,4,5,0] [] [] t41339 = true := by
  dsimp only [t41339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73838_ok]
  decide +kernel
def t41338 : CertTree := (.dual 10000 [(909,p 0xa94a48a520a92730939468c41862082902),(6364,p 0x5294)] [])
theorem t41338_ok : checkTreeNode 11 72 9 [1,2,8,0,6,7,0,4,5,0] [] [] t41338 = true := by
  decide +kernel
def t41337 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t41337_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,0,4,5,0] [8] [] t41337 = true := by
  decide +kernel
def t41336 : CertTree := (.conflictDup 3 5 8 10)
theorem t41336_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,0,4,5,8] [] [] t41336 = true := by
  decide +kernel
def t41335 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t41335_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,8,4,5,0] [] [] t41335 = true := by
  decide +kernel
def t41334 : CertTree := (.advance 7 9 t73837)
theorem t41334_ok : checkTreeNode 11 72 9 [1,2,0,7,6,8,0,4,5,0] [] [] t41334 = true := by
  dsimp only [t41334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73837_ok]
  decide +kernel
def t41333 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t41333_ok : checkTreeNode 11 72 9 [1,2,8,7,6,0,0,4,5,0] [] [] t41333 = true := by
  decide +kernel
def t41332 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t41332_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,0,4,5,0] [8] [] t41332 = true := by
  decide +kernel
def t41331 : CertTree := (.conflictDup 6 8 8 10)
theorem t41331_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,8,4,5,7] [] [] t41331 = true := by
  decide +kernel
def t41330 : CertTree := (.advance 7 9 t73836)
theorem t41330_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,0,4,5,7] [] [] t41330 = true := by
  dsimp only [t41330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73836_ok]
  decide +kernel
def t41329 : CertTree := (.advance 7 9 t73835)
theorem t41329_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,0,4,5,7] [] [] t41329 = true := by
  dsimp only [t41329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73835_ok]
  decide +kernel
def t41328 : CertTree := (.conflictDup 1 4 7 10)
theorem t41328_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,0,4,5,7] [] [] t41328 = true := by
  decide +kernel
def t41327 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t41327_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,0,4,5,7] [8] [] t41327 = true := by
  decide +kernel
def t41326 : CertTree := (.advance 7 9 t73834)
theorem t41326_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,7,4,5,8] [] [] t41326 = true := by
  dsimp only [t41326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73834_ok]
  decide +kernel
def t41325 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t41325_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,7,4,5,0] [] [] t41325 = true := by
  decide +kernel
def t41324 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t41324_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,7,4,5,0] [] [] t41324 = true := by
  decide +kernel
def t41323 : CertTree := (.conflictDup 1 4 6 9)
theorem t41323_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,7,4,5,0] [] [] t41323 = true := by
  decide +kernel
def t41322 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t41322_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,7,4,5,0] [8] [] t41322 = true := by
  decide +kernel
def t41321 : CertTree := (.advance 7 9 t73833)
theorem t41321_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,0,4,5,8] [] [] t41321 = true := by
  dsimp only [t41321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73833_ok]
  decide +kernel
def t41320 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t41320_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,8,4,5,0] [] [] t41320 = true := by
  decide +kernel
def t41319 : CertTree := (.advance 7 9 t73832)
theorem t41319_ok : checkTreeNode 11 72 9 [1,2,0,6,8,7,0,4,5,0] [] [] t41319 = true := by
  dsimp only [t41319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73832_ok]
  decide +kernel
def t41318 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t41318_ok : checkTreeNode 11 72 9 [1,2,8,6,0,7,0,4,5,0] [] [] t41318 = true := by
  decide +kernel
def t41317 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t41317_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,0,4,5,0] [8] [] t41317 = true := by
  decide +kernel
def t41316 : CertTree := (.conflictDup 3 5 8 10)
theorem t41316_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,0,4,5,8] [] [] t41316 = true := by
  decide +kernel
def t41315 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t41315_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,8,4,5,0] [] [] t41315 = true := by
  decide +kernel
def t41314 : CertTree := (.advance 7 9 t73831)
theorem t41314_ok : checkTreeNode 11 72 9 [1,2,0,6,7,8,0,4,5,0] [] [] t41314 = true := by
  dsimp only [t41314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73831_ok]
  decide +kernel
def t41313 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t41313_ok : checkTreeNode 11 72 9 [1,2,8,6,7,0,0,4,5,0] [] [] t41313 = true := by
  decide +kernel
def t41312 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t41312_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,0,4,5,0] [8] [] t41312 = true := by
  decide +kernel
def t19829 : CertTree := (.conflictDup 6 8 8 10)
theorem t19829_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,7,4,5,6] [] [] t19829 = true := by
  decide +kernel
def t19828 : CertTree := (.branch false t41377 [(2,t41378),(3,t41379),(4,t41380),(6,t41381)])
theorem t19828_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,0,4,5,6] [] [] t19828 = true := by
  dsimp only [t19828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41377_ok,t41378_ok,t41379_ok,t41380_ok,t41381_ok]
  decide +kernel
def t19827 : CertTree := (.branch false t41372 [(2,t41373),(3,t41374),(5,t41375),(6,t41376)])
theorem t19827_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,0,4,5,6] [] [] t19827 = true := by
  dsimp only [t19827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41372_ok,t41373_ok,t41374_ok,t41375_ok,t41376_ok]
  decide +kernel
def t19826 : CertTree := (.branch false t41367 [(2,t41368),(4,t41369),(5,t41370),(6,t41371)])
theorem t19826_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,0,4,5,6] [] [] t19826 = true := by
  dsimp only [t19826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41367_ok,t41368_ok,t41369_ok,t41370_ok,t41371_ok]
  decide +kernel
def t19825 : CertTree := (.conflictDup 1 3 7 9)
theorem t19825_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,0,4,5,6] [] [] t19825 = true := by
  decide +kernel
def t19824 : CertTree := (.dual 30 [(1,p 0x55544f34518828c2),(2,p 0x5513cd2c418820c2),(2,p 0x3cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t19824_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,0,4,5,6] [7] [] t19824 = true := by
  decide +kernel
def t19823 : CertTree := (.branch false t41362 [(2,t41363),(3,t41364),(4,t41365),(6,t41366)])
theorem t19823_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,0,4,5,7] [] [] t19823 = true := by
  dsimp only [t19823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41362_ok,t41363_ok,t41364_ok,t41365_ok,t41366_ok]
  decide +kernel
def t19822 : CertTree := (.dual 6 [(1,p 0x15294914a40a51c528c44d24418820c2)] [])
theorem t19822_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,7,4,5,0] [] [] t19822 = true := by
  decide +kernel
def t19821 : CertTree := (.branch false t41357 [(2,t41358),(3,t41359),(6,t41360),(9,t41361)])
theorem t19821_ok : checkTreeNode 11 72 8 [1,2,0,0,7,6,0,4,5,0] [] [] t19821 = true := by
  dsimp only [t19821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41357_ok,t41358_ok,t41359_ok,t41360_ok,t41361_ok]
  decide +kernel
def t19820 : CertTree := (.branch false t41352 [(2,t41353),(4,t41354),(6,t41355),(9,t41356)])
theorem t19820_ok : checkTreeNode 11 72 8 [1,2,0,7,0,6,0,4,5,0] [] [] t19820 = true := by
  dsimp only [t19820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41352_ok,t41353_ok,t41354_ok,t41355_ok,t41356_ok]
  decide +kernel
def t19819 : CertTree := (.conflictDup 1 3 7 9)
theorem t19819_ok : checkTreeNode 11 72 8 [1,2,7,0,0,6,0,4,5,0] [] [] t19819 = true := by
  decide +kernel
def t19818 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t19818_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,0,4,5,0] [7] [] t19818 = true := by
  decide +kernel
def t19817 : CertTree := (.branch false t41347 [(2,t41348),(3,t41349),(5,t41350),(6,t41351)])
theorem t19817_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,0,4,5,7] [] [] t19817 = true := by
  dsimp only [t19817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41347_ok,t41348_ok,t41349_ok,t41350_ok,t41351_ok]
  decide +kernel
def t19816 : CertTree := (.branch false t41342 [(2,t41343),(3,t41344),(5,t41345),(9,t41346)])
theorem t19816_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,7,4,5,0] [] [] t19816 = true := by
  dsimp only [t19816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41342_ok,t41343_ok,t41344_ok,t41345_ok,t41346_ok]
  decide +kernel
def t19815 : CertTree := (.branch false t41337 [(2,t41338),(3,t41339),(6,t41340),(9,t41341)])
theorem t19815_ok : checkTreeNode 11 72 8 [1,2,0,0,6,7,0,4,5,0] [] [] t19815 = true := by
  dsimp only [t19815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41337_ok,t41338_ok,t41339_ok,t41340_ok,t41341_ok]
  decide +kernel
def t19814 : CertTree := (.branch false t41332 [(2,t41333),(5,t41334),(6,t41335),(9,t41336)])
theorem t19814_ok : checkTreeNode 11 72 8 [1,2,0,7,6,0,0,4,5,0] [] [] t19814 = true := by
  dsimp only [t19814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41332_ok,t41333_ok,t41334_ok,t41335_ok,t41336_ok]
  decide +kernel
def t19813 : CertTree := (.conflictDup 1 3 7 9)
theorem t19813_ok : checkTreeNode 11 72 8 [1,2,7,0,6,0,0,4,5,0] [] [] t19813 = true := by
  decide +kernel
def t19812 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t19812_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,0,4,5,0] [7] [] t19812 = true := by
  decide +kernel
def t19811 : CertTree := (.branch false t41327 [(2,t41328),(4,t41329),(5,t41330),(6,t41331)])
theorem t19811_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,0,4,5,7] [] [] t19811 = true := by
  dsimp only [t19811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41327_ok,t41328_ok,t41329_ok,t41330_ok,t41331_ok]
  decide +kernel
def t19810 : CertTree := (.branch false t41322 [(2,t41323),(4,t41324),(5,t41325),(9,t41326)])
theorem t19810_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,7,4,5,0] [] [] t19810 = true := by
  dsimp only [t19810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41322_ok,t41323_ok,t41324_ok,t41325_ok,t41326_ok]
  decide +kernel
def t19809 : CertTree := (.branch false t41317 [(2,t41318),(4,t41319),(6,t41320),(9,t41321)])
theorem t19809_ok : checkTreeNode 11 72 8 [1,2,0,6,0,7,0,4,5,0] [] [] t19809 = true := by
  dsimp only [t19809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41317_ok,t41318_ok,t41319_ok,t41320_ok,t41321_ok]
  decide +kernel
def t19808 : CertTree := (.branch false t41312 [(2,t41313),(5,t41314),(6,t41315),(9,t41316)])
theorem t19808_ok : checkTreeNode 11 72 8 [1,2,0,6,7,0,0,4,5,0] [] [] t19808 = true := by
  dsimp only [t19808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41312_ok,t41313_ok,t41314_ok,t41315_ok,t41316_ok]
  decide +kernel
def t19807 : CertTree := (.conflictDup 1 3 7 9)
theorem t19807_ok : checkTreeNode 11 72 8 [1,2,7,6,0,0,0,4,5,0] [] [] t19807 = true := by
  decide +kernel
def t19806 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t19806_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,0,4,5,0] [7] [] t19806 = true := by
  decide +kernel
def t7121 : CertTree := (.branch false t19824 [(2,t19825),(3,t19826),(4,t19827),(5,t19828),(6,t19829)])
theorem t7121_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,0,4,5,6] [] [] t7121 = true := by
  dsimp only [t7121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19824_ok,t19825_ok,t19826_ok,t19827_ok,t19828_ok,t19829_ok]
  decide +kernel
def t7120 : CertTree := (.dual 9 [(1,p 0x2a5292294814a3933cb24418820c2),(1,p 0x15294914a40f34b1c318818c2),(2,p 0x294a162108)] [])
theorem t7120_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,6,4,5,0] [] [] t7120 = true := by
  decide +kernel
def t7119 : CertTree := (.branch false t19818 [(2,t19819),(3,t19820),(4,t19821),(6,t19822),(9,t19823)])
theorem t7119_ok : checkTreeNode 11 72 7 [1,2,0,0,0,6,0,4,5,0] [] [] t7119 = true := by
  dsimp only [t7119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19818_ok,t19819_ok,t19820_ok,t19821_ok,t19822_ok,t19823_ok]
  decide +kernel
def t7118 : CertTree := (.branch false t19812 [(2,t19813),(3,t19814),(5,t19815),(6,t19816),(9,t19817)])
theorem t7118_ok : checkTreeNode 11 72 7 [1,2,0,0,6,0,0,4,5,0] [] [] t7118 = true := by
  dsimp only [t7118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19812_ok,t19813_ok,t19814_ok,t19815_ok,t19816_ok,t19817_ok]
  decide +kernel
def t7117 : CertTree := (.branch false t19806 [(2,t19807),(4,t19808),(5,t19809),(6,t19810),(9,t19811)])
theorem t7117_ok : checkTreeNode 11 72 7 [1,2,0,6,0,0,0,4,5,0] [] [] t7117 = true := by
  dsimp only [t7117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19806_ok,t19807_ok,t19808_ok,t19809_ok,t19810_ok,t19811_ok]
  decide +kernel
def t7116 : CertTree := (.conflictDup 0 3 7 9)
theorem t7116_ok : checkTreeNode 11 72 7 [1,2,6,0,0,0,0,4,5,0] [] [] t7116 = true := by
  decide +kernel
def t7115 : CertTree := (.dual 30 [(1,p 0x54a524529055544f34518828c2),(2,p 0x54a52452905513cd2c418820c2),(2,p 0x54a52452903cf34b1c318818c2),(1,p 0x1529491e6962108),(9,p 0x5294)] [])
theorem t7115_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,0,4,5,0] [6] [] t7115 = true := by
  decide +kernel
def t2016 : CertTree := (.dual 9 [(1,p 0x54a524aa679e58a41842082102),(1,p 0x1529492679e6922106),(1,p 0x54a52499e6962108),(1,p 0x54a52479a294a)] [])
theorem t2016_ok : checkTreeNode 11 72 6 [1,2,5,0,0,0,0,0,4,0] [] [] t2016 = true := by
  decide +kernel
def t2015 : CertTree := (.dual 30 [(1,p 0xa94a49555544f34518828c2),(2,p 0xa94a4955513cd2c418820c2),(2,p 0xa94a4953cf34b1c318818c2),(1,p 0x1529491e6962108),(9,p 0x5294)] [])
theorem t2015_ok : checkTreeNode 11 72 6 [1,2,0,0,0,0,0,0,4,0] [5] [] t2015 = true := by
  decide +kernel
def t2013 : CertTree := (.branch false t7115 [(2,t7116),(3,t7117),(4,t7118),(5,t7119),(6,t7120),(9,t7121)])
theorem t2013_ok : checkTreeNode 11 72 6 [1,2,0,0,0,0,0,4,5,0] [] [] t2013 = true := by
  dsimp only [t2013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7115_ok,t7116_ok,t7117_ok,t7118_ok,t7119_ok,t7120_ok,t7121_ok]
  decide +kernel
end Pure11L72
